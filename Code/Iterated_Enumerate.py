#!/usr/bin/env python3
# Iterated Busy Beaver Turing machine enumerator & holdout checker.
# Extends Enumerate.py to run Iterated_Proof_System (Level-omega and Level-(omega+1)
# diagonalization, motif RLE compression, and modular iterated arithmetic) by default,
# and supports checking plain-text TNF holdout lists directly via --infile + --no-expand.

import os
import sys
sys.setrecursionlimit(max(sys.getrecursionlimit(), 25_000))
import time
from pathlib import Path

import Enumerate
import Halting_Lib
import IO
import Macro_Simulator
import TM_Enum
import Work_Queue
from IO.TM_Record import TM_Record
from Macro import Proof_System


def _is_text_tnf_file(path: str) -> bool:
  ext = Path(path).suffix.lower()
  if ext in (".txt", ".tnf", ".csv", ".tsv"):
    return True
  try:
    with open(path, "rb") as f:
      head = f.read(256)
    if not head:
      return False
    text = head.decode("utf-8")
    first_line = text.splitlines()[0].strip()
    return "_" in first_line and all(c.isalnum() or c in "_-" for c in first_line.split()[0])
  except Exception:
    return False


def enum_initial_tms_iterated(options):
  if options.infilename and _is_text_tnf_file(options.infilename):
    with open(options.infilename, "r", encoding="utf-8") as f:
      for raw_line in f:
        line = raw_line.strip()
        if not line or line.startswith("#"):
          continue
        tnf = line.split()[0]
        tm = IO.parse_tm(tnf)
        tm_enum = TM_Enum.TM_Enum(tm, allow_no_halt=options.allow_no_halt)
        if options.max_transitions:
          tm_enum.max_transitions = options.max_transitions
        tm_enum.only_reversible = options.only_reversible
        yield TM_Record(tm_enum=tm_enum)
    return
  yield from Enumerate.enum_initial_tms(options)


class IteratedEnumerator(Enumerate.Enumerator):
  def add_result(self, tm_record: TM_Record) -> None:
    if getattr(self.options, "no_expand", False):
      self.tm_num += 1
      if tm_record.is_unknown_halting():
        self.num_unknown += 1
      elif not tm_record.is_unknown_halting() and tm_record.is_halting():
        self.num_halt += 1
      elif tm_record.is_unknown_quasihalting():
        self.num_inf_quasi_unknown += 1
      elif tm_record.is_quasihalting():
        self.num_quasihalt += 1
      else:
        self.num_infinite += 1

      if getattr(self.options, "print_decided", False) and self.pout is not None:
        tnf = tm_record.ttable_str()
        if not tm_record.is_unknown_halting() and tm_record.is_halting():
          score = Halting_Lib.get_big_int(tm_record.proto.status.halt_status.halt_score)
          score_str = score.approx_str() if hasattr(score, "approx_str") else str(score)
          self.pout.write(f"HALT     {tnf}  nonzeros={score_str}\n")
        elif not tm_record.is_unknown_halting():
          self.pout.write(f"INFINITE {tnf}\n")
        else:
          self.pout.write(f"UNKNOWN  {tnf}\n")
        self.pout.flush()

      if self.writer is not None:
        self.writer.write_record(tm_record)
      return

    super().add_result(tm_record)


def get_options_parser():
  parser = Enumerate.get_options_parser()
  # Set iterated-friendly defaults for Enumerate + Macro_Simulator.
  parser.set_defaults(
    iterated_prover=True,
    iterated_level="omega+1",
    motif_rle=True,
    exp_mod_iterated=True,
    exp_zero_exponents=True,
    prover_level=Proof_System.ProverLevel.ITERATED,
    compute_steps=False,
    max_loops=10_000,
  )
  parser.add_option(
    "--no-expand",
    dest="no_expand",
    action="store_true",
    default=False,
    help="Do not expand undefined transitions on halt (useful when checking a holdout list with --infile).",
  )
  parser.add_option(
    "--print-decided",
    dest="print_decided",
    action="store_true",
    default=False,
    help="Print per-machine HALT/INFINITE/UNKNOWN summary lines when --no-expand is used.",
  )
  return parser


def main(args, pipeline=None):
  parser = get_options_parser()
  (options, _args) = parser.parse_args(args)

  if not options.outfilename and not options.no_output:
    parser.error("--outfile is required (or pass --no-output)")
  if not options.infilename and not (options.states and options.symbols):
    parser.error("either --infile or (--states and --symbols) are required")

  if options.randomize and not options.seed:
    options.seed = int(1000 * time.time())

  pout = None if options.no_output and not options.print_decided else sys.stdout

  if not options.max_block_size:
    options.max_block_size = 5

  if options.breadth_first:
    stack = Work_Queue.Basic_FIFO_Work_Queue()
  else:
    stack = Work_Queue.Basic_LIFO_Work_Queue()

  if options.outfilename and os.path.exists(options.outfilename) and not options.force:
    parser.error("Output file already exists. Delete or use --force")

  class _NullWriter:
    def write_record(self, _rec):
      pass
    def flush(self):
      pass
    def __enter__(self):
      return self
    def __exit__(self, *exc):
      pass

  import Iterated_Expression as _IE
  _prev_allow_mod = _IE.ALLOW_MOD_ITERATED
  writer_ctx = IO.Proto.Writer(options.outfilename) if options.outfilename else _NullWriter()
  try:
    with writer_ctx as writer:
      enumerator = IteratedEnumerator(options, stack, writer, pout, pipeline=pipeline)
      for tm_record in enum_initial_tms_iterated(options):
        stack.push_job(tm_record)
        enumerator.continue_enum()
      enumerator.save()
  finally:
    _IE.ALLOW_MOD_ITERATED = _prev_allow_mod


if __name__ == "__main__":
  main(sys.argv[1:])
