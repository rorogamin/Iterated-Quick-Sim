# Iterated-Quick-Sim (`v1.0.23`)

An ordinal-accelerated Turing Machine simulator, formal inductive `Level-ω` / `Level-(ω+1)` halting prover, crash-proof parallel batch scanner, and standalone certificate verifier built on top of Shawn and Terry Ligocki's Busy Beaver codebase.

It extends `Quick_Sim` beyond finite iterated rules (`< ω`) to Ackermann (`Level-ω`) and iterated-Ackermann (`Level-(ω+1)`) machines — and by default **formally proves `f_{ω+1}` champions halting** with independently verifiable JSON proof certificates.

---

## 1. Installation & Setup

Requires **Python 3.11+** and the dependencies in `requirements.txt`:

```bash
pip install -r requirements.txt
```

Run all commands below from inside the `Code/` directory:
- On **Linux / macOS**: use `python3 -O`
- On **Windows**: use `py -O`

The `-O` flag disables internal `assert` overhead and gives a noticeable speedup on long runs.

---

## 2. How to Use Iterated Quick Sim (Step-by-Step)

### Step 1: Run Your First Machine
Pass either a standard TNF string (like `1RB1LB_1LA1RZ`) or a path to a machine file in `../Machines/`:

```bash
# Run a small halting machine and see exact steps, nonzeros, and span
python3 -O Iterated_Quick_Sim.py ../Machines/2x2-6-4

# Get a single-line machine-readable JSON summary (includes exact steps!)
python3 -O Iterated_Quick_Sim.py ../Machines/2x2-6-4 --json
```

### Status output (`v1.0.23`)

Each periodic print is one compact block, and the final halt adds only `Nonzeros` and `Max Span`:

```
Loops: 81_768 (0% Base, 42% Macro, 11% Chain, 41% Prover, 6% Rule)
Rules proven: 9
FGH iters: ~ f_ω(8)
Rules by level: {ω+1: 1, ω: 1, 8: 1, 7: 1, 6: 1, 5: 1, 4: 1, 3: 1, 2: 1, 1: 1}
Collatz rules: 0
Failed proofs: 0
Prover num past configs: 3_403
Elapsed time: 5.049s
00^inf 11^1 (11) AC> 01^1 10^1 00^(f_ω(8)) 01^1 10^1 11^2 10^1 01^1 10^3 00^inf
Max Span: ~ f_ω(8) (_830999 chars_)
```

`FGH iters` is how many times `f_ω` was nested for the computation; `Rules by level` is reverse ordinal order (`ω+1`, `ω`, then finite levels down to 1). Large tape repeats are shortened (`10↑¹⁰ ...`) and only `Max Span` is printed per update, not the current score.

### Step 2: Choose Your Mode — Formal Proof vs. Candidate Hunting
IQS has two distinct workflows depending on what you are doing:

1. **Formal Inductive Proof Mode (`--strict-proven`, default)** — *Use this when you want a mathematically rigorous, zero-heuristic proof of halting.*
   - Rejects all heuristic extrapolations and witness guesses.
   - Allows ONLY formally proven finite `Proof_System` rules and non-circular symbolic inductive proofs (`PROVEN_BY_INDUCTION`) at `Level-ω` and `Level-(ω+1)`.
   - Output will report `Proof classification: FORMAL_INDUCTIVE_PROOF (total=0: omega=0, omega+1=0, structural=0, compositional=0)`.

   ```bash
   # Prove BB(5,3) (f_{ω+1}) halting formally in < 0.6s
   python3 -O Iterated_Quick_Sim.py 1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB -n 1 --no-motif-rle --strict-proven

   # Prove BB(3,5) and BB(3,6) (f_{ω+1}) halting formally in < 0.5s
   python3 -O Iterated_Quick_Sim.py 1RB2RA1LA3LA4LB_2LB2RC4LA2LA1RB_1RZ2RC3RB2LB1LB -n 1 --strict-proven
   python3 -O Iterated_Quick_Sim.py 3LB3RA2RB1LA4RA0LC_4RA2RA3LB1LC5RC5RB_1RZ4LB3RB1LC1RB2LA -n 1 --strict-proven

   # Prove 3x4-t2048 using automatic block-size selection
   python3 -O Iterated_Quick_Sim.py ../Machines/3x4-t2048 --strict-proven
   ```

2. **Candidate-Hunting Mode (`--no-strict-proven`)** — *Use this when exploring unknown holdouts to discover potential champions fast.*
   - Enables heuristic `Level-ω`, `Level-(ω+1)`, compositional, and structural-induction extrapolations.
   - Always prints `Proof classification: HEURISTIC_EXTRAPOLATION (total=N: ...)` whenever any heuristic step was used, so you never confuse a candidate with a formal proof.
   - Once you find an interesting candidate halter, re-run it without `--no-strict-proven` (or inspect its rules with `-v`) to verify it formally.

   ```bash
   # Explore a hard machine with a 10-second wall-clock cap
   python3 -O Iterated_Quick_Sim.py ../Machines/3x4-a14 -n 2 --max-loops=150000 --time-limit=10 --no-strict-proven
   ```

### Step 3: Export & Independently Verify Proof Certificates
Every decided run (`HALT`, `UNDEFINED`, or `INF_REPEAT`) can export a self-contained JSON certificate, which `verify_cert.py` checks independently against the raw Turing machine transition table:

```bash
# 1. Run with --strict-proven and export a certificate
python3 -O Iterated_Quick_Sim.py 1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB \
  -n 1 --no-motif-rle --strict-proven --export-cert=bb53_formal.json

# 2. Independently verify concrete steps, finite rule replays, score equality,
#    AND non-circular formal induction metadata on all transfinite rules
python3 -O verify_cert.py bb53_formal.json --strict-replay --require-formal
```

`--tnf <TNF>` pins verification to an expected machine string, and `--replay-timeout=<sec>` bounds each replay (default `20`).

What `verify_cert.py` enforces:
- **Machine binding**: Re-simulates the certificate's concrete segment from blank tape against `tm_tnf` and checks its exact endpoint. The segment is up to 64 raw steps for transfinite runs; for decided runs with no prover events it covers the full recorded step count, capped at 100,000.
- **Finite rule replay (`--strict-replay`)**: Instantiates and replays every trace-used `Diff_Rule`, `General_Rule`, and `Iterated_Rule` directly on `tm_tnf`.
- **Score integrity**: Checks exact algebraic equality between `terminal.final_config` and `outcome.nonzeros` / `outcome.span`.
- **Formal transfinite soundness (`--require-formal`)**: Verifies that every used `Level-ω` and `Level-(ω+1)` rule — and transitively every `Level-(ω+1)` rule's inner `Level-ω` rule — carries `proof_status == "PROVEN_BY_INDUCTION"`, `symbolic_step_verified == True`, and `non_circular == True`, with zero heuristic trace events. It then re-runs the simulation twice and trusts neither the trace nor those fields: once with the certificate's recorded prover configuration (which must use **zero** heuristics) and once with `strict_proven=True` (which must reproduce the same outcome). Classification therefore cannot be laundered by deleting trace events or `num_uses`.

### Step 4: Scan Large Machine Lists in Parallel (`Iterated_Batch.py`)
Use `Iterated_Batch.py` to screen hundreds or thousands of TNF holdouts across multiple cores. Each worker is supervised by a cross-platform parent watchdog so a pathological machine can never hang your sweep:

```bash
# Candidate-hunting sweep (heuristic prover, auto block size, 4 workers, 2s per-TM cap)
python3 -O Iterated_Batch.py machines.txt results.tsv --workers 4 --block-size 0 --max-loops 10000 --time-limit 2.0 --no-strict-proven

# Formal-proof-only sweep outputting JSONL (strict is the default)
python3 -O Iterated_Batch.py machines.txt results.jsonl --workers 4 --strict-proven --format jsonl
```

### Step 5: Use IQS from Python (Programmatic API)
`run_iterated_sim()` returns `(sim, cert)` with a full verifiable certificate by default and automatically scopes global flags (such as `Iterated_Expression.ALLOW_MOD_ITERATED`) so runs never leak state into each other. `create_default_iterated_options()` now defaults `strict_proven=True`; set `opts.strict_proven = False` only when you deliberately want heuristic candidate-hunting behavior.

```python
import IO
import Iterated_Quick_Sim as IQS
from verify_cert import verify_certificate

tnf = "1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB"
tm = IO.get_tm(tnf)

opts = IQS.create_default_iterated_options()
opts.strict_proven = True
opts.motif_rle = False
opts.exp_zero_exponents = True   # enable zero-exponent rules (Level >= 3)
opts.exp_mod_iterated = True     # enable modular iterated arithmetic (auto-restored on exit)
opts.max_loops = 10_000
opts.print_final = False

sim, cert = IQS.run_iterated_sim(tm, block_size=1, back=True, options=opts, tm_tnf_override=tnf)
summary = verify_certificate(cert, expected_tnf=tnf, strict_replay=True, require_formal=True)
print(sim.op_state, summary["proof_classification"])
```

---

## 3. Common CLI Flags (`Iterated_Quick_Sim.py`)

| Flag | Default | Description |
| ----- | ----- | ----- |
| `-n <N>` / `--block-size=<N>` | auto | Force macro block size `N >= 1` (`-n 0` exits `2`; omit `-n` to use `--auto-block-size`). |
| `--no-auto-block-size` | off | Fall back to legacy `Block_Finder` instead of the ordinal block-size selector. |
| `--strict-proven` | on | Reject all heuristic rules and witness extrapolations; allow only formally proven finite rules and non-circular inductive proofs (`PROVEN_BY_INDUCTION`). |
| `--no-strict-proven` | — | Allow heuristic extrapolation for candidate hunting (the old default). |
| `--iterated-level=<L>` | `max` | Ordinal prover level: `0`–`5` or `none`, `base`, `exp`, `iterated`, `omega`, `omega+1`, `max`. |
| `--max-loops=<N>` | `200000` | Maximum simulation loops (`0` = unlimited). |
| `--time-limit=<sec>` | `0` | Wall-clock time limit in seconds (`0` = unlimited; exits with code `7`). |
| `--max-exp-depth=<N>` | `2000` | Maximum nested `ExpInt` tower depth. |
| `--max-exp-terms=<N>` | `100000` | Maximum recursive `ExpInt` terms before stopping with `EXPRESSION_TOO_COMPLEX`. |
| `--json` | off | Emit a single-line JSON summary to stdout (includes `steps`, `steps_exact`, `nonzeros`, `span`, `proof_classification`, and rule counts). |
| `--no-steps` | off | Skip step-count tracking (much faster on giant machines; sets JSON `steps` to `null`). |
| `--no-motif-rle` | off | Disable multi-block motif compression `(A B C)^N` (recommended for `BB(5,3)`). |
| `--no-inductive` | off | Disable the heuristic structural-induction lemma prover. |
| `--export-cert=<path>` | none | Export a JSON proof certificate on decided outcomes. Pass `--export-partial-cert` to export undecided runs. |
| `--latex` | off | Print a compact LaTeX formula for an `ExpInt` score; other score types print a one-line note instead. |
| `--version` | off | Print IQS version (`1.0.23`) and exit. |
| `-q` / `--quiet`, `-v` / `--verbose` | off | Quiet or verbose simulator/prover output. |

### Tips for Hard Machines
- **Try block sizes `1`, `2`, `3`, `4` (or let `--auto-block-size` pick)**: Some `3×4` machines only expose their Ackermann structure at `-n 2`, while `BB(3,5)`, `BB(3,6)`, and `BB(5,3)` work best at `-n 1`.
- **Pass `--no-steps` for huge `f_ω` / `f_{ω+1}` machines** if you only need halting and tape score (`nonzeros`), since step-count arithmetic can dominate memory/time.
- **Pass `--no-motif-rle` if motif compression interferes** with a machine's native `Level-(ω+1)` unwind loop (as on `BB(5,3)`).

---

## 4. Reference Machines & Expected Outcomes

| Machine | Command (`Code/`) | Classification |
| ----- | ----- | ----- |
| **`BB(5,3)`** (`f_{ω+1}`) | `python3 -O Iterated_Quick_Sim.py 1RB1LC1RA_1LA2LC1RB_1LB1LD2LC_2RE2LD1RA_1RZ2RE1RB -n 1 --no-motif-rle --strict-proven` | **`FORMAL_INDUCTIVE_PROOF`** (`Level-(ω+1)`) |
| **`BB(3,5)`** (`f_{ω+1}`) | `python3 -O Iterated_Quick_Sim.py 1RB2RA1LA3LA4LB_2LB2RC4LA2LA1RB_1RZ2RC3RB2LB1LB -n 1 --strict-proven` | **`FORMAL_INDUCTIVE_PROOF`** (`Level-(ω+1)`) |
| **`BB(3,6)`** (`f_{ω+1}`) | `python3 -O Iterated_Quick_Sim.py 3LB3RA2RB1LA4RA0LC_4RA2RA3LB1LC5RC5RB_1RZ4LB3RB1LC1RB2LA -n 1 --strict-proven` | **`FORMAL_INDUCTIVE_PROOF`** (`Level-(ω+1)`) |
| **`3x4-t2048`** | `python3 -O Iterated_Quick_Sim.py ../Machines/3x4-t2048 --strict-proven` | **`FORMAL_INDUCTIVE_PROOF`** |
| **`10x2-Green`–`15x2-Green`** | `python3 -O Iterated_Quick_Sim.py ../Machines/15x2-Green -n 2 --strict-proven` | **`FORMAL_INDUCTIVE_PROOF`** |
| **`BB(7)`** | `python3 -O Iterated_Quick_Sim.py 1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB --no-steps` | `HEURISTIC_EXTRAPOLATION` (`structural=2`) |
| **`7x2-a11-Pavel`** | `python3 -O Iterated_Quick_Sim.py ../Machines/7x2-a11-Pavel -n 6 --max-loops=100000` | `HEURISTIC_EXTRAPOLATION` (`omega=1, compositional=0`) |
| **`3x4-a14`** | `python3 -O Iterated_Quick_Sim.py ../Machines/3x4-a14 -n 2 --max-loops=150000` | `HEURISTIC_EXTRAPOLATION` (`omega=1, omega+1=9`) |

---

## 5. Exit Codes (`Iterated_Quick_Sim.py`)

| Exit Code | Outcome | Meaning |
| ----- | ----- | ----- |
| `0` | `HALT` / `UNDEFINED` | Decided halting (including reaching an undefined transition, matching Busy Beaver / bbchallenge convention) |
| `6` | `INF_REPEAT` | Decided non-halting (proven infinite) |
| `3` | `OVER_LOOPS` / `LOOPCAP` | Undecided: reached `--max-loops` (pass `--max-loops=0` for unlimited) |
| `4` | `EXPRESSION_TOO_COMPLEX` | Undecided: hit `--max-exp-depth` or `--max-exp-terms` complexity limit |
| `7` | `OVER_TIME` | Undecided: reached `--time-limit` wall-clock cutoff |
| `2` | Invalid Arguments | CLI usage error (missing/empty machine argument, invalid flag or level) |
| `1` | Runtime Error | Unexpected internal error |

---

## 6. Running the Test Suite & Changelog (`v1.0.23`)

Run the full test suite (36 files, 408 tests) from `Code/`:

```bash
python3 -O -m unittest discover -s . -p "test_*.py"
```

### Updated in `v1.0.23`
1. **Upstream sync**: merged all `sligocki/busy-beaver` `main` changes after `ed839366` through `6aa0e12` into IQS — the `Features.py` feature-flag system, the rewritten `Benchmark.py` plus `Benchmark_Worker.py`/`Benchmark_Profile.py`, faster `Exp_Int` shape hashing/normalization, `Proof_System` fail-fast caches, `_stripped`/`sum_exp_ints`, and the shared loop-budget accounting. Updated `Machines/7x2-w2` and the `benchmarks/datasets` + `truth.jsonl` data to the upstream versions.
2. **IQS compatibility**: restored IQS's user-facing loop accounting (`total_loops` excludes macro-table evaluation loops, so `-n`/`--max-loops` and exported certificates keep their old numbers); mapped the legacy `exp_zero_exponents`/`exp_mod_iterated` flags back to upstream's split `zero_exponents_start`/`zero_exponents_end`/`mod_iterated`; kept `Diff_Rule(..., level=...)` working; kept `divmod` restricted to divisor 1; restored the `modifiers`/`plus_const_blocks` benchmark preset; fixed `--exp-zero-exponents` conflict detection, made `-F`/`--feature` choices win over the legacy defaults, recorded the resolved feature flags in exported certificates so `--strict-replay` round-trips them, and made the removed `--max-steps-in-block`/`--max-steps-in-backsymbol` caps warn instead of silently doing nothing.
3. **Bug fixes**: `Exp_Int._max_exp_term` no longer crashes when an ordinal (`ω`) exponent shape is compared with a finite one — this was crashing tape span evaluation on transfinite machines; `verify_cert` now agrees with the restored loop counts.
4. **Version**: `IQS_VERSION`, `pyproject.toml` and the README are now `1.0.23`; the verifier still accepts `1.0.21.x`/`1.0.22.x` certificates. Full suite: **408 tests, all passing**.
5. **Motif zero-min edge soundness**: a limited motif rule could consume an omitted zero-min block by position even when the real tape had a plain fragment of that motif at the boundary (e.g. a `(1 0)` rule meeting `1^2`). That produced false `UNDEFINED`/`HALT` outcomes for two BB(6) holdouts under default `motif_rle=True` and `--strict-proven`, and their false certificates replayed. `_prepare_tape_for_rule` now refuses such an insertion, and `apply_diff_rule` also requires actual/rule symbol alignment. Both holdouts now survive 200,000 loops, and their old certificates fail strict replay. The BB(3,5) regression still halts at 2,833 loops instead of the old 2,617-loop shortcut.
6. **Fail-closed verifier defaults**: `verify_cert.py` now runs independent replay and requires formal induction proofs by default. Use `--allow-heuristic` for heuristic certificates, `--no-strict-replay` for structural-only checks (not recommended), and `--allow-partial` to inspect undecided certificates without the formal gate. Unreplayed formal declarations are reported as `UNVERIFIED_FORMAL_CLAIM`; `proof_verified` is separate from structural `verified`/`structural_verified`.

### Fixed in `v1.0.22`
1. **Malformed `macro_config` crashed the verifier (`verify_cert.py`)**: a certificate with `"macro_config": null` raised an uncaught `AttributeError: 'NoneType' object has no attribute 'get'` instead of a verification failure. `_macro_config()` now normalises a missing/null config to the documented defaults and rejects any other non-object type with `CertVerificationError`; the CLI also reports any residual unexpected exception as `VERIFICATION FAILED` (exit `1`) rather than a traceback.
2. **`Benchmark.py --preset-group modifiers` crashed (`Benchmark.py`)**: the group listed a `plus_const_blocks` preset that was never defined, so `run`/`matrix` aborted with `KeyError: 'plus_const_blocks'`. The preset is now defined, and `_resolve_config_names()` reports unknown group entries with the list of valid names instead of a bare `KeyError`.
3. **Test suite was red on Windows (`test_Enumerate.py`)**: the goldfile test shelled out to `python3` and `diff`. On Windows `python3` is usually the Microsoft Store alias (`Python was not found`), so no output file was produced and `diff` returned `2`. The test now uses `sys.executable` and compares the two files in Python, making the suite green on Windows as well as Linux/macOS.
4. **Meaningless regression assertion (`test_IQS_bugfixes.py`)**: one assertion compared `safe_lower_bound(c_frac)` with itself (`0 if v is None else safe_lower_bound(c_frac)`, where `v` was never `None`). It now asserts a real lower bound.
5. **`--latex` dumped non-LaTeX for symbolic scores (`Iterated_Quick_Sim.py`)**: on `SymLinearCombo`/`F_Omega` scores the flag printed the whole `str()` of the expression (tens of thousands of characters, with Unicode `λ`/`ω`). It now prints LaTeX only for compact `ExpInt` scores (≤300 characters, no `λ`) and a one-line note with the compact approximation (`~ f_ω(…)`) otherwise. The default `--max-print-chars` is now 300 as well, so the normal `Nonzeros`/`Span` lines show the number plus a character count instead of the full lambda expression; pass `--max-print-chars 10000` for the old full dump.
6. **Version**: `IQS_VERSION` and `pyproject.toml` are now `1.0.22`; `prover_version` accepts the three-component `1.0.22` form and still accepts existing `1.0.21.x` certificates.
7. **Version checks are no longer circular (`test_IQS_1_0_22.py`)**: the seven per-release tests that compared `IQS_VERSION` with a hard-coded literal are gone. One consistency test now requires `IQS_VERSION`, `pyproject.toml`, the README heading, `--version`, `--json`'s `version`, and the `prover_version` of a freshly exported certificate to agree — and that certificate must pass `--strict-replay --require-formal`.
8. **`apply_linear_rule` crashed on symbolic blocks (`Macro/Iterated_Proof_System.py`)**: the rule application tested `isinstance(..., Algebraic_Expression)`, but the module is imported as `ae`, so valid machines at `-n 2` died with `NameError: name 'Algebraic_Expression' is not defined`. It now uses the imported `Expression` base class. Found by the BB(3,4) A2-hole scan; regression test in `test_IQS_1_0_22.py`.
9. **`~f_ω(k)` regressed below the deepest level the run applied (`NatExpr.approx_str`) — FIXED**: on the BB(3,4) champion `1RB3LB1RZ2RA_2LC3RB1LC2RA_3RB1LB3LC2RC`, IQS printed `~f_ω(6)` (and wobbled between `f_ω(6)` and `f_ω(11)` depending on `--max-loops`), although the published score is `(2 ↑^15 5) + 14`, i.e. level **15** (Sligocki/Ligocki; Coq-verified by loader3229). The prover really does push `k=15` through an `f_ω(15, …)` rule (loop 29,607), but a later acceleration rebuilds the score from a fresh local counter `k≈5` and overwrites the level-15 stage, so the final ordinal tag under-reported the level. Since `f_k` applied to a value already at level `L` stays at level `max(k, L)` and tape values only grow, the deepest applied level is a sound lower bound. `Iterated_Proof_System` now records `max_omega_level` at every `F_Omega` construction (`_note_omega_expr`), and `approx_str` / `approx_and_full_str` take an `ordinal_floor` that the CLI feeds from it; `--json` reports `omega_level_floor`. The champion now prints `~ f_ω(7)` at 10k loops, `~ f_ω(15)` at 50k, and `~ f_ω(15)` at its halt — monotone, matching the published level. Compare a candidate's `~f_ω(k)` to **15**, not 6. Regression tests: `TestMonotoneOmegaLevel` in `test_IQS_1_0_22.py`.
10. **Deep power towers crashed the JSON printer (`Iterated_Quick_Sim.py`)**: a multi-million-loop nested-`10^^` machine (`1RB2LB---0RC_2LA2LB3RB0LC_2LA2RA1LB1RB`) raised `RecursionError: maximum recursion depth exceeded` in `NatExpr.approx_str` while formatting `nonzeros` — the simulation had completed, only the print path failed. `main()` now raises the recursion limit to 100,000 before running, and the same 5M-loop run returns an `OVER_TIME` JSON summary instead of crashing. Found by the BB(3,4) candidate inspection.

This release also includes the external bug-pass changes: strict integer validation for certificate fields (`bool` no longer counts as `int`), duplicate/conflicting `mod_invariant` rejection, TNF short-row and `S`-direction parity with `IO.parse_tm`, `macro_config.init_state`/`prover_level` replay fidelity, deterministic `Hidden_State` equality/hash/repr, exact `ExpInt` + `Fraction` arithmetic, zero-division guards, `divmod` remainder checks in the counter rules, DAG-memoised ordinal ranks/sort keys, and the removal of both `Admitted.` placeholders in `VerifyIterated.v` (replaced by real proofs).

### Fixed in `v1.0.22.1`
1. **Condensed status output (ported from Shawn Ligocki's `ac87672`)**: each update is now one `Loops:` row with Base/Macro/Chain/Prover/Rule shares, one reverse-ordered `Rules by level` dict (`ω+1`, `ω`, then finite levels down to 1), `FGH iters`, and only `Max Span` (no `Num Nonzeros` or current `Span`). The obsolete `Outer`/`Prover` step rows, `Iterated rules proven`, `Level-ω`/`Level-(ω+1)`, `Structural lemmas`, `Tape copies` and `Iterations` rows are gone; `Elapsed time` is now `%.3fs`. Tape repeats use `short_approx_or_full_str` (`10↑¹⁰ ...`), and the shared `Simulator.py` uses the same format. The final halt still prints `Nonzeros` and now `Max Span`.
2. **Compact machine header**: `Iterated_Quick_Sim.py` prints a Markdown transition table (≤10×10) plus the TNF string instead of the old ASCII box table; `Visual_Simulator.py` uses the same Markdown table.
3. **`Exp_Int` denominator normalization (ported from `6bb6a90`)**: `ExpTerm.normalize()` absorbs factors of `base` into the exponent, so `ExpInt.normalize()` now also cancels those factors from `denom` when they divide `const` and every term (`_exp_ge_2` keeps `exponent - 1 >= 1`), e.g. `(6 + 2^11)/2 -> 3 + 2^10`. `depth` and `bases` are now computed from the normalized terms. Regression test in `test_Exp_Int.py`.
4. **Version**: `IQS_VERSION`, `pyproject.toml` and the README are now `1.0.22.1`; the verifier accepts the four-component `1.0.22.1` `prover_version` as well as three-component and older `1.0.21.x` certificates.
5. **Legacy entry points are import-only modules**: `Quick_Sim.py` and `Enumerate.py` keep their names and public functions (`Iterated_Enumerate.py` and the test suite import `Enumerate`; `Quick_Sim.py` remains importable for compatibility), but running either directly now exits `2` with `Wrong script -- run Iterated_Quick_Sim.py for the Iterated version.` / `Wrong script -- run Iterated_Enumerate.py for the Iterated version.` Their behaviour under `import` is unchanged.
6. **Max-span tracking (ported from `8e45782`)**: `Macro/Simulator.py` now keeps a single `_cur_span`/`_max_span` pair and uses `cmp_expr` so an incomparable new span wins. The read-time fallback and duplicated `_cur_tape_size`/`_max_effective_tape_size` tracking are gone; `Iterated_Quick_Sim` only supplies a conservative lower-bound fallback if the arithmetic itself fails. `test_condensed_cli_output` now asserts the BB(5,3) `Max Span` is non-zero.

### Local fix (`v1.0.22`, post-release)
1. **A transfinite block count crashed on a Level-(ω+1) × Level-ω product (`Macro/Rule_Func.py`)**: `Mult_Func.apply_rep` built its closed form `((a*m + c) * m^n - c) / m`. When the block count `a` is `f_ω(...)` and `m^n = 2^{f_{ω+1}(...)}`, the expression system has no product type, so it raised `IteratedExprGaveUp` ("Cannot multiply SymLinearCombo by ...") and the run exited `EXPRESSION_TOO_COMPLEX`. The affine map `x -> coef*x + const` applied `num_reps` times is the same function exactly, so `apply_rep` now falls back to `Iterated_Expression(self.expr, self.var, a, num_reps)` when the closed form cannot be built. Found on the BB(3,5) machine `4RB3RA1LC2RB1RZ_3LC3LA4LA2RB3LB_3RA1LA3LC2RC4LB`, which now halts at 2,617 loops with `~ f^(f_ω(5))_ω(f^2_ω(5))` instead of failing at 2,609. Regression tests: `TestTransfiniteMultFunc` in `test_IQS_1_0_22.py`.
2. **`exp_int` hung on base 0 or 1 (`Exp_Int.py`)**: `exp_int(1, n)` and `exp_int(0, n)` built an `ExpTerm` whose normalization never terminates, so any caller hung (a `Mult_Func` with `coef=1` reached it through `apply_rep`). Both bases now return immediately, and `Mult_Func.apply_rep` handles `coef=1` as the additive map `x -> x + const` (`a + n*const`), while `coef=1` with a negative constant is rejected instead of dividing by zero. The closed form's `m_n` construction, product and final division all fall back to the iterated form when the expression system gives up (including the ExpInt depth cap, which used to abort a run at `exp_int`). Tests: `TestExpIntTrivialBases`, `test_mult_func_coef_one_is_additive`, `test_mult_func_coef_one_negative_const_rejected`, `test_mult_func_depth_cap_falls_back`.
3. **Symbolic tape arithmetic escaped the score fallback (`Macro/Tape.py`)**: `Chain_Tape.get_nonzeros`, `get_span` and `get_macro_size` caught only `ExpIntGaveUp`, so an `IteratedExprGaveUp` from `symbol_value * block_count` propagated out of the tape (the CLI's own override caught it and set `score_exact: false`, but direct tape users crashed). All three now catch both, and `_safe_big_interval_sum` keeps a lower bound when a term has no `BigInterval` form. The fallback now sets `score_is_fallback` on the tape and `Iterated_Simulator` propagates it, so `--json` reports `score_exact: false` instead of claiming an understated score is exact. Tests: `TestTapeSymbolicArithmeticFallback`, `TestSimScoreFallbackFlag`.

### Local fix (`v1.0.21.11`, CR-10)
1. **`--require-formal` is now replay-backed (CR-10)**: the 1.0.21.11 gate could be laundered by *deleting* evidence rather than editing it — removing the `omega_rule` / `omega_plus_1_rule` trace events (and optionally the rule lists) while setting `num_uses = 0` left `heur_*=0` and skipped the strict replay, so a heuristic certificate verified as `FORMAL_INDUCTIVE_PROOF` (rc=0). `--require-formal` now always runs the recorded-config replay and requires zero heuristic usage, then runs a strict_proven replay that must reproduce the outcome. A strict-replay failure in that mode is reported as `--require-formal failed: strict_proven replay did not reproduce the outcome: ...`.
2. **`classification_basis` in the summary**: `REPLAY_VERIFIED` when `--strict-replay` or `--require-formal` actually replayed, `TRACE_DECLARED` otherwise. Plain structural verification (without replay) reports the declared class but never implies it was checked; since v1.0.23 an unreplayed formal declaration is reported as `UNVERIFIED_FORMAL_CLAIM`. Certificates with an undecided outcome (`RUNNING`, `OVER_LOOPS`, ...) now report `proof_classification: "UNDECIDED"` instead of claiming a formal or heuristic proof of an outcome that was never decided.
3. **`--replay-timeout` must be > 0**, and conflicting-flag detection stops at the `--` terminator.

### Fixed in `v1.0.21.11`
1. **Closed formal-classification laundering & decoupled replay config from `--require-formal` (`verify_cert.py`, `Iterated_Quick_Sim.py`) (CR-8, H-5)**:
   - `build_proof_certificate()` records the prover configuration (`strict_proven`, `exp_zero_exponents`, `exp_mod_iterated`, `inductive`, `motif_rle`) in `macro_config`.
   - `verify_cert.py` derives `Level-ω` / `Level-(ω+1)` usage directly from `execution_trace` (rejecting under-reported `num_uses = 0`), replays using the recorded `macro_config` (so heuristic certs fail `--require-formal` with the accurate `certificate is heuristic` error rather than a false replay mismatch), and verifies `--require-formal` transfinite proofs via an actual `strict_proven=True` replay so self-reported booleans cannot launder heuristic proofs.
2. **Replayed partial/undecided certificates under `--strict-replay --allow-partial` (`verify_cert.py`) (CR-9)**:
   - End-to-end replay now runs for `RUNNING`/`OVER_LOOPS` certificates as well, rejecting fabricated terminal tapes and scores like `ExpInt("999999")`.
3. **Closed optional-field bypasses, input mutation, bool Const, and CLI abbreviation conflicts (M-9, M-10, M-11, L-13, CO-21, CO-22, CO-23)**:
   - Required `prover_version` (forward-compatible `^1\.0\.(\d+)\.\d+$` with minor `>= 21`), `outcome.steps` (key required, `null` allowed when step tracking is off), and `final_config.direction ∈ {0, 1}`; rejected boolean `Const(true)` values; eliminated caller dict mutation (`_ord_key` stored in local side table).
   - Made conflicting-flag detection prefix-aware so `--motif --no-motif-rle` exits `2`; documented `-n 0` rejection in CLI table.
   - Safe optimizations: fail-fast end-to-end replay before per-rule replay, and new `--replay-timeout` flag (default `20.0`s).

### Fixed in `v1.0.21.10`
1. **Exact alpha-normalized value, tape, steps, and `inf_reason` verification in `verify_cert.py --strict-replay` (CR-6, CR-7, H-4, M-8, CO-1, CO-10, CO-11, CO-12)**:
   - `_replay_end_to_end()` now compares exact alpha-normalized values for `nonzeros`, `span`, `steps`, and the full terminal tape arrangement (`direction`, `left`, `right` block sequences and counts) across all expression types (`Const`, `ExpInt`, `Iterated_Math`, `SymLinearCombo`, `F_Omega`, `F_Omega_Plus_1`).
   - Derived the replay loop budget from the trace (`terminal.loop_num + sum(finite_rule.num_loops)`) and verified `sim.num_loops <= terminal.loop_num + 16`, closing the `RUNNING -> HALT` `ExpInt("1")` forgery (`CR-7`, `M-8`).
   - Kept end-to-end replay active for decided outcomes (`HALT`, `UNDEFINED`, `INF_REPEAT`) even when `--allow-partial` is passed (`H-4`).
   - Validated `outcome.inf_reason` against the actual `io_pb2.InfReason` enum and matched it against the replay's `sim.inf_reason` (`CO-10`); validated `prover_version` against `^1\.0\.21\.\d+$` (`CO-1`).
2. **Parser & CLI polish (L-12, CO-3, CO-4)**:
   - Restored lenient short-row `---` padding in `IO/TM_Record.py` (so `1RB---_---` parses cleanly again) while preserving strict symbol-range and syntax validation (`M-5`).
   - Rejected `-n 0` / `--block-size=0` (`CO-3`) and contradictory flag pairs like `--motif-rle --no-motif-rle` (`CO-4`) with exit code `2`.
   - Re-exported all 7 bundled certificates in `certs/` cleanly with `v1.0.21.10` metadata (`motif_rle`, `trace_truncated`, `prover_version`).

### Fixed in `v1.0.21.9`
1. **End-to-end deterministic replay in `verify_cert.py --strict-replay` (CR-4, CR-5)**:
   - Under `--strict-replay`, `verify_cert.py` independently replays `tm_tnf` from blank tape within the certificate's recorded loop budget (`total_loops`) and verifies that the derived outcome status (`HALT` / `UNDEFINED` / `INF_REPEAT`) and terminal scores (`nonzeros`, `span`) match the certificate.
   - Closes both bypass classes: relabelling `HALT -> INF_REPEAT` with a modified state string and free-text `inf_reason`, and grafting fake `(Z,0)` + `Const(10^6)`/`Const(10^12)` terminals onto `HALT` or `RUNNING` certificates.
2. **Fixed self-verification for `UNDEFINED` and `INF_REPEAT` certificates (H-3)**:
   - `build_proof_certificate()` records `motif_rle` in `macro_config` and the structured `io_pb2.InfReason` enum name in `outcome.inf_reason` for `INF_REPEAT` runs.
   - `verify_cert.py` accepts the simulator's `(Z,...)` terminal encoding on `UNDEFINED` runs (while requiring `---` in `tm_tnf`), restricts `outcome.inf_reason` to valid `InfReason` enum names, and verifies all three decided outcomes (`HALT`, `UNDEFINED`, `INF_REPEAT`) end to end.
3. **Strict boolean rejection on `loop_num` (CO-9)**:
   - Applied `_strict_int()` to trace event `loop_num` fields so `loop_num: true` is rejected with `CertVerificationError`.

### Fixed in `v1.0.21.8`
1. **Closed certificate status-relabelling and terminal-grafting forgeries (`verify_cert.py`) (CR-2, CR-3)**:
   - Derived and enforced terminal status directly from `tm_tnf` and `terminal.final_config`: `HALT` requires a halting (`*Z`) transition in `tm_tnf` and a halted `Z`/`Z>`/`<Z` terminal config; `UNDEFINED` requires a `---` transition and a non-halted config; `INF_REPEAT` requires a non-halted config and an infinite-repeat witness. Relabelling *both* `outcome.status` and `terminal.status` on a `HALT` cert to `INF_REPEAT` or `UNDEFINED` is now rejected.
   - Chained concrete-only runs (`concrete_segment` halt/nonzeros must match `outcome`) and transfinite runs (a `Level-ω`/`Level-(ω+1)` proof cannot terminate in a grafted trivial finite `Const(1)` tape).
2. **Hardened verifier schema validation & duplicate-event checks (`verify_cert.py`) (M-6, M-7, CO-6)**:
   - Added upfront `_validate_cert_schema()` rejecting malformed field types (`AttributeError`/`TypeError`/`ValueError` now convert cleanly to `CertVerificationError`, including `block_size: true`), and caught `AttributeError` in CLI `main()`.
   - Rejected duplicate trace events across all event kinds (`concrete_segment`, `finite_rule`, `omega_rule`, `omega_plus_1_rule`), including `+1 loop` consecutive transfinite duplicates and `finite_rule` counts exceeding `rule.num_uses`.
3. **Rule export completeness & CLI polish (H-2, L-7, L-10, L-11, CO-5, CO-8)**:
   - Pinned trace-referenced rules in `Iterated_Proof_System._trace_pinned_rules` when `record_trace=True` so `export_rule_hierarchy()` never drops cited rules.
   - Added `trace_truncated` to `--json` output (`L-10`); rejected non-finite `--time-limit` (`nan`/`inf`, `L-11`); clarified CLI arity errors (`CO-5`) and lowercase-TNF messages (`CO-8`); added dedicated `test_IQS_1_0_21_8.py`.

### Fixed in `v1.0.21.7`
1. **Hardened certificate verifier (`verify_cert.py`) (CR-1, M-4, M-6, L-9)**:
   - Bound `outcome.status == terminal.status` so relabelling a halting certificate as `INF_REPEAT` (or setting terminal status to `RUNNING`) is always rejected; rejected post-terminal events and duplicate `concrete_segment` events.
   - Emitted `trace_truncated` in certificates (whenever trace or rule tables truncate) and rejected truncated certificates unless `--allow-partial` is passed.
   - Validated `macro_config.block_size >= 1` and converted malformed `final_config` indexing errors into clean `CertVerificationError` rejections (rc `1`) instead of unhandled `IndexError`.
2. **Fixed Windows cp1252 console corruption (H-1)**:
   - CLI `main()` now reconfigures `stdout`/`stderr` to UTF-8 (`encoding="utf-8", errors="strict"`) first so `↑` and `ω` render cleanly instead of silently turning into `?` under `PYTHONIOENCODING=cp1252`.
3. **Fixed prover accounting, determinism, TNF parsing, and CLI validation (H-2, M-1, M-2, M-3, M-5, L-1..L-8)**:
   - Fixed `_phase_checkpoints_slots` leak on compositional fire (`M-1`), reset `_past_configs_blocks` at the Collatz clear site (`M-2`) and removed the duplicate reset (`L-8`), and reset `Algebraic_Expression.Variable.num_vars = 0` per `run_iterated_sim()` call so repeated in-process runs produce identical binder names and score strings (`M-3`).
   - Replaced `assert`-only TNF checks in `IO/TM_Record.py` with explicit `ValueError` validation (consistent row widths, declared output symbols, no whitespace) and caught bad/lowercase/control-char TNF arguments cleanly in CLI `main()` with exit code `2` (`M-5`, `L-3`, `L-4`).
   - Rejected negative `--max-loops` / `--time-limit` / `--block-size` and non-positive `--max-exp-depth` / `--max-exp-terms` with exit code `2` (`L-2`); printed a clear stderr note when `--export-cert` is skipped on an undecided run without `--export-partial-cert` (`L-1`); added dedicated `test_IQS_1_0_21_7.py` (`L-6`).

### Fixed in `v1.0.21.6`
1. **Eliminated unbounded RAM growth on growing-tape / chaotic / sweep workloads (EC-1 / H-3)**:
   - Interned `(symbol, 1)` and `(symbol, -1)` tuples in `Macro/Proof_System.py` (`_SYM_ONE_CACHE` / `_SYM_INF_CACHE`), added `__slots__` to `Past_Config`, enforced a total-block budget (`_past_configs_blocks <= 400_000`) on `Proof_System.past_configs`, and changed its eviction check from `elif` to a standalone `if` so hot-path recurrences can never bypass eviction.
   - Added a total-slot budget (`_phase_checkpoints_slots <= 64_000`, max `1,024` keys) to `Iterated_Proof_System._phase_checkpoints` and bounded rule/lemma tables (`omega_rules`, `omega_plus_1_rules`, `all_rules_ordered`, `finite_skeletons`, `omega_super_steps`, `structural_lemmas`, `_proven_delta_loops`).
   - Replaced `clear()`-when-full eviction on bounded caches (`_GK_10_CACHE`, `_CONST_TOWER_CACHE`, `_SYM_ONE_CACHE`, `_SYM_INF_CACHE`, `_proven_delta_loops`) with oldest-25% FIFO batch eviction (M-3).
2. **Fixed `--json` silent exit 1 on Windows consoles with transfinite counts (H-1) & added metadata flags (L-5)**:
   - Switched `--json` output to pure ASCII (`ensure_ascii=True`) and reconfigured CLI `stdout`/`stderr` with `errors="replace"` so Unicode symbols (`ω`, `↑`) never raise `UnicodeEncodeError` on Windows `cp1252`.
   - Added `compute_steps` and `score_exact` fields to `--json` output and guarded `steps_exact` against giant-int serialization stalls.
3. **Hardened score accounting, trace eviction, exit codes, and tests (H-2, M-1, M-2, M-4, M-6, L-1, L-3, L-4, L-6)**:
   - Narrowed `get_nonzeros()`, `get_span()`, and `_update_tape_size_record()` exception handlers so `MemoryError`/`RecursionError` always propagate (never silently returning a fallback score).
   - Fixed `_append_trace_event()` so trace eviction never duplicates events or drops transfinite events, and sets `trace_truncated = True` when eviction occurs.
   - Mapped undecided `RUNNING` exits to `OVER_LOOPS` (exit code `3`) instead of colliding with `1` ("Runtime Error"); reset `Tape.Chain_Tape.num_copies` per run; replaced truncated-string comparison in `format_iteration_count()`; fixed tautological version assertions in `test_IQS_1_0_21_4.py`.
   - Note on API vs. CLI defaults (M-5 / C-2): `create_default_iterated_options()` keeps conservative programmatic defaults (`auto_block_size=False`, `motif_rle=False`, `max_loops=10_000`) for API backward compatibility, while CLI `main()` defaults to `--auto-block-size`, `--motif-rle`, and `--max-loops=200_000`.

### Fixed in `v1.0.21.5`
1. **Eliminated the unbounded ~15 GB RAM explosion (OOM fix)**:
   - Capped `NatExpr.expr_str()` at `MAX_EXPR_STR_CHARS = 250_000` by computing the exact $O(\text{DAG})$ expanded length via `_str_or_len(value, compute_len=True)` before allocating, returning an approximate summary (`... (_truncated_len=N_)`) instead of materializing multi-gigabyte strings from shared `ExpInt`/`Iterated_Expression` DAGs during certificate generation or logging.
   - Replaced all 5 unbounded `str(terms)` comparisons in `Macro/Iterated_Proof_System.py` with direct structural equality (`terms == terms`).
   - Bounded module-level caches (`Big_Interval._GK_10_CACHE` and `Iterated_Expression._CONST_TOWER_CACHE` at `4_096` entries) and per-run prover tables (`Iterated_Proof_System._phase_checkpoints` at `8_192` with unconditional oldest-key eviction, `_comp_fire_history` at `64`, and `trace_events` at `50_000` while preserving transfinite events).
2. **Eliminated the last `ALLOW_MOD_ITERATED` global state leak**:
   - Scoped `Iterated_Expression.ALLOW_MOD_ITERATED` inside `try ... finally:` in `verify_cert.py`'s `_try_run()` (and added `addCleanup` guards in `test_Iterated_Quick_Sim.py`), so `test_mod_disabled_by_default` and `test_verify_certificate_does_not_leak_allow_mod_iterated` pass both in isolation and in the full combined test suite.
3. **Restored `test_10x2_graham_proves_omega_and_omega_plus_1_and_verifies` parity**:
   - Kept `create_default_iterated_options()` defaults (`auto_block_size = False`, `motif_rle = False`) aligned with the programmatic API contract while CLI `main()` continues to default to `--auto-block-size` and `--motif-rle`.

### Fixed in `v1.0.21.4`
1. **Fixed `run_iterated_sim()` returning empty `{}` certificates** by restoring `record_trace = True` in `create_default_iterated_options()` (fixing programmatic API parity and all 5 certificate-verification test errors).
2. **Added `steps` and `steps_exact` fields to `--json` output** so JSON summaries can score halting Busy Beaver runs directly.
3. **Eliminated `Iterated_Expression.ALLOW_MOD_ITERATED` global state leakage** by scoping save/restore inside `try ... finally:` across `run_iterated_sim()`, `main()`, and `run_inductive_sim()` (fixing `test_mod_disabled_by_default`, `test_motif_touch_tracking_no_false_halt`, and `test_regression_ack34`).
4. **Fixed empty-string TM argument handling**: `""` now exits cleanly with code `2` and a clear usage message instead of raising `PermissionError: '.'`.
5. **Aligned documented exit codes** (`2` for invalid CLI arguments, `1` for unexpected runtime errors) and rewrote `README.md` as a practical step-by-step usage guide.