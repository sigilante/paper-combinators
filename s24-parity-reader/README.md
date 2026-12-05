# S24: Pure S Counts Mod 2 and Keeps Reading

`main.tex` is the paper; `make` builds `main.pdf` with latexmk. This file gives the status of each
claim and says how to run the check script.

## Status of the claims

| Claim | Status |
|---|---|
| Theorem 1 (first arrivals of `K` on `(de)^n`, `(de)^n e`, `ee`, `ed`, `de`; gaps 12/11 and 49/18, all n >= 2, pure-S tail of at least six entries) | Lean: `ParityReader.parity_reader_hr` |
| Lemma 3 (bridge: the marker run is head reduction; first arrival) | Lean: `Run.terms`, `Run.firstK` |
| Lemma 4 (`d` is read in one step and swaps the top two entries) | By hand (two lines) |
| Example 5 (the `e` read from the odd pattern: 11 steps, ends at an odd instance with x0 replaced by x0[eK/K]) | Gap 11: Lean (`probes_odd`); the end state: by hand, from the displayed 11-step trace |
| Lemma 6 (closure of `d e d e` on both patterns) | Lean, kernel evaluation with free variables: `closure_even`, `closure_odd` |
| Lemma 7 (probes `e`, `ee`, `ed`, `de` on both patterns) | Lean: `probes_even`, `probes_odd` |
| Lemma 8 (bases n = 2, 3) | Lean: `base_even`, `base_odd` |
| Theorem 9 (frame model: gaps of `(de)^n`, end pattern, probes; any tail of at least six entries) | Lean: `even_state`, `odd_state`, `parity_reader` |
| Corollary 10(a) (block lengths 50/19 along `(de)^n`) | Immediate from `parity_reader_hr` (last clause) and uniqueness of first arrival; not a separate Lean declaration |
| Corollary 10(b) (odd n: every `e` of `e^k` has gap 11; then `d e` has 1, 18) | By hand, from Example 5, Theorem 9 and Lemma 7 |
| Remark 11 (the reader-less conveyor reads the parity once and stops) | By hand |
| Refutation of Conjecture 2 (no modular counting) | By hand, from Theorem 1 |
| Gap table of Section 4, n <= 40 | Computed (`check_gaps.py`); also implied by Theorem 1 |
| The d's are counted, not positions (`(de)^n e^k d e`, k <= 3, n <= 12); `e^k` after even n, k <= 6 | Computed (`check_gaps.py`) |
| `Z_2` in the transition monoid of the class automaton (prefixes <= 8, probes <= 3) | Computed by research scripts, not distributed |
| Apparently not total (bounded computation only): `(de)^n d d e` not finished within 10^5 steps (n = 2..5) | Computed (`check_gaps.py`); 4 x 10^5 for n <= 8 by research scripts |
| No feedback (1,560 runs with closed bases of at most 6 leaves) | Computed by research scripts, not distributed |
| Searches over readers and cells of at most five leaves found no counting reader (Section 1) | Computed by research scripts, not distributed |
| Five-step reduction of `e x1 x2 x3` (Section 3) | By hand |
| Bare argument lists | Open |

Theorem numbers are those of the built PDF (one shared counter). No claim uses classical reasoning.

The Lean development is `Ski/ParityReader.lean` in lean-ski, commit `d75a8e1` on master (merge of
the `parity-reader` branch). It is not yet in a release; `\leancommit` in `main.tex` and the
`leanski` entry of `refs.bib` must be updated when it is. `Ski/Audit.lean` gates every declaration
of the module to `propext` and `Quot.sound`.

## check_gaps.py

Plain Python 3, standard library only; it shares no code with lean-ski or the research scripts.

    python3 -I check_gaps.py [NMAX] [CAP]

Defaults: NMAX 40, CAP 100,000. It runs head reduction on the concrete terms
`R (c1 (c2 (... (cL K)))) V1 ... V6` with `V1..V6` free variables (it stops with an error if one of
them reaches the head, so the result holds for every pure-S tail), and records the first step at which `K`
is at the head. It prints the gaps of `(de)^NMAX`, the probe table for 2 <= n <= NMAX, the computed
facts of Section 4, and exits non-zero if any value it prints differs from the paper. It takes under
a second and about 20 MB (log: `check_gaps-out.txt`).
