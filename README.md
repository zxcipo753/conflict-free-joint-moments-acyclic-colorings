# Joint estimates for conflict-free matchings and asymptotic acyclic colorings

Qian Peng and Peiwei Wu · December 10, 2026 · Version 2.0.0

[Read the manuscript](conflict_free_joint_moments_acyclic_colorings.pdf) · [LaTeX source](conflict_free_joint_moments_acyclic_colorings.tex) · [Lean 4 formalization](lean/CFJM/FinalTheorem.lean) · [Citation metadata](CITATION.cff)

A local law for conflict-free matchings controls assignments and vacancies in the same event, even when one assignment can cover several prescribed resources. Independent inspection at a job certifies a positive density of safe original choices before the short-cycle cutoff is fixed. These two estimates support one cycle-and-path erasure argument resolving the asymptotic acyclic edge coloring conjecture in both the ordinary-palette and arbitrary-list settings ($a'(G) \le \operatorname{ch}'_a(G) \le \lfloor(1+E)D\rfloor$), together with asymptotic acyclic total coloring ($\chi''_a(G) \le (1+E)D$), bounded-codegree Berge-acyclic hypergraph edge coloring, and exact-threshold partial list colorings / partial Latin arrays. Applied directly to packings, the law gives mixed block-inclusion and resource-vacancy bounds for dense high-girth partial designs.

The graph bound holds uniformly in graph order and list alphabet. The hypergraph results distinguish full coloring with a fixed surplus from partial coloring at list size $(r-1)D$. The section on correspondence covers gives explicit obstructions for binary pruning and unique alternating continuation. This definitive unified monograph synthesizes and supersedes our three preliminary preprints: the [ordinary acyclic edge coloring preprint](https://doi.org/10.5281/zenodo.24993822) ([version 2.0.0](https://doi.org/10.5281/zenodo.25002252)), the [matching preprint](https://doi.org/10.5281/zenodo.25000372), and the [list-coloring preprint](https://doi.org/10.5281/zenodo.25001269).

## Formal verification in Lean 4

The standalone [`lean/`](lean/) directory contains a complete, end-to-end Lean 4 formalization (`leanprover/lean4:v4.35.0`, Mathlib `56a05855ea17e0b0958f73ec801ae140b0a1679`) covering **100% of the numbered results** in the monograph:

- **Theorem 1** (`CFJM.theorem1_meta`): conflict-free matching joint inclusion/vacancy estimates, simultaneous trajectories, prefix legality, and rank-independent safe original choices.
- **Theorem 2 & Corollary 1.1** (`CFJM.theorem2_list_acyclic`, `CFJM.theorem2_ordinary_acyclic_edge`, `CFJM.corollary1_cutoff_girth`): asymptotic acyclic edge coloring from arbitrary edge lists and for ordinary palettes ($a'(G) \le \lfloor(1+E)D\rfloor$), plus cycle-length cutoffs and high-girth specialization.
- **Theorem 3** (`CFJM.theorem3_total_acyclic`): asymptotic acyclic total coloring with $\le (1+E)D$ colors (every cycle uses $\ge 4$ total colors and $\ge 3$ edge colors).
- **Theorem 4** (`CFJM.theorem4a_berge_lower`, `CFJM.theorem4b_berge_upper`): regular linear Berge-acyclic lower bound and bounded-codegree $(r-1+E)D$ upper bound.
- **Theorem 5 & Corollary 9.1** (`CFJM.theorem5a_designs`, `CFJM.corollary8_log_conf`, `CFJM.theorem5b_partial_list`, `CFJM.theorem5b_partial_latin`): complete and partite high-girth partial design laws, rooted logarithmic configurations, exact-threshold partial list coloring, and partial Latin arrays.
- **Section 10** (`CFJM.section10_prop6_cover`, `CFJM.section10_prop7_star`, `CFJM.section10_prop8_tree`): all three pairwise correspondence (DP) barrier propositions.

| Verification metric | Recorded result |
| --- | --- |
| Lean source files / total lines | `60` files / `54,058` lines (`4,144` `CFJM.*` declarations) |
| Forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `extern`) | `0` |
| Kernel axioms across all `CFJM.*` declarations | Strictly `[propext, Classical.choice, Quot.sound]` |
| Spec-Gate locks (`lean/CFJM/FinalTheorem.lean`) | Definitional `rfl` directly on Mathlib `SimpleGraph`, `Finset`, `Fintype`, `FinDist` |
| `lake --wfail build CFJM CFJM.FinalTheorem` | Exit `0`, `0` warnings (`2,426` jobs) |
| `leanchecker` / `leanchecker-paranoid` / `leanchecker --fresh` | Exit `0` (all accepted) |
| Rust external kernel `nanoda_bin` (`unpermitted_axiom_hard_error = true`) | `36,868` declarations checked, `0` typechecker errors (`11.71s`) |
| Export bundle (`leanexport CFJM.FinalTheorem`) | `7,582,969` lines (`401,556,229` B), SHA-256 `e4d554fd8495e5190b25b1a47c2359cfc08600e87f5af7d235a80d7283f11476` |

## Finite verification

The [standalone Python verifier](verify_unified_conflict_free_acyclic.py) runs 19 deterministic check groups with the Python 3.8+ standard library. Rational enumeration and integer weights check the finite probability identities. Seeded graph trials use floating-point selection probabilities. [Recorded results](verification_summary.json)

| Check | Recorded result |
| --- | --- |
| Matching parameters | 6 parameter regimes and 3 exact vacancy-partition comparisons, with binary-conflict product and signal bounds. |
| Individual legality | 3 load and convex-distance exponent regimes and 32 certificate masks. |
| Shared-vacancy tree | 78,125 outcomes, 14 selection marginals, 22 directed message probabilities and 16 + 4 product-law patterns. The excess for the unpartitioned tests is 138941/39202800. |
| List selection tree | 78,125 outcomes, 14 selection marginals, 20 directed message probabilities and 24 product-law patterns. |
| Shared-resource branch supports | 300 trees, 18,034 center pairs, including 107 vacancy pairs at distance two. |
| Graph-list branch supports | 300 trees and 27,300 center pairs. |
| Virtual inspection | 5 vertices, an incidence circuit of length 8 through the virtual factor, all 5 tape-intersection cases, and a first-return circuit of length 8. |
| Fresh attachments | Four fresh attachments preserve cycle rank 11. Reusing a color raises it to 13. The abstract conflict-star test checks 219 nested petals. |
| List parameters | 5 surplus values, outward bounds on the safe density, cutoffs divisible by 16 for paths and by 6 for short conflicts, and completion charge sums below 0.095. |
| Pin geometry | 492 cyclic, 860 fixed-end and 860 rooted-path pin patterns. |
| Alternative routes | 4 partition-size enumerations, 3 square fans, 18 incident-pair budgets, 54 additive-continuation checks, 6 vertex-flag budgets and 3 exact-length partition obstructions. |
| Two-blank tracing | 64 subcolorings of a proper coloring of $K_{2,3}$, 144 rooted cycle incidences and 114 distinct subcoloring/root tests. |
| Cycle charges | 15 simple cycles in each of 150 partial colorings of $K_{3,3}$, 573 positive fixed-pair counts and 2,992 aggregate bounds. |
| Whole-witness erasure | 11 distinct cycle edges and an 11-edge path erased, 6 arms surviving, 3 new assignments before the first shared pin. On a 16-edge Berge path with one attachment the start rule marks 4 jobs and whole-path erasure marks 17, with half-paths at all 35 incident vertices. |
| Total coloring | 24 proper three-color words from a four-color alphabet for each of lengths 3, 6 and 9, and zero for lengths 4, 5, 7 and 8. Four fresh-palette and recoloring budgets at $D=1{,}000{,}003$. |
| Berge hypergraphs | 42 forest-identity trials on TD(3,7), 3 regular examples, 192 path-exponent checks, 400 extraction positions and 7 uniformity/codegree budgets at 4 blank degrees apiece. |
| Partial lists and designs | 6 contraction regimes. The $K_{40,40}$ trial sampled 1,883 assignments, retained 1,577 and selected 93. All 1,275 used color pairs induce forests. The design tests cover 10 Pasch and 25 mitre pin sets and 8 resource partitions, including 3 small single parts. |
| Packing laws within the preceding group | The complete model has 2,100 four-block packings and 1,597 mixed events. The tripartite model has 3,024 packings and 1,486 events. The two enumerations exclude 210 and 54 Pasch configurations, respectively. |
| Correspondence barriers | 504 binary-star subsets, twisted four-edge covers of fiber sizes 4, 8 and 16, and tree extensions with branching 2, 3 and 5. |
| Variable-list samples | Three $K_{80,80}$ trials with 120-of-360 lists and three rounds. Incidence cutoffs 6 and 130 give selection counts (950, 886), (964, 916) and (996, 937). |

The five surplus examples give the following even two-blank cutoff and multiple-of-six conflict cutoff. The rounded degree examples in the JSON test list rounding and deletion slack for these parameters. The existence threshold also depends on the sampling calendar.

| Surplus | Two-blank cutoff | Short-cycle cutoff |
| ---: | ---: | ---: |
| 1 | 1,712 | 1,854 |
| 1/2 | 1,712 | 1,854 |
| 1/4 | 5,258 | 5,544 |
| 1/10 | 27,176 | 27,930 |
| 1/100 | 2,356,928 | 2,366,976 |

## Reproduction

Run the following commands from the repository root. The Python verifier's standard output must match the recorded JSON byte for byte. The Tectonic source embeds all four figures and its bibliography. The Lean 4 script runs all 6 verification stages (source audit, `lake --wfail build`, axiom check, `leanexport`, `leanchecker` / `leanchecker-paranoid`, and `nanoda_bin`).

~~~sh
OMP_NUM_THREADS=1 python3 -B verify_unified_conflict_free_acyclic.py --output - | cmp verification_summary.json -
SOURCE_DATE_EPOCH=1796860800 tectonic conflict_free_joint_moments_acyclic_colorings.tex
(cd lean && python3 check_lean.py)
shasum -a 256 -c SHA256SUMS.txt
~~~

The release PDF was built with Tectonic 0.17.0.

## Authors and license

Qian Peng is the corresponding author at qianpeng@student.unimelb.edu.au. [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript, figures, documentation and JSON files use CC BY 4.0. The Python verifier and all Lean 4 source files and verification scripts under `lean/` use the MIT License. [License terms](LICENSE)
