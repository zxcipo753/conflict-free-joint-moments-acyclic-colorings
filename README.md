# Conflict-free matchings and asymptotically optimal acyclic list edge coloring

Qian Peng and Peiwei Wu. *Conflict-free matchings and asymptotically optimal acyclic list edge coloring*. Zenodo, 2026. [Version DOI 10.5281/zenodo.25052847](https://doi.org/10.5281/zenodo.25052847).

[Manuscript](conflict_free_joint_moments_acyclic_colorings.pdf) · [LaTeX source](conflict_free_joint_moments_acyclic_colorings.tex) · [Formal statements](lean/CFJM/FinalTheorem.lean) · [Citation metadata](CITATION.cff)

For every fixed $E>0$ and sufficiently large maximum degree $D$, a simple graph has an acyclic edge coloring from arbitrary lists of $\lfloor(1+E)D\rfloor$ colors, uniformly in the order of the graph and the list alphabet. The matching law controls joint assignments and vacancies. Independent inspection gives safe original choices in one-job hosts under a summable weighted link bound. The applications include total coloring, Berge-acyclic hypergraph coloring, and dense high-girth partial designs with controlled inclusion and vacancy probabilities. Theorem 5(b) gives partial colorings from lists of size $(r-1)D$ for fixed uniformity and bounded pair codegree. For simple graphs its array specialization also has a direct proof by adjoining and then erasing fresh colors.

## Related preprints

The ordinary-palette proof used two fresh palettes. Its concept DOI is [10.5281/zenodo.24993822](https://doi.org/10.5281/zenodo.24993822). The version cited in the paper is [the published 2.0.0 record](https://doi.org/10.5281/zenodo.25002252). The other two distinct preprints are [Joint estimates for conflict-free matchings](https://doi.org/10.5281/zenodo.25000372) and [The asymptotic list acyclic edge coloring conjecture](https://doi.org/10.5281/zenodo.25001269). The first developed the shared-resource law and its design, total-coloring and hypergraph applications. The second established the graph-list bound through independent inspection and two-blank tracing. Theorem 1(c) of the present work formulates the inspection principle for bounded-rank one-job hosts.

## Lean verification

The build uses Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The [final module](lean/CFJM/FinalTheorem.lean) assembles its matching, erasure, coloring and packing inputs from proved theorems. The original existence and single-family interfaces remain available alongside the following manuscript-level exports.

| Result | Public declaration | Scope |
| --- | --- | --- |
| Theorems 1–5 | theorem1_meta, theorem2_list_acyclic, theorem2_ordinary_acyclic_edge, theorem3_total_acyclic, theorem4a_berge_lower, theorem4b_berge_upper, theorem5a_designs, theorem5b_partial_list, theorem5b_partial_latin | Includes the graph bounds, both high-girth design models, arbitrary partial edge lists and the array specialization. |
| Corollary 1.1 | corollary1_cutoff_girth, corollary1_girth_empty_host | Fixed and logarithmic cutoffs and arbitrary-alphabet existence. In the finite graph and label indexing of the construction, the very same erasure cutoff gives the empty-conflict host for every working list and a completed coloring. |
| Corollary 9.1 | corollary9_compatible_root, corollary9_simultaneous | Compatible children alone enter the extension sum. Complete and partite packing rules prove closure under restriction and monotonicity of vacancies. Theorem 5(a) supplies the mixed law and support conditions. Inequality (9.1) is a hypothesis on the witness family. The simultaneous export allows a polynomial number of indexed triples (root, length, family) and uses the paper's logarithmic moment range. |
| Proposition 6 | section10_prop6_cover | The two incident-cover obstructions on a four-cycle. |
| Proposition 7 | proposition7_pruning | A triangle of sampled same-label spokes gives an actual six-cycle in the binary incidence graph. Survival after stage-one pruning satisfies the explicit binomial estimate and the vanishing tail. |
| Proposition 8 | proposition8_cayley | The ambient graph is a connected Cayley graph of a finite group with distinct involutive generators. Degree, independent girth target, the exact count of forward neighbors and both alternating-extension conditions hold for the same graph and cover. |

The declarations above are in the CFJM namespace. The elementary prime addition-table construction in Section 8 is an alternative mathematical proof. The separate deterministic finite checks retain the safe-density exponent $-10/(\alpha-1)$ used in the manuscript.

| Verification | Result for these sources |
| --- | --- |
| Source audit | 63 Lean files, 54,441 lines, zero forbidden constructs |
| Warning-as-error build | Passed |
| Axiom audit | 4,205 public-namespace declarations inspected. The union of their axiom sets was propext, Classical.choice and Quot.sound. |
| Independent checks | leanchecker from export, the paranoid checker and fresh-module checking all passed |
| Rust external kernel | nanoda checked 37,471 declarations with zero typechecking errors |
| Proof export | 7,658,296 lines, 405,624,812 bytes, SHA-256 f0153237a67edacc2943a3a6f15703d8d199eaa35f29edb2f40299ccf2beb957 |

The [Lean results](lean/lean_verification_summary.json) record the run. All strengthened declarations are included in the axiom audit and certificate export.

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

The checksum file inside the source archive covers the project files. The separate checksum file attached to the release covers the downloadable assets. Check it before rerunning the verifiers because the Lean run records elapsed times. The Python verification output is deterministic. The TeX source includes its bibliography and all four figures.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify_unified_conflict_free_acyclic.py --output - | cmp verification_summary.json -
export SOURCE_DATE_EPOCH=1796860800
tectonic -X compile --keep-intermediates conflict_free_joint_moments_acyclic_colorings.tex
tectonic -X compile --reruns 2 --keep-intermediates --keep-logs conflict_free_joint_moments_acyclic_colorings.tex
(cd lean && python3 check_lean.py)
~~~

The PDF was built with Tectonic 0.17.0. The full Lean audit also uses leanexport, leanchecker, leanchecker-paranoid and nanoda_bin on PATH through the project toolchain.

## Authors and license

Qian Peng is the corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) · [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript, figures, documentation and JSON files use CC BY 4.0. The Python verifier and the Lean source and verification scripts use the MIT License. [License terms](LICENSE)
