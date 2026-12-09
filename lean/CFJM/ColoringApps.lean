import CFJM.Contracts
import CFJM.ColoringApps.PartialLatin
import CFJM.ColoringApps.BergeLower
import CFJM.ColoringApps.ListCompletion
import CFJM.ColoringApps.BergeUpper
import CFJM.ColoringApps.TotalColoring

/-!
# CFJM Coloring Applications (`CFJM.ColoringApps`) Barrel Module

Exports `CFJM.ColoringApps.pkg : CFJM.Contracts.ErasurePkg → CFJM.Contracts.ColoringAppsPkg.{u, v, w}`
covering Sections 5, 6, and 7:
- `theorem2_list` (Theorem 2: asymptotic acyclic list edge coloring via 4-charge variable-LLL),
- `corollary1_cutoff_girth` (Corollary 1.1: cutoff and high-girth acyclic list edge coloring),
- `theorem3_total` (Theorem 3: asymptotic acyclic total coloring via fresh-palette LLL and
  Bernshteyn's hypercube local cut),
- `theorem4a_berge_lower` (Theorem 4(a): regular linear hypergraph Berge-acyclic lower bound),
- `theorem4b_berge_upper` (Theorem 4(b): bounded-codegree hypergraph Berge-acyclic upper bound),
- `theorem5b_partial_list` (Theorem 5(b): exact-threshold partial Berge-acyclic list coloring),
- `theorem5b_partial_latin` (Theorem 5(b): partial Latin array / square specialization).
-/

namespace CFJM.ColoringApps

universe u v w

/-- Packaged export satisfying `CFJM.Contracts.ColoringAppsPkg.{u, v, w}`. -/
theorem pkg (erasure : CFJM.Contracts.ErasurePkg) : CFJM.Contracts.ColoringAppsPkg.{u, v, w} where
  theorem2_list := theorem2_list erasure
  corollary1_cutoff_girth := corollary1_cutoff_girth.{u, v} erasure
  theorem3_total := theorem3_total erasure
  theorem4a_berge_lower := theorem4a_berge_lower.{u, v}
  theorem4b_berge_upper := theorem4b_berge_upper erasure
  theorem5b_partial_list := erasure.partialList
  theorem5b_partial_latin := theorem5b_partial_latin.{w} erasure

end CFJM.ColoringApps
