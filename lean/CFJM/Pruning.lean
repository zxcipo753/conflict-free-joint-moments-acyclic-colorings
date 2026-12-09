import CFJM.Contracts
import CFJM.Pruning.Locality
import CFJM.Pruning.AugBounds
import CFJM.Pruning.FreshInvariants
import CFJM.Pruning.AttachProp
import CFJM.Pruning.AttachProb
import CFJM.Pruning.WitnessBound
import CFJM.Pruning.DegreeTail

/-!
# CFJM Host Pruning (`CFJM.Pruning`): Host Pruning, Locality, Degree Concentration, and Short-Circuit Tails

Exports `CFJM.Pruning.pkg : CFJM.Contracts.PruningPkg` covering Section 2 (`lem:prune`) of
`conflict_free_joint_moments_acyclic_colorings.tex`:
- **Field 1 (`prunedSet_isPrunedHost`)**: deterministic `IsPrunedHost` invariants (`Locality.lean`).
- **Field 2 (`prunedSet_dependsOn`)**: `rPrune`-locality in the original assignment-adjacency graph
  (`Locality.lean`).
- **Field 3 (`degree_tail`)**: retained degree concentration Eq. `(2.2)` (`DegreeTail.lean`).
- **Field 4 (`union_sample_circuit_tail`)**: Case-2 no-partner union-sample short-circuit tail for
  Theorem 1(c) (`WitnessBound.lean`).
-/

namespace CFJM.Pruning

/-- **`CFJM.Pruning` Top-Level Export**: Section 2 host-pruning package. -/
theorem pkg : CFJM.Contracts.PruningPkg where
  prunedSet_isPrunedHost := fun H cal D s => prunedSet_isPrunedHost H cal D s
  prunedSet_dependsOn := fun H cal D x s₁ s₂ h => prunedSet_dependsOn H cal D x s₁ s₂ h
  degree_tail := degree_tail
  union_sample_circuit_tail := union_sample_circuit_tail

end CFJM.Pruning
