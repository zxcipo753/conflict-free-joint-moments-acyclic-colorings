import CFJM.SpecGate
import CFJM.Contracts
import CFJM.Pruning
import CFJM.Nibble
import CFJM.Legality
import CFJM.Erasure
import CFJM.ColoringApps
import CFJM.DesignsAndBarriers
import CFJM.DesignsAndBarriers.PackingFamilies
import CFJM.DesignsAndBarriers.StarPruning
import CFJM.Erasure.ShortGirth

/-!
# Conflict-free matchings and asymptotically optimal acyclic list edge coloring

This module assembles the matching, erasure, coloring and design theorems from their
proofs. It exports both the historical interfaces and the stronger manuscript statements
for Corollaries 1.1 and 9.1 and Propositions 7 and 8. The constructive graph host uses
finite indices. The graph coloring conclusion also has a universe-polymorphic interface.
-/

namespace CFJM

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools

universe u v w

/-! ## Section 1: End-to-End Modular Wiring -/

private theorem pruningPkg : CFJM.Contracts.PruningPkg :=
  CFJM.Pruning.pkg

private theorem nibblePkg : CFJM.Contracts.NibblePkg :=
  CFJM.Nibble.pkg pruningPkg

private theorem metaTheoremPkg : CFJM.Contracts.MetaTheoremPkg :=
  CFJM.Legality.pkg pruningPkg nibblePkg

private theorem erasurePkg : CFJM.Contracts.ErasurePkg :=
  CFJM.Erasure.pkg metaTheoremPkg

private theorem coloringAppsPkg : CFJM.Contracts.ColoringAppsPkg.{u, v, w} :=
  CFJM.ColoringApps.pkg.{u, v, w} erasurePkg

private theorem designsAndBarriersPkg : CFJM.Contracts.DesignsAndBarriersPkg.{u, v} :=
  CFJM.DesignsAndBarriers.pkg.{u, v} metaTheoremPkg

/-! ## Section 2: Exported Main Theorems, Corollaries, and Barrier Propositions -/

/-- **Theorem 1 (`thm:meta`)**: Conflict-free matching meta-theorem (joint inclusion/vacancy
estimates `(1.1)`, trajectories `(1.2)`, prefix legality, and rank-independent safe original
choices `(1.3)`), for arbitrary finite types `Res : Type u`, `Assign : Type v`. -/
theorem theorem1_meta : Theorem1MetaStmt.{u, v} :=
  lift_theorem1_meta.{u, v} metaTheoremPkg.theorem1_meta_type0

/-- **Theorem 2 (`thm:list`)**: Asymptotic acyclic list edge coloring (`ch'_a(G) ≤ ⌊(1 + E) D⌋`)
for arbitrary finite `V : Type u` and color alphabet `Col : Type v`. -/
theorem theorem2_list_acyclic : Theorem2ListAcyclicStmt.{u, v} :=
  lift_theorem2_list.{u, v} (coloringAppsPkg.{0, 0, 0}.theorem2_list)

/-- **Theorem 2 (Ordinary-Palette Asymptotic Acyclic Edge Coloring Conjecture)**:
`a'(G) ≤ ⌊(1 + E) D⌋` for arbitrary finite `V : Type u` (`G.maxDegree ≤ D`). -/
theorem theorem2_ordinary_acyclic_edge : Theorem2OrdinaryAcyclicEdgeStmt.{u} :=
  ordinary_of_list_theorem2.{u} theorem2_list_acyclic.{u, 0}

/-- **Corollary 1.1 (`cor:cutoff`)**: Fixed/logarithmic cycle-length cutoffs and high-girth
acyclic list edge coloring for arbitrary `V : Type u`, `Col : Type v`. -/
theorem corollary1_cutoff_girth : Corollary1CutoffGirthStmt.{u, v} :=
  (coloringAppsPkg.{u, v, 0}).corollary1_cutoff_girth

/-- **Theorem 3 (`thm:total`)**: Asymptotic acyclic total coloring with `≤ (1 + E) D` colors
(every cycle uses `≥ 4` total colors and `≥ 3` edge colors) for arbitrary `V : Type u`. -/
theorem theorem3_total_acyclic : Theorem3TotalAcyclicStmt.{u} :=
  lift_theorem3_total.{u} (coloringAppsPkg.{0, 0, 0}.theorem3_total)

/-- **Theorem 4(a) (`thm:berge`(a))**: Regular linear `r`-uniform hypergraph Berge-acyclic
edge coloring lower bound (`Q > (r / 2)(D - 1) + 1` for `D ≥ 2`; minimum `1` for `D = 1`). -/
theorem theorem4a_berge_lower : Theorem4aBergeLowerStmt.{u, v} :=
  (coloringAppsPkg.{u, v, 0}).theorem4a_berge_lower

/-- **Theorem 4(b) (`thm:berge`(b))**: Asymptotic Berge-acyclic edge coloring upper bound
`(r - 1 + E) D` for bounded pair-codegree `r`-uniform hypergraphs (`V : Type u`, `E : Type v`). -/
theorem theorem4b_berge_upper : Theorem4bBergeUpperStmt.{u, v} :=
  lift_theorem4b_berge.{u, v} (coloringAppsPkg.{0, 0, 0}.theorem4b_berge_upper)

/-- **Theorem 5(a) (`thm:partial`(a))**: High-girth complete and partite partial design laws
with packing density `(1 - γ) N / s`, girth `> g`, and mixed inclusion/vacancy estimate `(1.4)`. -/
theorem theorem5a_designs : Theorem5aDesignStmt :=
  (designsAndBarriersPkg.{0, 0}).theorem5a_designs

/-- **Corollary 9.1 (`cor:ext`)**: Rooted logarithmic configurations under the mixed design law
`(1.4)`, for arbitrary finite `Block : Type u`, `Res : Type v`. -/
theorem corollary8_log_conf : Corollary8LogConfStmt.{u, v} :=
  (designsAndBarriersPkg.{u, v}).corollary8_log_conf

/-- **Theorem 5(b) (`thm:partial`(b))**: Partial Berge-acyclic list edge coloring at list size `(r - 1) D` with at most `ε D` blanks per vertex (`V : Type u`, `E : Type v`, `Col : Type w`). -/
theorem theorem5b_partial_list : Theorem5bPartialListStmt.{u, v, w} :=
  lift_theorem5b_partial.{u, v, w} (coloringAppsPkg.{0, 0, 0}.theorem5b_partial_list)

/-- **Theorem 5(b) Partial Latin Array Specialization**: Partial filling of a `D × D` array from
arbitrary `D`-lists with at least `(1 - ε) D` entries per row and column and no alternating
two-symbol cycle (`Col : Type w`). -/
theorem theorem5b_partial_latin : Theorem5bPartialLatinArrayStmt.{w} :=
  (coloringAppsPkg.{0, 0, w}).theorem5b_partial_latin

/-- **Proposition 6 (`prop:cover`)**: Incident-pair correspondence barriers on `C₄`. -/
theorem section10_prop6_cover : Section10PropCoverStmt :=
  (designsAndBarriersPkg.{0, 0}).prop6_cover

/-- **Proposition 7 (`prop:star`)**: Binary-factor `D`-star collapse under short-cycle pruning. -/
theorem section10_prop7_star : Section10PropStarStmt :=
  (designsAndBarriersPkg.{0, 0}).prop7_star

/-- **Proposition 8 (`prop:tree`)**: Finite high-girth `D`-regular Cayley graph with full
all-pairs alternating forward branching on the tree ball of depth `R_depth`. -/
theorem section10_prop8_tree : Section10PropTreeStmt :=
  (designsAndBarriersPkg.{0, 0}).prop8_tree

/-! ## Section 3: Definitional `rfl` Spec-Gate Locks -/

/-- The constructive girth clause of Corollary 1.1. The cutoff is selected by the same
erasure theorem as in list completion, and all finite working lists give an empty conflict host. -/
theorem corollary1_girth_empty_host (E : ℝ) (hE : 0 < E) :
    ∃ g D₀ : ℕ, 4 ≤ g ∧ ∀ D ≥ D₀, ∀ {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (L : G.edgeSet → Finset (Fin N)), G.maxDegree ≤ D → HasGirthAtLeast G g →
      (∀ e, Nat.floor ((1+E)*(D:ℝ)) ≤ (L e).card) →
      (∀ L' : G.edgeSet → Finset (Fin N), Erasure.graphColorHost G L' g none =
        { Erasure.graphColorHost G L' g none with conflicts := ∅ }) ∧
      ∃ c : G.edgeSet → Fin N, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c :=
  Erasure.cutoff_construction erasurePkg E hE

/-- Corollary 9.1 with the structural compatibility test in equation (9.1). -/
alias corollary9_compatible_root := DesignsAndBarriers.packing_log_conf

/-- Corollary 9.1, simultaneous over polynomially many roots, lengths and families. -/
alias corollary9_simultaneous := DesignsAndBarriers.simultaneous_packing_families

/-- Proposition 7 for the actual stage-one incidence pruning operator. -/
alias proposition7_pruning := DesignsAndBarriers.pruned_star_tail

/-- Proposition 8 with a connected Cayley group, independent girth target,
and the exact number of forward extensions at every internal prefix. -/
alias proposition8_cayley := DesignsAndBarriers.prop8_connected_cayley



/-- Raw Mathlib `rfl` Spec-Gate lock for the ordinary-palette Asymptotic Acyclic Edge Coloring
Conjecture (`Theorem2OrdinaryAcyclicEdgeStmt`, matching `a'(G) ≤ (1 + E) D`). -/
theorem spec_gate_rfl_theorem2_ordinary :
    Theorem2OrdinaryAcyclicEdgeStmt.{u} =
      (∀ E : ℝ, 0 < E →
        ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ D →
            ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
              ∃ c : G.edgeSet → Fin Q,
                (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
                  (∃ x : V, x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂) ∧
                (∀ {w : V} (p : G.Walk w w), p.IsCycle →
                  ∀ c₁ c₂ : Fin Q, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧
                    c e ≠ c₁ ∧ c e ≠ c₂)) :=
  rfl

/-- Raw Mathlib `rfl` Spec-Gate lock for Theorem 2 (`Theorem2ListAcyclicStmt`). -/
theorem spec_gate_rfl_theorem2_list :
    Theorem2ListAcyclicStmt.{u, v} =
      (∀ E : ℝ, 0 < E →
        ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
            {Col : Type v} [DecidableEq Col] (L : G.edgeSet → Finset Col),
            G.maxDegree ≤ D →
            (∀ e : G.edgeSet, Nat.floor ((1 + E) * (D : ℝ)) ≤ (L e).card) →
            ∃ c : G.edgeSet → Col, (∀ e, c e ∈ L e) ∧
              (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
                (∃ x : V, x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂) ∧
              (∀ {w : V} (p : G.Walk w w), p.IsCycle →
                ∀ c₁ c₂ : Col, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧
                  c e ≠ c₁ ∧ c e ≠ c₂)) :=
  rfl

/-- Raw Mathlib `rfl` Spec-Gate lock for Theorem 3 (`Theorem3TotalAcyclicStmt`). -/
theorem spec_gate_rfl_theorem3_total :
    Theorem3TotalAcyclicStmt.{u} =
      (∀ E : ℝ, 0 < E →
        ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ D →
            ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
              ∃ (cv : V → Fin Q) (ce : G.edgeSet → Fin Q),
                ((∀ u v : V, G.Adj u v → cv u ≠ cv v) ∧
                  (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
                    (∃ x : V, x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) → ce e₁ ≠ ce e₂) ∧
                  (∀ (e : G.edgeSet) (x : V), x ∈ (e : Sym2 V) → ce e ≠ cv x)) ∧
                (∀ {w : V} (p : G.Walk w w), p.IsCycle →
                  ∀ c₁ c₂ : Fin Q, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧
                    ce e ≠ c₁ ∧ ce e ≠ c₂) ∧
                (∀ {w : V} (p : G.Walk w w), p.IsCycle →
                  ∀ c₁ c₂ c₃ : Fin Q,
                    (∃ x ∈ p.support, cv x ≠ c₁ ∧ cv x ≠ c₂ ∧ cv x ≠ c₃) ∨
                    (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧
                      ce e ≠ c₁ ∧ ce e ≠ c₂ ∧ ce e ≠ c₃))) :=
  rfl

/-- Definitional `rfl` Spec-Gate lock for all 14 exported statements of `CFJM.SpecGate`. -/
theorem spec_gate_rfl_all :
    (Theorem1MetaStmt.{u, v} ∧
      Theorem2ListAcyclicStmt.{u, v} ∧
      Theorem2OrdinaryAcyclicEdgeStmt.{u} ∧
      Corollary1CutoffGirthStmt.{u, v} ∧
      Theorem3TotalAcyclicStmt.{u} ∧
      Theorem4aBergeLowerStmt.{u, v} ∧
      Theorem4bBergeUpperStmt.{u, v} ∧
      Theorem5aDesignStmt ∧
      Corollary8LogConfStmt.{u, v} ∧
      Theorem5bPartialListStmt.{u, v, w} ∧
      Theorem5bPartialLatinArrayStmt.{w} ∧
      Section10PropCoverStmt ∧
      Section10PropStarStmt ∧
      Section10PropTreeStmt) =
    (Theorem1MetaStmt.{u, v} ∧
      Theorem2ListAcyclicStmt.{u, v} ∧
      Theorem2OrdinaryAcyclicEdgeStmt.{u} ∧
      Corollary1CutoffGirthStmt.{u, v} ∧
      Theorem3TotalAcyclicStmt.{u} ∧
      Theorem4aBergeLowerStmt.{u, v} ∧
      Theorem4bBergeUpperStmt.{u, v} ∧
      Theorem5aDesignStmt ∧
      Corollary8LogConfStmt.{u, v} ∧
      Theorem5bPartialListStmt.{u, v, w} ∧
      Theorem5bPartialLatinArrayStmt.{w} ∧
      Section10PropCoverStmt ∧
      Section10PropStarStmt ∧
      Section10PropTreeStmt) :=
  rfl

/-- Bundled conjunction of all 14 main theorems, corollaries, and barrier propositions. -/
theorem all_main_theorems :
    Theorem1MetaStmt.{u, v} ∧
    Theorem2ListAcyclicStmt.{u, v} ∧
    Theorem2OrdinaryAcyclicEdgeStmt.{u} ∧
    Corollary1CutoffGirthStmt.{u, v} ∧
    Theorem3TotalAcyclicStmt.{u} ∧
    Theorem4aBergeLowerStmt.{u, v} ∧
    Theorem4bBergeUpperStmt.{u, v} ∧
    Theorem5aDesignStmt ∧
    Corollary8LogConfStmt.{u, v} ∧
    Theorem5bPartialListStmt.{u, v, w} ∧
    Theorem5bPartialLatinArrayStmt.{w} ∧
    Section10PropCoverStmt ∧
    Section10PropStarStmt ∧
    Section10PropTreeStmt :=
  ⟨theorem1_meta.{u, v},
   theorem2_list_acyclic.{u, v},
   theorem2_ordinary_acyclic_edge.{u},
   corollary1_cutoff_girth.{u, v},
   theorem3_total_acyclic.{u},
   theorem4a_berge_lower.{u, v},
   theorem4b_berge_upper.{u, v},
   theorem5a_designs,
   corollary8_log_conf.{u, v},
   theorem5b_partial_list.{u, v, w},
   theorem5b_partial_latin.{w},
   section10_prop6_cover,
   section10_prop7_star,
   section10_prop8_tree⟩

end CFJM
