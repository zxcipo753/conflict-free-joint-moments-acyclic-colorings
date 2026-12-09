import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CFJM.ProbTools.Basic

/-!
# Spec-Gate for *Joint estimates for conflict-free matchings and asymptotic acyclic colorings*

Pure, human-auditable formal statements of EVERY main theorem, corollary, and barrier proposition
in the manuscript `conflict_free_joint_moments_acyclic_colorings.tex`, directly on Mathlib
`SimpleGraph`, `Finset`, `Fintype`, and the 3-field finite probability space `FinDist`:

- **Theorem 1 (`thm:meta`)**: `Theorem1MetaStmt` — General conflict-free matching law:
  (a) mixed joint inclusion/vacancy estimates `(1.1)` and trajectories `(1.2)` with bounded-radius
  local randomness; (b) prefix legality in original lists; (c) rank-independent safe original
  choices `(1.3)`.
- **Theorem 2 (`thm:list`) & Corollary 1.1 (`cor:cutoff`)**: `Theorem2ListAcyclicStmt`,
  `Theorem2OrdinaryAcyclicEdgeStmt` (ordinary-palette Asymptotic Acyclic Edge Coloring Conjecture
  `a'(G) ≤ ⌊(1 + E) * D⌋`), and `Corollary1CutoffGirthStmt` — Asymptotic acyclic edge coloring
  from arbitrary edge lists over an arbitrary color alphabet `Col : Type v`
  (`ch'_a(G) ≤ ⌊(1 + E) * D⌋`).
- **Theorem 3 (`thm:total`)**: `Theorem3TotalAcyclicStmt` — Asymptotic acyclic total coloring
  with `≤ (1 + E) * D` colors, every cycle using `≥ 4` total colors and `≥ 3` edge colors.
- **Theorem 4 (`thm:berge`)**: `Theorem4aBergeLowerStmt` & `Theorem4bBergeUpperStmt` —
  Berge-acyclic edge coloring lower bound for `D`-regular linear `r`-graphs and asymptotic upper
  bound `(r - 1 + E) * D` for bounded pair-codegree `r`-graphs.
- **Theorem 5 (`thm:partial`) & Corollary 8.1 (`cor:ext`)**: `Theorem5aDesignStmt` (complete &
  partite high-girth partial designs with density and mixed moments `(1.5)`), `Corollary8LogConfStmt`
  (rooted logarithmic configurations), `Theorem5bPartialListStmt` (exact list threshold `(r - 1) D`
  partial Berge-acyclic edge coloring), and `Theorem5bPartialLatinArrayStmt` (partial Latin array /
  square with `(1 - ε) D` entries per row and column and no alternating two-symbol cycle).
- **Section 10 (`sec:dp`)**: `Section10PropCoverStmt` (`prop:cover`), `Section10PropStarStmt`
  (`prop:star`), and `Section10PropTreeStmt` (`prop:tree`) — all three pairwise correspondence (DP)
  barrier propositions.
-/

namespace CFJM.SpecGate

open scoped BigOperators
open CFJM.ProbTools

universe u v w

/-! ## Section 1: Conflict-Free Matching Host and Theorem 1 (`thm:meta`) -/

/-- A finite conflict-free matching host `H`: resources `Res`, assignments `Assign`,
incidence map `res : Assign → Finset Res`, target resource subset `targets`, and
inclusion-minimal forbidden sets of assignments `conflicts`. -/
structure MatchingHostSpec (Res : Type u) (Assign : Type v)
    [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign] where
  res : Assign → Finset Res
  targets : Finset Res
  conflicts : Finset (Finset Assign)

namespace MatchingHostSpec

variable {Res : Type u} {Assign : Type v}
  [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
  (H : MatchingHostSpec Res Assign)

/-- Assignments containing resource `v`. -/
def assignsAt (v : Res) : Finset Assign :=
  Finset.univ.filter (fun x => v ∈ H.res x)

/-- Degree `d_v` of resource `v`. -/
def resDeg (v : Res) : ℕ :=
  (H.assignsAt v).card

/-- Pair codegree of resources `u, v`. -/
def codeg (u v : Res) : ℕ :=
  (Finset.univ.filter (fun x => u ∈ H.res x ∧ v ∈ H.res x)).card

/-- A set `M` of assignments is a matching if its members are pairwise resource-disjoint. -/
def IsMatching (M : Finset Assign) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (H.res x) (H.res y)

/-- A set `M` of assignments is a conflict-free matching if it is a matching containing no
forbidden set from `H.conflicts`. -/
def IsConflictFree (M : Finset Assign) : Prop :=
  H.IsMatching M ∧ ∀ C ∈ H.conflicts, ¬ C ⊆ M

/-- Uncovered (vacant) resources of a matching `M`: `vac(M) = V(H) \ ⋃ M`. -/
def vac (M : Finset Assign) : Finset Res :=
  Finset.univ.filter (fun v => ∀ x ∈ M, v ∉ H.res x)

/-- Rank-`j` minimal conflicts `C_j`. -/
def conflictsOfSize (j : ℕ) : Finset (Finset Assign) :=
  H.conflicts.filter (fun C => C.card = j)

/-- Number of rank-`j` conflicts containing the pin set `P`. -/
def pinDeg (j : ℕ) (P : Finset Assign) : ℕ :=
  ((H.conflictsOfSize j).filter (fun C => P ⊆ C)).card

/-- Pair-conflict neighborhood `N(x) = {y ≠ x : {x, y} ∈ C_2}`. -/
def pairNbrs (x : Assign) : Finset Assign :=
  Finset.univ.filter (fun y => y ≠ x ∧ ({x, y} : Finset Assign) ∈ H.conflicts)

/-- The `b`-link `L_b(x) = {P : |P| = b, x ∉ P, P ∪ {x} ∈ C_{b+1}}`. -/
def link (b : ℕ) (x : Assign) : Finset (Finset Assign) :=
  ((H.conflictsOfSize (b + 1)).filter (fun C => x ∈ C)).image (fun C => C.erase x)

/-- One-job setting: each assignment contains exactly one target resource (its job). -/
def IsOneJob : Prop :=
  ∀ x : Assign, ((H.res x).filter (· ∈ H.targets)).card = 1

/-- Assignment `x` is individually legal wrt `M` if `M ∪ {x}` is a conflict-free matching. -/
def IsIndivLegal (M : Finset Assign) (x : Assign) : Prop :=
  H.IsConflictFree (insert x M)

/-- Remove any assignment covering job `v` from `M`. -/
def removeJob (M : Finset Assign) (v : Res) : Finset Assign :=
  M.filter (fun y => v ∉ H.res y)

/-- `Safe(v)`: original choices at job `v` that are individually legal after removing `v`'s
own assignment (if present) from `M`. -/
noncomputable def safeChoices (M : Finset Assign) (v : Res) : Finset Assign :=
  by
    classical
    exact (H.assignsAt v).filter (fun x => H.IsIndivLegal (H.removeJob M v) x)

/-- Original 1-step incidence adjacency on assignments: sharing a resource or an original conflict. -/
def AssignAdj (x y : Assign) : Prop :=
  ¬ Disjoint (H.res x) (H.res y) ∨ ∃ C ∈ H.conflicts, x ∈ C ∧ y ∈ C

/-- Bounded-radius ball in the original assignment adjacency graph. -/
noncomputable def assignBall (H : MatchingHostSpec Res Assign) (x : Assign) : ℕ → Finset Assign
  | 0 => {x}
  | r + 1 =>
      by
        classical
        let prev := assignBall H x r
        exact prev ∪ Finset.univ.filter (fun y => ∃ z ∈ prev, H.AssignAdj z y)

/-- Bounded-radius assignment ball around a resource `v`. -/
noncomputable def resBall (H : MatchingHostSpec Res Assign) (v : Res) (r : ℕ) : Finset Assign :=
  (H.assignsAt v).biUnion (fun x => H.assignBall x r)

end MatchingHostSpec

/-- Fixed global parameters `(s, ℓ, C₀, Γ, β, δ₀)` for Theorem 1 (`thm:meta`). -/
structure HostParams where
  s : ℕ
  hs : 1 ≤ s
  ℓ : ℕ
  hℓ : 2 ≤ ℓ
  C₀ : ℝ
  hC₀ : 1 ≤ C₀
  Γ : ℝ
  hΓ : 1 ≤ Γ
  β : ℝ
  hβ0 : 0 < β
  hβ1 : β ≤ 1
  δ₀ : ℝ
  hδ₀0 : 0 ≤ δ₀
  hδ₀1 : δ₀ < 1

/-- Hypotheses `(H1)–(H2)` and `(C1)–(C5)` of Theorem 1 (`thm:meta`). -/
structure MatchingHostSpec.SatisfiesHypotheses {Res : Type u} {Assign : Type v}
    [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) (hp : HostParams) (D Q : ℕ) : Prop where
  H1_size : ∀ x : Assign, 1 ≤ (H.res x).card ∧ (H.res x).card ≤ hp.s
  H1_Q_ge : D ≤ Q
  H1_Q_le : (Q : ℝ) ≤ hp.C₀ * (D : ℝ)
  H1_target_deg : ∀ v ∈ H.targets,
    (1 - hp.δ₀) * (Q : ℝ) ≤ (H.resDeg v : ℝ) ∧ H.resDeg v ≤ Q
  H1_other_deg : ∀ v : Res, v ∉ H.targets → H.resDeg v ≤ D
  H2_codeg : ∀ u v : Res, u ≠ v → (H.codeg u v : ℝ) ≤ (D : ℝ) ^ (1 - hp.β)
  C1_matching : ∀ C ∈ H.conflicts, H.IsMatching C ∧ 2 ≤ C.card ∧ C.card ≤ hp.ℓ
  C1_minimal : ∀ C₁ ∈ H.conflicts, ∀ C₂ ∈ H.conflicts, C₁ ⊆ C₂ → C₁ = C₂
  C2_one_pin : ∀ j : ℕ, 2 ≤ j → j ≤ hp.ℓ → ∀ x : Assign,
    (H.pinDeg j {x} : ℝ) ≤ hp.Γ * (D : ℝ) ^ (j - 1)
  C3_multi_pin : ∀ j : ℕ, 2 ≤ j → j ≤ hp.ℓ → ∀ b : ℕ, 2 ≤ b → b < j →
    ∀ P : Finset Assign, P.card = b →
      (H.pinDeg j P : ℝ) ≤ (D : ℝ) ^ (((j - b : ℕ) : ℝ) - hp.β)
  C4_pair_res : ∀ x : Assign, ∀ v : Res,
    (((H.pairNbrs x).filter (fun y => v ∈ H.res y)).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β)
  C5_pair_common : ∀ x y : Assign, x ≠ y →
    (((H.pairNbrs x ∩ H.pairNbrs y).card : ℝ)) ≤ (D : ℝ) ^ (1 - hp.β)

/-- Additional hypotheses of Theorem 1(c) (rank-independent safe original choices). -/
structure MatchingHostSpec.SatisfiesSafeHypotheses {Res : Type u} {Assign : Type v}
    [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) (hp : HostParams) (D Q : ℕ)
    (α : ℝ) (Λ : ℕ → ℝ) (ΛStar : ℝ) : Prop where
  hα : 1 < α
  hQ : Q = Nat.ceil (α * (D : ℝ))
  hC2_empty : H.conflictsOfSize 2 = ∅
  hno_partner : ∀ j : ℕ, 3 ≤ j → j ≤ hp.ℓ → ∀ x y : Assign, x ≠ y →
    (((H.link (j - 1) x ∩ H.link (j - 1) y).card : ℝ)) ≤
      (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β / 3)
  hΛ_nonneg : ∀ j : ℕ, 3 ≤ j → j ≤ hp.ℓ → 0 ≤ Λ j
  hpin : ∀ j : ℕ, 3 ≤ j → j ≤ hp.ℓ → ∀ x : Assign,
    (H.pinDeg j {x} : ℝ) ≤ Λ j * (Q : ℝ) * (D : ℝ) ^ (j - 2)
  hΛStar_nonneg : 0 ≤ ΛStar
  hΛ_sum : ∑ j ∈ Finset.Icc 3 hp.ℓ, Λ j * (α⁻¹) ^ (j - 2) ≤ ΛStar

/-- Explicit rank-independent safe density `h_{α, s, Λ_*} = ((1 - α⁻¹)/2)^{s - 1} exp(-10 Λ_*)`. -/
noncomputable def safeDensity (α : ℝ) (s : ℕ) (ΛStar : ℝ) : ℝ :=
  ((1 - α⁻¹) / 2) ^ (s - 1) * Real.exp (- 10 * ΛStar)

/-- **Theorem 1 (`thm:meta`)**: Joint estimates, trajectories, prefix legality, and
rank-independent safe original choices for conflict-free hypergraph matchings.
All thresholds and exponents are completely uniform in host order `(|Res|, |Assign|)`. -/
def Theorem1MetaStmt : Prop :=
  ∀ (hp : HostParams) (ξ ζ : ℝ), 0 < ξ → ξ < 1 / 8 → 0 < ζ → ζ ≤ ξ / 8 →
    ∃ (R rLoc : ℕ) (θ κ : ℝ), 1 ≤ R ∧ 0 < θ ∧ 0 < κ ∧
      ∃ (D_deg : ℕ)
        (D_joint : ℝ → ℕ)
        (κ_traj : ℝ → ℝ) (D_traj : ℝ → ℕ)
        (σ_leg κ_leg : ℝ → ℝ) (D_leg : ℝ → ℕ)
        (κ_safe : ℝ → (ℕ → ℝ) → ℝ → ℝ → ℝ) (D_safe : ℝ → (ℕ → ℝ) → ℝ → ℝ → ℕ),
        (∀ ω₀ : ℝ, 0 < ω₀ → 0 < κ_traj ω₀) ∧
        (∀ c : ℝ, 0 < c → 0 < σ_leg c ∧ 0 < κ_leg c) ∧
        (∀ (α : ℝ) (Λ : ℕ → ℝ) (ΛStar σ : ℝ),
          1 < α → 0 ≤ ΛStar → 0 < σ → σ ≤ safeDensity α hp.s ΛStar / 64 →
          0 < κ_safe α Λ ΛStar σ) ∧
        ∀ (D Q : ℕ) {Res : Type u} {Assign : Type v}
          [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign),
          D_deg ≤ D →
          H.SatisfiesHypotheses hp D Q →
          ∃ (Tape : Assign → Type) (_ : ∀ x, Fintype (Tape x))
            (dist : ∀ x, FinDist (Tape x))
            (M : ℕ → (∀ x, Tape x) → Finset Assign)
            (goodDeg : Res → Set (∀ x, Tape x)),
            let μ := prodDist dist
            let τ : ℝ := 1 - ξ
            let τAt : ℕ → ℝ := fun i => (i : ℝ) * τ / (R : ℝ)
            -- Increasing conflict-free matchings starting at ∅
            (∀ ω, M 0 ω = ∅) ∧
            (∀ i ω, i < R → M i ω ⊆ M (i + 1) ω) ∧
            (∀ i ω, i ≤ R → H.IsConflictFree (M i ω)) ∧
            -- Bounded-radius locality in original incidence graph
            (∀ i ≤ R, ∀ x : Assign, EventDependsOn {ω | x ∈ M i ω} (H.assignBall x rLoc)) ∧
            (∀ v : Res, EventDependsOn (goodDeg v) (H.resBall v rLoc)) ∧
            -- Preliminary degree event tail
            (∀ v : Res, μ.probOf (goodDeg v)ᶜ ≤ Real.exp (- (D : ℝ) ^ κ)) ∧
            -- Part (a1): Joint estimates (1.1), conditional on D_H for all i ≤ R and unconditional at i = R
            (∀ ε : ℝ, 0 < ε → D_joint ε ≤ D →
              ∀ (i : ℕ), i ≤ R →
                ∀ (F : Finset Assign) (Hset : Finset Res),
                  H.IsMatching F →
                  (∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x) →
                  F.card + Hset.card ≤ Nat.floor ((D : ℝ) ^ θ) →
                  let DH : Set (∀ x, Tape x) := ⋂ v ∈ Hset, goodDeg v
                  μ.probOf ({ω | F ⊆ M i ω ∧ Hset ⊆ H.vac (M i ω)} ∩ DH) ≤
                    ((τAt i + ε) / (Q : ℝ)) ^ F.card *
                      ∏ v ∈ Hset, min (1 : ℝ) (1 - τAt i * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε) ∧
                  (i = R →
                    μ.probOf {ω | F ⊆ M R ω ∧ Hset ⊆ H.vac (M R ω)} ≤
                      ((τ + ε) / (Q : ℝ)) ^ F.card *
                        ∏ v ∈ Hset, min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε))) ∧
            -- Part (a2): Simultaneous trajectory estimate (1.2)
            (∀ ω₀ : ℝ, 0 < ω₀ → D_traj ω₀ ≤ D →
              ∀ U : Finset Res, U.card ≤ D →
                μ.probOf {ω | ∃ i ≤ R,
                  (ζ + ω₀) * (D : ℝ) <
                    |((U \ H.vac (M i ω)).card : ℝ) -
                      τAt i * ∑ v ∈ U, (H.resDeg v : ℝ) / (Q : ℝ)|} ≤
                  Real.exp (- (D : ℝ) ^ (κ_traj ω₀))) ∧
            -- Part (b): Prefix legality at every blank round in one-job setting
            (∀ c : ℝ, 0 < c → D_leg c ≤ D →
              H.IsOneJob →
              ∀ v ∈ H.targets, c * (Q : ℝ) ≤ (H.resDeg v : ℝ) →
                μ.probOf {ω | ¬ ∃ S : Finset Assign,
                  S ⊆ H.assignsAt v ∧ σ_leg c * (Q : ℝ) ≤ (S.card : ℝ) ∧
                  ∀ i ≤ R, v ∈ H.vac (M i ω) → ∀ x ∈ S, H.IsIndivLegal (M i ω) x} ≤
                  Real.exp (- (D : ℝ) ^ (κ_leg c))) ∧
            -- Part (c): Rank-independent safe original choices (1.3)
            (∀ (α : ℝ) (Λ : ℕ → ℝ) (ΛStar σ : ℝ),
              1 < α → 0 ≤ ΛStar → 0 < σ → σ ≤ safeDensity α hp.s ΛStar / 64 →
              D_safe α Λ ΛStar σ ≤ D →
              H.IsOneJob →
              H.SatisfiesSafeHypotheses hp D Q α Λ ΛStar →
              ∀ v ∈ H.targets, (7 / 8 : ℝ) * (Q : ℝ) ≤ (H.resDeg v : ℝ) →
                μ.probOf {ω | ((H.safeChoices (M R ω) v).card : ℝ) < 4 * σ * (Q : ℝ)} ≤
                  Real.exp (- (D : ℝ) ^ (κ_safe α Λ ΛStar σ)))

/-! ## Section 2: Theorem 2 (`thm:list`) & Corollary 1.1 (`cor:cutoff`) -/

/-- Proper edge coloring of a simple graph `G` into an arbitrary color type `Col`. -/
def IsProperEdgeColoringCol {V : Type u} {Col : Type v} (G : SimpleGraph V)
    (c : G.edgeSet → Col) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ x : V, x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂

/-- Acyclic edge coloring of `G` into an arbitrary color type `Col`: proper and every simple
cycle uses at least three colors. -/
def IsAcyclicEdgeColoringCol {V : Type u} {Col : Type v} (G : SimpleGraph V)
    (c : G.edgeSet → Col) : Prop :=
  IsProperEdgeColoringCol G c ∧
    ∀ {w : V} (p : G.Walk w w), p.IsCycle →
      ∀ c₁ c₂ : Col, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ c e ≠ c₁ ∧ c e ≠ c₂

/-- Proper edge coloring excluding bichromatic simple cycles of length at most `L`. -/
def IsAcyclicEdgeColoringUpTo {V : Type u} {Col : Type v} (G : SimpleGraph V) (L : ℕ)
    (c : G.edgeSet → Col) : Prop :=
  IsProperEdgeColoringCol G c ∧
    ∀ {w : V} (p : G.Walk w w), p.IsCycle → p.length ≤ L →
      ∀ c₁ c₂ : Col, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ c e ≠ c₁ ∧ c e ≠ c₂

/-- Graph girth at least `g`: every simple cycle has length `≥ g`. -/
def HasGirthAtLeast {V : Type u} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ {w : V} (p : G.Walk w w), p.IsCycle → g ≤ p.length

/-- **Theorem 2 (`thm:list`)**: For each `E > 0` and all sufficiently large `D` (uniform in
`|V(G)|` and the color alphabet `Col`), every finite simple graph `G` with `Δ(G) ≤ D` and
arbitrary edge lists `L : G.edgeSet → Finset Col` of size at least `⌊(1 + E) D⌋` admits an
acyclic proper edge coloring choosing `c e ∈ L e`. -/
def Theorem2ListAcyclicStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {Col : Type v} [DecidableEq Col] (L : G.edgeSet → Finset Col),
        G.maxDegree ≤ D →
        (∀ e : G.edgeSet, Nat.floor ((1 + E) * (D : ℝ)) ≤ (L e).card) →
        ∃ c : G.edgeSet → Col, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c

/-- `Fin n` / `Fin N` specialization of Theorem 2 (`thm:list`). -/
def Theorem2ListAcyclicFinStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ (n N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (L : G.edgeSet → Finset (Fin N)),
        G.maxDegree ≤ D →
        (∀ e : G.edgeSet, Nat.floor ((1 + E) * (D : ℝ)) ≤ (L e).card) →
        ∃ c : G.edgeSet → Fin N, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c

/-- **Theorem 2 (Ordinary-Palette Asymptotic Acyclic Edge Coloring Conjecture)**:
For every `E > 0`, there is `D₀ : ℕ` such that for every `D ≥ D₀`, every finite simple
graph `G` with `G.maxDegree ≤ D` admits a proper acyclic edge coloring using
`Q ≤ (1 + E) * D` colors (`a'(G) ≤ ⌊(1 + E) D⌋`), where every simple cycle uses at least
three colors. -/
def Theorem2OrdinaryAcyclicEdgeStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
          ∃ c : G.edgeSet → Fin Q, IsAcyclicEdgeColoringCol G c

/-- **Corollary 1.1 (`cor:cutoff`)**: Same list size `⌊(1 + E) D⌋` suffices for any fixed
length cutoff or logarithmic cutoff `L = 16 * ⌈(log D)^2 / 16⌉`, and for every `E > 0` there
exists `g_E ≥ 4` such that for graphs of girth `≥ g_E` the empty short-cycle family suffices
for full acyclic list edge coloring. -/
def Corollary1CutoffGirthStmt : Prop :=
  (∀ (E : ℝ) (M_cut : ℕ), 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {Col : Type v} [DecidableEq Col] (L : G.edgeSet → Finset Col),
        G.maxDegree ≤ D →
        (∀ e : G.edgeSet, Nat.floor ((1 + E) * (D : ℝ)) ≤ (L e).card) →
        (∃ c : G.edgeSet → Col, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringUpTo G M_cut c) ∧
        (∃ c : G.edgeSet → Col, (∀ e, c e ∈ L e) ∧
          IsAcyclicEdgeColoringUpTo G (16 * Nat.ceil ((Real.log (D : ℝ)) ^ 2 / 16)) c)) ∧
  (∀ E : ℝ, 0 < E →
    ∃ g_E : ℕ, 4 ≤ g_E ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {Col : Type v} [DecidableEq Col] (L : G.edgeSet → Finset Col),
        G.maxDegree ≤ D → HasGirthAtLeast G g_E →
        (∀ e : G.edgeSet, Nat.floor ((1 + E) * (D : ℝ)) ≤ (L e).card) →
        ∃ c : G.edgeSet → Col, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c)

/-! ## Section 3: Theorem 3 (`thm:total`) — Asymptotic Acyclic Total Coloring -/

/-- Proper total coloring `(cv, ce)` of `G` with palette `Fin Q`. -/
def IsProperTotalColoring {V : Type u} (G : SimpleGraph V) (Q : ℕ)
    (cv : V → Fin Q) (ce : G.edgeSet → Fin Q) : Prop :=
  (∀ u v : V, G.Adj u v → cv u ≠ cv v) ∧
  IsProperEdgeColoringCol G ce ∧
  (∀ (e : G.edgeSet) (x : V), x ∈ (e : Sym2 V) → ce e ≠ cv x)

/-- Acyclic total coloring `(cv, ce)` of `G` with palette `Fin Q`: proper total coloring in
which every simple cycle uses at least three colors on its edges and at least four colors on
its vertices and edges combined. -/
def IsAcyclicTotalColoring {V : Type u} (G : SimpleGraph V) (Q : ℕ)
    (cv : V → Fin Q) (ce : G.edgeSet → Fin Q) : Prop :=
  IsProperTotalColoring G Q cv ce ∧
  (∀ {w : V} (p : G.Walk w w), p.IsCycle →
    ∀ c₁ c₂ : Fin Q, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ ce e ≠ c₁ ∧ ce e ≠ c₂) ∧
  (∀ {w : V} (p : G.Walk w w), p.IsCycle →
    ∀ c₁ c₂ c₃ : Fin Q,
      (∃ x ∈ p.support, cv x ≠ c₁ ∧ cv x ≠ c₂ ∧ cv x ≠ c₃) ∨
      (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ ce e ≠ c₁ ∧ ce e ≠ c₂ ∧ ce e ≠ c₃))

/-- **Theorem 3 (`thm:total`)**: For each `E > 0` and all sufficiently large `D`, every finite
simple graph `G` with `Δ(G) ≤ D` admits a proper total coloring with at most `(1 + E) D` colors
such that every cycle uses at least 4 colors in total and at least 3 on its edges. -/
def Theorem3TotalAcyclicStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
          ∃ (cv : V → Fin Q) (ce : G.edgeSet → Fin Q),
            IsAcyclicTotalColoring G Q cv ce

/-- `Fin n` specialization of Theorem 3 (`thm:total`). -/
def Theorem3TotalAcyclicFinStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
          ∃ (cv : Fin n → Fin Q) (ce : G.edgeSet → Fin Q),
            IsAcyclicTotalColoring G Q cv ce

/-! ## Section 4: Hypergraphs & Theorem 4 (`thm:berge`) -/

/-- A finite `r`-uniform hypergraph on vertex set `V` and edge index set `E`
(allowing parallel edges when `pairCodeg > 1`). -/
structure UniformHypergraph (V : Type u) (E : Type v) (r : ℕ)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  verts : E → Finset V
  unif : ∀ e : E, (verts e).card = r

namespace UniformHypergraph

variable {V : Type u} {E : Type v} {r : ℕ}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (H : UniformHypergraph V E r)

/-- Degree of vertex `x` in `H`. -/
def deg (x : V) : ℕ :=
  (Finset.univ.filter (fun e : E => x ∈ H.verts e)).card

/-- Pair codegree of vertices `x, y` in `H`. -/
def pairCodeg (x y : V) : ℕ :=
  (Finset.univ.filter (fun e : E => x ∈ H.verts e ∧ y ∈ H.verts e)).card

def IsRegular (D : ℕ) : Prop := ∀ x : V, H.deg x = D
def MaxDegLe (D : ℕ) : Prop := ∀ x : V, H.deg x ≤ D
def MaxCodegLe (m₀ : ℕ) : Prop := ∀ x y : V, x ≠ y → H.pairCodeg x y ≤ m₀
def IsLinear : Prop := H.MaxCodegLe 1

end UniformHypergraph

/-- A Berge cycle of length `k ≥ 2` in an `r`-uniform hypergraph `H`:
`k` distinct displayed vertices `vs` and `k` distinct edges `es` with
`{vs i, vs ((i + 1) % k)} ⊆ H.verts (es i)` (extra incidences permitted). -/
structure BergeCycle {V : Type u} {E : Type v} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : UniformHypergraph V E r) (k : ℕ) where
  hk : 2 ≤ k
  vs : Fin k → V
  es : Fin k → E
  vs_inj : Function.Injective vs
  es_inj : Function.Injective es
  inc_left : ∀ i : Fin k, vs i ∈ H.verts (es i)
  inc_right : ∀ i : Fin k, vs ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ H.verts (es i)

/-- In a linear hypergraph (`MaxCodegLe 1`), no Berge cycle of length `2` exists. -/
theorem no_bergeCycle_two_of_linear {V : Type u} {E : Type v} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : UniformHypergraph V E r} (hlin : H.IsLinear) (cyc : BergeCycle H 2) : False := by
  have hv_ne : cyc.vs ⟨0, by omega⟩ ≠ cyc.vs ⟨1, by omega⟩ :=
    fun h => by have := cyc.vs_inj h; simp at this
  have he_ne : cyc.es ⟨0, by omega⟩ ≠ cyc.es ⟨1, by omega⟩ :=
    fun h => by have := cyc.es_inj h; simp at this
  have hcodeg := hlin (cyc.vs ⟨0, by omega⟩) (cyc.vs ⟨1, by omega⟩) hv_ne
  let S := Finset.univ.filter (fun e : E =>
    cyc.vs ⟨0, by omega⟩ ∈ H.verts e ∧ cyc.vs ⟨1, by omega⟩ ∈ H.verts e)
  have h0 : cyc.es ⟨0, by omega⟩ ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, cyc.inc_left ⟨0, by omega⟩, ?_⟩
    simpa using cyc.inc_right ⟨0, by omega⟩
  have h1 : cyc.es ⟨1, by omega⟩ ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, cyc.inc_left ⟨1, by omega⟩⟩
    simpa using cyc.inc_right ⟨1, by omega⟩
  have hpair : ({cyc.es ⟨0, by omega⟩, cyc.es ⟨1, by omega⟩} : Finset E) ⊆ S := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he1
    · exact h0
    · rw [Finset.mem_singleton.1 he1]; exact h1
  have hcard : 2 ≤ S.card := by
    have h2 : ({cyc.es ⟨0, by omega⟩, cyc.es ⟨1, by omega⟩} : Finset E).card = 2 :=
      Finset.card_pair he_ne
    exact h2 ▸ Finset.card_le_card hpair
  change S.card ≤ 1 at hcodeg
  omega

/-- Proper edge coloring of a hypergraph: each color class is a matching. -/
def IsProperHyperEdgeColoring {V : Type u} {E : Type v} {Col : Type w} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : UniformHypergraph V E r) (c : E → Col) : Prop :=
  ∀ e₁ e₂ : E, e₁ ≠ e₂ → ¬ Disjoint (H.verts e₁) (H.verts e₂) → c e₁ ≠ c e₂

/-- Proper Berge-acyclic edge coloring: proper and excludes all bichromatic Berge cycles
of length at least `4` (hence all bichromatic Berge cycles when `H` is linear). -/
def IsBergeAcyclicEdgeColoring {V : Type u} {E : Type v} {Col : Type w} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : UniformHypergraph V E r) (c : E → Col) : Prop :=
  IsProperHyperEdgeColoring H c ∧
    ∀ (k : ℕ), 4 ≤ k → ∀ (cyc : BergeCycle H k) (c₁ c₂ : Col),
      ∃ i : Fin k, c (cyc.es i) ≠ c₁ ∧ c (cyc.es i) ≠ c₂

/-- **Theorem 4(a) (`thm:berge`(a))**: Regular linear lower bound:
for any nonempty `D`-regular linear `r`-uniform hypergraph (`r ≥ 2, D ≥ 2`), every proper
Berge-acyclic edge coloring with `Q` colors satisfies `Q > (r / 2) * (D - 1) + 1`;
for `D = 1` the minimum is `1`. -/
def Theorem4aBergeLowerStmt : Prop :=
  (∀ (r D : ℕ), 2 ≤ r → 2 ≤ D →
    ∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (H : UniformHypergraph V E r),
      Nonempty V → H.IsRegular D → H.IsLinear →
      ∀ (Q : ℕ) (c : E → Fin Q),
        IsBergeAcyclicEdgeColoring H c →
        (r : ℝ) / 2 * ((D : ℝ) - 1) + 1 < (Q : ℝ)) ∧
  (∀ (r : ℕ), 2 ≤ r →
    ∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (H : UniformHypergraph V E r),
      Nonempty V → H.IsRegular 1 → H.IsLinear →
      (∃ c : E → Fin 1, IsBergeAcyclicEdgeColoring H c) ∧
      (∀ c : E → Fin 0, ¬ IsBergeAcyclicEdgeColoring H c))

/-- **Theorem 4(b) (`thm:berge`(b))**: For fixed `r ≥ 2`, `m₀ ≥ 1`, and `E > 0`, all
sufficiently large `D` satisfy: every `r`-uniform hypergraph `H` with `Δ(H) ≤ D` and pair
codegrees `≤ m₀` admits a proper Berge-acyclic edge coloring using at most `(r - 1 + E) D`
colors (excluding all bichromatic Berge cycles when `m₀ = 1`). -/
def Theorem4bBergeUpperStmt : Prop :=
  ∀ (r m₀ : ℕ) (E_surp : ℝ), 2 ≤ r → 1 ≤ m₀ → 0 < E_surp →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (H : UniformHypergraph V E r),
        H.MaxDegLe D → H.MaxCodegLe m₀ →
        ∃ Q : ℕ, (Q : ℝ) ≤ (((r : ℝ) - 1) + E_surp) * (D : ℝ) ∧
          ∃ c : E → Fin Q, IsBergeAcyclicEdgeColoring H c ∧
            (m₀ = 1 → ∀ (k : ℕ) (cyc : BergeCycle H k) (c₁ c₂ : Fin Q),
              ∃ i : Fin k, c (cyc.es i) ≠ c₁ ∧ c (cyc.es i) ≠ c₂)

/-- `Fin n` / `Fin m` specialization of Theorem 4(b). -/
def Theorem4bBergeUpperFinStmt : Prop :=
  ∀ (r m₀ : ℕ) (E_surp : ℝ), 2 ≤ r → 1 ≤ m₀ → 0 < E_surp →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ (n m : ℕ) (H : UniformHypergraph (Fin n) (Fin m) r),
        H.MaxDegLe D → H.MaxCodegLe m₀ →
        ∃ Q : ℕ, (Q : ℝ) ≤ (((r : ℝ) - 1) + E_surp) * (D : ℝ) ∧
          ∃ c : Fin m → Fin Q, IsBergeAcyclicEdgeColoring H c

/-! ## Section 5: Theorem 5 (`thm:partial`) & Corollary 8.1 (`cor:ext`) -/

/-- `r`-subsets of `Fin n` (resources in the complete design model). -/
abbrev CompleteRes (n r : ℕ) := {A : Finset (Fin n) // A.card = r}

/-- `q`-subsets of `Fin n` (blocks in the complete design model). -/
abbrev CompleteBlock (n q : ℕ) := {B : Finset (Fin n) // B.card = q}

/-- A set of `q`-blocks is a packing if distinct blocks share no `r`-subset. -/
def IsCompletePacking {n q : ℕ} (r : ℕ) (S : Finset (CompleteBlock n q)) : Prop :=
  ∀ B₁ ∈ S, ∀ B₂ ∈ S, B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).card < r

/-- Girth `> g` for complete `(n, q, r)`-packings: no `2 ≤ j ≤ g` blocks span `≤ j(q - r) + r`
ground points. -/
def HasCompleteGirthGt {n q : ℕ} (r g : ℕ) (S : Finset (CompleteBlock n q)) : Prop :=
  ∀ T : Finset (CompleteBlock n q), T ⊆ S → 2 ≤ T.card → T.card ≤ g →
    T.card * (q - r) + r < (T.biUnion (fun B => B.1)).card

/-- Uncovered `r`-sets of a complete packing `S`. -/
def completeVac {n q r : ℕ} (S : Finset (CompleteBlock n q)) : Finset (CompleteRes n r) :=
  Finset.univ.filter (fun A => ∀ B ∈ S, ¬ A.1 ⊆ B.1)

/-- Transversal `r`-sets in `q` classes of size `n` (resources in the partite design model). -/
abbrev PartiteRes (q n r : ℕ) :=
  {A : Finset (Fin q × Fin n) // A.card = r ∧ ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁.1 = p₂.1 → p₁ = p₂}

/-- Transversal `q`-blocks in `q` classes of size `n`. -/
abbrev PartiteBlock (q n : ℕ) := Fin q → Fin n

/-- Ground point set of a transversal `q`-block. -/
def partiteBlockPts {q n : ℕ} (f : PartiteBlock q n) : Finset (Fin q × Fin n) :=
  Finset.univ.image (fun i => (i, f i))

/-- A set of transversal `q`-blocks is a packing if distinct blocks share fewer than `r` points. -/
def IsPartitePacking {q n : ℕ} (r : ℕ) (S : Finset (PartiteBlock q n)) : Prop :=
  ∀ f₁ ∈ S, ∀ f₂ ∈ S, f₁ ≠ f₂ → (partiteBlockPts f₁ ∩ partiteBlockPts f₂).card < r

/-- Girth `> g` for partite packings: no `2 ≤ j ≤ g` blocks span `≤ j(q - r) + r` points. -/
def HasPartiteGirthGt {q n : ℕ} (r g : ℕ) (S : Finset (PartiteBlock q n)) : Prop :=
  ∀ T : Finset (PartiteBlock q n), T ⊆ S → 2 ≤ T.card → T.card ≤ g →
    T.card * (q - r) + r < (T.biUnion partiteBlockPts).card

/-- Uncovered transversal `r`-sets of a partite packing `S`. -/
def partiteVac {q n r : ℕ} (S : Finset (PartiteBlock q n)) : Finset (PartiteRes q n r) :=
  Finset.univ.filter (fun A => ∀ f ∈ S, ¬ A.1 ⊆ partiteBlockPts f)

/-- **Theorem 5(a) (`thm:partial`(a))**: High-girth partial design laws with guaranteed packing
density `(1 - γ) N / s`, girth `> g`, and mixed inclusion/vacancy estimate `(1.5)`, for BOTH
the complete model and the partite transversal model. -/
def Theorem5aDesignStmt : Prop :=
  ∀ (q r g : ℕ) (γ η : ℝ), 2 ≤ r → r < q → 2 ≤ g → 0 < γ → 0 < η →
    -- Complete model
    (∃ (ξ θ : ℝ), 0 < ξ ∧ 0 < θ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N : ℕ := Nat.choose n r
      let D : ℕ := Nat.choose (n - r) (q - r)
      let s : ℕ := Nat.choose q r
      ∃ μ : FinDist (Finset (CompleteBlock n q)),
        (∀ S, 0 < μ.prob S →
          IsCompletePacking r S ∧ HasCompleteGirthGt r g S ∧
          (1 - γ) * (N : ℝ) / (s : ℝ) ≤ (S.card : ℝ)) ∧
        (∀ (F : Finset (CompleteBlock n q)) (H : Finset (CompleteRes n r)),
          F.card + H.card ≤ Nat.floor ((D : ℝ) ^ θ) →
          μ.probOf {S | F ⊆ S ∧ H ⊆ completeVac S} ≤
            ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η ^ H.card)) ∧
    -- Partite transversal model
    (∃ (ξ θ : ℝ), 0 < ξ ∧ 0 < θ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N : ℕ := Nat.choose q r * n ^ r
      let D : ℕ := n ^ (q - r)
      let s : ℕ := Nat.choose q r
      ∃ μ : FinDist (Finset (PartiteBlock q n)),
        (∀ S, 0 < μ.prob S →
          IsPartitePacking r S ∧ HasPartiteGirthGt r g S ∧
          (1 - γ) * (N : ℝ) / (s : ℝ) ≤ (S.card : ℝ)) ∧
        (∀ (F : Finset (PartiteBlock q n)) (H : Finset (PartiteRes q n r)),
          F.card + H.card ≤ Nat.floor ((D : ℝ) ^ θ) →
          μ.probOf {S | F ⊆ S ∧ H ⊆ partiteVac S} ≤
            ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η ^ H.card))

/-- A witness `(F_w, H_w)` of prescribed blocks and vacant resources for Corollary 8.1 (`cor:ext`). -/
structure ConfigWitness (Block Res : Type*) where
  blocks : Finset Block
  holes : Finset Res
  deriving DecidableEq

/-- **Corollary 8.1 (`cor:ext`)**: Rooted logarithmic configurations under the mixed law `(1.5)`. -/
def Corollary8LogConfStmt : Prop :=
  ∀ {Block Res : Type*} [Fintype Block] [DecidableEq Block] [Fintype Res] [DecidableEq Res]
    (vac : Finset Block → Finset Res) (μ : FinDist (Finset Block))
    (D : ℕ) (p_des η θ B : ℝ) (k₀ : ℕ)
    (W : Finset (ConfigWitness Block Res)),
    0 < p_des → 0 < η → η ≤ 1 → 0 < θ → 0 < B → 1 ≤ k₀ →
    (∀ w ∈ W, w.blocks.card + w.holes.card ≤ Nat.floor ((Real.log (D : ℝ)) ^ 2)) →
    k₀ * Nat.floor ((Real.log (D : ℝ)) ^ 2) ≤ Nat.floor ((D : ℝ) ^ θ) →
    (∀ (F : Finset Block) (H : Finset Res),
      F.card + H.card ≤ Nat.floor ((D : ℝ) ^ θ) →
      μ.probOf {S | F ⊆ S ∧ H ⊆ vac S} ≤ p_des ^ F.card * η ^ H.card) →
    (∀ (R : Finset (ConfigWitness Block Res)), R ⊆ W → R.card < k₀ →
      let P : Finset Block := R.biUnion ConfigWitness.blocks
      let V : Finset Res := R.biUnion ConfigWitness.holes
      ∑ w ∈ W \ R, p_des ^ (w.blocks \ P).card * η ^ (w.holes \ V).card ≤ B) →
    μ.probOf {S | (k₀ : ℝ) + 10 * B ≤
      ((W.filter (fun w => w.blocks ⊆ S ∧ w.holes ⊆ vac S)).card : ℝ)} ≤
      ((10 : ℝ)⁻¹) ^ k₀

/-- Proper partial edge coloring of a hypergraph. -/
def IsProperPartialHyperEdgeColoring {V : Type u} {E : Type v} {Col : Type w} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : UniformHypergraph V E r) (φ : E → Option Col) : Prop :=
  ∀ e₁ e₂ : E, e₁ ≠ e₂ → ¬ Disjoint (H.verts e₁) (H.verts e₂) →
    ∀ c : Col, φ e₁ = some c → φ e₂ = some c → False

/-- Partial hypergraph edge coloring excluding bichromatic Berge cycles of length `≥ 4`. -/
def IsBergeAcyclicPartialEdgeColoring {V : Type u} {E : Type v} {Col : Type w} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : UniformHypergraph V E r) (φ : E → Option Col) : Prop :=
  IsProperPartialHyperEdgeColoring H φ ∧
    ∀ (k : ℕ), 4 ≤ k → ∀ (cyc : BergeCycle H k) (c₁ c₂ : Col),
      ∃ i : Fin k, φ (cyc.es i) ≠ some c₁ ∧ φ (cyc.es i) ≠ some c₂

/-- **Theorem 5(b) (`thm:partial`(b))**: At the exact list threshold `Q = (r - 1) D`, arbitrary
lists admit a proper Berge-acyclic partial edge coloring with at most `ε D` blanks at every
vertex (excluding all bichromatic Berge cycles when `m₀ = 1`). -/
def Theorem5bPartialListStmt : Prop :=
  ∀ (r m₀ : ℕ) (ε : ℝ), 2 ≤ r → 1 ≤ m₀ → 0 < ε →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (H : UniformHypergraph V E r) {Col : Type w} [DecidableEq Col]
        (L : E → Finset Col),
        H.MaxDegLe D → H.MaxCodegLe m₀ →
        (∀ e : E, (r - 1) * D ≤ (L e).card) →
        ∃ φ : E → Option Col,
          (∀ e c, φ e = some c → c ∈ L e) ∧
          IsBergeAcyclicPartialEdgeColoring H φ ∧
          (m₀ = 1 → ∀ (k : ℕ) (cyc : BergeCycle H k) (c₁ c₂ : Col),
            ∃ i : Fin k, φ (cyc.es i) ≠ some c₁ ∧ φ (cyc.es i) ≠ some c₂) ∧
          (∀ x : V,
            ((Finset.univ.filter (fun e : E => x ∈ H.verts e ∧ φ e = none)).card : ℝ) ≤
              ε * (D : ℝ))

/-- `Fin n` / `Fin m` / `Fin N` specialization of Theorem 5(b). -/
def Theorem5bPartialListFinStmt : Prop :=
  ∀ (r m₀ : ℕ) (ε : ℝ), 2 ≤ r → 1 ≤ m₀ → 0 < ε →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ (n m N : ℕ) (H : UniformHypergraph (Fin n) (Fin m) r)
        (L : Fin m → Finset (Fin N)),
        H.MaxDegLe D → H.MaxCodegLe m₀ →
        (∀ e : Fin m, (r - 1) * D ≤ (L e).card) →
        ∃ φ : Fin m → Option (Fin N),
          (∀ e c, φ e = some c → c ∈ L e) ∧
          IsBergeAcyclicPartialEdgeColoring H φ ∧
          (∀ x : Fin n,
            ((Finset.univ.filter (fun e : Fin m => x ∈ H.verts e ∧ φ e = none)).card : ℝ) ≤
              ε * (D : ℝ))

/-- An alternating two-symbol cycle in a partial `D × D` array: `m ≥ 2` distinct rows and
`m` distinct columns whose alternating cells `(r_i, c_i)` and `(r_i, c_{i+1})` all hold symbols
from `{a, b}` (a bichromatic cycle of `K_{D, D}`). -/
structure ArrayAltCycle (D : ℕ) {Col : Type w} (φ : Fin D × Fin D → Option Col) (m : ℕ) where
  hm : 2 ≤ m
  rows : Fin m → Fin D
  cols : Fin m → Fin D
  rows_inj : Function.Injective rows
  cols_inj : Function.Injective cols
  a : Col
  b : Col
  hab : a ≠ b
  even_cell : ∀ i : Fin m, φ (rows i, cols i) = some a
  odd_cell : ∀ i : Fin m, φ (rows i, cols ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) = some b

/-- **Theorem 5(b) Partial Latin Array / Square Specialization**:
Arbitrary `D`-element lists per cell of a `D × D` array admit a partial filling of at least
`(1 - ε) D` cells in every row and column, with no repeated symbol in any row or column and
no alternating two-symbol cycle. -/
def Theorem5bPartialLatinArrayStmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {Col : Type w} [DecidableEq Col] (L : Fin D × Fin D → Finset Col),
        (∀ p, D ≤ (L p).card) →
        ∃ φ : Fin D × Fin D → Option Col,
          (∀ p c, φ p = some c → c ∈ L p) ∧
          (∀ r c₁ c₂ a, φ (r, c₁) = some a → φ (r, c₂) = some a → c₁ = c₂) ∧
          (∀ r₁ r₂ c a, φ (r₁, c) = some a → φ (r₂, c) = some a → r₁ = r₂) ∧
          (∀ r : Fin D, (1 - ε) * (D : ℝ) ≤ ((Finset.univ.filter (fun c => (φ (r, c)).isSome)).card : ℝ)) ∧
          (∀ c : Fin D, (1 - ε) * (D : ℝ) ≤ ((Finset.univ.filter (fun r => (φ (r, c)).isSome)).card : ℝ)) ∧
          (∀ m : ℕ, IsEmpty (ArrayAltCycle D φ m))

/-! ## Section 6: Pairwise Correspondence (DP) Barriers (Section 10, Propositions 6–8) -/

/-- The 4-cycle `C₄` on `Fin 4`. -/
def cycleGraph4 : SimpleGraph (Fin 4) where
  Adj i j := (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel cycleGraph4.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Two distinct edges of `G` are incident if they share a vertex. -/
def EdgesIncident {V : Type u} (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) : Prop :=
  e₁ ≠ e₂ ∧ ∃ x : V, x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)

/-- An incident-pair correspondence cover of `G` with fibers `Fiber e`: a symmetric matching
between `Fiber e₁` and `Fiber e₂` for every incident pair `e₁, e₂`. -/
structure IncidentCover {V : Type u} (G : SimpleGraph V) (Fiber : G.edgeSet → Type v) where
  rel : ∀ {e₁ e₂ : G.edgeSet}, EdgesIncident G e₁ e₂ → Fiber e₁ → Fiber e₂ → Prop
  symm : ∀ {e₁ e₂} (h : EdgesIncident G e₁ e₂) (a : Fiber e₁) (b : Fiber e₂),
    rel h a b → rel ⟨h.1.symm, let ⟨x, hx1, hx2⟩ := h.2; ⟨x, hx2, hx1⟩⟩ b a
  inj_right : ∀ {e₁ e₂} (h : EdgesIncident G e₁ e₂) (a : Fiber e₁) (b₁ b₂ : Fiber e₂),
    rel h a b₁ → rel h a b₂ → b₁ = b₂

/-- Equality-list incident correspondence cover induced by `L : G.edgeSet → Finset Col`. -/
def equalityListIncidentCover {V : Type u} {Col : Type v} (G : SimpleGraph V)
    (L : G.edgeSet → Finset Col) : IncidentCover G (fun e => {c : Col // c ∈ L e}) where
  rel _ a b := a.1 = b.1
  symm _ _ _ h := h.symm
  inj_right _ _ _ _ h1 h2 := Subtype.ext (h1.symm.trans h2)

/-- Fiberwise isomorphism between two incident correspondence covers of `G`. -/
structure IncidentCoverIso {V : Type u} (G : SimpleGraph V)
    {F₁ F₂ : G.edgeSet → Type v} (C₁ : IncidentCover G F₁) (C₂ : IncidentCover G F₂) where
  fiberEquiv : ∀ e : G.edgeSet, F₁ e ≃ F₂ e
  map_rel : ∀ {e₁ e₂} (h : EdgesIncident G e₁ e₂) (a : F₁ e₁) (b : F₁ e₂),
    C₁.rel h a b ↔ C₂.rel h (fiberEquiv e₁ a) (fiberEquiv e₂ b)

/-- Cross-fiber adjacency in an incident cover `C`. -/
def IncidentCover.CrossAdj {V : Type u} {G : SimpleGraph V} {Fiber : G.edgeSet → Type v}
    (C : IncidentCover G Fiber) (p q : Σ e : G.edgeSet, Fiber e) : Prop :=
  ∃ h : EdgesIncident G p.1 q.1, C.rel h p.2 q.2

/-- **Proposition 6 (`prop:cover`)**:
1. On `C₄`, for every `Q ≥ 1`, there exist two `Q`-list assignments whose induced incident-pair
   correspondence covers are fiberwise isomorphic, yet one admits a proper 2-color transversal
   while every transversal of the other uses 4 distinct colors.
2. On `C₄` with fibers `Fin Q` (`Q ≥ 1`), there is a full permutation incident cover (each
   incident matching is a bijection) whose cross-fiber graph is connected, so an entire fiber
   lies inside a single connected component. -/
def Section10PropCoverStmt : Prop :=
  (∀ Q : ℕ, 1 ≤ Q →
    ∃ (L₁ L₂ : cycleGraph4.edgeSet → Finset ℕ),
      (∀ e, (L₁ e).card = Q ∧ (L₂ e).card = Q) ∧
      Nonempty (IncidentCoverIso cycleGraph4
        (equalityListIncidentCover cycleGraph4 L₁)
        (equalityListIncidentCover cycleGraph4 L₂)) ∧
      (∃ c : cycleGraph4.edgeSet → ℕ, (∀ e, c e ∈ L₁ e) ∧ IsProperEdgeColoringCol cycleGraph4 c ∧
        (Finset.univ.image c).card ≤ 2) ∧
      (∀ c : cycleGraph4.edgeSet → ℕ, (∀ e, c e ∈ L₂ e) → (Finset.univ.image c).card = 4)) ∧
  (∀ Q : ℕ, 1 ≤ Q →
    ∃ C : IncidentCover cycleGraph4 (fun _ => Fin Q),
      (∀ {e₁ e₂} (h : EdgesIncident cycleGraph4 e₁ e₂),
        (∀ a : Fin Q, ∃ b : Fin Q, C.rel h a b) ∧
        (∀ b : Fin Q, ∃ a : Fin Q, C.rel h a b)) ∧
      (∀ p q : Σ _e : cycleGraph4.edgeSet, Fin Q,
        Relation.ReflTransGen C.CrossAdj p q))

/-- Binary-factor incidence graph on a `D`-star with common list `Fin Q`:
an assignment `(e, c)` survives short incidence-cycle pruning (`T ≥ 6`) only if at most one
other spoke also sampled `c` (otherwise three sampled spokes with label `c` and their three
binary conflict factors form a simple incidence 6-cycle). -/
def starBinarySurvives (D Q : ℕ) (s : Fin D × Fin Q → Bool) (e₀ : Fin D) (c : Fin Q) : Prop :=
  s (e₀, c) = true ∧ (Finset.univ.filter (fun e : Fin D => e ≠ e₀ ∧ s (e, c) = true)).card ≤ 1

/-- **Proposition 7 (`prop:star`)**: In the binary-factor representation of incident conflicts
on a `D`-star with common lists of size `Q = ⌈α D⌉` (`α > 1`) and independent sampling
probability `p = d / Q` (`d = ⌊D^ν⌋`, `0 < ν < 1`), short incidence-cycle pruning (`T ≥ 6`)
leaves a specified spoke empty with probability tending to `1`: specifically,
`Pr(∃ c, survives (e₀, c)) ≤ Q * p * ((1 - p)^(D - 1) + (D - 1) * p * (1 - p)^(D - 2)) → 0`. -/
def Section10PropStarStmt : Prop :=
  ∀ (α ν : ℝ), 1 < α → 0 < ν → ν < 1 →
    ∀ ε : ℝ, 0 < ε →
      ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
        let Q : ℕ := Nat.ceil (α * (D : ℝ))
        let d : ℕ := Nat.floor ((D : ℝ) ^ ν)
        let p : ℝ := (d : ℝ) / (Q : ℝ)
        ∀ (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e₀ : Fin D),
          let μ := constBernoulliProd (ι := Fin D × Fin Q) p hp0 hp1
          μ.probOf {s | ∃ c : Fin Q, starBinarySurvives D Q s e₀ c} ≤
            (Q : ℝ) * p * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2)) ∧
          μ.probOf {s | ∃ c : Fin Q, starBinarySurvives D Q s e₀ c} ≤ ε

/-- An all-pairs permutation correspondence cover on `G` with fibers `Fin Q`. -/
structure FullPermCover {V : Type u} (G : SimpleGraph V) (Q : ℕ) where
  perm : ∀ {e₁ e₂ : G.edgeSet}, e₁ ≠ e₂ → Equiv.Perm (Fin Q)
  symm : ∀ {e₁ e₂ : G.edgeSet} (h : e₁ ≠ e₂), (perm h).symm = perm h.symm

/-- A selection `σ : G.edgeSet → Fin Q` is proper under `C` if no incident pair matches. -/
def FullPermCover.IsProper {V : Type u} {G : SimpleGraph V} {Q : ℕ}
    (C : FullPermCover G Q) (σ : G.edgeSet → Fin Q) : Prop :=
  ∀ {e₁ e₂ : G.edgeSet} (h : EdgesIncident G e₁ e₂), C.perm h.1 (σ e₁) ≠ σ e₂

/-- All-pairs alternation along a list of distinct edges `es`:
both interpretations (consecutive same-parity match AND pairwise same-parity match), together
with opposite-parity nonmatches. -/
def FullPermCover.IsAllPairsAlternating {V : Type u} {G : SimpleGraph V} {Q : ℕ}
    (C : FullPermCover G Q) (σ : G.edgeSet → Fin Q) (es : List G.edgeSet) : Prop :=
  es.Nodup ∧
  -- Pairwise same-parity match (which implies consecutive same-parity match!)
  (∀ (i j : Fin es.length), i ≠ j → i.1 % 2 = j.1 % 2 →
    ∀ hne : es[i] ≠ es[j], C.perm hne (σ es[i]) = σ es[j]) ∧
  -- Opposite-parity nonmatch
  (∀ (i j : Fin es.length), i.1 % 2 ≠ j.1 % 2 →
    ∀ hne : es[i] ≠ es[j], C.perm hne (σ es[i]) ≠ σ es[j])

/-- **Proposition 8 (`prop:tree`)**: For every `D ≥ 3`, `Q ≥ D`, and fixed depth `R_depth ≥ 2`,
there exists a finite `D`-regular simple graph `G` of girth `> 2 * R_depth + 2`, a root `v₀`,
an all-pairs permutation cover `C` with fiber size `Q`, and a proper selection `σ` such that:
for every descending simple path `v₀, v₁, ..., v_m` (`2 ≤ m < R_depth`) from `v₀` in the tree
ball of radius `R_depth`, ALL `D - 1` forward neighbors `w ≠ v_{m-1}` of `v_m` extend the edge
list into a valid all-pairs alternating path (satisfying both consecutive and pairwise
same-parity matching, plus opposite-parity nonmatching). -/
def Section10PropTreeStmt : Prop :=
  ∀ (D Q R_depth : ℕ), 3 ≤ D → D ≤ Q → 2 ≤ R_depth →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (v₀ : V) (C : FullPermCover G Q) (σ : G.edgeSet → Fin Q),
      (∀ v : V, G.degree v = D) ∧
      HasGirthAtLeast G (2 * R_depth + 3) ∧
      C.IsProper σ ∧
      -- Every simple path from `v₀` of edge-length `2 ≤ m < R_depth` has `D - 1` valid
      -- all-pairs alternating forward extensions!
      ∀ (m : ℕ), 2 ≤ m → m < R_depth →
        ∀ (u : V) (p : G.Walk v₀ u), p.IsPath → p.length = m →
          ∀ (w : V) (hw : G.Adj u w), w ∉ p.support →
            let p_ext : G.Walk v₀ w := p.concat hw
            let es : List G.edgeSet :=
              p_ext.edges.pmap (fun e he => ⟨e, he⟩) (fun _ he => p_ext.edges_subset_edgeSet he)
            C.IsAllPairsAlternating σ es

/-! ## Section 7: Universe-Lifting Lemmas (Pure Mathlib Transports) -/

/-- Graph isomorphism preserves `IsAcyclicEdgeColoringCol`. -/
theorem IsAcyclicEdgeColoringCol.comap_iso {V : Type u} {W : Type w} {Col : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {c' : G'.edgeSet → Col} (hc' : IsAcyclicEdgeColoringCol G' c') :
    IsAcyclicEdgeColoringCol G (fun e => c' (iso.mapEdgeSet e)) := by
  refine ⟨?_, ?_⟩
  · intro e₁ e₂ hne ⟨x, hx₁, hx₂⟩
    apply hc'.1 (iso.mapEdgeSet e₁) (iso.mapEdgeSet e₂)
    · exact fun h => hne (iso.mapEdgeSet.injective h)
    · exact ⟨iso x, Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩, Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩⟩
  · intro w p hp c₁ c₂
    have hp' : (p.map iso.toHom).IsCycle := hp.map iso.injective
    obtain ⟨e', he'_mem, hc₁, hc₂⟩ := hc'.2 (p.map iso.toHom) hp' c₁ c₂
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he'_mem
    rcases he'_mem with ⟨e₀, he₀_mem, he₀_eq⟩
    have he₀_edge : e₀ ∈ G.edgeSet := p.edges_subset_edgeSet he₀_mem
    refine ⟨⟨e₀, he₀_edge⟩, he₀_mem, ?_⟩
    have hmap : iso.mapEdgeSet ⟨e₀, he₀_edge⟩ = e' := Subtype.ext he₀_eq
    simpa [hmap] using And.intro hc₁ hc₂

/-- Post-composition by an injective color map preserves `IsAcyclicEdgeColoringCol`. -/
theorem IsAcyclicEdgeColoringCol.comp_inj {V : Type u} {Col₁ : Type v} {Col₂ : Type w}
    {G : SimpleGraph V} {c : G.edgeSet → Col₁} (hc : IsAcyclicEdgeColoringCol G c)
    {f : Col₁ → Col₂} (hf : Function.Injective f) :
    IsAcyclicEdgeColoringCol G (fun e => f (c e)) := by
  refine ⟨?_, ?_⟩
  · intro e₁ e₂ hne hsh hEq
    exact hc.1 e₁ e₂ hne hsh (hf hEq)
  · intro w p hp c₁ c₂
    by_cases h1 : ∃ a₁, f a₁ = c₁
    · rcases h1 with ⟨a₁, rfl⟩
      by_cases h2 : ∃ a₂, f a₂ = c₂
      · rcases h2 with ⟨a₂, rfl⟩
        obtain ⟨e, he, hne1, hne2⟩ := hc.2 p hp a₁ a₂
        exact ⟨e, he, fun h => hne1 (hf h), fun h => hne2 (hf h)⟩
      · obtain ⟨e, he, hne1, _⟩ := hc.2 p hp a₁ a₁
        exact ⟨e, he, fun h => hne1 (hf h), fun h => h2 ⟨c e, h⟩⟩
    · by_cases h2 : ∃ a₂, f a₂ = c₂
      · rcases h2 with ⟨a₂, rfl⟩
        obtain ⟨e, he, _, hne2⟩ := hc.2 p hp a₂ a₂
        exact ⟨e, he, fun h => h1 ⟨c e, h⟩, fun h => hne2 (hf h)⟩
      · have hne_e : p.edges ≠ [] := by
          intro hnil
          have := p.length_edges
          rw [hnil, List.length_nil] at this
          have := hp.three_le_length
          omega
        obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil p.edges hne_e
        exact ⟨⟨e₀, p.edges_subset_edgeSet he₀⟩, he₀,
          fun h => h1 ⟨c _, h⟩, fun h => h2 ⟨c _, h⟩⟩

/-- Lift Theorem 2 (`thm:list`) from `Fin n` / `Fin N` to arbitrary `V : Type u` and `Col : Type v`. -/
theorem lift_theorem2_list :
    Theorem2ListAcyclicFinStmt → Theorem2ListAcyclicStmt.{u, v} := by
  intro hfin E hE
  obtain ⟨D₀, hD₀⟩ := hfin E hE
  refine ⟨D₀, fun D hD {V} _ G _ {Col} _ L hdeg hL => ?_⟩
  classical
  let n := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso := G.overFinIso (rfl : Fintype.card V = n)
  have hdeg' : G'.maxDegree ≤ D := by rw [← iso.maxDegree_eq]; exact hdeg
  let U : Finset Col := Finset.univ.biUnion L
  let N := U.card
  let eCol : {c : Col // c ∈ U} ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let L' : G'.edgeSet → Finset (Fin N) := fun e' =>
    let e := iso.mapEdgeSet.symm e'
    (L e).attach.image (fun x => eCol ⟨x.1, Finset.mem_biUnion.2 ⟨e, Finset.mem_univ e, x.2⟩⟩)
  have hL' : ∀ e' : G'.edgeSet, Nat.floor ((1 + E) * (D : ℝ)) ≤ (L' e').card := by
    intro e'
    let e := iso.mapEdgeSet.symm e'
    have hinj : Function.Injective
        (fun x : {c : Col // c ∈ L e} =>
          eCol ⟨x.1, Finset.mem_biUnion.2 ⟨e, Finset.mem_univ e, x.2⟩⟩) := by
      intro x y h
      have hU := eCol.injective h
      exact Subtype.ext (congrArg (Subtype.val : {c : Col // c ∈ U} → Col) hU)
    have hcard : (L' e').card = (L e).card := by
      dsimp [L']
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [hcard]
    exact hL e
  obtain ⟨c', hc'L, hc'ac⟩ := hD₀ D hD n N G' L' hdeg' hL'
  let fCol : Fin N → Col := fun k => (eCol.symm k).1
  have hfCol_inj : Function.Injective fCol := by
    intro k₁ k₂ h
    exact eCol.symm.injective (Subtype.ext h)
  refine ⟨fun e => fCol (c' (iso.mapEdgeSet e)), ?_, ?_⟩
  · intro e
    have hmem := hc'L (iso.mapEdgeSet e)
    dsimp [L'] at hmem
    rcases Finset.mem_image.1 hmem with ⟨x, _, hx_eq⟩
    have hsym : iso.mapEdgeSet.symm (iso.mapEdgeSet e) = e := iso.mapEdgeSet.symm_apply_apply e
    have hval : fCol (c' (iso.mapEdgeSet e)) = x.1 := by
      dsimp [fCol]
      rw [← hx_eq, Equiv.symm_apply_apply]
    dsimp only
    rw [hval]
    set c0 : Col := x.1
    have hxmem : c0 ∈ L (iso.mapEdgeSet.symm (iso.mapEdgeSet e)) := x.2
    rwa [hsym] at hxmem
  · exact (hc'ac.comap_iso iso).comp_inj hfCol_inj

/-- Derive the ordinary-palette Asymptotic Acyclic Edge Coloring Conjecture
(`Theorem2OrdinaryAcyclicEdgeStmt`) from `Theorem2ListAcyclicStmt` by taking the constant
list `Finset.univ : Finset (Fin ⌊(1 + E) D⌋)`. -/
theorem ordinary_of_list_theorem2 :
    Theorem2ListAcyclicStmt.{u, 0} → Theorem2OrdinaryAcyclicEdgeStmt.{u} := by
  intro hlist E hE
  obtain ⟨D₀, hD₀⟩ := hlist E hE
  refine ⟨D₀, fun D hD {V} _ G _ hdeg => ?_⟩
  let Q : ℕ := Nat.floor ((1 + E) * (D : ℝ))
  have hQ_le : (Q : ℝ) ≤ (1 + E) * (D : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg D))
  have hL : ∀ _e : G.edgeSet,
      Nat.floor ((1 + E) * (D : ℝ)) ≤ (Finset.univ : Finset (Fin Q)).card := by
    intro _e
    simp [Q]
  obtain ⟨c, _, hc⟩ := hD₀ D hD G (fun _ => (Finset.univ : Finset (Fin Q))) hdeg hL
  exact ⟨Q, hQ_le, c, hc⟩

/-- Graph isomorphism preserves `IsAcyclicTotalColoring`. -/
theorem IsAcyclicTotalColoring.comap_iso {V : Type u} {W : Type w}
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {Q : ℕ} {cv' : W → Fin Q} {ce' : G'.edgeSet → Fin Q}
    (h : IsAcyclicTotalColoring G' Q cv' ce') :
    IsAcyclicTotalColoring G Q (fun x => cv' (iso x)) (fun e => ce' (iso.mapEdgeSet e)) := by
  have he_ac : IsAcyclicEdgeColoringCol G (fun e => ce' (iso.mapEdgeSet e)) :=
    IsAcyclicEdgeColoringCol.comap_iso iso ⟨h.1.2.1, h.2.1⟩
  refine ⟨⟨?_, he_ac.1, ?_⟩, he_ac.2, ?_⟩
  · intro u v huv
    exact h.1.1 (iso u) (iso v) (iso.map_adj_iff.2 huv)
  · intro e x hx
    exact h.1.2.2 (iso.mapEdgeSet e) (iso x) (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
  · intro w p hp c₁ c₂ c₃
    have hp' : (p.map iso.toHom).IsCycle := hp.map iso.injective
    rcases h.2.2 (p.map iso.toHom) hp' c₁ c₂ c₃ with
      ⟨y, hy_mem, h1, h2, h3⟩ | ⟨e', he'_mem, h1, h2, h3⟩
    · left
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hy_mem
      rcases hy_mem with ⟨x, hx_mem, rfl⟩
      exact ⟨x, hx_mem, h1, h2, h3⟩
    · right
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at he'_mem
      rcases he'_mem with ⟨e₀, he₀_mem, he₀_eq⟩
      have he₀_edge : e₀ ∈ G.edgeSet := p.edges_subset_edgeSet he₀_mem
      have hmap : iso.mapEdgeSet ⟨e₀, he₀_edge⟩ = e' := Subtype.ext he₀_eq
      exact ⟨⟨e₀, he₀_edge⟩, he₀_mem, by simpa [hmap] using h1,
        by simpa [hmap] using h2, by simpa [hmap] using h3⟩

/-- Lift Theorem 3 (`thm:total`) from `Fin n` to arbitrary finite `V : Type u`. -/
theorem lift_theorem3_total :
    Theorem3TotalAcyclicFinStmt → Theorem3TotalAcyclicStmt.{u} := by
  intro hfin E hE
  obtain ⟨D₀, hD₀⟩ := hfin E hE
  refine ⟨D₀, fun D hD {V} _ G _ hdeg => ?_⟩
  classical
  let n := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso := G.overFinIso (rfl : Fintype.card V = n)
  have hdeg' : G'.maxDegree ≤ D := by rw [← iso.maxDegree_eq]; exact hdeg
  obtain ⟨Q, hQ, cv', ce', htot⟩ := hD₀ D hD n G' hdeg'
  exact ⟨Q, hQ, _, _, htot.comap_iso iso⟩

/-- Transport a `UniformHypergraph` along equivalences `eV : V ≃ V'` and `eE : E ≃ E'`. -/
def UniformHypergraph.mapEquiv {V : Type u} {E : Type v} {V' : Type w} {E' : Type*} {r : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (H : UniformHypergraph V E r) (eV : V ≃ V') (eE : E ≃ E') :
    UniformHypergraph V' E' r where
  verts e' := (H.verts (eE.symm e')).map eV.toEmbedding
  unif e' := by rw [Finset.card_map, H.unif]

/-- Lift Theorem 4(b) (`thm:berge`(b)) from `Fin n` / `Fin m` to arbitrary finite `V, E`. -/
theorem lift_theorem4b_berge :
    Theorem4bBergeUpperFinStmt → Theorem4bBergeUpperStmt.{u, v} := by
  intro hfin r m₀ E_surp hr hm₀ hE
  obtain ⟨D₀, hD₀⟩ := hfin r m₀ E_surp hr hm₀ hE
  refine ⟨D₀, fun D hD {V E} _ _ _ _ H hdeg hcodeg => ?_⟩
  classical
  let n := Fintype.card V
  let m := Fintype.card E
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eE : E ≃ Fin m := Fintype.equivFin E
  let H' := H.mapEquiv eV eE
  have hdeg' : H'.MaxDegLe D := by
    intro x'
    have hcard : H'.deg x' = H.deg (eV.symm x') := by
      unfold UniformHypergraph.deg H' UniformHypergraph.mapEquiv
      refine Finset.card_bij (fun e' _ => eE.symm e') ?_ ?_ ?_
      · intro e' he'
        have hx := (Finset.mem_filter.1 he').2
        rcases Finset.mem_map.1 hx with ⟨y, hy, hyEq⟩
        have hyx : y = eV.symm x' := by simpa using congrArg eV.symm hyEq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hyx ▸ hy⟩
      · intro a _ b _ h; exact eE.symm.injective h
      · intro e he
        refine ⟨eE e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eE.symm_apply_apply e⟩
        refine Finset.mem_map.2 ⟨eV.symm x', ?_, by simp⟩
        simpa [eE.symm_apply_apply] using (Finset.mem_filter.1 he).2
    rw [hcard]
    exact hdeg _
  have hcodeg' : H'.MaxCodegLe m₀ := by
    intro x' y' hne
    have hcard : H'.pairCodeg x' y' = H.pairCodeg (eV.symm x') (eV.symm y') := by
      unfold UniformHypergraph.pairCodeg H' UniformHypergraph.mapEquiv
      refine Finset.card_bij (fun e' _ => eE.symm e') ?_ ?_ ?_
      · intro e' he'
        rcases (Finset.mem_filter.1 he').2 with ⟨hx, hy⟩
        rcases Finset.mem_map.1 hx with ⟨a, ha, haEq⟩
        rcases Finset.mem_map.1 hy with ⟨b, hb, hbEq⟩
        have hax : a = eV.symm x' := by simpa using congrArg eV.symm haEq
        have hby : b = eV.symm y' := by simpa using congrArg eV.symm hbEq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hax ▸ ha, hby ▸ hb⟩
      · intro a _ b _ h; exact eE.symm.injective h
      · intro e he
        rcases (Finset.mem_filter.1 he).2 with ⟨hx, hy⟩
        refine ⟨eE e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, eE.symm_apply_apply e⟩
        · exact Finset.mem_map.2 ⟨eV.symm x', by simpa [eE.symm_apply_apply] using hx, by simp⟩
        · exact Finset.mem_map.2 ⟨eV.symm y', by simpa [eE.symm_apply_apply] using hy, by simp⟩
    rw [hcard]
    exact hcodeg _ _ (fun h => hne (eV.symm.injective h))
  obtain ⟨Q, hQ, c', hc'⟩ := hD₀ D hD n m H' hdeg' hcodeg'
  let c : E → Fin Q := fun e => c' (eE e)
  have hc : IsBergeAcyclicEdgeColoring H c := by
    refine ⟨?_, ?_⟩
    · intro e₁ e₂ hne hnd
      apply hc'.1 (eE e₁) (eE e₂) (fun h => hne (eE.injective h))
      rw [Finset.not_disjoint_iff] at hnd ⊢
      rcases hnd with ⟨x, hx1, hx2⟩
      refine ⟨eV x, ?_, ?_⟩
      · exact Finset.mem_map.2 ⟨x, by simpa [H', UniformHypergraph.mapEquiv] using hx1, rfl⟩
      · exact Finset.mem_map.2 ⟨x, by simpa [H', UniformHypergraph.mapEquiv] using hx2, rfl⟩
    · intro k hk cyc c₁ c₂
      let cyc' : BergeCycle H' k :=
        { hk := cyc.hk
          vs := fun i => eV (cyc.vs i)
          es := fun i => eE (cyc.es i)
          vs_inj := fun a b h => cyc.vs_inj (eV.injective h)
          es_inj := fun a b h => cyc.es_inj (eE.injective h)
          inc_left := fun i => Finset.mem_map.2
            ⟨cyc.vs i, by simpa [H', UniformHypergraph.mapEquiv] using cyc.inc_left i, rfl⟩
          inc_right := fun i => Finset.mem_map.2
            ⟨cyc.vs ⟨(i.1 + 1) % k, _⟩,
              by simpa [H', UniformHypergraph.mapEquiv] using cyc.inc_right i, rfl⟩ }
      exact hc'.2 k hk cyc' c₁ c₂
  refine ⟨Q, hQ, c, hc, ?_⟩
  intro hm1 k cyc c₁ c₂
  have hk2 := cyc.hk
  by_cases hk4 : 4 ≤ k
  · exact hc.2 k hk4 cyc c₁ c₂
  · by_cases hk2_eq : k = 2
    · subst hk2_eq; subst hm1
      exact False.elim (no_bergeCycle_two_of_linear hcodeg cyc)
    · have hk3 : k = 3 := by omega
      subst hk3
      have h01 : c (cyc.es ⟨0, by omega⟩) ≠ c (cyc.es ⟨1, by omega⟩) := by
        apply hc.1 _ _ (fun h => by have := cyc.es_inj h; simp at this)
        rw [Finset.not_disjoint_iff]
        exact ⟨cyc.vs ⟨1, by omega⟩, by simpa using cyc.inc_right ⟨0, by omega⟩,
          cyc.inc_left ⟨1, by omega⟩⟩
      have h12 : c (cyc.es ⟨1, by omega⟩) ≠ c (cyc.es ⟨2, by omega⟩) := by
        apply hc.1 _ _ (fun h => by have := cyc.es_inj h; simp at this)
        rw [Finset.not_disjoint_iff]
        exact ⟨cyc.vs ⟨2, by omega⟩, by simpa using cyc.inc_right ⟨1, by omega⟩,
          cyc.inc_left ⟨2, by omega⟩⟩
      have h20 : c (cyc.es ⟨2, by omega⟩) ≠ c (cyc.es ⟨0, by omega⟩) := by
        apply hc.1 _ _ (fun h => by have := cyc.es_inj h; simp at this)
        rw [Finset.not_disjoint_iff]
        exact ⟨cyc.vs ⟨0, by omega⟩, by simpa using cyc.inc_right ⟨2, by omega⟩,
          cyc.inc_left ⟨0, by omega⟩⟩
      by_cases ha : c (cyc.es ⟨0, by omega⟩) ≠ c₁ ∧ c (cyc.es ⟨0, by omega⟩) ≠ c₂
      · exact ⟨⟨0, by omega⟩, ha⟩
      · by_cases hb : c (cyc.es ⟨1, by omega⟩) ≠ c₁ ∧ c (cyc.es ⟨1, by omega⟩) ≠ c₂
        · exact ⟨⟨1, by omega⟩, hb⟩
        · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
          · intro hEq
            push Not at ha hb
            by_cases h0c1 : c (cyc.es ⟨0, by omega⟩) = c₁
            · exact h20 (hEq.trans h0c1.symm)
            · have h0c2 := ha h0c1
              by_cases h1c1 : c (cyc.es ⟨1, by omega⟩) = c₁
              · exact h12 (h1c1.trans hEq.symm)
              · exact h01 (h0c2.trans (hb h1c1).symm)
          · intro hEq
            push Not at ha hb
            by_cases h0c1 : c (cyc.es ⟨0, by omega⟩) = c₁
            · by_cases h1c1 : c (cyc.es ⟨1, by omega⟩) = c₁
              · exact h01 (h0c1.trans h1c1.symm)
              · exact h12 ((hb h1c1).trans hEq.symm)
            · exact h20 (hEq.trans (ha h0c1).symm)

/-- Lift Theorem 5(b) (`thm:partial`(b)) from `Fin n` / `Fin m` / `Fin N` to arbitrary `V, E, Col`. -/
theorem lift_theorem5b_partial :
    Theorem5bPartialListFinStmt → Theorem5bPartialListStmt.{u, v, w} := by
  intro hfin r m₀ ε hr hm₀ hε
  obtain ⟨D₀, hD₀⟩ := hfin r m₀ ε hr hm₀ hε
  refine ⟨D₀, fun D hD {V E} _ _ _ _ H {Col} _ L hdeg hcodeg hL => ?_⟩
  classical
  let n := Fintype.card V
  let m := Fintype.card E
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eE : E ≃ Fin m := Fintype.equivFin E
  let H' := H.mapEquiv eV eE
  let U : Finset Col := Finset.univ.biUnion L
  let N := U.card
  let eCol : {c : Col // c ∈ U} ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let L' : Fin m → Finset (Fin N) := fun e' =>
    let e := eE.symm e'
    (L e).attach.image (fun x => eCol ⟨x.1, Finset.mem_biUnion.2 ⟨e, Finset.mem_univ e, x.2⟩⟩)
  have hdeg' : H'.MaxDegLe D := by
    intro x'
    have hcard : H'.deg x' = H.deg (eV.symm x') := by
      unfold UniformHypergraph.deg H' UniformHypergraph.mapEquiv
      refine Finset.card_bij (fun e' _ => eE.symm e') ?_ ?_ ?_
      · intro e' he'
        rcases Finset.mem_map.1 (Finset.mem_filter.1 he').2 with ⟨y, hy, hyEq⟩
        have hyx : y = eV.symm x' := by simpa using congrArg eV.symm hyEq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hyx ▸ hy⟩
      · intro a _ b _ h; exact eE.symm.injective h
      · intro e he
        refine ⟨eE e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eE.symm_apply_apply e⟩
        exact Finset.mem_map.2 ⟨eV.symm x', by simpa [eE.symm_apply_apply] using (Finset.mem_filter.1 he).2, by simp⟩
    rw [hcard]; exact hdeg _
  have hcodeg' : H'.MaxCodegLe m₀ := by
    intro x' y' hne
    have hcard : H'.pairCodeg x' y' = H.pairCodeg (eV.symm x') (eV.symm y') := by
      unfold UniformHypergraph.pairCodeg H' UniformHypergraph.mapEquiv
      refine Finset.card_bij (fun e' _ => eE.symm e') ?_ ?_ ?_
      · intro e' he'
        rcases (Finset.mem_filter.1 he').2 with ⟨hx, hy⟩
        rcases Finset.mem_map.1 hx with ⟨a, ha, haEq⟩
        rcases Finset.mem_map.1 hy with ⟨b, hb, hbEq⟩
        have hax : a = eV.symm x' := by simpa using congrArg eV.symm haEq
        have hby : b = eV.symm y' := by simpa using congrArg eV.symm hbEq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hax ▸ ha, hby ▸ hb⟩
      · intro a _ b _ h; exact eE.symm.injective h
      · intro e he
        rcases (Finset.mem_filter.1 he).2 with ⟨hx, hy⟩
        refine ⟨eE e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, eE.symm_apply_apply e⟩
        · exact Finset.mem_map.2 ⟨eV.symm x', by simpa [eE.symm_apply_apply] using hx, by simp⟩
        · exact Finset.mem_map.2 ⟨eV.symm y', by simpa [eE.symm_apply_apply] using hy, by simp⟩
    rw [hcard]; exact hcodeg _ _ (fun h => hne (eV.symm.injective h))
  have hL' : ∀ e' : Fin m, (r - 1) * D ≤ (L' e').card := by
    intro e'
    let e := eE.symm e'
    have hinj : Function.Injective
        (fun x : {c : Col // c ∈ L e} =>
          eCol ⟨x.1, Finset.mem_biUnion.2 ⟨e, Finset.mem_univ e, x.2⟩⟩) := by
      intro x y h
      exact Subtype.ext (congrArg (Subtype.val : {c : Col // c ∈ U} → Col) (eCol.injective h))
    have hcard : (L' e').card = (L e).card := by
      dsimp [L']; rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [hcard]; exact hL e
  obtain ⟨φ', hφ'L, hφ'ac, hφ'bl⟩ := hD₀ D hD n m N H' L' hdeg' hcodeg' hL'
  let fCol : Fin N → Col := fun k => (eCol.symm k).1
  have hfCol_inj : Function.Injective fCol := fun k₁ k₂ h => eCol.symm.injective (Subtype.ext h)
  let φ : E → Option Col := fun e => (φ' (eE e)).map fCol
  have hφ_prop : IsProperPartialHyperEdgeColoring H φ := by
    intro e₁ e₂ hne hnd c h1 h2
    dsimp [φ] at h1 h2
    rcases Option.map_eq_some_iff.1 h1 with ⟨k₁, hk1, hfk1⟩
    rcases Option.map_eq_some_iff.1 h2 with ⟨k₂, hk2, hfk2⟩
    have hk_eq : k₁ = k₂ := hfCol_inj (hfk1.trans hfk2.symm)
    subst hk_eq
    apply hφ'ac.1 (eE e₁) (eE e₂) (fun h => hne (eE.injective h)) _ k₁ hk1 hk2
    rw [Finset.not_disjoint_iff] at hnd ⊢
    rcases hnd with ⟨x, hx1, hx2⟩
    refine ⟨eV x, ?_, ?_⟩
    · exact Finset.mem_map.2 ⟨x, by simpa [H', UniformHypergraph.mapEquiv] using hx1, rfl⟩
    · exact Finset.mem_map.2 ⟨x, by simpa [H', UniformHypergraph.mapEquiv] using hx2, rfl⟩
  have hφ_ac : IsBergeAcyclicPartialEdgeColoring H φ := by
    refine ⟨hφ_prop, fun k hk cyc c₁ c₂ => ?_⟩
    let cyc' : BergeCycle H' k :=
      { hk := cyc.hk
        vs := fun i => eV (cyc.vs i)
        es := fun i => eE (cyc.es i)
        vs_inj := fun a b h => cyc.vs_inj (eV.injective h)
        es_inj := fun a b h => cyc.es_inj (eE.injective h)
        inc_left := fun i => Finset.mem_map.2
          ⟨cyc.vs i, by simpa [H', UniformHypergraph.mapEquiv] using cyc.inc_left i, rfl⟩
        inc_right := fun i => Finset.mem_map.2
          ⟨cyc.vs ⟨(i.1 + 1) % k, _⟩,
            by simpa [H', UniformHypergraph.mapEquiv] using cyc.inc_right i, rfl⟩ }
    by_cases h1 : ∃ k₁, fCol k₁ = c₁
    · rcases h1 with ⟨k₁, rfl⟩
      by_cases h2 : ∃ k₂, fCol k₂ = c₂
      · rcases h2 with ⟨k₂, rfl⟩
        obtain ⟨i, hi1, hi2⟩ := hφ'ac.2 k hk cyc' k₁ k₂
        refine ⟨i, ?_, ?_⟩
        · intro hEq
          rcases Option.map_eq_some_iff.1 hEq with ⟨a, ha, hfa⟩
          exact hi1 (hfCol_inj hfa ▸ ha)
        · intro hEq
          rcases Option.map_eq_some_iff.1 hEq with ⟨a, ha, hfa⟩
          exact hi2 (hfCol_inj hfa ▸ ha)
      · obtain ⟨i, hi1, _⟩ := hφ'ac.2 k hk cyc' k₁ k₁
        refine ⟨i, ?_, ?_⟩
        · intro hEq
          rcases Option.map_eq_some_iff.1 hEq with ⟨a, ha, hfa⟩
          exact hi1 (hfCol_inj hfa ▸ ha)
        · intro hEq
          rcases Option.map_eq_some_iff.1 hEq with ⟨a, _, hfa⟩
          exact h2 ⟨a, hfa⟩
    · by_cases h2 : ∃ k₂, fCol k₂ = c₂
      · rcases h2 with ⟨k₂, rfl⟩
        obtain ⟨i, _, hi2⟩ := hφ'ac.2 k hk cyc' k₂ k₂
        refine ⟨i, ?_, ?_⟩
        · intro hEq
          rcases Option.map_eq_some_iff.1 hEq with ⟨a, _, hfa⟩
          exact h1 ⟨a, hfa⟩
        · intro hEq
          rcases Option.map_eq_some_iff.1 hEq with ⟨a, ha, hfa⟩
          exact hi2 (hfCol_inj hfa ▸ ha)
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · intro hEq; rcases Option.map_eq_some_iff.1 hEq with ⟨a, _, hfa⟩; exact h1 ⟨a, hfa⟩
        · intro hEq; rcases Option.map_eq_some_iff.1 hEq with ⟨a, _, hfa⟩; exact h2 ⟨a, hfa⟩
  refine ⟨φ, ?_, hφ_ac, ?_, ?_⟩
  · intro e c hc
    rcases Option.map_eq_some_iff.1 hc with ⟨k, hk, rfl⟩
    have hmem := hφ'L (eE e) k hk
    dsimp [L'] at hmem
    rcases Finset.mem_image.1 hmem with ⟨x, _, hx_eq⟩
    have hsym : eE.symm (eE e) = e := eE.symm_apply_apply e
    have hval : fCol k = x.1 := by dsimp [fCol]; rw [← hx_eq, Equiv.symm_apply_apply]
    rw [hval]
    simpa [hsym] using x.2
  · intro hm1 k cyc c₁ c₂
    have hk2 := cyc.hk
    by_cases hk4 : 4 ≤ k
    · exact hφ_ac.2 k hk4 cyc c₁ c₂
    · by_cases hk2_eq : k = 2
      · subst hk2_eq; subst hm1
        exact False.elim (no_bergeCycle_two_of_linear hcodeg cyc)
      · have hk3 : k = 3 := by omega
        subst hk3
        by_cases ha : φ (cyc.es ⟨0, by omega⟩) ≠ some c₁ ∧ φ (cyc.es ⟨0, by omega⟩) ≠ some c₂
        · exact ⟨⟨0, by omega⟩, ha⟩
        · by_cases hb : φ (cyc.es ⟨1, by omega⟩) ≠ some c₁ ∧ φ (cyc.es ⟨1, by omega⟩) ≠ some c₂
          · exact ⟨⟨1, by omega⟩, hb⟩
          · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
            · intro hEq
              push Not at ha hb
              by_cases h01 : φ (cyc.es ⟨0, by omega⟩) = some c₁
              · apply hφ_prop (cyc.es ⟨2, by omega⟩) (cyc.es ⟨0, by omega⟩)
                  (fun h => by have := cyc.es_inj h; simp at this) _ c₁ hEq h01
                rw [Finset.not_disjoint_iff]
                exact ⟨cyc.vs ⟨0, by omega⟩, by simpa using cyc.inc_right ⟨2, by omega⟩,
                  cyc.inc_left ⟨0, by omega⟩⟩
              · have h02 := ha h01
                by_cases h11 : φ (cyc.es ⟨1, by omega⟩) = some c₁
                · apply hφ_prop (cyc.es ⟨1, by omega⟩) (cyc.es ⟨2, by omega⟩)
                    (fun h => by have := cyc.es_inj h; simp at this) _ c₁ h11 hEq
                  rw [Finset.not_disjoint_iff]
                  exact ⟨cyc.vs ⟨2, by omega⟩, by simpa using cyc.inc_right ⟨1, by omega⟩,
                    cyc.inc_left ⟨2, by omega⟩⟩
                · apply hφ_prop (cyc.es ⟨0, by omega⟩) (cyc.es ⟨1, by omega⟩)
                    (fun h => by have := cyc.es_inj h; simp at this) _ c₂ h02 (hb h11)
                  rw [Finset.not_disjoint_iff]
                  exact ⟨cyc.vs ⟨1, by omega⟩, by simpa using cyc.inc_right ⟨0, by omega⟩,
                    cyc.inc_left ⟨1, by omega⟩⟩
            · intro hEq
              push Not at ha hb
              by_cases h01 : φ (cyc.es ⟨0, by omega⟩) = some c₁
              · by_cases h11 : φ (cyc.es ⟨1, by omega⟩) = some c₁
                · apply hφ_prop (cyc.es ⟨0, by omega⟩) (cyc.es ⟨1, by omega⟩)
                    (fun h => by have := cyc.es_inj h; simp at this) _ c₁ h01 h11
                  rw [Finset.not_disjoint_iff]
                  exact ⟨cyc.vs ⟨1, by omega⟩, by simpa using cyc.inc_right ⟨0, by omega⟩,
                    cyc.inc_left ⟨1, by omega⟩⟩
                · apply hφ_prop (cyc.es ⟨1, by omega⟩) (cyc.es ⟨2, by omega⟩)
                    (fun h => by have := cyc.es_inj h; simp at this) _ c₂ (hb h11) hEq
                  rw [Finset.not_disjoint_iff]
                  exact ⟨cyc.vs ⟨2, by omega⟩, by simpa using cyc.inc_right ⟨1, by omega⟩,
                    cyc.inc_left ⟨2, by omega⟩⟩
              · apply hφ_prop (cyc.es ⟨2, by omega⟩) (cyc.es ⟨0, by omega⟩)
                  (fun h => by have := cyc.es_inj h; simp at this) _ c₂ hEq (ha h01)
                rw [Finset.not_disjoint_iff]
                exact ⟨cyc.vs ⟨0, by omega⟩, by simpa using cyc.inc_right ⟨2, by omega⟩,
                  cyc.inc_left ⟨0, by omega⟩⟩
  · intro x
    have hcard :
        (Finset.univ.filter (fun e : E => x ∈ H.verts e ∧ φ e = none)).card =
        (Finset.univ.filter (fun e' : Fin m => eV x ∈ H'.verts e' ∧ φ' e' = none)).card := by
      refine Finset.card_bij (fun e _ => eE e) ?_ ?_ ?_
      · intro e he
        rcases (Finset.mem_filter.1 he).2 with ⟨hx, hnone⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact Finset.mem_map.2 ⟨x, by simpa [H', UniformHypergraph.mapEquiv] using hx, rfl⟩
        · simpa [φ, Option.map_eq_none_iff] using hnone
      · intro a _ b _ h; exact eE.injective h
      · intro e' he'
        rcases (Finset.mem_filter.1 he').2 with ⟨hx', hnone'⟩
        refine ⟨eE.symm e', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, eE.apply_symm_apply e'⟩
        · rcases Finset.mem_map.1 hx' with ⟨y, hy, hyEq⟩
          have hyx : y = x := eV.injective hyEq
          exact hyx ▸ hy
        · simp [φ, eE.apply_symm_apply, hnone']
    rw [hcard]
    exact hφ'bl (eV x)

/-- Transport a `MatchingHostSpec` along equivalences `eR : Res ≃ Res'` and `eA : Assign ≃ Assign'`. -/
def MatchingHostSpec.mapEquiv {Res : Type u} {Assign : Type v} {Res' : Type w} {Assign' : Type*}
    [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    [Fintype Res'] [DecidableEq Res'] [Fintype Assign'] [DecidableEq Assign']
    (H : MatchingHostSpec Res Assign) (eR : Res ≃ Res') (eA : Assign ≃ Assign') :
    MatchingHostSpec Res' Assign' where
  res x' := (H.res (eA.symm x')).map eR.toEmbedding
  targets := H.targets.map eR.toEmbedding
  conflicts := H.conflicts.map
    ⟨fun C => C.map eA.toEmbedding, fun C₁ C₂ h => by
      dsimp only at h
      ext x
      have hx : eA x ∈ C₁.map eA.toEmbedding ↔ eA x ∈ C₂.map eA.toEmbedding := by rw [h]
      simpa using hx⟩

private lemma prodDist_probOf_equiv_pi {ι₁ : Type u} {ι₂ : Type v}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {α : ι₂ → Type} [∀ j, Fintype (α j)]
    (e : ι₁ ≃ ι₂) (d : ∀ j, FinDist (α j))
    (S : Set (∀ j, α j)) :
    (prodDist (fun i => d (e i))).probOf {ω | (Equiv.piCongrLeft' α e.symm).symm ω ∈ S} =
      (prodDist d).probOf S := by
  classical
  let ePi : (∀ i : ι₁, α (e i)) ≃ (∀ j : ι₂, α j) := (Equiv.piCongrLeft' α e.symm).symm
  have hePi_apply : ∀ (ω : ∀ i : ι₁, α (e i)) (i : ι₁), ePi ω (e i) = ω i := by
    intro ω i
    have h := congrFun ((Equiv.piCongrLeft' α e.symm).apply_symm_apply ω) i
    simpa [ePi] using h
  have hprob_eq : ∀ ω : ∀ i : ι₁, α (e i),
      (prodDist (fun i => d (e i))).prob ω = (prodDist d).prob (ePi ω) := by
    intro ω
    dsimp [prodDist]
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [hePi_apply ω i]
  unfold FinDist.probOf
  refine Fintype.sum_equiv ePi _ _ fun ω => ?_
  rw [hprob_eq ω]
  simp only [Set.mem_ofPred_eq, ePi]

/-- Lift Theorem 1 (`thm:meta`) from `Type 0` to arbitrary finite types `Res : Type u`,
`Assign : Type v` via `Fintype.equivFin`. -/
theorem lift_theorem1_meta :
    Theorem1MetaStmt.{0, 0} → Theorem1MetaStmt.{u, v} := by
  intro h0 hp ξ ζ hξ0 hξ hζ0 hζ
  obtain ⟨R, rLoc, θ, κ, hR, hθ, hκ, D_deg, D_joint, κ_traj, D_traj, σ_leg, κ_leg, D_leg,
    κ_safe, D_safe, hκt, hleg_pos, hsafe_pos, hmain⟩ := h0 hp ξ ζ hξ0 hξ hζ0 hζ
  refine ⟨R, rLoc, θ, κ, hR, hθ, hκ, D_deg, D_joint, κ_traj, D_traj, σ_leg, κ_leg, D_leg,
    κ_safe, D_safe, hκt, hleg_pos, hsafe_pos, ?_⟩
  intro D Q Res Assign _ _ _ _ H hDdeg hHyp
  classical
  let eR : Res ≃ Fin (Fintype.card Res) := Fintype.equivFin Res
  let eA : Assign ≃ Fin (Fintype.card Assign) := Fintype.equivFin Assign
  let H' := H.mapEquiv eR eA
  let mapA : Finset Assign ↪ Finset (Fin (Fintype.card Assign)) :=
    ⟨fun S => S.map eA.toEmbedding, fun S₁ S₂ h => by
      dsimp only at h
      ext x
      have hx : eA x ∈ S₁.map eA.toEmbedding ↔ eA x ∈ S₂.map eA.toEmbedding := by rw [h]
      simpa using hx⟩
  have hmem_res : ∀ (x : Assign) (v : Res), eR v ∈ H'.res (eA x) ↔ v ∈ H.res x := by
    intro x v; simp [H', MatchingHostSpec.mapEquiv]
  have hmem_res' : ∀ (x' : Fin (Fintype.card Assign)) (v' : Fin (Fintype.card Res)),
      v' ∈ H'.res x' ↔ eR.symm v' ∈ H.res (eA.symm x') := by
    intro x' v'
    simpa [Equiv.apply_symm_apply] using hmem_res (eA.symm x') (eR.symm v')
  have hcard_res : ∀ x', (H'.res x').card = (H.res (eA.symm x')).card := fun x' => by
    simp [H', MatchingHostSpec.mapEquiv]
  have hassignsAt : ∀ v', H'.assignsAt v' = (H.assignsAt (eR.symm v')).map eA.toEmbedding := by
    intro v'; ext x'
    simp only [MatchingHostSpec.assignsAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.toEmbedding_apply, hmem_res']
    constructor
    · intro h; exact ⟨eA.symm x', h, eA.apply_symm_apply x'⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hresDeg : ∀ v', H'.resDeg v' = H.resDeg (eR.symm v') := fun v' => by
    simp [MatchingHostSpec.resDeg, hassignsAt]
  have hcodeg : ∀ u' v', H'.codeg u' v' = H.codeg (eR.symm u') (eR.symm v') := by
    intro u' v'
    unfold MatchingHostSpec.codeg
    refine Finset.card_bij (fun x' _ => eA.symm x') ?_ ?_ ?_
    · intro x' hx'
      rcases (Finset.mem_filter.1 hx').2 with ⟨h1, h2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem_res' x' u').1 h1, (hmem_res' x' v').1 h2⟩
    · intro a _ b _ h; exact eA.symm.injective h
    · intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨h1, h2⟩
      refine ⟨eA x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, eA.symm_apply_apply x⟩
      · exact (hmem_res' (eA x) u').2 (by simpa using h1)
      · exact (hmem_res' (eA x) v').2 (by simpa using h2)
  have hmem_conf : ∀ C' : Finset (Fin (Fintype.card Assign)),
      C' ∈ H'.conflicts ↔ C'.map eA.symm.toEmbedding ∈ H.conflicts := by
    intro C'
    simp only [H', MatchingHostSpec.mapEquiv, Finset.mem_map]
    constructor
    · rintro ⟨C, hC, rfl⟩
      change (C.map eA.toEmbedding).map eA.symm.toEmbedding ∈ H.conflicts
      have hback : (C.map eA.toEmbedding).map eA.symm.toEmbedding = C := by ext x; simp
      rwa [hback]
    · intro hC
      refine ⟨C'.map eA.symm.toEmbedding, hC, ?_⟩
      change (C'.map eA.symm.toEmbedding).map eA.toEmbedding = C'
      ext x'; simp
  have hisMatch : ∀ M' : Finset (Fin (Fintype.card Assign)),
      H'.IsMatching M' ↔ H.IsMatching (M'.map eA.symm.toEmbedding) := by
    intro M'
    constructor
    · intro h x hx y hy hne
      rcases Finset.mem_map.1 hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.1 hy with ⟨y', hy', rfl⟩
      have hne' : x' ≠ y' := fun hEq => hne (congrArg _ hEq)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hdis := h x' hx' y' hy' hne'
      exact Finset.disjoint_left.1 hdis ((hmem_res' x' (eR v)).2 (by simpa using hv1))
        ((hmem_res' y' (eR v)).2 (by simpa using hv2))
    · intro h x' hx' y' hy' hne'
      rw [Finset.disjoint_left]
      intro v' hv1 hv2
      have hdis := h (eA.symm x') (Finset.mem_map.2 ⟨x', hx', rfl⟩)
        (eA.symm y') (Finset.mem_map.2 ⟨y', hy', rfl⟩) (fun hEq => hne' (eA.symm.injective hEq))
      exact Finset.disjoint_left.1 hdis ((hmem_res' x' v').1 hv1) ((hmem_res' y' v').1 hv2)
  have hisCF : ∀ M' : Finset (Fin (Fintype.card Assign)),
      H'.IsConflictFree M' ↔ H.IsConflictFree (M'.map eA.symm.toEmbedding) := by
    intro M'
    constructor
    · rintro ⟨hm, hc⟩
      refine ⟨(hisMatch M').1 hm, fun C hC hsub => ?_⟩
      apply hc (C.map eA.toEmbedding)
      · rw [hmem_conf]
        have hback : (C.map eA.toEmbedding).map eA.symm.toEmbedding = C := by ext x; simp
        rwa [hback]
      · intro x' hx'
        rcases Finset.mem_map.1 hx' with ⟨x, hx, rfl⟩
        have hxM := hsub hx
        rcases Finset.mem_map.1 hxM with ⟨y', hy', hyEq⟩
        have : eA x = y' := by simpa using congrArg eA hyEq.symm
        exact this ▸ hy'
    · rintro ⟨hm, hc⟩
      refine ⟨(hisMatch M').2 hm, fun C' hC' hsub => ?_⟩
      apply hc (C'.map eA.symm.toEmbedding) ((hmem_conf C').1 hC')
      exact Finset.map_subset_map.2 hsub
  have hpinDeg : ∀ (j : ℕ) (P' : Finset (Fin (Fintype.card Assign))),
      H'.pinDeg j P' = H.pinDeg j (P'.map eA.symm.toEmbedding) := by
    intro j P'
    unfold MatchingHostSpec.pinDeg MatchingHostSpec.conflictsOfSize
    refine Finset.card_bij (fun C' _ => C'.map eA.symm.toEmbedding) ?_ ?_ ?_
    · intro C' hC'
      rcases Finset.mem_filter.1 hC' with ⟨hC'j, hsub⟩
      rcases Finset.mem_filter.1 hC'j with ⟨hC'm, hcard⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hmem_conf C').1 hC'm, ?_⟩, ?_⟩
      · simpa using hcard
      · exact Finset.map_subset_map.2 hsub
    · intro a _ b _ h
      ext x'
      have hx : eA.symm x' ∈ a.map eA.symm.toEmbedding ↔ eA.symm x' ∈ b.map eA.symm.toEmbedding := by
        rw [h]
      simpa using hx
    · intro C hC
      rcases Finset.mem_filter.1 hC with ⟨hCj, hsub⟩
      rcases Finset.mem_filter.1 hCj with ⟨hCm, hcard⟩
      refine ⟨C.map eA.toEmbedding, ?_, by ext x; simp⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, by simpa using hcard⟩, ?_⟩
      · rw [hmem_conf]; have hback : (C.map eA.toEmbedding).map eA.symm.toEmbedding = C := by ext x; simp
        rwa [hback]
      · intro x' hx'
        have hxC := hsub (Finset.mem_map.2 ⟨x', hx', rfl⟩)
        exact Finset.mem_map.2 ⟨eA.symm x', hxC, by simp⟩
  have hpairNbrs : ∀ x', H'.pairNbrs x' = (H.pairNbrs (eA.symm x')).map eA.toEmbedding := by
    intro x'; ext y'
    simp only [MatchingHostSpec.pairNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.toEmbedding_apply, hmem_conf]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨eA.symm y', ⟨fun h => hne (eA.symm.injective h), ?_⟩, eA.apply_symm_apply y'⟩
      simpa [Finset.map_insert, Finset.map_singleton] using hmem
    · rintro ⟨y, ⟨hne, hmem⟩, rfl⟩
      refine ⟨fun h => hne (by simpa using congrArg eA.symm h), ?_⟩
      simpa [Finset.map_insert, Finset.map_singleton] using hmem
  have hHyp' : H'.SatisfiesHypotheses hp D Q :=
    { H1_size := fun x' => hcard_res x' ▸ hHyp.H1_size (eA.symm x')
      H1_Q_ge := hHyp.H1_Q_ge
      H1_Q_le := hHyp.H1_Q_le
      H1_target_deg := fun v' hv' => by
        rw [hresDeg]
        rcases Finset.mem_map.1 hv' with ⟨v, hv, rfl⟩
        simpa using hHyp.H1_target_deg v hv
      H1_other_deg := fun v' hv' => by
        rw [hresDeg]
        apply hHyp.H1_other_deg (eR.symm v')
        intro hmem
        exact hv' (Finset.mem_map.2 ⟨eR.symm v', hmem, by simp⟩)
      H2_codeg := fun u' v' hne => by
        rw [hcodeg]
        exact hHyp.H2_codeg (eR.symm u') (eR.symm v') (fun h => hne (eR.symm.injective h))
      C1_matching := fun C' hC' => by
        have hC := hHyp.C1_matching (C'.map eA.symm.toEmbedding) ((hmem_conf C').1 hC')
        refine ⟨(hisMatch C').2 hC.1, ?_, ?_⟩
        · simpa using hC.2.1
        · simpa using hC.2.2
      C1_minimal := fun C₁' h1 C₂' h2 hsub => by
        have hEq := hHyp.C1_minimal (C₁'.map eA.symm.toEmbedding) ((hmem_conf C₁').1 h1)
          (C₂'.map eA.symm.toEmbedding) ((hmem_conf C₂').1 h2) (Finset.map_subset_map.2 hsub)
        ext x'
        have hx : eA.symm x' ∈ C₁'.map eA.symm.toEmbedding ↔
            eA.symm x' ∈ C₂'.map eA.symm.toEmbedding := by rw [hEq]
        simpa using hx
      C2_one_pin := fun j hj1 hj2 x' => by
        rw [hpinDeg]
        simpa [Finset.map_singleton] using hHyp.C2_one_pin j hj1 hj2 (eA.symm x')
      C3_multi_pin := fun j hj1 hj2 b hb1 hb2 P' hP' => by
        rw [hpinDeg]
        exact hHyp.C3_multi_pin j hj1 hj2 b hb1 hb2 (P'.map eA.symm.toEmbedding) (by simpa using hP')
      C4_pair_res := fun x' v' => by
        have hcard : ((H'.pairNbrs x').filter (fun y' => v' ∈ H'.res y')).card =
            ((H.pairNbrs (eA.symm x')).filter (fun y => eR.symm v' ∈ H.res y)).card := by
          rw [hpairNbrs]
          refine Finset.card_bij (fun y' _ => eA.symm y') ?_ ?_ ?_
          · intro y' hy'
            rcases Finset.mem_filter.1 hy' with ⟨hym, hyv⟩
            rcases Finset.mem_map.1 hym with ⟨y, hy, rfl⟩
            exact Finset.mem_filter.2 ⟨by simpa using hy, by simpa [hmem_res'] using hyv⟩
          · intro a _ b _ h; exact eA.symm.injective h
          · intro y hy
            rcases Finset.mem_filter.1 hy with ⟨hyn, hyv⟩
            refine ⟨eA y, Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨y, hyn, rfl⟩, ?_⟩, by simp⟩
            exact (hmem_res' (eA y) v').2 (by simpa using hyv)
        rw [hcard]
        exact hHyp.C4_pair_res (eA.symm x') (eR.symm v')
      C5_pair_common := fun x' y' hne => by
        have hcard : (H'.pairNbrs x' ∩ H'.pairNbrs y').card =
            (H.pairNbrs (eA.symm x') ∩ H.pairNbrs (eA.symm y')).card := by
          rw [hpairNbrs, hpairNbrs, ← Finset.map_inter, Finset.card_map]
        rw [hcard]
        exact hHyp.C5_pair_common (eA.symm x') (eA.symm y') (fun h => hne (eA.symm.injective h)) }
  obtain ⟨Tape', instF', dist', M', goodDeg',
    hM0', hMinc', hMCF', hMloc', hDloc', hDtail', hJoint', hTraj', hLeg', hSafe'⟩ :=
    hmain D Q H' hDdeg hHyp'
  let Tape : Assign → Type := fun x => Tape' (eA x)
  let instF : ∀ x, Fintype (Tape x) := fun x => instF' (eA x)
  let dist : ∀ x, FinDist (Tape x) := fun x => dist' (eA x)
  let toΩ' : (∀ x, Tape x) → (∀ x', Tape' x') := (Equiv.piCongrLeft' Tape' eA.symm).symm
  have htoΩ'_apply : ∀ (ω : ∀ x, Tape x) (y : Assign), toΩ' ω (eA y) = ω y := by
    intro ω y
    have h := congrFun ((Equiv.piCongrLeft' Tape' eA.symm).apply_symm_apply ω) y
    simpa [toΩ'] using h
  let M : ℕ → (∀ x, Tape x) → Finset Assign := fun i ω =>
    (M' i (toΩ' ω)).map eA.symm.toEmbedding
  let goodDeg : Res → Set (∀ x, Tape x) := fun v => {ω | toΩ' ω ∈ goodDeg' (eR v)}
  have hprob_pull : ∀ S : Set (∀ x', Tape' x'),
      (prodDist dist).probOf {ω | toΩ' ω ∈ S} = (prodDist dist').probOf S := fun S =>
    prodDist_probOf_equiv_pi eA dist' S
  have hAdj_iff : ∀ x' y', H'.AssignAdj x' y' ↔ H.AssignAdj (eA.symm x') (eA.symm y') := by
    intro x' y'
    constructor
    · rintro (hnd | ⟨C', hC', hx', hy'⟩)
      · left
        rw [Finset.not_disjoint_iff] at hnd ⊢
        rcases hnd with ⟨v', h1, h2⟩
        exact ⟨eR.symm v', (hmem_res' x' v').1 h1, (hmem_res' y' v').1 h2⟩
      · right
        exact ⟨C'.map eA.symm.toEmbedding, (hmem_conf C').1 hC',
          Finset.mem_map.2 ⟨x', hx', rfl⟩, Finset.mem_map.2 ⟨y', hy', rfl⟩⟩
    · rintro (hnd | ⟨C, hC, hx, hy⟩)
      · left
        rw [Finset.not_disjoint_iff] at hnd ⊢
        rcases hnd with ⟨v, h1, h2⟩
        exact ⟨eR v, (hmem_res' x' (eR v)).2 (by simpa using h1),
          (hmem_res' y' (eR v)).2 (by simpa using h2)⟩
      · right
        refine ⟨C.map eA.toEmbedding, ?_, ?_, ?_⟩
        · rw [hmem_conf]; have hback : (C.map eA.toEmbedding).map eA.symm.toEmbedding = C := by ext x; simp
          rwa [hback]
        · exact Finset.mem_map.2 ⟨eA.symm x', hx, by simp⟩
        · exact Finset.mem_map.2 ⟨eA.symm y', hy, by simp⟩
  have hball : ∀ (r : ℕ) (x : Assign),
      H'.assignBall (eA x) r = (H.assignBall x r).map eA.toEmbedding := by
    intro r
    induction r with
    | zero => intro x; simp [MatchingHostSpec.assignBall]
    | succ r ih =>
      intro x; ext y'
      simp only [MatchingHostSpec.assignBall, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply, ih x]
      constructor
      · rintro (⟨z, hz, rfl⟩ | ⟨z', ⟨z, hz, rfl⟩, hadj⟩)
        · exact ⟨z, Or.inl hz, rfl⟩
        · refine ⟨eA.symm y', Or.inr ⟨z, hz, ?_⟩, by simp⟩
          have := (hAdj_iff (eA z) y').1 hadj
          simpa using this
      · rintro ⟨y, (hy | ⟨z, hz, hadj⟩), rfl⟩
        · exact Or.inl ⟨y, hy, rfl⟩
        · refine Or.inr ⟨eA z, ⟨z, hz, rfl⟩, (hAdj_iff (eA z) (eA y)).2 (by simpa using hadj)⟩
  have hresBall : ∀ (v : Res) (r : ℕ),
      H'.resBall (eR v) r = (H.resBall v r).map eA.toEmbedding := by
    intro v r; ext y'
    simp only [MatchingHostSpec.resBall, Finset.mem_biUnion, Finset.mem_map,
      Equiv.toEmbedding_apply, hassignsAt, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨x', ⟨x, hx, rfl⟩, hy'⟩
      rw [hball] at hy'
      rcases Finset.mem_map.1 hy' with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨x, hx, hy⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
      refine ⟨eA x, ⟨x, hx, rfl⟩, ?_⟩
      rw [hball]
      exact Finset.mem_map.2 ⟨y, hy, rfl⟩
  have hvac_iff : ∀ (M' : Finset (Fin (Fintype.card Assign))) (v : Res),
      v ∈ H.vac (M'.map eA.symm.toEmbedding) ↔ eR v ∈ H'.vac M' := by
    intro M' v
    simp only [MatchingHostSpec.vac, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hv x' hx' hmem
      exact hv (eA.symm x') ⟨x', hx', rfl⟩ (by simpa [hmem_res'] using hmem)
    · rintro hv x ⟨x', hx', rfl⟩ hmem
      exact hv x' hx' ((hmem_res' x' (eR v)).2 (by simpa using hmem))
  refine ⟨Tape, instF, dist, M, goodDeg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; simp [M, hM0']
  · intro i ω hi; exact Finset.map_subset_map.2 (hMinc' i (toΩ' ω) hi)
  · intro i ω hi; exact (hisCF _).1 (hMCF' i (toΩ' ω) hi)
  · intro i hi x ω₁ ω₂ hagree
    have hagree' : ∀ y' ∈ H'.assignBall (eA x) rLoc, toΩ' ω₁ y' = toΩ' ω₂ y' := by
      intro y' hy'
      rw [hball] at hy'
      rcases Finset.mem_map.1 hy' with ⟨y, hy, rfl⟩
      have h12 := hagree y hy
      simpa only [Equiv.toEmbedding_apply, htoΩ'_apply] using h12
    have hiff := hMloc' i hi (eA x) (toΩ' ω₁) (toΩ' ω₂) hagree'
    change (x ∈ M i ω₁) ↔ (x ∈ M i ω₂)
    have hmemM : ∀ ω, x ∈ M i ω ↔ eA x ∈ M' i (toΩ' ω) := fun ω => by
      simp [M]
    rw [hmemM ω₁, hmemM ω₂]
    exact hiff
  · intro v ω₁ ω₂ hagree
    have hagree' : ∀ y' ∈ H'.resBall (eR v) rLoc, toΩ' ω₁ y' = toΩ' ω₂ y' := by
      intro y' hy'
      rw [hresBall] at hy'
      rcases Finset.mem_map.1 hy' with ⟨y, hy, rfl⟩
      have h12 := hagree y hy
      simpa only [Equiv.toEmbedding_apply, htoΩ'_apply] using h12
    exact hDloc' (eR v) (toΩ' ω₁) (toΩ' ω₂) hagree'
  · intro v
    have heq : (goodDeg v)ᶜ = {ω | toΩ' ω ∈ (goodDeg' (eR v))ᶜ} := by ext ω; simp [goodDeg]
    rw [heq, hprob_pull]
    exact hDtail' (eR v)
  · intro ε hε hDε i hi F Hset hFmatch hFdisj hcard
    let F' := F.map eA.toEmbedding
    let Hset' := Hset.map eR.toEmbedding
    have hF'back : F'.map eA.symm.toEmbedding = F := by ext x; simp [F']
    have hF'match : H'.IsMatching F' := (hisMatch F').2 (hF'back.symm ▸ hFmatch)
    have hF'disj : ∀ x' ∈ F', ∀ v' ∈ Hset', v' ∉ H'.res x' := by
      intro x' hx' v' hv' hmem
      rcases Finset.mem_map.1 hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.1 hv' with ⟨v, hv, rfl⟩
      exact hFdisj x hx v hv ((hmem_res x v).1 hmem)
    have hcard' : F'.card + Hset'.card ≤ Nat.floor ((D : ℝ) ^ θ) := by
      simpa [F', Hset'] using hcard
    have hJ' := hJoint' ε hε hDε i hi F' Hset' hF'match hF'disj hcard'
    have hprod_eq :
        ∏ v' ∈ Hset', min (1 : ℝ) (1 - ((i : ℝ) * (1 - ξ) / (R : ℝ)) * (H'.resDeg v' : ℝ) / (Q : ℝ) + ζ + ε) =
        ∏ v ∈ Hset, min (1 : ℝ) (1 - ((i : ℝ) * (1 - ξ) / (R : ℝ)) * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε) := by
      dsimp [Hset']
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [hresDeg]
    have hprod_eqR :
        ∏ v' ∈ Hset', min (1 : ℝ) (1 - (1 - ξ) * (H'.resDeg v' : ℝ) / (Q : ℝ) + ζ + ε) =
        ∏ v ∈ Hset, min (1 : ℝ) (1 - (1 - ξ) * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε) := by
      dsimp [Hset']
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [hresDeg]
    have hev1 :
        ({ω | F ⊆ M i ω ∧ Hset ⊆ H.vac (M i ω)} ∩ ⋂ v ∈ Hset, goodDeg v) =
        {ω | toΩ' ω ∈ ({ω' | F' ⊆ M' i ω' ∧ Hset' ⊆ H'.vac (M' i ω')} ∩ ⋂ v' ∈ Hset', goodDeg' v')} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, goodDeg]
      constructor
      · rintro ⟨⟨hFsub, hHsub⟩, hD⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x' hx'
          rcases Finset.mem_map.1 hx' with ⟨x, hx, rfl⟩
          have hxM := hFsub hx
          rcases Finset.mem_map.1 hxM with ⟨y', hy', hyEq⟩
          have : eA x = y' := by simpa using congrArg eA hyEq.symm
          exact this ▸ hy'
        · intro v' hv'
          rcases Finset.mem_map.1 hv' with ⟨v, hv, rfl⟩
          exact (hvac_iff _ v).1 (hHsub hv)
        · intro v' hv'
          rcases Finset.mem_map.1 hv' with ⟨v, hv, rfl⟩
          exact hD v hv
      · rintro ⟨⟨hFsub, hHsub⟩, hD⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          exact Finset.mem_map.2 ⟨eA x, hFsub (Finset.mem_map.2 ⟨x, hx, rfl⟩), by simp⟩
        · intro v hv
          exact (hvac_iff _ v).2 (hHsub (Finset.mem_map.2 ⟨v, hv, rfl⟩))
        · intro v hv
          exact hD (eR v) (Finset.mem_map.2 ⟨v, hv, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [hev1, hprob_pull]
      simpa [F', hprod_eq] using hJ'.1
    · intro hiR
      have hevR :
          {ω | F ⊆ M R ω ∧ Hset ⊆ H.vac (M R ω)} =
          {ω | toΩ' ω ∈ {ω' | F' ⊆ M' R ω' ∧ Hset' ⊆ H'.vac (M' R ω')}} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hFsub, hHsub⟩
          refine ⟨?_, ?_⟩
          · intro x' hx'
            rcases Finset.mem_map.1 hx' with ⟨x, hx, rfl⟩
            rcases Finset.mem_map.1 (hFsub hx) with ⟨y', hy', hyEq⟩
            have : eA x = y' := by simpa using congrArg eA hyEq.symm
            exact this ▸ hy'
          · intro v' hv'
            rcases Finset.mem_map.1 hv' with ⟨v, hv, rfl⟩
            exact (hvac_iff _ v).1 (hHsub hv)
        · rintro ⟨hFsub, hHsub⟩
          refine ⟨?_, ?_⟩
          · intro x hx
            exact Finset.mem_map.2 ⟨eA x, hFsub (Finset.mem_map.2 ⟨x, hx, rfl⟩), by simp⟩
          · intro v hv
            exact (hvac_iff _ v).2 (hHsub (Finset.mem_map.2 ⟨v, hv, rfl⟩))
      rw [hevR, hprob_pull]
      simpa [F', hprod_eqR] using hJ'.2 hiR
  · intro ω₀ hω₀ hDω U hU
    let U' := U.map eR.toEmbedding
    have hU' : U'.card ≤ D := by simpa [U'] using hU
    have hsum_eq : ∑ v' ∈ U', (H'.resDeg v' : ℝ) / (Q : ℝ) = ∑ v ∈ U, (H.resDeg v : ℝ) / (Q : ℝ) := by
      dsimp [U']; rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp [hresDeg]
    have hdiff_card : ∀ i ω, (U \ H.vac (M i ω)).card = (U' \ H'.vac (M' i (toΩ' ω))).card := by
      intro i ω
      refine Finset.card_bij (fun v _ => eR v) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_sdiff.1 hv with ⟨hvU, hvnot⟩
        exact Finset.mem_sdiff.2 ⟨Finset.mem_map.2 ⟨v, hvU, rfl⟩,
          fun h => hvnot ((hvac_iff _ v).2 h)⟩
      · intro a _ b _ h; exact eR.injective h
      · intro v' hv'
        rcases Finset.mem_sdiff.1 hv' with ⟨hvU', hvnot'⟩
        rcases Finset.mem_map.1 hvU' with ⟨v, hvU, rfl⟩
        exact ⟨v, Finset.mem_sdiff.2 ⟨hvU, fun h => hvnot' ((hvac_iff _ v).1 h)⟩, rfl⟩
    have hev :
        {ω | ∃ i ≤ R, (ζ + ω₀) * (D : ℝ) <
          |((U \ H.vac (M i ω)).card : ℝ) -
            ((i : ℝ) * (1 - ξ) / (R : ℝ)) * ∑ v ∈ U, (H.resDeg v : ℝ) / (Q : ℝ)|} =
        {ω | toΩ' ω ∈ {ω' | ∃ i ≤ R, (ζ + ω₀) * (D : ℝ) <
          |((U' \ H'.vac (M' i ω')).card : ℝ) -
            ((i : ℝ) * (1 - ξ) / (R : ℝ)) * ∑ v' ∈ U', (H'.resDeg v' : ℝ) / (Q : ℝ)|}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hdiff_card, hsum_eq]
    rw [hev, hprob_pull]
    exact hTraj' ω₀ hω₀ hDω U' hU'
  · intro c hc hDc hOJ v hv hdv
    have hOJ' : H'.IsOneJob := by
      intro x'
      have hcard : ((H'.res x').filter (· ∈ H'.targets)).card =
          ((H.res (eA.symm x')).filter (· ∈ H.targets)).card := by
        refine Finset.card_bij (fun v' _ => eR.symm v') ?_ ?_ ?_
        · intro v' hv'
          rcases Finset.mem_filter.1 hv' with ⟨hr, ht⟩
          rcases Finset.mem_map.1 ht with ⟨w, hw, rfl⟩
          exact Finset.mem_filter.2 ⟨by simpa [hmem_res'] using hr, by simpa using hw⟩
        · intro a _ b _ h; exact eR.symm.injective h
        · intro w hw
          rcases Finset.mem_filter.1 hw with ⟨hr, ht⟩
          refine ⟨eR w, Finset.mem_filter.2 ⟨(hmem_res' x' (eR w)).2 (by simpa using hr),
            Finset.mem_map.2 ⟨w, ht, rfl⟩⟩, by simp⟩
      rw [hcard]
      exact hOJ (eA.symm x')
    have hv' : eR v ∈ H'.targets := Finset.mem_map.2 ⟨v, hv, rfl⟩
    have hdv' : c * (Q : ℝ) ≤ (H'.resDeg (eR v) : ℝ) := by simpa [hresDeg] using hdv
    have hev :
        {ω | ¬ ∃ S : Finset Assign,
          S ⊆ H.assignsAt v ∧ σ_leg c * (Q : ℝ) ≤ (S.card : ℝ) ∧
          ∀ i ≤ R, v ∈ H.vac (M i ω) → ∀ x ∈ S, H.IsIndivLegal (M i ω) x} =
        {ω | toΩ' ω ∈ {ω' | ¬ ∃ S' : Finset (Fin (Fintype.card Assign)),
          S' ⊆ H'.assignsAt (eR v) ∧ σ_leg c * (Q : ℝ) ≤ (S'.card : ℝ) ∧
          ∀ i ≤ R, eR v ∈ H'.vac (M' i ω') → ∀ x' ∈ S', H'.IsIndivLegal (M' i ω') x'}} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨S, hSsub, hScard, hSleg⟩
        refine ⟨S.map eA.toEmbedding, ?_, by simpa using hScard, ?_⟩
        · rw [hassignsAt, Equiv.symm_apply_apply]
          exact Finset.map_subset_map.2 hSsub
        · intro i hi hvac' x' hx'
          rcases Finset.mem_map.1 hx' with ⟨x, hx, rfl⟩
          have hleg := hSleg i hi ((hvac_iff _ v).2 hvac') x hx
          change H'.IsConflictFree (insert (eA x) (M' i (toΩ' ω)))
          rw [hisCF]
          simpa [M, MatchingHostSpec.IsIndivLegal, Finset.map_insert] using hleg
      · rintro ⟨S', hSsub', hScard', hSleg'⟩
        refine ⟨S'.map eA.symm.toEmbedding, ?_, by simpa using hScard', ?_⟩
        · intro x hx
          rcases Finset.mem_map.1 hx with ⟨x', hx', rfl⟩
          have := hSsub' hx'
          rw [hassignsAt] at this
          rcases Finset.mem_map.1 this with ⟨y, hy, hyEq⟩
          have : eA.symm x' = y := by simpa using congrArg eA.symm hyEq.symm
          simpa [this] using hy
        · intro i hi hvac x hx
          rcases Finset.mem_map.1 hx with ⟨x', hx', rfl⟩
          have hleg' := hSleg' i hi ((hvac_iff _ v).1 hvac) x' hx'
          change H'.IsConflictFree (insert x' (M' i (toΩ' ω))) at hleg'
          rw [hisCF] at hleg'
          simpa [M, MatchingHostSpec.IsIndivLegal, Finset.map_insert] using hleg'
    rw [hev, hprob_pull]
    exact hLeg' c hc hDc hOJ' (eR v) hv' hdv'
  · intro α Λ ΛStar σ hα hΛS hσ0 hσ1 hDsafe hOJ hSafeHyp v hv hdv
    have hOJ' : H'.IsOneJob := by
      intro x'
      have hcard : ((H'.res x').filter (· ∈ H'.targets)).card =
          ((H.res (eA.symm x')).filter (· ∈ H.targets)).card := by
        refine Finset.card_bij (fun v' _ => eR.symm v') ?_ ?_ ?_
        · intro v' hv'
          rcases Finset.mem_filter.1 hv' with ⟨hr, ht⟩
          rcases Finset.mem_map.1 ht with ⟨w, hw, rfl⟩
          exact Finset.mem_filter.2 ⟨by simpa [hmem_res'] using hr, by simpa using hw⟩
        · intro a _ b _ h; exact eR.symm.injective h
        · intro w hw
          rcases Finset.mem_filter.1 hw with ⟨hr, ht⟩
          refine ⟨eR w, Finset.mem_filter.2 ⟨(hmem_res' x' (eR w)).2 (by simpa using hr),
            Finset.mem_map.2 ⟨w, ht, rfl⟩⟩, by simp⟩
      rw [hcard]
      exact hOJ (eA.symm x')
    have hSafeHyp' : H'.SatisfiesSafeHypotheses hp D Q α Λ ΛStar :=
      { hα := hSafeHyp.hα
        hQ := hSafeHyp.hQ
        hC2_empty := by
          ext C'
          simp only [MatchingHostSpec.conflictsOfSize, Finset.mem_filter,
            Finset.notMem_empty, iff_false, not_and]
          intro hC' h2
          have hmem : C'.map eA.symm.toEmbedding ∈ H.conflictsOfSize 2 :=
            Finset.mem_filter.2 ⟨(hmem_conf C').1 hC', by simpa using h2⟩
          rw [hSafeHyp.hC2_empty] at hmem
          exact Finset.notMem_empty _ hmem
        hno_partner := fun j hj1 hj2 x' y' hne => by
          have hlink_eq : ∀ z', H'.link (j - 1) z' =
              (H.link (j - 1) (eA.symm z')).map mapA := by
            intro z'; ext P'
            simp only [MatchingHostSpec.link, MatchingHostSpec.conflictsOfSize,
              Finset.mem_image, Finset.mem_filter, Finset.mem_map, mapA]
            constructor
            · rintro ⟨C', ⟨⟨hC'm, hC'c⟩, hz'⟩, rfl⟩
              refine ⟨(C'.map eA.symm.toEmbedding).erase (eA.symm z'), ?_, ?_⟩
              · refine ⟨C'.map eA.symm.toEmbedding, ⟨⟨(hmem_conf C').1 hC'm, by simpa using hC'c⟩,
                  Finset.mem_map.2 ⟨z', hz', rfl⟩⟩, rfl⟩
              · change ((C'.map eA.symm.toEmbedding).erase (eA.symm z')).map eA.toEmbedding =
                  C'.erase z'
                ext a'
                simp only [Finset.mem_map, Finset.mem_erase, Equiv.toEmbedding_apply]
                constructor
                · rintro ⟨a, ⟨hane, ⟨b', hb', rfl⟩⟩, rfl⟩
                  refine ⟨fun h => hane ?_, by simpa using hb'⟩
                  simpa using congrArg eA.symm h
                · rintro ⟨hane, ha'⟩
                  exact ⟨eA.symm a', ⟨fun h => hane (eA.symm.injective h), ⟨a', ha', rfl⟩⟩, by simp⟩
            · rintro ⟨P, ⟨C, ⟨⟨hCm, hCc⟩, hz⟩, rfl⟩, rfl⟩
              refine ⟨C.map eA.toEmbedding, ⟨⟨?_, by simpa using hCc⟩,
                Finset.mem_map.2 ⟨eA.symm z', hz, by simp⟩⟩, ?_⟩
              · rw [hmem_conf]; have hback : (C.map eA.toEmbedding).map eA.symm.toEmbedding = C := by ext a; simp
                rwa [hback]
              · change (C.map eA.toEmbedding).erase z' = (C.erase (eA.symm z')).map eA.toEmbedding
                ext a'
                simp only [Finset.mem_map, Finset.mem_erase, Equiv.toEmbedding_apply]
                constructor
                · rintro ⟨hane, ⟨a, ha, rfl⟩⟩
                  exact ⟨a, ⟨fun h => hane (by simpa using congrArg eA h), ha⟩, rfl⟩
                · rintro ⟨a, ⟨hane, ha⟩, rfl⟩
                  exact ⟨fun h => hane (by simpa using congrArg eA.symm h), ⟨a, ha, rfl⟩⟩
          have hcard : (H'.link (j - 1) x' ∩ H'.link (j - 1) y').card =
              (H.link (j - 1) (eA.symm x') ∩ H.link (j - 1) (eA.symm y')).card := by
            rw [hlink_eq x', hlink_eq y', ← Finset.map_inter, Finset.card_map]
          rw [hcard]
          exact hSafeHyp.hno_partner j hj1 hj2 (eA.symm x') (eA.symm y')
            (fun h => hne (eA.symm.injective h))
        hΛ_nonneg := hSafeHyp.hΛ_nonneg
        hpin := fun j hj1 hj2 x' => by
          rw [hpinDeg]
          simpa [Finset.map_singleton] using hSafeHyp.hpin j hj1 hj2 (eA.symm x')
        hΛStar_nonneg := hSafeHyp.hΛStar_nonneg
        hΛ_sum := hSafeHyp.hΛ_sum }
    have hv' : eR v ∈ H'.targets := Finset.mem_map.2 ⟨v, hv, rfl⟩
    have hdv' : (7 / 8 : ℝ) * (Q : ℝ) ≤ (H'.resDeg (eR v) : ℝ) := by simpa [hresDeg] using hdv
    have hsafe_card : ∀ ω, (H.safeChoices (M R ω) v).card =
        (H'.safeChoices (M' R (toΩ' ω)) (eR v)).card := by
      intro ω
      unfold MatchingHostSpec.safeChoices
      refine Finset.card_bij (fun x _ => eA x) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxa, hleg⟩
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [hassignsAt]; exact Finset.mem_map.2 ⟨x, by simpa using hxa, rfl⟩
        · change H'.IsConflictFree (insert (eA x) (H'.removeJob (M' R (toΩ' ω)) (eR v)))
          rw [hisCF]
          have hrem : (H'.removeJob (M' R (toΩ' ω)) (eR v)).map eA.symm.toEmbedding =
              H.removeJob (M R ω) v := by
            ext y
            simp only [MatchingHostSpec.removeJob, M, Finset.mem_map, Finset.mem_filter,
              Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨y', ⟨hy', hnot⟩, rfl⟩
              exact ⟨⟨y', hy', rfl⟩, fun h => hnot ((hmem_res' y' (eR v)).2 (by simpa using h))⟩
            · rintro ⟨⟨y', hy', rfl⟩, hnot⟩
              exact ⟨y', ⟨hy', fun h => hnot (by simpa [hmem_res'] using h)⟩, rfl⟩
          simpa [MatchingHostSpec.IsIndivLegal, Finset.map_insert, hrem] using hleg
      · intro a _ b _ h; exact eA.injective h
      · intro x' hx'
        rcases Finset.mem_filter.1 hx' with ⟨hxa', hleg'⟩
        rw [hassignsAt] at hxa'
        rcases Finset.mem_map.1 hxa' with ⟨x, hx, rfl⟩
        refine ⟨x, Finset.mem_filter.2 ⟨by simpa using hx, ?_⟩, rfl⟩
        change H'.IsConflictFree (insert (eA x) (H'.removeJob (M' R (toΩ' ω)) (eR v))) at hleg'
        rw [hisCF] at hleg'
        have hrem : (H'.removeJob (M' R (toΩ' ω)) (eR v)).map eA.symm.toEmbedding =
            H.removeJob (M R ω) v := by
          ext y
          simp only [MatchingHostSpec.removeJob, M, Finset.mem_map, Finset.mem_filter,
            Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨y', ⟨hy', hnot⟩, rfl⟩
            exact ⟨⟨y', hy', rfl⟩, fun h => hnot ((hmem_res' y' (eR v)).2 (by simpa using h))⟩
          · rintro ⟨⟨y', hy', rfl⟩, hnot⟩
            exact ⟨y', ⟨hy', fun h => hnot (by simpa [hmem_res'] using h)⟩, rfl⟩
        simpa [MatchingHostSpec.IsIndivLegal, Finset.map_insert, hrem] using hleg'
    have hev :
        {ω | ((H.safeChoices (M R ω) v).card : ℝ) < 4 * σ * (Q : ℝ)} =
        {ω | toΩ' ω ∈ {ω' | ((H'.safeChoices (M' R ω') (eR v)).card : ℝ) < 4 * σ * (Q : ℝ)}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsafe_card]
    rw [hev, hprob_pull]
    exact hSafe' α Λ ΛStar σ hα hΛS hσ0 hσ1 hDsafe hOJ' hSafeHyp' (eR v) hv' hdv'

end CFJM.SpecGate
