import CFJM.SpecGate
import CFJM.ProbTools
import CFJM.LocalCut

/-!
# CFJM Shared Core Definitions & Modular Interface Contracts

Fixes all canonical definitions shared across Part I (`Pruning`, `Nibble`, `Legality`) and Part II/III
(`Erasure`, `ColoringApps`, `DesignsAndBarriers`), together with the six clean `Pkg` interface
structures decoupling the architecture:

- **`CFJM.Pruning`**: `CFJM.Pruning.pkg : PruningPkg`
- **`CFJM.Nibble`**: `CFJM.Nibble.pkg : PruningPkg → NibblePkg`
- **`CFJM.Legality`**: `CFJM.Legality.pkg : PruningPkg → NibblePkg → MetaTheoremPkg`
- **`CFJM.Erasure`**: `CFJM.Erasure.pkg : MetaTheoremPkg → ErasurePkg`
- **`CFJM.ColoringApps`**: `CFJM.ColoringApps.pkg : ErasurePkg → ColoringAppsPkg`
- **`CFJM.DesignsAndBarriers`**: `CFJM.DesignsAndBarriers.pkg : MetaTheoremPkg → DesignsAndBarriersPkg`
-/

namespace CFJM.Contracts

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools

universe u v w

/-! ## Section 1: Part I Calendar & Host Pruning Definitions -/

/-- The sampling calendar and pruning parameters from Section 2 (lines 379–395). -/
structure MetaCalendar where
  hp : HostParams
  ξ : ℝ
  hξ0 : 0 < ξ
  hξ : ξ < 1 / 8
  ζ : ℝ
  hζ0 : 0 < ζ
  hζ : ζ ≤ ξ / 8

namespace MetaCalendar

variable (cal : MetaCalendar)

def Γ' : ℝ := cal.hp.Γ + 1
def τ : ℝ := 1 - cal.ξ

noncomputable def cStar : ℝ :=
  (cal.ξ / 2) ^ cal.hp.s *
    Real.exp (- 16 * cal.Γ' * ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, (2 : ℝ) ^ (j - 1))

noncomputable def K : ℕ := max 1 (Nat.ceil cal.cStar⁻¹)

noncomputable def R : ℕ :=
  max (4 * cal.K)
    (Nat.ceil (((1 + cal.ζ) * (cal.K : ℝ) + (1 + cal.ζ) ^ 2 * (cal.K : ℝ) ^ 2 / 2) / (cal.ξ / 4)))

noncomputable def t : ℕ := 2 * cal.R + 4
noncomputable def T : ℕ := 10 * cal.t + 10
noncomputable def T' : ℕ := 10 * cal.t + 30
noncomputable def B : ℕ := (cal.hp.ℓ + 1) * (cal.T' + 4)
noncomputable def A : ℕ := 10 * (cal.hp.ℓ + 2) * (cal.T' + 4)

noncomputable def ν : ℝ := cal.hp.β / (24 * ((cal.B : ℝ) + 1))
noncomputable def θ₀ : ℝ := min (cal.ν / 4) (cal.hp.β / (24 * ((cal.A : ℝ) + 1)))

noncomputable def d (D : ℕ) : ℕ := Nat.floor ((D : ℝ) ^ cal.ν)
noncomputable def pEdge (D Q : ℕ) : ℝ := (cal.d D : ℝ) / (Q : ℝ)
noncomputable def μ (D : ℕ) : ℝ := (cal.K : ℝ) / ((cal.R : ℝ) * (cal.d D : ℝ))
noncomputable def τAt (i : ℕ) : ℝ := (i : ℝ) * cal.τ / (cal.R : ℝ)

/-- Locality radius in the original assignment-adjacency graph for pruning (`S_*`). -/
noncomputable def rPrune : ℕ := 2 * (cal.T + 4)

/-- Locality radius in the original assignment-adjacency graph for the nibble (`M_i`). -/
noncomputable def rLoc : ℕ := 2 * (cal.T + cal.t + 8)

lemma Γ'_ge_two : 2 ≤ cal.Γ' := by dsimp [Γ']; linarith [cal.hp.hΓ]
lemma τ_pos : 0 < cal.τ := by dsimp [τ]; linarith [cal.hξ]
lemma τ_lt_one : cal.τ < 1 := by dsimp [τ]; linarith [cal.hξ0]

lemma cStar_pos : 0 < cal.cStar := by
  dsimp [cStar]
  exact mul_pos (pow_pos (by linarith [cal.hξ0]) _) (Real.exp_pos _)

lemma K_pos : 1 ≤ cal.K := le_max_left _ _
lemma K_ge_inv_cStar : cal.cStar⁻¹ ≤ (cal.K : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))

lemma R_ge_four_K : 4 * cal.K ≤ cal.R := le_max_left _ _
lemma R_pos : 1 ≤ cal.R := le_trans (by have := cal.K_pos; omega) cal.R_ge_four_K

lemma K_div_R_le_quarter : (cal.K : ℝ) / (cal.R : ℝ) ≤ 1 / 4 := by
  have hR_pos : (0 : ℝ) < (cal.R : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.R_pos)
  rw [div_le_iff₀ hR_pos]
  have h4 : (4 : ℝ) * (cal.K : ℝ) ≤ (cal.R : ℝ) := by exact_mod_cast cal.R_ge_four_K
  linarith

lemma calendar_slack_le :
    ((1 + cal.ζ) * (cal.K : ℝ) + (1 + cal.ζ) ^ 2 * (cal.K : ℝ) ^ 2 / 2) / (cal.R : ℝ) ≤
      cal.ξ / 4 := by
  have hR_pos : (0 : ℝ) < (cal.R : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.R_pos)
  have hξ4 : (0 : ℝ) < cal.ξ / 4 := by linarith [cal.hξ0]
  have hceil :
      ((1 + cal.ζ) * (cal.K : ℝ) + (1 + cal.ζ) ^ 2 * (cal.K : ℝ) ^ 2 / 2) / (cal.ξ / 4) ≤
        (cal.R : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  rw [div_le_iff₀ hξ4] at hceil
  rw [div_le_iff₀ hR_pos]
  linarith

lemma ν_pos : 0 < cal.ν := by
  dsimp [ν]
  exact div_pos cal.hp.hβ0 (by positivity)

lemma ν_lt_one : cal.ν < 1 := by
  dsimp [ν]
  have hB : (0 : ℝ) ≤ (cal.B : ℝ) := Nat.cast_nonneg _
  have hβ : cal.hp.β ≤ 1 := cal.hp.hβ1
  rw [div_lt_one (by positivity)]
  linarith

lemma θ₀_pos : 0 < cal.θ₀ := by
  dsimp [θ₀]
  exact lt_min (by linarith [cal.ν_pos]) (div_pos cal.hp.hβ0 (by positivity))

lemma two_θ₀_lt_ν : 2 * cal.θ₀ < cal.ν := by
  have h1 : cal.θ₀ ≤ cal.ν / 4 := min_le_left _ _
  linarith [cal.ν_pos]

lemma A_θ₀_add_B_ν_lt : (cal.A : ℝ) * cal.θ₀ + (cal.B : ℝ) * cal.ν < cal.hp.β / 12 := by
  have h1 : cal.θ₀ ≤ cal.hp.β / (24 * ((cal.A : ℝ) + 1)) := min_le_right _ _
  have hA_lt : (cal.A : ℝ) * cal.θ₀ < cal.hp.β / 24 := by
    have hmul : (cal.A : ℝ) * cal.θ₀ ≤ (cal.A : ℝ) * (cal.hp.β / (24 * ((cal.A : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have hstrict : (cal.A : ℝ) * (cal.hp.β / (24 * ((cal.A : ℝ) + 1))) < cal.hp.β / 24 := by
      have hβ : 0 < cal.hp.β := cal.hp.hβ0
      have hA1 : (0 : ℝ) < (cal.A : ℝ) + 1 := by positivity
      have hfrac : (cal.A : ℝ) / ((cal.A : ℝ) + 1) < 1 := (div_lt_one hA1).2 (by linarith)
      calc
        (cal.A : ℝ) * (cal.hp.β / (24 * ((cal.A : ℝ) + 1)))
            = ((cal.A : ℝ) / ((cal.A : ℝ) + 1)) * (cal.hp.β / 24) := by
                field_simp [hA1.ne']
        _ < 1 * (cal.hp.β / 24) := mul_lt_mul_of_pos_right hfrac (by positivity)
        _ = cal.hp.β / 24 := one_mul _
    exact lt_of_le_of_lt hmul hstrict
  have hB_lt : (cal.B : ℝ) * cal.ν < cal.hp.β / 24 := by
    dsimp [ν]
    have hβ : 0 < cal.hp.β := cal.hp.hβ0
    have hB1 : (0 : ℝ) < (cal.B : ℝ) + 1 := by positivity
    have hfrac : (cal.B : ℝ) / ((cal.B : ℝ) + 1) < 1 := (div_lt_one hB1).2 (by linarith)
    calc
      (cal.B : ℝ) * (cal.hp.β / (24 * ((cal.B : ℝ) + 1)))
          = ((cal.B : ℝ) / ((cal.B : ℝ) + 1)) * (cal.hp.β / 24) := by
              field_simp [hB1.ne']
      _ < 1 * (cal.hp.β / 24) := mul_lt_mul_of_pos_right hfrac (by positivity)
      _ = cal.hp.β / 24 := one_mul _
  linarith

lemma pEdge_nonneg (D Q : ℕ) : 0 ≤ cal.pEdge D Q := by
  dsimp [pEdge]; positivity

lemma pEdge_le_one {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) : cal.pEdge D Q ≤ 1 := by
  dsimp [pEdge]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD.trans hDQ))
  rw [div_le_one hQpos]
  have hd_le_D : (cal.d D : ℝ) ≤ (D : ℝ) := by
    have h1 : (cal.d D : ℝ) ≤ (D : ℝ) ^ cal.ν := Nat.floor_le (by positivity)
    have h2 : (D : ℝ) ^ cal.ν ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD) cal.ν_lt_one.le
    simpa using h1.trans h2
  exact hd_le_D.trans (Nat.cast_le.2 hDQ)

lemma K_div_Q_nonneg (Q : ℕ) : 0 ≤ (cal.K : ℝ) / (Q : ℝ) := by positivity

lemma K_div_Q_le_one {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (hKd : cal.K ≤ cal.d D) :
    (cal.K : ℝ) / (Q : ℝ) ≤ 1 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD.trans hDQ))
  have h1 : (cal.K : ℝ) / (Q : ℝ) ≤ cal.pEdge D Q :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hKd) hQpos.le
  exact h1.trans (cal.pEdge_le_one hD hDQ)

lemma R_mul_μ_le_one {D : ℕ} (hKd : cal.K ≤ cal.d D) :
    (cal.R : ℝ) * cal.μ D ≤ 1 := by
  dsimp [μ]
  have hR_ne : (cal.R : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.R_pos)).ne'
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.K_pos) hKd)
  have hK_le : (cal.K : ℝ) ≤ (cal.d D : ℝ) := Nat.cast_le.2 hKd
  have hsimp : (cal.R : ℝ) * ((cal.K : ℝ) / ((cal.R : ℝ) * (cal.d D : ℝ))) = (cal.K : ℝ) / (cal.d D : ℝ) := by
    field_simp [hR_ne, hd_pos.ne']
  rw [hsimp, div_le_one hd_pos]
  exact hK_le

end MetaCalendar

/-! ## Section 2: Augmented Conflicts, Incidence Graph, Pruning, and Fixed-Host Nibble -/

section HostNibbleDefs

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Partner relation from Section 2 (lines 364–365): `x ≠ y` whose `j`-links intersect in more
than `D^{j - β/3}` sets for some `2 ≤ j < ℓ`. -/
def arePartners (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x y : Assign) : Prop :=
  x ≠ y ∧ ∃ j ∈ Finset.Ico 2 hp.ℓ,
    (D : ℝ) ^ ((j : ℝ) - hp.β / 3) < ((H.link j x ∩ H.link j y).card : ℝ)

/-- Auxiliary pair factors `C_share^(2)` of partner pairs. -/
noncomputable def partnerPairs (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ) :
    Finset (Finset Assign) :=
  by
    classical
    exact ((Finset.univ : Finset (Assign × Assign)).filter
      (fun p => arePartners H hp D p.1 p.2)).image (fun p => ({p.1, p.2} : Finset Assign))

/-- Augmented conflict family `C' = C ∪ C_share^(2)`. -/
noncomputable def augConflicts (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ) :
    Finset (Finset Assign) :=
  H.conflicts ∪ partnerPairs H hp D

/-- When no distinct assignments are partners, `augConflicts H hp D = H.conflicts`. -/
lemma augConflicts_eq_of_no_partners (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (hnp : ∀ j : ℕ, 2 ≤ j → j < hp.ℓ → ∀ x y : Assign, x ≠ y →
      ((H.link j x ∩ H.link j y).card : ℝ) ≤ (D : ℝ) ^ ((j : ℝ) - hp.β / 3)) :
    augConflicts H hp D = H.conflicts := by
  classical
  have hpe : partnerPairs H hp D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    rcases Finset.mem_image.1 hC with ⟨⟨x, y⟩, hxy, _⟩
    rcases (Finset.mem_filter.1 hxy).2 with ⟨hne, j, hj, hgt⟩
    rcases Finset.mem_Ico.1 hj with ⟨hj2, hjl⟩
    linarith [hnp j hj2 hjl x y hne]
  simp [augConflicts, hpe]

/-- Factor type in the incidence graph: either a resource `Sum.inl v` or a conflict `Sum.inr C`. -/
abbrev Factor (Res Assign : Type) := Res ⊕ Finset Assign

/-- Node type of the bipartite incidence graph `I(S)`: assignments on the left, factors on the right. -/
abbrev IncNode (Res Assign : Type) := Assign ⊕ Factor Res Assign

/-- Bipartite incidence relation between an assignment `x` and a factor `h` in host `S`. -/
def IncMeets (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (x : Assign) (h : Factor Res Assign) : Prop :=
  x ∈ S ∧
    match h with
    | Sum.inl v => v ∈ H.res x
    | Sum.inr C => C ∈ confs ∧ C ⊆ S ∧ x ∈ C

/-- Bipartite incidence graph `I(S)` on `IncNode Res Assign`. -/
def incGraph (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) : SimpleGraph (IncNode Res Assign) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr h => IncMeets H confs S x h
    | Sum.inr h, Sum.inl x => IncMeets H confs S x h
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

/-- Assignment `x ∈ S` lies on a simple incidence cycle of length `≤ len` in `I(S)`. -/
def OnShortIncCycle (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (len : ℕ) (x : Assign) : Prop :=
  x ∈ S ∧ ∃ p : (incGraph H confs S).Walk (Sum.inl x) (Sum.inl x), p.IsCycle ∧ p.length ≤ len

/-- Factor `h` lies on a simple incidence cycle of length `≤ len` in `I(S)`. -/
def FactorOnShortIncCycle (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (len : ℕ) (h : Factor Res Assign) : Prop :=
  ∃ p : (incGraph H confs S).Walk (Sum.inr h) (Sum.inr h), p.IsCycle ∧ p.length ≤ len

/-- Stage-1 pruning: remove all assignments lying on a simple incidence cycle of length `≤ len`. -/
noncomputable def stage1Prune (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (len : ℕ) (S : Finset Assign) : Finset Assign :=
  by
    classical
    exact S.filter (fun x => ¬ OnShortIncCycle H confs S len x)

/-- Degree `d_S(v)` of resource `v` inside assignment subset `S`. -/
def resDegIn (H : MatchingHostSpec Res Assign) (S : Finset Assign) (v : Res) : ℕ :=
  (S.filter (fun x => v ∈ H.res x)).card

/-- Number of rank-`j` conflicts in `confs` wholly contained in `S` and containing `x`. -/
def confDegIn (confs : Finset (Finset Assign)) (S : Finset Assign) (j : ℕ) (x : Assign) : ℕ :=
  (confs.filter (fun C => C.card = j ∧ C ⊆ S ∧ x ∈ C)).card

/-- Stage-2 cap marking (Section 2, lines 401–404). -/
def isCapMarked (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S₁ : Finset Assign) (x : Assign) : Prop :=
  (∃ v ∈ H.res x, (1 + cal.ζ) * (cal.d D : ℝ) < (resDegIn H S₁ v : ℝ)) ∨
  (∃ j ∈ Finset.Icc 2 cal.hp.ℓ,
    4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1) < (confDegIn confs S₁ j x : ℝ))

/-- Stage-2 pruning: remove all cap-marked assignments. -/
noncomputable def stage2Prune (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S₁ : Finset Assign) : Finset Assign :=
  by
    classical
    exact S₁.filter (fun x => ¬ isCapMarked H confs cal D S₁ x)

/-- Indicator subset of sampled assignments from a Boolean sample `s : Assign → Bool`. -/
def sampleFinset (s : Assign → Bool) : Finset Assign :=
  Finset.univ.filter (fun x => s x = true)

/-- Pruned host `S_*` obtained from initial sample `s : Assign → Bool` on `H`. -/
noncomputable def prunedSet (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (s : Assign → Bool) : Finset Assign :=
  let confs := augConflicts H cal.hp D
  stage2Prune H confs cal D (stage1Prune H confs cal.T (sampleFinset s))

/-- Predicate asserting that `S` is a valid pruned host: girth of `I(S)` exceeds `cal.T` and
both resource-degree and factor-degree caps hold. -/
def IsPrunedHost (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) : Prop :=
  (∀ {w : IncNode Res Assign} (p : (incGraph H confs S).Walk w w), p.IsCycle → cal.T < p.length) ∧
  (∀ v : Res, (resDegIn H S v : ℝ) ≤ (1 + cal.ζ) * (cal.d D : ℝ)) ∧
  (∀ x ∈ S, ∀ j ∈ Finset.Icc 2 cal.hp.ℓ,
    (confDegIn confs S j x : ℝ) ≤ 4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1))

/-- Canonical sampling distribution on `Assign → Bool` with probability `p = d / Q`. -/
noncomputable def sampleDist (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) :
    FinDist (Assign → Bool) :=
  constBernoulliProd (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)

/-- Canonical raw-time distribution on `Option (Fin cal.R)`: mass `μ` at each `some i`,
remaining mass `1 - R μ` at `none` (`∞`). -/
noncomputable def rawTimeDist (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D) :
    FinDist (Option (Fin cal.R)) where
  prob
    | some _ => cal.μ D
    | none => 1 - (cal.R : ℝ) * cal.μ D
  nonneg x := by
    cases x with
    | some _ => dsimp [MetaCalendar.μ]; positivity
    | none => linarith [cal.R_mul_μ_le_one hKd]
  sum_eq_one := by
    rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Active factors incident to `x` in `(H, confs, S)`. -/
noncomputable def activeFactorsAt (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (x : Assign) : Finset (Factor Res Assign) :=
  by
    classical
    exact (H.res x).image Sum.inl ∪
      (confs.filter (fun C => C ⊆ S ∧ x ∈ C)).image Sum.inr

/-- Members of a factor `h` inside `S`. -/
def factorMembers (H : MatchingHostSpec Res Assign) (S : Finset Assign)
    (h : Factor Res Assign) : Finset Assign :=
  match h with
  | Sum.inl v => S.filter (fun y => v ∈ H.res y)
  | Sum.inr C => C ∩ S

/-- Deterministic willingness recursion `wProb` (Section 3.1, lines 572–584). -/
noncomputable def wProb (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) :
    ℕ → Assign → Factor Res Assign → ℝ
  | i, x, h =>
      let z : Assign → Factor Res Assign → ℝ := fun y h' =>
        cal.μ D + ∑ i' : Fin i, wProb H confs cal D S i'.1 y h'
      let pass : Factor Res Assign → Assign → ℝ := fun h' y =>
        match h' with
        | Sum.inl _ => ∏ u ∈ (factorMembers H S h').erase y, (1 - z u h')
        | Sum.inr _ => 1 - ∏ u ∈ (factorMembers H S h').erase y, z u h'
      let b : ℝ := ∏ h' ∈ activeFactorsAt H confs S x, pass h' x
      let a : ℝ := if b = 0 then 1 else min 1 (cal.τ / ((cal.K : ℝ) * b))
      cal.μ D * a * ∏ h' ∈ (activeFactorsAt H confs S x).erase h, pass h' x
termination_by i => i

/-- Deterministic signal probability `z_{yh}(i) = μ + ∑_{i' < i} w_{yh}(i')`. -/
noncomputable def zProb (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign)
    (i : ℕ) (y : Assign) (h : Factor Res Assign) : ℝ :=
  cal.μ D + ∑ i' : Fin i, wProb H confs cal D S i'.1 y h

/-- Deterministic factor pass probability `P_{hx}(i)`. -/
noncomputable def passProb (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign)
    (i : ℕ) (h : Factor Res Assign) (x : Assign) : ℝ :=
  match h with
  | Sum.inl _ => ∏ u ∈ (factorMembers H S h).erase x, (1 - zProb H confs cal D S i u h)
  | Sum.inr _ => 1 - ∏ u ∈ (factorMembers H S h).erase x, zProb H confs cal D S i u h

/-- Deterministic branch-survival probability `b_i(x) = ∏_{h ∋ x} P_{hx}(i)`. -/
noncomputable def bProb (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign) : ℝ :=
  ∏ h ∈ activeFactorsAt H confs S x, passProb H confs cal D S i h x

/-- Deterministic keep threshold `a_i(x) = min(1, τ / (K * b_i(x)))` (or `1` if `b_i(x) = 0`). -/
noncomputable def aProb (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign) : ℝ :=
  let b := bProb H confs cal D S i x
  if b = 0 then 1 else min 1 (cal.τ / ((cal.K : ℝ) * b))

lemma aProb_le_one (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign) :
    aProb H confs cal D S i x ≤ 1 := by
  dsimp [aProb]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Clamped keep probability in `[0, 1]` (equals `aProb` on every pruned host). -/
noncomputable def aProbClamped (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign) : ℝ :=
  max 0 (aProb H confs cal D S i x)

lemma aProbClamped_nonneg (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign) :
    0 ≤ aProbClamped H confs cal D S i x :=
  le_max_left _ _

lemma aProbClamped_le_one (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign) :
    aProbClamped H confs cal D S i x ≤ 1 :=
  max_le zero_le_one (aProb_le_one H confs cal D S i x)

/-- Fixed-host conditional nibble distribution on `Assign → Option (Fin R) × (Fin R → Bool)`. -/
noncomputable def nibbleCondDist (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D) (S : Finset Assign) :
    FinDist (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) :=
  prodDist fun x =>
    (rawTimeDist cal hKd).prod
      (prodDist fun i : Fin cal.R =>
        FinDist.bernoulli (aProbClamped H confs cal D S i.1 x)
          (aProbClamped_nonneg H confs cal D S i.1 x)
          (aProbClamped_le_one H confs cal D S i.1 x))

/-- Deterministic random-nibble willingness indicator `willing ... i x h` (Section 3.1). -/
noncomputable def willing (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R))
    (keep : Assign → Fin R → Bool) : ℕ → Assign → Factor Res Assign → Bool
  | i, x, h =>
      by
        classical
        exact if hi : i < R then
          let sig : Assign → Factor Res Assign → Prop := fun y h' =>
            raw y = some ⟨i, hi⟩ ∨
              ∃ i' : Fin i, willing H confs S raw keep i'.1 y h' = true
          let fpass : Factor Res Assign → Prop := fun h' =>
            match h' with
            | Sum.inl _ => ∀ y ∈ (factorMembers H S h').erase x, ¬ sig y h'
            | Sum.inr _ => ∃ y ∈ (factorMembers H S h').erase x, ¬ sig y h'
          decide (x ∈ S ∧ raw x = some ⟨i, hi⟩ ∧ keep x ⟨i, hi⟩ = true ∧
            ∀ h' ∈ (activeFactorsAt H confs S x).erase h, fpass h')
        else false
termination_by i => i

/-- Signal sent by `y` toward `h` at round `i`: raw time `i` or earlier willingness toward `h`. -/
noncomputable def signalsAt (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R))
    (keep : Assign → Fin R → Bool) (i : ℕ) (y : Assign) (h : Factor Res Assign) : Bool :=
  by
    classical
    exact if hi : i < R then
      decide (raw y = some ⟨i, hi⟩ ∨ ∃ i' : Fin i, willing H confs S raw keep i'.1 y h = true)
    else false

/-- Factor test passed by `x` at factor `h` in round `i`. -/
noncomputable def factorPassesAt (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R))
    (keep : Assign → Fin R → Bool) (i : ℕ) (x : Assign) (h : Factor Res Assign) : Bool :=
  by
    classical
    exact match h with
      | Sum.inl _ => decide (∀ y ∈ (factorMembers H S h).erase x,
          signalsAt H confs S raw keep i y h = false)
      | Sum.inr _ => decide (∃ y ∈ (factorMembers H S h).erase x,
          signalsAt H confs S raw keep i y h = false)

/-- Assignment `x` is selected at exact round `i < R`. -/
noncomputable def selectedAt (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R))
    (keep : Assign → Fin R → Bool) (i : ℕ) (x : Assign) : Bool :=
  by
    classical
    exact if hi : i < R then
      decide (x ∈ S ∧ raw x = some ⟨i, hi⟩ ∧ keep x ⟨i, hi⟩ = true ∧
        ∀ h ∈ activeFactorsAt H confs S x, factorPassesAt H confs S raw keep i x h = true)
    else false

/-- Assignment `x` is selected by round `k` (`∃ i < k, selectedAt ... i x = true`). -/
noncomputable def selectedBy (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R))
    (keep : Assign → Fin R → Bool) (k : ℕ) (x : Assign) : Prop :=
  ∃ i < k, selectedAt H confs S raw keep i x = true

/-- Matching `M_k` produced by round `k` of the fixed-host nibble. -/
noncomputable def nibbleMatching (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R))
    (keep : Assign → Fin R → Bool) (k : ℕ) : Finset Assign :=
  by
    classical
    exact S.filter (fun x => selectedBy H confs S raw keep k x)

/-- Assignments in `S` within incidence-graph distance `≤ r` of `x` in `incGraph H confs S`. -/
noncomputable def incAssignBall (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (x : Assign) (r : ℕ) : Finset Assign :=
  by
    classical
    exact S.filter (fun y =>
      ∃ p : (incGraph H confs S).Walk (Sum.inl x) (Sum.inl y), p.length ≤ r)

/-- Sampled assignments at `v` lying on a short circuit (`≤ len`) or incident to a sampled
conflict lying on a short circuit (`≤ len`), used in Lemma 2.1 Case 2 and Theorem 1(c). -/
noncomputable def virtCircuitBadRoots (H : MatchingHostSpec Res Assign) (len : ℕ)
    (v : Res) (u : Assign → Bool) : Finset Assign :=
  by
    classical
    exact (H.assignsAt v).filter fun x =>
      u x = true ∧
        (OnShortIncCycle H H.conflicts (sampleFinset u) len x ∨
          ∃ C ∈ H.conflicts, C ⊆ sampleFinset u ∧ x ∈ C ∧
            FactorOnShortIncCycle H H.conflicts (sampleFinset u) len (Sum.inr C))

end HostNibbleDefs

/-! ## Section 3: Pruning Interface Contract (`PruningPkg`) -/

/-- **`CFJM.Pruning` Export Contract**:
Section 2 (`lem:prune`): deterministic pruned-host invariants, pruning locality, retained-degree
concentration `(2.2)`, and Case-2 union-sample short-circuit tail for Theorem 1(c). -/
structure PruningPkg where
  /-- Deterministic: `prunedSet` is a subset of `sampleFinset` and satisfies `IsPrunedHost`. -/
  prunedSet_isPrunedHost :
    ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
      (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ) (s : Assign → Bool),
      prunedSet H cal D s ⊆ sampleFinset s ∧
      IsPrunedHost H (augConflicts H cal.hp D) cal D (prunedSet H cal D s)
  /-- Locality: membership `x ∈ prunedSet H cal D s` depends only on `H.assignBall x cal.rPrune`. -/
  prunedSet_dependsOn :
    ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
      (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ) (x : Assign)
      (s₁ s₂ : Assign → Bool),
      (∀ y ∈ H.assignBall x cal.rPrune, s₁ y = s₂ y) →
      (x ∈ prunedSet H cal D s₁ ↔ x ∈ prunedSet H cal D s₂)
  /-- Lemma 2.1 Eq. `(2.2)`: retained degree concentration `|d_*(v) - d d_v / Q| ≤ ζ d`
  except with stretched-exponential probability `exp(-D^{κ₁})`. -/
  degree_tail :
    ∀ (cal : MetaCalendar),
      ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∃ D₁ : ℕ, ∃ hD₁ : 1 ≤ D₁,
        ∀ (D Q : ℕ) (hD : D₁ ≤ D),
          ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
            (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q),
            ∀ v : Res,
              (sampleDist cal (hD₁.trans hD) hHyp.H1_Q_ge).probOf
                {s | cal.ζ * (cal.d D : ℝ) <
                  |(resDegIn H (prunedSet H cal D s) v : ℝ) -
                    (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)|} ≤
                Real.exp (- (D : ℝ) ^ κ₁)
  /-- Lemma 2.1 Case 2 (no-partner union-sample short-circuit tail for Theorem 1(c)):
  when `C₂ = ∅` and there are no partners, in any independent union sample with marginal
  probabilities `≤ 2p`, the probability that more than `d / 32` sampled assignments at `v`
  either lie on a circuit of length `≤ T'` or belong to a conflict factor lying on such a
  circuit is at most `exp(-D^{κ_virt})`. -/
  union_sample_circuit_tail :
    ∀ (cal : MetaCalendar),
      ∃ κ_virt : ℝ, 0 < κ_virt ∧ ∃ D_virt : ℕ, 1 ≤ D_virt ∧
        ∀ (D Q : ℕ) (_hD : D_virt ≤ D),
          ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
            (H : MatchingHostSpec Res Assign) (_hHyp : H.SatisfiesHypotheses cal.hp D Q),
            H.conflictsOfSize 2 = ∅ →
            (∀ j : ℕ, 2 ≤ j → j < cal.hp.ℓ → ∀ x y : Assign, x ≠ y →
              ((H.link j x ∩ H.link j y).card : ℝ) ≤ (D : ℝ) ^ ((j : ℝ) - cal.hp.β / 3)) →
            ∀ (q : Assign → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
              (_hq2p : ∀ x, q x ≤ 2 * cal.pEdge D Q) (v : Res),
              (prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)).probOf
                {u | (cal.d D : ℝ) / 32 < ((virtCircuitBadRoots H cal.T' v u).card : ℝ)} ≤
                Real.exp (- (D : ℝ) ^ κ_virt)

/-! ## Section 4: Nibble Interface Contract (`NibblePkg`) -/

/-- Host-level local nibble realization supplied by `CFJM.Nibble` for a given `(cal, D, Q, H)`. -/
structure NibbleProcess (cal : MetaCalendar) (D Q : ℕ) (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (hKd : cal.K ≤ cal.d D)
    {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) where
  Tape : Assign → Type
  instF : ∀ x, Fintype (Tape x)
  dist : ∀ x, FinDist (Tape x)
  tapeSample : (∀ x, Tape x) → (Assign → Bool)
  tapeRaw : (∀ x, Tape x) → (Assign → Option (Fin cal.R))
  tapeKeep : (∀ x, Tape x) → (Assign → Fin cal.R → Bool)
  /-- Raw marks `(tapeSample x && (tapeRaw x).isSome)` follow independent Bernoulli `K / Q`. -/
  mark_marginal :
    ∀ (E : Set (Assign → Bool)),
      (prodDist dist).probOf {ω | (fun x => tapeSample ω x && (tapeRaw ω x).isSome) ∈ E} =
        (constBernoulliProd ((cal.K : ℝ) / (Q : ℝ))
          (cal.K_div_Q_nonneg Q) (cal.K_div_Q_le_one hD hDQ hKd)).probOf E
  /-- Exact Fubini disintegration of `prodDist dist` into `sampleDist` × `nibbleCondDist (prunedSet s)`. -/
  fubini_sample :
    ∀ (E : (Assign → Bool) → (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) → Prop),
      (prodDist dist).probOf {ω | E (tapeSample ω) (fun x => (tapeRaw ω x, tapeKeep ω x))} =
        ∑ s : Assign → Bool,
          (sampleDist cal hD hDQ).prob s *
            (nibbleCondDist H (augConflicts H cal.hp D) cal hKd (prunedSet H cal D s)).probOf
              {rk | E s rk}
  /-- `M 0 = ∅`, increasing, conflict-free, and every selection is raw-marked. -/
  M_zero : ∀ ω,
    nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (tapeSample ω))
      (tapeRaw ω) (tapeKeep ω) 0 = ∅
  M_mono : ∀ i ω, i < cal.R →
    nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (tapeSample ω))
      (tapeRaw ω) (tapeKeep ω) i ⊆
    nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (tapeSample ω))
      (tapeRaw ω) (tapeKeep ω) (i + 1)
  M_conflictFree : ∀ i ω, i ≤ cal.R →
    H.IsConflictFree
      (nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (tapeSample ω))
        (tapeRaw ω) (tapeKeep ω) i)
  M_selected_marked : ∀ i ω, i ≤ cal.R → ∀ x,
    x ∈ nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (tapeSample ω))
      (tapeRaw ω) (tapeKeep ω) i →
    tapeSample ω x = true ∧ (tapeRaw ω x).isSome = true
  /-- Bounded-radius locality in original assignment-adjacency graph (`cal.rLoc`). -/
  M_dependsOn : ∀ i ≤ cal.R, ∀ x : Assign,
    EventDependsOn
      {ω | x ∈ nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (tapeSample ω))
        (tapeRaw ω) (tapeKeep ω) i}
      (H.assignBall x cal.rLoc)
  goodDeg_dependsOn : ∀ v : Res,
    EventDependsOn
      {ω | |(resDegIn H (prunedSet H cal D (tapeSample ω)) v : ℝ) -
        (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)| ≤ cal.ζ * (cal.d D : ℝ)}
      (H.resBall v cal.rLoc)

/-- **`CFJM.Nibble` Export Contract**:
Sections 3.1–3.2 (`lem:law`, `lem:joint` with `Y_H` shared-resource splitting, local `NibbleProcess`,
fixed-host selection marginal & incidence-ball locality, joint estimates `(1.1)`, and trajectories `(1.2)`). -/
structure NibblePkg where
  /-- Fixed-host Lemma 3.1 (`lem:law`) + radius-`t` incidence locality (consumed directly by `CFJM.Legality`). -/
  fixed_host_law :
    ∀ (cal : MetaCalendar),
      ∃ D_law : ℕ, 1 ≤ D_law ∧ ∃ hKd_all : ∀ D ≥ D_law, cal.K ≤ cal.d D,
        ∀ (D Q : ℕ) (hD : D_law ≤ D),
          ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
            (H : MatchingHostSpec Res Assign) (_hHyp : H.SatisfiesHypotheses cal.hp D Q)
            (S : Finset Assign),
            IsPrunedHost H (augConflicts H cal.hp D) cal D S →
            (∀ x ∈ S,
              (nibbleCondDist H (augConflicts H cal.hp D) cal (hKd_all D hD) S).probOf
                {rk | x ∈ nibbleMatching H (augConflicts H cal.hp D) S
                  (fun y => (rk y).1) (fun y => (rk y).2) cal.R} =
                cal.τ / (cal.d D : ℝ)) ∧
            (∀ x ∈ S,
              EventDependsOn
                {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
                  x ∈ nibbleMatching H (augConflicts H cal.hp D) S
                    (fun y => (rk y).1) (fun y => (rk y).2) cal.R}
                (incAssignBall H (augConflicts H cal.hp D) S x cal.t))
  /-- Full Theorem 1(a) bundle: uniform exponents/thresholds and per-host `NibbleProcess`. -/
  partA :
    ∀ (cal : MetaCalendar),
      ∃ (θ κ : ℝ) (D_base : ℕ) (D_joint : ℝ → ℕ)
        (κ_traj : ℝ → ℝ) (D_traj : ℝ → ℕ),
        0 < θ ∧ 0 < κ ∧ ∃ hD_base : 1 ≤ D_base,
        (∀ D ≥ D_base, cal.K ≤ cal.d D) ∧
        (∀ ω₀ : ℝ, 0 < ω₀ → 0 < κ_traj ω₀) ∧
        ∀ (D Q : ℕ) (hD : D_base ≤ D)
          {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q),
          ∃ (hKd : cal.K ≤ cal.d D)
            (proc : NibbleProcess cal D Q (hD_base.trans hD) hHyp.H1_Q_ge hKd H),
            letI := proc.instF
            let μ := prodDist proc.dist
            let M : ℕ → (∀ x, proc.Tape x) → Finset Assign := fun i ω =>
              nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (proc.tapeSample ω))
                (proc.tapeRaw ω) (proc.tapeKeep ω) i
            let goodDeg : Res → Set (∀ x, proc.Tape x) := fun v =>
              {ω | |(resDegIn H (prunedSet H cal D (proc.tapeSample ω)) v : ℝ) -
                (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)| ≤ cal.ζ * (cal.d D : ℝ)}
            (∀ v : Res, μ.probOf (goodDeg v)ᶜ ≤ Real.exp (- (D : ℝ) ^ κ)) ∧
            (∀ ε : ℝ, 0 < ε → D_joint ε ≤ D →
              ∀ i ≤ cal.R,
                ∀ (F : Finset Assign) (Hset : Finset Res),
                  H.IsMatching F →
                  (∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x) →
                  F.card + Hset.card ≤ Nat.floor ((D : ℝ) ^ θ) →
                  let DH : Set (∀ x, proc.Tape x) := ⋂ v ∈ Hset, goodDeg v
                  μ.probOf ({ω | F ⊆ M i ω ∧ Hset ⊆ H.vac (M i ω)} ∩ DH) ≤
                    ((cal.τAt i + ε) / (Q : ℝ)) ^ F.card *
                      ∏ v ∈ Hset, min (1 : ℝ) (1 - cal.τAt i * (H.resDeg v : ℝ) / (Q : ℝ) + cal.ζ + ε) ∧
                  (i = cal.R →
                    μ.probOf {ω | F ⊆ M cal.R ω ∧ Hset ⊆ H.vac (M cal.R ω)} ≤
                      ((cal.τ + ε) / (Q : ℝ)) ^ F.card *
                        ∏ v ∈ Hset, min (1 : ℝ) (1 - cal.τ * (H.resDeg v : ℝ) / (Q : ℝ) + cal.ζ + ε))) ∧
            (∀ ω₀ : ℝ, 0 < ω₀ → D_traj ω₀ ≤ D →
              ∀ U : Finset Res, U.card ≤ D →
                μ.probOf {ω | ∃ i ≤ cal.R,
                  (cal.ζ + ω₀) * (D : ℝ) <
                    |((U \ H.vac (M i ω)).card : ℝ) -
                      cal.τAt i * ∑ v ∈ U, (H.resDeg v : ℝ) / (Q : ℝ)|} ≤
                  Real.exp (- (D : ℝ) ^ (κ_traj ω₀)))

/-! ## Section 5: Legality & Meta-Theorem Interface Contract (`MetaTheoremPkg`) -/

/-- **`CFJM.Legality` Export Contract**:
Completes Part I (Theorem 1(b) via Talagrand & Harris, Theorem 1(c) via virtual inspection)
and assembles `Theorem1MetaStmt.{0, 0}` (lifted to `{u, v}` by `CFJM.SpecGate.lift_theorem1_meta`). -/
structure MetaTheoremPkg where
  theorem1_meta_type0 : Theorem1MetaStmt.{0, 0}

/-! ## Section 6: Part II Coloring Erasure Predicates & Erasure Contract (`ErasurePkg`) -/

/-- Logarithmic path-length cutoff `L = 16 * ⌈(log D)^2 / 16⌉` (Section 4.2, Eq. `eq:scales`). -/
noncomputable def logCutoff (D : ℕ) : ℕ :=
  16 * Nat.ceil ((Real.log (D : ℝ)) ^ 2 / 16)

/-- Proper partial edge coloring of a simple graph `G`. -/
def IsProperPartialGraphColoring {V Col : Type*} (G : SimpleGraph V)
    (Φ : G.edgeSet → Option Col) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) →
    ∀ c : Col, Φ e₁ = some c → Φ e₂ = some c → False

/-- Color `c` is missing at both endpoints of `e` under partial coloring `Φ`. -/
def IsColorMissingAtEnds {V Col : Type*} (G : SimpleGraph V)
    (Φ : G.edgeSet → Option Col) (e : G.edgeSet) (c : Col) : Prop :=
  ∀ e' : G.edgeSet, e' ≠ e →
    (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) → Φ e' ≠ some c

/-- Blank degree at vertex `v` under partial graph coloring `Φ`. -/
noncomputable def graphBlankDeg {V Col : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Φ : G.edgeSet → Option Col) (v : V) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V) ∧ Φ e = none)).card

/-- All-old bichromatic cycle check on `G`: a simple cycle `p` whose edges are all colored
by `Φ` using at most two colors `{c₁, c₂}`. -/
def IsOldBichromaticCycle {V Col : Type*} (G : SimpleGraph V) (Φ : G.edgeSet → Option Col)
    {w : V} (p : G.Walk w w) (c₁ c₂ : Col) : Prop :=
  p.IsCycle ∧
    ∀ e : G.edgeSet, (e : Sym2 V) ∈ p.edges → Φ e = some c₁ ∨ Φ e = some c₂

/-- Alternating simple path in `Φ` between `x` and `y` using colors `{c₁, c₂}`. -/
def IsOldAltPath {V Col : Type*} (G : SimpleGraph V) (Φ : G.edgeSet → Option Col)
    {x y : V} (p : G.Walk x y) (c₁ c₂ : Col) : Prop :=
  p.IsPath ∧ c₁ ≠ c₂ ∧
    ∀ e : G.edgeSet, (e : Sym2 V) ∈ p.edges → Φ e = some c₁ ∨ Φ e = some c₂

/-- A color `c` at blank edge `e` closes a one-blank bichromatic cycle in `Φ`. -/
def ClosesOneBlankCycle {V Col : Type*} (G : SimpleGraph V) (Φ : G.edgeSet → Option Col)
    (e : G.edgeSet) (c : Col) : Prop :=
  ∃ (w : V) (p : G.Walk w w) (a : Col),
    p.IsCycle ∧ (e : Sym2 V) ∈ p.edges ∧ a ≠ c ∧
    ∀ e' : G.edgeSet, (e' : Sym2 V) ∈ p.edges → e' ≠ e → Φ e' = some a ∨ Φ e' = some c

/-- Side colors `a` witnessing a mixed square at blank edge `e` in simple graph `G`:
two surviving arms of color `a` at the two distinct ends of `e` leading to a blank opposite `f`. -/
noncomputable def graphMixedSquareColors {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Φ : G.edgeSet → Option (Fin N)) (e : G.edgeSet) : Finset (Fin N) :=
  by
    classical
    exact Finset.univ.filter fun a =>
      ∃ (u v x y : Fin n) (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) (hxy : G.Adj x y),
        (e : Sym2 (Fin n)) = s(u, v) ∧ x ≠ v ∧ y ≠ u ∧ x ≠ y ∧
        Φ ⟨s(u, x), hux⟩ = some a ∧ Φ ⟨s(v, y), hvy⟩ = some a ∧ Φ ⟨s(x, y), hxy⟩ = none

/-- Count `X_{xy}(m)` of unordered color pairs on old alternating `x, y`-paths of length `≥ m`. -/
noncomputable def graphAltPathColorPairs {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Φ : G.edgeSet → Option (Fin N)) (x y : Fin n) (m : ℕ) : Finset (Fin N × Fin N) :=
  by
    classical
    exact Finset.univ.filter fun p =>
      p.1 < p.2 ∧ ∃ (w : G.Walk x y), w.IsPath ∧ m ≤ w.length ∧
        ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ w.edges → Φ e = some p.1 ∨ Φ e = some p.2

/-- Ordered color pairs `(c₁, c₂)` (`c₁ ≠ c₂`) forming a feasible disjoint two-blank nonsquare
cycle of length `≥ 6` through blank root `e` (with `c₁` on `e` and `c₂` as companion color). -/
noncomputable def graphDisjointTwoBlankPairs {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Φ : G.edgeSet → Option (Fin N)) (e : G.edgeSet) : Finset (Fin N × Fin N) :=
  by
    classical
    exact Finset.univ.filter fun pc =>
      pc.1 ≠ pc.2 ∧
      IsColorMissingAtEnds G Φ e pc.1 ∧
      ∃ (f : G.edgeSet) (w : Fin n) (p : G.Walk w w),
        Φ f = none ∧ (∀ v : Fin n, ¬ (v ∈ (e : Sym2 (Fin n)) ∧ v ∈ (f : Sym2 (Fin n)))) ∧
        p.IsCycle ∧ 6 ≤ p.length ∧
        (e : Sym2 (Fin n)) ∈ p.edges ∧ (f : Sym2 (Fin n)) ∈ p.edges ∧
        (∀ e' : G.edgeSet, (e' : Sym2 (Fin n)) ∈ p.edges → e' ≠ e → e' ≠ f →
          Φ e' = some pc.1 ∨ Φ e' = some pc.2) ∧
        (IsColorMissingAtEnds G Φ f pc.1 ∨ IsColorMissingAtEnds G Φ f pc.2)

/-- Rigid (3-total-color) all-old simple cycle in a partial total coloring `(φ, Φ)`. -/
def IsOldRigidCycle {V : Type*} {Q : ℕ} (G : SimpleGraph V)
    (φ : V → Fin Q) (Φ : G.edgeSet → Option (Fin Q)) {w : V} (p : G.Walk w w) : Prop :=
  p.IsCycle ∧
    (∀ e : G.edgeSet, (e : Sym2 V) ∈ p.edges → (Φ e).isSome) ∧
    ∃ c₁ c₂ c₃ : Fin Q,
      (∀ v ∈ p.support, φ v = c₁ ∨ φ v = c₂ ∨ φ v = c₃) ∧
      (∀ e : G.edgeSet, (e : Sym2 V) ∈ p.edges →
        Φ e = some c₁ ∨ Φ e = some c₂ ∨ Φ e = some c₃)

/-- Mixed Berge-square opposite blank edges `f` at blank root `e` in an `r`-uniform hypergraph. -/
noncomputable def hyperMixedSquareOpposites {n m r Q : ℕ}
    (H : UniformHypergraph (Fin n) (Fin m) r) (Φ : Fin m → Option (Fin Q))
    (e : Fin m) : Finset (Fin m) :=
  by
    classical
    exact Finset.univ.filter fun f =>
      f ≠ e ∧ Φ f = none ∧
      ∃ (a : Fin Q) (arm₁ arm₂ : Fin m) (v₁ v₂ w₁ w₂ : Fin n),
        arm₁ ≠ arm₂ ∧ arm₁ ≠ e ∧ arm₁ ≠ f ∧ arm₂ ≠ e ∧ arm₂ ≠ f ∧
        Φ arm₁ = some a ∧ Φ arm₂ = some a ∧
        v₁ ∈ H.verts e ∧ v₂ ∈ H.verts e ∧ v₁ ≠ v₂ ∧
        w₁ ∈ H.verts f ∧ w₂ ∈ H.verts f ∧ w₁ ≠ w₂ ∧
        v₁ ≠ w₁ ∧ v₁ ≠ w₂ ∧ v₂ ≠ w₁ ∧ v₂ ≠ w₂ ∧
        v₁ ∈ H.verts arm₁ ∧ w₁ ∈ H.verts arm₁ ∧
        v₂ ∈ H.verts arm₂ ∧ w₂ ∈ H.verts arm₂

/-- **`CFJM.Erasure` Export Contract**:
Simultaneous post-erasure partial colorings for all 4 coloring regimes in Sections 4–7. -/
structure ErasurePkg where
  /-- Regime 1 (Simple graph arbitrary edge lists, Section 4 + Section 5.1):
  produces `Φ₁`, blank menus `M` of size `q = ⌈σ D⌉`, and all deterministic Section 5.1 bounds
  (including the girth constant `g_E` for Corollary 1.1). -/
  graphList :
    ∀ E : ℝ, 0 < E →
      ∃ (α σ C_X r₀ b₀ : ℝ) (g_E D₀ : ℕ),
        1 < α ∧ 0 < σ ∧ σ < 1 ∧ 0 < C_X ∧
        r₀ = σ ^ 2 / (100000 * (1 + C_X)) ∧
        b₀ = σ ^ 2 / 256 ∧
        4 ≤ g_E ∧ 1 ≤ D₀ ∧
        ∀ (D : ℕ), D₀ ≤ D →
          Nat.ceil (α * (D : ℝ)) ≤ Nat.floor ((1 + E) * (D : ℝ)) ∧
          ∀ (n N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (L : G.edgeSet → Finset (Fin N)),
            G.maxDegree ≤ D →
            (∀ e : G.edgeSet, Nat.ceil (α * (D : ℝ)) ≤ (L e).card) →
            ∃ (Φ₁ : G.edgeSet → Option (Fin N)) (M : G.edgeSet → Finset (Fin N)),
              let q : ℕ := Nat.ceil (σ * (D : ℝ))
              (∀ e c, Φ₁ e = some c → c ∈ L e) ∧
              IsProperPartialGraphColoring G Φ₁ ∧
              -- Blank menus: size `q`, subset of `L e`, missing at both ends, no 1-blank cycle
              (∀ e : G.edgeSet, Φ₁ e = none →
                M e ⊆ L e ∧ (M e).card = q ∧
                (∀ c ∈ M e, IsColorMissingAtEnds G Φ₁ e c ∧ ¬ ClosesOneBlankCycle G Φ₁ e c)) ∧
              -- No all-old bichromatic cycle; surviving alternating paths have length `< logCutoff D`
              (∀ {w : Fin n} (p : G.Walk w w) (c₁ c₂ : Fin N), ¬ IsOldBichromaticCycle G Φ₁ p c₁ c₂) ∧
              (∀ {x y : Fin n} (p : G.Walk x y) (c₁ c₂ : Fin N),
                IsOldAltPath G Φ₁ p c₁ c₂ → p.length < logCutoff D) ∧
              -- Blank max degree `≤ r₀ D`
              (∀ v : Fin n, (graphBlankDeg G Φ₁ v : ℝ) ≤ r₀ * (D : ℝ)) ∧
              -- Mixed squares `S_e ≤ σ D / 64`
              (∀ e : G.edgeSet, Φ₁ e = none →
                ((graphMixedSquareColors G Φ₁ e).card : ℝ) ≤ σ * (D : ℝ) / 64) ∧
              -- Adjacent two-blank return paths `X_{xy}(2) ≤ C_X D` for pairs at distance `≤ 2`
              (∀ x y : Fin n, x ≠ y → (∃ u : Fin n, G.Adj u x ∧ G.Adj u y) →
                ((graphAltPathColorPairs G Φ₁ x y 2).card : ℝ) ≤ C_X * (D : ℝ)) ∧
              -- Disjoint two-blank nonsquare pairs `≤ 2 b₀ D^2`
              (∀ e : G.edgeSet, Φ₁ e = none →
                ((graphDisjointTwoBlankPairs G Φ₁ e).card : ℝ) ≤ 2 * b₀ * (D : ℝ) ^ 2)
  /-- Regime 2 (Simple graph acyclic total coloring, Section 6.1):
  given a proper vertex coloring `φ : Fin n → Fin (D + 1)`, produces partial edge coloring `Φ₁`
  compatible with `φ`, no old alternating or rigid cycle of length `≤ logCutoff D`, blank degree
  `≤ δ D`, and at most `4 δ D` mixed squares per blank edge. -/
  totalColoring :
    ∀ E : ℝ, 0 < E →
      let E₀ : ℝ := min E (1 / 2)
      let α : ℝ := 1 + E₀ / 4
      let C₂ : ℝ := 128 * 2 * 3 ^ 4
      let δ : ℝ := (E₀ / (16 * C₂)) ^ 2
      ∃ D₀ : ℕ, 1 ≤ D₀ ∧
        ∀ (D : ℕ), D₀ ≤ D →
          let Q : ℕ := Nat.ceil (α * (D : ℝ))
          D + 1 ≤ Q ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (φ : Fin n → Fin Q),
            G.maxDegree ≤ D →
            (∀ u v : Fin n, G.Adj u v → φ u ≠ φ v) →
            ∃ Φ₁ : G.edgeSet → Option (Fin Q),
              IsProperPartialGraphColoring G Φ₁ ∧
              (∀ (e : G.edgeSet) (v : Fin n) (c : Fin Q),
                v ∈ (e : Sym2 (Fin n)) → Φ₁ e = some c → c ≠ φ v) ∧
              (∀ {w : Fin n} (p : G.Walk w w) (c₁ c₂ : Fin Q),
                p.length ≤ logCutoff D → ¬ IsOldBichromaticCycle G Φ₁ p c₁ c₂) ∧
              (∀ {w : Fin n} (p : G.Walk w w),
                p.length ≤ logCutoff D → ¬ IsOldRigidCycle G φ Φ₁ p) ∧
              (∀ v : Fin n, (graphBlankDeg G Φ₁ v : ℝ) ≤ δ * (D : ℝ)) ∧
              (∀ e : G.edgeSet, Φ₁ e = none →
                ((graphMixedSquareColors G Φ₁ e).card : ℝ) ≤ 4 * δ * (D : ℝ))
  /-- Regime 3 (Bounded-codegree `r`-uniform hypergraphs, Section 7.2):
  produces partial edge coloring `Φ₁` with no all-old bichromatic Berge cycle of length `≥ 4`,
  blank degree `≤ δ D`, and at most `K_sq δ D` mixed-square opposite blank edges per blank root. -/
  bergeCommon :
    ∀ (r m₀ : ℕ) (E : ℝ), 2 ≤ r → 1 ≤ m₀ → 0 < E →
      let E₀ : ℝ := min E (1 / 2)
      let α : ℝ := ((r : ℝ) - 1) + E₀ / 4
      let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
      let K_sq : ℝ := (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)
      let δ : ℝ := (E₀ / (16 * C_r)) ^ 2
      ∃ D₀ : ℕ, 1 ≤ D₀ ∧
        ∀ (D : ℕ), D₀ ≤ D →
          let Q : ℕ := Nat.ceil (α * (D : ℝ))
          ∀ (n m : ℕ) (H : UniformHypergraph (Fin n) (Fin m) r),
            H.MaxDegLe D → H.MaxCodegLe m₀ →
            ∃ Φ₁ : Fin m → Option (Fin Q),
              IsBergeAcyclicPartialEdgeColoring H Φ₁ ∧
              (∀ v : Fin n,
                ((Finset.univ.filter (fun e : Fin m => v ∈ H.verts e ∧ Φ₁ e = none)).card : ℝ) ≤
                  δ * (D : ℝ)) ∧
              (∀ e : Fin m, Φ₁ e = none →
                ((hyperMixedSquareOpposites H Φ₁ e).card : ℝ) ≤ K_sq * δ * (D : ℝ))
  /-- Regime 4 (Exact list threshold `(r - 1) D`, Section 7.3):
  directly yields the `Fin`-indexed statement of Theorem 5(b). -/
  partialList : Theorem5bPartialListFinStmt

/-! ## Section 7: Coloring Applications Contract (`ColoringAppsPkg`) -/

/-- **`CFJM.ColoringApps` Export Contract**:
Sections 5, 6, and 7: Theorems 2, 3, 4(a), 4(b), 5(b), Corollary 1.1, and Partial Latin Arrays. -/
structure ColoringAppsPkg where
  theorem2_list : Theorem2ListAcyclicFinStmt
  corollary1_cutoff_girth : Corollary1CutoffGirthStmt.{u, v}
  theorem3_total : Theorem3TotalAcyclicFinStmt
  theorem4a_berge_lower : Theorem4aBergeLowerStmt.{u, v}
  theorem4b_berge_upper : Theorem4bBergeUpperFinStmt
  theorem5b_partial_list : Theorem5bPartialListFinStmt
  theorem5b_partial_latin : Theorem5bPartialLatinArrayStmt.{w}

/-! ## Section 8: Designs & Barriers Contract (`DesignsAndBarriersPkg`) -/

/-- **`CFJM.DesignsAndBarriers` Export Contract**:
Sections 9 and 10: Theorem 5(a) (Complete & Partite high-girth design laws), Corollary 9.1
(rooted logarithmic configurations), and all three DP correspondence barriers (Propositions 6–8). -/
structure DesignsAndBarriersPkg where
  theorem5a_designs : Theorem5aDesignStmt
  corollary8_log_conf : Corollary8LogConfStmt.{u, v}
  prop6_cover : Section10PropCoverStmt
  prop7_star : Section10PropStarStmt
  prop8_tree : Section10PropTreeStmt

end CFJM.Contracts
