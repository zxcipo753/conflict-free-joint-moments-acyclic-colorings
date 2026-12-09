import CFJM.Legality.Asymptotics

/-!
# Theorem 1(b): Prefix Legality at Every Blank Round (Section 3.3)

Formalizes the raw-mark certificate proof of Theorem 1(b):
- Obstruction family `obstructions H v x` (outside resource-sharing singletons and conflict petals).
- Deterministic sufficiency: unblocked candidates in the raw marks `tapeSample && tapeRaw.isSome`
  are individually legal at every prefix round `i ≤ cal.R` at which job `v` is vacant.
- Harris lower bound `piLeg cal ≤ Pr(x unblocked)`.
- Load extension bound Eq. `(3.3)` and inductive ordered-witness tail on `bitLoad H v y z > B₁`.
- Capped certificate variable `maxBlockedCert H v B₁` and binary Talagrand concentration
  via `CFJM.ProbTools.talagrand_cert_tail`.
-/

namespace CFJM.Legality

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section SumHelpers

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add_right ih _)

end SumHelpers

section PartBDefs

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Outside resource-sharing singleton obstructions `{y}` for candidate `x` at job `v`. -/
noncomputable def resObstructions (H : MatchingHostSpec Res Assign) (v : Res) (x : Assign) :
    Finset (Finset Assign) :=
  by
    classical
    exact ((Finset.univ : Finset Assign).filter
      (fun y => v ∉ H.res y ∧ ¬ Disjoint (H.res x) (H.res y))).image
      (fun y => ({y} : Finset Assign))

/-- Conflict-petal obstructions `C.erase x` for candidate `x`. -/
noncomputable def confObstructions (H : MatchingHostSpec Res Assign) (x : Assign) :
    Finset (Finset Assign) :=
  by
    classical
    exact (H.conflicts.filter (fun C => x ∈ C)).image (fun C => C.erase x)

/-- Full raw-mark obstruction family for candidate `x` at job `v`. -/
noncomputable def obstructions (H : MatchingHostSpec Res Assign) (v : Res) (x : Assign) :
    Finset (Finset Assign) :=
  resObstructions H v x ∪ confObstructions H x

/-- All outside assignments appearing in some obstruction of some candidate at job `v`. -/
noncomputable def visibleBits (H : MatchingHostSpec Res Assign) (v : Res) : Finset Assign :=
  (H.assignsAt v).biUnion (fun x => (obstructions H v x).biUnion id)

/-- Candidate `x` is unblocked under raw-mark vector `z`. -/
def IsUnblocked (H : MatchingHostSpec Res Assign) (v : Res) (x : Assign)
    (z : Assign → Bool) : Prop :=
  ∀ O ∈ obstructions H v x, ¬ ∀ u ∈ O, z u = true

/-- Candidates at job `v` that are blocked by at least one fully marked obstruction under `z`. -/
noncomputable def blockedCands (H : MatchingHostSpec Res Assign) (v : Res)
    (z : Assign → Bool) : Finset Assign :=
  by
    classical
    exact (H.assignsAt v).filter (fun x => ¬ IsUnblocked H v x z)

/-- Candidate `x` has a witness obstruction through outside bit `y` whose other bits are marked. -/
def HasWitnessThrough (H : MatchingHostSpec Res Assign) (v : Res) (y : Assign)
    (z : Assign → Bool) (x : Assign) : Prop :=
  ∃ O ∈ obstructions H v x, y ∈ O ∧ ∀ u ∈ O.erase y, z u = true

/-- Load of bit `y` at job `v` under mark configuration `z` (ignoring `z y`). -/
noncomputable def bitLoad (H : MatchingHostSpec Res Assign) (v : Res) (y : Assign)
    (z : Assign → Bool) : ℕ :=
  by
    classical
    exact ((H.assignsAt v).filter (fun x => HasWitnessThrough H v y z x)).card

/-- A `B₁`-capped blocking certificate at job `v` under mark configuration `z`:
a set of `(candidate, obstruction)` pairs with distinct candidates, fully marked obstructions,
and each bit used at most `B₁` times. -/
def IsValidCert (H : MatchingHostSpec Res Assign) (v : Res) (B₁ : ℕ)
    (z : Assign → Bool) (C : Finset (Assign × Finset Assign)) : Prop :=
  (∀ p ∈ C, p.1 ∈ H.assignsAt v ∧ p.2 ∈ obstructions H v p.1) ∧
  (∀ p ∈ C, ∀ u ∈ p.2, z u = true) ∧
  (∀ p₁ ∈ C, ∀ p₂ ∈ C, p₁.1 = p₂.1 → p₁ = p₂) ∧
  (∀ y : Assign, (C.filter (fun p => y ∈ p.2)).card ≤ B₁)

/-- Maximum cardinality of a `B₁`-capped blocking certificate at job `v` under `z`. -/
noncomputable def maxBlockedCert (H : MatchingHostSpec Res Assign) (v : Res) (B₁ : ℕ)
    (z : Assign → Bool) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun C : Finset (Assign × Finset Assign) =>
      IsValidCert H v B₁ z C)).sup Finset.card

/-- Valid ordered load-witness list of length `k` through bit `y` at job `v`. -/
def IsLoadWitness (H : MatchingHostSpec Res Assign) (v : Res) (y : Assign)
    {k : ℕ} (W : Fin k → Assign × Finset Assign) : Prop :=
  Function.Injective (fun i => (W i).1) ∧
  ∀ i : Fin k, (W i).1 ∈ H.assignsAt v ∧ (W i).2 ∈ obstructions H v (W i).1 ∧ y ∈ (W i).2

/-- Finset of all valid length-`k` load-witness lists through bit `y` at job `v`. -/
noncomputable def loadWitnessSet (H : MatchingHostSpec Res Assign) (v : Res) (y : Assign)
    (k : ℕ) : Finset (Fin k → Assign × Finset Assign) :=
  by
    classical
    exact Finset.univ.filter (IsLoadWitness H v y (k := k))

/-- Union of all required marked bits (excluding `y`) in a load-witness list `W`. -/
def witnessReqBits {k : ℕ} (y : Assign) (W : Fin k → Assign × Finset Assign) : Finset Assign :=
  Finset.univ.biUnion (fun i => (W i).2.erase y)

/-- Harris lower bound `π_leg` on the probability that a candidate is unblocked. -/
noncomputable def piLeg (cal : MetaCalendar) : ℝ :=
  Real.exp (- 2 * ((cal.hp.s : ℝ) * (cal.K : ℝ) +
    cal.hp.Γ * ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, (cal.K : ℝ) ^ (j - 1)))

/-- Density constant `σ_leg(c) = c * π_leg / 4`. -/
noncomputable def sigmaLeg (cal : MetaCalendar) (c : ℝ) : ℝ :=
  c * piLeg cal / 4

/-- Stretched-exponential exponent `κ_leg` for Theorem 1(b). -/
noncomputable def kappaLeg (cal : MetaCalendar) : ℝ :=
  min (cal.hp.β / (20 * (cal.hp.ℓ : ℝ) + 20)) (cal.hp.β / 4)

lemma piLeg_pos (cal : MetaCalendar) : 0 < piLeg cal := Real.exp_pos _

lemma piLeg_le_one (cal : MetaCalendar) : piLeg cal ≤ 1 := by
  dsimp [piLeg]
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, (cal.K : ℝ) ^ (j - 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hΓ : 0 ≤ cal.hp.Γ := by linarith [cal.hp.hΓ]
  nlinarith [Nat.cast_nonneg (α := ℝ) cal.hp.s, Nat.cast_nonneg (α := ℝ) cal.K]

lemma sigmaLeg_pos (cal : MetaCalendar) {c : ℝ} (hc : 0 < c) : 0 < sigmaLeg cal c := by
  dsimp [sigmaLeg]
  exact div_pos (mul_pos hc (piLeg_pos cal)) (by norm_num)

lemma kappaLeg_pos (cal : MetaCalendar) : 0 < kappaLeg cal := by
  dsimp [kappaLeg]
  refine lt_min ?_ (by linarith [cal.hp.hβ0])
  exact div_pos cal.hp.hβ0 (by positivity)

end PartBDefs

section BasicProps

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

lemma mem_resObstructions {H : MatchingHostSpec Res Assign} {v : Res} {x : Assign}
    {O : Finset Assign} :
    O ∈ resObstructions H v x ↔
      ∃ y : Assign, v ∉ H.res y ∧ ¬ Disjoint (H.res x) (H.res y) ∧ ({y} : Finset Assign) = O := by
  classical
  simp [resObstructions, and_assoc]

lemma mem_confObstructions {H : MatchingHostSpec Res Assign} {x : Assign}
    {O : Finset Assign} :
    O ∈ confObstructions H x ↔ ∃ C ∈ H.conflicts, x ∈ C ∧ C.erase x = O := by
  classical
  simp [confObstructions, and_assoc]

lemma mem_obstructions {H : MatchingHostSpec Res Assign} {v : Res} {x : Assign}
    {O : Finset Assign} :
    O ∈ obstructions H v x ↔ O ∈ resObstructions H v x ∨ O ∈ confObstructions H x :=
  Finset.mem_union

lemma obstruction_card_bounds {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) {v : Res} {x : Assign} {O : Finset Assign}
    (hO : O ∈ obstructions H v x) :
    1 ≤ O.card ∧ O.card ≤ hp.ℓ - 1 := by
  rcases mem_obstructions.1 hO with hres | hconf
  · rcases mem_resObstructions.1 hres with ⟨y, _, _, rfl⟩
    have hℓ := hp.hℓ
    simp
    omega
  · rcases mem_confObstructions.1 hconf with ⟨C, hC, hxC, rfl⟩
    have hCspec := hHyp.C1_matching C hC
    rw [Finset.card_erase_of_mem hxC]
    omega

lemma obstruction_not_mem_res {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) {v : Res} {x : Assign}
    (hx : x ∈ H.assignsAt v) {O : Finset Assign} (hO : O ∈ obstructions H v x)
    {y : Assign} (hy : y ∈ O) :
    v ∉ H.res y := by
  have hvx : v ∈ H.res x := (Finset.mem_filter.1 hx).2
  rcases mem_obstructions.1 hO with hres | hconf
  · rcases mem_resObstructions.1 hres with ⟨u, hvu, _, rfl⟩
    rw [Finset.mem_singleton.1 hy]
    exact hvu
  · rcases mem_confObstructions.1 hconf with ⟨C, hC, hxC, rfl⟩
    rcases Finset.mem_erase.1 hy with ⟨hyx, hyC⟩
    have hdisj : Disjoint (H.res x) (H.res y) :=
      (hHyp.C1_matching C hC).1 x hxC y hyC hyx.symm
    exact Finset.disjoint_left.1 hdisj hvx

/-- Deterministic sufficiency: any unblocked candidate `x ∈ H.assignsAt v` under a mark vector
`z` dominating `M` is individually legal wrt `M` whenever `M` is conflict-free and `v ∈ H.vac M`. -/
lemma isIndivLegal_of_isUnblocked {H : MatchingHostSpec Res Assign}
    {v : Res} {x : Assign} {M : Finset Assign} {z : Assign → Bool}
    (hCF : H.IsConflictFree M) (hvac : v ∈ H.vac M)
    (hmark : ∀ y ∈ M, z y = true) (hunb : IsUnblocked H v x z) :
    H.IsIndivLegal M x := by
  have hvac' : ∀ y ∈ M, v ∉ H.res y := (Finset.mem_filter.1 hvac).2
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | haM <;> rcases Finset.mem_insert.1 hb with rfl | hbM
    · exact absurd rfl hab
    · by_contra hndisj
      have hO : ({b} : Finset Assign) ∈ obstructions H v a :=
        mem_obstructions.2 (Or.inl (mem_resObstructions.2 ⟨b, hvac' b hbM, hndisj, rfl⟩))
      exact hunb {b} hO fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hmark b hbM
    · by_contra hndisj
      have hndisj' : ¬ Disjoint (H.res b) (H.res a) := fun h => hndisj h.symm
      have hO : ({a} : Finset Assign) ∈ obstructions H v b :=
        mem_obstructions.2 (Or.inl (mem_resObstructions.2 ⟨a, hvac' a haM, hndisj', rfl⟩))
      exact hunb {a} hO fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hmark a haM
    · exact hCF.1 a haM b hbM hab
  · intro C hC hCsub
    by_cases hxC : x ∈ C
    · have hO : C.erase x ∈ obstructions H v x :=
        mem_obstructions.2 (Or.inr (mem_confObstructions.2 ⟨C, hC, hxC, rfl⟩))
      apply hunb (C.erase x) hO
      intro u hu
      rcases Finset.mem_erase.1 hu with ⟨hux, huC⟩
      have huM : u ∈ M := by
        rcases Finset.mem_insert.1 (hCsub huC) with rfl | huM
        · exact absurd rfl hux
        · exact huM
      exact hmark u huM
    · apply hCF.2 C hC
      intro u huC
      rcases Finset.mem_insert.1 (hCsub huC) with rfl | huM
      · exact absurd huC hxC
      · exact huM

lemma resDeg_le_Q {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) (w : Res) :
    H.resDeg w ≤ Q := by
  by_cases hw : w ∈ H.targets
  · exact (hHyp.H1_target_deg w hw).2
  · exact (hHyp.H1_other_deg w hw).trans hHyp.H1_Q_ge

lemma card_resObstructions_le {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) (v : Res) (x : Assign) :
    (resObstructions H v x).card ≤ hp.s * Q := by
  classical
  have h1 : (resObstructions H v x).card ≤
      ((Finset.univ : Finset Assign).filter (fun y => ¬ Disjoint (H.res x) (H.res y))).card := by
    refine (Finset.card_image_le).trans (Finset.card_le_card ?_)
    intro y hy
    rcases Finset.mem_filter.1 hy with ⟨_, _, hnd⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ y, hnd⟩
  have hsub :
      (Finset.univ : Finset Assign).filter (fun y => ¬ Disjoint (H.res x) (H.res y)) ⊆
        (H.res x).biUnion (fun w => H.assignsAt w) := by
    intro y hy
    have hnd : ¬ Disjoint (H.res x) (H.res y) := (Finset.mem_filter.1 hy).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨w, hwx, hwy⟩
    exact Finset.mem_biUnion.2 ⟨w, hwx, Finset.mem_filter.2 ⟨Finset.mem_univ y, hwy⟩⟩
  calc
    (resObstructions H v x).card
        ≤ ((H.res x).biUnion (fun w => H.assignsAt w)).card := h1.trans (Finset.card_le_card hsub)
    _ ≤ ∑ w ∈ H.res x, (H.assignsAt w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ H.res x, Q := Finset.sum_le_sum fun w _ => resDeg_le_Q hHyp w
    _ = (H.res x).card * Q := by simp
    _ ≤ hp.s * Q := Nat.mul_le_mul_right Q (hHyp.H1_size x).2

lemma card_visibleBits_le {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hD : 1 ≤ D) (hHyp : H.SatisfiesHypotheses hp D Q) {v : Res} (hv : v ∈ H.targets) :
    ((visibleBits H v).card : ℝ) ≤
      (hp.C₀ * ((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ)) * (D : ℝ) ^ (hp.ℓ + 1) := by
  classical
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hQ_le : (Q : ℝ) ≤ hp.C₀ * (D : ℝ) := hHyp.H1_Q_le
  have hcard_x : ∀ x : Assign,
      (((obstructions H v x).biUnion id).card : ℝ) ≤
        ((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ := by
    intro x
    have hsub_u : (obstructions H v x).biUnion id ⊆
        (resObstructions H v x).biUnion id ∪ (confObstructions H x).biUnion id := by
      intro y hy
      rcases Finset.mem_biUnion.1 hy with ⟨O, hO, hyO⟩
      rcases mem_obstructions.1 hO with hres | hconf
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨O, hres, hyO⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨O, hconf, hyO⟩)
    have hres_card : (((resObstructions H v x).biUnion id).card : ℝ) ≤ (hp.s : ℝ) * (Q : ℝ) := by
      have hle : ((resObstructions H v x).biUnion id).card ≤ (resObstructions H v x).card := by
        calc
          ((resObstructions H v x).biUnion id).card
              ≤ ∑ O ∈ resObstructions H v x, O.card := Finset.card_biUnion_le
          _ = ∑ _O ∈ resObstructions H v x, 1 := by
              refine Finset.sum_congr rfl fun O hO => ?_
              rcases mem_resObstructions.1 hO with ⟨y, _, _, rfl⟩
              simp
          _ = (resObstructions H v x).card := by simp
      have hle2 : ((resObstructions H v x).biUnion id).card ≤ hp.s * Q :=
        hle.trans (card_resObstructions_le hHyp v x)
      exact_mod_cast hle2
    have hconf_card :
        (((confObstructions H x).biUnion id).card : ℝ) ≤
          (hp.ℓ : ℝ) ^ 2 * hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) := by
      have hbi : ((confObstructions H x).biUnion id).card ≤
          (Finset.Icc 2 hp.ℓ).sum (fun j => H.pinDeg j {x} * hp.ℓ) := by
        calc
          ((confObstructions H x).biUnion id).card
              ≤ ∑ O ∈ confObstructions H x, O.card := Finset.card_biUnion_le
          _ ≤ ∑ _O ∈ confObstructions H x, hp.ℓ := by
              refine Finset.sum_le_sum fun O hO => ?_
              rcases mem_confObstructions.1 hO with ⟨C, hC, _, rfl⟩
              exact (Finset.card_erase_le).trans (hHyp.C1_matching C hC).2.2
          _ = (confObstructions H x).card * hp.ℓ := by simp
          _ ≤ (H.conflicts.filter (fun C => x ∈ C)).card * hp.ℓ :=
              Nat.mul_le_mul_right hp.ℓ Finset.card_image_le
          _ ≤ (∑ j ∈ Finset.Icc 2 hp.ℓ, H.pinDeg j {x}) * hp.ℓ := by
              refine Nat.mul_le_mul_right hp.ℓ ?_
              have hpart :
                  H.conflicts.filter (fun C => x ∈ C) ⊆
                    (Finset.Icc 2 hp.ℓ).biUnion
                      (fun j => (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C)) := by
                intro C hC
                rcases Finset.mem_filter.1 hC with ⟨hCm, hxC⟩
                have hsz := (hHyp.C1_matching C hCm).2
                exact Finset.mem_biUnion.2 ⟨C.card, Finset.mem_Icc.2 hsz,
                  Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hCm, rfl⟩,
                    Finset.singleton_subset_iff.2 hxC⟩⟩
              exact (Finset.card_le_card hpart).trans Finset.card_biUnion_le
          _ = ∑ j ∈ Finset.Icc 2 hp.ℓ, H.pinDeg j {x} * hp.ℓ := Finset.sum_mul _ _ _
      have hbi_r :
          (((confObstructions H x).biUnion id).card : ℝ) ≤
            ∑ j ∈ Finset.Icc 2 hp.ℓ, (H.pinDeg j {x} : ℝ) * (hp.ℓ : ℝ) := by
        exact_mod_cast hbi
      have hterm : ∀ j ∈ Finset.Icc 2 hp.ℓ,
          (H.pinDeg j {x} : ℝ) * (hp.ℓ : ℝ) ≤ hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) * (hp.ℓ : ℝ) := by
        intro j hj
        rcases Finset.mem_Icc.1 hj with ⟨hj2, hjl⟩
        have hpin := hHyp.C2_one_pin j hj2 hjl x
        have hpow : (D : ℝ) ^ (j - 1) ≤ (D : ℝ) ^ (hp.ℓ - 1) :=
          pow_le_pow_right₀ hD_ge1 (Nat.sub_le_sub_right hjl 1)
        have hΓ0 : 0 ≤ hp.Γ := by linarith [hp.hΓ]
        exact mul_le_mul_of_nonneg_right
          (hpin.trans (mul_le_mul_of_nonneg_left hpow hΓ0)) (Nat.cast_nonneg _)
      have hIcc_card : ((Finset.Icc 2 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast (by have := hp.hℓ; omega : hp.ℓ + 1 - 2 ≤ hp.ℓ)
      calc
        (((confObstructions H x).biUnion id).card : ℝ)
            ≤ ∑ j ∈ Finset.Icc 2 hp.ℓ, (H.pinDeg j {x} : ℝ) * (hp.ℓ : ℝ) := hbi_r
        _ ≤ ∑ _j ∈ Finset.Icc 2 hp.ℓ, hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) * (hp.ℓ : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc 2 hp.ℓ).card : ℝ) * (hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) * (hp.ℓ : ℝ)) := by
            simp
        _ ≤ (hp.ℓ : ℝ) * (hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) * (hp.ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hIcc_card (by have := hp.hΓ; positivity)
        _ = (hp.ℓ : ℝ) ^ 2 * hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) := by ring
    have hD_le_pow : (D : ℝ) ≤ (D : ℝ) ^ hp.ℓ := by
      simpa using pow_le_pow_right₀ hD_ge1 (by have := hp.hℓ; omega : 1 ≤ hp.ℓ)
    have hDm1_le : (D : ℝ) ^ (hp.ℓ - 1) ≤ (D : ℝ) ^ hp.ℓ :=
      pow_le_pow_right₀ hD_ge1 (Nat.sub_le hp.ℓ 1)
    have hu : ((obstructions H v x).biUnion id).card ≤
        ((resObstructions H v x).biUnion id).card + ((confObstructions H x).biUnion id).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hu_r : (((obstructions H v x).biUnion id).card : ℝ) ≤
        (((resObstructions H v x).biUnion id).card : ℝ) +
        (((confObstructions H x).biUnion id).card : ℝ) := by
      exact_mod_cast hu
    have hsC0 : 0 ≤ (hp.s : ℝ) * hp.C₀ := by have := hp.hC₀; positivity
    have hl2G : 0 ≤ (hp.ℓ : ℝ) ^ 2 * hp.Γ := by have := hp.hΓ; positivity
    calc
      (((obstructions H v x).biUnion id).card : ℝ)
          ≤ (hp.s : ℝ) * (Q : ℝ) + (hp.ℓ : ℝ) ^ 2 * hp.Γ * (D : ℝ) ^ (hp.ℓ - 1) := by
            linarith
      _ ≤ (hp.s : ℝ) * (hp.C₀ * (D : ℝ)) + (hp.ℓ : ℝ) ^ 2 * hp.Γ * (D : ℝ) ^ hp.ℓ := by
            gcongr
      _ = ((hp.s : ℝ) * hp.C₀) * (D : ℝ) + ((hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ := by ring
      _ ≤ ((hp.s : ℝ) * hp.C₀) * (D : ℝ) ^ hp.ℓ + ((hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ := by
            gcongr
      _ = ((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ := by ring
  have htot : ((visibleBits H v).card : ℝ) ≤
      ∑ x ∈ H.assignsAt v, (((obstructions H v x).biUnion id).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := H.assignsAt v)
      (t := fun x => (obstructions H v x).biUnion id))
  have hvQ : ((H.assignsAt v).card : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (hHyp.H1_target_deg v hv).2
  have hconst_nn : 0 ≤ (hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ := by
    have := hp.hC₀; have := hp.hΓ; positivity
  calc
    ((visibleBits H v).card : ℝ)
        ≤ ∑ _x ∈ H.assignsAt v,
            ((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ :=
          htot.trans (Finset.sum_le_sum fun x _ => hcard_x x)
    _ = ((H.assignsAt v).card : ℝ) *
          (((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ) := by simp
    _ ≤ (hp.C₀ * (D : ℝ)) *
          (((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ) * (D : ℝ) ^ hp.ℓ) := by
          exact mul_le_mul_of_nonneg_right (hvQ.trans hQ_le) (by positivity)
    _ = (hp.C₀ * ((hp.s : ℝ) * hp.C₀ + (hp.ℓ : ℝ) ^ 2 * hp.Γ)) * (D : ℝ) ^ (hp.ℓ + 1) := by
          rw [pow_succ]; ring

end BasicProps

section HarrisBound

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Harris lower bound: every candidate `x` at job `v` is unblocked under i.i.d. Bernoulli(`K / Q`)
marks with probability at least `piLeg cal` once `2 * cal.K ≤ D`. -/
theorem probOf_isUnblocked_ge_piLeg (cal : MetaCalendar) {D Q : ℕ}
    (hD : 2 * cal.K ≤ D) (hKd : cal.K ≤ cal.d D)
    (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (v : Res) (x : Assign) :
    piLeg cal ≤
      (constBernoulliProd ((cal.K : ℝ) / (Q : ℝ))
        (cal.K_div_Q_nonneg Q)
        (cal.K_div_Q_le_one (le_trans (by have := cal.K_pos; omega) hD) hHyp.H1_Q_ge hKd)).probOf
        {z | IsUnblocked H v x z} := by
  classical
  have hD1 : 1 ≤ D := le_trans (by have := cal.K_pos; omega) hD
  set q₀ : ℝ := (cal.K : ℝ) / (Q : ℝ)
  have hq0 : 0 ≤ q₀ := cal.K_div_Q_nonneg Q
  have hq1 : q₀ ≤ 1 := cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hHyp.H1_Q_ge)
  have hq_half : q₀ ≤ 1 / 2 := by
    dsimp [q₀]
    rw [div_le_iff₀ hQ_pos]
    have h2K : (2 : ℝ) * (cal.K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hDQ : (D : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hHyp.H1_Q_ge
    linarith
  let d : Assign → FinDist Bool := fun _ => FinDist.bernoulli q₀ hq0 hq1
  have hEq : {z : Assign → Bool | IsUnblocked H v x z} =
      ⋂ O ∈ obstructions H v x, {z : Assign → Bool | ¬ ∀ u ∈ O, z u = true} := by
    ext z
    simp [IsUnblocked]
  rw [show constBernoulliProd q₀ hq0 hq1 = prodDist d from rfl, hEq]
  have hharris :
      ∏ O ∈ obstructions H v x, (prodDist d).probOf {z | ¬ ∀ u ∈ O, z u = true} ≤
        (prodDist d).probOf (⋂ O ∈ obstructions H v x, {z | ¬ ∀ u ∈ O, z u = true}) :=
    harris_decreasing_biInter d (obstructions H v x)
      (fun O => {z | ¬ ∀ u ∈ O, z u = true})
      (fun O _ => isDecreasing_not_all_true O)
  have hprod_eq :
      ∏ O ∈ obstructions H v x, (prodDist d).probOf {z | ¬ ∀ u ∈ O, z u = true} =
        ∏ O ∈ obstructions H v x, (1 - q₀ ^ O.card) := by
    refine Finset.prod_congr rfl fun O _ => ?_
    rw [prodDist_probOf_not_all_true d O]
    simp [d]
  have ha0 : ∀ O ∈ obstructions H v x, 0 ≤ q₀ ^ O.card := fun _ _ => pow_nonneg hq0 _
  have ha1 : ∀ O ∈ obstructions H v x, q₀ ^ O.card ≤ 1 / 2 := by
    intro O hO
    have h1 : 1 ≤ O.card := (obstruction_card_bounds hHyp hO).1
    calc
      q₀ ^ O.card ≤ q₀ ^ 1 := pow_le_pow_of_le_one hq0 hq1 h1
      _ = q₀ := pow_one q₀
      _ ≤ 1 / 2 := hq_half
  have hexp_le :
      Real.exp (- 2 * ∑ O ∈ obstructions H v x, q₀ ^ O.card) ≤
        ∏ O ∈ obstructions H v x, (1 - q₀ ^ O.card) :=
    exp_neg_two_mul_sum_le_prod_one_sub (obstructions H v x) ha0 ha1
  have hsum_le :
      ∑ O ∈ obstructions H v x, q₀ ^ O.card ≤
        (cal.hp.s : ℝ) * (cal.K : ℝ) +
          cal.hp.Γ * ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, (cal.K : ℝ) ^ (j - 1) := by
    have hunion :
        ∑ O ∈ obstructions H v x, q₀ ^ O.card ≤
          (∑ O ∈ resObstructions H v x, q₀ ^ O.card) +
          (∑ O ∈ confObstructions H x, q₀ ^ O.card) := by
      dsimp [obstructions]
      exact sum_union_le_of_nonneg (fun O => pow_nonneg hq0 O.card)
    have hres_sum : ∑ O ∈ resObstructions H v x, q₀ ^ O.card ≤ (cal.hp.s : ℝ) * (cal.K : ℝ) := by
      have hconst : ∑ O ∈ resObstructions H v x, q₀ ^ O.card =
          ((resObstructions H v x).card : ℝ) * q₀ := by
        calc
          ∑ O ∈ resObstructions H v x, q₀ ^ O.card = ∑ _O ∈ resObstructions H v x, q₀ := by
            refine Finset.sum_congr rfl fun O hO => ?_
            rcases mem_resObstructions.1 hO with ⟨y, _, _, rfl⟩
            simp
          _ = ((resObstructions H v x).card : ℝ) * q₀ := by simp
      rw [hconst]
      have hcard_r : ((resObstructions H v x).card : ℝ) ≤ (cal.hp.s : ℝ) * (Q : ℝ) := by
        exact_mod_cast card_resObstructions_le hHyp v x
      calc
        ((resObstructions H v x).card : ℝ) * q₀ ≤ ((cal.hp.s : ℝ) * (Q : ℝ)) * q₀ :=
          mul_le_mul_of_nonneg_right hcard_r hq0
        _ = (cal.hp.s : ℝ) * (cal.K : ℝ) := by dsimp [q₀]; field_simp [hQ_pos.ne']
    have hconf_sum :
        ∑ O ∈ confObstructions H x, q₀ ^ O.card ≤
          cal.hp.Γ * ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, (cal.K : ℝ) ^ (j - 1) := by
      have hinj : Set.InjOn (fun C : Finset Assign => C.erase x)
          (H.conflicts.filter (fun C => x ∈ C)) := by
        intro C₁ hC₁ C₂ hC₂ heq
        dsimp only at heq
        have hx₁ : x ∈ C₁ := (Finset.mem_filter.1 hC₁).2
        have hx₂ : x ∈ C₂ := (Finset.mem_filter.1 hC₂).2
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
      have hrew :
          ∑ O ∈ confObstructions H x, q₀ ^ O.card =
            ∑ C ∈ H.conflicts.filter (fun C => x ∈ C), q₀ ^ (C.erase x).card := by
        dsimp [confObstructions]
        exact Finset.sum_image hinj
      rw [hrew]
      have hpart :
          H.conflicts.filter (fun C => x ∈ C) ⊆
            (Finset.Icc 2 cal.hp.ℓ).biUnion
              (fun j => (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C)) := by
        intro C hC
        rcases Finset.mem_filter.1 hC with ⟨hCm, hxC⟩
        have hsz := (hHyp.C1_matching C hCm).2
        exact Finset.mem_biUnion.2 ⟨C.card, Finset.mem_Icc.2 hsz,
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hCm, rfl⟩,
            Finset.singleton_subset_iff.2 hxC⟩⟩
      have hsum1 :
          ∑ C ∈ H.conflicts.filter (fun C => x ∈ C), q₀ ^ (C.erase x).card ≤
            ∑ j ∈ Finset.Icc 2 cal.hp.ℓ,
              ∑ C ∈ (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C),
                q₀ ^ (C.erase x).card := by
        exact (Finset.sum_le_sum_of_subset_of_nonneg hpart
          (fun _ _ _ => pow_nonneg hq0 _)).trans
          (sum_biUnion_le_of_nonneg (fun _ => pow_nonneg hq0 _))
      have hsum2 : ∀ j ∈ Finset.Icc 2 cal.hp.ℓ,
          ∑ C ∈ (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C),
              q₀ ^ (C.erase x).card ≤ cal.hp.Γ * (cal.K : ℝ) ^ (j - 1) := by
        intro j hj
        rcases Finset.mem_Icc.1 hj with ⟨hj2, hjl⟩
        have hinner :
            ∑ C ∈ (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C),
                q₀ ^ (C.erase x).card = (H.pinDeg j {x} : ℝ) * q₀ ^ (j - 1) := by
          calc
            ∑ C ∈ (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C),
                q₀ ^ (C.erase x).card =
              ∑ _C ∈ (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C),
                q₀ ^ (j - 1) := by
              refine Finset.sum_congr rfl fun C hC => ?_
              rcases Finset.mem_filter.1 hC with ⟨hCj, hxC⟩
              have hcardC : C.card = j := (Finset.mem_filter.1 hCj).2
              have hxm : x ∈ C := Finset.singleton_subset_iff.1 hxC
              rw [Finset.card_erase_of_mem hxm, hcardC]
            _ = (H.pinDeg j {x} : ℝ) * q₀ ^ (j - 1) := by
              simp [MatchingHostSpec.pinDeg]
        rw [hinner]
        have hpin := hHyp.C2_one_pin j hj2 hjl x
        have hq_le_KD : q₀ ≤ (cal.K : ℝ) / (D : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD_pos (by exact_mod_cast hHyp.H1_Q_ge)
        calc
          (H.pinDeg j {x} : ℝ) * q₀ ^ (j - 1)
              ≤ (cal.hp.Γ * (D : ℝ) ^ (j - 1)) * ((cal.K : ℝ) / (D : ℝ)) ^ (j - 1) :=
            mul_le_mul hpin (pow_le_pow_left₀ hq0 hq_le_KD (j - 1))
              (pow_nonneg hq0 _) (by have := cal.hp.hΓ; positivity)
          _ = cal.hp.Γ * (cal.K : ℝ) ^ (j - 1) := by
            rw [div_pow]
            field_simp [hD_pos.ne']
      calc
        ∑ C ∈ H.conflicts.filter (fun C => x ∈ C), q₀ ^ (C.erase x).card
            ≤ ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, cal.hp.Γ * (cal.K : ℝ) ^ (j - 1) :=
          hsum1.trans (Finset.sum_le_sum hsum2)
        _ = cal.hp.Γ * ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, (cal.K : ℝ) ^ (j - 1) :=
          (Finset.mul_sum _ _ _).symm
    linarith
  calc
    piLeg cal ≤ Real.exp (- 2 * ∑ O ∈ obstructions H v x, q₀ ^ O.card) := by
      dsimp [piLeg]
      exact Real.exp_le_exp.2 (by linarith)
    _ ≤ ∏ O ∈ obstructions H v x, (1 - q₀ ^ O.card) := hexp_le
    _ = ∏ O ∈ obstructions H v x, (prodDist d).probOf {z | ¬ ∀ u ∈ O, z u = true} := hprod_eq.symm
    _ ≤ (prodDist d).probOf (⋂ O ∈ obstructions H v x, {z | ¬ ∀ u ∈ O, z u = true}) := hharris

end HarrisBound

section LoadBound

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

private lemma choose_le_pow_nat (n b : ℕ) : n.choose b ≤ n ^ b := by
  have h1 : n.choose b ≤ n.descFactorial b := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
  exact h1.trans (Nat.descFactorial_le_pow n b)

/-- Single-step load extension bound Eq. `(3.3)`: for any outside bit `y` (`v ∉ H.res y`)
and any named bit set `U` containing `y`, the total weight of extending by one `(x, O)`
with `y ∈ O` is at most `C_ext * (U.card + 1) ^ ℓ * D ^ (1 - β)`. -/
lemma load_extension_step_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D)
    {H : MatchingHostSpec Res Assign}
    (hHyp : H.SatisfiesHypotheses cal.hp D Q) {v : Res} (hv : v ∈ H.targets)
    {y : Assign} (hvy : v ∉ H.res y) {U : Finset Assign} (hyU : y ∈ U) :
    let q₀ : ℝ := (cal.K : ℝ) / (Q : ℝ)
    let C_ext : ℝ := (cal.hp.s : ℝ) + 1 + (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ
    ∑ x ∈ H.assignsAt v,
      ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card ≤
      C_ext * ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
  classical
  intro q₀ C_ext
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hHyp.H1_Q_ge)
  have hq0 : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hU1 : (1 : ℝ) ≤ (U.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) U.card]
  have hU_pow_ge1 : (1 : ℝ) ≤ ((U.card : ℝ) + 1) ^ cal.hp.ℓ := one_le_pow₀ hU1
  have hD1b_nn : 0 ≤ (D : ℝ) ^ (1 - cal.hp.β) := Real.rpow_nonneg hD_pos.le _
  have hsplit :
      ∑ x ∈ H.assignsAt v, ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card ≤
        (∑ x ∈ H.assignsAt v, ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O),
          q₀ ^ (O \ U).card) +
        (∑ x ∈ H.assignsAt v, ∑ O ∈ (confObstructions H x).filter (fun O => y ∈ O),
          q₀ ^ (O \ U).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsub :
        (obstructions H v x).filter (fun O => y ∈ O) ⊆
          (resObstructions H v x).filter (fun O => y ∈ O) ∪
          (confObstructions H x).filter (fun O => y ∈ O) := by
      intro O hO
      rcases Finset.mem_filter.1 hO with ⟨hOm, hyO⟩
      rcases mem_obstructions.1 hOm with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, hyO⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, hyO⟩)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)).trans
      (sum_union_le_of_nonneg (fun _ => pow_nonneg hq0 _))
  -- Part 1: Resource singletons (`≤ s * D ^ (1 - β)`)
  have hres_bound :
      ∑ x ∈ H.assignsAt v, ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O),
          q₀ ^ (O \ U).card ≤ (cal.hp.s : ℝ) * (D : ℝ) ^ (1 - cal.hp.β) := by
    have hinner : ∀ x ∈ H.assignsAt v,
        ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card ≤
          if ¬ Disjoint (H.res x) (H.res y) then (1 : ℝ) else 0 := by
      intro x _
      by_cases hnd : ¬ Disjoint (H.res x) (H.res y)
      · rw [ite_eq_left_iff.2 (fun h => absurd hnd h)]
        have hsub : (resObstructions H v x).filter (fun O => y ∈ O) ⊆ {({y} : Finset Assign)} := by
          intro O hO
          rcases Finset.mem_filter.1 hO with ⟨hOm, hyO⟩
          rcases mem_resObstructions.1 hOm with ⟨u, _, _, rfl⟩
          rw [Finset.mem_singleton.1 hyO]
          exact Finset.mem_singleton_self _
        calc
          ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card
              ≤ ∑ O ∈ ({({y} : Finset Assign)} : Finset (Finset Assign)), q₀ ^ (O \ U).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)
          _ = q₀ ^ (({y} : Finset Assign) \ U).card := by simp
          _ = 1 := by
            have hempty : ({y} : Finset Assign) \ U = ∅ := by
              rw [Finset.sdiff_eq_empty_iff_subset]
              exact Finset.singleton_subset_iff.2 hyU
            simp [hempty]
      · simp only [hnd, ↓reduceIte]
        have hempty : (resObstructions H v x).filter (fun O => y ∈ O) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro O hO
          rcases mem_resObstructions.1 (Finset.mem_filter.1 hO).1 with ⟨u, _, hndu, rfl⟩
          have hyu : y = u := Finset.mem_singleton.1 (Finset.mem_filter.1 hO).2
          exact hnd (hyu ▸ hndu)
        simp [hempty]
    have hsum1 :
        ∑ x ∈ H.assignsAt v, ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O),
            q₀ ^ (O \ U).card ≤
          (((H.assignsAt v).filter (fun x => ¬ Disjoint (H.res x) (H.res y))).card : ℝ) := by
      calc
        ∑ x ∈ H.assignsAt v, ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O),
            q₀ ^ (O \ U).card
            ≤ ∑ x ∈ H.assignsAt v, if ¬ Disjoint (H.res x) (H.res y) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hinner
        _ = (((H.assignsAt v).filter (fun x => ¬ Disjoint (H.res x) (H.res y))).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hsub_bi :
        (H.assignsAt v).filter (fun x => ¬ Disjoint (H.res x) (H.res y)) ⊆
          (H.res y).biUnion (fun w => Finset.univ.filter (fun x => v ∈ H.res x ∧ w ∈ H.res x)) := by
      intro x hx
      rcases Finset.mem_filter.1 hx with ⟨hxv, hnd⟩
      have hvx : v ∈ H.res x := (Finset.mem_filter.1 hxv).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwx, hwy⟩
      exact Finset.mem_biUnion.2 ⟨w, hwy, Finset.mem_filter.2 ⟨Finset.mem_univ x, hvx, hwx⟩⟩
    have hcard_le :
        (((H.assignsAt v).filter (fun x => ¬ Disjoint (H.res x) (H.res y))).card : ℝ) ≤
          ∑ w ∈ H.res y, (H.codeg v w : ℝ) := by
      have hnat :
          ((H.assignsAt v).filter (fun x => ¬ Disjoint (H.res x) (H.res y))).card ≤
            ∑ w ∈ H.res y, H.codeg v w :=
        (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    calc
      ∑ x ∈ H.assignsAt v, ∑ O ∈ (resObstructions H v x).filter (fun O => y ∈ O),
          q₀ ^ (O \ U).card
          ≤ ∑ w ∈ H.res y, (H.codeg v w : ℝ) := hsum1.trans hcard_le
      _ ≤ ∑ _w ∈ H.res y, (D : ℝ) ^ (1 - cal.hp.β) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hvw : v ≠ w := fun h => hvy (h ▸ hw)
          exact hHyp.H2_codeg v w hvw
      _ = ((H.res y).card : ℝ) * (D : ℝ) ^ (1 - cal.hp.β) := by simp
      _ ≤ (cal.hp.s : ℝ) * (D : ℝ) ^ (1 - cal.hp.β) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hHyp.H1_size y).2) hD1b_nn
  -- Part 2: Conflict petals, split into rank 2 and ranks 3..ℓ
  have hconf_rew :
      ∑ x ∈ H.assignsAt v, ∑ O ∈ (confObstructions H x).filter (fun O => y ∈ O),
          q₀ ^ (O \ U).card =
        ∑ x ∈ H.assignsAt v,
          ∑ C ∈ H.conflicts.filter (fun C => x ∈ C ∧ y ∈ C.erase x),
            q₀ ^ ((C.erase x) \ U).card := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hEqImg :
        (confObstructions H x).filter (fun O => y ∈ O) =
          (H.conflicts.filter (fun C => x ∈ C ∧ y ∈ C.erase x)).image (fun C => C.erase x) := by
      ext O
      simp only [Finset.mem_filter, Finset.mem_image, mem_confObstructions]
      constructor
      · rintro ⟨⟨C, hC, hxC, rfl⟩, hyO⟩
        exact ⟨C, ⟨hC, hxC, hyO⟩, rfl⟩
      · rintro ⟨C, ⟨hC, hxC, hyC⟩, rfl⟩
        exact ⟨⟨C, hC, hxC, rfl⟩, hyC⟩
    rw [hEqImg]
    refine Finset.sum_image fun C₁ hC₁ C₂ hC₂ heq => ?_
    have hx₁ : x ∈ C₁ := (Finset.mem_filter.1 hC₁).2.1
    have hx₂ : x ∈ C₂ := (Finset.mem_filter.1 hC₂).2.1
    rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
  -- Rank 2 bound (`≤ D ^ (1 - β)`)
  have hrank2 :
      ∑ x ∈ H.assignsAt v,
        ∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
          q₀ ^ ((C.erase x) \ U).card ≤ (D : ℝ) ^ (1 - cal.hp.β) := by
    have hinner2 : ∀ x ∈ H.assignsAt v,
        ∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
            q₀ ^ ((C.erase x) \ U).card ≤
          if x ∈ (H.pairNbrs y).filter (fun z => v ∈ H.res z) then (1 : ℝ) else 0 := by
      intro x hx
      have hvx : v ∈ H.res x := (Finset.mem_filter.1 hx).2
      by_cases hmem : x ∈ (H.pairNbrs y).filter (fun z => v ∈ H.res z)
      · simp only [hmem, ↓reduceIte]
        have hsub : (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x) ⊆
            {({x, y} : Finset Assign)} := by
          intro C hC
          rcases Finset.mem_filter.1 hC with ⟨hC2, hxC, hyCx⟩
          have hcard2 : C.card = 2 := (Finset.mem_filter.1 hC2).2
          rcases Finset.mem_erase.1 hyCx with ⟨hyx, hyC⟩
          have hpair_sub : ({x, y} : Finset Assign) ⊆ C := by
            intro u hu
            rcases Finset.mem_insert.1 hu with rfl | hu'
            · exact hxC
            · rw [Finset.mem_singleton.1 hu']; exact hyC
          have hEq : ({x, y} : Finset Assign) = C :=
            Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hyx.symm, hcard2])
          exact Finset.mem_singleton.2 hEq.symm
        calc
          ∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
              q₀ ^ ((C.erase x) \ U).card
              ≤ ∑ C ∈ ({({x, y} : Finset Assign)} : Finset (Finset Assign)),
                q₀ ^ ((C.erase x) \ U).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)
          _ = q₀ ^ ((({x, y} : Finset Assign).erase x) \ U).card := by simp
          _ = 1 := by
            have hne : x ≠ y := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).2.1
            have her : ({x, y} : Finset Assign).erase x = {y} := by
              ext u
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hux, rfl | rfl⟩
                · exact absurd rfl hux
                · rfl
              · rintro rfl
                exact ⟨hne.symm, Or.inr rfl⟩
            rw [her]
            have hempty : ({y} : Finset Assign) \ U = ∅ :=
              Finset.sdiff_eq_empty_iff_subset.2 (Finset.singleton_subset_iff.2 hyU)
            simp [hempty]
      · rw [ite_eq_right_iff.2 (fun h => absurd h hmem)]
        have hempty : (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro C hC
          rcases Finset.mem_filter.1 hC with ⟨hC2, hxC, hyCx⟩
          rcases Finset.mem_filter.1 hC2 with ⟨hCm, hcard2⟩
          rcases Finset.mem_erase.1 hyCx with ⟨hyx, hyC⟩
          have hpair_sub : ({y, x} : Finset Assign) ⊆ C := by
            intro u hu
            rcases Finset.mem_insert.1 hu with rfl | hu'
            · exact hyC
            · rw [Finset.mem_singleton.1 hu']; exact hxC
          have hEq : ({y, x} : Finset Assign) = C :=
            Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hyx, hcard2])
          apply hmem
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hyx.symm, ?_⟩, hvx⟩
          rw [hEq]
          exact hCm
        rw [hempty, Finset.sum_empty]
    calc
      ∑ x ∈ H.assignsAt v,
          ∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
            q₀ ^ ((C.erase x) \ U).card
          ≤ ∑ x ∈ H.assignsAt v,
              if x ∈ (H.pairNbrs y).filter (fun z => v ∈ H.res z) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hinner2
      _ ≤ ∑ x : Assign,
            if x ∈ (H.pairNbrs y).filter (fun z => v ∈ H.res z) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by split_ifs <;> norm_num)
      _ = (((H.pairNbrs y).filter (fun z => v ∈ H.res z)).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 1
        congr 1
        ext x
        simp
      _ ≤ (D : ℝ) ^ (1 - cal.hp.β) := hHyp.C4_pair_res y v
  -- Ranks `3 ≤ j ≤ ℓ` bound
  have hrank_ge3 : ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
      ∑ x ∈ H.assignsAt v,
        ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
          q₀ ^ ((C.erase x) \ U).card ≤
        (cal.hp.ℓ : ℝ) * (cal.K : ℝ) ^ cal.hp.ℓ *
          ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
    intro j hj
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    have hj2 : 2 ≤ j := by omega
    -- Bound by grouping over `b ∈ [1, j - 1]` and `P ∈ U.powersetCard b`
    have hgroup :
        ∑ x ∈ H.assignsAt v,
          ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
            q₀ ^ ((C.erase x) \ U).card ≤
        ∑ b ∈ Finset.Icc 1 (j - 1),
          ∑ P ∈ U.powersetCard b,
            ((∑ x ∈ H.assignsAt v,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ)) *
              q₀ ^ (j - 1 - b)) := by
      -- Pull outer sums inside via double-sum swap
      have hpt : ∀ x ∈ H.assignsAt v,
          ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
              q₀ ^ ((C.erase x) \ U).card ≤
            ∑ b ∈ Finset.Icc 1 (j - 1),
              ∑ P ∈ U.powersetCard b,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) *
                  q₀ ^ (j - 1 - b) := by
        intro x _
        have hstep1 :
            ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                q₀ ^ ((C.erase x) \ U).card ≤
              ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                ∑ b ∈ Finset.Icc 1 (j - 1),
                  ∑ P ∈ U.powersetCard b,
                    if P ⊆ C.erase x then q₀ ^ (j - 1 - b) else 0 := by
          refine Finset.sum_le_sum fun C hC => ?_
          rcases Finset.mem_filter.1 hC with ⟨hCj, hxC, hyCx⟩
          have hcardC : C.card = j := (Finset.mem_filter.1 hCj).2
          have hcardCx : (C.erase x).card = j - 1 := by
            rw [Finset.card_erase_of_mem hxC, hcardC]
          let P₀ : Finset Assign := (C.erase x) ∩ U
          have hyP₀ : y ∈ P₀ := Finset.mem_inter.2 ⟨hyCx, hyU⟩
          have hP₀_pos : 1 ≤ P₀.card := Finset.one_le_card.2 ⟨y, hyP₀⟩
          have hP₀_le : P₀.card ≤ j - 1 := by
            rw [← hcardCx]
            exact Finset.card_le_card Finset.inter_subset_left
          have hP₀_mem_b : P₀.card ∈ Finset.Icc 1 (j - 1) := Finset.mem_Icc.2 ⟨hP₀_pos, hP₀_le⟩
          have hP₀_mem_pow : P₀ ∈ U.powersetCard P₀.card :=
            Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩
          have hdiff_card : ((C.erase x) \ U).card = j - 1 - P₀.card := by
            have hadd := Finset.card_sdiff_add_card_inter (C.erase x) U
            dsimp [P₀]
            omega
          calc
            q₀ ^ ((C.erase x) \ U).card = q₀ ^ (j - 1 - P₀.card) := by rw [hdiff_card]
            _ = (if P₀ ⊆ C.erase x then q₀ ^ (j - 1 - P₀.card) else 0) := by
                simp only [P₀, Finset.inter_subset_left, ↓reduceIte]
            _ ≤ ∑ P ∈ U.powersetCard P₀.card,
                  if P ⊆ C.erase x then q₀ ^ (j - 1 - P₀.card) else 0 :=
                Finset.single_le_sum
                  (f := fun P => if P ⊆ C.erase x then q₀ ^ (j - 1 - P₀.card) else 0)
                  (fun _ _ => by split_ifs <;> positivity) hP₀_mem_pow
            _ ≤ ∑ b ∈ Finset.Icc 1 (j - 1),
                  ∑ P ∈ U.powersetCard b,
                    if P ⊆ C.erase x then q₀ ^ (j - 1 - b) else 0 :=
                Finset.single_le_sum
                  (f := fun b => ∑ P ∈ U.powersetCard b,
                    if P ⊆ C.erase x then q₀ ^ (j - 1 - b) else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hP₀_mem_b
        calc
          ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
              q₀ ^ ((C.erase x) \ U).card
              ≤ ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                  ∑ b ∈ Finset.Icc 1 (j - 1),
                    ∑ P ∈ U.powersetCard b,
                      if P ⊆ C.erase x then q₀ ^ (j - 1 - b) else 0 := hstep1
          _ = ∑ b ∈ Finset.Icc 1 (j - 1),
                ∑ P ∈ U.powersetCard b,
                  ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                    if P ⊆ C.erase x then q₀ ^ (j - 1 - b) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ ≤ ∑ b ∈ Finset.Icc 1 (j - 1),
                ∑ P ∈ U.powersetCard b,
                  (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) *
                    q₀ ^ (j - 1 - b) := by
              refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun P _ => ?_
              have hsub :
                  ((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x)).filter
                      (fun C => P ⊆ C.erase x) ⊆
                    (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x) := by
                intro C hC
                rcases Finset.mem_filter.1 hC with ⟨hC1, hPC⟩
                rcases Finset.mem_filter.1 hC1 with ⟨hCj, hxC, _⟩
                exact Finset.mem_filter.2 ⟨hCj, hxC, hPC⟩
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
                (pow_nonneg hq0 _)
      calc
        ∑ x ∈ H.assignsAt v,
            ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
              q₀ ^ ((C.erase x) \ U).card
            ≤ ∑ x ∈ H.assignsAt v, ∑ b ∈ Finset.Icc 1 (j - 1), ∑ P ∈ U.powersetCard b,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) *
                  q₀ ^ (j - 1 - b) :=
          Finset.sum_le_sum hpt
        _ = ∑ b ∈ Finset.Icc 1 (j - 1), ∑ P ∈ U.powersetCard b,
              (∑ x ∈ H.assignsAt v,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ)) *
                q₀ ^ (j - 1 - b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_mul]
    -- Bound each fixed `(b, P)` term by `K ^ ℓ * D ^ (1 - β)`
    have hterm_bP : ∀ b ∈ Finset.Icc 1 (j - 1), ∀ P ∈ U.powersetCard b,
        (∑ x ∈ H.assignsAt v,
            (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ)) *
          q₀ ^ (j - 1 - b) ≤
        (cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
      intro b hb P hP
      rcases Finset.mem_Icc.1 hb with ⟨hb1, hbj⟩
      have hPcard : P.card = b := (Finset.mem_powersetCard.1 hP).2
      have hK_ge1 : (1 : ℝ) ≤ (cal.K : ℝ) := by exact_mod_cast cal.K_pos
      by_cases hlt : b < j - 1
      · -- Subcase `b < j - 1`: `2 ≤ b + 1 < j`, use `(C3)` on `insert x P`
        set m : ℕ := j - 1 - b
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hm_eq : j - (b + 1) = m := by dsimp [m]; omega
        have hx_bound : ∀ x ∈ H.assignsAt v,
            (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) ≤
              (D : ℝ) ^ ((m : ℝ) - cal.hp.β) := by
          intro x _
          by_cases hxP : x ∈ P
          · have hempty :
                (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro C hC
              exact (Finset.mem_erase.1 ((Finset.mem_filter.1 hC).2.2 hxP)).1 rfl
            rw [hempty, Finset.card_empty, Nat.cast_zero]
            exact Real.rpow_nonneg hD_pos.le _
          · have hsub :
                (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x) ⊆
                  (H.conflictsOfSize j).filter (fun C => insert x P ⊆ C) := by
              intro C hC
              rcases Finset.mem_filter.1 hC with ⟨hCj, hxC, hPC⟩
              refine Finset.mem_filter.2 ⟨hCj, ?_⟩
              intro u hu
              rcases Finset.mem_insert.1 hu with rfl | huP
              · exact hxC
              · exact (Finset.mem_erase.1 (hPC huP)).2
            have hpin := hHyp.C3_multi_pin j hj2 hjl (b + 1) (by omega) (by omega)
              (insert x P) (by rw [Finset.card_insert_of_notMem hxP, hPcard])
            rw [hm_eq] at hpin
            exact (by exact_mod_cast Finset.card_le_card hsub :
              (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) ≤
                (H.pinDeg j (insert x P) : ℝ)).trans hpin
        have hvQ : ((H.assignsAt v).card : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (hHyp.H1_target_deg v hv).2
        have hsum_x :
            ∑ x ∈ H.assignsAt v,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) ≤
              (Q : ℝ) * (D : ℝ) ^ ((m : ℝ) - cal.hp.β) := by
          calc
            ∑ x ∈ H.assignsAt v,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ)
                ≤ ∑ _x ∈ H.assignsAt v, (D : ℝ) ^ ((m : ℝ) - cal.hp.β) :=
              Finset.sum_le_sum hx_bound
            _ = ((H.assignsAt v).card : ℝ) * (D : ℝ) ^ ((m : ℝ) - cal.hp.β) := by simp
            _ ≤ (Q : ℝ) * (D : ℝ) ^ ((m : ℝ) - cal.hp.β) :=
              mul_le_mul_of_nonneg_right hvQ (Real.rpow_nonneg hD_pos.le _)
        have hDQ_le : (D : ℝ) / (Q : ℝ) ≤ 1 := by
          rw [div_le_one hQ_pos]
          exact_mod_cast hHyp.H1_Q_ge
        have hrpow_split :
            (D : ℝ) ^ ((m : ℝ) - cal.hp.β) =
              (D : ℝ) ^ (m - 1) * (D : ℝ) ^ (1 - cal.hp.β) := by
          rw [← Real.rpow_natCast (D : ℝ) (m - 1), ← Real.rpow_add hD_pos]
          congr 1
          rw [Nat.cast_sub hm1]
          ring
        have halg :
            (Q : ℝ) * (D : ℝ) ^ ((m : ℝ) - cal.hp.β) * q₀ ^ m =
              (cal.K : ℝ) ^ m * ((D : ℝ) / (Q : ℝ)) ^ (m - 1) * (D : ℝ) ^ (1 - cal.hp.β) := by
          rw [hrpow_split]
          dsimp [q₀]
          have hm_succ : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_succ]
          rw [div_pow, pow_succ (Q : ℝ) (m - 1), div_pow]
          field_simp [hQ_pos.ne']
          rw [← hm_succ]
          ring
        have hKm : (cal.K : ℝ) ^ m ≤ (cal.K : ℝ) ^ cal.hp.ℓ :=
          pow_le_pow_right₀ hK_ge1 (by dsimp [m]; omega)
        have hDQ_pow : ((D : ℝ) / (Q : ℝ)) ^ (m - 1) ≤ 1 :=
          pow_le_one₀ (by positivity) hDQ_le
        calc
          (∑ x ∈ H.assignsAt v,
              (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ)) *
              q₀ ^ m
              ≤ ((Q : ℝ) * (D : ℝ) ^ ((m : ℝ) - cal.hp.β)) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right hsum_x (pow_nonneg hq0 _)
          _ = (cal.K : ℝ) ^ m * ((D : ℝ) / (Q : ℝ)) ^ (m - 1) * (D : ℝ) ^ (1 - cal.hp.β) := halg
          _ ≤ (cal.K : ℝ) ^ cal.hp.ℓ * 1 * (D : ℝ) ^ (1 - cal.hp.β) := by
            gcongr
          _ = (cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by ring
      · -- Subcase `b = j - 1`: `2 ≤ b < j`, each `C ⊇ P` determines `x` uniquely
        have hbeq : b = j - 1 := by omega
        have hsub0 : j - 1 - b = 0 := by omega
        rw [hsub0, pow_zero, mul_one]
        have hsum_card :
            ∑ x ∈ H.assignsAt v,
                ((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card ≤
              H.pinDeg j P := by
          -- The sets `S_x` for distinct `x` are pairwise disjoint subsets of `(H.conflictsOfSize j).filter (P ⊆ ·)`
          have hpw :
              (H.assignsAt v : Set Assign).PairwiseDisjoint
                (fun x => (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)) := by
            intro x₁ _ x₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro C hC₁ hC₂
            rcases Finset.mem_filter.1 hC₁ with ⟨hCj, hx₁C, hPC₁⟩
            rcases Finset.mem_filter.1 hC₂ with ⟨_, hx₂C, hPC₂⟩
            have hcardC : C.card = j := (Finset.mem_filter.1 hCj).2
            have hEq₁ : P = C.erase x₁ :=
              Finset.eq_of_subset_of_card_le hPC₁
                (by rw [Finset.card_erase_of_mem hx₁C, hcardC, hPcard, hbeq])
            have hx₂_mem : x₂ ∈ P := by
              rw [hEq₁]
              exact Finset.mem_erase.2 ⟨hne.symm, hx₂C⟩
            exact (Finset.mem_erase.1 (hPC₂ hx₂_mem)).1 rfl
          have hbi_sub :
              (H.assignsAt v).biUnion
                  (fun x => (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)) ⊆
                (H.conflictsOfSize j).filter (fun C => P ⊆ C) := by
            intro C hC
            rcases Finset.mem_biUnion.1 hC with ⟨x, _, hCx⟩
            rcases Finset.mem_filter.1 hCx with ⟨hCj, _, hPC⟩
            exact Finset.mem_filter.2 ⟨hCj, hPC.trans (Finset.erase_subset x C)⟩
          rw [← Finset.card_biUnion hpw]
          exact Finset.card_le_card hbi_sub
        have hsum_r :
            ∑ x ∈ H.assignsAt v,
                (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ) ≤
              (H.pinDeg j P : ℝ) := by
          exact_mod_cast hsum_card
        have hpin := hHyp.C3_multi_pin j hj2 hjl b (by omega) (by omega) P hPcard
        have hjmb : ((j - b : ℕ) : ℝ) = 1 := by
          have : j - b = 1 := by omega
          simp [this]
        rw [hjmb] at hpin
        calc
          ∑ x ∈ H.assignsAt v,
              (((H.conflictsOfSize j).filter (fun C => x ∈ C ∧ P ⊆ C.erase x)).card : ℝ)
              ≤ (D : ℝ) ^ (1 - cal.hp.β) := hsum_r.trans hpin
          _ = 1 * (D : ℝ) ^ (1 - cal.hp.β) := (one_mul _).symm
          _ ≤ (cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hK_ge1) hD1b_nn
    have hpowCard_le : ∀ b ∈ Finset.Icc 1 (j - 1),
        ((U.powersetCard b).card : ℝ) ≤ ((U.card : ℝ) + 1) ^ cal.hp.ℓ := by
      intro b hb
      rcases Finset.mem_Icc.1 hb with ⟨_, hbj⟩
      rw [Finset.card_powersetCard]
      have h1 : (U.card.choose b : ℝ) ≤ (U.card : ℝ) ^ b := by
        exact_mod_cast choose_le_pow_nat U.card b
      have h2 : (U.card : ℝ) ^ b ≤ ((U.card : ℝ) + 1) ^ b :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) b
      have h3 : ((U.card : ℝ) + 1) ^ b ≤ ((U.card : ℝ) + 1) ^ cal.hp.ℓ :=
        pow_le_pow_right₀ hU1 (by omega)
      exact h1.trans (h2.trans h3)
    have hIcc_card : ((Finset.Icc 1 (j - 1)).card : ℝ) ≤ (cal.hp.ℓ : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : j - 1 + 1 - 1 ≤ cal.hp.ℓ)
    calc
      ∑ x ∈ H.assignsAt v,
          ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
            q₀ ^ ((C.erase x) \ U).card
          ≤ ∑ b ∈ Finset.Icc 1 (j - 1), ∑ P ∈ U.powersetCard b,
              ((cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)) :=
        hgroup.trans (Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun P hP => hterm_bP b hb P hP)
      _ = ∑ b ∈ Finset.Icc 1 (j - 1),
            ((U.powersetCard b).card : ℝ) * ((cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)) := by
        refine Finset.sum_congr rfl fun b _ => by simp
      _ ≤ ∑ _b ∈ Finset.Icc 1 (j - 1),
            ((U.card : ℝ) + 1) ^ cal.hp.ℓ * ((cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)) :=
        Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_right (hpowCard_le b hb) (by positivity)
      _ = ((Finset.Icc 1 (j - 1)).card : ℝ) *
            (((U.card : ℝ) + 1) ^ cal.hp.ℓ * ((cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β))) := by
        simp
      _ ≤ (cal.hp.ℓ : ℝ) *
            (((U.card : ℝ) + 1) ^ cal.hp.ℓ * ((cal.K : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β))) :=
        mul_le_mul_of_nonneg_right hIcc_card (by positivity)
      _ = (cal.hp.ℓ : ℝ) * (cal.K : ℝ) ^ cal.hp.ℓ *
            ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by ring
  -- Combine rank 2 and ranks 3..ℓ
  have hconf_bound :
      ∑ x ∈ H.assignsAt v, ∑ O ∈ (confObstructions H x).filter (fun O => y ∈ O),
          q₀ ^ (O \ U).card ≤
        (1 + (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ) *
          ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
    rw [hconf_rew]
    have hpart_conf : ∀ x ∈ H.assignsAt v,
        ∑ C ∈ H.conflicts.filter (fun C => x ∈ C ∧ y ∈ C.erase x), q₀ ^ ((C.erase x) \ U).card ≤
          (∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
            q₀ ^ ((C.erase x) \ U).card) +
          ∑ j ∈ Finset.Icc 3 cal.hp.ℓ,
            ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
              q₀ ^ ((C.erase x) \ U).card := by
      intro x _
      have hsub :
          H.conflicts.filter (fun C => x ∈ C ∧ y ∈ C.erase x) ⊆
            (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x) ∪
            (Finset.Icc 3 cal.hp.ℓ).biUnion
              (fun j => (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x)) := by
        intro C hC
        rcases Finset.mem_filter.1 hC with ⟨hCm, hxC, hyCx⟩
        have hsz := (hHyp.C1_matching C hCm).2
        by_cases h2 : C.card = 2
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hCm, h2⟩, hxC, hyCx⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨C.card, Finset.mem_Icc.2 ⟨by omega, hsz.2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hCm, rfl⟩, hxC, hyCx⟩⟩)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)).trans
        ((sum_union_le_of_nonneg (fun _ => pow_nonneg hq0 _)).trans
          (add_le_add le_rfl (sum_biUnion_le_of_nonneg (fun _ => pow_nonneg hq0 _))))
    have hIcc3 : ((Finset.Icc 3 cal.hp.ℓ).card : ℝ) ≤ (cal.hp.ℓ : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : cal.hp.ℓ + 1 - 3 ≤ cal.hp.ℓ)
    have hsum_ge3 :
        ∑ j ∈ Finset.Icc 3 cal.hp.ℓ,
            ∑ x ∈ H.assignsAt v,
              ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                q₀ ^ ((C.erase x) \ U).card ≤
          (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ *
            ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
      calc
        ∑ j ∈ Finset.Icc 3 cal.hp.ℓ,
            ∑ x ∈ H.assignsAt v,
              ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                q₀ ^ ((C.erase x) \ U).card
            ≤ ∑ _j ∈ Finset.Icc 3 cal.hp.ℓ,
                (cal.hp.ℓ : ℝ) * (cal.K : ℝ) ^ cal.hp.ℓ *
                  ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) :=
          Finset.sum_le_sum hrank_ge3
        _ = ((Finset.Icc 3 cal.hp.ℓ).card : ℝ) *
              ((cal.hp.ℓ : ℝ) * (cal.K : ℝ) ^ cal.hp.ℓ *
                ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)) := by simp
        _ ≤ (cal.hp.ℓ : ℝ) *
              ((cal.hp.ℓ : ℝ) * (cal.K : ℝ) ^ cal.hp.ℓ *
                ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)) :=
          mul_le_mul_of_nonneg_right hIcc3 (by positivity)
        _ = (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ *
              ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by ring
    calc
      ∑ x ∈ H.assignsAt v,
          ∑ C ∈ H.conflicts.filter (fun C => x ∈ C ∧ y ∈ C.erase x), q₀ ^ ((C.erase x) \ U).card
          ≤ ∑ x ∈ H.assignsAt v,
              ((∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                  q₀ ^ ((C.erase x) \ U).card) +
                ∑ j ∈ Finset.Icc 3 cal.hp.ℓ,
                  ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                    q₀ ^ ((C.erase x) \ U).card) :=
        Finset.sum_le_sum hpart_conf
      _ = (∑ x ∈ H.assignsAt v,
            ∑ C ∈ (H.conflictsOfSize 2).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
              q₀ ^ ((C.erase x) \ U).card) +
          ∑ j ∈ Finset.Icc 3 cal.hp.ℓ,
            ∑ x ∈ H.assignsAt v,
              ∑ C ∈ (H.conflictsOfSize j).filter (fun C => x ∈ C ∧ y ∈ C.erase x),
                q₀ ^ ((C.erase x) \ U).card := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (D : ℝ) ^ (1 - cal.hp.β) +
          (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ *
            ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) :=
        add_le_add hrank2 hsum_ge3
      _ ≤ 1 * ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) +
          (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ *
            ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
        have h1u : (D : ℝ) ^ (1 - cal.hp.β) ≤
            1 * ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
          rw [one_mul]
          exact le_mul_of_one_le_left hD1b_nn hU_pow_ge1
        linarith
      _ = (1 + (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ) *
            ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by ring
  have hres_pad :
      (cal.hp.s : ℝ) * (D : ℝ) ^ (1 - cal.hp.β) ≤
        (cal.hp.s : ℝ) * ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
    have h1 : (cal.hp.s : ℝ) ≤ (cal.hp.s : ℝ) * ((U.card : ℝ) + 1) ^ cal.hp.ℓ :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hU_pow_ge1
    exact mul_le_mul_of_nonneg_right h1 hD1b_nn
  dsimp [C_ext]
  linarith

/-- Inductive upper bound on the total weight of all length-`k` load-witness lists through `y`. -/
lemma load_witness_weight_sum_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D)
    {H : MatchingHostSpec Res Assign}
    (hHyp : H.SatisfiesHypotheses cal.hp D Q) {v : Res} (hv : v ∈ H.targets)
    {y : Assign} (hvy : v ∉ H.res y) (lMax : ℕ) :
    let q₀ : ℝ := (cal.K : ℝ) / (Q : ℝ)
    let C_ext : ℝ := (cal.hp.s : ℝ) + 1 + (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ
    let stepB : ℝ := C_ext * ((2 + lMax * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)
    ∀ k : ℕ, k ≤ lMax →
      ∑ W ∈ loadWitnessSet H v y k,
        q₀ ^ (witnessReqBits y W).card ≤ stepB ^ k := by
  classical
  intro q₀ C_ext stepB k hk
  have hq0 : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hstepB_nn : 0 ≤ stepB := by dsimp [stepB, C_ext]; positivity
  induction k with
  | zero =>
    have hsub : (loadWitnessSet H v y 0).card ≤ 1 := by
      exact (Finset.card_le_univ _).trans (by simp)
    calc
      ∑ W ∈ loadWitnessSet H v y 0, q₀ ^ (witnessReqBits y W).card
          = ∑ _W ∈ loadWitnessSet H v y 0, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun W _ => ?_
            simp [witnessReqBits]
      _ = ((loadWitnessSet H v y 0).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hsub
      _ = stepB ^ 0 := by simp
  | succ k ih =>
    have hk' : k ≤ lMax := Nat.le_of_succ_le hk
    -- Split `Fin (k + 1) → α` into `(p, W')` via `Fin.consEquiv`
    let e : (Fin (k + 1) → Assign × Finset Assign) ≃
        (Assign × Finset Assign) × (Fin k → Assign × Finset Assign) :=
      { toFun := fun W => (W 0, fun i => W i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun W => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨p, W'⟩ => by
          simp }
    have hsum_eq :
        ∑ W ∈ loadWitnessSet H v y (k + 1),
            q₀ ^ (witnessReqBits y W).card =
          ∑ W : Fin (k + 1) → Assign × Finset Assign,
            if IsLoadWitness H v y W then q₀ ^ (witnessReqBits y W).card else 0 := by
      dsimp [loadWitnessSet]
      rw [Finset.sum_filter]
    rw [hsum_eq]
    rw [Fintype.sum_equiv e _
      (fun p => if IsLoadWitness H v y (Fin.cons p.1 p.2) then
        q₀ ^ (witnessReqBits y (Fin.cons p.1 p.2)).card else 0)
      (fun W => by
        have h : Fin.cons (e W).1 (e W).2 = W := e.left_inv W
        simp [h])]
    rw [Fintype.sum_prod_type_right]
    have hinner_step : ∀ W' : Fin k → Assign × Finset Assign,
        ∑ p : Assign × Finset Assign,
          (if IsLoadWitness H v y (Fin.cons p W') then
            q₀ ^ (witnessReqBits y (Fin.cons p W')).card else 0) ≤
        if IsLoadWitness H v y W' then
          q₀ ^ (witnessReqBits y W').card * stepB
        else 0 := by
      intro W'
      by_cases hW' : IsLoadWitness H v y W'
      · simp only [hW', ↓reduceIte]
        let U : Finset Assign := insert y (witnessReqBits y W')
        have hy_not_req : y ∉ witnessReqBits y W' := by
          intro hm
          rcases Finset.mem_biUnion.1 hm with ⟨i, _, hi⟩
          exact (Finset.mem_erase.1 hi).1 rfl
        have hU_card : U.card + 1 ≤ 2 + lMax * cal.hp.ℓ := by
          have hreq_le : (witnessReqBits y W').card ≤ k * cal.hp.ℓ := by
            calc
              (witnessReqBits y W').card
                  ≤ ∑ i : Fin k, ((W' i).2.erase y).card := Finset.card_biUnion_le
              _ ≤ ∑ _i : Fin k, cal.hp.ℓ := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hO := (hW'.2 i).2.1
                  exact Finset.card_erase_le.trans
                    ((obstruction_card_bounds hHyp hO).2.trans (Nat.sub_le _ _))
              _ = k * cal.hp.ℓ := by simp
          have hUeq : U.card = (witnessReqBits y W').card + 1 :=
            Finset.card_insert_of_notMem hy_not_req
          have hkl : k * cal.hp.ℓ ≤ lMax * cal.hp.ℓ := Nat.mul_le_mul_right _ hk'
          omega
        have hstep_pt : ∀ p : Assign × Finset Assign,
            (if IsLoadWitness H v y (Fin.cons p W') then
              q₀ ^ (witnessReqBits y (Fin.cons p W')).card else 0) ≤
            if p.1 ∈ H.assignsAt v ∧ p.2 ∈ obstructions H v p.1 ∧ y ∈ p.2 then
              q₀ ^ (witnessReqBits y W').card * q₀ ^ (p.2 \ U).card
            else 0 := by
          intro p
          by_cases hcons : IsLoadWitness H v y (Fin.cons p W')
          · have hp0 := hcons.2 0
            simp only [Fin.cons_zero] at hp0
            simp only [hcons, hp0, and_self, ↓reduceIte]
            have hreq_eq : witnessReqBits y (Fin.cons p W') = p.2.erase y ∪ witnessReqBits y W' := by
              ext u
              simp only [witnessReqBits, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_union]
              constructor
              · rintro ⟨i, hi⟩
                refine Fin.cases ?_ ?_ i hi
                · intro h0; exact Or.inl (by simpa using h0)
                · intro j hj; exact Or.inr ⟨j, by simpa using hj⟩
              · rintro (h0 | ⟨j, hj⟩)
                · exact ⟨0, by simpa using h0⟩
                · exact ⟨j.succ, by simpa using hj⟩
            have hcard_union :
                (witnessReqBits y (Fin.cons p W')).card =
                  (witnessReqBits y W').card + (p.2 \ U).card := by
              rw [hreq_eq]
              have hdisj : Disjoint (witnessReqBits y W') (p.2 \ U) := by
                rw [Finset.disjoint_left]
                intro u hu hu'
                exact (Finset.mem_sdiff.1 hu').2 (Finset.mem_insert_of_mem hu)
              have hun : p.2.erase y ∪ witnessReqBits y W' = witnessReqBits y W' ∪ (p.2 \ U) := by
                ext u
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, U,
                  Finset.mem_insert, not_or]
                tauto
              rw [hun, Finset.card_union_of_disjoint hdisj]
            rw [hcard_union, pow_add]
          · simp only [hcons, ↓reduceIte]
            split_ifs <;> positivity
        have hstep_sum :
            ∑ p : Assign × Finset Assign,
              (if p.1 ∈ H.assignsAt v ∧ p.2 ∈ obstructions H v p.1 ∧ y ∈ p.2 then
                q₀ ^ (witnessReqBits y W').card * q₀ ^ (p.2 \ U).card else 0) =
            q₀ ^ (witnessReqBits y W').card *
              ∑ x ∈ H.assignsAt v,
                ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          have h1 :
              ∑ x : Assign, ∑ O : Finset Assign,
                (if x ∈ H.assignsAt v ∧ O ∈ obstructions H v x ∧ y ∈ O then
                  q₀ ^ (witnessReqBits y W').card * q₀ ^ (O \ U).card else 0) =
              ∑ x ∈ H.assignsAt v,
                ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O),
                  q₀ ^ (witnessReqBits y W').card * q₀ ^ (O \ U).card := by
            have hinner_eq : ∀ x : Assign,
                (∑ O : Finset Assign,
                  if x ∈ H.assignsAt v ∧ O ∈ obstructions H v x ∧ y ∈ O then
                    q₀ ^ (witnessReqBits y W').card * q₀ ^ (O \ U).card else 0) =
                if x ∈ H.assignsAt v then
                  ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O),
                    q₀ ^ (witnessReqBits y W').card * q₀ ^ (O \ U).card
                else 0 := by
              intro x
              by_cases hx : x ∈ H.assignsAt v
              · rw [ite_eq_left_iff.2 (fun h => absurd hx h)]
                have hOfilt :
                    Finset.univ.filter (fun O : Finset Assign => O ∈ obstructions H v x ∧ y ∈ O) =
                      (obstructions H v x).filter (fun O => y ∈ O) := by
                  ext O; simp
                rw [← hOfilt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun O _ => by simp [hx]
              · rw [ite_eq_right_iff.2 (fun h => absurd h hx)]
                refine Finset.sum_eq_zero fun O _ => by simp [hx]
            rw [Finset.sum_congr rfl fun x _ => hinner_eq x, ← Finset.sum_filter]
            have hfilt : (Finset.univ.filter (fun x : Assign => x ∈ H.assignsAt v)) = H.assignsAt v := by
              ext x; simp
            rw [hfilt]
          rw [h1]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        have hext := load_extension_step_le cal hD hHyp hv hvy
          (Finset.mem_insert_self y (witnessReqBits y W'))
        have hUpow : ((U.card : ℝ) + 1) ^ cal.hp.ℓ ≤ ((2 + lMax * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ := by
          refine pow_le_pow_left₀ (by positivity) ?_ cal.hp.ℓ
          exact_mod_cast hU_card
        have hext' :
            ∑ x ∈ H.assignsAt v,
              ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card ≤ stepB := by
          calc
            ∑ x ∈ H.assignsAt v,
                ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card
                ≤ C_ext * ((U.card : ℝ) + 1) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := hext
            _ ≤ C_ext * ((2 + lMax * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β) := by
              gcongr
            _ = stepB := rfl
        calc
          ∑ p : Assign × Finset Assign,
              (if IsLoadWitness H v y (Fin.cons p W') then
                q₀ ^ (witnessReqBits y (Fin.cons p W')).card else 0)
              ≤ q₀ ^ (witnessReqBits y W').card *
                  ∑ x ∈ H.assignsAt v,
                    ∑ O ∈ (obstructions H v x).filter (fun O => y ∈ O), q₀ ^ (O \ U).card :=
            (Finset.sum_le_sum fun p _ => hstep_pt p).trans hstep_sum.le
          _ ≤ q₀ ^ (witnessReqBits y W').card * stepB :=
            mul_le_mul_of_nonneg_left hext' (pow_nonneg hq0 _)
      · simp only [hW', ↓reduceIte]
        have hzero : ∀ p : Assign × Finset Assign, ¬ IsLoadWitness H v y (Fin.cons p W') := by
          intro p hcons
          apply hW'
          refine ⟨fun i j hij => Fin.succ_inj.1 (hcons.1 (by simpa using hij)), fun i => ?_⟩
          simpa using hcons.2 i.succ
        simp [hzero]
    calc
      ∑ W' : Fin k → Assign × Finset Assign,
          ∑ p : Assign × Finset Assign,
            (if IsLoadWitness H v y (Fin.cons p W') then
              q₀ ^ (witnessReqBits y (Fin.cons p W')).card else 0)
          ≤ ∑ W' : Fin k → Assign × Finset Assign,
              if IsLoadWitness H v y W' then q₀ ^ (witnessReqBits y W').card * stepB else 0 :=
        Finset.sum_le_sum fun W' _ => hinner_step W'
      _ = (∑ W' ∈ loadWitnessSet H v y k,
            q₀ ^ (witnessReqBits y W').card) * stepB := by
        dsimp [loadWitnessSet]
        rw [← Finset.sum_filter, Finset.sum_mul]
      _ ≤ stepB ^ k * stepB := mul_le_mul_of_nonneg_right (ih hk') hstepB_nn
      _ = stepB ^ (k + 1) := by rw [pow_succ]

private lemma descFactorial_ge_half_pow {B l : ℕ} (hl : 2 * l ≤ B) :
    ((B : ℝ) / 2) ^ l ≤ (B.descFactorial l : ℝ) := by
  have haux : ∀ k : ℕ, k ≤ l → ((B : ℝ) / 2) ^ k ≤ (B.descFactorial k : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((B - k : ℕ) : ℝ)]
      have hBk : ((B : ℝ) / 2) ≤ ((B - k : ℕ) : ℝ) := by
        have hle : k ≤ B := by omega
        rw [Nat.cast_sub hle]
        have h2k : (2 : ℝ) * (k : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ B)
        linarith
      exact mul_le_mul (ih (Nat.le_of_succ_le hk)) hBk (by positivity) (Nat.cast_nonneg _)
  exact haux l le_rfl

/-- Single-bit load tail: `Pr(bitLoad H v y z > B₁) ≤ (2 * stepB / B₁) ^ l₁`. -/
lemma probOf_bitLoad_gt_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hKd : cal.K ≤ cal.d D)
    (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {v : Res} (hv : v ∈ H.targets) {y : Assign} (hvy : v ∉ H.res y)
    {B₁ l₁ : ℕ} (hB₁_pos : 1 ≤ B₁) (hl₁_le : 2 * l₁ ≤ B₁) :
    let q₀ : ℝ := (cal.K : ℝ) / (Q : ℝ)
    let C_ext : ℝ := (cal.hp.s : ℝ) + 1 + (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ
    let stepB : ℝ := C_ext * ((2 + l₁ * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)
    (constBernoulliProd q₀ (cal.K_div_Q_nonneg Q) (cal.K_div_Q_le_one hD hHyp.H1_Q_ge hKd)).probOf
      {z | B₁ < bitLoad H v y z} ≤ (2 * stepB / (B₁ : ℝ)) ^ l₁ := by
  classical
  intro q₀ C_ext stepB
  let μ := constBernoulliProd (ι := Assign) q₀ (cal.K_div_Q_nonneg Q)
    (cal.K_div_Q_le_one hD hHyp.H1_Q_ge hKd)
  let Wset := loadWitnessSet H v y l₁
  let Nact : (Assign → Bool) → ℝ := fun z =>
    ∑ W ∈ Wset, FinDist.ind {z' : Assign → Bool | ∀ u ∈ witnessReqBits y W, z' u = true} z
  have hNact_nn : ∀ z, 0 ≤ Nact z := fun z =>
    Finset.sum_nonneg fun _ _ => FinDist.ind_nonneg _ z
  -- Expectation of `Nact` equals the weighted sum of all load-witness lists
  have hExp : μ.expect Nact ≤ stepB ^ l₁ := by
    rw [μ.expect_sum]
    have hterm : ∀ W ∈ Wset,
        μ.expect (FinDist.ind {z' : Assign → Bool | ∀ u ∈ witnessReqBits y W, z' u = true}) =
          q₀ ^ (witnessReqBits y W).card := by
      intro W _
      rw [μ.expect_ind]
      have hcompl := prodDist_probOf_not_all_true
        (fun _ : Assign => FinDist.bernoulli q₀ (cal.K_div_Q_nonneg Q)
          (cal.K_div_Q_le_one hD hHyp.H1_Q_ge hKd))
        (witnessReqBits y W)
      have hEqCompl :
          {z' : Assign → Bool | ¬ ∀ u ∈ witnessReqBits y W, z' u = true} =
            ({z' : Assign → Bool | ∀ u ∈ witnessReqBits y W, z' u = true})ᶜ := rfl
      rw [hEqCompl, FinDist.probOf_compl] at hcompl
      have hprod :
          (∏ _i ∈ witnessReqBits y W,
            (FinDist.bernoulli q₀ (cal.K_div_Q_nonneg Q)
              (cal.K_div_Q_le_one hD hHyp.H1_Q_ge hKd)).prob true) =
            q₀ ^ (witnessReqBits y W).card := by
        simp
      rw [hprod] at hcompl
      dsimp [μ, constBernoulliProd]
      linarith
    rw [Finset.sum_congr rfl hterm]
    exact load_witness_weight_sum_le cal hD hHyp hv hvy l₁ l₁ le_rfl
  -- Deterministic lower bound: `B₁ < bitLoad H v y z → (B₁ / 2) ^ l₁ ≤ Nact z`
  have hsub : {z | B₁ < bitLoad H v y z} ⊆ {z | ((B₁ : ℝ) / 2) ^ l₁ ≤ Nact z} := by
    intro z hz
    let S := (H.assignsAt v).filter (fun x => HasWitnessThrough H v y z x)
    have hScard : B₁ ≤ S.card := Nat.le_of_lt hz
    let pick : Assign → Finset Assign := fun x =>
      if h : HasWitnessThrough H v y z x then h.choose else ∅
    let toW : (Fin l₁ ↪ {x // x ∈ S}) → (Fin l₁ → Assign × Finset Assign) :=
      fun f i => ((f i).1, pick (f i).1)
    have htoW_inj : Function.Injective toW := by
      intro f₁ f₂ heq
      ext i
      have hi := congrArg (fun W => (W i).1) heq
      exact hi
    have htoW_mem : ∀ f : Fin l₁ ↪ {x // x ∈ S},
        toW f ∈ Wset.filter (fun W => ∀ u ∈ witnessReqBits y W, z u = true) := by
      intro f
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro i j hij
        exact f.injective (Subtype.ext hij)
      · intro i
        have hiS := Finset.mem_filter.1 (f i).2
        have hspec := hiS.2.choose_spec
        refine ⟨hiS.1, ?_, ?_⟩
        · simp only [toW, pick, hiS.2, ↓reduceDIte]; exact hspec.1
        · simp only [toW, pick, hiS.2, ↓reduceDIte]; exact hspec.2.1
      · intro u hu
        rcases Finset.mem_biUnion.1 hu with ⟨i, _, hui⟩
        have hiS := Finset.mem_filter.1 (f i).2
        have hspec := hiS.2.choose_spec
        simp only [toW, pick, hiS.2, ↓reduceDIte] at hui
        exact hspec.2.2 u hui
    have hcard_emb :
        S.card.descFactorial l₁ ≤
          (Wset.filter (fun W => ∀ u ∈ witnessReqBits y W, z u = true)).card := by
      calc
        S.card.descFactorial l₁ = Fintype.card (Fin l₁ ↪ {x // x ∈ S}) := by
          rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
        _ ≤ (Wset.filter (fun W => ∀ u ∈ witnessReqBits y W, z u = true)).card := by
          have h := Finset.card_le_card_of_injOn
            (s := (Finset.univ : Finset (Fin l₁ ↪ {x // x ∈ S})))
            (t := Wset.filter (fun W => ∀ u ∈ witnessReqBits y W, z u = true)) toW
            (fun f _ => Finset.mem_coe.2 (htoW_mem f))
            (fun f₁ _ f₂ _ h => htoW_inj h)
          simpa using h
    have hNact_eq :
        Nact z = ((Wset.filter (fun W => ∀ u ∈ witnessReqBits y W, z u = true)).card : ℝ) := by
      dsimp [Nact]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      by_cases h : ∀ u ∈ witnessReqBits y W, z u = true
      · simp [FinDist.ind]
      · simp [h]
    change ((B₁ : ℝ) / 2) ^ l₁ ≤ Nact z
    rw [hNact_eq]
    have hB_le_S : (B₁ : ℝ) / 2 ≤ (S.card : ℝ) / 2 := by
      have : (B₁ : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard
      linarith
    calc
      ((B₁ : ℝ) / 2) ^ l₁ ≤ ((S.card : ℝ) / 2) ^ l₁ :=
        pow_le_pow_left₀ (by positivity) hB_le_S l₁
      _ ≤ (S.card.descFactorial l₁ : ℝ) := descFactorial_ge_half_pow (by omega)
      _ ≤ ((Wset.filter (fun W => ∀ u ∈ witnessReqBits y W, z u = true)).card : ℝ) := by
        exact_mod_cast hcard_emb
  have hB₁_pos_r : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.2 (by omega)
  have hthr_pos : 0 < ((B₁ : ℝ) / 2) ^ l₁ := pow_pos (by positivity) l₁
  have hmarkov := probOf_ge_le_expect_div μ Nact hNact_nn hthr_pos
  calc
    μ.probOf {z | B₁ < bitLoad H v y z}
        ≤ μ.probOf {z | ((B₁ : ℝ) / 2) ^ l₁ ≤ Nact z} := μ.probOf_mono hsub
    _ ≤ μ.expect Nact / ((B₁ : ℝ) / 2) ^ l₁ := hmarkov
    _ ≤ stepB ^ l₁ / ((B₁ : ℝ) / 2) ^ l₁ :=
      div_le_div_of_nonneg_right hExp hthr_pos.le
    _ = (2 * stepB / (B₁ : ℝ)) ^ l₁ := by
      rw [← div_pow]
      congr 1
      field_simp [hB₁_pos_r.ne']

end LoadBound

section TalagrandPart

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

lemma isValidCert_empty (H : MatchingHostSpec Res Assign) (v : Res) (B₁ : ℕ)
    (z : Assign → Bool) :
    IsValidCert H v B₁ z ∅ := by
  refine ⟨by simp, by simp, by simp, fun y => by simp⟩

lemma exists_optimal_cert (H : MatchingHostSpec Res Assign) (v : Res) (B₁ : ℕ)
    (z : Assign → Bool) :
    ∃ C : Finset (Assign × Finset Assign),
      IsValidCert H v B₁ z C ∧ C.card = maxBlockedCert H v B₁ z := by
  classical
  let S := Finset.univ.filter (fun C : Finset (Assign × Finset Assign) => IsValidCert H v B₁ z C)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, isValidCert_empty H v B₁ z⟩⟩
  obtain ⟨C, hCS, hCeq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  exact ⟨C, (Finset.mem_filter.1 hCS).2, hCeq.symm⟩

lemma card_le_maxBlockedCert_of_isValidCert {H : MatchingHostSpec Res Assign} {v : Res} {B₁ : ℕ}
    {z : Assign → Bool} {C : Finset (Assign × Finset Assign)} (hC : IsValidCert H v B₁ z C) :
    C.card ≤ maxBlockedCert H v B₁ z := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC⟩)

lemma maxBlockedCert_le_blocked_card (H : MatchingHostSpec Res Assign) (v : Res) (B₁ : ℕ)
    (z : Assign → Bool) :
    maxBlockedCert H v B₁ z ≤ (blockedCands H v z).card := by
  classical
  obtain ⟨C, hC, hCcard⟩ := exists_optimal_cert H v B₁ z
  rw [← hCcard]
  have hmaps : Set.MapsTo Prod.fst (C : Set (Assign × Finset Assign))
      ((blockedCands H v z : Finset Assign) : Set Assign) := by
    intro p hp
    have hpC : p ∈ C := Finset.mem_coe.1 hp
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hC.1 p hpC).1, ?_⟩)
    intro hunb
    exact hunb p.2 (hC.1 p hpC).2 (hC.2.1 p hpC)
  have hinj : Set.InjOn Prod.fst (C : Set (Assign × Finset Assign)) := fun p₁ hp₁ p₂ hp₂ h =>
    hC.2.2.1 p₁ (Finset.mem_coe.1 hp₁) p₂ (Finset.mem_coe.1 hp₂) h
  exact Finset.card_le_card_of_injOn Prod.fst hmaps hinj

lemma blocked_card_le_maxBlockedCert_of_load_le (H : MatchingHostSpec Res Assign)
    (v : Res) (B₁ : ℕ) (z : Assign → Bool)
    (hload : ∀ y ∈ visibleBits H v, bitLoad H v y z ≤ B₁) :
    (blockedCands H v z).card ≤ maxBlockedCert H v B₁ z := by
  classical
  let Blk := blockedCands H v z
  have hblk_ex : ∀ x ∈ Blk, ∃ O ∈ obstructions H v x, ∀ u ∈ O, z u = true := by
    intro x hx
    have hnot := (Finset.mem_filter.1 hx).2
    dsimp [IsUnblocked] at hnot
    push Not at hnot
    exact hnot
  let pickO : Assign → Finset Assign := fun x =>
    if h : x ∈ Blk then (hblk_ex x h).choose else ∅
  let C : Finset (Assign × Finset Assign) := Blk.image (fun x => (x, pickO x))
  have hCvalid : IsValidCert H v B₁ z C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.1 hp with ⟨x, hx, rfl⟩
      have hsp := (hblk_ex x hx).choose_spec
      refine ⟨(Finset.mem_filter.1 hx).1, ?_⟩
      simp only [pickO, hx, ↓reduceDIte]; exact hsp.1
    · intro p hp u hu
      rcases Finset.mem_image.1 hp with ⟨x, hx, rfl⟩
      have hsp := (hblk_ex x hx).choose_spec
      simp only [pickO, hx, ↓reduceDIte] at hu
      exact hsp.2 u hu
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.1 hp₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨x₂, _, rfl⟩
      dsimp only at heq
      subst heq
      rfl
    · intro y
      by_cases hy : y ∈ visibleBits H v
      · have hmaps : Set.MapsTo Prod.fst ((C.filter (fun p => y ∈ p.2)) : Set (Assign × Finset Assign))
            (((H.assignsAt v).filter (fun x => HasWitnessThrough H v y z x) : Finset Assign) :
              Set Assign) := by
          intro p hp
          rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp) with ⟨hpC, hyp⟩
          rcases Finset.mem_image.1 hpC with ⟨x, hx, rfl⟩
          have hsp := (hblk_ex x hx).choose_spec
          simp only [pickO, hx, ↓reduceDIte] at hyp
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, ?_⟩)
          exact ⟨(hblk_ex x hx).choose, hsp.1, hyp, fun u hu => hsp.2 u (Finset.mem_erase.1 hu).2⟩
        have hinj : Set.InjOn Prod.fst ((C.filter (fun p => y ∈ p.2)) : Set (Assign × Finset Assign)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp₁)).1 with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp₂)).1 with ⟨x₂, _, rfl⟩
          dsimp only at heq; subst heq; rfl
        exact (Finset.card_le_card_of_injOn Prod.fst hmaps hinj).trans (hload y hy)
      · have hempty : C.filter (fun p => y ∈ p.2) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpC, hyp⟩
          rcases Finset.mem_image.1 hpC with ⟨x, hx, rfl⟩
          have hsp := (hblk_ex x hx).choose_spec
          simp only [pickO, hx, ↓reduceDIte] at hyp
          apply hy
          exact Finset.mem_biUnion.2 ⟨x, (Finset.mem_filter.1 hx).1,
            Finset.mem_biUnion.2 ⟨(hblk_ex x hx).choose, hsp.1, hyp⟩⟩
        simp [hempty]
  have hCcard : Blk.card = C.card := by
    symm
    exact Finset.card_image_of_injective Blk (fun x₁ x₂ h => congrArg Prod.fst h)
  rw [hCcard]
  exact card_le_maxBlockedCert_of_isValidCert hCvalid

/-- Talagrand upper tail on `maxBlockedCert H v B₁`:
`Pr(X > (1 - π_leg / 4) * n) ≤ ((2 - π_leg) / π_leg) * exp (- π_leg ^ 2 * n / (64 * B₁ * ℓ))`. -/
lemma probOf_maxBlockedCert_gt_le (cal : MetaCalendar) {D Q : ℕ}
    (hD1 : 1 ≤ D) (hD : 2 * cal.K ≤ D) (hKd : cal.K ≤ cal.d D)
    (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {v : Res} (hn_pos : 1 ≤ H.resDeg v) {B₁ : ℕ} (hB₁_pos : 1 ≤ B₁) :
    (constBernoulliProd (ι := Assign) ((cal.K : ℝ) / (Q : ℝ))
      (cal.K_div_Q_nonneg Q) (cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd)).probOf
      {z | (1 - piLeg cal / 4) * (H.resDeg v : ℝ) < (maxBlockedCert H v B₁ z : ℝ)} ≤
      ((2 - piLeg cal) / piLeg cal) *
        Real.exp (- (piLeg cal) ^ 2 * (H.resDeg v : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) := by
  classical
  let q₀ : ℝ := (cal.K : ℝ) / (Q : ℝ)
  let μ := constBernoulliProd (ι := Assign) q₀ (cal.K_div_Q_nonneg Q)
    (cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd)
  let n : ℕ := H.resDeg v
  let π := piLeg cal
  have hπ_pos : 0 < π := piLeg_pos cal
  have hπ_le1 : π ≤ 1 := piLeg_le_one cal
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hB₁_pos_r : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.2 (by omega)
  have hℓ_pos_r : (0 : ℝ) < (cal.hp.ℓ : ℝ) := Nat.cast_pos.2 (by have := cal.hp.hℓ; omega)
  let X : (Assign → Bool) → ℝ := fun z => (maxBlockedCert H v B₁ z : ℝ)
  -- Step 1: `E[X] ≤ (1 - π) * n`
  have hEX : μ.expect X ≤ (1 - π) * (n : ℝ) := by
    have hpt : ∀ z, X z ≤
        ∑ x ∈ H.assignsAt v, FinDist.ind {z' : Assign → Bool | ¬ IsUnblocked H v x z'} z := by
      intro z
      have h1 : X z ≤ ((blockedCands H v z).card : ℝ) :=
        Nat.cast_le.2 (maxBlockedCert_le_blocked_card H v B₁ z)
      have h2 : ((blockedCands H v z).card : ℝ) =
          ∑ x ∈ H.assignsAt v, FinDist.ind {z' : Assign → Bool | ¬ IsUnblocked H v x z'} z := by
        dsimp [blockedCands]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : ¬ IsUnblocked H v x z <;> simp [h]
      linarith
    calc
      μ.expect X ≤ μ.expect (fun z =>
          ∑ x ∈ H.assignsAt v, FinDist.ind {z' : Assign → Bool | ¬ IsUnblocked H v x z'} z) :=
        μ.expect_mono hpt
      _ = ∑ x ∈ H.assignsAt v, μ.probOf {z' : Assign → Bool | ¬ IsUnblocked H v x z'} := by
        rw [μ.expect_sum]
        refine Finset.sum_congr rfl fun x _ => μ.expect_ind _
      _ ≤ ∑ _x ∈ H.assignsAt v, (1 - π) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hcomp : {z' : Assign → Bool | ¬ IsUnblocked H v x z'} =
            ({z' : Assign → Bool | IsUnblocked H v x z'})ᶜ := rfl
        rw [hcomp, μ.probOf_compl]
        have hpi := probOf_isUnblocked_ge_piLeg cal hD hKd H hHyp v x
        linarith
      _ = (1 - π) * (n : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        dsimp [n, MatchingHostSpec.resDeg]
        ring
  -- Step 2: Markov lower bound on `A₀ = {z | X z ≤ (1 - π / 2) * n}`
  let A₀ : Finset (Assign → Bool) := Finset.univ.filter (fun z => X z ≤ (1 - π / 2) * (n : ℝ))
  have hA₀_prob : π / (2 - π) ≤ μ.probOf (A₀ : Set (Assign → Bool)) := by
    have hthr_pos : 0 < (1 - π / 2) * (n : ℝ) := mul_pos (by linarith) hn_pos_r
    have hcompl : (A₀ : Set (Assign → Bool))ᶜ = {z | (1 - π / 2) * (n : ℝ) < X z} := by
      ext z
      simp [A₀]
    have hmk := probOf_gt_le_expect_div μ X (fun z => Nat.cast_nonneg _) hthr_pos
    have hcompl_le : μ.probOf (A₀ : Set (Assign → Bool))ᶜ ≤ (1 - π) / (1 - π / 2) := by
      rw [hcompl]
      calc
        μ.probOf {z | (1 - π / 2) * (n : ℝ) < X z}
            ≤ μ.expect X / ((1 - π / 2) * (n : ℝ)) := hmk
        _ ≤ ((1 - π) * (n : ℝ)) / ((1 - π / 2) * (n : ℝ)) :=
            div_le_div_of_nonneg_right hEX hthr_pos.le
        _ = (1 - π) / (1 - π / 2) := by field_simp [hn_pos_r.ne']
    rw [μ.probOf_compl] at hcompl_le
    have h2π : 0 < 2 - π := by linarith
    have h1π2 : 0 < 1 - π / 2 := by linarith
    have halg : 1 - (1 - π) / (1 - π / 2) = π / (2 - π) := by
      field_simp [h2π.ne', h1π2.ne']
      ring
    linarith
  have hA₀_pos : 0 < μ.probOf (A₀ : Set (Assign → Bool)) :=
    lt_of_lt_of_le (div_pos hπ_pos (by linarith)) hA₀_prob
  -- Step 3: Certificate-form binary Talagrand
  let B : Set (Assign → Bool) := {z | (1 - π / 4) * (n : ℝ) < X z}
  let denom : ℝ := Real.sqrt ((B₁ : ℝ) * (cal.hp.ℓ : ℝ) * (n : ℝ))
  have hprod_pos : 0 < (B₁ : ℝ) * (cal.hp.ℓ : ℝ) * (n : ℝ) := by positivity
  have hdenom_pos : 0 < denom := Real.sqrt_pos.2 hprod_pos
  let u : ℝ := π * (n : ℝ) / (4 * denom)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have htal := talagrand_cert_tail
    (fun _ : Assign => FinDist.bernoulli q₀ (cal.K_div_Q_nonneg Q)
      (cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd))
    A₀ B hA₀_pos hu0 (by
      intro z hz
      obtain ⟨C, hCvalid, hCcard⟩ := exists_optimal_cert H v B₁ z
      let a : Assign → ℕ := fun y => (C.filter (fun p => y ∈ p.2)).card
      let w : Assign → ℝ := fun y => (a y : ℝ) / denom
      refine ⟨w, fun y => by dsimp [w]; positivity, ?_, ?_⟩
      · -- `∑ y, (w y) ^ 2 ≤ 1`
        have ha_le : ∀ y, (a y : ℝ) ≤ (B₁ : ℝ) := fun y => by
          exact_mod_cast hCvalid.2.2.2 y
        have hC_le_n : C.card ≤ n := by
          have h1 := maxBlockedCert_le_blocked_card H v B₁ z
          rw [← hCcard] at h1
          exact h1.trans (Finset.card_filter_le (H.assignsAt v) _)
        have hsum_a : ∑ y : Assign, (a y : ℝ) ≤ (cal.hp.ℓ : ℝ) * (n : ℝ) := by
          have hnat : ∑ y : Assign, a y = ∑ p ∈ C, p.2.card := by
            calc
              ∑ y : Assign, a y
                  = ∑ y : Assign, ∑ p ∈ C, if y ∈ p.2 then 1 else 0 := by
                    refine Finset.sum_congr rfl fun y _ => ?_
                    dsimp [a]
                    rw [Finset.card_filter]
              _ = ∑ p ∈ C, ∑ y : Assign, if y ∈ p.2 then 1 else 0 := Finset.sum_comm
              _ = ∑ p ∈ C, p.2.card := by
                    refine Finset.sum_congr rfl fun p _ => by simp
          have hnat_le : ∑ p ∈ C, p.2.card ≤ C.card * cal.hp.ℓ := by
            calc
              ∑ p ∈ C, p.2.card ≤ ∑ _p ∈ C, cal.hp.ℓ := by
                refine Finset.sum_le_sum fun p hp => ?_
                exact (obstruction_card_bounds hHyp (hCvalid.1 p hp).2).2.trans (Nat.sub_le _ _)
              _ = C.card * cal.hp.ℓ := by simp
          have htot : ∑ y : Assign, a y ≤ n * cal.hp.ℓ := by
            rw [hnat]
            exact hnat_le.trans (Nat.mul_le_mul_right _ hC_le_n)
          have htot_r : ∑ y : Assign, (a y : ℝ) ≤ (n : ℝ) * (cal.hp.ℓ : ℝ) := by
            exact_mod_cast htot
          linarith
        have hsum_sq : ∑ y : Assign, (a y : ℝ) ^ 2 ≤ (B₁ : ℝ) * (cal.hp.ℓ : ℝ) * (n : ℝ) := by
          calc
            ∑ y : Assign, (a y : ℝ) ^ 2 = ∑ y : Assign, (a y : ℝ) * (a y : ℝ) := by
              refine Finset.sum_congr rfl fun y _ => sq _
            _ ≤ ∑ y : Assign, (B₁ : ℝ) * (a y : ℝ) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (ha_le y) (Nat.cast_nonneg _)
            _ = (B₁ : ℝ) * ∑ y : Assign, (a y : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ (B₁ : ℝ) * ((cal.hp.ℓ : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_a hB₁_pos_r.le
            _ = (B₁ : ℝ) * (cal.hp.ℓ : ℝ) * (n : ℝ) := by ring
        calc
          ∑ y : Assign, (w y) ^ 2
              = (∑ y : Assign, (a y : ℝ) ^ 2) / denom ^ 2 := by
                dsimp [w]
                simp_rw [div_pow]
                rw [← Finset.sum_div]
          _ = (∑ y : Assign, (a y : ℝ) ^ 2) / ((B₁ : ℝ) * (cal.hp.ℓ : ℝ) * (n : ℝ)) := by
                rw [Real.sq_sqrt hprod_pos.le]
          _ ≤ 1 := (div_le_one hprod_pos).2 hsum_sq
      · -- Separation from every `z' ∈ A₀`
        intro z' hz'
        have hz'_le : X z' ≤ (1 - π / 2) * (n : ℝ) := (Finset.mem_filter.1 hz').2
        let Csurv : Finset (Assign × Finset Assign) :=
          C.filter (fun p => ∀ y ∈ p.2, z' y = true)
        have hCsurv_valid : IsValidCert H v B₁ z' Csurv := by
          refine ⟨fun p hp => hCvalid.1 p (Finset.mem_filter.1 hp).1,
            fun p hp => (Finset.mem_filter.1 hp).2,
            fun p₁ hp₁ p₂ hp₂ => hCvalid.2.2.1 p₁ (Finset.mem_filter.1 hp₁).1
              p₂ (Finset.mem_filter.1 hp₂).1,
            fun y => (Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.filter_subset _ C))).trans (hCvalid.2.2.2 y)⟩
        have hCsurv_le : (Csurv.card : ℝ) ≤ (1 - π / 2) * (n : ℝ) :=
          (Nat.cast_le.2 (card_le_maxBlockedCert_of_isValidCert hCsurv_valid)).trans hz'_le
        let Cdest := C \ Csurv
        have hCdest_card : π * (n : ℝ) / 4 ≤ (Cdest.card : ℝ) := by
          have hsub : Csurv ⊆ C := Finset.filter_subset _ C
          have hadd : Cdest.card + Csurv.card = C.card := Finset.card_sdiff_add_card_eq_card hsub
          have hCgt : (1 - π / 4) * (n : ℝ) < (C.card : ℝ) := by
            simpa [B, X, hCcard] using hz
          have hadd_r : (Cdest.card : ℝ) + (Csurv.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hadd
          linarith
        have hdest_le : (Cdest.card : ℝ) ≤ ∑ y : Assign, if z y ≠ z' y then (a y : ℝ) else 0 := by
          have h1 : ∀ p ∈ Cdest,
              (1 : ℝ) ≤ ∑ y : Assign, if y ∈ p.2 ∧ z y ≠ z' y then (1 : ℝ) else 0 := by
            intro p hp
            rcases Finset.mem_sdiff.1 hp with ⟨hpC, hpns⟩
            have hnot : ¬ ∀ y ∈ p.2, z' y = true := fun hall =>
              hpns (Finset.mem_filter.2 ⟨hpC, hall⟩)
            push Not at hnot
            rcases hnot with ⟨y₀, hy₀p, hy₀f⟩
            have hzy₀ : z y₀ = true := hCvalid.2.1 p hpC y₀ hy₀p
            have hne : z y₀ ≠ z' y₀ := fun h => hy₀f (h.symm.trans hzy₀)
            calc
              (1 : ℝ) = (if y₀ ∈ p.2 ∧ z y₀ ≠ z' y₀ then (1 : ℝ) else 0) := by
                have hcond : y₀ ∈ p.2 ∧ z y₀ ≠ z' y₀ := ⟨hy₀p, hne⟩
                rw [ite_eq_left_iff.2 (fun h => absurd hcond h)]
              _ ≤ ∑ y : Assign, if y ∈ p.2 ∧ z y ≠ z' y then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun y : Assign => if y ∈ p.2 ∧ z y ≠ z' y then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ y₀)
          calc
            (Cdest.card : ℝ) = ∑ _p ∈ Cdest, (1 : ℝ) := by simp
            _ ≤ ∑ p ∈ Cdest, ∑ y : Assign, if y ∈ p.2 ∧ z y ≠ z' y then (1 : ℝ) else 0 :=
              Finset.sum_le_sum h1
            _ ≤ ∑ p ∈ C, ∑ y : Assign, if y ∈ p.2 ∧ z y ≠ z' y then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            _ = ∑ y : Assign, ∑ p ∈ C, if y ∈ p.2 ∧ z y ≠ z' y then (1 : ℝ) else 0 :=
              Finset.sum_comm
            _ = ∑ y : Assign, if z y ≠ z' y then (a y : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hne : z y ≠ z' y
              · rw [ite_eq_left_iff.2 (fun h => absurd hne h)]
                dsimp [a]
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun p _ => by
                  by_cases hp2 : y ∈ p.2 <;> simp [hp2, hne]
              · rw [ite_eq_right_iff.2 (fun h => absurd h hne)]
                refine Finset.sum_eq_zero fun p _ => ?_
                have hf : ¬ (y ∈ p.2 ∧ z y ≠ z' y) := fun h => hne h.2
                rw [ite_eq_right_iff.2 (fun h => absurd h hf)]
        have hdiv :
            ∑ y : Assign, (if z y ≠ z' y then w y else 0) =
              (∑ y : Assign, if z y ≠ z' y then (a y : ℝ) else 0) / denom := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => by
            dsimp [w]; split_ifs <;> simp
        rw [hdiv]
        have hu_eq : u = (π * (n : ℝ) / 4) / denom := by dsimp [u]; ring
        rw [hu_eq]
        exact div_le_div_of_nonneg_right (hCdest_card.trans hdest_le) hdenom_pos.le)
  have hu_sq : - u ^ 2 / 4 = - π ^ 2 * (n : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ)) := by
    dsimp [u]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hprod_pos.le]
    field_simp [hB₁_pos_r.ne', hℓ_pos_r.ne', hn_pos_r.ne']
    ring
  rw [hu_sq] at htal
  have hinv_le : 1 / μ.probOf (A₀ : Set (Assign → Bool)) ≤ (2 - π) / π := by
    rw [one_div]
    calc
      (μ.probOf (A₀ : Set (Assign → Bool)))⁻¹ ≤ (π / (2 - π))⁻¹ :=
        inv_anti₀ (div_pos hπ_pos (by linarith)) hA₀_prob
      _ = (2 - π) / π := inv_div _ _
  calc
    μ.probOf B ≤ Real.exp (- π ^ 2 * (n : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) /
        μ.probOf (A₀ : Set (Assign → Bool)) := htal
    _ = (1 / μ.probOf (A₀ : Set (Assign → Bool))) *
        Real.exp (- π ^ 2 * (n : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) := by ring
    _ ≤ ((2 - π) / π) *
        Real.exp (- π ^ 2 * (n : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) :=
      mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le

end TalagrandPart

section MainPartB

private lemma partB_badTal_le (cal : MetaCalendar) {c : ℝ} (hc : 0 < c)
    {D Q : ℕ} (hD1 : 1 ≤ D) (h2K : 2 * cal.K ≤ D) (hKd : cal.K ≤ cal.d D)
    {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {v : Res} (hdeg : c * (Q : ℝ) ≤ (H.resDeg v : ℝ)) (hn_pos : 1 ≤ H.resDeg v)
    {B₁ : ℕ} (hB₁_pos : 1 ≤ B₁) (hB₁_le_two : (B₁ : ℝ) ≤ 2 * (D : ℝ) ^ (1 - cal.hp.β / 2))
    (htal_tail : ((2 - piLeg cal) / piLeg cal) *
      Real.exp (- ((piLeg cal) ^ 2 * c / (128 * (cal.hp.ℓ : ℝ))) * (D : ℝ) ^ (cal.hp.β / 2)) ≤
      (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal))) :
    (constBernoulliProd (ι := Assign) ((cal.K : ℝ) / (Q : ℝ))
      (cal.K_div_Q_nonneg Q) (cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd)).probOf
      {z | (1 - piLeg cal / 4) * (H.resDeg v : ℝ) < (maxBlockedCert H v B₁ z : ℝ)} ≤
      (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := by
  let π := piLeg cal
  have hπ_pos : 0 < π := piLeg_pos cal
  have hπ_le1 : π ≤ 1 := piLeg_le_one cal
  let C_tal : ℝ := (2 - π) / π
  have hC_tal_pos : 0 < C_tal := div_pos (by linarith) hπ_pos
  let c_tal : ℝ := π ^ 2 * c / (128 * (cal.hp.ℓ : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hB₁_pos_r : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.2 (by omega)
  have hℓ_pos_r : (0 : ℝ) < (cal.hp.ℓ : ℝ) := Nat.cast_pos.2 (by have := cal.hp.hℓ; omega)
  have hc_tal_pos : 0 < c_tal := div_pos (mul_pos (sq_pos_of_pos hπ_pos) hc) (mul_pos (by norm_num) hℓ_pos_r)
  have htal := probOf_maxBlockedCert_gt_le cal hD1 h2K hKd H hHyp hn_pos hB₁_pos
  have hexp_cmp :
      Real.exp (- π ^ 2 * (H.resDeg v : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) ≤
        Real.exp (- c_tal * (D : ℝ) ^ (cal.hp.β / 2)) := by
    refine Real.exp_le_exp.2 ?_
    have hDQ : (D : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hHyp.H1_Q_ge
    have hnv : c * (D : ℝ) ≤ (H.resDeg v : ℝ) := (mul_le_mul_of_nonneg_left hDQ hc.le).trans hdeg
    have hden_pos : 0 < 64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ) :=
      mul_pos (mul_pos (by norm_num) hB₁_pos_r) hℓ_pos_r
    have hdiv_ge :
        c_tal * (D : ℝ) ^ (cal.hp.β / 2) ≤
          π ^ 2 * (H.resDeg v : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ)) := by
      rw [le_div_iff₀ hden_pos]
      have hrpow_id : (D : ℝ) ^ (cal.hp.β / 2) * (D : ℝ) ^ (1 - cal.hp.β / 2) = (D : ℝ) := by
        rw [← Real.rpow_add hD_pos]
        have : cal.hp.β / 2 + (1 - cal.hp.β / 2) = 1 := by ring
        rw [this, Real.rpow_one]
      calc
        c_tal * (D : ℝ) ^ (cal.hp.β / 2) * (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))
            ≤ c_tal * (D : ℝ) ^ (cal.hp.β / 2) *
                (64 * (2 * (D : ℝ) ^ (1 - cal.hp.β / 2)) * (cal.hp.ℓ : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc_tal_pos.le (Real.rpow_nonneg hD_pos.le _))
              refine mul_le_mul_of_nonneg_right ?_ hℓ_pos_r.le
              exact mul_le_mul_of_nonneg_left hB₁_le_two (by norm_num)
        _ = (c_tal * 128 * (cal.hp.ℓ : ℝ)) *
              ((D : ℝ) ^ (cal.hp.β / 2) * (D : ℝ) ^ (1 - cal.hp.β / 2)) := by ring
        _ = (π ^ 2 * c) * (D : ℝ) := by
              rw [hrpow_id]; dsimp [c_tal]; field_simp [hℓ_pos_r.ne']
        _ = π ^ 2 * (c * (D : ℝ)) := by ring
        _ ≤ π ^ 2 * (H.resDeg v : ℝ) := mul_le_mul_of_nonneg_left hnv (sq_nonneg π)
    have hneg_eq :
        - π ^ 2 * (H.resDeg v : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ)) =
          - (π ^ 2 * (H.resDeg v : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) := by ring
    rw [hneg_eq, neg_mul]
    exact neg_le_neg hdiv_ge
  calc
    (constBernoulliProd (ι := Assign) ((cal.K : ℝ) / (Q : ℝ))
        (cal.K_div_Q_nonneg Q) (cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd)).probOf
        {z | (1 - π / 4) * (H.resDeg v : ℝ) < (maxBlockedCert H v B₁ z : ℝ)}
        ≤ C_tal * Real.exp (- π ^ 2 * (H.resDeg v : ℝ) / (64 * (B₁ : ℝ) * (cal.hp.ℓ : ℝ))) := htal
    _ ≤ C_tal * Real.exp (- c_tal * (D : ℝ) ^ (cal.hp.β / 2)) :=
        mul_le_mul_of_nonneg_left hexp_cmp hC_tal_pos.le
    _ ≤ (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := htal_tail

/-- **Theorem 1(b) (Prefix legality at every blank round)**:
Uniform threshold `D_leg cal c` guaranteeing that for every one-job host and job `v` with
`d_v ≥ c Q`, except with probability `≤ exp(-D ^ (kappaLeg cal))`, at least `sigmaLeg cal c * Q`
original choices at `v` are simultaneously individually legal at every round `i ≤ cal.R` at which
`v` is vacant. -/
theorem exists_D_leg_partB (cal : MetaCalendar) (c : ℝ) (hc : 0 < c) :
    ∃ D_leg : ℕ, 1 ≤ D_leg ∧
      ∀ (D Q : ℕ) (_hD : D_leg ≤ D)
        {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
        (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
        (hD1 : 1 ≤ D) (hKd : cal.K ≤ cal.d D)
        (proc : NibbleProcess cal D Q hD1 hHyp.H1_Q_ge hKd H),
        letI := proc.instF
        let μ := prodDist proc.dist
        let M : ℕ → (∀ x, proc.Tape x) → Finset Assign := fun i ω =>
          nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (proc.tapeSample ω))
            (proc.tapeRaw ω) (proc.tapeKeep ω) i
        H.IsOneJob →
        ∀ v ∈ H.targets, c * (Q : ℝ) ≤ (H.resDeg v : ℝ) →
          μ.probOf {ω | ¬ ∃ S : Finset Assign,
            S ⊆ H.assignsAt v ∧ sigmaLeg cal c * (Q : ℝ) ≤ (S.card : ℝ) ∧
            ∀ i ≤ cal.R, v ∈ H.vac (M i ω) → ∀ x ∈ S, H.IsIndivLegal (M i ω) x} ≤
            Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := by
  -- Set up asymptotic exponents and constants
  set α_l : ℝ := cal.hp.β / (10 * (cal.hp.ℓ : ℝ) + 10)
  have hα_l_pos : 0 < α_l := div_pos cal.hp.hβ0 (by positivity)
  have hκ_pos : 0 < kappaLeg cal := kappaLeg_pos cal
  have hκ_lt_αl : kappaLeg cal < α_l := by
    have h1 : kappaLeg cal ≤ cal.hp.β / (20 * (cal.hp.ℓ : ℝ) + 20) := min_le_left _ _
    have h2 : cal.hp.β / (20 * (cal.hp.ℓ : ℝ) + 20) < α_l := by
      dsimp [α_l]
      have hden : (0 : ℝ) < 10 * (cal.hp.ℓ : ℝ) + 10 := by positivity
      have hβ : 0 < cal.hp.β := cal.hp.hβ0
      have hrew : cal.hp.β / (20 * (cal.hp.ℓ : ℝ) + 20) = (1 / 2) * (cal.hp.β / (10 * (cal.hp.ℓ : ℝ) + 10)) := by
        field_simp [hden.ne']
        ring
      rw [hrew]
      linarith [div_pos hβ hden]
    exact lt_of_le_of_lt h1 h2
  have hκ_lt_β2 : kappaLeg cal < cal.hp.β / 2 := by
    have h1 : kappaLeg cal ≤ cal.hp.β / 4 := min_le_right _ _
    linarith [cal.hp.hβ0]
  have h1mβ2_pos : 0 < 1 - cal.hp.β / 2 := by linarith [cal.hp.hβ1]
  have hgap_pos : 0 < cal.hp.β / 2 - (cal.hp.ℓ : ℝ) * α_l := by
    dsimp [α_l]
    have hden : (0 : ℝ) < 10 * (cal.hp.ℓ : ℝ) + 10 := by positivity
    have hfrac : (cal.hp.ℓ : ℝ) / (10 * (cal.hp.ℓ : ℝ) + 10) < 1 / 10 := by
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 10)]
      linarith
    have hmul : (cal.hp.ℓ : ℝ) * (cal.hp.β / (10 * (cal.hp.ℓ : ℝ) + 10)) < cal.hp.β / 10 := by
      have hrew : (cal.hp.ℓ : ℝ) * (cal.hp.β / (10 * (cal.hp.ℓ : ℝ) + 10)) =
          ((cal.hp.ℓ : ℝ) / (10 * (cal.hp.ℓ : ℝ) + 10)) * cal.hp.β := by ring
      rw [hrew]
      have := mul_lt_mul_of_pos_right hfrac cal.hp.hβ0
      linarith
    linarith [cal.hp.hβ0]
  -- Thresholds
  obtain ⟨D₁, hD₁, hfl_l₁⟩ := exists_floor_rpow_ge_half hα_l_pos
  obtain ⟨D₂, hD₂, hce_B₁⟩ := exists_ceil_rpow_le_two h1mβ2_pos
  obtain ⟨D₃, hD₃, hl₁_ge1⟩ := exists_nat_rpow_ge hα_l_pos 2
  have hB_vs_l_exp : 0 < (1 - cal.hp.β / 2) - α_l := by
    have h1 : α_l ≤ cal.hp.β / 20 := by
      dsimp [α_l]
      have hℓ2 : (2 : ℝ) ≤ (cal.hp.ℓ : ℝ) := by exact_mod_cast cal.hp.hℓ
      have hden : (20 : ℝ) ≤ 10 * (cal.hp.ℓ : ℝ) + 10 := by linarith
      exact div_le_div_of_nonneg_left cal.hp.hβ0.le (by norm_num) hden
    linarith [cal.hp.hβ1, cal.hp.hβ0]
  obtain ⟨D₄, hD₄, hB₁_ge_2l₁⟩ := exists_nat_rpow_ge hB_vs_l_exp 2
  let C_ext : ℝ := (cal.hp.s : ℝ) + 1 + (cal.hp.ℓ : ℝ) ^ 2 * (cal.K : ℝ) ^ cal.hp.ℓ
  let C_rat : ℝ := 4 * C_ext * ((2 + cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ
  obtain ⟨D₅, hD₅, hrat_le⟩ := exists_nat_rpow_ge hgap_pos C_rat
  let C_vis : ℝ := cal.hp.C₀ * ((cal.hp.s : ℝ) * cal.hp.C₀ + (cal.hp.ℓ : ℝ) ^ 2 * cal.hp.Γ)
  have hC_vis_pos : 0 < C_vis := by
    dsimp [C_vis]; have := cal.hp.hC₀; have := cal.hp.hΓ; have := cal.hp.hs; positivity
  have hlog2_pos : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨D₆, hD₆, hload_tail⟩ := exists_poly_mul_exp_neg_le_scaled
    hC_vis_pos hlog2_pos (by norm_num : (0 : ℝ) < 1 / 2) (cal.hp.ℓ + 1) hκ_pos hκ_lt_αl
  let π := piLeg cal
  have hπ_pos : 0 < π := piLeg_pos cal
  have hπ_le1 : π ≤ 1 := piLeg_le_one cal
  let C_tal : ℝ := (2 - π) / π
  have hC_tal_pos : 0 < C_tal := div_pos (by linarith) hπ_pos
  let c_tal : ℝ := π ^ 2 * c / (128 * (cal.hp.ℓ : ℝ))
  have hc_tal_pos : 0 < c_tal := by
    dsimp [c_tal]; have : (0 : ℝ) < (cal.hp.ℓ : ℝ) := Nat.cast_pos.2 (by have := cal.hp.hℓ; omega)
    positivity
  obtain ⟨D₇, hD₇, htal_tail⟩ := exists_poly_mul_exp_neg_le_scaled
    hC_tal_pos hc_tal_pos (by norm_num : (0 : ℝ) < 1 / 2) 0 hκ_pos hκ_lt_β2
  let D₈ : ℕ := max (2 * cal.K) (Nat.ceil (1 / c) + 1)
  let D_leg : ℕ := max (max (max D₁ D₂) (max D₃ D₄)) (max (max D₅ D₆) (max D₇ D₈))
  have hD_leg_pos : 1 ≤ D_leg :=
    le_trans hD₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨D_leg, hD_leg_pos, ?_⟩
  intro D Q hD Res Assign _ _ _ _ H hHyp hD1 hKd proc
  let _ := proc.instF
  intro μ M _hOneJob v hv hdeg
  classical
  have hD_D1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD_D2 : D₂ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD_D3 : D₃ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hD_D4 : D₄ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hD_D5 : D₅ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD))
  have hD_D6 : D₆ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD))
  have hD_D7 : D₇ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have hD_D8 : D₈ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have h2K_le : 2 * cal.K ≤ D := le_trans (le_max_left _ _) hD_D8
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  -- Set up `B₁`, `l₁`, and raw-mark pushforward
  let B₁ : ℕ := Nat.ceil ((D : ℝ) ^ (1 - cal.hp.β / 2))
  let l₁ : ℕ := Nat.floor ((D : ℝ) ^ α_l)
  have hB₁_ge_rpow : (D : ℝ) ^ (1 - cal.hp.β / 2) ≤ (B₁ : ℝ) := Nat.le_ceil _
  have hB₁_pos : 1 ≤ B₁ := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 - cal.hp.β / 2) := Real.one_le_rpow hD_ge1 h1mβ2_pos.le
    exact_mod_cast h1.trans hB₁_ge_rpow
  have hB₁_le_two : (B₁ : ℝ) ≤ 2 * (D : ℝ) ^ (1 - cal.hp.β / 2) := hce_B₁ D hD_D2
  have hl₁_ge_half : (1 / 2 : ℝ) * (D : ℝ) ^ α_l ≤ (l₁ : ℝ) := hfl_l₁ D hD_D1
  have hl₁_le_rpow : (l₁ : ℝ) ≤ (D : ℝ) ^ α_l := Nat.floor_le (by positivity)
  have h2l₁_le_B₁ : 2 * l₁ ≤ B₁ := by
    have h1 : (2 : ℝ) ≤ (D : ℝ) ^ ((1 - cal.hp.β / 2) - α_l) := hB₁_ge_2l₁ D hD_D4
    have h2 : 2 * (D : ℝ) ^ α_l ≤ (D : ℝ) ^ (1 - cal.hp.β / 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hD_pos.le α_l)
      have hadd : (D : ℝ) ^ ((1 - cal.hp.β / 2) - α_l) * (D : ℝ) ^ α_l =
          (D : ℝ) ^ (1 - cal.hp.β / 2) := by
        rw [← Real.rpow_add hD_pos]; ring_nf
      linarith
    have h3 : (2 * l₁ : ℝ) ≤ (B₁ : ℝ) := by linarith
    exact_mod_cast h3
  have hn_pos : 1 ≤ H.resDeg v := by
    have hD_c : 1 / c < (D : ℝ) := by
      have h1 : Nat.ceil (1 / c) + 1 ≤ D := le_trans (le_max_right _ _) hD_D8
      have h2 : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (1 / c) : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast h1
      linarith
    have hDQ : (D : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hHyp.H1_Q_ge
    have hcQ : 1 < c * (Q : ℝ) := by
      have h1 : 1 < c * (D : ℝ) := by
        have := (div_lt_iff₀ hc).1 hD_c
        linarith
      nlinarith
    have hnr : (1 : ℝ) ≤ (H.resDeg v : ℝ) := by linarith
    exact_mod_cast hnr
  -- Reduce to raw-mark probability space `μ_mark`
  let q₀ : ℝ := (cal.K : ℝ) / (Q : ℝ)
  let μ_mark := constBernoulliProd (ι := Assign) q₀ (cal.K_div_Q_nonneg Q)
    (cal.K_div_Q_le_one hD1 hHyp.H1_Q_ge hKd)
  let markOf : (∀ x, proc.Tape x) → (Assign → Bool) :=
    fun ω x => proc.tapeSample ω x && (proc.tapeRaw ω x).isSome
  let BadLoad : Set (Assign → Bool) := {z | ∃ y ∈ visibleBits H v, B₁ < bitLoad H v y z}
  let BadTal : Set (Assign → Bool) :=
    {z | (1 - π / 4) * (H.resDeg v : ℝ) < (maxBlockedCert H v B₁ z : ℝ)}
  have hsub_omega :
      {ω | ¬ ∃ S : Finset Assign,
          S ⊆ H.assignsAt v ∧ sigmaLeg cal c * (Q : ℝ) ≤ (S.card : ℝ) ∧
          ∀ i ≤ cal.R, v ∈ H.vac (M i ω) → ∀ x ∈ S, H.IsIndivLegal (M i ω) x} ⊆
        {ω | markOf ω ∈ BadLoad ∪ BadTal} := by
    intro ω hω
    by_contra hgood
    have hload_ok : ∀ y ∈ visibleBits H v, bitLoad H v y (markOf ω) ≤ B₁ := by
      intro y hy
      by_contra hgt
      push Not at hgt
      exact hgood (Or.inl ⟨y, hy, hgt⟩)
    have htal_ok : (maxBlockedCert H v B₁ (markOf ω) : ℝ) ≤ (1 - π / 4) * (H.resDeg v : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact hgood (Or.inr hgt)
    let Blk := blockedCands H v (markOf ω)
    let S := (H.assignsAt v).filter (fun x => IsUnblocked H v x (markOf ω))
    have hBlk_le : (Blk.card : ℝ) ≤ (1 - π / 4) * (H.resDeg v : ℝ) :=
      (Nat.cast_le.2 (blocked_card_le_maxBlockedCert_of_load_le H v B₁ (markOf ω) hload_ok)).trans
        htal_ok
    have hpart : S.card + Blk.card = H.resDeg v := by
      have hdisj : Disjoint S Blk := by
        rw [Finset.disjoint_left]
        intro x hxS hxB
        exact (Finset.mem_filter.1 hxB).2 (Finset.mem_filter.1 hxS).2
      have hun : S ∪ Blk = H.assignsAt v := by
        ext x
        simp only [S, Blk, blockedCands, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun]
      rfl
    have hScard : sigmaLeg cal c * (Q : ℝ) ≤ (S.card : ℝ) := by
      have hpart_r : (S.card : ℝ) + (Blk.card : ℝ) = (H.resDeg v : ℝ) := by exact_mod_cast hpart
      have h1 : (π / 4) * (H.resDeg v : ℝ) ≤ (S.card : ℝ) := by linarith
      have h2 : (π / 4) * (c * (Q : ℝ)) ≤ (π / 4) * (H.resDeg v : ℝ) :=
        mul_le_mul_of_nonneg_left hdeg (by positivity)
      have heq : (π / 4) * (c * (Q : ℝ)) = sigmaLeg cal c * (Q : ℝ) := by
        dsimp [sigmaLeg, π]; ring
      linarith
    apply hω
    refine ⟨S, Finset.filter_subset _ _, hScard, fun i hi hvac x hxS => ?_⟩
    have hunb : IsUnblocked H v x (markOf ω) := (Finset.mem_filter.1 hxS).2
    have hCF : H.IsConflictFree (M i ω) := proc.M_conflictFree i ω hi
    have hmark : ∀ y ∈ M i ω, markOf ω y = true := fun y hy => by
      have hm := proc.M_selected_marked i ω hi y hy
      simp [markOf, hm.1, hm.2]
    exact isIndivLegal_of_isUnblocked hCF hvac hmark hunb
  have hprob_reduce :
      μ.probOf {ω | ¬ ∃ S : Finset Assign,
          S ⊆ H.assignsAt v ∧ sigmaLeg cal c * (Q : ℝ) ≤ (S.card : ℝ) ∧
          ∀ i ≤ cal.R, v ∈ H.vac (M i ω) → ∀ x ∈ S, H.IsIndivLegal (M i ω) x} ≤
        μ_mark.probOf BadLoad + μ_mark.probOf BadTal := by
    calc
      μ.probOf _ ≤ μ.probOf {ω | markOf ω ∈ BadLoad ∪ BadTal} := μ.probOf_mono hsub_omega
      _ = μ_mark.probOf (BadLoad ∪ BadTal) := proc.mark_marginal (BadLoad ∪ BadTal)
      _ ≤ μ_mark.probOf BadLoad + μ_mark.probOf BadTal := μ_mark.probOf_union_le _ _
  -- Bound `μ_mark.probOf BadLoad ≤ (1 / 2) * exp (- D ^ kappaLeg)`
  have hBadLoad_le : μ_mark.probOf BadLoad ≤ (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := by
    have hbi : BadLoad = ⋃ y ∈ visibleBits H v, {z | B₁ < bitLoad H v y z} := by
      ext z; simp [BadLoad]
    rw [hbi]
    have hsingle : ∀ y ∈ visibleBits H v,
        μ_mark.probOf {z | B₁ < bitLoad H v y z} ≤ Real.exp (- (Real.log 2 / 2) * (D : ℝ) ^ α_l) := by
      intro y hy
      rcases Finset.mem_biUnion.1 hy with ⟨x, hx, hyx⟩
      rcases Finset.mem_biUnion.1 hyx with ⟨O, hO, hyO⟩
      have hvy : v ∉ H.res y := obstruction_not_mem_res hHyp hx hO hyO
      have htail := probOf_bitLoad_gt_le cal hD1 hKd H hHyp hv hvy hB₁_pos h2l₁_le_B₁
      let stepB : ℝ := C_ext * ((2 + l₁ * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ (1 - cal.hp.β)
      have hratio_le_half : 2 * stepB / (B₁ : ℝ) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ (D : ℝ) ^ α_l := hl₁_ge1 D hD_D3
        have h2l : ((2 + l₁ * cal.hp.ℓ : ℕ) : ℝ) ≤ ((2 + cal.hp.ℓ : ℕ) : ℝ) * (D : ℝ) ^ α_l := by
          push_cast
          have hℓ0 : (0 : ℝ) ≤ (cal.hp.ℓ : ℝ) := Nat.cast_nonneg _
          nlinarith [hl₁_le_rpow]
        have hpow_l :
            ((2 + l₁ * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ ≤
              ((2 + cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) := by
          calc
            ((2 + l₁ * cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ
                ≤ (((2 + cal.hp.ℓ : ℕ) : ℝ) * (D : ℝ) ^ α_l) ^ cal.hp.ℓ :=
              pow_le_pow_left₀ (by positivity) h2l _
            _ = ((2 + cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * ((D : ℝ) ^ α_l) ^ cal.hp.ℓ := mul_pow _ _ _
            _ = ((2 + cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ * (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) := by
              rw [← Real.rpow_natCast ((D : ℝ) ^ α_l), ← Real.rpow_mul hD_pos.le, mul_comm α_l]
        have hB₁_pos_r : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.2 (by omega)
        have hgap := hrat_le D hD_D5
        rw [div_le_iff₀ hB₁_pos_r]
        have hprod :
            (D : ℝ) ^ (cal.hp.β / 2 - (cal.hp.ℓ : ℝ) * α_l) *
              (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β) =
            (D : ℝ) ^ (1 - cal.hp.β / 2) := by
          rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
          congr 1; ring
        have hCext_nn : 0 ≤ C_ext := by dsimp [C_ext]; positivity
        calc
          2 * stepB
              ≤ 2 * (C_ext * (((2 + cal.hp.ℓ : ℕ) : ℝ) ^ cal.hp.ℓ *
                  (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l)) * (D : ℝ) ^ (1 - cal.hp.β)) := by
                dsimp [stepB]; gcongr
          _ = (1 / 2) * C_rat * (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β) := by
                dsimp [C_rat]; ring
          _ ≤ (1 / 2) * (D : ℝ) ^ (cal.hp.β / 2 - (cal.hp.ℓ : ℝ) * α_l) *
                (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β) := by
                have hmul1 : (1 / 2 : ℝ) * C_rat ≤
                    (1 / 2 : ℝ) * (D : ℝ) ^ (cal.hp.β / 2 - (cal.hp.ℓ : ℝ) * α_l) :=
                  mul_le_mul_of_nonneg_left hgap (by norm_num)
                have hnn : 0 ≤ (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β) := by
                  positivity
                calc
                  (1 / 2 : ℝ) * C_rat * (D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β)
                      = ((1 / 2 : ℝ) * C_rat) * ((D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β)) := by
                        ring
                  _ ≤ ((1 / 2 : ℝ) * (D : ℝ) ^ (cal.hp.β / 2 - (cal.hp.ℓ : ℝ) * α_l)) *
                        ((D : ℝ) ^ ((cal.hp.ℓ : ℝ) * α_l) * (D : ℝ) ^ (1 - cal.hp.β)) :=
                      mul_le_mul_of_nonneg_right hmul1 hnn
                  _ = _ := by ring
          _ = (1 / 2) * (D : ℝ) ^ (1 - cal.hp.β / 2) := by
                rw [← hprod]; ring
          _ ≤ (1 / 2) * (B₁ : ℝ) := mul_le_mul_of_nonneg_left hB₁_ge_rpow (by norm_num)
      have hhalf_pow : ((1 / 2 : ℝ) ^ l₁) ≤ Real.exp (- (Real.log 2 / 2) * (D : ℝ) ^ α_l) := by
        have heq : (1 / 2 : ℝ) ^ l₁ = Real.exp (- Real.log 2 * (l₁ : ℝ)) := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) l₁,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
        rw [heq]
        refine Real.exp_le_exp.2 ?_
        have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        nlinarith [hl₁_ge_half]
      exact htail.trans ((pow_le_pow_left₀ (by dsimp [stepB, C_ext]; positivity) hratio_le_half l₁).trans hhalf_pow)
    calc
      μ_mark.probOf (⋃ y ∈ visibleBits H v, {z | B₁ < bitLoad H v y z})
          ≤ ∑ y ∈ visibleBits H v, μ_mark.probOf {z | B₁ < bitLoad H v y z} :=
        μ_mark.probOf_biUnion_le _ _
      _ ≤ ∑ _y ∈ visibleBits H v, Real.exp (- (Real.log 2 / 2) * (D : ℝ) ^ α_l) :=
        Finset.sum_le_sum hsingle
      _ = ((visibleBits H v).card : ℝ) * Real.exp (- (Real.log 2 / 2) * (D : ℝ) ^ α_l) := by simp
      _ ≤ (C_vis * (D : ℝ) ^ (cal.hp.ℓ + 1)) * Real.exp (- (Real.log 2 / 2) * (D : ℝ) ^ α_l) :=
        mul_le_mul_of_nonneg_right (card_visibleBits_le hD1 hHyp hv) (Real.exp_pos _).le
      _ ≤ (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := hload_tail D hD_D6
  -- Bound `μ_mark.probOf BadTal ≤ (1 / 2) * exp (- D ^ kappaLeg)`
  have hBadTal_le : μ_mark.probOf BadTal ≤ (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := by
    have htail_d7 := htal_tail D hD_D7
    rw [pow_zero, mul_one] at htail_d7
    exact partB_badTal_le cal hc hD1 h2K_le hKd H hHyp hdeg hn_pos hB₁_pos hB₁_le_two htail_d7
  have hsum_half :
      (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) +
        (1 / 2 : ℝ) * Real.exp (- (D : ℝ) ^ (kappaLeg cal)) =
      Real.exp (- (D : ℝ) ^ (kappaLeg cal)) := by ring
  exact hprob_reduce.trans ((add_le_add hBadLoad_le hBadTal_le).trans hsum_half.le)

end MainPartB

end CFJM.Legality
