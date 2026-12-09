import CFJM.Pruning.Locality

/-!
# Augmented Conflict Bounds and Asymptotic Helpers

Establishes the Section 2 partner degree bound (`b_* = ℓ Γ D^{1 - 2β/3}`), the augmented
one-pin `(C2)` and pair-neighborhood `(C4)/(C5)` bounds on `augConflicts H hp D`, and
elementary real-analytic threshold helpers.
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section AsymptoticHelpers

lemma exists_nat_rpow_ge (C c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → C ≤ (D : ℝ) ^ c := by
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  let B : ℝ := C' ^ (1 / c)
  refine ⟨max 1 (Nat.ceil B + 1), le_max_left _ _, fun D hD => ?_⟩
  have hBD : B ≤ (D : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hnat : Nat.ceil B + 1 ≤ D := le_trans (le_max_right _ _) hD
    have hreal : (Nat.ceil B : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ D)
    exact hceil.trans hreal
  have hpow : C' ≤ (D : ℝ) ^ c := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC'pos.le _) hBD hc.le
    rw [← Real.rpow_mul hC'pos.le, one_div_mul_cancel hc.ne', Real.rpow_one] at h
    exact h
  exact (le_max_left C 1).trans hpow

lemma log_le_rpow_div (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x ^ a / a := by
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  have hlog : Real.log (x ^ a) ≤ x ^ a - 1 := Real.log_le_sub_one_of_pos hxa
  rw [Real.log_rpow hx a] at hlog
  have hmul : a * Real.log x ≤ x ^ a := by linarith
  exact (le_div_iff₀' ha).2 hmul

lemma exp_neg_three_le_fifth : Real.exp (-3 : ℝ) ≤ (1 / 5 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h3 : (8 : ℝ) < Real.exp 3 := by
    have hpow : (8 : ℝ) < (Real.exp 1) ^ 3 := by nlinarith [sq_nonneg (Real.exp 1)]
    have heq : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have h5 : (5 : ℝ) < Real.exp 3 := by linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact (one_div_lt_one_div_of_lt (by norm_num) h5).le

lemma eventually_poly_exp_le_fifth
    (K₀ c a b : ℝ) (hK₀ : 0 ≤ K₀) (hc : 0 < c) (hb : 0 < b) (hba : b < a) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D →
      (1 + K₀ * (D : ℝ)) * Real.exp (- c * (D : ℝ) ^ a) ≤
        (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ b) := by
  have ha : 0 < a := lt_trans hb hba
  let m : ℝ := max b (a / 2)
  have hm_pos : 0 < m := lt_of_lt_of_le hb (le_max_left _ _)
  have hma : m < a := max_lt hba (half_lt_self ha)
  have ham_pos : 0 < a - m := sub_pos.2 hma
  let C₀ : ℝ := (K₀ + 4 + 2 / a) / c
  obtain ⟨N₁, _, hN₁_ge⟩ := exists_nat_rpow_ge C₀ (a - m) ham_pos
  refine ⟨max 1 N₁, le_max_left _ _, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDN₁ : N₁ ≤ D := le_trans (le_max_right _ _) hD
  have hD1_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hDm1 : (1 : ℝ) ≤ (D : ℝ) ^ m := Real.one_le_rpow hD1_real hm_pos.le
  have hDm0 : 0 ≤ (D : ℝ) ^ m := le_trans zero_le_one hDm1
  have hDb_le : (D : ℝ) ^ b ≤ (D : ℝ) ^ m :=
    Real.rpow_le_rpow_of_exponent_le hD1_real (le_max_left _ _)
  have hlog_le : Real.log (D : ℝ) ≤ (2 / a) * (D : ℝ) ^ m := by
    have h1 := log_le_rpow_div (a / 2) (half_pos ha) hDpos
    have h2 : (D : ℝ) ^ (a / 2) / (a / 2) = (2 / a) * (D : ℝ) ^ (a / 2) := by ring
    have h3 : (D : ℝ) ^ (a / 2) ≤ (D : ℝ) ^ m :=
      Real.rpow_le_rpow_of_exponent_le hD1_real (le_max_right _ _)
    calc
      Real.log (D : ℝ) ≤ (2 / a) * (D : ℝ) ^ (a / 2) := h1.trans_eq h2
      _ ≤ (2 / a) * (D : ℝ) ^ m := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hK3 : K₀ + 3 ≤ (K₀ + 3) * (D : ℝ) ^ m := by
    calc
      K₀ + 3 = (K₀ + 3) * 1 := by ring
      _ ≤ (K₀ + 3) * (D : ℝ) ^ m := mul_le_mul_of_nonneg_left hDm1 (by linarith)
  have hsum_le : K₀ + 3 + Real.log (D : ℝ) + (D : ℝ) ^ b ≤
      (K₀ + 4 + 2 / a) * (D : ℝ) ^ m := by linarith
  have hcD : (K₀ + 4 + 2 / a) * (D : ℝ) ^ m ≤ c * (D : ℝ) ^ a := by
    have hC0 : C₀ ≤ (D : ℝ) ^ (a - m) := hN₁_ge D hDN₁
    have hmul : K₀ + 4 + 2 / a ≤ c * (D : ℝ) ^ (a - m) := by
      have := mul_le_mul_of_nonneg_left hC0 hc.le
      have hcC0 : c * C₀ = K₀ + 4 + 2 / a := by
        dsimp [C₀]; rw [mul_div_cancel₀ _ hc.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul hDm0
    have hexp_eq : (D : ℝ) ^ (a - m) * (D : ℝ) ^ m = (D : ℝ) ^ a := by
      rw [← Real.rpow_add hDpos, sub_add_cancel]
    calc
      (K₀ + 4 + 2 / a) * (D : ℝ) ^ m ≤ c * (D : ℝ) ^ (a - m) * (D : ℝ) ^ m := hmul2
      _ = c * ((D : ℝ) ^ (a - m) * (D : ℝ) ^ m) := by ring
      _ = c * (D : ℝ) ^ a := by rw [hexp_eq]
  have hexp_arg : K₀ + Real.log (D : ℝ) - c * (D : ℝ) ^ a ≤ -3 - (D : ℝ) ^ b := by linarith
  have hpoly : 1 + K₀ * (D : ℝ) ≤ Real.exp (K₀ + Real.log (D : ℝ)) := by
    have hK0_exp : 1 + K₀ ≤ Real.exp K₀ := by
      have := Real.add_one_le_exp K₀
      linarith
    have h1 : 1 + K₀ * (D : ℝ) ≤ (1 + K₀) * (D : ℝ) := by nlinarith
    have h2 : (1 + K₀) * (D : ℝ) ≤ Real.exp K₀ * Real.exp (Real.log (D : ℝ)) := by
      rw [Real.exp_log hDpos]
      exact mul_le_mul_of_nonneg_right hK0_exp hDpos.le
    rw [← Real.exp_add] at h2
    exact h1.trans h2
  calc
    (1 + K₀ * (D : ℝ)) * Real.exp (- c * (D : ℝ) ^ a)
      ≤ Real.exp (K₀ + Real.log (D : ℝ)) * Real.exp (- c * (D : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (K₀ + Real.log (D : ℝ) - c * (D : ℝ) ^ a) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-3 - (D : ℝ) ^ b) := Real.exp_le_exp.2 hexp_arg
    _ = Real.exp (-3 : ℝ) * Real.exp (- (D : ℝ) ^ b) := by
        rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_right exp_neg_three_le_fifth (Real.exp_pos _).le

lemma one_le_d (cal : MetaCalendar) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ cal.d D := by
  unfold MetaCalendar.d
  refine Nat.le_floor ?_
  have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  simpa using Real.one_le_rpow h1 cal.ν_pos.le

lemma d_le_rpow_ν (cal : MetaCalendar) (D : ℕ) : (cal.d D : ℝ) ≤ (D : ℝ) ^ cal.ν := by
  unfold MetaCalendar.d
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg D) _)

lemma eventually_half_rpow_le_d (cal : MetaCalendar) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → (1 / 2 : ℝ) * (D : ℝ) ^ cal.ν ≤ (cal.d D : ℝ) := by
  obtain ⟨N, hN, hge⟩ := exists_nat_rpow_ge (2 : ℝ) cal.ν cal.ν_pos
  refine ⟨N, hN, fun D hD => ?_⟩
  have h2 : (2 : ℝ) ≤ (D : ℝ) ^ cal.ν := hge D hD
  have hfloor : (D : ℝ) ^ cal.ν - 1 < (cal.d D : ℝ) := by
    unfold MetaCalendar.d
    exact Nat.sub_one_lt_floor ((D : ℝ) ^ cal.ν)
  linarith

lemma card_powersetCard_le_pow {α : Type*} (S : Finset α) (k : ℕ) :
    (S.powersetCard k).card ≤ S.card ^ k := by
  rw [Finset.card_powersetCard]
  have h1 : S.card.choose k ≤ S.card.descFactorial k := by
    have hfac : S.card.descFactorial k = k.factorial * S.card.choose k :=
      Nat.descFactorial_eq_factorial_mul_choose S.card k
    have hpos : 1 ≤ k.factorial := Nat.factorial_pos k
    calc
      S.card.choose k = 1 * S.card.choose k := (Nat.one_mul _).symm
      _ ≤ k.factorial * S.card.choose k := Nat.mul_le_mul_right _ hpos
      _ = S.card.descFactorial k := hfac.symm
  exact h1.trans (Nat.descFactorial_le_pow S.card k)

end AsymptoticHelpers

section AugmentedConflictBounds

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

lemma resDeg_le_Q {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) (v : Res) :
    H.resDeg v ≤ Q := by
  by_cases hv : v ∈ H.targets
  · exact (hHyp.H1_target_deg v hv).2
  · exact (hHyp.H1_other_deg v hv).trans hHyp.H1_Q_ge

lemma card_assignsAt_le_Q {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) (v : Res) :
    (H.assignsAt v).card ≤ Q :=
  resDeg_le_Q hHyp v

/-- Partners of `x` in `H` at parameters `(hp, D)`. -/
noncomputable def partnersOf (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x : Assign) : Finset Assign := by
  classical
  exact Finset.univ.filter (fun y => arePartners H hp D x y)

lemma mem_partnersOf_iff (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x y : Assign) :
    y ∈ partnersOf H hp D x ↔ arePartners H hp D x y := by
  classical
  simp [partnersOf]

/-- Augmented pair-conflict neighborhood of `x`. -/
noncomputable def augPairNbrs (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x : Assign) : Finset Assign := by
  classical
  exact Finset.univ.filter (fun y => y ≠ x ∧ ({x, y} : Finset Assign) ∈ augConflicts H hp D)

lemma mem_augPairNbrs_iff (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x y : Assign) :
    y ∈ augPairNbrs H hp D x ↔ y ≠ x ∧ ({x, y} : Finset Assign) ∈ augConflicts H hp D := by
  classical
  simp [augPairNbrs]

lemma augPairNbrs_eq_union (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x : Assign) :
    augPairNbrs H hp D x = H.pairNbrs x ∪ partnersOf H hp D x := by
  classical
  ext y
  simp only [mem_augPairNbrs_iff, Finset.mem_union, MatchingHostSpec.pairNbrs,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_partnersOf_iff, augConflicts,
    pair_mem_partnerPairs_iff]
  constructor
  · rintro ⟨hne, horig | hpart⟩
    · exact Or.inl ⟨hne, horig⟩
    · exact Or.inr hpart
  · rintro (⟨hne, horig⟩ | hpart)
    · exact ⟨hne, Or.inl horig⟩
    · exact ⟨hpart.1.symm, Or.inr hpart⟩

lemma augConflicts_card_bounds {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) {C : Finset Assign} (hC : C ∈ augConflicts H hp D) :
    2 ≤ C.card ∧ C.card ≤ hp.ℓ := by
  rcases Finset.mem_union.1 hC with horig | hpart
  · exact (hHyp.C1_matching C horig).2
  · rw [mem_partnerPairs_iff] at hpart
    rcases hpart with ⟨x, y, hxy, rfl⟩
    rw [Finset.card_pair hxy.1]
    exact ⟨le_rfl, hp.hℓ⟩

lemma augConflicts_mem_conflictsOfSize_of_three_le
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {C : Finset Assign} (hC : C ∈ augConflicts H hp D) (h3 : 3 ≤ C.card) :
    C ∈ H.conflictsOfSize C.card := by
  rcases Finset.mem_union.1 hC with horig | hpart
  · exact Finset.mem_filter.2 ⟨horig, rfl⟩
  · rw [mem_partnerPairs_iff] at hpart
    rcases hpart with ⟨x, y, hxy, rfl⟩
    rw [Finset.card_pair hxy.1] at h3
    omega

/-- Double-counting bound: `|partnersOf H hp D x| ≤ ℓ * Γ * D^{1 - 2β/3}`. -/
lemma card_partnersOf_le {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hD : 1 ≤ D) (hHyp : H.SatisfiesHypotheses hp D Q) (x : Assign) :
    ((partnersOf H hp D x).card : ℝ) ≤
      (hp.ℓ : ℝ) * hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3) := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsub : partnersOf H hp D x ⊆
      (Finset.Ico 2 hp.ℓ).biUnion (fun j =>
        Finset.univ.filter (fun y =>
          y ≠ x ∧ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) < ((H.link j x ∩ H.link j y).card : ℝ))) := by
    intro y hy
    rcases (mem_partnersOf_iff H hp D x y).1 hy with ⟨hne, j, hj, hlt⟩
    exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.symm, hlt⟩⟩
  have hj_bound : ∀ j ∈ Finset.Ico 2 hp.ℓ,
      ((Finset.univ.filter (fun y =>
        y ≠ x ∧ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) < ((H.link j x ∩ H.link j y).card : ℝ))).card : ℝ) ≤
        hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3) := by
    intro j hj
    rcases Finset.mem_Ico.1 hj with ⟨hj2, hjl⟩
    let Sj := Finset.univ.filter (fun y : Assign =>
      y ≠ x ∧ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) < ((H.link j x ∩ H.link j y).card : ℝ))
    have hlink_card : ((H.link j x).card : ℝ) ≤ hp.Γ * (D : ℝ) ^ j := by
      have hle : (H.link j x).card ≤ H.pinDeg (j + 1) {x} := by
        unfold MatchingHostSpec.link MatchingHostSpec.pinDeg
        refine Finset.card_image_le.trans (Finset.card_le_card ?_)
        intro C hC
        rw [Finset.mem_filter] at hC ⊢
        exact ⟨hC.1, Finset.singleton_subset_iff.2 hC.2⟩
      have hc2 := hHyp.C2_one_pin (j + 1) (by omega) (by omega) x
      simpa [Nat.add_sub_cancel] using (Nat.cast_le.2 hle).trans hc2
    have hP_ext : ∀ P ∈ H.link j x,
        ((Sj.filter (fun y => P ∈ H.link j y)).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β) := by
      intro P hP
      rw [MatchingHostSpec.link, Finset.mem_image] at hP
      rcases hP with ⟨C₀, hC₀, rfl⟩
      rcases Finset.mem_filter.1 hC₀ with ⟨hC₀_sz, hxC₀⟩
      have hC₀_card : C₀.card = j + 1 := (Finset.mem_filter.1 hC₀_sz).2
      have hPcard : (C₀.erase x).card = j := by
        rw [Finset.card_erase_of_mem hxC₀, hC₀_card]
        omega
      let T := Sj.filter (fun y => C₀.erase x ∈ H.link j y)
      have hinj : T.card ≤ H.pinDeg (j + 1) (C₀.erase x) := by
        let target := (H.conflictsOfSize (j + 1)).filter (fun C => C₀.erase x ⊆ C)
        have hmap : ∀ y ∈ T, insert y (C₀.erase x) ∈ target ∧ y ∉ C₀.erase x := by
          intro y hy
          have hPy : C₀.erase x ∈ H.link j y := (Finset.mem_filter.1 hy).2
          rw [MatchingHostSpec.link, Finset.mem_image] at hPy
          rcases hPy with ⟨Cy, hCy, hCy_eq⟩
          rcases Finset.mem_filter.1 hCy with ⟨hCy_sz, hyCy⟩
          have hy_notP : y ∉ C₀.erase x := by
            rw [← hCy_eq]
            exact Finset.notMem_erase y Cy
          have hCy_ins : insert y (C₀.erase x) = Cy := by
            rw [← hCy_eq, Finset.insert_erase hyCy]
          refine ⟨Finset.mem_filter.2 ⟨hCy_ins.symm ▸ hCy_sz, ?_⟩, hy_notP⟩
          exact Finset.subset_insert y (C₀.erase x)
        have hle_img : T.card ≤ (T.image (fun y => insert y (C₀.erase x))).card := by
          rw [Finset.card_image_of_injOn]
          intro y₁ hy₁ y₂ hy₂ hEq
          have h1not := (hmap y₁ hy₁).2
          have h2not := (hmap y₂ hy₂).2
          dsimp only at hEq
          have hmem : y₁ ∈ insert y₂ (C₀.erase x) := hEq ▸ Finset.mem_insert_self y₁ _
          rcases Finset.mem_insert.1 hmem with rfl | hmemP
          · rfl
          · exact absurd hmemP h1not
        have hsub_t : T.image (fun y => insert y (C₀.erase x)) ⊆ target := by
          intro C hC
          rcases Finset.mem_image.1 hC with ⟨y, hy, rfl⟩
          exact (hmap y hy).1
        exact hle_img.trans (Finset.card_le_card hsub_t)
      have hc3 := hHyp.C3_multi_pin (j + 1) (by omega) (by omega) j hj2 (by omega) (C₀.erase x) hPcard
      have hcast_eq : (((j + 1 - j : ℕ) : ℝ) - hp.β) = 1 - hp.β := by
        have : j + 1 - j = 1 := by omega
        rw [this]; norm_num
      rw [hcast_eq] at hc3
      exact (Nat.cast_le.2 hinj).trans hc3
    have hlow : (Sj.card : ℝ) * (D : ℝ) ^ ((j : ℝ) - hp.β / 3) ≤
        ∑ y ∈ Sj, ((H.link j x ∩ H.link j y).card : ℝ) := by
      calc
        (Sj.card : ℝ) * (D : ℝ) ^ ((j : ℝ) - hp.β / 3)
            = ∑ _y ∈ Sj, (D : ℝ) ^ ((j : ℝ) - hp.β / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Sj, ((H.link j x ∩ H.link j y).card : ℝ) := by
              refine Finset.sum_le_sum fun y hy => ?_
              exact ((Finset.mem_filter.1 hy).2.2).le
    have hdouble : ∑ y ∈ Sj, ((H.link j x ∩ H.link j y).card : ℝ) =
        ∑ P ∈ H.link j x, ((Sj.filter (fun y => P ∈ H.link j y)).card : ℝ) := by
      have hnat : ∑ y ∈ Sj, (H.link j x ∩ H.link j y).card =
          ∑ P ∈ H.link j x, (Sj.filter (fun y => P ∈ H.link j y)).card := by
        calc
          ∑ y ∈ Sj, (H.link j x ∩ H.link j y).card
              = ∑ y ∈ Sj, ∑ P ∈ H.link j x, if P ∈ H.link j y then 1 else 0 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [← Finset.card_filter]
                rfl
          _ = ∑ P ∈ H.link j x, ∑ y ∈ Sj, if P ∈ H.link j y then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ P ∈ H.link j x, (Sj.filter (fun y => P ∈ H.link j y)).card := by
                refine Finset.sum_congr rfl fun P _ => ?_
                rw [Finset.card_filter]
      exact_mod_cast hnat
    have hup : ∑ P ∈ H.link j x, ((Sj.filter (fun y => P ∈ H.link j y)).card : ℝ) ≤
        hp.Γ * (D : ℝ) ^ j * (D : ℝ) ^ (1 - hp.β) := by
      calc
        ∑ P ∈ H.link j x, ((Sj.filter (fun y => P ∈ H.link j y)).card : ℝ)
            ≤ ∑ _P ∈ H.link j x, (D : ℝ) ^ (1 - hp.β) := Finset.sum_le_sum hP_ext
        _ = ((H.link j x).card : ℝ) * (D : ℝ) ^ (1 - hp.β) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (hp.Γ * (D : ℝ) ^ j) * (D : ℝ) ^ (1 - hp.β) :=
              mul_le_mul_of_nonneg_right hlink_card (Real.rpow_nonneg hDpos.le _)
    have hcomb : (Sj.card : ℝ) * (D : ℝ) ^ ((j : ℝ) - hp.β / 3) ≤
        hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3) * (D : ℝ) ^ ((j : ℝ) - hp.β / 3) := by
      have hrhs : hp.Γ * (D : ℝ) ^ j * (D : ℝ) ^ (1 - hp.β) =
          hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3) * (D : ℝ) ^ ((j : ℝ) - hp.β / 3) := by
        rw [← Real.rpow_natCast (D : ℝ) j, mul_assoc, ← Real.rpow_add hDpos,
          mul_assoc, ← Real.rpow_add hDpos]
        congr 2
        ring
      exact (hlow.trans (hdouble.trans_le hup)).trans_eq hrhs
    exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hDpos _)
  calc
    ((partnersOf H hp D x).card : ℝ)
        ≤ (((Finset.Ico 2 hp.ℓ).biUnion (fun j =>
            Finset.univ.filter (fun y =>
              y ≠ x ∧ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) <
                ((H.link j x ∩ H.link j y).card : ℝ)))).card : ℝ) :=
          Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ∑ j ∈ Finset.Ico 2 hp.ℓ,
          ((Finset.univ.filter (fun y =>
            y ≠ x ∧ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) <
              ((H.link j x ∩ H.link j y).card : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Ico 2 hp.ℓ, (hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3)) :=
          Finset.sum_le_sum hj_bound
    _ = ((Finset.Ico 2 hp.ℓ).card : ℝ) * (hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (hp.ℓ : ℝ) * (hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith [hp.hΓ]) (Real.rpow_nonneg hDpos.le _))
          have hcard : (Finset.Ico 2 hp.ℓ).card ≤ hp.ℓ := by rw [Nat.card_Ico]; omega
          exact_mod_cast hcard
    _ = (hp.ℓ : ℝ) * hp.Γ * (D : ℝ) ^ (1 - 2 * hp.β / 3) := by ring

/-- Uniform threshold `D_aug` above which all augmented conflict bounds `(C2), (C4), (C5)` hold. -/
lemma exists_D_aug (hp : HostParams) :
    ∃ D_aug : ℕ, 1 ≤ D_aug ∧
      ∀ (D Q : ℕ), D_aug ≤ D →
        ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res]
          [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign),
          H.SatisfiesHypotheses hp D Q →
          (∀ x : Assign,
            ((partnersOf H hp D x).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) / 3) ∧
          (∀ j ∈ Finset.Icc 2 hp.ℓ, ∀ x : Assign,
            (confDegIn (augConflicts H hp D) Finset.univ j x : ℝ) ≤
              (hp.Γ + 1) * (D : ℝ) ^ (j - 1)) ∧
          (∀ x : Assign, ∀ v : Res,
            (((augPairNbrs H hp D x).filter (fun y => v ∈ H.res y)).card : ℝ) ≤
              (D : ℝ) ^ (1 - hp.β / 2)) ∧
          (∀ x y : Assign, x ≠ y →
            ((augPairNbrs H hp D x ∩ augPairNbrs H hp D y).card : ℝ) ≤
              (D : ℝ) ^ (1 - hp.β / 2)) := by
  have hβ6 : 0 < hp.β / 6 := div_pos hp.hβ0 (by norm_num)
  have hβ2 : 0 < hp.β / 2 := div_pos hp.hβ0 (by norm_num)
  obtain ⟨N₁, hN₁, hge₁⟩ := exists_nat_rpow_ge (3 * (hp.ℓ : ℝ) * hp.Γ) (hp.β / 6) hβ6
  obtain ⟨N₂, hN₂, hge₂⟩ := exists_nat_rpow_ge (3 : ℝ) (hp.β / 2) hβ2
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun D Q hD Res Assign _ _ _ _ H hHyp => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_trans hN₁ (le_max_left _ _)) hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hpart_le : ∀ x : Assign,
      ((partnersOf H hp D x).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) / 3 := by
    intro x
    have h1 := card_partnersOf_le hD1 hHyp x
    have h2 : 3 * (hp.ℓ : ℝ) * hp.Γ ≤ (D : ℝ) ^ (hp.β / 6) := hge₁ D (le_trans (le_max_left _ _) hD)
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hDpos.le (1 - 2 * hp.β / 3))
    have hadd : (D : ℝ) ^ (hp.β / 6) * (D : ℝ) ^ (1 - 2 * hp.β / 3) = (D : ℝ) ^ (1 - hp.β / 2) := by
      rw [← Real.rpow_add hDpos]
      congr 1; ring
    rw [hadd] at hmul
    linarith
  have hDβ_le : (D : ℝ) ^ (1 - hp.β) ≤ (D : ℝ) ^ (1 - hp.β / 2) / 3 := by
    have h2 : (3 : ℝ) ≤ (D : ℝ) ^ (hp.β / 2) := hge₂ D (le_trans (le_max_right _ _) hD)
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hDpos.le (1 - hp.β))
    have hadd : (D : ℝ) ^ (hp.β / 2) * (D : ℝ) ^ (1 - hp.β) = (D : ℝ) ^ (1 - hp.β / 2) := by
      rw [← Real.rpow_add hDpos]
      congr 1; ring
    rw [hadd] at hmul
    linarith
  refine ⟨hpart_le, ?_, ?_, ?_⟩
  · intro j hj x
    classical
    rcases Finset.mem_Icc.1 hj with ⟨hj2, hjl⟩
    by_cases hj_eq : j = 2
    · subst hj_eq
      have hsub : (augConflicts H hp D).filter (fun C => C.card = 2 ∧ C ⊆ Finset.univ ∧ x ∈ C) ⊆
          (H.conflictsOfSize 2).filter (fun C => ({x} : Finset Assign) ⊆ C) ∪
            (partnersOf H hp D x).image (fun y => ({x, y} : Finset Assign)) := by
        intro C hC
        rcases Finset.mem_filter.1 hC with ⟨hCaug, hcard, _, hxC⟩
        rcases Finset.mem_union.1 hCaug with horig | hpart
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨horig, hcard⟩,
              Finset.singleton_subset_iff.2 hxC⟩)
        · rw [mem_partnerPairs_iff] at hpart
          rcases hpart with ⟨a, b, hab, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
          rcases hxC with rfl | rfl
          · exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨b, (mem_partnersOf_iff H hp D x b).2 hab, rfl⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨a, (mem_partnersOf_iff H hp D x a).2 (arePartners_symm hab),
                Finset.pair_comm x a⟩)
      have hcard_le : confDegIn (augConflicts H hp D) Finset.univ 2 x ≤
          H.pinDeg 2 {x} + (partnersOf H hp D x).card := by
        unfold confDegIn MatchingHostSpec.pinDeg
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      have hcast : (confDegIn (augConflicts H hp D) Finset.univ 2 x : ℝ) ≤
          (H.pinDeg 2 {x} : ℝ) + ((partnersOf H hp D x).card : ℝ) := by exact_mod_cast hcard_le
      have hc2 := hHyp.C2_one_pin 2 le_rfl hjl x
      have hpD : ((partnersOf H hp D x).card : ℝ) ≤ (D : ℝ) := by
        have hpow : (D : ℝ) ^ (1 - hp.β / 2) ≤ (D : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1R (by linarith [hp.hβ0])
        rw [Real.rpow_one] at hpow
        linarith [hpart_le x]
      simp only [Nat.reduceSub, pow_one] at hc2 ⊢
      linarith
    · have hj3 : 3 ≤ j := by omega
      have hsub : (augConflicts H hp D).filter (fun C => C.card = j ∧ C ⊆ Finset.univ ∧ x ∈ C) ⊆
          (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C) := by
        intro C hC
        rcases Finset.mem_filter.1 hC with ⟨hCaug, hcard, _, hxC⟩
        have hCsz := augConflicts_mem_conflictsOfSize_of_three_le hCaug (by omega)
        rw [hcard] at hCsz
        exact Finset.mem_filter.2 ⟨hCsz, Finset.singleton_subset_iff.2 hxC⟩
      have hle : (confDegIn (augConflicts H hp D) Finset.univ j x : ℝ) ≤ (H.pinDeg j {x} : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hc2 := hHyp.C2_one_pin j hj2 hjl x
      have hpow0 : 0 ≤ (D : ℝ) ^ (j - 1) := pow_nonneg hDpos.le _
      linarith
  · intro x v
    classical
    have hsub : (augPairNbrs H hp D x).filter (fun y => v ∈ H.res y) ⊆
        (H.pairNbrs x).filter (fun y => v ∈ H.res y) ∪ partnersOf H hp D x := by
      intro y hy
      rcases Finset.mem_filter.1 hy with ⟨hynbr, hyv⟩
      rw [augPairNbrs_eq_union, Finset.mem_union] at hynbr
      rcases hynbr with horig | hpart
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨horig, hyv⟩)
      · exact Finset.mem_union_right _ hpart
    have hcard : (((augPairNbrs H hp D x).filter (fun y => v ∈ H.res y)).card : ℝ) ≤
        (((H.pairNbrs x).filter (fun y => v ∈ H.res y)).card : ℝ) +
          ((partnersOf H hp D x).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc4 := hHyp.C4_pair_res x v
    linarith [hpart_le x, hDβ_le]
  · intro x y hne
    classical
    have hsub : augPairNbrs H hp D x ∩ augPairNbrs H hp D y ⊆
        (H.pairNbrs x ∩ H.pairNbrs y) ∪ (partnersOf H hp D x ∪ partnersOf H hp D y) := by
      intro z hz
      rcases Finset.mem_inter.1 hz with ⟨hzx, hzy⟩
      rw [augPairNbrs_eq_union, Finset.mem_union] at hzx hzy
      rcases hzx with hzx' | hzpx
      · rcases hzy with hzy' | hzpy
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hzx', hzy'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hzpy)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hzpx)
    have hcard : ((augPairNbrs H hp D x ∩ augPairNbrs H hp D y).card : ℝ) ≤
        ((H.pairNbrs x ∩ H.pairNbrs y).card : ℝ) +
          ((partnersOf H hp D x).card : ℝ) + ((partnersOf H hp D y).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := h1.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      have h3 : ((augPairNbrs H hp D x ∩ augPairNbrs H hp D y).card : ℝ) ≤
          ((H.pairNbrs x ∩ H.pairNbrs y).card : ℝ) +
            (((partnersOf H hp D x).card : ℝ) + ((partnersOf H hp D y).card : ℝ)) := by
        exact_mod_cast h2
      linarith
    have hc5 := hHyp.C5_pair_common x y hne
    linarith [hpart_le x, hpart_le y, hDβ_le]

end AugmentedConflictBounds

end CFJM.Pruning
