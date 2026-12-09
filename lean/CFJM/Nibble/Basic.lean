import CFJM.Contracts

/-!
# CFJM Nibble Basic Lemmas

Core unfolding lemmas, incidence-ball triangle inequalities, deterministic matching/conflict-freedom
invariants, and single-coordinate probability identities for the fixed-host synchronous nibble
defined in `CFJM.Contracts`.
-/

namespace CFJM.Nibble

open scoped BigOperators
open CFJM.SpecGate CFJM.ProbTools CFJM.Contracts

noncomputable section

theorem finDist_ext {α : Type*} [Fintype α] {μ ν : FinDist α}
    (h : ∀ a, μ.prob a = ν.prob a) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem probOf_disjoint_union {α ι : Type*} [Fintype α] (μ : FinDist α)
    (t : Finset ι) (E : ι → Set α) (hd : (t : Set ι).PairwiseDisjoint E) :
    μ.probOf (⋃ j ∈ t, E j) = ∑ j ∈ t, μ.probOf (E j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [μ.probOf_empty]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert, μ.probOf_union_eq_of_disjoint,
      ih (fun x hx y hy => hd (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy))]
    apply Set.disjoint_left.mpr
    intro ω hω hmem
    obtain ⟨j, hj, hωj⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.disjoint_left.mp (hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
      (fun eq => ha (eq ▸ hj))) hω hωj

/-! ## Calendar & Raw-Time Distribution Helpers -/

theorem exists_D_d_ge (cal : MetaCalendar) (M : ℕ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → M ≤ cal.d D := by
  refine ⟨⌈(M : ℝ) ^ cal.ν⁻¹⌉₊, fun D hD => Nat.le_floor ?_⟩
  have h := (Nat.le_ceil ((M : ℝ) ^ cal.ν⁻¹)).trans (Nat.cast_le.mpr hD)
  simpa [← Real.rpow_mul (Nat.cast_nonneg M), cal.ν_pos.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) h cal.ν_pos.le

theorem power_threshold {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → M ≤ (D : ℝ) ^ a := by
  refine ⟨⌈M ^ a⁻¹⌉₊, fun D hD => ?_⟩
  have h := (Nat.le_ceil (M ^ a⁻¹)).trans (Nat.cast_le.mpr hD)
  simpa [Real.rpow_inv_rpow hM ha.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hM _) h ha.le

theorem μ_nonneg (cal : MetaCalendar) (D : ℕ) : 0 ≤ cal.μ D := by
  dsimp [MetaCalendar.μ]; positivity

theorem τAt_bounds (cal : MetaCalendar) {i : ℕ} (hi : i ≤ cal.R) :
    0 ≤ cal.τAt i ∧ cal.τAt i ≤ cal.τ := by
  have hR : (0 : ℝ) < cal.R := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.R_pos)
  dsimp [MetaCalendar.τAt]
  exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) cal.τ_pos.le) hR.le,
    (div_le_iff₀ hR).mpr (by
      rw [mul_comm cal.τ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) cal.τ_pos.le)⟩

theorem τAt_last (cal : MetaCalendar) : cal.τAt cal.R = cal.τ := by
  have hR : (cal.R : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.R_pos)).ne'
  dsimp [MetaCalendar.τAt]
  field_simp [hR]

theorem d_le_D (cal : MetaCalendar) {D : ℕ} (hD : 1 ≤ D) : cal.d D ≤ D := by
  have h1 : (cal.d D : ℝ) ≤ (D : ℝ) ^ cal.ν := Nat.floor_le (by positivity)
  have h2 : (D : ℝ) ^ cal.ν ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD) cal.ν_lt_one.le
  exact_mod_cast (h1.trans (show (D : ℝ) ^ cal.ν ≤ (D : ℝ) by simpa using h2))

theorem one_le_K_mul_cStar (cal : MetaCalendar) : 1 ≤ (cal.K : ℝ) * cal.cStar := by
  have hc := cal.cStar_pos
  have hK := cal.K_ge_inv_cStar
  calc
    (1 : ℝ) = cal.cStar⁻¹ * cal.cStar := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ (cal.K : ℝ) * cal.cStar := mul_le_mul_of_nonneg_right hK hc.le

@[simp] theorem rawTimeDist_prob_some (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (i : Fin cal.R) : (rawTimeDist cal hKd).prob (some i) = cal.μ D := rfl

@[simp] theorem rawTimeDist_prob_none (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D) :
    (rawTimeDist cal hKd).prob none = 1 - (cal.R : ℝ) * cal.μ D := rfl

theorem rawTimeDist_probOf_some (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (s : Fin cal.R) : (rawTimeDist cal hKd).probOf {t | t = some s} = cal.μ D := by
  classical
  simp [FinDist.probOf]

theorem rawTimeDist_probOf_isSome (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D) :
    (rawTimeDist cal hKd).probOf {t | t.isSome} = (cal.R : ℝ) * cal.μ D := by
  classical
  simp [FinDist.probOf, Fintype.sum_option]

theorem rawTimeDist_probOf_isSome_eq_div (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D) :
    (rawTimeDist cal hKd).probOf {t | t.isSome} = (cal.K : ℝ) / (cal.d D : ℝ) := by
  rw [rawTimeDist_probOf_isSome, MetaCalendar.μ]
  have hR : (cal.R : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.R_pos)).ne'
  have hd : (cal.d D : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one cal.K_pos) hKd)).ne'
  field_simp [hR, hd]

theorem rawTimeDist_probOf_none (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D) :
    (rawTimeDist cal hKd).probOf {t | t = none} = 1 - (cal.K : ℝ) / (cal.d D : ℝ) := by
  have heq : {t : Option (Fin cal.R) | t = none} = {t : Option (Fin cal.R) | t.isSome}ᶜ := by
    ext t
    cases t <;> simp
  rw [heq, FinDist.probOf_compl, rawTimeDist_probOf_isSome_eq_div]

section HostBasics

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

private abbrev condCoord (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (S : Finset Assign) (x : Assign) :
    FinDist (Option (Fin cal.R) × (Fin cal.R → Bool)) :=
  (rawTimeDist cal hKd).prod
    (prodDist fun i : Fin cal.R =>
      FinDist.bernoulli (aProbClamped H confs cal D S i.1 x)
        (aProbClamped_nonneg H confs cal D S i.1 x)
        (aProbClamped_le_one H confs cal D S i.1 x))

theorem nibbleCondDist_probOf_raw_some (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (S : Finset Assign) (x : Assign) (s : Fin cal.R) :
    (nibbleCondDist H confs cal hKd S).probOf {rk | (rk x).1 = some s} = cal.μ D := by
  refine (prodDist_probOf_coord (condCoord H confs cal hKd S) x {v | v.1 = some s}).trans ?_
  exact (FinDist.prod_probOf_fst _ _ {t | t = some s}).trans (rawTimeDist_probOf_some cal hKd s)

theorem nibbleCondDist_probOf_raw_isSome (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (S : Finset Assign) (x : Assign) :
    (nibbleCondDist H confs cal hKd S).probOf {rk | (rk x).1.isSome} =
      (cal.K : ℝ) / (cal.d D : ℝ) := by
  refine (prodDist_probOf_coord (condCoord H confs cal hKd S) x {v | v.1.isSome}).trans ?_
  exact (FinDist.prod_probOf_fst _ _ {t : Option (Fin cal.R) | t.isSome}).trans
    (rawTimeDist_probOf_isSome_eq_div cal hKd)

theorem nibbleCondDist_probOf_raw_none (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (S : Finset Assign) (x : Assign) :
    (nibbleCondDist H confs cal hKd S).probOf {rk | (rk x).1 = none} =
      1 - (cal.K : ℝ) / (cal.d D : ℝ) := by
  refine (prodDist_probOf_coord (condCoord H confs cal hKd S) x {v | v.1 = none}).trans ?_
  exact (FinDist.prod_probOf_fst _ _ {t | t = none}).trans (rawTimeDist_probOf_none cal hKd)

theorem nibbleCondDist_probOf_raw_keep (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (cal : MetaCalendar) {D : ℕ} (hKd : cal.K ≤ cal.d D)
    (S : Finset Assign) (x : Assign) (s : Fin cal.R) :
    (nibbleCondDist H confs cal hKd S).probOf {rk | (rk x).1 = some s ∧ (rk x).2 s = true} =
      cal.μ D * aProbClamped H confs cal D S s.1 x := by
  refine (prodDist_probOf_coord (condCoord H confs cal hKd S) x
      ({t | t = some s} ×ˢ {v | v s = true})).trans ?_
  rw [condCoord, FinDist.prod_probOf_prod, rawTimeDist_probOf_some]
  congr 1
  exact (prodDist_probOf_coord (fun i : Fin cal.R =>
    FinDist.bernoulli (aProbClamped H confs cal D S i.1 x)
      (aProbClamped_nonneg H confs cal D S i.1 x)
      (aProbClamped_le_one H confs cal D S i.1 x)) s {true}).trans
    (FinDist.bernoulli_probOf_true _ _ _)

/-! ## Incidence & Factor Membership Helpers -/

theorem mem_activeFactorsAt_inl_iff (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (S : Finset Assign) (x : Assign) (v : Res) :
    Sum.inl v ∈ activeFactorsAt H confs S x ↔ v ∈ H.res x := by
  classical
  simp [activeFactorsAt]

theorem mem_activeFactorsAt_inr_iff (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (S : Finset Assign) (x : Assign) (C : Finset Assign) :
    Sum.inr C ∈ activeFactorsAt H confs S x ↔ C ∈ confs ∧ C ⊆ S ∧ x ∈ C := by
  classical
  simp [activeFactorsAt]

theorem incMeets_iff_mem_activeFactorsAt (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (S : Finset Assign) (x : Assign) (h : Factor Res Assign) :
    IncMeets H confs S x h ↔ x ∈ S ∧ h ∈ activeFactorsAt H confs S x := by
  cases h with
  | inl v => simp [IncMeets, mem_activeFactorsAt_inl_iff]
  | inr C => simp [IncMeets, mem_activeFactorsAt_inr_iff]

theorem mem_factorMembers_inl_iff (H : MatchingHostSpec Res Assign) (S : Finset Assign)
    (v : Res) (y : Assign) :
    y ∈ factorMembers H S (Sum.inl v) ↔ y ∈ S ∧ v ∈ H.res y := by
  simp [factorMembers]

theorem mem_factorMembers_inr_iff (H : MatchingHostSpec Res Assign) (S : Finset Assign)
    (C : Finset Assign) (y : Assign) :
    y ∈ factorMembers H S (Sum.inr C) ↔ y ∈ C ∧ y ∈ S := by
  simp [factorMembers]

theorem mem_factorMembers_of_active (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (S : Finset Assign) {x y : Assign} {h : Factor Res Assign}
    (hh : h ∈ activeFactorsAt H confs S x) (hy : y ∈ factorMembers H S h) :
    y ∈ S ∧ h ∈ activeFactorsAt H confs S y := by
  cases h with
  | inl v =>
    rw [mem_factorMembers_inl_iff] at hy
    exact ⟨hy.1, (mem_activeFactorsAt_inl_iff H confs S y v).2 hy.2⟩
  | inr C =>
    rw [mem_activeFactorsAt_inr_iff] at hh
    rw [mem_factorMembers_inr_iff] at hy
    exact ⟨hy.2, (mem_activeFactorsAt_inr_iff H confs S y C).2 ⟨hh.1, hh.2.1, hy.1⟩⟩

theorem incMeets_of_mem_factorMembers (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) (S : Finset Assign) {x y : Assign} {h : Factor Res Assign}
    (hh : h ∈ activeFactorsAt H confs S x) (hy : y ∈ factorMembers H S h) :
    IncMeets H confs S y h :=
  (incMeets_iff_mem_activeFactorsAt H confs S y h).2 (mem_factorMembers_of_active H confs S hh hy)

theorem augConflicts_card_bounds (H : MatchingHostSpec Res Assign) {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) {C : Finset Assign}
    (hC : C ∈ augConflicts H hp D) : 2 ≤ C.card ∧ C.card ≤ hp.ℓ := by
  classical
  rcases Finset.mem_union.1 hC with horig | hpart
  · have hm := hHyp.C1_matching C horig
    exact ⟨hm.2.1, hm.2.2⟩
  · rcases Finset.mem_image.1 hpart with ⟨⟨x, y⟩, hxy, rfl⟩
    have hne : x ≠ y := (Finset.mem_filter.1 hxy).2.1
    rw [Finset.card_pair hne]
    exact ⟨le_rfl, hp.hℓ⟩

/-! ## Original Incidence-Ball (`assignBall`) Helpers -/

theorem assignAdj_symm (H : MatchingHostSpec Res Assign) {x y : Assign}
    (h : H.AssignAdj x y) : H.AssignAdj y x := by
  rcases h with hdis | ⟨C, hC, hx, hy⟩
  · exact Or.inl (fun hd => hdis hd.symm)
  · exact Or.inr ⟨C, hC, hy, hx⟩

theorem mem_assignBall_self (H : MatchingHostSpec Res Assign) (x : Assign) :
    ∀ r : ℕ, x ∈ H.assignBall x r
  | 0 => Finset.mem_singleton_self x
  | r + 1 => by
      classical
      change x ∈ H.assignBall x r ∪ _
      exact Finset.mem_union_left _ (mem_assignBall_self H x r)

theorem assignBall_mono (H : MatchingHostSpec Res Assign) (x : Assign) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : H.assignBall x r₁ ⊆ H.assignBall x r₂ := by
  induction hr with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
      intro y hy
      classical
      change y ∈ H.assignBall x m ∪ _
      exact Finset.mem_union_left _ (ih hy)

theorem assignBall_step (H : MatchingHostSpec Res Assign) {x z y : Assign} {r : ℕ}
    (hz : z ∈ H.assignBall x r) (hadj : H.AssignAdj z y) :
    y ∈ H.assignBall x (r + 1) := by
  classical
  change y ∈ H.assignBall x r ∪ Finset.univ.filter (fun w => ∃ u ∈ H.assignBall x r, H.AssignAdj u w)
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hz, hadj⟩)

theorem assignBall_trans (H : MatchingHostSpec Res Assign) {x y z : Assign} {r₁ r₂ : ℕ}
    (hxy : y ∈ H.assignBall x r₁) (hyz : z ∈ H.assignBall y r₂) :
    z ∈ H.assignBall x (r₁ + r₂) := by
  induction r₂ generalizing z with
  | zero =>
      have heq : z = y := Finset.mem_singleton.1 hyz
      subst heq
      simpa using hxy
  | succ m ih =>
      classical
      change z ∈ H.assignBall y m ∪
        Finset.univ.filter (fun w => ∃ u ∈ H.assignBall y m, H.AssignAdj u w) at hyz
      rcases Finset.mem_union.1 hyz with hm | hstep
      · exact assignBall_mono H x (Nat.le_succ _) (ih hm)
      · rcases (Finset.mem_filter.1 hstep).2 with ⟨u, hu, hadj⟩
        exact assignBall_step H (ih hu) hadj

theorem mem_assignBall_two_of_res (H : MatchingHostSpec Res Assign) {x y : Assign} {v : Res}
    (hx : v ∈ H.res x) (hy : v ∈ H.res y) : y ∈ H.assignBall x 2 := by
  have hadj : H.AssignAdj x y := Or.inl (Finset.not_disjoint_iff.2 ⟨v, hx, hy⟩)
  exact assignBall_mono H x (by decide : 1 ≤ 2)
    (assignBall_step H (mem_assignBall_self H x 0) hadj)

theorem mem_assignBall_two_of_augConflict (H : MatchingHostSpec Res Assign) {hp : HostParams}
    {D : ℕ} {C : Finset Assign} (hC : C ∈ augConflicts H hp D) {x y : Assign}
    (hx : x ∈ C) (hy : y ∈ C) : y ∈ H.assignBall x 2 := by
  classical
  by_cases hxy : x = y
  · subst hxy
    exact mem_assignBall_self H x 2
  rcases Finset.mem_union.1 hC with horig | hpart
  · have hadj : H.AssignAdj x y := Or.inr ⟨C, horig, hx, hy⟩
    exact assignBall_mono H x (by decide : 1 ≤ 2)
      (assignBall_step H (mem_assignBall_self H x 0) hadj)
  · rcases Finset.mem_image.1 hpart with ⟨⟨a, b⟩, hab, rfl⟩
    have hpart_ab : arePartners H hp D a b := (Finset.mem_filter.1 hab).2
    have hpart_xy : ∃ j ∈ Finset.Ico 2 hp.ℓ,
        (D : ℝ) ^ ((j : ℝ) - hp.β / 3) < ((H.link j x ∩ H.link j y).card : ℝ) := by
      rcases Finset.mem_insert.1 hx with hxa | hx'
      · rcases Finset.mem_insert.1 hy with hya | hy'
        · exact absurd (hxa.trans hya.symm) hxy
        · have hyb : y = b := Finset.mem_singleton.1 hy'
          rw [hxa, hyb]
          exact hpart_ab.2
      · have hxb : x = b := Finset.mem_singleton.1 hx'
        rcases Finset.mem_insert.1 hy with hya | hy'
        · rw [hxb, hya]
          rcases hpart_ab.2 with ⟨j, hj, hgt⟩
          exact ⟨j, hj, by simpa [Finset.inter_comm] using hgt⟩
        · exact absurd (hxb.trans (Finset.mem_singleton.1 hy').symm) hxy
    rcases hpart_xy with ⟨j, hj, hgt⟩
    have hnonneg : (0 : ℝ) ≤ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) :=
      Real.rpow_nonneg (Nat.cast_nonneg D) _
    have hcard_pos : 0 < (H.link j x ∩ H.link j y).card := by
      have : (0 : ℝ) < ((H.link j x ∩ H.link j y).card : ℝ) := lt_of_le_of_lt hnonneg hgt
      exact_mod_cast this
    obtain ⟨P, hP⟩ := Finset.card_pos.1 hcard_pos
    rcases Finset.mem_inter.1 hP with ⟨hPx, hPy⟩
    rcases Finset.mem_image.1 hPx with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_filter.1 hC₁ with ⟨hC₁_sz, hxC₁⟩
    rcases Finset.mem_filter.1 hC₁_sz with ⟨hC₁_mem, hC₁_card⟩
    rcases Finset.mem_image.1 hPy with ⟨C₂, hC₂, hC₂_eq⟩
    rcases Finset.mem_filter.1 hC₂ with ⟨hC₂_sz, hyC₂⟩
    rcases Finset.mem_filter.1 hC₂_sz with ⟨hC₂_mem, _⟩
    have hj2 : 2 ≤ j := (Finset.mem_Ico.1 hj).1
    have hP_pos : 0 < (C₁.erase x).card := by
      rw [Finset.card_erase_of_mem hxC₁, hC₁_card]
      omega
    obtain ⟨z, hzP⟩ := Finset.card_pos.1 hP_pos
    have hzC₁ : z ∈ C₁ := Finset.mem_of_mem_erase hzP
    have hzC₂ : z ∈ C₂ := Finset.mem_of_mem_erase (hC₂_eq.symm ▸ hzP)
    have h1 : H.AssignAdj x z := Or.inr ⟨C₁, hC₁_mem, hxC₁, hzC₁⟩
    have h2 : H.AssignAdj z y := Or.inr ⟨C₂, hC₂_mem, hzC₂, hyC₂⟩
    exact assignBall_step H (assignBall_step H (mem_assignBall_self H x 0) h1) h2

theorem mem_assignBall_two_of_factor (H : MatchingHostSpec Res Assign) {hp : HostParams}
    {D : ℕ} {S : Finset Assign} {x y : Assign} {h : Factor Res Assign}
    (hh : h ∈ activeFactorsAt H (augConflicts H hp D) S x)
    (hy : y ∈ factorMembers H S h) : y ∈ H.assignBall x 2 := by
  cases h with
  | inl v =>
    exact mem_assignBall_two_of_res H
      ((mem_activeFactorsAt_inl_iff H _ S x v).1 hh)
      ((mem_factorMembers_inl_iff H S v y).1 hy).2
  | inr C =>
    have hC := (mem_activeFactorsAt_inr_iff H _ S x C).1 hh
    have hyC := (mem_factorMembers_inr_iff H S C y).1 hy
    exact mem_assignBall_two_of_augConflict H hC.1 hC.2.2 hyC.1

/-! ## Unfolding Lemmas for `wProb`, `willing`, `signalsAt`, `factorPassesAt`, `selectedAt` -/

theorem wProb_eq_unfold (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S : Finset Assign) (i : ℕ) (x : Assign)
    (h : Factor Res Assign) :
    wProb H confs cal D S i x h =
      cal.μ D * aProb H confs cal D S i x *
        ∏ h' ∈ (activeFactorsAt H confs S x).erase h, passProb H confs cal D S i h' x := by
  rw [wProb]
  rfl

theorem signalsAt_eq_true_iff (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    (i : ℕ) (y : Assign) (h : Factor Res Assign) :
    signalsAt H confs S raw keep i y h = true ↔
      ∃ hi : i < R, raw y = some ⟨i, hi⟩ ∨
        ∃ i' : Fin i, willing H confs S raw keep i'.1 y h = true := by
  classical
  unfold signalsAt
  by_cases hi : i < R
  · simp [hi]
  · simp [hi]

theorem signalsAt_eq_false_iff (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    {i : ℕ} (hi : i < R) (y : Assign) (h : Factor Res Assign) :
    signalsAt H confs S raw keep i y h = false ↔
      ¬ (raw y = some ⟨i, hi⟩ ∨ ∃ i' : Fin i, willing H confs S raw keep i'.1 y h = true) := by
  rw [Bool.eq_false_iff, ne_eq, signalsAt_eq_true_iff]
  simp [hi]

theorem factorPassesAt_eq_true_iff (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    (i : ℕ) (x : Assign) (h : Factor Res Assign) :
    factorPassesAt H confs S raw keep i x h = true ↔
      match h with
      | Sum.inl _ => ∀ y ∈ (factorMembers H S h).erase x,
          signalsAt H confs S raw keep i y h = false
      | Sum.inr _ => ∃ y ∈ (factorMembers H S h).erase x,
          signalsAt H confs S raw keep i y h = false := by
  classical
  cases h <;> simp [factorPassesAt]

theorem willing_eq_true_iff (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    (i : ℕ) (x : Assign) (h : Factor Res Assign) :
    willing H confs S raw keep i x h = true ↔
      ∃ hi : i < R, x ∈ S ∧ raw x = some ⟨i, hi⟩ ∧ keep x ⟨i, hi⟩ = true ∧
        ∀ h' ∈ (activeFactorsAt H confs S x).erase h,
          factorPassesAt H confs S raw keep i x h' = true := by
  classical
  rw [willing]
  by_cases hi : i < R
  · simp only [hi, ↓reduceDIte, decide_eq_true_eq, exists_prop_of_true]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall₂_congr fun h' _ => ?_
    rw [factorPassesAt_eq_true_iff]
    cases h' with
    | inl v =>
      refine forall₂_congr fun y _ => ?_
      exact (signalsAt_eq_false_iff H confs S raw keep hi y (Sum.inl v)).symm
    | inr C =>
      refine exists_congr fun y => and_congr_right fun _ => ?_
      exact (signalsAt_eq_false_iff H confs S raw keep hi y (Sum.inr C)).symm
  · simp [hi]

theorem willing_implies_raw {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {R : ℕ} {S : Finset Assign} {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {i : ℕ} {x : Assign} {h : Factor Res Assign}
    (hw : willing H confs S raw keep i x h = true) :
    ∃ hi : i < R, x ∈ S ∧ raw x = some ⟨i, hi⟩ ∧ keep x ⟨i, hi⟩ = true ∧
      ∀ h' ∈ (activeFactorsAt H confs S x).erase h,
        factorPassesAt H confs S raw keep i x h' = true :=
  (willing_eq_true_iff H confs S raw keep i x h).1 hw

theorem willing_lt_R {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {R : ℕ} {S : Finset Assign} {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {i : ℕ} {x : Assign} {h : Factor Res Assign}
    (hw : willing H confs S raw keep i x h = true) : i < R :=
  (willing_implies_raw hw).1

theorem selectedAt_eq_true_iff (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {R : ℕ} (S : Finset Assign) (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    (i : ℕ) (x : Assign) :
    selectedAt H confs S raw keep i x = true ↔
      ∃ hi : i < R, x ∈ S ∧ raw x = some ⟨i, hi⟩ ∧ keep x ⟨i, hi⟩ = true ∧
        ∀ h ∈ activeFactorsAt H confs S x,
          factorPassesAt H confs S raw keep i x h = true := by
  classical
  unfold selectedAt
  by_cases hi : i < R
  · simp [hi]
  · simp [hi]

theorem selectedAt_implies_willing {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {R : ℕ} {S : Finset Assign}
    {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {i : ℕ} {x : Assign} (hs : selectedAt H confs S raw keep i x = true)
    (h : Factor Res Assign) :
    willing H confs S raw keep i x h = true := by
  obtain ⟨hi, hxS, hraw, hkeep, hpass⟩ := (selectedAt_eq_true_iff H confs S raw keep i x).1 hs
  exact (willing_eq_true_iff H confs S raw keep i x h).2
    ⟨hi, hxS, hraw, hkeep, fun h' hh' => hpass h' (Finset.mem_of_mem_erase hh')⟩

theorem selectedAt_signals {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {R : ℕ} {S : Finset Assign} {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {i j : ℕ} {x : Assign} (hs : selectedAt H confs S raw keep i x = true)
    (hj : j < R) (hij : i ≤ j) (h : Factor Res Assign) :
    signalsAt H confs S raw keep j x h = true := by
  rw [signalsAt_eq_true_iff]
  refine ⟨hj, ?_⟩
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact Or.inr ⟨⟨i, hlt⟩, selectedAt_implies_willing hs h⟩
  · obtain ⟨_, _, hraw, _, _⟩ := (selectedAt_eq_true_iff H confs S raw keep i x).1 hs
    exact Or.inl hraw

theorem signal_raw_isSome {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {R : ℕ} {S : Finset Assign} {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {i : ℕ} {y : Assign} {h : Factor Res Assign}
    (hs : signalsAt H confs S raw keep i y h = true) : (raw y).isSome = true := by
  obtain ⟨_, hr | ⟨i', hw⟩⟩ := (signalsAt_eq_true_iff H confs S raw keep i y h).1 hs
  · simp [hr]
  · obtain ⟨_, _, hr, _, _⟩ := willing_implies_raw hw
    simp [hr]

theorem willing_selected_or_fails {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {R : ℕ} {S : Finset Assign}
    {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {i : ℕ} {y : Assign} {h : Factor Res Assign}
    (hw : willing H confs S raw keep i y h = true) :
    selectedAt H confs S raw keep i y = true ∨
      factorPassesAt H confs S raw keep i y h = false := by
  by_cases hp : factorPassesAt H confs S raw keep i y h = true
  · left
    obtain ⟨hi, hyS, hraw, hkeep, hother⟩ := willing_implies_raw hw
    rw [selectedAt_eq_true_iff]
    refine ⟨hi, hyS, hraw, hkeep, fun h' hh' => ?_⟩
    by_cases heq : h' = h
    · exact heq ▸ hp
    · exact hother h' (Finset.mem_erase.2 ⟨heq, hh'⟩)
  · exact Or.inr (Bool.eq_false_iff.2 hp)

/-! ## Deterministic Matching & Conflict-Freedom Properties -/

theorem selectedBy_mem_S {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {R : ℕ} {S : Finset Assign} {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {k : ℕ} {x : Assign} (hx : selectedBy H confs S raw keep k x) : x ∈ S := by
  obtain ⟨i, _, hi⟩ := hx
  exact ((selectedAt_eq_true_iff H confs S raw keep i x).1 hi).2.1

theorem mem_nibbleMatching_iff (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    (k : ℕ) (x : Assign) :
    x ∈ nibbleMatching H confs S raw keep k ↔ selectedBy H confs S raw keep k x := by
  classical
  simp only [nibbleMatching, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨selectedBy_mem_S h, h⟩⟩

theorem nibbleMatching_subset_S (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool) (k : ℕ) :
    nibbleMatching H confs S raw keep k ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem nibbleMatching_zero (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool) :
    nibbleMatching H confs S raw keep 0 = ∅ := by
  ext x
  simp [mem_nibbleMatching_iff, selectedBy]

theorem nibbleMatching_mono (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    nibbleMatching H confs S raw keep k₁ ⊆ nibbleMatching H confs S raw keep k₂ := by
  intro x hx
  rw [mem_nibbleMatching_iff] at hx ⊢
  obtain ⟨i, hi, hs⟩ := hx
  exact ⟨i, lt_of_lt_of_le hi hk, hs⟩

theorem selectedBy_unique_at_resource {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {R : ℕ} {S : Finset Assign}
    {raw : Assign → Option (Fin R)} {keep : Assign → Fin R → Bool}
    {k : ℕ} {x y : Assign} (hx : selectedBy H confs S raw keep k x)
    (hy : selectedBy H confs S raw keep k y) (hne : x ≠ y)
    {v : Res} (hvx : v ∈ H.res x) (hvy : v ∈ H.res y) : False := by
  obtain ⟨ix, _, hsx⟩ := hx
  obtain ⟨iy, _, hsy⟩ := hy
  obtain ⟨hix, hxS, _, _, hpx⟩ := (selectedAt_eq_true_iff H confs S raw keep ix x).1 hsx
  obtain ⟨hiy, hyS, _, _, hpy⟩ := (selectedAt_eq_true_iff H confs S raw keep iy y).1 hsy
  rcases le_total ix iy with hle | hle
  · have hp := (factorPassesAt_eq_true_iff H confs S raw keep iy y (Sum.inl v)).1
      (hpy (Sum.inl v) ((mem_activeFactorsAt_inl_iff H confs S y v).2 hvy))
    have hmem : x ∈ (factorMembers H S (Sum.inl v)).erase y :=
      Finset.mem_erase.2 ⟨hne, (mem_factorMembers_inl_iff H S v x).2 ⟨hxS, hvx⟩⟩
    have hfalse := hp x hmem
    have htrue := selectedAt_signals hsx hiy hle (Sum.inl v)
    rw [hfalse] at htrue
    cases htrue
  · have hp := (factorPassesAt_eq_true_iff H confs S raw keep ix x (Sum.inl v)).1
      (hpx (Sum.inl v) ((mem_activeFactorsAt_inl_iff H confs S x v).2 hvx))
    have hmem : y ∈ (factorMembers H S (Sum.inl v)).erase x :=
      Finset.mem_erase.2 ⟨hne.symm, (mem_factorMembers_inl_iff H S v y).2 ⟨hyS, hvy⟩⟩
    have hfalse := hp y hmem
    have htrue := selectedAt_signals hsy hix hle (Sum.inl v)
    rw [hfalse] at htrue
    cases htrue

theorem nibbleMatching_isMatching (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool) (k : ℕ) :
    H.IsMatching (nibbleMatching H confs S raw keep k) := by
  intro x hx y hy hne
  rw [Finset.disjoint_left]
  intro v hvx hvy
  exact selectedBy_unique_at_resource
    ((mem_nibbleMatching_iff H confs S raw keep k x).1 hx)
    ((mem_nibbleMatching_iff H confs S raw keep k y).1 hy) hne hvx hvy

theorem nibbleMatching_avoids_confs (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool) (k : ℕ)
    {C : Finset Assign} (hC : C ∈ confs) (hCne : C.Nonempty) :
    ¬ C ⊆ nibbleMatching H confs S raw keep k := by
  classical
  intro hsub
  have hCS : C ⊆ S := hsub.trans (nibbleMatching_subset_S H confs S raw keep k)
  let roundOf : Assign → ℕ := fun x =>
    if h : ∃ i < k, selectedAt H confs S raw keep i x = true then Classical.choose h else 0
  have hround_eq : ∀ {x : Assign} {i : ℕ}, i < k → selectedAt H confs S raw keep i x = true →
      roundOf x = i := by
    intro x i hi hs
    dsimp [roundOf]
    have hex : ∃ j < k, selectedAt H confs S raw keep j x = true := ⟨i, hi, hs⟩
    simp only [hex, ↓reduceDIte]
    have hspec := (Classical.choose_spec hex).2
    have hr1 := ((selectedAt_eq_true_iff H confs S raw keep _ x).1 hspec).2.2.1
    have hr2 := ((selectedAt_eq_true_iff H confs S raw keep i x).1 hs).2.2.1
    exact congrArg Fin.val (Option.some.inj (hr1.symm.trans hr2))
  obtain ⟨x₀, hx₀C, hx₀max⟩ := Finset.exists_max_image C roundOf hCne
  obtain ⟨i₀, hi₀k, hs₀⟩ := (mem_nibbleMatching_iff H confs S raw keep k x₀).1 (hsub hx₀C)
  obtain ⟨hi₀R, _, _, _, hpass₀⟩ := (selectedAt_eq_true_iff H confs S raw keep i₀ x₀).1 hs₀
  have hact : Sum.inr C ∈ activeFactorsAt H confs S x₀ :=
    (mem_activeFactorsAt_inr_iff H confs S x₀ C).2 ⟨hC, hCS, hx₀C⟩
  have hp := (factorPassesAt_eq_true_iff H confs S raw keep i₀ x₀ (Sum.inr C)).1 (hpass₀ _ hact)
  obtain ⟨y, hy_mem, hnsig⟩ := hp
  have hyC : y ∈ C := ((mem_factorMembers_inr_iff H S C y).1 (Finset.mem_of_mem_erase hy_mem)).1
  obtain ⟨iy, hiyk, hsy⟩ := (mem_nibbleMatching_iff H confs S raw keep k y).1 (hsub hyC)
  have hle : iy ≤ i₀ := by
    rw [← hround_eq hiyk hsy, ← hround_eq hi₀k hs₀]
    exact hx₀max y hyC
  have htrue := selectedAt_signals hsy hi₀R hle (Sum.inr C)
  rw [hnsig] at htrue
  cases htrue

theorem nibbleMatching_isConflictFree (H : MatchingHostSpec Res Assign) {hp : HostParams}
    {D Q R : ℕ} (hHyp : H.SatisfiesHypotheses hp D Q) (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool) (k : ℕ) :
    H.IsConflictFree (nibbleMatching H (augConflicts H hp D) S raw keep k) := by
  refine ⟨nibbleMatching_isMatching H _ S raw keep k, fun C hC => ?_⟩
  have hCaug : C ∈ augConflicts H hp D := Finset.mem_union_left _ hC
  have hCne : C.Nonempty := Finset.card_pos.1 (by have := (hHyp.C1_matching C hC).2.1; omega)
  exact nibbleMatching_avoids_confs H (augConflicts H hp D) S raw keep k hCaug hCne

theorem mem_vac_nibbleMatching_iff (H : MatchingHostSpec Res Assign)
    (confs : Finset (Finset Assign)) {R : ℕ} (S : Finset Assign)
    (raw : Assign → Option (Fin R)) (keep : Assign → Fin R → Bool)
    (k : ℕ) (v : Res) :
    v ∈ H.vac (nibbleMatching H confs S raw keep k) ↔
      ∀ y ∈ factorMembers H S (Sum.inl v), ¬ selectedBy H confs S raw keep k y := by
  simp only [MatchingHostSpec.vac, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_nibbleMatching_iff, mem_factorMembers_inl_iff]
  constructor
  · intro h y hy hsel
    exact h y hsel hy.2
  · intro h y hsel hvy
    exact h y ⟨selectedBy_mem_S hsel, hvy⟩ hsel

end HostBasics

end

end CFJM.Nibble
