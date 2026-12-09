import CFJM.Contracts

/-!
# Asymptotic Threshold Helpers for CFJM Legality

Reusable finite-threshold real-analytic helpers for comparing polynomial factors,
fractional powers `D ^ r`, floors/ceilings, and stretched-exponential tails
`exp (- c * D ^ α)` against `exp (- D ^ β)`.
-/

namespace CFJM.Legality

open CFJM.Contracts

/-- For any positive exponent `r > 0` and target `M : ℝ`, eventually `M ≤ (D : ℝ) ^ r`. -/
lemma exists_nat_rpow_ge {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D → M ≤ (D : ℝ) ^ r := by
  let M' : ℝ := max 1 M
  have hM'1 : 1 ≤ M' := le_max_left 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one hM'1
  let m : ℕ := Nat.ceil (1 / r) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : 1 / r < (m : ℝ) := by
    have h1 : 1 / r ≤ (Nat.ceil (1 / r) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / r) : ℝ) < (m : ℝ) := by
      dsimp [m]
      push_cast
      linarith
    exact lt_of_le_of_lt h1 h2
  have hmr : (1 : ℝ) / (m : ℝ) ≤ r := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
    rw [div_le_iff₀ hm_r]
    have h := (div_lt_iff₀ hr).1 hm_gt
    linarith
  let D₀ : ℕ := max 1 (Nat.ceil (M' ^ m))
  refine ⟨D₀, le_max_left _ _, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hMm_le : M' ^ m ≤ (D : ℝ) := by
    have h1 : Nat.ceil (M' ^ m) ≤ D := le_trans (le_max_right _ _) hD
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hM'_le : M' ≤ (D : ℝ) ^ r := by
    calc
      M' = (M' ^ (m : ℕ)) ^ ((m : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast M' m, ← Real.rpow_mul hM'_pos.le,
          mul_inv_cancel₀ hm_ne, Real.rpow_one]
      _ ≤ (D : ℝ) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hMm_le (by positivity)
      _ ≤ (D : ℝ) ^ r := by
        rw [← one_div]
        exact Real.rpow_le_rpow_of_exponent_le hD_ge1 hmr
  exact (le_max_right 1 M).trans hM'_le

/-- For `C > 0`, `c_exp > 0`, `M : ℕ`, and `0 < β < α`, eventually
`C * D ^ M * exp (- c_exp * D ^ α) ≤ exp (- D ^ β)`. -/
lemma exists_poly_mul_exp_neg_le {C c_exp : ℝ} (hC : 0 < C) (hc : 0 < c_exp) (M : ℕ)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      C * (D : ℝ) ^ M * Real.exp (- c_exp * (D : ℝ) ^ α) ≤ Real.exp (- (D : ℝ) ^ β) := by
  have hα : 0 < α := lt_trans hβ hβα
  let m : ℕ := Nat.ceil (((M : ℝ) + 1) / α) + 1
  have hm_ge : (M : ℝ) + 1 ≤ (m : ℝ) * α := by
    have h1 : ((M : ℝ) + 1) / α ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by dsimp [m]; push_cast; linarith)
    exact (div_le_iff₀ hα).1 h1
  obtain ⟨D₁, hD₁_pos, hD₁⟩ := exists_nat_rpow_ge (sub_pos.2 hβα) (2 / c_exp)
  let K_const : ℝ := C * (2 / c_exp) ^ m * (m.factorial : ℝ)
  let D₂ : ℕ := max D₁ (Nat.ceil K_const + 1)
  refine ⟨D₂, le_trans hD₁_pos (le_max_left _ _), fun D hD => ?_⟩
  have hD_D₁ : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos_nat : 1 ≤ D := le_trans hD₁_pos hD_D₁
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have h2_le_diff : 2 / c_exp ≤ (D : ℝ) ^ (α - β) := hD₁ D hD_D₁
  have hexp_half : 2 * (D : ℝ) ^ β ≤ c_exp * (D : ℝ) ^ α := by
    have hmul := mul_le_mul_of_nonneg_right h2_le_diff (Real.rpow_nonneg hD_pos.le β)
    have hsum : (D : ℝ) ^ (α - β) * (D : ℝ) ^ β = (D : ℝ) ^ α := by
      rw [← Real.rpow_add hD_pos]
      simp
    rw [hsum] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul hc.le
    have hsimp : c_exp * (2 / c_exp * (D : ℝ) ^ β) = 2 * (D : ℝ) ^ β := by
      field_simp [hc.ne']
    linarith
  have hexp_cmp : Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) ≤ Real.exp (- (D : ℝ) ^ β) :=
    Real.exp_le_exp.2 (by linarith)
  have hseries :
      (c_exp * (D : ℝ) ^ α / 2) ^ m / (m.factorial : ℝ) ≤
        Real.exp (c_exp * (D : ℝ) ^ α / 2) := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    exact (Finset.single_le_sum
      (f := fun i => (c_exp * (D : ℝ) ^ α / 2) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
  have hD_ma : (D : ℝ) ^ M * (D : ℝ) ≤ ((D : ℝ) ^ α) ^ m := by
    calc
      (D : ℝ) ^ M * (D : ℝ) = (D : ℝ) ^ ((M : ℝ) + 1) := by
        rw [Real.rpow_add_one hD_pos.ne', Real.rpow_natCast]
      _ ≤ (D : ℝ) ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hD_ge1 hm_ge
      _ = ((D : ℝ) ^ α) ^ m := by
        rw [mul_comm, Real.rpow_mul hD_pos.le, Real.rpow_natCast]
  have hpow_pos : (0 : ℝ) < ((D : ℝ) ^ α) ^ m := pow_pos (Real.rpow_pos_of_pos hD_pos α) m
  have hbound_exp :
      Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) ≤
        (2 / c_exp) ^ m * (m.factorial : ℝ) / ((D : ℝ) ^ α) ^ m := by
    have hrew :
        (c_exp * (D : ℝ) ^ α / 2) ^ m / (m.factorial : ℝ) =
          ((D : ℝ) ^ α) ^ m / ((2 / c_exp) ^ m * (m.factorial : ℝ)) := by
      have h1 : c_exp * (D : ℝ) ^ α / 2 = (D : ℝ) ^ α / (2 / c_exp) := by
        field_simp [hc.ne']
      rw [h1, div_pow, div_div]
    rw [hrew] at hseries
    have hinv : Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) =
        (Real.exp (c_exp * (D : ℝ) ^ α / 2))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [hinv]
    calc
      (Real.exp (c_exp * (D : ℝ) ^ α / 2))⁻¹ ≤
          (((D : ℝ) ^ α) ^ m / ((2 / c_exp) ^ m * (m.factorial : ℝ)))⁻¹ :=
        inv_anti₀ (div_pos hpow_pos (by positivity)) hseries
      _ = (2 / c_exp) ^ m * (m.factorial : ℝ) / ((D : ℝ) ^ α) ^ m := by
        rw [inv_div]
  have hD_ceil : K_const ≤ (D : ℝ) := by
    have h1 : Nat.ceil K_const + 1 ≤ D := le_trans (le_max_right _ _) hD
    have h2 : K_const ≤ (Nat.ceil K_const : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil K_const : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil K_const ≤ D)
    exact le_trans h2 h3
  have hkill : C * (D : ℝ) ^ M * Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) ≤ 1 := by
    calc
      C * (D : ℝ) ^ M * Real.exp (- (c_exp * (D : ℝ) ^ α) / 2)
        ≤ C * (D : ℝ) ^ M * ((2 / c_exp) ^ m * (m.factorial : ℝ) / ((D : ℝ) ^ α) ^ m) :=
          mul_le_mul_of_nonneg_left hbound_exp (by positivity)
      _ = K_const * ((D : ℝ) ^ M / ((D : ℝ) ^ α) ^ m) := by dsimp [K_const]; ring
      _ ≤ (D : ℝ) * ((D : ℝ) ^ M / ((D : ℝ) ^ α) ^ m) :=
          mul_le_mul_of_nonneg_right hD_ceil (by positivity)
      _ = ((D : ℝ) ^ M * (D : ℝ)) / ((D : ℝ) ^ α) ^ m := by ring
      _ ≤ ((D : ℝ) ^ α) ^ m / ((D : ℝ) ^ α) ^ m :=
          div_le_div_of_nonneg_right hD_ma (by positivity)
      _ = 1 := div_self hpow_pos.ne'
  have hsplit : Real.exp (- c_exp * (D : ℝ) ^ α) =
      Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) * Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  calc
    C * (D : ℝ) ^ M *
        (Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) * Real.exp (- (c_exp * (D : ℝ) ^ α) / 2))
      = (C * (D : ℝ) ^ M * Real.exp (- (c_exp * (D : ℝ) ^ α) / 2)) *
          Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) := by ring
    _ ≤ 1 * Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) :=
        mul_le_mul_of_nonneg_right hkill (Real.exp_pos _).le
    _ = Real.exp (- (c_exp * (D : ℝ) ^ α) / 2) := one_mul _
    _ ≤ Real.exp (- (D : ℝ) ^ β) := hexp_cmp

/-- Eventually `⌊D ^ r⌋ ≥ (1 / 2) * D ^ r` for `r > 0`. -/
lemma exists_floor_rpow_ge_half {r : ℝ} (hr : 0 < r) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      (1 / 2 : ℝ) * (D : ℝ) ^ r ≤ (Nat.floor ((D : ℝ) ^ r) : ℝ) := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_nat_rpow_ge hr 2
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  have h2 : (2 : ℝ) ≤ (D : ℝ) ^ r := hbound D hD
  have hfl : (D : ℝ) ^ r - 1 < (Nat.floor ((D : ℝ) ^ r) : ℝ) := Nat.sub_one_lt_floor _
  linarith

/-- Eventually `⌈D ^ r⌉ ≤ 2 * D ^ r` for `r > 0`. -/
lemma exists_ceil_rpow_le_two {r : ℝ} (hr : 0 < r) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      (Nat.ceil ((D : ℝ) ^ r) : ℝ) ≤ 2 * (D : ℝ) ^ r := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_nat_rpow_ge hr 1
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  have h1 : (1 : ℝ) ≤ (D : ℝ) ^ r := hbound D hD
  have hce : (Nat.ceil ((D : ℝ) ^ r) : ℝ) < (D : ℝ) ^ r + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

/-- Eventually `cal.d D ≥ (1 / 2) * D ^ cal.ν` and `cal.d D ≥ 2`. -/
lemma exists_cal_d_ge_half (cal : MetaCalendar) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      (1 / 2 : ℝ) * (D : ℝ) ^ cal.ν ≤ (cal.d D : ℝ) ∧ 2 ≤ cal.d D := by
  obtain ⟨D₁, hD₁, hfl⟩ := exists_floor_rpow_ge_half cal.ν_pos
  obtain ⟨D₂, hD₂, h4⟩ := exists_nat_rpow_ge cal.ν_pos 4
  refine ⟨max D₁ D₂, le_trans hD₁ (le_max_left _ _), fun D hD => ?_⟩
  have hhalf := hfl D (le_trans (le_max_left _ _) hD)
  have hge4 := h4 D (le_trans (le_max_right _ _) hD)
  refine ⟨hhalf, ?_⟩
  have h2r : (2 : ℝ) ≤ (cal.d D : ℝ) := by dsimp [MetaCalendar.d]; linarith
  exact_mod_cast h2r

/-- For any `c > 0`, `M : ℕ`, and `0 < β < α`, eventually
`C * D ^ M * exp (- c * D ^ α) ≤ K_inv * exp (- D ^ β)` (for `K_inv > 0`). -/
lemma exists_poly_mul_exp_neg_le_scaled {C c_exp K_inv : ℝ}
    (hC : 0 < C) (hc : 0 < c_exp) (hK : 0 < K_inv) (M : ℕ)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      C * (D : ℝ) ^ M * Real.exp (- c_exp * (D : ℝ) ^ α) ≤ K_inv * Real.exp (- (D : ℝ) ^ β) := by
  obtain ⟨D₀, hD₀, h⟩ := exists_poly_mul_exp_neg_le (div_pos hC hK) hc M hβ hβα
  refine ⟨D₀, hD₀, fun D hD => ?_⟩
  have h1 := h D hD
  have h2 := mul_le_mul_of_nonneg_left h1 hK.le
  have hsimp : K_inv * (C / K_inv * (D : ℝ) ^ M * Real.exp (- c_exp * (D : ℝ) ^ α)) =
      C * (D : ℝ) ^ M * Real.exp (- c_exp * (D : ℝ) ^ α) := by
    field_simp [hK.ne']
  linarith

end CFJM.Legality
