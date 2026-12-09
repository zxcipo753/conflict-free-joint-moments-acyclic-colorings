import CFJM.Contracts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Scales and Real-Analytic Helpers for `CFJM.Erasure`

Provides the Section 4.2 scales (`logCutoff`, `kParam`, `MParam`), geometric and linear-geometric
series bounds, stretched-exponential vs polylogarithmic absorption, and symmetric LLL numerical
inequalities shared across all four coloring regimes.
-/

namespace CFJM.Erasure

open scoped BigOperators
open Filter CFJM.Contracts CFJM.ProbTools

noncomputable section

/-- Moment order `k = ⌈100 (log D)^3⌉` (Section 4.2, Eq. `eq:scales`). -/
def kParam (D : ℕ) : ℕ :=
  Nat.ceil (100 * (Real.log (D : ℝ)) ^ 3)

/-- Prescription budget `M = 100 * k * (L + 4)` (Section 4.2, Eq. `eq:scales`). -/
def MParam (D : ℕ) : ℕ :=
  100 * kParam D * (logCutoff D + 4)

lemma logCutoff_dvd_16 (D : ℕ) : 16 ∣ logCutoff D :=
  ⟨Nat.ceil ((Real.log (D : ℝ)) ^ 2 / 16), rfl⟩

lemma logCutoff_ge_16 {D : ℕ} (hD : 2 ≤ D) : 16 ≤ logCutoff D := by
  have hDgt : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hDgt
  have hpos : 0 < (Real.log (D : ℝ)) ^ 2 / 16 := by positivity
  have hceil : 1 ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2 / 16) := Nat.one_le_iff_ne_zero.2
    (by
      intro h0
      have := Nat.ceil_eq_zero.1 h0
      linarith)
  unfold logCutoff
  omega

lemma logCutoff_even {D : ℕ} : Even (logCutoff D) := by
  rcases logCutoff_dvd_16 D with ⟨m, hm⟩
  exact ⟨8 * m, by omega⟩

lemma logCutoff_half_even {D : ℕ} : Even (logCutoff D / 2) := by
  rcases logCutoff_dvd_16 D with ⟨m, hm⟩
  refine ⟨4 * m, ?_⟩
  rw [hm]
  omega

lemma logCutoff_ge_sq_log (D : ℕ) : (Real.log (D : ℝ)) ^ 2 ≤ (logCutoff D : ℝ) := by
  unfold logCutoff
  push_cast
  have h := Nat.le_ceil ((Real.log (D : ℝ)) ^ 2 / 16)
  linarith

lemma logCutoff_le_sq_log_add (D : ℕ) : (logCutoff D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 + 16 := by
  unfold logCutoff
  push_cast
  have h : (Nat.ceil ((Real.log (D : ℝ)) ^ 2 / 16) : ℝ) < (Real.log (D : ℝ)) ^ 2 / 16 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

lemma kParam_ge_cube_log (D : ℕ) : 100 * (Real.log (D : ℝ)) ^ 3 ≤ (kParam D : ℝ) :=
  Nat.le_ceil _

lemma kParam_le_cube_log_add {D : ℕ} (hD : 1 ≤ D) :
    (kParam D : ℝ) ≤ 100 * (Real.log (D : ℝ)) ^ 3 + 1 := by
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma kParam_pos {D : ℕ} (hD : 2 ≤ D) : 1 ≤ kParam D := by
  have hDgt : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hDgt
  have hpos : 0 < 100 * (Real.log (D : ℝ)) ^ 3 := by positivity
  exact Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := Nat.ceil_eq_zero.1 h0
    linarith

lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [mul_pos (sub_pos.mpr h3) (add_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3))]

/-- For any `a > 0`, `c > 0`, and `p : ℕ`, eventually `(log D)^p ≤ c * D^a`. -/
lemma eventually_log_pow_le_rpow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : ℕ) :
    ∀ᶠ D : ℕ in atTop, (Real.log (D : ℝ)) ^ p ≤ c * (D : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (p : ℝ) ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop 1] with D hD h1
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  change ‖(Real.log (D : ℝ)) ^ (p : ℝ)‖ ≤ c * ‖(D : ℝ) ^ a‖ at hD
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog p),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hD
  exact hD

/-- Eventually `log D ≥ B` for any constant `B`. -/
lemma eventually_log_ge (B : ℝ) : ∀ᶠ D : ℕ in atTop, B ≤ Real.log (D : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

/-- Eventually `MParam D ≤ Nat.floor ((D : ℝ) ^ θ)` for any `θ > 0`. -/
lemma eventually_MParam_le_floor_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ D : ℕ in atTop, MParam D ≤ Nat.floor ((D : ℝ) ^ θ) := by
  filter_upwards [eventually_ge_atTop 3, eventually_log_ge 1,
    eventually_log_pow_le_rpow hθ (show (0 : ℝ) < 1 / 500000 by norm_num) 5] with D hD hlog hpow
  apply Nat.le_floor
  have hD1 : 1 ≤ D := by omega
  have hx : 1 ≤ Real.log (D : ℝ) := hlog
  have hL : (logCutoff D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 + 16 := logCutoff_le_sq_log_add D
  have hk : (kParam D : ℝ) ≤ 100 * (Real.log (D : ℝ)) ^ 3 + 1 := kParam_le_cube_log_add hD1
  have hx2 : 1 ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith
  have hx3 : 1 ≤ (Real.log (D : ℝ)) ^ 3 := by nlinarith
  have hL4 : (logCutoff D : ℝ) + 4 ≤ 21 * (Real.log (D : ℝ)) ^ 2 := by linarith
  have hk' : (kParam D : ℝ) ≤ 101 * (Real.log (D : ℝ)) ^ 3 := by linarith
  have hM : (MParam D : ℝ) ≤ 100 * (101 * (Real.log (D : ℝ)) ^ 3) *
      (21 * (Real.log (D : ℝ)) ^ 2) := by
    unfold MParam
    push_cast
    have hmul : (kParam D : ℝ) * ((logCutoff D : ℝ) + 4) ≤
        (101 * (Real.log (D : ℝ)) ^ 3) * (21 * (Real.log (D : ℝ)) ^ 2) :=
      mul_le_mul hk' hL4 (by positivity) (by positivity)
    linarith
  have hpow5 : 100 * (101 * (Real.log (D : ℝ)) ^ 3) * (21 * (Real.log (D : ℝ)) ^ 2) =
      212100 * (Real.log (D : ℝ)) ^ 5 := by ring
  rw [hpow5] at hM
  linarith [pow_nonneg (show 0 ≤ Real.log (D : ℝ) by linarith) 5]

/-- Eventually `C * (kParam D)^a * (logCutoff D)^b ≤ ε * D^c` for any `c > 0`, `ε > 0`. -/
lemma eventually_kL_poly_le {C ε c : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) (a b : ℕ) :
    ∀ᶠ D : ℕ in atTop,
      C * ((kParam D : ℝ) ^ a * (logCutoff D : ℝ) ^ b) ≤ ε * (D : ℝ) ^ c := by
  let K : ℝ := max 1 (C * (101 : ℝ) ^ a * (17 : ℝ) ^ b)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [eventually_ge_atTop 3, eventually_log_ge 1,
    eventually_log_pow_le_rpow hc (div_pos hε hK) (3 * a + 2 * b)] with D hD hlog hpow
  have hD1 : 1 ≤ D := by omega
  have hx : 1 ≤ Real.log (D : ℝ) := hlog
  have hx2 : 1 ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith
  have hx3 : 1 ≤ (Real.log (D : ℝ)) ^ 3 := by nlinarith
  have hL : (logCutoff D : ℝ) ≤ 17 * (Real.log (D : ℝ)) ^ 2 := by
    linarith [logCutoff_le_sq_log_add D]
  have hk : (kParam D : ℝ) ≤ 101 * (Real.log (D : ℝ)) ^ 3 := by
    linarith [kParam_le_cube_log_add hD1]
  have hka : (kParam D : ℝ) ^ a ≤ (101 : ℝ) ^ a * (Real.log (D : ℝ)) ^ (3 * a) := by
    calc (kParam D : ℝ) ^ a ≤ (101 * (Real.log (D : ℝ)) ^ 3) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk a
      _ = (101 : ℝ) ^ a * ((Real.log (D : ℝ)) ^ 3) ^ a := mul_pow _ _ _
      _ = (101 : ℝ) ^ a * (Real.log (D : ℝ)) ^ (3 * a) := by rw [← pow_mul]
  have hLb : (logCutoff D : ℝ) ^ b ≤ (17 : ℝ) ^ b * (Real.log (D : ℝ)) ^ (2 * b) := by
    calc (logCutoff D : ℝ) ^ b ≤ (17 * (Real.log (D : ℝ)) ^ 2) ^ b :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL b
      _ = (17 : ℝ) ^ b * ((Real.log (D : ℝ)) ^ 2) ^ b := mul_pow _ _ _
      _ = (17 : ℝ) ^ b * (Real.log (D : ℝ)) ^ (2 * b) := by rw [← pow_mul]
  have hprod : C * ((kParam D : ℝ) ^ a * (logCutoff D : ℝ) ^ b) ≤
      K * (Real.log (D : ℝ)) ^ (3 * a + 2 * b) := by
    have hmul := mul_le_mul hka hLb (pow_nonneg (Nat.cast_nonneg _) b) (by positivity)
    have hmulC := mul_le_mul_of_nonneg_left hmul hC
    have heq : C * ((101 : ℝ) ^ a * (Real.log (D : ℝ)) ^ (3 * a) *
        ((17 : ℝ) ^ b * (Real.log (D : ℝ)) ^ (2 * b))) =
        (C * (101 : ℝ) ^ a * (17 : ℝ) ^ b) * (Real.log (D : ℝ)) ^ (3 * a + 2 * b) := by
      rw [pow_add]; ring
    rw [heq] at hmulC
    exact hmulC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (by linarith) _))
  calc C * ((kParam D : ℝ) ^ a * (logCutoff D : ℝ) ^ b)
      ≤ K * (Real.log (D : ℝ)) ^ (3 * a + 2 * b) := hprod
    _ ≤ K * ((ε / K) * (D : ℝ) ^ c) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = ε * (D : ℝ) ^ c := by field_simp [hK.ne']

/-- Eventually `C * D^p * λ ^ (logCutoff D / d - s) ≤ ε` for any `0 < λ < 1`, `d ≥ 1`. -/
lemma eventually_poly_mul_lam_logCutoff_le {C lam ε : ℝ} (hC : 0 ≤ C) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hε : 0 < ε) (p d s : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ D : ℕ in atTop, C * (D : ℝ) ^ p * lam ^ (logCutoff D / d - s) ≤ ε := by
  have hloglam : 0 < -Real.log lam := neg_pos.2 (Real.log_neg hlam0 hlam1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  let K : ℝ := max 1 (C / (ε * lam ^ (s + 1)))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B : ℝ := max 1 ((Real.log K + (p : ℝ)) * (d : ℝ) / (-Real.log lam))
  filter_upwards [eventually_ge_atTop 3, eventually_log_ge B] with D hD hlogB
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hx1 : 1 ≤ Real.log (D : ℝ) := (le_max_left _ _).trans hlogB
  have hx : 0 ≤ Real.log (D : ℝ) := by linarith
  have hdiv_ge : (Real.log (D : ℝ)) ^ 2 / (d : ℝ) - ((s + 1 : ℕ) : ℝ) ≤
      ((logCutoff D / d - s : ℕ) : ℝ) := by
    have hL : (Real.log (D : ℝ)) ^ 2 ≤ (logCutoff D : ℝ) := logCutoff_ge_sq_log D
    have hmod : (logCutoff D : ℝ) - (d : ℝ) ≤ ((logCutoff D / d : ℕ) : ℝ) * (d : ℝ) := by
      have hdm : logCutoff D = d * (logCutoff D / d) + logCutoff D % d :=
        (Nat.div_add_mod (logCutoff D) d).symm
      have hrem : logCutoff D % d < d := Nat.mod_lt _ hd
      have hcast : (logCutoff D : ℝ) = (d : ℝ) * ((logCutoff D / d : ℕ) : ℝ) +
          ((logCutoff D % d : ℕ) : ℝ) := by exact_mod_cast hdm
      have hrem' : ((logCutoff D % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hrem
      linarith
    have hq : (Real.log (D : ℝ)) ^ 2 / (d : ℝ) - 1 ≤ ((logCutoff D / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      linarith
    have hsub : ((logCutoff D / d : ℕ) : ℝ) - (s : ℝ) ≤ ((logCutoff D / d - s : ℕ) : ℝ) := by
      by_cases hs : s ≤ logCutoff D / d
      · rw [Nat.cast_sub hs]
      · push Not at hs
        have h0 : logCutoff D / d - s = 0 := Nat.sub_eq_zero_of_le hs.le
        rw [h0, Nat.cast_zero]
        have hs' : ((logCutoff D / d : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.le
        linarith
    push_cast
    linarith
  have hlam_pow : lam ^ (logCutoff D / d - s) ≤
      (lam ^ (s + 1))⁻¹ * Real.exp (-((-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ)))) := by
    have hlhs : lam ^ (logCutoff D / d - s) =
        Real.exp (((logCutoff D / d - s : ℕ) : ℝ) * Real.log lam) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlam0, mul_comm]
    have hinv : (lam ^ (s + 1))⁻¹ = Real.exp (-(((s + 1 : ℕ) : ℝ) * Real.log lam)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hlam0]
    rw [hlhs, hinv, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hneg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
    have hmul := mul_le_mul_of_nonpos_right hdiv_ge hneg.le
    linarith
  have hDp : (D : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log (D : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hDpos, mul_comm]
  have hbound_exp : Real.log K + (p : ℝ) * Real.log (D : ℝ) ≤
      (-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ)) := by
    have hB2 : (Real.log K + (p : ℝ)) * (d : ℝ) / (-Real.log lam) ≤ Real.log (D : ℝ) :=
      (le_max_right _ _).trans hlogB
    have h1 : (Real.log K + (p : ℝ)) * (d : ℝ) ≤ (-Real.log lam) * Real.log (D : ℝ) := by
      rw [div_le_iff₀ hloglam] at hB2
      linarith
    have h2 : Real.log K + (p : ℝ) ≤ (-Real.log lam) * (Real.log (D : ℝ) / (d : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]
      exact h1
    have h3 : (Real.log K + (p : ℝ)) * Real.log (D : ℝ) ≤
        (-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h2 hx
      calc (Real.log K + (p : ℝ)) * Real.log (D : ℝ)
          ≤ (-Real.log lam) * (Real.log (D : ℝ) / (d : ℝ)) * Real.log (D : ℝ) := hm
        _ = (-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ)) := by ring
    have hK_nn : 0 ≤ Real.log K := Real.log_nonneg (le_max_left _ _)
    nlinarith
  have hC_le : C * (lam ^ (s + 1))⁻¹ ≤ ε * K := by
    have hlam_pos : 0 < lam ^ (s + 1) := pow_pos hlam0 _
    have hK2 : C / (ε * lam ^ (s + 1)) ≤ K := le_max_right _ _
    have h1 : C ≤ K * (ε * lam ^ (s + 1)) := (div_le_iff₀ (mul_pos hε hlam_pos)).1 hK2
    rw [← div_eq_mul_inv, div_le_iff₀ hlam_pos]
    linarith
  calc C * (D : ℝ) ^ p * lam ^ (logCutoff D / d - s)
      ≤ C * (D : ℝ) ^ p * ((lam ^ (s + 1))⁻¹ *
          Real.exp (-((-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left hlam_pow (mul_nonneg hC (pow_nonneg hDpos.le _))
    _ = (C * (lam ^ (s + 1))⁻¹) * ((D : ℝ) ^ p *
          Real.exp (-((-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ))))) := by ring
    _ ≤ (ε * K) * ((D : ℝ) ^ p *
          Real.exp (-((-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ))))) :=
        mul_le_mul_of_nonneg_right hC_le (mul_nonneg (pow_nonneg hDpos.le _) (Real.exp_pos _).le)
    _ = ε * Real.exp (Real.log K + (p : ℝ) * Real.log (D : ℝ) -
          (-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ))) := by
        have hKeq : K = Real.exp (Real.log K) := (Real.exp_log hK).symm
        calc (ε * K) * ((D : ℝ) ^ p *
                Real.exp (-((-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ)))))
            = ε * (Real.exp (Real.log K) *
                (Real.exp ((p : ℝ) * Real.log (D : ℝ)) *
                  Real.exp (-((-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ)))))) := by
              rw [← hKeq, hDp]; ring
          _ = ε * Real.exp (Real.log K + (p : ℝ) * Real.log (D : ℝ) -
                (-Real.log lam) * ((Real.log (D : ℝ)) ^ 2 / (d : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ ε * Real.exp 0 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε.le
        linarith
    _ = ε := by simp

/-- Stretched exponential is eventually bounded by `(10⁻¹) ^ kParam D`. -/
lemma eventually_exp_neg_rpow_le_ten_inv_k {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ D : ℕ in atTop, Real.exp (- (D : ℝ) ^ κ) ≤ (10 : ℝ)⁻¹ ^ kParam D := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 3, eventually_log_ge 1,
    eventually_log_pow_le_rpow hκ (div_pos (show (0 : ℝ) < 1 / 101 by norm_num) h10) 3]
    with D hD hlog hpow
  have hD1 : 1 ≤ D := by omega
  have hq : (10 : ℝ)⁻¹ ^ kParam D = Real.exp (- ((kParam D : ℝ) * Real.log 10)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10), inv_pow]
  rw [hq, Real.exp_le_exp, neg_le_neg_iff]
  have hx3 : 1 ≤ (Real.log (D : ℝ)) ^ 3 := one_le_pow₀ hlog
  have hk : (kParam D : ℝ) ≤ 101 * (Real.log (D : ℝ)) ^ 3 := by
    linarith [kParam_le_cube_log_add hD1]
  have h1 : (Real.log (D : ℝ)) ^ 3 * Real.log 10 ≤ (1 / 101 : ℝ) * (D : ℝ) ^ κ := by
    have := mul_le_mul_of_nonneg_right hpow h10.le
    calc (Real.log (D : ℝ)) ^ 3 * Real.log 10
        ≤ ((1 / 101) / Real.log 10 * (D : ℝ) ^ κ) * Real.log 10 := this
      _ = (1 / 101 : ℝ) * (D : ℝ) ^ κ := by field_simp [h10.ne']
  nlinarith [mul_le_mul_of_nonneg_right hk h10.le]

/-- Symmetric LLL numerical bound: for any fixed `C_deg ≥ 1`, `C_prob ≥ 1`, `p_prob`, `A_rad ≤ 20`,
`B_rad`, eventually `4 * (C_prob * D^p_prob * (10⁻¹)^k) * ((C_deg * D + 1)^(A_rad * L + B_rad) + 1) ≤ 1`. -/
lemma eventually_lll_bound {C_deg C_prob : ℝ} (hCd : 1 ≤ C_deg) (hCp : 1 ≤ C_prob)
    (p_prob A_rad B_rad : ℕ) (hA : A_rad ≤ 20) :
    ∀ᶠ D : ℕ in atTop,
      4 * (C_prob * (D : ℝ) ^ p_prob * (10 : ℝ)⁻¹ ^ kParam D) *
        ((C_deg * (D : ℝ) + 1) ^ (A_rad * logCutoff D + B_rad) + 1) ≤ 1 := by
  have h10 : (2 : ℝ) < Real.log 10 := log_ten_gt_two
  let c₀ : ℝ := Real.log (8 * C_prob) + Real.log (C_deg + 1) * (20 * 16 + (B_rad : ℝ)) +
    (p_prob : ℝ) + (20 * 16 + (B_rad : ℝ))
  let B : ℝ := max 2 (max (Real.log (C_deg + 1)) (max (c₀ / 100) 1))
  filter_upwards [eventually_ge_atTop 3, eventually_log_ge B] with D hD hlogB
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hx : 2 ≤ Real.log (D : ℝ) := (le_max_left _ _).trans hlogB
  have hx_nn : 0 ≤ Real.log (D : ℝ) := by linarith
  have hCD_le : C_deg * (D : ℝ) + 1 ≤ (C_deg + 1) * (D : ℝ) := by nlinarith
  have hbase_ge1 : 1 ≤ C_deg * (D : ℝ) + 1 := by nlinarith
  let E : ℕ := A_rad * logCutoff D + B_rad
  have hE_le : (E : ℝ) ≤ 20 * (Real.log (D : ℝ)) ^ 2 + (20 * 16 + (B_rad : ℝ)) := by
    dsimp [E]
    push_cast
    have hA' : (A_rad : ℝ) ≤ 20 := by exact_mod_cast hA
    have hL' := logCutoff_le_sq_log_add D
    nlinarith [sq_nonneg (Real.log (D : ℝ))]
  have hpow_ge1 : 1 ≤ (C_deg * (D : ℝ) + 1) ^ E := one_le_pow₀ hbase_ge1
  have h1 : 4 * (C_prob * (D : ℝ) ^ p_prob * (10 : ℝ)⁻¹ ^ kParam D) *
      ((C_deg * (D : ℝ) + 1) ^ E + 1) ≤
      (8 * C_prob) * (D : ℝ) ^ p_prob * ((C_deg + 1) * (D : ℝ)) ^ E *
        (10 : ℝ)⁻¹ ^ kParam D := by
    have h2 : (C_deg * (D : ℝ) + 1) ^ E + 1 ≤ 2 * ((C_deg + 1) * (D : ℝ)) ^ E := by
      have hp := pow_le_pow_left₀ (by positivity) hCD_le E
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 4 * (C_prob * (D : ℝ) ^ p_prob * (10 : ℝ)⁻¹ ^ kParam D) by positivity)
    linarith
  refine h1.trans ?_
  have hCd1 : 0 < C_deg + 1 := by linarith
  have h8C : 0 < 8 * C_prob := by linarith
  have hlhs_eq : (8 * C_prob) * (D : ℝ) ^ p_prob * ((C_deg + 1) * (D : ℝ)) ^ E *
      (10 : ℝ)⁻¹ ^ kParam D =
      Real.exp (Real.log (8 * C_prob) + (p_prob : ℝ) * Real.log (D : ℝ) +
        (E : ℝ) * (Real.log (C_deg + 1) + Real.log (D : ℝ)) -
        (kParam D : ℝ) * Real.log 10) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log h8C,
      Real.exp_nat_mul, Real.exp_log hDpos,
      mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hCd1,
      Real.exp_nat_mul, Real.exp_log hDpos,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10),
      mul_pow, div_eq_mul_inv, inv_pow]
  rw [hlhs_eq]
  have hlogCd_le : Real.log (C_deg + 1) ≤ Real.log (D : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlogB)
  have hlogCd_nn : 0 ≤ Real.log (C_deg + 1) := Real.log_nonneg (by linarith)
  have hc0_le : c₀ / 100 ≤ Real.log (D : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogB))
  have hk_ge : 100 * (Real.log (D : ℝ)) ^ 3 ≤ (kParam D : ℝ) := kParam_ge_cube_log D
  have hklog10 : 200 * (Real.log (D : ℝ)) ^ 3 ≤ (kParam D : ℝ) * Real.log 10 := by
    have h1' : 100 * (Real.log (D : ℝ)) ^ 3 * 2 ≤ (kParam D : ℝ) * Real.log 10 :=
      mul_le_mul hk_ge h10.le (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hE_mul : (E : ℝ) * (Real.log (C_deg + 1) + Real.log (D : ℝ)) ≤
      (20 * (Real.log (D : ℝ)) ^ 2 + (20 * 16 + (B_rad : ℝ))) * (2 * Real.log (D : ℝ)) := by
    exact mul_le_mul hE_le (by linarith) (by linarith) (by positivity)
  have hx2 : 1 ≤ Real.log (D : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Real.log (D : ℝ) := by linarith
    exact one_le_pow₀ this
  have h2x_le_x2 : 2 * Real.log (D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx hx_nn
  have hx_le_x2 : Real.log (D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by linarith
  have h8C_nn : 0 ≤ Real.log (8 * C_prob) := Real.log_nonneg (by linarith)
  have htop : Real.log (8 * C_prob) + (p_prob : ℝ) * Real.log (D : ℝ) +
      (E : ℝ) * (Real.log (C_deg + 1) + Real.log (D : ℝ)) ≤
      40 * (Real.log (D : ℝ)) ^ 3 + c₀ * (Real.log (D : ℝ)) ^ 2 := by
    have h2 : (20 * (Real.log (D : ℝ)) ^ 2 + (20 * 16 + (B_rad : ℝ))) * (2 * Real.log (D : ℝ)) =
        40 * (Real.log (D : ℝ)) ^ 3 + (20 * 16 + (B_rad : ℝ)) * (2 * Real.log (D : ℝ)) := by ring
    have h4 : (p_prob : ℝ) * Real.log (D : ℝ) ≤ (p_prob : ℝ) * (Real.log (D : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hx_le_x2 (Nat.cast_nonneg _)
    have h5 : Real.log (8 * C_prob) ≤ Real.log (8 * C_prob) * (Real.log (D : ℝ)) ^ 2 :=
      le_mul_of_one_le_right h8C_nn hx2
    have h6 : 0 ≤ (Real.log (C_deg + 1) * (20 * 16 + (B_rad : ℝ))) * (Real.log (D : ℝ)) ^ 2 := by
      positivity
    have h7 : (20 * 16 + (B_rad : ℝ)) * (2 * Real.log (D : ℝ)) ≤
        (20 * 16 + (B_rad : ℝ)) * (Real.log (D : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h2x_le_x2 (by positivity)
    have hc₀_mul : c₀ * (Real.log (D : ℝ)) ^ 2 =
        Real.log (8 * C_prob) * (Real.log (D : ℝ)) ^ 2 +
        (Real.log (C_deg + 1) * (20 * 16 + (B_rad : ℝ))) * (Real.log (D : ℝ)) ^ 2 +
        (p_prob : ℝ) * (Real.log (D : ℝ)) ^ 2 +
        (20 * 16 + (B_rad : ℝ)) * (Real.log (D : ℝ)) ^ 2 := by
      dsimp [c₀]; ring
    linarith
  have hc0_cube : c₀ * (Real.log (D : ℝ)) ^ 2 ≤ 100 * (Real.log (D : ℝ)) ^ 3 := by
    have hc1 : c₀ ≤ 100 * Real.log (D : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (Real.log (D : ℝ)))
    have hr : 100 * Real.log (D : ℝ) * (Real.log (D : ℝ)) ^ 2 = 100 * (Real.log (D : ℝ)) ^ 3 := by ring
    linarith
  have hle0 : Real.log (8 * C_prob) + (p_prob : ℝ) * Real.log (D : ℝ) +
      (E : ℝ) * (Real.log (C_deg + 1) + Real.log (D : ℝ)) - (kParam D : ℝ) * Real.log 10 ≤ 0 := by
    linarith [pow_nonneg hx_nn 3]
  exact (Real.exp_le_exp.2 hle0).trans (by simp)

/-- Finite geometric tail sum bound: for `0 ≤ ρ < 1`, `∑ j ∈ Icc a b, ρ^j ≤ ρ^a / (1 - ρ)`. -/
lemma sum_Icc_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, ρ ^ j ≤ ρ ^ a / (1 - ρ) := by
  by_cases hab : a ≤ b
  · have hmul : (1 - ρ) * ∑ j ∈ Finset.Icc a b, ρ ^ j ≤ ρ ^ a := by
      have htele : (1 - ρ) * ∑ j ∈ Finset.Icc a b, ρ ^ j = ρ ^ a - ρ ^ (b + 1) := by
        have hIcc : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun i => a + i) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun i _ j _ h => by omega)]
        simp_rw [pow_add, ← Finset.mul_sum]
        have hgs : ∑ x ∈ Finset.range (b + 1 - a), ρ ^ x =
            (1 - ρ ^ (b + 1 - a)) / (1 - ρ) := by
          have h := geom_sum_eq (ne_of_lt hρ1) (b + 1 - a)
          rw [h]
          have hne : 1 - ρ ≠ 0 := sub_ne_zero.2 hρ1.ne'
          field_simp [hne, sub_ne_zero.2 hρ1.ne]
          ring
        rw [hgs]
        have hne : 1 - ρ ≠ 0 := sub_ne_zero.2 hρ1.ne'
        have hpow : ρ ^ a * ρ ^ (b + 1 - a) = ρ ^ (b + 1) := by
          rw [← pow_add]; congr 1; omega
        field_simp [hne]
        rw [pow_succ'] at hpow
        linarith [show ρ ^ a * (1 - ρ ^ (b + 1 - a)) = ρ ^ a - ρ ^ a * ρ ^ (b + 1 - a) by ring]
      rw [htele]
      linarith [pow_nonneg hρ0 (b + 1)]
    exact (le_div_iff₀' (sub_pos.2 hρ1)).2 hmul
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hρ0 a) (sub_pos.2 hρ1).le

/-- Weighted geometric tail sum: `∑_{j ∈ Icc h b} j * ρ^(j - 2) ≤ (h + 1 / (1 - ρ)) * ρ^(h - 2) / (1 - ρ)`
for `2 ≤ h` and `0 ≤ ρ < 1`. -/
lemma sum_Icc_mul_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {h : ℕ} (hh : 2 ≤ h) (b : ℕ) :
    ∑ j ∈ Finset.Icc h b, (j : ℝ) * ρ ^ (j - 2) ≤
      ((h : ℝ) / (1 - ρ) + 1 / (1 - ρ) ^ 2) * ρ ^ (h - 2) := by
  by_cases hhb : h ≤ b
  · have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
    have hsplit : ∑ j ∈ Finset.Icc h b, (j : ℝ) * ρ ^ (j - 2) =
        ∑ i ∈ Finset.range (b + 1 - h), ((h + i : ℕ) : ℝ) * ρ ^ (h - 2 + i) := by
      have hIcc : Finset.Icc h b = (Finset.range (b + 1 - h)).image (fun i => h + i) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - h, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun i _ j _ h => by omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; omega
    rw [hsplit]
    have hsum1 : ∑ i ∈ Finset.range (b + 1 - h), ρ ^ i ≤ 1 / (1 - ρ) := by
      have hgeom := sum_Icc_pow_le hρ0 hρ1 0 (b - h)
      have hEq : Finset.range (b + 1 - h) = Finset.Icc 0 (b - h) := by
        ext x; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      simpa [hEq] using hgeom
    have hsum2 : ∑ i ∈ Finset.range (b + 1 - h), (i : ℝ) * ρ ^ i ≤ 1 / (1 - ρ) ^ 2 := by
      have htele : ∀ n : ℕ,
          (1 - ρ) * ∑ i ∈ Finset.range n, (i : ℝ) * ρ ^ i =
            ρ * (∑ i ∈ Finset.range n, ρ ^ i) - (n : ℝ) * ρ ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ihm, mul_add, pow_succ]
          push_cast
          ring
      have hmul : (1 - ρ) * ∑ i ∈ Finset.range (b + 1 - h), (i : ℝ) * ρ ^ i ≤
          ∑ i ∈ Finset.range (b + 1 - h), ρ ^ i := by
        rw [htele]
        have h1 : ρ * (∑ i ∈ Finset.range (b + 1 - h), ρ ^ i) ≤
            1 * (∑ i ∈ Finset.range (b + 1 - h), ρ ^ i) :=
          mul_le_mul_of_nonneg_right hρ1.le (Finset.sum_nonneg fun _ _ => pow_nonneg hρ0 _)
        have h2 : 0 ≤ ((b + 1 - h : ℕ) : ℝ) * ρ ^ (b + 1 - h) := by positivity
        linarith
      have h2 := hmul.trans hsum1
      rw [le_div_iff₀ (pow_pos h1m 2)]
      have h3 : (1 - ρ) * ∑ i ∈ Finset.range (b + 1 - h), (i : ℝ) * ρ ^ i ≤ (1 - ρ)⁻¹ := by
        simpa [one_div] using h2
      have h4 := mul_le_mul_of_nonneg_left h3 h1m.le
      have h5 : (1 - ρ) * (1 - ρ)⁻¹ = 1 := mul_inv_cancel₀ h1m.ne'
      nlinarith
    have hexpand : ∑ i ∈ Finset.range (b + 1 - h), ((h + i : ℕ) : ℝ) * ρ ^ (h - 2 + i) =
        ((h : ℝ) * ∑ i ∈ Finset.range (b + 1 - h), ρ ^ i +
          ∑ i ∈ Finset.range (b + 1 - h), (i : ℝ) * ρ ^ i) * ρ ^ (h - 2) := by
      rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_add, pow_add]
      ring
    rw [hexpand]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _)
    have hmulh := mul_le_mul_of_nonneg_left hsum1 (Nat.cast_nonneg h)
    calc (h : ℝ) * ∑ i ∈ Finset.range (b + 1 - h), ρ ^ i +
          ∑ i ∈ Finset.range (b + 1 - h), (i : ℝ) * ρ ^ i
        ≤ (h : ℝ) * (1 / (1 - ρ)) + 1 / (1 - ρ) ^ 2 := add_le_add hmulh hsum2
      _ = (h : ℝ) / (1 - ρ) + 1 / (1 - ρ) ^ 2 := by ring
  · have hempty : Finset.Icc h b = ∅ := Finset.Icc_eq_empty hhb
    rw [hempty, Finset.sum_empty]
    positivity [sub_pos.2 hρ1]

/-- For `0 < ρ < 1` and `ε > 0`, there exists a multiple of `6` (`g ≥ g₀`, `6 ≤ g`) such that
`ρ ^ (g - 2) < ε`. -/
lemma exists_mul_six_pow_lt {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) (g₀ : ℕ) :
    ∃ g : ℕ, g₀ ≤ g ∧ 6 ≤ g ∧ 6 ∣ g ∧ ρ ^ (g - 2) < ε := by
  have ht : Tendsto (fun m : ℕ => ρ ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 ht) ε hε
  let m := max 1 (max g₀ M)
  refine ⟨6 * m, ?_, ?_, ⟨m, rfl⟩, ?_⟩
  · have : g₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  · have : 1 ≤ m := le_max_left _ _
    omega
  · have hge : M ≤ 6 * m - 2 := by
      have h1 : 1 ≤ m := le_max_left _ _
      have h2 : M ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hdist := hM (6 * m - 2) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0 _)] at hdist
    exact hdist

/-- For `0 < ρ < 1` and `ε > 0`, there exists an even `h ≥ 6` such that for all `b`,
`4 * ∑ j ∈ Icc h b, j * ρ^(j - 2) < ε`. -/
lemma exists_even_linear_geom_lt {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ h : ℕ, 6 ≤ h ∧ Even h ∧
      ∀ b : ℕ, 4 * ∑ j ∈ Finset.Icc h b, (j : ℝ) * ρ ^ (j - 2) < ε := by
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  -- `(h / (1-ρ) + 1 / (1-ρ)^2) * ρ^(h-2) → 0` as `h → ∞`
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * ρ ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ρ ^ n) atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one hρ0.le hρ1
    have h2 : Tendsto (fun n : ℕ => 2 * ρ ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul 2
    simpa [add_mul] using h1.add h2
  have hcoeff : 0 < 4 * (1 / (1 - ρ) + 1 / (1 - ρ) ^ 2) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpow) (ε / (4 * (1 / (1 - ρ) + 1 / (1 - ρ) ^ 2)))
    (div_pos hε hcoeff)
  let h := 2 * max 3 (N + 1)
  have hh6 : 6 ≤ h := by dsimp [h]; omega
  have hheven : Even h := ⟨max 3 (N + 1), by dsimp [h]; omega⟩
  refine ⟨h, hh6, hheven, fun b => ?_⟩
  have hge : N ≤ h - 2 := by dsimp [h]; omega
  have hlt := hN (h - 2) hge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hcast : ((h - 2 : ℕ) : ℝ) + 2 = (h : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ h)]; ring
  rw [hcast] at hlt
  have hsum := sum_Icc_mul_pow_le hρ0.le hρ1 (by omega : 2 ≤ h) b
  have hbound : 4 * (((h : ℝ) / (1 - ρ) + 1 / (1 - ρ) ^ 2) * ρ ^ (h - 2)) ≤
      4 * (1 / (1 - ρ) + 1 / (1 - ρ) ^ 2) * ((h : ℝ) * ρ ^ (h - 2)) := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have hsub : (h : ℝ) / (1 - ρ) + 1 / (1 - ρ) ^ 2 ≤
        (1 / (1 - ρ) + 1 / (1 - ρ) ^ 2) * (h : ℝ) := by
      have : 1 / (1 - ρ) ^ 2 ≤ (1 / (1 - ρ) ^ 2) * (h : ℝ) :=
        le_mul_of_one_le_right (by positivity) hh1
      linarith [show (h : ℝ) / (1 - ρ) = (1 / (1 - ρ)) * (h : ℝ) by ring]
    have hm := mul_le_mul_of_nonneg_right hsub (pow_nonneg hρ0.le (h - 2))
    nlinarith
  have hstrict : 4 * (1 / (1 - ρ) + 1 / (1 - ρ) ^ 2) * ((h : ℝ) * ρ ^ (h - 2)) < ε := by
    have := mul_lt_mul_of_pos_left hlt hcoeff
    rwa [mul_div_cancel₀ _ hcoeff.ne'] at this
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hbound) hstrict

/-- Safe-density sum bound: for `α > 1`, `∑ j ∈ Icc 3 ℓ, (α⁻¹)^(j - 2) ≤ 1 / (α - 1)`. -/
lemma sum_inv_pow_le_inv_sub_one {α : ℝ} (hα : 1 < α) (ℓ : ℕ) :
    ∑ j ∈ Finset.Icc 3 ℓ, (α⁻¹) ^ (j - 2) ≤ 1 / (α - 1) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hinv0 : 0 ≤ α⁻¹ := (inv_pos.2 hα0).le
  have hinv1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  by_cases h3 : 3 ≤ ℓ
  · have hshift : ∑ j ∈ Finset.Icc 3 ℓ, (α⁻¹) ^ (j - 2) =
        ∑ i ∈ Finset.Icc 1 (ℓ - 2), (α⁻¹) ^ i := by
      refine Finset.sum_nbij (fun j => j - 2) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ hEq
        rcases Finset.mem_Icc.1 hj₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.1 hj₂ with ⟨h2, _⟩
        dsimp only at hEq
        omega
      · intro i hi
        rcases Finset.mem_Icc.1 hi with ⟨h1, h2⟩
        exact ⟨i + 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro j _; rfl
    rw [hshift]
    calc ∑ i ∈ Finset.Icc 1 (ℓ - 2), (α⁻¹) ^ i
        ≤ (α⁻¹) ^ 1 / (1 - α⁻¹) := sum_Icc_pow_le hinv0 hinv1 1 (ℓ - 2)
      _ = 1 / (α - 1) := by
          have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα.ne'
          have h1i : 1 - α⁻¹ ≠ 0 := sub_ne_zero.2 hinv1.ne'
          field_simp [hα0.ne', hsub, h1i]
  · have hempty : Finset.Icc 3 ℓ = ∅ := Finset.Icc_eq_empty h3
    rw [hempty, Finset.sum_empty]
    exact div_nonneg zero_le_one (sub_pos.2 hα).le

/-- Markov tail from a `k`-th moment bound `E[X^k] ≤ B^k` with `10 * B ≤ T`. -/
lemma tail_of_moment_pow {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (X : Ω → ℕ) (k : ℕ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    (h10 : 10 * B ≤ T)
    (hmoment : μ.expect (fun ω => (X ω : ℝ) ^ k) ≤ B ^ k) :
    μ.probOf {ω | T < (X ω : ℝ)} ≤ (10 : ℝ)⁻¹ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using μ.probOf_le_one _
  · have hsub : {ω | T < (X ω : ℝ)} ⊆ {ω | T ^ k ≤ (X ω : ℝ) ^ k} := by
      intro ω hω
      exact (pow_lt_pow_left₀ hω hT.le hk.ne').le
    have hmarkov := probOf_ge_le_expect_div μ (fun ω => (X ω : ℝ) ^ k)
      (fun ω => pow_nonneg (Nat.cast_nonneg _) k) (pow_pos hT k)
    calc μ.probOf {ω | T < (X ω : ℝ)}
        ≤ μ.probOf {ω | T ^ k ≤ (X ω : ℝ) ^ k} := μ.probOf_mono hsub
      _ ≤ μ.expect (fun ω => (X ω : ℝ) ^ k) / T ^ k := hmarkov
      _ ≤ B ^ k / T ^ k := div_le_div_of_nonneg_right hmoment (pow_pos hT k).le
      _ = (B / T) ^ k := (div_pow B T k).symm
      _ ≤ (10 : ℝ)⁻¹ ^ k := by
          refine pow_le_pow_left₀ (div_nonneg hB hT.le) ?_ k
          rw [div_le_iff₀ hT]
          linarith

end

end CFJM.Erasure
