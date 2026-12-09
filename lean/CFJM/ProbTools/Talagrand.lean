import CFJM.ProbTools.Basic
import CFJM.ProbTools.Concentration
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Binary Talagrand Convex-Distance Inequality (Section 3.1, Eq. `eq:tal`)

Self-contained proof of the binary case of Talagrand's convex-distance inequality on finite
independent Boolean product spaces `prodDist d` (`d : ι → FinDist Bool`):
- `talagrandDistSq A x`: squared convex mismatch distance `d_A(x)^2`.
- `talagrand_exp_moment_le`: `E[exp(d_A^2 / 4)] ≤ 1 / Pr(A)`.
- `talagrand_cert_tail`: direct weighted-Hamming certificate tail
  `Pr(B) ≤ exp(-u^2 / 4) / Pr(A)` for Theorem 1(b).
-/

namespace CFJM.ProbTools

open scoped BigOperators

section Definitions

/-- Simplex predicate: nonnegative weights on `A` summing to `1`. -/
def IsSimplexOn {ι : Type*} (A : Finset (ι → Bool)) (c : (ι → Bool) → ℝ) : Prop :=
  (∀ y ∈ A, 0 ≤ c y) ∧ ∑ y ∈ A, c y = 1

/-- Squared Euclidean norm of the convex combination of mismatch vectors against `x`. -/
def mismatchSq {ι : Type*} [Fintype ι] (x : ι → Bool) (A : Finset (ι → Bool))
    (c : (ι → Bool) → ℝ) : ℝ :=
  ∑ j : ι, (∑ y ∈ A, if x j ≠ y j then c y else 0) ^ 2

/-- Squared Talagrand convex distance `d_A(x)^2`. -/
noncomputable def talagrandDistSq {ι : Type*} [Fintype ι]
    (A : Finset (ι → Bool)) (x : ι → Bool) : ℝ :=
  sInf {r : ℝ | ∃ c : (ι → Bool) → ℝ, IsSimplexOn A c ∧ mismatchSq x A c = r}

lemma mismatchSq_nonneg {ι : Type*} [Fintype ι] (x : ι → Bool) (A : Finset (ι → Bool))
    (c : (ι → Bool) → ℝ) : 0 ≤ mismatchSq x A c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mismatchSet_bddBelow {ι : Type*} [Fintype ι] (A : Finset (ι → Bool)) (x : ι → Bool) :
    BddBelow {r : ℝ | ∃ c : (ι → Bool) → ℝ, IsSimplexOn A c ∧ mismatchSq x A c = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨c, _, rfl⟩
  exact mismatchSq_nonneg x A c

lemma mismatchSet_nonempty {ι : Type*} [Fintype ι] {A : Finset (ι → Bool)} (hA : A.Nonempty)
    (x : ι → Bool) :
    {r : ℝ | ∃ c : (ι → Bool) → ℝ, IsSimplexOn A c ∧ mismatchSq x A c = r}.Nonempty := by
  classical
  obtain ⟨y₀, hy₀⟩ := hA
  let c : (ι → Bool) → ℝ := fun y => if y = y₀ then 1 else 0
  refine ⟨mismatchSq x A c, c, ⟨?_, ?_⟩, rfl⟩
  · intro y _
    dsimp [c]
    split_ifs <;> norm_num
  · simp [c, hy₀]

lemma talagrandDistSq_nonneg {ι : Type*} [Fintype ι] (A : Finset (ι → Bool)) (x : ι → Bool) :
    0 ≤ talagrandDistSq A x := by
  apply Real.sInf_nonneg
  rintro r ⟨c, _, rfl⟩
  exact mismatchSq_nonneg x A c

lemma talagrandDistSq_le_mismatchSq {ι : Type*} [Fintype ι] {A : Finset (ι → Bool)}
    {x : ι → Bool} {c : (ι → Bool) → ℝ} (hc : IsSimplexOn A c) :
    talagrandDistSq A x ≤ mismatchSq x A c :=
  csInf_le (mismatchSet_bddBelow A x) ⟨c, hc, rfl⟩

/-- Dual lower bound: if a nonnegative unit-`ℓ²` weight vector `w` has inner product `≥ b`
with every mismatch vector from `x` to `y ∈ A`, then `b ^ 2 ≤ talagrandDistSq A x`. -/
lemma sq_le_talagrandDistSq_of_weight {ι : Type*} [Fintype ι]
    {A : Finset (ι → Bool)} (hA : A.Nonempty) (x : ι → Bool)
    (w : ι → ℝ) (_hw0 : ∀ j, 0 ≤ w j) (hw2 : ∑ j : ι, (w j) ^ 2 ≤ 1)
    {b : ℝ} (hb0 : 0 ≤ b)
    (hsep : ∀ y ∈ A, b ≤ ∑ j : ι, if x j ≠ y j then w j else 0) :
    b ^ 2 ≤ talagrandDistSq A x := by
  refine le_csInf (mismatchSet_nonempty hA x) ?_
  rintro r ⟨c, ⟨hc0, hcsum⟩, rfl⟩
  let s : ι → ℝ := fun j => ∑ y ∈ A, if x j ≠ y j then c y else 0
  have hb_le : b ≤ ∑ j : ι, w j * s j := by
    calc
      b = (∑ y ∈ A, c y) * b := by rw [hcsum, one_mul]
      _ = ∑ y ∈ A, c y * b := Finset.sum_mul _ _ _
      _ ≤ ∑ y ∈ A, c y * (∑ j : ι, if x j ≠ y j then w j else 0) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hsep y hy) (hc0 y hy)
      _ = ∑ y ∈ A, ∑ j : ι, (if x j ≠ y j then w j * c y else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = ∑ j : ι, ∑ y ∈ A, (if x j ≠ y j then w j * c y else 0) := Finset.sum_comm
      _ = ∑ j : ι, w j * s j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [s]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
  have hcs : (∑ j : ι, w j * s j) ^ 2 ≤ (∑ j : ι, (w j) ^ 2) * (∑ j : ι, (s j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w s
  have hms : mismatchSq x A c = ∑ j : ι, (s j) ^ 2 := rfl
  have hms_nn : 0 ≤ ∑ j : ι, (s j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    b ^ 2 ≤ (∑ j : ι, w j * s j) ^ 2 := pow_le_pow_left₀ hb0 hb_le 2
    _ ≤ (∑ j : ι, (w j) ^ 2) * (∑ j : ι, (s j) ^ 2) := hcs
    _ ≤ 1 * (∑ j : ι, (s j) ^ 2) := mul_le_mul_of_nonneg_right hw2 hms_nn
    _ = mismatchSq x A c := by rw [one_mul, hms]

end Definitions

section ScalarAndHolder

private lemma exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have h2 : Real.exp (1 / 4 : ℝ) = (Real.exp (-(1 / 4 : ℝ)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [h2]
  have h3 : (Real.exp (-(1 / 4 : ℝ)))⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h1
  linarith

private lemma exp_quarter_add_exp_neg_half_le_two :
    Real.exp (1 / 4 : ℝ) + Real.exp (-(1 / 2 : ℝ)) ≤ 2 := by
  set t : ℝ := Real.exp (1 / 4 : ℝ)
  have ht_ge : 1 ≤ t := Real.one_le_exp (by norm_num)
  have ht_le : t ≤ 4 / 3 := exp_quarter_le_four_thirds
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge
  have hneg : Real.exp (-(1 / 2 : ℝ)) = (t ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    dsimp [t]
    rw [sq, ← Real.exp_add]
    norm_num
  rw [hneg]
  have hpoly : t ^ 3 + 1 ≤ 2 * t ^ 2 := by
    have hfac : (t - 1) * (t ^ 2 - t - 1) ≤ 0 := by
      have h1 : 0 ≤ t - 1 := by linarith
      have h2 : t ^ 2 - t - 1 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    nlinarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hmul : (t + (t ^ 2)⁻¹) * t ^ 2 = t ^ 3 + 1 := by
    field_simp [ht_pos.ne']
  nlinarith

private lemma exp_sub_sq_le_two_sub_exp_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (t - t ^ 2) ≤ 2 - Real.exp (-t) := by
  let g : ℝ → ℝ := fun x => (2 - Real.exp (-x)) * Real.exp (x ^ 2 - x)
  have hderiv : ∀ x : ℝ, HasDerivAt g
      (2 * Real.exp (x ^ 2 - x) * (2 * x - 1 + (1 - x) * Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 2 - Real.exp (-x)) (Real.exp (-x)) x := by
      have ha : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x := ha.exp
      convert (hasDerivAt_const x (2 : ℝ)).sub hb using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 - x))
        (Real.exp (x ^ 2 - x) * (2 * x - 1)) x := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 - x) (2 * x - 1) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)
      exact hp.exp
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have hquad : 0 ≤ 2 * x - 1 + (1 - x) * Real.exp (-x) := by
        have hmul : (1 - x) * (1 - x) ≤ (1 - x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left hexp h1x
        nlinarith [sq_nonneg x]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hquad
  have hg0 : g 0 = 1 := by dsimp [g]; norm_num
  have hgt : 1 ≤ g t := by
    rw [← hg0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, by linarith⟩ ht0
  have hmul : Real.exp (t - t ^ 2) * g t = 2 - Real.exp (-t) := by
    dsimp [g]
    have hinv : Real.exp (t - t ^ 2) * Real.exp (t ^ 2 - t) = 1 := by
      rw [← Real.exp_add]
      have : (t - t ^ 2) + (t ^ 2 - t) = 0 := by ring
      rw [this, Real.exp_zero]
    calc
      Real.exp (t - t ^ 2) * ((2 - Real.exp (-t)) * Real.exp (t ^ 2 - t))
          = (2 - Real.exp (-t)) * (Real.exp (t - t ^ 2) * Real.exp (t ^ 2 - t)) := by ring
      _ = 2 - Real.exp (-t) := by rw [hinv, mul_one]
  have he_pos : 0 ≤ Real.exp (t - t ^ 2) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hgt he_pos
  linarith

/-- Key scalar optimization of Talagrand's induction: for `0 < p₀ ≤ 1`, there exists
`λ ∈ [0, 1]` with `p₀^(-λ) * exp((1 - λ)^2 / 4) ≤ 2 - p₀`. -/
private lemma talagrand_scalar_ineq {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ p₀ ^ (-l) * Real.exp ((1 - l) ^ 2 / 4) ≤ 2 - p₀ := by
  set l₀ : ℝ := -Real.log p₀
  have hl₀_nn : 0 ≤ l₀ := by
    dsimp [l₀]
    linarith [Real.log_nonpos hp0.le hp1]
  have hp₀_eq : p₀ = Real.exp (-l₀) := by
    dsimp [l₀]
    rw [neg_neg, Real.exp_log hp0]
  by_cases hhalf : l₀ ≤ 1 / 2
  · refine ⟨1 - 2 * l₀, by linarith, by linarith, ?_⟩
    have hrpow : p₀ ^ (-(1 - 2 * l₀)) = Real.exp (l₀ * (1 - 2 * l₀)) := by
      rw [Real.rpow_def_of_pos hp0]
      have hlog : Real.log p₀ = -l₀ := by dsimp [l₀]; ring
      rw [hlog]
      congr 1
      ring
    rw [hrpow, ← Real.exp_add]
    have hexp_eq : l₀ * (1 - 2 * l₀) + (1 - (1 - 2 * l₀)) ^ 2 / 4 = l₀ - l₀ ^ 2 := by ring
    rw [hexp_eq, hp₀_eq]
    exact exp_sub_sq_le_two_sub_exp_neg hl₀_nn hhalf
  · push Not at hhalf
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, one_pow]
    have hexp_le : Real.exp (-l₀) ≤ Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [hp₀_eq]
    linarith [exp_quarter_add_exp_neg_half_le_two]

/-- Finite-space Hölder inequality for `0 ≤ l ≤ 1`. -/
private lemma finDist_holder {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (f g : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    μ.expect (fun ω => f ω ^ l * g ω ^ (1 - l)) ≤
      (μ.expect f) ^ l * (μ.expect g) ^ (1 - l) := by
  by_cases hl_zero : l = 0
  · subst hl_zero
    simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
    exact le_rfl
  by_cases hl_one : l = 1
  · subst hl_one
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    exact le_rfl
  have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl_zero)
  have h1l_pos : 0 < 1 - l := sub_pos.2 (lt_of_le_of_ne hl1 hl_one)
  have hEf_nn : 0 ≤ μ.expect f := μ.expect_nonneg hf
  have hEg_nn : 0 ≤ μ.expect g := μ.expect_nonneg hg
  by_cases hEf0 : μ.expect f = 0
  · have hzero : μ.expect (fun ω => f ω ^ l * g ω ^ (1 - l)) = 0 := by
      unfold FinDist.expect
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hp : μ.prob ω = 0
      · simp [hp]
      · have hp_pos : 0 < μ.prob ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
        have hterm0 : μ.prob ω * f ω = 0 := by
          have hsum_nn : ∀ x ∈ (Finset.univ : Finset Ω), 0 ≤ μ.prob x * f x :=
            fun x _ => mul_nonneg (μ.nonneg x) (hf x)
          exact (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).1 hEf0 ω (Finset.mem_univ ω)
        have hf0 : f ω = 0 := (mul_eq_zero.1 hterm0).resolve_left hp_pos.ne'
        simp [hf0, hl_pos.ne']
    rw [hzero, hEf0, Real.zero_rpow hl_pos.ne', zero_mul]
  by_cases hEg0 : μ.expect g = 0
  · have hzero : μ.expect (fun ω => f ω ^ l * g ω ^ (1 - l)) = 0 := by
      unfold FinDist.expect
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hp : μ.prob ω = 0
      · simp [hp]
      · have hp_pos : 0 < μ.prob ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
        have hterm0 : μ.prob ω * g ω = 0 := by
          have hsum_nn : ∀ x ∈ (Finset.univ : Finset Ω), 0 ≤ μ.prob x * g x :=
            fun x _ => mul_nonneg (μ.nonneg x) (hg x)
          exact (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).1 hEg0 ω (Finset.mem_univ ω)
        have hg0 : g ω = 0 := (mul_eq_zero.1 hterm0).resolve_left hp_pos.ne'
        simp [hg0, h1l_pos.ne']
    rw [hzero, hEg0, Real.zero_rpow h1l_pos.ne', mul_zero]
  have hEf_pos : 0 < μ.expect f := lt_of_le_of_ne hEf_nn (Ne.symm hEf0)
  have hEg_pos : 0 < μ.expect g := lt_of_le_of_ne hEg_nn (Ne.symm hEg0)
  have hpt : ∀ ω : Ω,
      (f ω / μ.expect f) ^ l * (g ω / μ.expect g) ^ (1 - l) ≤
        l * (f ω / μ.expect f) + (1 - l) * (g ω / μ.expect g) := fun ω =>
    Real.geom_mean_le_arith_mean2_weighted hl0 h1l_pos.le
      (div_nonneg (hf ω) hEf_pos.le) (div_nonneg (hg ω) hEg_pos.le) (by ring)
  have hExp :
      μ.expect (fun ω => (f ω / μ.expect f) ^ l * (g ω / μ.expect g) ^ (1 - l)) ≤ 1 := by
    calc
      μ.expect (fun ω => (f ω / μ.expect f) ^ l * (g ω / μ.expect g) ^ (1 - l))
          ≤ μ.expect (fun ω => l * (f ω / μ.expect f) + (1 - l) * (g ω / μ.expect g)) :=
          μ.expect_mono hpt
      _ = l * (μ.expect f / μ.expect f) + (1 - l) * (μ.expect g / μ.expect g) := by
          rw [μ.expect_add, μ.expect_const_mul, μ.expect_const_mul]
          have hdivf : μ.expect (fun ω => f ω / μ.expect f) = μ.expect f / μ.expect f := by
            simp only [div_eq_mul_inv, mul_comm _ (μ.expect f)⁻¹]
            rw [μ.expect_const_mul]
          have hdivg : μ.expect (fun ω => g ω / μ.expect g) = μ.expect g / μ.expect g := by
            simp only [div_eq_mul_inv, mul_comm _ (μ.expect g)⁻¹]
            rw [μ.expect_const_mul]
          rw [hdivf, hdivg]
      _ = 1 := by
          rw [div_self hEf_pos.ne', div_self hEg_pos.ne']
          ring
  have hden_pos : 0 < (μ.expect f) ^ l * (μ.expect g) ^ (1 - l) :=
    mul_pos (Real.rpow_pos_of_pos hEf_pos l) (Real.rpow_pos_of_pos hEg_pos (1 - l))
  have hlhs_eq :
      μ.expect (fun ω => f ω ^ l * g ω ^ (1 - l)) =
        ((μ.expect f) ^ l * (μ.expect g) ^ (1 - l)) *
          μ.expect (fun ω => (f ω / μ.expect f) ^ l * (g ω / μ.expect g) ^ (1 - l)) := by
    rw [← μ.expect_const_mul]
    congr 1
    ext ω
    rw [Real.div_rpow (hf ω) hEf_pos.le, Real.div_rpow (hg ω) hEg_pos.le]
    have hfne : (μ.expect f) ^ l ≠ 0 := (Real.rpow_pos_of_pos hEf_pos l).ne'
    have hgne : (μ.expect g) ^ (1 - l) ≠ 0 := (Real.rpow_pos_of_pos hEg_pos (1 - l)).ne'
    field_simp [hfne, hgne]
  rw [hlhs_eq]
  simpa using mul_le_mul_of_nonneg_left hExp hden_pos.le

end ScalarAndHolder

section MainTheorem

private lemma talagrand_section_mix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (A : Finset (ι → Bool)) (b_lo b_hi : Bool) (hne : b_lo ≠ b_hi)
    (y : {i : ι // i ≠ i₀} → Bool)
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (A_lo A_hi : Finset ({i : ι // i ≠ i₀} → Bool))
    (hA_lo : ∀ z ∈ A_lo, insertCoord (α := fun _ => Bool) i₀ b_lo z ∈ A)
    (hA_hi : ∀ z ∈ A_hi, insertCoord (α := fun _ => Bool) i₀ b_hi z ∈ A)
    (hA_lo_ne : A_lo.Nonempty) (hA_hi_ne : A_hi.Nonempty) :
    talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) ≤
      l * talagrandDistSq A_lo y + (1 - l) * talagrandDistSq A_hi y + (1 - l) ^ 2 := by
  classical
  have hmix : ∀ (c₁ c₂ : ({i : ι // i ≠ i₀} → Bool) → ℝ),
      IsSimplexOn A_lo c₁ → IsSimplexOn A_hi c₂ →
      talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) ≤
        l * mismatchSq y A_lo c₁ + (1 - l) * mismatchSq y A_hi c₂ + (1 - l) ^ 2 := by
    intro c₁ c₂ ⟨hc1_nn, hc1_sum⟩ ⟨hc2_nn, hc2_sum⟩
    let embLo : ({i : ι // i ≠ i₀} → Bool) ↪ (ι → Bool) :=
      ⟨insertCoord (α := fun _ => Bool) i₀ b_lo, fun z₁ z₂ h => by
        ext j
        have := congrFun h j.1
        simpa [insertCoord, j.2] using this⟩
    let embHi : ({i : ι // i ≠ i₀} → Bool) ↪ (ι → Bool) :=
      ⟨insertCoord (α := fun _ => Bool) i₀ b_hi, fun z₁ z₂ h => by
        ext j
        have := congrFun h j.1
        simpa [insertCoord, j.2] using this⟩
    let c : (ι → Bool) → ℝ := fun x =>
      if x i₀ = b_lo then
        if (fun j : {i : ι // i ≠ i₀} => x j.1) ∈ A_lo then l * c₁ (fun j => x j.1) else 0
      else if x i₀ = b_hi then
        if (fun j : {i : ι // i ≠ i₀} => x j.1) ∈ A_hi then (1 - l) * c₂ (fun j => x j.1) else 0
      else 0
    have hc_sum_split :
        ∀ (f : (ι → Bool) → ℝ),
          (∑ x ∈ A, f x * c x) =
            l * (∑ z ∈ A_lo, f (insertCoord (α := fun _ => Bool) i₀ b_lo z) * c₁ z) +
              (1 - l) * (∑ z ∈ A_hi, f (insertCoord (α := fun _ => Bool) i₀ b_hi z) * c₂ z) := by
      intro f
      have hdisj : Disjoint (A_lo.map embLo) (A_hi.map embHi) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.1 hx1 with ⟨z₁, _, rfl⟩
        rcases Finset.mem_map.1 hx2 with ⟨z₂, _, hEq⟩
        have := congrFun hEq i₀
        change insertCoord (α := fun _ => Bool) i₀ b_hi z₂ i₀ =
            insertCoord (α := fun _ => Bool) i₀ b_lo z₁ i₀ at this
        simp only [insertCoord, ↓reduceDIte] at this
        exact hne this.symm
      have hsub : A_lo.map embLo ∪ A_hi.map embHi ⊆ A := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx1 | hx2
        · rcases Finset.mem_map.1 hx1 with ⟨z, hz, rfl⟩
          exact hA_lo z hz
        · rcases Finset.mem_map.1 hx2 with ⟨z, hz, rfl⟩
          exact hA_hi z hz
      have hzero_out : ∀ x ∈ A, x ∉ A_lo.map embLo ∪ A_hi.map embHi → f x * c x = 0 := by
        intro x _ hxnot
        suffices hc0 : c x = 0 by rw [hc0, mul_zero]
        dsimp [c]
        split_ifs with h1 h2 h3 h4
        · exfalso
          apply hxnot
          refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨fun j => x j.1, h2, ?_⟩)
          ext i
          change insertCoord (α := fun _ => Bool) i₀ b_lo (fun j => x j.1) i = x i
          by_cases hi : i = i₀
          · subst hi; simp [insertCoord, h1]
          · simp [insertCoord, hi]
        · rfl
        · exfalso
          apply hxnot
          refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨fun j => x j.1, h4, ?_⟩)
          ext i
          change insertCoord (α := fun _ => Bool) i₀ b_hi (fun j => x j.1) i = x i
          by_cases hi : i = i₀
          · subst hi; simp [insertCoord, h3]
          · simp [insertCoord, hi]
        · rfl
        · rfl
      rw [← Finset.sum_subset hsub hzero_out, Finset.sum_union hdisj,
          Finset.sum_map, Finset.sum_map, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hxi : insertCoord (α := fun _ => Bool) i₀ b_lo z i₀ = b_lo := by simp [insertCoord]
        have hproj : (fun j : {i : ι // i ≠ i₀} => insertCoord (α := fun _ => Bool) i₀ b_lo z j.1) = z := by
          ext j; simp [insertCoord, j.2]
        change f (insertCoord (α := fun _ => Bool) i₀ b_lo z) *
            c (insertCoord (α := fun _ => Bool) i₀ b_lo z) = _
        simp only [c, hxi, ↓reduceIte, hproj, hz]
        ring
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hxi : insertCoord (α := fun _ => Bool) i₀ b_hi z i₀ = b_hi := by simp [insertCoord]
        have hproj : (fun j : {i : ι // i ≠ i₀} => insertCoord (α := fun _ => Bool) i₀ b_hi z j.1) = z := by
          ext j; simp [insertCoord, j.2]
        change f (insertCoord (α := fun _ => Bool) i₀ b_hi z) *
            c (insertCoord (α := fun _ => Bool) i₀ b_hi z) = _
        simp only [c, hxi, hne.symm, ↓reduceIte, hproj, hz]
        ring
    have hc_simplex : IsSimplexOn A c := by
      refine ⟨?_, ?_⟩
      · intro x _
        dsimp [c]
        split_ifs with h1 h2 h3 h4
        · exact mul_nonneg hl0 (hc1_nn _ h2)
        · exact le_rfl
        · exact mul_nonneg (sub_nonneg.2 hl1) (hc2_nn _ h4)
        · exact le_rfl
        · exact le_rfl
      · have h := hc_sum_split (fun _ => 1)
        simp only [one_mul] at h
        rw [h, hc1_sum, hc2_sum]
        ring
    refine (talagrandDistSq_le_mismatchSq hc_simplex).trans ?_
    unfold mismatchSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hcoord0 :
        (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_lo y i₀ ≠ x i₀ then c x else 0) =
          1 - l := by
      have hconv :
          (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_lo y i₀ ≠ x i₀ then c x else 0) =
            ∑ x ∈ A, (if insertCoord (α := fun _ => Bool) i₀ b_lo y i₀ ≠ x i₀ then (1 : ℝ) else 0) * c x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hconv, hc_sum_split]
      have h1 : ∑ z ∈ A_lo,
          (if insertCoord (α := fun _ => Bool) i₀ b_lo y i₀ ≠
              insertCoord (α := fun _ => Bool) i₀ b_lo z i₀ then (1 : ℝ) else 0) * c₁ z = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [insertCoord]
      have h2 : ∑ z ∈ A_hi,
          (if insertCoord (α := fun _ => Bool) i₀ b_lo y i₀ ≠
              insertCoord (α := fun _ => Bool) i₀ b_hi z i₀ then (1 : ℝ) else 0) * c₂ z = 1 := by
        simpa [insertCoord, hne] using hc2_sum
      rw [h1, h2]
      ring
    rw [hcoord0]
    have hrest :
        ∑ j ∈ Finset.univ.erase i₀,
          (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_lo y j ≠ x j then c x else 0) ^ 2 ≤
        l * (∑ j : {i : ι // i ≠ i₀}, (∑ z ∈ A_lo, if y j ≠ z j then c₁ z else 0) ^ 2) +
          (1 - l) * (∑ j : {i : ι // i ≠ i₀}, (∑ z ∈ A_hi, if y j ≠ z j then c₂ z else 0) ^ 2) := by
      have heq_sum :
          ∑ j ∈ Finset.univ.erase i₀,
            (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_lo y j ≠ x j then c x else 0) ^ 2 =
          ∑ j : {i : ι // i ≠ i₀},
            (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_lo y j.1 ≠ x j.1 then c x else 0) ^ 2 := by
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [heq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hconv :
          (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_lo y j.1 ≠ x j.1 then c x else 0) =
            ∑ x ∈ A, (if insertCoord (α := fun _ => Bool) i₀ b_lo y j.1 ≠ x j.1 then (1 : ℝ) else 0) * c x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hconv, hc_sum_split]
      have h1 : ∀ z, (if insertCoord (α := fun _ => Bool) i₀ b_lo y j.1 ≠
            insertCoord (α := fun _ => Bool) i₀ b_lo z j.1 then (1 : ℝ) else 0) * c₁ z =
            if y j ≠ z j then c₁ z else 0 := by
        intro z; simp only [insertCoord, j.2, ↓reduceDIte]; split_ifs <;> ring
      have h2 : ∀ z, (if insertCoord (α := fun _ => Bool) i₀ b_lo y j.1 ≠
            insertCoord (α := fun _ => Bool) i₀ b_hi z j.1 then (1 : ℝ) else 0) * c₂ z =
            if y j ≠ z j then c₂ z else 0 := by
        intro z; simp only [insertCoord, j.2, ↓reduceDIte]; split_ifs <;> ring
      simp only [h1, h2]
      set s₁ : ℝ := ∑ z ∈ A_lo, if y j ≠ z j then c₁ z else 0
      set s₂ : ℝ := ∑ z ∈ A_hi, if y j ≠ z j then c₂ z else 0
      nlinarith [mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hl1)) (sq_nonneg (s₁ - s₂))]
    linarith
  have h1 : ∀ c₂, IsSimplexOn A_hi c₂ →
      talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) ≤
        l * talagrandDistSq A_lo y + (1 - l) * mismatchSq y A_hi c₂ + (1 - l) ^ 2 := by
    intro c₂ hc₂
    by_cases hlz : l = 0
    · obtain ⟨_, c₁, hc₁, _⟩ := mismatchSet_nonempty hA_lo_ne y
      have h := hmix c₁ c₂ hc₁ hc₂
      simpa [hlz] using h
    · have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hlz)
      have hbound :
          (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) -
              (1 - l) * mismatchSq y A_hi c₂ - (1 - l) ^ 2) / l ≤
            talagrandDistSq A_lo y := by
        refine le_csInf (mismatchSet_nonempty hA_lo_ne y) ?_
        rintro r ⟨c₁, hc₁, rfl⟩
        rw [div_le_iff₀ hl_pos]
        linarith [hmix c₁ c₂ hc₁ hc₂]
      rw [div_le_iff₀ hl_pos] at hbound
      linarith
  by_cases h1l : l = 1
  · obtain ⟨_, c₂, hc₂, _⟩ := mismatchSet_nonempty hA_hi_ne y
    have h := h1 c₂ hc₂
    simpa [h1l] using h
  · have h1l_pos : 0 < 1 - l := sub_pos.2 (lt_of_le_of_ne hl1 h1l)
    have hbound :
        (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) -
            l * talagrandDistSq A_lo y - (1 - l) ^ 2) / (1 - l) ≤
          talagrandDistSq A_hi y := by
      refine le_csInf (mismatchSet_nonempty hA_hi_ne y) ?_
      rintro r ⟨c₂, hc₂, rfl⟩
      rw [div_le_iff₀ h1l_pos]
      linarith [h1 c₂ hc₂]
    rw [div_le_iff₀ h1l_pos] at hbound
    linarith

private lemma talagrand_section_embed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (A : Finset (ι → Bool)) (b_src b_dst : Bool)
    (y : {i : ι // i ≠ i₀} → Bool)
    (A_src : Finset ({i : ι // i ≠ i₀} → Bool))
    (hA_src : ∀ z ∈ A_src, insertCoord (α := fun _ => Bool) i₀ b_src z ∈ A)
    (hA_src_ne : A_src.Nonempty) :
    talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_dst y) ≤
      talagrandDistSq A_src y + (if b_dst ≠ b_src then 1 else 0) := by
  classical
  have hstep : ∀ c, IsSimplexOn A_src c →
      talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_dst y) ≤
        mismatchSq y A_src c + (if b_dst ≠ b_src then 1 else 0) := by
    intro c ⟨hc_nn, hc_sum⟩
    let emb : ({i : ι // i ≠ i₀} → Bool) ↪ (ι → Bool) :=
      ⟨insertCoord (α := fun _ => Bool) i₀ b_src, fun z₁ z₂ h => by
        ext j
        have := congrFun h j.1
        simpa [insertCoord, j.2] using this⟩
    let c' : (ι → Bool) → ℝ := fun x =>
      if x i₀ = b_src then
        if (fun j : {i : ι // i ≠ i₀} => x j.1) ∈ A_src then c (fun j => x j.1) else 0
      else 0
    have hc'_sum :
        ∀ f : (ι → Bool) → ℝ,
          (∑ x ∈ A, f x * c' x) =
            ∑ z ∈ A_src, f (insertCoord (α := fun _ => Bool) i₀ b_src z) * c z := by
      intro f
      have hsub : A_src.map emb ⊆ A := by
        intro x hx
        rcases Finset.mem_map.1 hx with ⟨z, hz, rfl⟩
        exact hA_src z hz
      have hzero : ∀ x ∈ A, x ∉ A_src.map emb → f x * c' x = 0 := by
        intro x _ hxnot
        suffices h0 : c' x = 0 by rw [h0, mul_zero]
        dsimp [c']
        split_ifs with h1 h2
        · exfalso
          apply hxnot
          refine Finset.mem_map.2 ⟨fun j => x j.1, h2, ?_⟩
          ext i
          change insertCoord (α := fun _ => Bool) i₀ b_src (fun j => x j.1) i = x i
          by_cases hi : i = i₀
          · subst hi; simp [insertCoord, h1]
          · simp [insertCoord, hi]
        · rfl
        · rfl
      rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hxi : insertCoord (α := fun _ => Bool) i₀ b_src z i₀ = b_src := by simp [insertCoord]
      have hproj : (fun j : {i : ι // i ≠ i₀} => insertCoord (α := fun _ => Bool) i₀ b_src z j.1) = z := by
        ext j; simp [insertCoord, j.2]
      change f (insertCoord (α := fun _ => Bool) i₀ b_src z) *
          c' (insertCoord (α := fun _ => Bool) i₀ b_src z) = _
      simp only [c', hxi, ↓reduceIte, hproj, hz]
    have hc'_simplex : IsSimplexOn A c' := by
      refine ⟨?_, ?_⟩
      · intro x _
        dsimp [c']
        split_ifs with h1 h2
        · exact hc_nn _ h2
        · exact le_rfl
        · exact le_rfl
      · have h := hc'_sum (fun _ => 1)
        simp only [one_mul] at h
        rw [h, hc_sum]
    refine (talagrandDistSq_le_mismatchSq hc'_simplex).trans ?_
    unfold mismatchSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 :
        (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_dst y i₀ ≠ x i₀ then c' x else 0) ^ 2 =
          if b_dst ≠ b_src then 1 else 0 := by
      have hconv :
          (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_dst y i₀ ≠ x i₀ then c' x else 0) =
            ∑ x ∈ A, (if insertCoord (α := fun _ => Bool) i₀ b_dst y i₀ ≠ x i₀ then (1 : ℝ) else 0) * c' x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hconv, hc'_sum]
      by_cases hne : b_dst ≠ b_src
      · simp [insertCoord, hne, hc_sum]
      · simp [insertCoord, hne]
    rw [h0]
    have hrest :
        ∑ j ∈ Finset.univ.erase i₀,
          (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_dst y j ≠ x j then c' x else 0) ^ 2 =
        ∑ j : {i : ι // i ≠ i₀}, (∑ z ∈ A_src, if y j ≠ z j then c z else 0) ^ 2 := by
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => ?_)
      have hconv :
          (∑ x ∈ A, if insertCoord (α := fun _ => Bool) i₀ b_dst y j ≠ x j then c' x else 0) =
            ∑ x ∈ A, (if insertCoord (α := fun _ => Bool) i₀ b_dst y j ≠ x j then (1 : ℝ) else 0) * c' x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [hconv, hc'_sum]
      have hne : j ≠ i₀ := (Finset.mem_erase.1 hj).1
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [insertCoord, hne, ↓reduceDIte]
      split_ifs <;> ring
    rw [hrest, add_comm]
  have hbound :
      talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_dst y) -
          (if b_dst ≠ b_src then 1 else 0) ≤
        talagrandDistSq A_src y := by
    refine le_csInf (mismatchSet_nonempty hA_src_ne y) ?_
    rintro r ⟨c, hc, rfl⟩
    linarith [hstep c hc]
  linarith

private lemma talagrand_exp_moment_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n →
      ∀ (d : ι → FinDist Bool) (A : Finset (ι → Bool)),
        0 < (prodDist d).probOf (A : Set (ι → Bool)) →
        (prodDist d).expect (fun x => Real.exp (talagrandDistSq A x / 4)) ≤
          1 / (prodDist d).probOf (A : Set (ι → Bool))
  | 0, ι, _, _, hcard, d, A, hpos => by
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
      have hA_univ : (A : Set (ι → Bool)) = Set.univ := by
        obtain ⟨x₀, hx₀⟩ := (prodDist d).exists_of_probOf_pos hpos
        ext x
        simp only [Set.mem_univ, iff_true]
        have hx_eq : x = x₀ := funext fun i => IsEmpty.elim this i
        simpa [hx_eq] using hx₀
      have hprob1 : (prodDist d).probOf (A : Set (ι → Bool)) = 1 := by
        rw [hA_univ, (prodDist d).probOf_univ]
      rw [hprob1, div_one]
      have hdist0 : ∀ x : ι → Bool, talagrandDistSq A x = 0 := by
        intro x
        have hA_ne : A.Nonempty := by
          obtain ⟨x₀, hx₀⟩ := (prodDist d).exists_of_probOf_pos hpos
          exact ⟨x₀, hx₀⟩
        refine le_antisymm ?_ (talagrandDistSq_nonneg A x)
        obtain ⟨_, c, hc, _⟩ := mismatchSet_nonempty hA_ne x
        have hm0 : mismatchSq x A c = 0 := by
          unfold mismatchSq
          simp
        exact (talagrandDistSq_le_mismatchSq hc).trans_eq hm0
      simp only [hdist0, zero_div, Real.exp_zero, FinDist.expect_const]
      exact le_rfl
  | n + 1, ι, _, _, hcard, d, A, hpos => by
      classical
      have hne_i : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨i₀⟩ := hne_i
      let d' : {i : ι // i ≠ i₀} → FinDist Bool := fun j => d j.1
      let A_b : Bool → Finset ({i : ι // i ≠ i₀} → Bool) := fun b =>
        Finset.univ.filter fun y => insertCoord (α := fun _ => Bool) i₀ b y ∈ A
      let μ' := prodDist d'
      let pT : ℝ := μ'.probOf (A_b true : Set _)
      let pF : ℝ := μ'.probOf (A_b false : Set _)
      have hprob_split :
          (prodDist d).probOf (A : Set (ι → Bool)) =
            (d i₀).prob false * pF + (d i₀).prob true * pT := by
        rw [← (prodDist d).expect_ind, prodDist_expect_split_one d i₀]
        simp only [Fintype.sum_bool]
        have hsec : ∀ b : Bool,
            μ'.expect (fun y => FinDist.ind (A : Set (ι → Bool))
              (insertCoord (α := fun _ => Bool) i₀ b y)) =
            μ'.probOf (A_b b : Set _) := by
          intro b
          rw [← μ'.expect_ind]
          congr 1
          ext y
          by_cases hy : insertCoord (α := fun _ => Bool) i₀ b y ∈ A <;> simp [A_b, hy]
        rw [hsec false, hsec true]
        dsimp [pF, pT]
        ring
      have hcard' : Fintype.card {i : ι // i ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      let b_hi : Bool := if pF ≤ pT then true else false
      let b_lo : Bool := !b_hi
      have hne_b : b_lo ≠ b_hi := by
        dsimp [b_lo]
        cases b_hi <;> decide
      have hv_le_u : μ'.probOf (A_b b_lo : Set _) ≤ μ'.probOf (A_b b_hi : Set _) := by
        dsimp [b_hi, b_lo]
        split_ifs with h
        · exact h
        · exact le_of_lt (lt_of_not_ge h)
      set u : ℝ := μ'.probOf (A_b b_hi : Set _)
      set v : ℝ := μ'.probOf (A_b b_lo : Set _)
      set π : ℝ := (d i₀).prob b_lo
      have hπ_nn : 0 ≤ π := (d i₀).nonneg b_lo
      have hsum_d : (d i₀).prob false + (d i₀).prob true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using (d i₀).sum_eq_one
      have h1π_eq : (d i₀).prob b_hi = 1 - π := by
        dsimp [π, b_lo]
        cases hb : b_hi <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
      have h1π_nn : 0 ≤ 1 - π := h1π_eq ▸ (d i₀).nonneg b_hi
      have hprob_eq : (prodDist d).probOf (A : Set (ι → Bool)) = (1 - π) * u + π * v := by
        rw [hprob_split]
        have hhi_lo : (d i₀).prob false * pF + (d i₀).prob true * pT =
            (d i₀).prob b_hi * u + (d i₀).prob b_lo * v := by
          dsimp only [u, v, b_lo]
          cases hb : b_hi
          · simp only [Bool.not_false]; dsimp [pF, pT]
          · simp only [Bool.not_true]; dsimp [pF, pT]; ring
        rw [hhi_lo, h1π_eq]
      have hu_pos : 0 < u := by
        have hle : (1 - π) * u + π * v ≤ u := by nlinarith
        linarith
      have hA_hi_ne : (A_b b_hi).Nonempty := by
        obtain ⟨y₀, hy₀⟩ := μ'.exists_of_probOf_pos hu_pos
        exact ⟨y₀, hy₀⟩
      have hih_hi : μ'.expect (fun y => Real.exp (talagrandDistSq (A_b b_hi) y / 4)) ≤ 1 / u :=
        talagrand_exp_moment_aux n hcard' d' (A_b b_hi) hu_pos
      have hhi_bound :
          μ'.expect (fun y => Real.exp
              (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_hi y) / 4)) ≤
            1 / u := by
        refine (μ'.expect_mono fun y => ?_).trans hih_hi
        apply Real.exp_le_exp.2
        have hle := talagrand_section_embed i₀ A b_hi b_hi y (A_b b_hi)
          (fun z hz => (Finset.mem_filter.1 hz).2) hA_hi_ne
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hle
        linarith
      have hlo_bound :
          μ'.expect (fun y => Real.exp
              (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4)) ≤
            (2 - v / u) / u := by
        by_cases hv0 : v = 0
        · rw [hv0, zero_div, sub_zero]
          have hstep :
              μ'.expect (fun y => Real.exp
                  (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4)) ≤
                Real.exp (1 / 4 : ℝ) *
                  μ'.expect (fun y => Real.exp (talagrandDistSq (A_b b_hi) y / 4)) := by
            rw [← μ'.expect_const_mul]
            refine μ'.expect_mono fun y => ?_
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            have hle := talagrand_section_embed i₀ A b_hi b_lo y (A_b b_hi)
              (fun z hz => (Finset.mem_filter.1 hz).2) hA_hi_ne
            simp only [hne_b, ne_eq, not_false_eq_true, ↓reduceIte] at hle
            linarith
          have hexp2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
            linarith [exp_quarter_le_four_thirds]
          calc
            μ'.expect (fun y => Real.exp
                (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4))
                ≤ Real.exp (1 / 4 : ℝ) * (1 / u) :=
                hstep.trans (mul_le_mul_of_nonneg_left hih_hi (Real.exp_pos _).le)
            _ ≤ 2 * (1 / u) := mul_le_mul_of_nonneg_right hexp2 (by positivity)
            _ = 2 / u := by ring
        · have hv_pos : 0 < v := lt_of_le_of_ne (μ'.probOf_nonneg _) (Ne.symm hv0)
          have hA_lo_ne : (A_b b_lo).Nonempty := by
            obtain ⟨y₀, hy₀⟩ := μ'.exists_of_probOf_pos hv_pos
            exact ⟨y₀, hy₀⟩
          have hih_lo : μ'.expect (fun y => Real.exp (talagrandDistSq (A_b b_lo) y / 4)) ≤ 1 / v :=
            talagrand_exp_moment_aux n hcard' d' (A_b b_lo) hv_pos
          set p₀ : ℝ := v / u
          have hp0_pos : 0 < p₀ := div_pos hv_pos hu_pos
          have hp0_le1 : p₀ ≤ 1 := (div_le_one hu_pos).2 hv_le_u
          obtain ⟨l, hl0, hl1, hl_ineq⟩ := talagrand_scalar_ineq hp0_pos hp0_le1
          let f : ({i : ι // i ≠ i₀} → Bool) → ℝ :=
            fun y => Real.exp (talagrandDistSq (A_b b_lo) y / 4)
          let g : ({i : ι // i ≠ i₀} → Bool) → ℝ :=
            fun y => Real.exp (talagrandDistSq (A_b b_hi) y / 4)
          have hpt : ∀ y,
              Real.exp (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4) ≤
                Real.exp ((1 - l) ^ 2 / 4) * (f y ^ l * g y ^ (1 - l)) := by
            intro y
            have hmix := talagrand_section_mix i₀ A b_lo b_hi hne_b y l hl0 hl1
              (A_b b_lo) (A_b b_hi)
              (fun z hz => (Finset.mem_filter.1 hz).2)
              (fun z hz => (Finset.mem_filter.1 hz).2)
              hA_lo_ne hA_hi_ne
            have hrhs_eq :
                Real.exp ((1 - l) ^ 2 / 4) * (f y ^ l * g y ^ (1 - l)) =
                  Real.exp ((l * talagrandDistSq (A_b b_lo) y +
                    (1 - l) * talagrandDistSq (A_b b_hi) y + (1 - l) ^ 2) / 4) := by
              dsimp [f, g]
              rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
            rw [hrhs_eq]
            exact Real.exp_le_exp.2 (by linarith)
          have hhold := finDist_holder μ' f g (fun y => (Real.exp_pos _).le)
            (fun y => (Real.exp_pos _).le) hl0 hl1
          have hpow_le :
              (μ'.expect f) ^ l * (μ'.expect g) ^ (1 - l) ≤
                (1 / v) ^ l * (1 / u) ^ (1 - l) :=
            mul_le_mul (Real.rpow_le_rpow (μ'.expect_nonneg fun y => (Real.exp_pos _).le) hih_lo hl0)
              (Real.rpow_le_rpow (μ'.expect_nonneg fun y => (Real.exp_pos _).le) hih_hi
                (sub_nonneg.2 hl1))
              (Real.rpow_nonneg (μ'.expect_nonneg fun y => (Real.exp_pos _).le) _)
              (Real.rpow_nonneg (by positivity) _)
          have halg : (1 / v) ^ l * (1 / u) ^ (1 - l) = p₀ ^ (-l) / u := by
            have hv_eq : v = p₀ * u := by dsimp [p₀]; field_simp [hu_pos.ne']
            rw [hv_eq, one_div, one_div, mul_inv,
              Real.mul_rpow (inv_nonneg.2 hp0_pos.le) (inv_nonneg.2 hu_pos.le)]
            rw [mul_assoc, ← Real.rpow_add (inv_pos.2 hu_pos)]
            have hladd : l + (1 - l) = 1 := by ring
            rw [hladd, Real.rpow_one, Real.inv_rpow hp0_pos.le, ← Real.rpow_neg hp0_pos.le,
              div_eq_mul_inv]
          calc
            μ'.expect (fun y => Real.exp
                (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4))
                ≤ μ'.expect (fun y => Real.exp ((1 - l) ^ 2 / 4) * (f y ^ l * g y ^ (1 - l))) :=
                μ'.expect_mono hpt
            _ = Real.exp ((1 - l) ^ 2 / 4) * μ'.expect (fun y => f y ^ l * g y ^ (1 - l)) :=
                μ'.expect_const_mul _ _
            _ ≤ Real.exp ((1 - l) ^ 2 / 4) * ((1 / v) ^ l * (1 / u) ^ (1 - l)) :=
                mul_le_mul_of_nonneg_left (hhold.trans hpow_le) (Real.exp_pos _).le
            _ = (p₀ ^ (-l) * Real.exp ((1 - l) ^ 2 / 4)) / u := by rw [halg]; ring
            _ ≤ (2 - p₀) / u := div_le_div_of_nonneg_right hl_ineq hu_pos.le
      rw [prodDist_expect_split_one d i₀]
      have hsplit_exp :
          ∑ b : Bool, (d i₀).prob b * μ'.expect (fun y =>
              Real.exp (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b y) / 4)) =
            (1 - π) * μ'.expect (fun y => Real.exp
                (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_hi y) / 4)) +
            π * μ'.expect (fun y => Real.exp
                (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4)) := by
        simp only [Fintype.sum_bool]
        have hord :
            (d i₀).prob true * μ'.expect (fun y =>
                Real.exp (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ true y) / 4)) +
              (d i₀).prob false * μ'.expect (fun y =>
                Real.exp (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ false y) / 4)) =
            (d i₀).prob b_hi * μ'.expect (fun y =>
                Real.exp (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_hi y) / 4)) +
              (d i₀).prob b_lo * μ'.expect (fun y =>
                Real.exp (talagrandDistSq A (insertCoord (α := fun _ => Bool) i₀ b_lo y) / 4)) := by
          dsimp only [b_lo]
          cases hb : b_hi
          · simp only [Bool.not_false]; ring
          · simp only [Bool.not_true]
        rw [hord, h1π_eq]
      rw [hsplit_exp, hprob_eq]
      have hcomb :
          (1 - π) * (1 / u) + π * ((2 - v / u) / u) ≤ 1 / ((1 - π) * u + π * v) := by
        have hden : 0 < (1 - π) * u + π * v := by linarith [hprob_eq]
        rw [le_div_iff₀ hden]
        have hmul_eq :
            ((1 - π) * (1 / u) + π * ((2 - v / u) / u)) * ((1 - π) * u + π * v) =
              1 - (π * (1 - v / u)) ^ 2 := by
          field_simp [hu_pos.ne']
          ring
        rw [hmul_eq]
        nlinarith [sq_nonneg (π * (1 - v / u))]
      exact (add_le_add (mul_le_mul_of_nonneg_left hhi_bound h1π_nn)
        (mul_le_mul_of_nonneg_left hlo_bound hπ_nn)).trans hcomb

/-- **Talagrand's convex-distance inequality (binary case, Eq. `eq:tal`)**:
For any finite independent Boolean product `prodDist d` and any event `A` of positive
probability, `E[exp(d_A^2 / 4)] ≤ 1 / Pr(A)`. -/
theorem talagrand_exp_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) (A : Finset (ι → Bool))
    (hpos : 0 < (prodDist d).probOf (A : Set (ι → Bool))) :
    (prodDist d).expect (fun x => Real.exp (talagrandDistSq A x / 4)) ≤
      1 / (prodDist d).probOf (A : Set (ι → Bool)) :=
  talagrand_exp_moment_aux (Fintype.card ι) rfl d A hpos

/-- Exponential Markov tail from Talagrand's inequality (`d_A(x) ≥ u`). -/
theorem talagrand_dist_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) (A : Finset (ι → Bool))
    (hpos : 0 < (prodDist d).probOf (A : Set (ι → Bool)))
    {u : ℝ} :
    (prodDist d).probOf {x | u ^ 2 ≤ talagrandDistSq A x} ≤
      Real.exp (- u ^ 2 / 4) / (prodDist d).probOf (A : Set (ι → Bool)) := by
  have hsub : {x | u ^ 2 ≤ talagrandDistSq A x} ⊆
      {x | Real.exp (u ^ 2 / 4) ≤ Real.exp (talagrandDistSq A x / 4)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact Real.exp_le_exp.2 (by linarith)
  have hmarkov := probOf_ge_le_expect_div (prodDist d)
    (fun x => Real.exp (talagrandDistSq A x / 4)) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (u ^ 2 / 4))
  have hmom := talagrand_exp_moment_le d A hpos
  calc
    (prodDist d).probOf {x | u ^ 2 ≤ talagrandDistSq A x}
        ≤ (prodDist d).probOf {x | Real.exp (u ^ 2 / 4) ≤ Real.exp (talagrandDistSq A x / 4)} :=
        (prodDist d).probOf_mono hsub
    _ ≤ (prodDist d).expect (fun x => Real.exp (talagrandDistSq A x / 4)) / Real.exp (u ^ 2 / 4) :=
        hmarkov
    _ ≤ (1 / (prodDist d).probOf (A : Set (ι → Bool))) / Real.exp (u ^ 2 / 4) :=
        div_le_div_of_nonneg_right hmom (Real.exp_pos _).le
    _ = Real.exp (- u ^ 2 / 4) / (prodDist d).probOf (A : Set (ι → Bool)) := by
        rw [div_div, mul_comm, ← div_div, one_div, ← Real.exp_neg, neg_div]

/-- **Certificate-form Talagrand tail** (used directly in Theorem 1(b)):
If every `x ∈ B` admits a nonnegative unit-`ℓ²` weight vector `w` having weighted Hamming
distance at least `u ≥ 0` to every `y ∈ A`, then `Pr(B) ≤ exp(-u^2 / 4) / Pr(A)`. -/
theorem talagrand_cert_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) (A : Finset (ι → Bool)) (B : Set (ι → Bool))
    (hpos : 0 < (prodDist d).probOf (A : Set (ι → Bool)))
    {u : ℝ} (hu0 : 0 ≤ u)
    (hcert : ∀ x ∈ B, ∃ w : ι → ℝ,
      (∀ j, 0 ≤ w j) ∧ (∑ j : ι, (w j) ^ 2 ≤ 1) ∧
      (∀ y ∈ A, u ≤ ∑ j : ι, if x j ≠ y j then w j else 0)) :
    (prodDist d).probOf B ≤
      Real.exp (- u ^ 2 / 4) / (prodDist d).probOf (A : Set (ι → Bool)) := by
  have hA_ne : A.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := (prodDist d).exists_of_probOf_pos hpos
    exact ⟨y₀, hy₀⟩
  have hsub : B ⊆ {x | u ^ 2 ≤ talagrandDistSq A x} := by
    intro x hx
    obtain ⟨w, hw0, hw2, hsep⟩ := hcert x hx
    exact sq_le_talagrandDistSq_of_weight hA_ne x w hw0 hw2 hu0 hsep
  exact ((prodDist d).probOf_mono hsub).trans (talagrand_dist_tail d A hpos)

end MainTheorem

end CFJM.ProbTools
