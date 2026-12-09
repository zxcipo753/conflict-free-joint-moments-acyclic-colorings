import CFJM.Nibble.DistAndLocality
import CFJM.Nibble.Marginal
import CFJM.Nibble.Split

namespace CFJM.Nibble

open scoped BigOperators
open CFJM.SpecGate CFJM.ProbTools CFJM.Contracts
open Filter

noncomputable section

theorem exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hpos : 0 < 1 - u := by linarith only [hu1]
  have h := one_sub_le_exp_neg u
  rw [Real.exp_neg] at h
  apply ((le_inv_comm₀ (Real.exp_pos _) hpos).2 h).trans
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith only [mul_nonneg hu0 (show 0 ≤ 1 - 2 * u by linarith only [hu1])]

theorem one_add_pow_le_one_add_two_mul {a : ℝ} {h : ℕ} (ha : 0 ≤ a)
    (hah : (h : ℝ) * a ≤ 1 / 2) : (1 + a) ^ h ≤ 1 + 2 * ((h : ℝ) * a) := by
  calc
    _ ≤ (Real.exp a) ^ h := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using add_one_le_exp a) _
    _ = Real.exp ((h : ℝ) * a) := (Real.exp_nat_mul a h).symm
    _ ≤ _ := exp_le_one_add_two_mul (mul_nonneg (Nat.cast_nonneg _) ha) hah

theorem log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  apply (le_div_iff₀ hδ).2
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h
  linarith only [h, mul_comm δ (Real.log x)]

theorem d_ge_half_rpow (cal : MetaCalendar) (D : ℕ) (h : 2 ≤ (D : ℝ) ^ cal.ν) :
    (D : ℝ) ^ cal.ν / 2 ≤ (cal.d D : ℝ) ∧ 0 < (cal.d D : ℝ) := by
  have hf : (D : ℝ) ^ cal.ν < (cal.d D : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor <;> linarith only [h, hf]

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
variable {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}

theorem resDeg_le_Q {hp : HostParams} (hHyp : H.SatisfiesHypotheses hp D Q) (v : Res) :
    H.resDeg v ≤ Q := by
  by_cases hv : v ∈ H.targets
  · exact (hHyp.H1_target_deg v hv).2
  · exact (hHyp.H1_other_deg v hv).trans hHyp.H1_Q_ge

theorem sharedAssigns_card_le_sq {confs : Finset (Finset Assign)} {S : Finset Assign}
    (hS : IsPrunedHost H confs cal D S) (U : Finset Res) :
    (sharedAssigns H S U).card ≤ U.card * U.card := by
  apply (sharedAssigns_card_le_choose H hS U).trans
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem falling_factorial_tail_hetero {ι Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (E : ι → Ω → Prop) (b : ι → ℝ) (hb : ∀ v ∈ s, 0 ≤ b v)
    (l : ℕ) {t : ℝ} (ht : (l : ℝ) < t)
    (hjoint : ∀ f : Fin l ↪ s, μ.probOf {ω | ∀ j, E (f j).1 ω} ≤ ∏ j, b (f j).1) :
    μ.probOf {ω | t ≤ (countPred s E ω : ℝ)} ≤ ((∑ v ∈ s, b v) / (t - l)) ^ l := by
  classical
  rw [div_pow]
  refine probOf_ge_le_expect_descFactorial_div μ _ _ ?_ ht
  let emb : (Fin l ↪ s) ↪ (Fin l → s) := ⟨fun f => f.toFun, Function.Embedding.coe_injective⟩
  let w (f : Fin l → s) := ∏ j, b (f j).1
  have eq : (fun ω => ((countPred s E ω).descFactorial l : ℝ)) =
      fun ω => ∑ f : Fin l ↪ s, FinDist.ind {z | ∀ j, E (f j).1 z} ω :=
    funext (descFactorial_card_filter_eq_sum s E l)
  rw [eq, μ.expect_sum]
  calc
    _ ≤ ∑ f : Fin l ↪ s, w (emb f) := Finset.sum_le_sum fun f _ =>
      (μ.expect_ind _).le.trans (hjoint f)
    _ = ∑ f ∈ Finset.univ.map emb, w f := (Finset.sum_map ..).symm
    _ ≤ ∑ f : Fin l → s, w f := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun f _ _ => Finset.prod_nonneg fun j _ => hb _ (f j).2)
    _ = _ := by rw [← Finset.sum_coe_sort s b, Fintype.sum_pow]

private abbrev lengthAt (D : ℕ) (θ : ℝ) := ⌊(D : ℝ) ^ θ⌋₊

private theorem eventually_power {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ D : ℕ in atTop, C ≤ (D : ℝ) ^ r := by
  obtain ⟨N, hN⟩ := power_threshold hr (le_max_right C 0)
  exact eventually_atTop.2 ⟨N, fun D hd => (le_max_left C 0).trans (hN D hd)⟩

private theorem eventually_monomial {p q c : ℝ} (hpq : p < q) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ D : ℕ in atTop, C * (D : ℝ) ^ p ≤ c * (D : ℝ) ^ q := by
  filter_upwards [eventually_ge_atTop 1, eventually_power (sub_pos.mpr hpq) (C / c)]
    with D hD h
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h) (Real.rpow_nonneg hd.le p)
  have eq : (D : ℝ) ^ (q - p) * (D : ℝ) ^ p = (D : ℝ) ^ q := by
    rw [← Real.rpow_add hd, sub_add_cancel]
  calc
    _ ≤ _ := hh
    _ = c * ((D : ℝ) ^ (q - p) * (D : ℝ) ^ p) := by ring
    _ = _ := by rw [eq]

private def budget (D : ℕ) (θ : ℝ) : ℝ :=
  ((lengthAt D θ + lengthAt D θ * lengthAt D θ : ℕ) : ℝ)

private theorem eventually_budget {θ ε : ℝ} (hθ : 0 < θ) (hθ₂ : 2 * θ < cal.ν)
    (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ D : ℕ in atTop, budget D θ * C / (cal.d D : ℝ) ≤ ε := by
  filter_upwards [eventually_ge_atTop 1, eventually_power cal.ν_pos 2,
    eventually_monomial hθ₂ (half_pos hε) (2 * C)] with D hD hν h
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hd := d_ge_half_rpow cal D hν
  let u := (D : ℝ) ^ θ
  have hu : 1 ≤ u := Real.one_le_rpow hD1 hθ.le
  have hl : (lengthAt D θ : ℝ) ≤ u := Nat.floor_le (by positivity)
  have hbudget : budget D θ ≤ 2 * (u * u) := by
    unfold budget
    push_cast
    have hsq := mul_le_mul hl hl (Nat.cast_nonneg _) (by linarith only [hu])
    nlinarith only [hl, hsq, mul_le_mul_of_nonneg_left hu (by linarith only [hu] : 0 ≤ u)]
  have heq : (D : ℝ) ^ (2 * θ) = u * u := by
    rw [two_mul, Real.rpow_add (Nat.cast_pos.mpr hD : (0 : ℝ) < D)]
  rw [heq] at h
  apply (div_le_iff₀ hd.2).2
  nlinarith only [mul_le_mul_of_nonneg_right hbudget hC, h,
    mul_le_mul_of_nonneg_left hd.1 hε.le]

private theorem distribute {α : Type*} (U : Finset α) {c δ : ℝ} {n : ℕ}
    (b : α → ℝ) (hb : ∀ v ∈ U, 0 ≤ b v) (hc : 0 ≤ c)
    (hn : n ≤ U.card * U.card) (hs : (U.card : ℝ) * c ≤ min (1 / 2) δ) :
    (∏ v ∈ U, b v) * (1 + c) ^ n ≤ ∏ v ∈ U, b v * (1 + 2 * δ) := by
  have h := one_add_pow_le_one_add_two_mul hc (hs.trans (min_le_left ..))
  have h' : (1 + c) ^ U.card ≤ 1 + 2 * δ := by
    linarith only [h, hs.trans (min_le_right ..)]
  have hg := pow_le_pow_right₀ (show 1 ≤ 1 + c by linarith only [hc]) hn
  rw [pow_mul] at hg
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_left
    (hg.trans (pow_le_pow_left₀ (pow_nonneg (by positivity) _) h' _)) (Finset.prod_nonneg hb)

private abbrev RK (cal : MetaCalendar) (Assign : Type) :=
  Assign → Option (Fin cal.R) × (Fin cal.R → Bool)

private abbrev mat (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (S : Finset Assign) (i : ℕ) (rk : RK cal Assign) :=
  nibbleMatching H (augConflicts H cal.hp D) S (fun x => (rk x).1) (fun x => (rk x).2) i

private abbrev cond (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D : ℕ} (hKd : cal.K ≤ cal.d D) (S : Finset Assign) :=
  nibbleCondDist H (augConflicts H cal.hp D) cal hKd S

private def piAt (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (S : Finset Assign) (i : ℕ) (v : Res) : ℝ :=
  (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ)

private def center (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (Q i : ℕ) (v : Res) :=
  cal.τAt i * (H.resDeg v : ℝ) / (Q : ℝ)

private def regular (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D Q : ℕ)
    (S : Finset Assign) (v : Res) : Prop :=
  |(resDegIn H S v : ℝ) - (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)| ≤ cal.ζ * cal.d D

private theorem dpos (hKd : cal.K ≤ cal.d D) : 0 < (cal.d D : ℝ) :=
  Nat.cast_pos.mpr (cal.K_pos.trans hKd)

private structure RoundLaw (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D : ℕ} (hKd : cal.K ≤ cal.d D) (S : Finset Assign) (i : ℕ) : Prop where
  pin : ∀ x ∈ S, (cond H cal hKd S).probOf {rk | selectedBy H (augConflicts H cal.hp D) S
    (fun y => (rk y).1) (fun y => (rk y).2) i x} = cal.τAt i / (cal.d D : ℝ)
  blank : ∀ v, (cond H cal hKd S).probOf {rk | v ∈ H.vac (mat H cal D S i rk)} =
    1 - piAt H cal D S i v

private theorem pi_unit {hKd : cal.K ≤ cal.d D} {S : Finset Assign} {i : ℕ}
    (law : RoundLaw H cal hKd S i) (hi : i ≤ cal.R) (v : Res) :
    0 ≤ piAt H cal D S i v ∧ piAt H cal D S i v ≤ 1 := by
  have hn := (cond H cal hKd S).probOf_nonneg {rk | v ∈ H.vac (mat H cal D S i rk)}
  rw [law.blank v] at hn
  exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (τAt_bounds cal hi).1) (Nat.cast_nonneg _),
    by linarith only [hn]⟩

private theorem pi_close {S : Finset Assign} {i : ℕ} (hKd : cal.K ≤ cal.d D)
    (hQ : 0 < (Q : ℝ)) (hi : i ≤ cal.R) {v : Res} (hr : regular H cal D Q S v) :
    |piAt H cal D S i v - center H cal Q i v| ≤ cal.ζ := by
  have hd := dpos hKd
  have ht := τAt_bounds cal hi
  have eq : piAt H cal D S i v - center H cal Q i v =
      ((resDegIn H S v : ℝ) - (cal.d D : ℝ) * H.resDeg v / Q) * cal.τAt i / cal.d D := by
    unfold piAt center
    field_simp [hd.ne', hQ.ne']
  rw [eq, abs_div, abs_mul, abs_of_nonneg ht.1, abs_of_pos hd, div_le_iff₀ hd]
  apply (mul_le_mul_of_nonneg_right hr ht.1).trans
  exact mul_le_of_le_one_right (mul_nonneg cal.hζ0.le hd.le) (ht.2.trans cal.τ_lt_one.le)

private def JointSmall (cal : MetaCalendar) (D : ℕ) (θ ε : ℝ) : Prop :=
  budget D θ * (cal.K : ℝ) ^ 2 / cal.d D ≤ ε ∧
  budget D θ * cal.K / cal.d D ≤ ε / 2 ∧
  (lengthAt D θ : ℝ) * ((cal.K : ℝ) / ((cal.d D : ℝ) * (bMin cal) ^ cal.hp.s)) ≤
    min (1 / 2) (ε / 4)

private theorem eventually_jointSmall {θ ε : ℝ} (hθ : 0 < θ) (hθ₂ : 2 * θ < cal.ν)
    (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, JointSmall cal D θ ε := by
  have hb := pow_pos (bMin_pos cal) cal.hp.s
  filter_upwards [eventually_budget hθ hθ₂ hε (sq_nonneg (cal.K : ℝ)),
    eventually_budget hθ hθ₂ (half_pos hε) (Nat.cast_nonneg cal.K),
    eventually_budget hθ hθ₂ (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 4))
      (div_nonneg (Nat.cast_nonneg cal.K) hb.le)] with D h₁ h₂ h₃
  refine ⟨h₁, h₂, le_trans ?_ h₃⟩
  have hL : (lengthAt D θ : ℝ) ≤ budget D θ := Nat.cast_le.mpr (Nat.le_add_right ..)
  calc
    _ = (lengthAt D θ : ℝ) * ((cal.K : ℝ) / (bMin cal) ^ cal.hp.s) / cal.d D := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (div_nonneg (Nat.cast_nonneg _) hb.le)) (Nat.cast_nonneg _)

private theorem fixed_joint {hKd : cal.K ≤ cal.d D} (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {S : Finset Assign} (hS : IsPrunedHost H (augConflicts H cal.hp D) cal D S)
    {i : ℕ} (hi : i ≤ cal.R) (law : RoundLaw H cal hKd S i)
    {θ ε : ℝ} (hε : 0 < ε) (small : JointSmall cal D θ ε)
    (F : Finset Assign) (U : Finset Res) (hs : F ⊆ S) (hm : H.IsMatching F)
    (sep : ∀ x ∈ F, ∀ v ∈ U, v ∉ H.res x) (size : F.card + U.card ≤ lengthAt D θ) :
    (cond H cal hKd S).probOf {rk | F ⊆ mat H cal D S i rk ∧ U ⊆ H.vac (mat H cal D S i rk)} ≤
      ((cal.τAt i + ε) / cal.d D) ^ F.card * ∏ v ∈ U, (1 - piAt H cal D S i v + ε) := by
  classical
  let Y := sharedAssigns H S U
  let m : ℝ := ((F.card + U.card + Y.card : ℕ) : ℝ)
  let c := (cal.K : ℝ) / ((cal.d D : ℝ) * (bMin cal) ^ cal.hp.s)
  let p := cal.τAt i / (cal.d D : ℝ) + m * (cal.K : ℝ)^2 / (cal.d D : ℝ)^2
  let b (v : Res) := min (1 : ℝ) (1 - piAt H cal D S i v + m * cal.K / cal.d D)
  have hY : Y.card ≤ U.card * U.card := sharedAssigns_card_le_sq hS U
  have hU : U.card ≤ lengthAt D θ := (Nat.le_add_left ..).trans size
  have hmb : m ≤ budget D θ := Nat.cast_le.mpr (Nat.add_le_add size
    (hY.trans (Nat.mul_le_mul hU hU)))
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hτ := (τAt_bounds cal hi).1
  have hd := dpos hKd
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hpin : p ≤ (cal.τAt i + ε) / cal.d D := by
    have h : m * (cal.K : ℝ)^2 / cal.d D ≤ ε := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmb (sq_nonneg _)) hd.le).trans small.1
    dsimp only [p]
    rw [sq (cal.d D : ℝ), ← div_div, ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl h) hd.le
  have hbe : m * cal.K / cal.d D ≤ ε / 2 := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmb (Nat.cast_nonneg _)) hd.le).trans small.2.1
  have hb0 (v : Res) : 0 ≤ b v := le_min zero_le_one
    (add_nonneg (sub_nonneg.mpr (pi_unit law hi v).2) (by positivity))
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (mul_nonneg hd.le (pow_nonneg (bMin_pos cal).le _))
  have hdist := distribute U b (fun v _ => hb0 v) hc hY
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) hc).trans small.2.2)
  have hb (v : Res) : b v * (1 + 2 * (ε / 4)) ≤ 1 - piAt H cal D S i v + ε := by
    have h₁ : b v ≤ 1 := min_le_left ..
    have h₂ : b v ≤ 1 - piAt H cal D S i v + m * cal.K / cal.d D := min_le_right ..
    nlinarith only [h₂, hbe, mul_le_mul_of_nonneg_right h₁ hε.le]
  have h := lemma_joint_of_marginals H cal hKd hHyp S hS F U hs hm sep i hi law.pin law.blank
  change _ ≤ p ^ F.card * (∏ v ∈ U, b v) * (1 + c) ^ Y.card at h
  rw [mul_assoc] at h
  apply h.trans
  exact mul_le_mul (pow_le_pow_left₀ hp0 hpin _) (hdist.trans
    (Finset.prod_le_prod₀ (fun v _ => mul_nonneg (hb0 v) (by positivity)) (fun v _ => hb v)))
    (mul_nonneg (Finset.prod_nonneg fun v _ => hb0 v) (pow_nonneg (by positivity) _))
    (pow_nonneg (div_nonneg (add_nonneg hτ hε.le) hd.le) _)

private def remaining (H : MatchingHostSpec Res Assign) (U : Finset Res) (A : Finset Assign) :
    Finset Res := by
  classical
  exact U.filter fun v => ∀ y ∈ A, v ∉ H.res y

private abbrev Choices (H : MatchingHostSpec Res Assign) (S : Finset Assign) (B : Finset Res) :=
  (v : B) → ↥(factorMembers H S (.inl v.val))

private def pins {S : Finset Assign} {B : Finset Res} (A : Finset Assign) (g : Choices H S B) :=
  A ∪ Finset.univ.image (fun v => (g v).val)

private def valid {S : Finset Assign} {B : Finset Res} (A : Finset Assign) (g : Choices H S B)
    (l : ℕ) : Prop :=
  H.IsMatching (pins A g) ∧ (pins A g).card = A.card + B.card ∧ A.card + B.card ≤ l

private theorem cover_witness {S M : Finset Assign} (hMS : M ⊆ S) (hm : H.IsMatching M)
    {U : Finset Res} (hc : ∀ v ∈ U, v ∉ H.vac M) :
    ∃ A ∈ (sharedAssigns H S U).powerset, ∃ g : Choices H S (remaining H U A),
      valid A g U.card ∧ pins A g ⊆ M := by
  classical
  have ex (v : U) : ∃ x ∈ M, v.val ∈ H.res x := by
    simpa [MatchingHostSpec.vac] using hc v v.property
  choose f hf hv using ex
  let T := Finset.univ.image f
  have hT : T ⊆ M := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf v
  let A := T.filter fun x => 2 ≤ (H.res x ∩ U).card
  let B := remaining H U A
  have hAU : A ⊆ sharedAssigns H S U := by
    intro x hx
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hMS (hT ht), hs⟩
  let liftV (v : B) : U := ⟨v.val, (Finset.mem_filter.mp v.property).1⟩
  let g (v : B) : ↥(factorMembers H S (.inl v.val)) :=
    ⟨f (liftV v), (mem_factorMembers_inl_iff H S _ _).mpr ⟨hMS (hf (liftV v)), hv (liftV v)⟩⟩
  have outside (v : B) : (g v).val ∉ A :=
    fun hx => (Finset.mem_filter.mp v.property).2 _ hx (hv (liftV v))
  have inT (v : B) : (g v).val ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ (liftV v))
  have inj : Function.Injective (fun v : B => (g v).val) := by
    intro u v eq
    by_contra ne
    have hu : u.val ∈ H.res (g u).val ∩ U := Finset.mem_inter.mpr ⟨hv _, (liftV u).2⟩
    have hv' : v.val ∈ H.res (g u).val ∩ U := by
      have hvv : v.val ∈ H.res (g v).val ∩ U := Finset.mem_inter.mpr ⟨hv _, (liftV v).2⟩
      dsimp only at eq
      rwa [eq]
    exact outside u (Finset.mem_filter.mpr ⟨inT u,
      Finset.one_lt_card.mpr ⟨_, hu, _, hv', fun eq' => ne (Subtype.ext eq')⟩⟩)
  have disj : Disjoint A (Finset.univ.image fun v : B => (g v).val) := by
    apply Finset.disjoint_left.mpr
    intro x hx him
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
    exact outside v hx
  have sub : pins A g ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact inT v)
  have card : (pins A g).card = A.card + B.card := by
    simp only [pins, Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_coe]
  have size : T.card ≤ U.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      (Finset.card_image_le (s := Finset.univ) (f := f))
  exact ⟨A, Finset.mem_powerset.mpr hAU, g,
    ⟨fun x hx y hy => hm x (hT (sub hx)) y (hT (sub hy)), card,
      card ▸ (Finset.card_le_card sub).trans size⟩, sub.trans hT⟩

private theorem choices_card (H : MatchingHostSpec Res Assign) (S : Finset Assign) (B : Finset Res) :
    Fintype.card (Choices H S B) = ∏ v ∈ B, resDegIn H S v := by
  classical
  change Fintype.card ((v : B) → ↥(factorMembers H S (.inl v.val))) = _
  simp only [Fintype.card_pi, Fintype.card_coe]
  exact Finset.prod_coe_sort B (resDegIn H S)

private theorem restore_omitted {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {s : ℕ} (sizes : ∀ y, (H.res y).card ≤ s) (U : Finset Res) (A : Finset Assign)
    (b : Res → ℝ) (hb : ∀ v ∈ U, a ≤ b v) :
    (∏ v ∈ remaining H U A, b v) ≤ (∏ v ∈ U, b v) * (a ^ s)⁻¹ ^ A.card := by
  classical
  let B := remaining H U A
  have hB : B ⊆ U := Finset.filter_subset _ _
  have sub : U \ B ⊆ A.biUnion H.res := by
    intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hv, fun y hy hm => h (Finset.mem_biUnion.mpr ⟨y, hy, hm⟩)⟩)
  have hsize := (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul A H.res s
    (fun y _ => sizes y)).trans_eq (Nat.mul_comm ..))
  have hB0 : 0 ≤ ∏ v ∈ B, b v := Finset.prod_nonneg fun v hv => ha.le.trans (hb v (hB hv))
  have hd : (a ^ s) ^ A.card ≤ ∏ v ∈ U \ B, b v := by
    rw [← pow_mul]
    apply (pow_le_pow_of_le_one ha.le ha1 hsize).trans
    simpa using (Finset.prod_le_prod₀ (s := U \ B) (f := fun _ => a) (g := b)
      (fun _ _ => ha.le) (fun v hv => hb v (Finset.mem_sdiff.mp hv).1))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (pow_pos ha s) _), mul_comm]
  exact (mul_le_mul_of_nonneg_right hd hB0).trans_eq (Finset.prod_sdiff hB)

private theorem fixed_pins {hKd : cal.K ≤ cal.d D} (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {S : Finset Assign} (hS : IsPrunedHost H (augConflicts H cal.hp D) cal D S)
    {i : ℕ} (hi : i ≤ cal.R) (law : RoundLaw H cal hKd S i)
    {F : Finset Assign} (hs : F ⊆ S) (hm : H.IsMatching F) {l : ℕ} (hl : F.card ≤ l) :
    (cond H cal hKd S).probOf {rk | F ⊆ mat H cal D S i rk} ≤
      ((cal.τAt i + (l : ℝ) * (cal.K : ℝ)^2 / cal.d D) / cal.d D) ^ F.card := by
  classical
  have h := lemma_joint_of_marginals H cal hKd hHyp S hS F ∅ hs hm (by simp)
    i hi law.pin law.blank
  simp [sharedAssigns] at h
  apply h.trans
  have hd := dpos hKd
  have ht := (τAt_bounds cal hi).1
  apply pow_le_pow_left₀ (by positivity)
  rw [sq (cal.d D : ℝ), ← div_div, ← add_div]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sq_nonneg _)) hd.le)) hd.le

private def CoverSmall (cal : MetaCalendar) (D : ℕ) (θ b : ℝ) : Prop :=
  (1 + cal.ζ) * ((lengthAt D θ : ℝ) * (cal.K : ℝ)^2 / cal.d D) ≤ b ∧
  (lengthAt D θ : ℝ) * (2 / ((cal.d D : ℝ) * b ^ cal.hp.s)) ≤ min (1 / 2) (b / 4)

private theorem eventually_coverSmall {θ b : ℝ} (hθ : 0 < θ) (hθ₂ : 2 * θ < cal.ν)
    (hb : 0 < b) : ∀ᶠ D : ℕ in atTop, CoverSmall cal D θ b := by
  have hζ : 0 ≤ 1 + cal.ζ := by linarith only [cal.hζ0]
  filter_upwards [eventually_budget hθ hθ₂ hb (mul_nonneg hζ (sq_nonneg (cal.K : ℝ))),
    eventually_budget hθ hθ₂ (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < b / 4))
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hb.le cal.hp.s))] with D h₁ h₂
  have hl : (lengthAt D θ : ℝ) ≤ budget D θ := Nat.cast_le.mpr (Nat.le_add_right ..)
  constructor
  · apply le_trans _ h₁
    calc
      _ = (lengthAt D θ : ℝ) * ((1 + cal.ζ) * (cal.K : ℝ)^2) / cal.d D := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (mul_nonneg hζ (sq_nonneg _))) (Nat.cast_nonneg _)
  · apply le_trans _ h₂
    calc
      _ = (lengthAt D θ : ℝ) * (2 / b ^ cal.hp.s) / cal.d D := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity))
        (Nat.cast_nonneg _)

private theorem fixed_coverage {hKd : cal.K ≤ cal.d D} (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {S : Finset Assign} (hS : IsPrunedHost H (augConflicts H cal.hp D) cal D S)
    {i : ℕ} (hi : i ≤ cal.R) (law : RoundLaw H cal hKd S i)
    {θ b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (small : CoverSmall cal D θ b)
    (U : Finset Res) (size : U.card ≤ lengthAt D θ) :
    (cond H cal hKd S).probOf {rk | ∀ v ∈ U, v ∉ H.vac (mat H cal D S i rk)} ≤
      ∏ v ∈ U, (piAt H cal D S i v + 2 * b) := by
  classical
  let μ := cond H cal hKd S
  let Y := sharedAssigns H S U
  let B := remaining H U
  let e := (U.card : ℝ) * (cal.K : ℝ)^2 / cal.d D
  let p := (cal.τAt i + e) / (cal.d D : ℝ)
  let w (v : Res) := piAt H cal D S i v + b
  let Z := ∏ v ∈ U, w v
  let c := 2 / ((cal.d D : ℝ) * b ^ cal.hp.s)
  have hd := dpos hKd
  have ht := τAt_bounds cal hi
  have hζ : 0 ≤ 1 + cal.ζ := by linarith only [cal.hζ0]
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have he' : (1 + cal.ζ) * e ≤ b := (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (sq_nonneg _))
      hd.le) hζ).trans small.1
  have hp : 0 ≤ p := div_nonneg (add_nonneg ht.1 he) hd.le
  have hp' : p ≤ 2 / (cal.d D : ℝ) := by
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith only [he', mul_nonneg cal.hζ0.le he, ht.2, cal.τ_lt_one, hb1]
  have hw (v : Res) : b ≤ w v := le_add_of_nonneg_left (pi_unit law hi v).1
  have hw0 (v : Res) : 0 ≤ w v := hb.le.trans (hw v)
  have hdeg (v : Res) : (resDegIn H S v : ℝ) * p ≤ w v := by
    have h := mul_le_mul_of_nonneg_right (hS.2.1 v) he
    have h' : (resDegIn H S v : ℝ) * e / cal.d D ≤ b := by
      apply (div_le_iff₀ hd).2
      nlinarith only [h, mul_le_mul_of_nonneg_right he' hd.le]
    dsimp only [p, w, piAt]
    linarith only [show (resDegIn H S v : ℝ) * ((cal.τAt i + e) / cal.d D) =
      (resDegIn H S v : ℝ) * cal.τAt i / cal.d D + (resDegIn H S v : ℝ) * e / cal.d D by ring, h']
  let G (A : Finset Assign) := (Finset.univ : Finset (Choices H S (B A))).filter
    fun g => valid A g U.card
  let E (A : Finset Assign) (g : Choices H S (B A)) : Set (RK cal Assign) :=
    {rk | pins A g ⊆ mat H cal D S i rk}
  have block (A : Finset Assign) (hA : A ∈ Y.powerset) :
      μ.probOf (⋃ g ∈ G A, E A g) ≤ Z * c ^ A.card := by
    have one (g : Choices H S (B A)) (hg : g ∈ G A) :
        μ.probOf (E A g) ≤ p ^ (A.card + (B A).card) := by
      obtain ⟨hm, hc, hl⟩ := (Finset.mem_filter.mp hg).2
      have hs : pins A g ⊆ S := by
        apply Finset.union_subset ((Finset.mem_powerset.mp hA).trans (Finset.filter_subset _ _))
        intro x hx
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
        exact ((mem_factorMembers_inl_iff H S _ _).mp (g v).property).1
      have hcap : (pins A g).card ≤ U.card := hc.trans_le hl
      have hpin := fixed_pins hHyp hS hi law hs hm hcap
      change μ.probOf (E A g) ≤ p ^ (pins A g).card at hpin
      exact hpin.trans_eq (congrArg (fun n : ℕ => p ^ n) hc)
    have hcard : ((G A).card : ℝ) ≤ (Fintype.card (Choices H S (B A)) : ℝ) := by
      exact_mod_cast Finset.card_le_univ (G A)
    calc
      _ ≤ ∑ g ∈ G A, μ.probOf (E A g) := μ.probOf_biUnion_le _ _
      _ ≤ ∑ _g ∈ G A, p ^ (A.card + (B A).card) := Finset.sum_le_sum one
      _ ≤ (Fintype.card (Choices H S (B A)) : ℝ) * p ^ (A.card + (B A).card) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hp _)
      _ = p ^ A.card * ∏ v ∈ B A, ((resDegIn H S v : ℝ) * p) := by
        rw [choices_card, Nat.cast_prod, pow_add, Finset.prod_mul_distrib, Finset.prod_const]; ring
      _ ≤ p ^ A.card * (∏ v ∈ B A, w v) := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) hp) (fun v _ => hdeg v))
        (pow_nonneg hp _)
      _ ≤ (2 / (cal.d D : ℝ)) ^ A.card * (Z * (b ^ cal.hp.s)⁻¹ ^ A.card) :=
        mul_le_mul (pow_le_pow_left₀ hp hp' _) (restore_omitted hb hb1
          (fun y => (hHyp.H1_size y).2) U A w (fun v _ => hw v))
          (Finset.prod_nonneg fun v _ => hw0 v) (pow_nonneg (by positivity) _)
      _ = Z * c ^ A.card := by
        have eq : c = 2 / (cal.d D : ℝ) * (b ^ cal.hp.s)⁻¹ := by
          dsimp only [c]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
        rw [eq, mul_pow]; ring
  have hcov : {rk | ∀ v ∈ U, v ∉ H.vac (mat H cal D S i rk)} ⊆
      ⋃ A ∈ Y.powerset, ⋃ g ∈ G A, E A g := by
    intro rk hr
    obtain ⟨A, hA, g, hg, hs⟩ := cover_witness
      (nibbleMatching_subset_S H _ S _ _ i) (nibbleMatching_isMatching H _ S _ _ i) hr
    exact Set.mem_iUnion₂.mpr ⟨A, hA, Set.mem_iUnion₂.mpr
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hs⟩⟩
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  calc
    _ ≤ _ := μ.probOf_mono hcov
    _ ≤ _ := μ.probOf_biUnion_le Y.powerset _
    _ ≤ ∑ A ∈ Y.powerset, Z * c ^ A.card := Finset.sum_le_sum block
    _ = Z * (1 + c) ^ Y.card := by rw [← Finset.mul_sum, sum_powerset_pow_card]
    _ ≤ ∏ v ∈ U, w v * (1 + 2 * (b / 4)) := distribute U w (fun v _ => hw0 v) hc
      (sharedAssigns_card_le_sq hS U) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) hc).trans small.2)
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun v _ => mul_nonneg (hw0 v) (by positivity))
      intro v _
      have h : w v ≤ 2 := by dsimp only [w]; linarith only [(pi_unit law hi v).2, hb1]
      have h' := mul_le_mul_of_nonneg_right h hb.le
      dsimp only [w] at h' ⊢
      nlinarith only [h']

private local instance procTapeFintype {cal : MetaCalendar} {D Q : ℕ}
    {hD : 1 ≤ D} {hDQ : D ≤ Q} {hKd : cal.K ≤ cal.d D}
    {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    {H : MatchingHostSpec Res Assign} (proc : NibbleProcess cal D Q hD hDQ hKd H) (x : Assign) :
    Fintype (proc.Tape x) := proc.instF x

section Process

variable {hD : 1 ≤ D} {hDQ : D ≤ Q} {hKd : cal.K ≤ cal.d D}

private abbrev total (proc : NibbleProcess cal D Q hD hDQ hKd H) :
    letI := proc.instF
    FinDist (∀ x, proc.Tape x) :=
  letI := proc.instF
  prodDist proc.dist

private abbrev tapeMat (proc : NibbleProcess cal D Q hD hDQ hKd H) (i : ℕ)
    (ω : ∀ x, proc.Tape x) := nibbleMatching H (augConflicts H cal.hp D)
  (prunedSet H cal D (proc.tapeSample ω)) (proc.tapeRaw ω) (proc.tapeKeep ω) i

private def good (proc : NibbleProcess cal D Q hD hDQ hKd H) (v : Res) : Set (∀ x, proc.Tape x) :=
  {ω | regular H cal D Q (prunedSet H cal D (proc.tapeSample ω)) v}

theorem fubini_sample_only_proc (proc : NibbleProcess cal D Q hD hDQ hKd H)
    (P : (Assign → Bool) → Prop) :
    letI := proc.instF
    (prodDist proc.dist).probOf {ω | P (proc.tapeSample ω)} = (sampleDist cal hD hDQ).probOf {s | P s} := by
  classical
  rw [proc.fubini_sample (fun s _ => P s)]
  unfold FinDist.probOf
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : P s
  · simp [hs, FinDist.sum_eq_one]
  · simp [hs]

private theorem goodDeg_compl_tail (proc : NibbleProcess cal D Q hD hDQ hKd H) {κ : ℝ}
    (tail : ∀ v : Res, (sampleDist cal hD hDQ).probOf {s | cal.ζ * (cal.d D : ℝ) <
      |(resDegIn H (prunedSet H cal D s) v : ℝ) - (cal.d D : ℝ) * H.resDeg v / Q|} ≤
      Real.exp (- (D : ℝ) ^ κ)) (v : Res) :
    (total proc).probOf (good proc v)ᶜ ≤ Real.exp (- (D : ℝ) ^ κ) := by
  change (total proc).probOf {ω | ¬ regular H cal D Q (prunedSet H cal D (proc.tapeSample ω)) v} ≤ _
  rw [fubini_sample_only_proc proc (fun s => ¬ regular H cal D Q (prunedSet H cal D s) v)]
  simpa only [regular, not_le] using tail v

private theorem split_good {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω) (A : Set Ω)
    (U : Finset ι) (G : ι → Set Ω) {B E : ℝ}
    (hg : μ.probOf (A ∩ ⋂ v ∈ U, G v) ≤ B) (he : ∀ v ∈ U, μ.probOf (G v)ᶜ ≤ E) :
    μ.probOf A ≤ B + (U.card : ℝ) * E := by
  classical
  rw [← μ.probOf_inter_add_sdiff A (⋂ v ∈ U, G v)]
  apply add_le_add hg
  have sub : A \ (⋂ v ∈ U, G v) ⊆ ⋃ v ∈ U, (G v)ᶜ := by
    intro ω h
    by_contra hx
    apply h.2 (Set.mem_iInter₂.mpr (fun v hv => by
      by_contra hn
      exact hx (Set.mem_iUnion₂.mpr ⟨v, hv, hn⟩)))
  exact (μ.probOf_mono sub).trans ((μ.probOf_biUnion_le _ _).trans
    ((Finset.sum_le_sum he).trans_eq (by simp)))

private theorem integrate_event (proc : NibbleProcess cal D Q hD hDQ hKd H)
    (E : (Assign → Bool) → RK cal Assign → Prop) (P : Set (Assign → Bool))
    {B : ℝ} (fiber : ∀ s, (cond H cal hKd (prunedSet H cal D s)).probOf {rk | E s rk} ≤
      FinDist.ind P s * B) :
    (total proc).probOf {ω | E (proc.tapeSample ω) (fun x => (proc.tapeRaw ω x, proc.tapeKeep ω x))} ≤
      (sampleDist cal hD hDQ).probOf P * B := by
  classical
  let ρ : FinDist (Assign → Bool) := sampleDist cal hD hDQ
  rw [proc.fubini_sample E]
  calc
    _ ≤ ∑ s, ρ.prob s * (FinDist.ind P s * B) := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (fiber s) (ρ.nonneg s)
    _ = _ := by
      rw [FinDist.probOf, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ P <;> simp [FinDist.ind, hs, ρ]

private theorem center_bounds (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (hQ : 0 < (Q : ℝ)) {i : ℕ} (hi : i ≤ cal.R) (v : Res) :
    0 ≤ center H cal Q i v ∧ center H cal Q i v ≤ cal.τ := by
  have ht := τAt_bounds cal hi
  refine ⟨div_nonneg (mul_nonneg ht.1 (Nat.cast_nonneg _)) hQ.le, ?_⟩
  exact (div_le_iff₀ hQ).mpr ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (resDeg_le_Q hHyp v))
    ht.1).trans (mul_le_mul_of_nonneg_right ht.2 hQ.le))

private abbrev HostLaws (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) {D : ℕ}
    (hKd : cal.K ≤ cal.d D) :=
  ∀ (S : Finset Assign), IsPrunedHost H (augConflicts H cal.hp D) cal D S →
    ∀ i ≤ cal.R, RoundLaw H cal hKd S i

private def base (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (Q i : ℕ) (ε : ℝ)
    (v : Res) := 1 - center H cal Q i v + cal.ζ + ε

private def rhs (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (Q i : ℕ) (ε : ℝ)
    (F : Finset Assign) (U : Finset Res) :=
  ((cal.τAt i + ε) / Q) ^ F.card * ∏ v ∈ U, base H cal Q i ε v

private theorem integrated_joint (prun : PruningPkg)
    (proc : NibbleProcess cal D Q hD hDQ hKd H) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (laws : HostLaws H cal hKd) {θ ε : ℝ} (hε : 0 < ε) (small : JointSmall cal D θ ε)
    {i : ℕ} (hi : i ≤ cal.R) (F : Finset Assign) (U : Finset Res)
    (hm : H.IsMatching F) (sep : ∀ x ∈ F, ∀ v ∈ U, v ∉ H.res x)
    (size : F.card + U.card ≤ lengthAt D θ) :
    (total proc).probOf ({ω | F ⊆ tapeMat proc i ω ∧ U ⊆ H.vac (tapeMat proc i ω)} ∩
      ⋂ v ∈ U, good proc v) ≤ rhs H cal Q i ε F U := by
  classical
  let S := prunedSet H cal D
  let E (s : Assign → Bool) (rk : RK cal Assign) :=
    (F ⊆ mat H cal D (S s) i rk ∧ U ⊆ H.vac (mat H cal D (S s) i rk)) ∧
      ∀ v ∈ U, regular H cal D Q (S s) v
  let P : Set (Assign → Bool) := {s | ∀ x ∈ F, s x = true}
  let B := ((cal.τAt i + ε) / cal.d D) ^ F.card * ∏ v ∈ U, base H cal Q i ε v
  have hQ : 0 < (Q : ℝ) := Nat.cast_pos.mpr (hD.trans hDQ)
  have ht := (τAt_bounds cal hi).1
  have hp : 0 ≤ (cal.τAt i + ε) / cal.d D := div_nonneg (add_nonneg ht hε.le) (Nat.cast_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hp _) (Finset.prod_nonneg fun v _ => by
    dsimp only [base]; linarith only [(center_bounds hHyp hQ hi v).2, cal.τ_lt_one, cal.hζ0, hε])
  have fiber (s : Assign → Bool) : (cond H cal hKd (S s)).probOf {rk | E s rk} ≤ FinDist.ind P s * B := by
    obtain ⟨hsub, hS⟩ := prun.prunedSet_isPrunedHost H cal D s
    by_cases hs : F ⊆ S s ∧ ∀ v ∈ U, regular H cal D Q (S s) v
    · have hP : s ∈ P := fun x hx => (Finset.mem_filter.mp (hsub (hs.1 hx))).2
      rw [FinDist.ind_apply_mem hP, one_mul]
      apply ((cond H cal hKd (S s)).probOf_mono
        (show {rk | E s rk} ⊆ {rk | F ⊆ mat H cal D (S s) i rk ∧ U ⊆ H.vac (mat H cal D (S s) i rk)}
          from fun _ h => h.1)).trans
      let law := laws _ hS i hi
      apply (fixed_joint hHyp hS hi law hε small F U hs.1 hm sep size).trans
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ =>
        add_nonneg (sub_nonneg.mpr (pi_unit law hi v).2) hε.le) ?_) (pow_nonneg hp _)
      intro v hv
      have close := (abs_le.mp (pi_close hKd hQ hi (hs.2 v hv))).1
      dsimp only [base]
      linarith only [close]
    · have eq : {rk | E s rk} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun rk he =>
        hs ⟨he.1.1.trans (nibbleMatching_subset_S H _ _ _ _ i), he.2⟩
      rw [eq, FinDist.probOf_empty]
      exact mul_nonneg (FinDist.ind_nonneg _ _) hB
  have h := integrate_event proc E P fiber
  have eq : ({ω | F ⊆ tapeMat proc i ω ∧ U ⊆ H.vac (tapeMat proc i ω)} ∩ ⋂ v ∈ U, good proc v) =
      {ω | E (proc.tapeSample ω) (fun x => (proc.tapeRaw ω x, proc.tapeKeep ω x))} := by
    ext ω
    change ((_ ∧ _) ∧ (ω ∈ ⋂ v ∈ U, good proc v)) ↔ ((_ ∧ _) ∧ ∀ v ∈ U, ω ∈ good proc v)
    rw [Set.mem_iInter₂]
  rw [eq]
  apply h.trans_eq
  change (sampleDist cal hD hDQ).probOf {s | ∀ x ∈ F, s x = true} * B = _
  rw [sampleDist_probOf_all_true cal hD hDQ F]
  dsimp only [rhs, B, MetaCalendar.pEdge]
  rw [← mul_assoc, ← mul_pow]
  have hd := dpos hKd
  have ratio : (cal.d D : ℝ) / Q * ((cal.τAt i + ε) / cal.d D) = (cal.τAt i + ε) / Q := by
    field_simp [hd.ne', hQ.ne']
  rw [ratio]

private def activeSet {α : Type*} (U : Finset α) (b : α → ℝ) := U.filter fun v => b v < 1

private theorem capped_prod {α : Type*} (U : Finset α) (b : α → ℝ) :
    (∏ v ∈ U, min 1 (b v)) = ∏ v ∈ activeSet U b, b v := by
  rw [activeSet, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : b v < 1
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (le_of_not_gt h)]

private theorem drop_good (proc : NibbleProcess cal D Q hD hDQ hKd H) {i : ℕ}
    (F : Finset Assign) {B U : Finset Res} (hB : B ⊆ U) :
    ({ω | F ⊆ tapeMat proc i ω ∧ U ⊆ H.vac (tapeMat proc i ω)} ∩ ⋂ v ∈ U, good proc v) ⊆
    ({ω | F ⊆ tapeMat proc i ω ∧ B ⊆ H.vac (tapeMat proc i ω)} ∩ ⋂ v ∈ B, good proc v) := by
  rintro ω ⟨⟨hf, hu⟩, hg⟩
  exact ⟨⟨hf, hB.trans hu⟩, Set.mem_iInter₂.mpr fun v hv => Set.mem_iInter₂.mp hg v (hB hv)⟩

end Process

private theorem exceptional_small {θ κ a c : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hθκ : θ ≤ κ / 4) (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, (D : ℝ) ^ θ * Real.exp (- (D : ℝ) ^ κ) ≤
      c * (a / D) ^ lengthAt D θ := by
  let δ := κ / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let A := 1 / δ + |Real.log a|
  let C := θ / δ + |Real.log c| + A
  filter_upwards [eventually_ge_atTop 1, eventually_monomial
    (show 2 * δ < κ by dsimp only [δ]; linarith only [hκ]) zero_lt_one C] with D hD hC
  let x := (D : ℝ)
  let u := x ^ δ
  have hx : 1 ≤ x := (Nat.one_le_cast).mpr hD
  have hx0 := zero_lt_one.trans_le hx
  have hu : 1 ≤ u := Real.one_le_rpow hx hδ.le
  have hu0 := zero_lt_one.trans_le hu
  have hlu := log_le_rpow_div hx0 hδ
  have hlog : Real.log x - Real.log a ≤ A * u := by
    have h := mul_le_mul_of_nonneg_left hu (abs_nonneg (Real.log a))
    have hdiv : u / δ = (1 / δ) * u := by ring
    change Real.log x ≤ u / δ at hlu
    dsimp only [A]
    nlinarith only [hlu, hdiv, neg_le_abs (Real.log a), h]
  have hsize : (lengthAt D θ : ℝ) ≤ u :=
    (Nat.floor_le (Real.rpow_nonneg hx0.le θ)).trans (Real.rpow_le_rpow_of_exponent_le hx hθκ)
  have hnon : 0 ≤ Real.log x - Real.log a := sub_nonneg.mpr (Real.log_le_log ha (ha1.trans hx))
  have hmult := mul_le_mul hsize hlog hnon hu0.le
  have hlogθ := mul_le_mul_of_nonneg_left hlu hθ.le
  have hlead : θ * Real.log x - Real.log c ≤ (θ / δ + |Real.log c|) * (u * u) := by
    have huu : u ≤ u * u := by simpa using mul_le_mul_of_nonneg_left hu hu0.le
    have h₁ := mul_le_mul_of_nonneg_left huu (div_nonneg hθ.le hδ.le)
    have h₂ := mul_le_mul_of_nonneg_left (hu.trans huu) (abs_nonneg (Real.log c))
    have hdivθ : θ * (u / δ) = (θ / δ) * u := by ring
    change θ * Real.log x ≤ θ * (u / δ) at hlogθ
    nlinarith only [hlogθ, hdivθ, h₁, h₂, neg_le_abs (Real.log c)]
  have hsq : x ^ (2 * δ) = u * u := by rw [two_mul, Real.rpow_add hx0]
  change C * x ^ (2 * δ) ≤ 1 * x ^ κ at hC
  rw [hsq, one_mul] at hC
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hx0 θ) (Real.exp_pos _))
    (mul_pos hc (pow_pos (div_pos ha hx0) _))).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hx0 θ).ne' (Real.exp_pos _).ne', Real.log_rpow hx0,
    Real.log_exp, Real.log_mul hc.ne' (pow_pos (div_pos ha hx0) _).ne',
    Real.log_pow, Real.log_div ha.ne' hx0.ne']
  change θ * Real.log x + -x ^ κ ≤ Real.log c + (lengthAt D θ : ℝ) * (Real.log a - Real.log x)
  dsimp only [C] at hC
  nlinarith only [hC, hmult, hlead]

private def minBase (cal : MetaCalendar) := min (cal.τ / cal.hp.C₀) cal.ξ
private def gain (ε : ℝ) := (ε / 2) / (1 + ε / 2)

private theorem minBase_pos (cal : MetaCalendar) : 0 < minBase cal := lt_min
  (div_pos cal.τ_pos (zero_lt_one.trans_le cal.hp.hC₀)) cal.hξ0

private theorem gain_pos {ε : ℝ} (hε : 0 < ε) : 0 < gain ε := by unfold gain; positivity

private theorem gain_mul {ε y : ℝ} (hε : 0 < ε) (hy : y ≤ 1 + ε / 2) :
    (1 + gain ε) * y ≤ y + ε / 2 := by
  have heq : gain ε * (1 + ε / 2) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  linarith only [show (1 + gain ε) * y = y + gain ε * y by ring,
    (mul_le_mul_of_nonneg_left hy (gain_pos hε).le).trans_eq heq]

private theorem final_products (hHyp : H.SatisfiesHypotheses cal.hp D Q) (hD : 1 ≤ D)
    {θ ε : ℝ} (hε : 0 < ε) (F : Finset Assign) (U : Finset Res)
    (size : F.card + U.card ≤ lengthAt D θ) (hne : 1 ≤ F.card + U.card)
    (hu : ∀ v ∈ U, base H cal Q cal.R ε v < 1) :
    (minBase cal / D) ^ lengthAt D θ ≤ rhs H cal Q cal.R (ε / 2) F U ∧
    (1 + gain ε) * rhs H cal Q cal.R (ε / 2) F U ≤ rhs H cal Q cal.R ε F U := by
  let a := minBase cal / (D : ℝ)
  let z := 1 + gain ε
  let p := (cal.τ + ε / 2) / (Q : ℝ)
  let b := base H cal Q cal.R (ε / 2)
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 := zero_lt_one.trans_le hD1
  have hQ : 0 < (Q : ℝ) := Nat.cast_pos.mpr (hD.trans hHyp.H1_Q_ge)
  have ha0 := minBase_pos cal
  have ha : 0 ≤ a := (div_pos ha0 hD0).le
  have hamin : a ≤ minBase cal := div_le_self ha0.le hD1
  have haξ := hamin.trans (min_le_right (cal.τ / cal.hp.C₀) cal.ξ)
  have ha1 : a ≤ 1 := by linarith only [haξ, cal.hξ]
  have hap : a ≤ p := by
    calc
      a ≤ (cal.τ / cal.hp.C₀) / D := div_le_div_of_nonneg_right (min_le_left ..) hD0.le
      _ = cal.τ / (cal.hp.C₀ * D) := div_div ..
      _ ≤ cal.τ / Q := div_le_div_of_nonneg_left cal.τ_pos.le hQ hHyp.H1_Q_le
      _ ≤ p := div_le_div_of_nonneg_right (by linarith only [hε]) hQ.le
  have hab (v : Res) : a ≤ b v := by
    have h := (center_bounds hHyp hQ (le_refl cal.R) v).2
    dsimp only [b, base]
    unfold MetaCalendar.τ at h
    linarith only [haξ, h, cal.hζ0, hε]
  have hz : 1 ≤ z := le_add_of_nonneg_right (gain_pos hε).le
  have hp' : z * p ≤ (cal.τ + ε) / Q := by
    dsimp only [z, p]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hQ.le
    linarith only [gain_mul hε (y := cal.τ + ε / 2)
      (by linarith only [cal.τ_lt_one] : cal.τ + ε / 2 ≤ 1 + ε / 2)]
  have hb' (v : Res) (hv : v ∈ U) : z * b v ≤ base H cal Q cal.R ε v := by
    have hh := hu v hv
    have eq : base H cal Q cal.R ε v = b v + ε / 2 := by dsimp only [b, base]; ring
    rw [eq] at hh ⊢
    exact gain_mul hε (by linarith only [hh, hε])
  simp only [rhs, τAt_last]
  constructor
  · calc
      _ ≤ a ^ (F.card + U.card) := pow_le_pow_of_le_one ha ha1 size
      _ = a ^ F.card * ∏ _v ∈ U, a := by rw [pow_add, Finset.prod_const]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ ha hap _) (Finset.prod_le_prod₀ (fun _ _ => ha)
        (fun v _ => hab v)) (Finset.prod_nonneg fun _ _ => ha) (pow_nonneg (ha.trans hap) _)
  · change z * (p ^ F.card * ∏ v ∈ U, b v) ≤ _
    have hzpow : z ≤ z ^ (F.card + U.card) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hz hne)
    calc
      _ ≤ z ^ (F.card + U.card) * (p ^ F.card * ∏ v ∈ U, b v) := mul_le_mul_of_nonneg_right hzpow
        (mul_nonneg (pow_nonneg (ha.trans hap) _) (Finset.prod_nonneg fun v _ => ha.trans (hab v)))
      _ = (z * p) ^ F.card * ∏ v ∈ U, (z * b v) := by
        rw [pow_add, mul_pow, Finset.prod_mul_distrib, Finset.prod_const]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hz) (ha.trans hap)) hp' _)
        (Finset.prod_le_prod₀ (fun v _ => mul_nonneg (zero_le_one.trans hz) (ha.trans (hab v))) hb')
        (Finset.prod_nonneg fun v _ => mul_nonneg (zero_le_one.trans hz) (ha.trans (hab v)))
        (pow_nonneg (div_nonneg (add_nonneg cal.τ_pos.le hε.le) hQ.le) _)

private theorem joint_bounds {hD : 1 ≤ D} {hDQ : D ≤ Q} {hKd : cal.K ≤ cal.d D}
    (prun : PruningPkg) (proc : NibbleProcess cal D Q hD hDQ hKd H)
    (hHyp : H.SatisfiesHypotheses cal.hp D Q) (laws : HostLaws H cal hKd)
    {θ κ ε : ℝ} (hε : 0 < ε) (small : JointSmall cal D θ ε)
    (half : JointSmall cal D θ (ε / 2))
    (exc : (D : ℝ) ^ θ * Real.exp (- (D : ℝ) ^ κ) ≤ gain ε * (minBase cal / D) ^ lengthAt D θ)
    (tail : ∀ v, (total proc).probOf (good proc v)ᶜ ≤ Real.exp (- (D : ℝ) ^ κ))
    {i : ℕ} (hi : i ≤ cal.R) (F : Finset Assign) (U : Finset Res) (hm : H.IsMatching F)
    (sep : ∀ x ∈ F, ∀ v ∈ U, v ∉ H.res x) (size : F.card + U.card ≤ lengthAt D θ) :
    (total proc).probOf ({ω | F ⊆ tapeMat proc i ω ∧ U ⊆ H.vac (tapeMat proc i ω)} ∩
        ⋂ v ∈ U, good proc v) ≤ ((cal.τAt i + ε) / Q) ^ F.card *
          ∏ v ∈ U, min 1 (base H cal Q i ε v) ∧
    (i = cal.R → (total proc).probOf {ω | F ⊆ tapeMat proc cal.R ω ∧ U ⊆ H.vac (tapeMat proc cal.R ω)}
      ≤ ((cal.τ + ε) / Q) ^ F.card * ∏ v ∈ U, min 1 (base H cal Q cal.R ε v)) := by
  classical
  let B := activeSet U (base H cal Q i ε)
  have hB : B ⊆ U := Finset.filter_subset _ _
  have sz := (Nat.add_le_add_left (Finset.card_le_card hB) F.card).trans size
  have sep' : ∀ x ∈ F, ∀ v ∈ B, v ∉ H.res x := fun x hx v hv => sep x hx v (hB hv)
  constructor
  · rw [capped_prod]
    exact ((total proc).probOf_mono (drop_good proc F hB)).trans
      (integrated_joint prun proc hHyp laws hε small hi F B hm sep' sz)
  · intro eq
    subst i
    rw [capped_prod]
    let event (V : Finset Res) : Set (∀ x, proc.Tape x) :=
      {ω | F ⊆ tapeMat proc cal.R ω ∧ V ⊆ H.vac (tapeMat proc cal.R ω)}
    have mono : event U ⊆ event B := fun _ h => ⟨h.1, hB.trans h.2⟩
    apply ((total proc).probOf_mono mono).trans
    by_cases hn : F.card + B.card = 0
    · have hf : F = ∅ := Finset.card_eq_zero.mp (by omega)
      have hb : B = ∅ := Finset.card_eq_zero.mp (by omega)
      change _ ≤ ((cal.τ + ε) / Q) ^ F.card * ∏ v ∈ B, base H cal Q cal.R ε v
      have unit : ((cal.τ + ε) / (Q : ℝ)) ^ F.card * (∏ v ∈ B, base H cal Q cal.R ε v) = 1 := by
        simp [hf, hb]
      exact ((total proc).probOf_le_one (event B)).trans_eq unit.symm
    · have hgood := integrated_joint prun proc hHyp laws (half_pos hε) half hi F B hm sep' sz
      have h := split_good (total proc) (event B) B (good proc) hgood (fun v _ => tail v)
      have hcnt : (B.card : ℝ) ≤ (D : ℝ) ^ θ := (Nat.cast_le.mpr
        ((Nat.le_add_left B.card F.card).trans sz)).trans (Nat.floor_le (by positivity))
      have he := (mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le).trans exc
      obtain ⟨low, high⟩ := final_products hHyp hD hε F B sz (by omega)
        (fun _ hv => (Finset.mem_filter.mp hv).2)
      have herr := he.trans (mul_le_mul_of_nonneg_left low (gain_pos hε).le)
      have last : (total proc).probOf (event B) ≤ rhs H cal Q cal.R ε F B := by
        linarith only [h, herr, high,
          show (1 + gain ε) * rhs H cal Q cal.R (ε / 2) F B =
            rhs H cal Q cal.R (ε / 2) F B + gain ε * rhs H cal Q cal.R (ε / 2) F B by ring]
      simpa only [rhs, τAt_last] using last

private theorem trajectory_count {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
    (U : Finset ι) (E : ι → Ω → Prop) (p : ι → ℝ) (hp : ∀ v ∈ U, 0 ≤ p v ∧ p v ≤ 1)
    {D l : ℕ} {w : ℝ} (hD : 1 ≤ D) (size : U.card ≤ D) (hw : 0 < w) (hw1 : w ≤ 1)
    (hl : (l : ℝ) ≤ w / 4 * D)
    (joint : ∀ V : Finset ι, V ⊆ U → V.card = l →
      μ.probOf {ω | ∀ v ∈ V, E v ω} ≤ ∏ v ∈ V, (p v + w / 4)) :
    μ.probOf {ω | (∑ v ∈ U, p v) + w * D ≤ (countPred U E ω : ℝ)} ≤ (1 - w / 4) ^ l := by
  classical
  let t := (∑ v ∈ U, p v) + w * D
  let b (v : ι) := p v + w / 4
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsize : (U.card : ℝ) ≤ D := Nat.cast_le.mpr size
  have hp0 := Finset.sum_nonneg (s := U) (f := p) (fun v hv => (hp v hv).1)
  have hpsum : (∑ v ∈ U, p v) ≤ (D : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ U, (1 : ℝ) := Finset.sum_le_sum fun v hv => (hp v hv).2
      _ ≤ _ := by simpa using hsize
  have hden : (l : ℝ) < t := by dsimp only [t]; nlinarith only [hp0, hl, mul_pos hw hd]
  have hj (f : Fin l ↪ U) : μ.probOf {ω | ∀ j, E (f j).val ω} ≤ ∏ j, b (f j).val := by
    let e : Fin l ↪ ι := f.trans (Function.Embedding.subtype _)
    let V := Finset.univ.map e
    have hs : V ⊆ U := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
      exact (f j).property
    have hc : V.card = l := by simp [V]
    have eq : {ω | ∀ j, E (f j).val ω} = {ω | ∀ v ∈ V, E v ω} := by
      ext ω
      simp [V, e]
    rw [eq]
    exact (joint V hs hc).trans_eq (Finset.prod_map _ e _)
  have hb (v : ι) (hv : v ∈ U) : 0 ≤ b v := add_nonneg (hp v hv).1 (by positivity)
  apply (falling_factorial_tail_hetero μ U E b hb l hden hj).trans
  apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg hb) (sub_pos.mpr hden).le)
  apply (div_le_iff₀ (sub_pos.mpr hden)).2
  have hsum : (∑ v ∈ U, b v) = (∑ v ∈ U, p v) + U.card * (w / 4) := by
    simp [b, Finset.sum_add_distrib]
  have htd : t - l ≤ 2 * D := by
    dsimp only [t]
    nlinarith only [hpsum, mul_le_mul_of_nonneg_right hw1 hd.le, Nat.cast_nonneg (α := ℝ) l]
  have hgap : (∑ v ∈ U, b v) + (w / 2) * D ≤ t - l := by
    rw [hsum]; dsimp only [t]
    nlinarith only [hl, mul_le_mul_of_nonneg_right hsize hw.le]
  nlinarith only [hgap, mul_le_mul_of_nonneg_left htd hw.le]

private def badRound (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D Q i : ℕ)
    (U : Finset Res) (w : ℝ) (M : Finset Assign) : Prop :=
  (cal.ζ + w) * D < |((U \ H.vac M).card : ℝ) - cal.τAt i * ∑ v ∈ U, (H.resDeg v : ℝ) / Q|

private theorem fixed_bad {hKd : cal.K ≤ cal.d D} (hD : 1 ≤ D)
    (hHyp : H.SatisfiesHypotheses cal.hp D Q) {S : Finset Assign}
    (hS : IsPrunedHost H (augConflicts H cal.hp D) cal D S) {i : ℕ} (hi : i ≤ cal.R)
    (law : RoundLaw H cal hKd S i) {θ w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (vacSmall : JointSmall cal D θ (w / 4)) (covSmall : CoverSmall cal D θ (w / 8))
    (hl : (lengthAt D θ : ℝ) ≤ w / 4 * D) (U : Finset Res) (size : U.card ≤ D)
    (reg : ∀ v ∈ U, regular H cal D Q S v) :
    (cond H cal hKd S).probOf {rk | badRound H cal D Q i U w (mat H cal D S i rk)} ≤
      2 * (1 - w / 4) ^ lengthAt D θ := by
  classical
  let μ := cond H cal hKd S
  let p := piAt H cal D S i
  let l := lengthAt D θ
  let V (rk : RK cal Assign) := H.vac (mat H cal D S i rk)
  let Cov (v : Res) (rk : RK cal Assign) := v ∉ V rk
  let Vac (v : Res) (rk : RK cal Assign) := v ∈ V rk
  let plus : Set (RK cal Assign) := {rk | (∑ v ∈ U, p v) + w * D ≤ (countPred U Cov rk : ℝ)}
  let minus : Set (RK cal Assign) := {rk | (∑ v ∈ U, (1 - p v)) + w * D ≤ (countPred U Vac rk : ℝ)}
  have hplus : μ.probOf plus ≤ (1 - w / 4) ^ l := by
    apply trajectory_count μ U Cov p (fun v _ => pi_unit law hi v) hD size hw hw1 hl
    intro A _ hA
    have h := fixed_coverage hHyp hS hi law (by positivity : 0 < w / 8)
      (by linarith only [hw1] : w / 8 ≤ 1) covSmall A hA.le
    simpa only [show 2 * (w / 8) = w / 4 by ring] using h
  have hminus : μ.probOf minus ≤ (1 - w / 4) ^ l := by
    apply trajectory_count μ U Vac (fun v => 1 - p v) (fun v _ =>
      ⟨sub_nonneg.mpr (pi_unit law hi v).2, sub_le_self _ (pi_unit law hi v).1⟩) hD size hw hw1 hl
    intro A _ hA
    have h := fixed_joint hHyp hS hi law (by positivity : 0 < w / 4) vacSmall ∅ A
      (Finset.empty_subset _) (by simp [MatchingHostSpec.IsMatching]) (by simp) (by simpa using hA.le)
    have hset : {rk : RK cal Assign | ∀ v ∈ A, Vac v rk} =
        {rk | (∅ : Finset Assign) ⊆ mat H cal D S i rk ∧ A ⊆ H.vac (mat H cal D S i rk)} := by
      ext rk
      simp [Vac, V, Finset.subset_iff]
    rw [hset]
    simpa only [Finset.card_empty, pow_zero, one_mul] using h
  have hcenter : (∑ v ∈ U, center H cal Q i v) =
      cal.τAt i * ∑ v ∈ U, (H.resDeg v : ℝ) / Q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_div_assoc ..
  have close : |(∑ v ∈ U, p v) - (∑ v ∈ U, center H cal Q i v)| ≤ cal.ζ * D := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ U).trans
    calc
      _ ≤ ∑ _v ∈ U, cal.ζ := Finset.sum_le_sum fun v hv => pi_close hKd (Nat.cast_pos.mpr (hD.trans hHyp.H1_Q_ge)) hi (reg v hv)
      _ ≤ _ := by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm cal.ζ] using
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (U.card : ℝ) ≤ D) cal.hζ0.le
  have hsub : {rk | badRound H cal D Q i U w (mat H cal D S i rk)} ⊆ plus ∪ minus := by
    intro rk hr
    have hh : (cal.ζ + w) * D <
        |((U \ V rk).card : ℝ) - (∑ v ∈ U, center H cal Q i v)| := by rw [hcenter]; exact hr
    have cn : countPred U Cov rk = (U \ V rk).card := by
      simp only [countPred, Cov, Finset.filter_notMem_eq_sdiff]
    have vn : countPred U Vac rk = (U ∩ V rk).card := by
      simp only [countPred, Vac, Finset.filter_mem_eq_inter]
    have partition : ((U \ V rk).card : ℝ) + (U ∩ V rk).card = U.card := by
      exact_mod_cast Finset.card_sdiff_add_card_inter U (V rk)
    rcases lt_abs.mp hh with hh | hh
    · left
      change _ ≤ (countPred U Cov rk : ℝ)
      rw [cn]
      nlinarith only [hh, (abs_le.mp close).2]
    · right
      change (∑ v ∈ U, (1 - p v)) + w * D ≤ (countPred U Vac rk : ℝ)
      rw [vn, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      nlinarith only [hh, (abs_le.mp close).1, partition]
  exact (μ.probOf_mono hsub).trans ((μ.probOf_union_le _ _).trans
    (by linarith only [hplus, hminus]))

private theorem integrated_bad {hD : 1 ≤ D} {hDQ : D ≤ Q} {hKd : cal.K ≤ cal.d D}
    (prun : PruningPkg) (proc : NibbleProcess cal D Q hD hDQ hKd H)
    (hHyp : H.SatisfiesHypotheses cal.hp D Q) (laws : HostLaws H cal hKd)
    {θ κ w ω₀ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hwω : w ≤ ω₀)
    (vacSmall : JointSmall cal D θ (w / 4)) (covSmall : CoverSmall cal D θ (w / 8))
    (hl : (lengthAt D θ : ℝ) ≤ w / 4 * D)
    (tail : ∀ v, (total proc).probOf (good proc v)ᶜ ≤ Real.exp (- (D : ℝ) ^ κ))
    (U : Finset Res) (size : U.card ≤ D) :
    (total proc).probOf {ω | ∃ i ≤ cal.R, badRound H cal D Q i U ω₀ (tapeMat proc i ω)} ≤
      (D : ℝ) * Real.exp (- (D : ℝ) ^ κ) + 2 * ((cal.R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ := by
  classical
  let A : Set (∀ x, proc.Tape x) := {ω | ∃ i ≤ cal.R, badRound H cal D Q i U ω₀ (tapeMat proc i ω)}
  let S := prunedSet H cal D
  let E (s : Assign → Bool) (rk : RK cal Assign) :=
    (∃ i ≤ cal.R, badRound H cal D Q i U w (mat H cal D (S s) i rk)) ∧
      ∀ v ∈ U, regular H cal D Q (S s) v
  let B := 2 * ((cal.R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ
  have hB : 0 ≤ B := by
    have h : 0 ≤ 1 - w / 4 := by linarith only [hw1]
    dsimp only [B]; positivity
  have fiber (s : Assign → Bool) : (cond H cal hKd (S s)).probOf {rk | E s rk} ≤
      FinDist.ind Set.univ s * B := by
    rw [FinDist.ind_apply_mem (Set.mem_univ s), one_mul]
    let μ := cond H cal hKd (S s)
    by_cases hg : ∀ v ∈ U, regular H cal D Q (S s) v
    · have hS := (prun.prunedSet_isPrunedHost H cal D s).2
      let J (i : ℕ) := {rk | badRound H cal D Q i U w (mat H cal D (S s) i rk)}
      have sub : {rk | E s rk} ⊆ ⋃ i ∈ Finset.range (cal.R + 1), J i := by
        rintro rk ⟨⟨i, hi, hh⟩, _⟩
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hh⟩
      apply (μ.probOf_mono sub).trans ((μ.probOf_biUnion_le _ _).trans ?_)
      calc
        _ ≤ ∑ _i ∈ Finset.range (cal.R + 1), 2 * (1 - w / 4) ^ lengthAt D θ := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          exact fixed_bad hD hHyp hS hi' (laws _ hS i hi') hw hw1 vacSmall covSmall hl U size hg
        _ = B := by simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    · have eq : {rk | E s rk} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hg h.2
      rw [eq, FinDist.probOf_empty]
      exact hB
  have h := integrate_event proc E Set.univ fiber
  rw [FinDist.probOf_univ, one_mul] at h
  have sub : (A ∩ ⋂ v ∈ U, good proc v) ⊆
      {ω | E (proc.tapeSample ω) (fun x => (proc.tapeRaw ω x, proc.tapeKeep ω x))} := by
    rintro ω ⟨⟨i, hi, hh⟩, hg⟩
    exact ⟨⟨i, hi, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add le_rfl hwω)
      (Nat.cast_nonneg _)) hh⟩, fun v hv => Set.mem_iInter₂.mp hg v hv⟩
  have hbad := split_good (total proc) A U (good proc) (((total proc).probOf_mono sub).trans h)
    (fun v _ => tail v)
  exact hbad.trans (by
    change B + _ ≤ _ + B
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (Real.exp_pos _).le) le_rfl)

private theorem trajectory_decay {κ θ w : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hw : 0 < w)
    (hw1 : w ≤ 1) (R : ℕ) :
    ∀ᶠ D : ℕ in atTop, (D : ℝ) * Real.exp (- (D : ℝ) ^ κ) +
      2 * ((R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ ≤
      Real.exp (- (D : ℝ) ^ min (θ / 2) (κ / 2)) := by
  let k := min (θ / 2) (κ / 2)
  let C := 4 * ((R : ℝ) + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_power hθ 2,
    eventually_monomial (show κ / 2 < κ by linarith only [hκ]) zero_lt_one
      (|Real.log 2| + 1 / (κ / 2) + 1),
    eventually_monomial (show θ / 2 < θ by linarith only [hθ]) (by positivity : 0 < w / 8)
      (|Real.log C| + 1)] with D hD hbig h₁ h₂
  let x := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  have hx0 := zero_lt_one.trans_le hx
  have hxκ := Real.one_le_rpow hx (half_pos hκ).le
  have hxθ := Real.one_le_rpow hx (half_pos hθ).le
  have hkκ : x ^ k ≤ x ^ (κ / 2) := Real.rpow_le_rpow_of_exponent_le hx (min_le_right ..)
  have hkθ : x ^ k ≤ x ^ (θ / 2) := Real.rpow_le_rpow_of_exponent_le hx (min_le_left ..)
  have ln₁ : Real.log 2 + Real.log x + x ^ k ≤ x ^ κ := by
    have hu := log_le_rpow_div hx0 (half_pos hκ)
    have hdiv : x ^ (κ / 2) / (κ / 2) = (1 / (κ / 2)) * x ^ (κ / 2) := by ring
    have hc := mul_le_mul_of_nonneg_left hxκ (abs_nonneg (Real.log 2))
    change (|Real.log 2| + 1 / (κ / 2) + 1) * x ^ (κ / 2) ≤ 1 * x ^ κ at h₁
    nlinarith only [hu, hdiv, hc, h₁, hkκ, le_abs_self (Real.log 2)]
  have ln₂ : Real.log C + x ^ k ≤ (w / 4) * (lengthAt D θ : ℝ) := by
    have hf : x ^ θ < (lengthAt D θ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl : x ^ θ / 2 ≤ (lengthAt D θ : ℝ) := by
      change 2 ≤ x ^ θ at hbig
      linarith only [hf, hbig]
    have hc := mul_le_mul_of_nonneg_left hxθ (abs_nonneg (Real.log C))
    change (|Real.log C| + 1) * x ^ (θ / 2) ≤ w / 8 * x ^ θ at h₂
    nlinarith only [hc, h₂, hkθ, le_abs_self (Real.log C), mul_le_mul_of_nonneg_left hl hw.le]
  have t₁ : 2 * (x * Real.exp (-x ^ κ)) ≤ Real.exp (-x ^ k) := by
    apply (Real.log_le_log_iff (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hx0 (Real.exp_pos _))) (Real.exp_pos _)).mp
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_pos hx0 (Real.exp_pos _)).ne',
      Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    linarith only [ln₁]
  have t₂ : C * Real.exp ((lengthAt D θ : ℝ) * (-(w / 4))) ≤ Real.exp (-x ^ k) := by
    apply (Real.log_le_log_iff (mul_pos hC (Real.exp_pos _)) (Real.exp_pos _)).mp
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    linarith only [ln₂, mul_comm (lengthAt D θ : ℝ) (w / 4)]
  have hgeom : (1 - w / 4) ^ lengthAt D θ ≤ Real.exp ((lengthAt D θ : ℝ) * (-(w / 4))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith only [hw1]) (one_sub_le_exp_neg _) _
  have t := (mul_le_mul_of_nonneg_left hgeom hC.le).trans t₂
  change x * Real.exp (-x ^ κ) + 2 * ((R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ ≤ Real.exp (-x ^ k)
  dsimp only [C] at t
  linarith only [t₁, t, show 4 * ((R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ =
    2 * (2 * ((R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ) by ring]

private def JointThreshold (cal : MetaCalendar) (θ κ ε : ℝ) (D : ℕ) : Prop :=
  JointSmall cal D θ ε ∧ JointSmall cal D θ (ε / 2) ∧
    (D : ℝ) ^ θ * Real.exp (- (D : ℝ) ^ κ) ≤ gain ε * (minBase cal / D) ^ lengthAt D θ

private def TrajThreshold (cal : MetaCalendar) (θ κ ω₀ : ℝ) (D : ℕ) : Prop :=
  let w := min ω₀ 1
  JointSmall cal D θ (w / 4) ∧ CoverSmall cal D θ (w / 8) ∧
    (lengthAt D θ : ℝ) ≤ w / 4 * D ∧
    (D : ℝ) * Real.exp (- (D : ℝ) ^ κ) +
      2 * ((cal.R : ℝ) + 1) * (1 - w / 4) ^ lengthAt D θ ≤
      Real.exp (- (D : ℝ) ^ min (θ / 2) (κ / 2))

private theorem joint_threshold {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hθ₂ : 2 * θ < cal.ν)
    (hθκ : θ ≤ κ / 4) (ε : ℝ) : ∃ N : ℕ, ∀ D ≥ N, 0 < ε → JointThreshold cal θ κ ε D := by
  by_cases hε : 0 < ε
  · apply eventually_atTop.mp
    filter_upwards [eventually_jointSmall hθ hθ₂ hε, eventually_jointSmall hθ hθ₂ (half_pos hε),
      exceptional_small hθ hκ hθκ (minBase_pos cal)
        ((min_le_right ..).trans (show cal.ξ ≤ 1 by linarith only [cal.hξ])) (gain_pos hε)]
      with D a b c
    exact fun _ => ⟨a, b, c⟩
  · exact ⟨0, fun _ _ h => (hε h).elim⟩

private theorem traj_threshold {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (hθ₂ : 2 * θ < cal.ν)
    (ω₀ : ℝ) : ∃ N : ℕ, ∀ D ≥ N, 0 < ω₀ → TrajThreshold cal θ κ ω₀ D := by
  by_cases hω : 0 < ω₀
  · let w := min ω₀ 1
    have hw : 0 < w := lt_min hω zero_lt_one
    have hθ1 : θ < 1 := by linarith only [hθ, hθ₂, cal.ν_lt_one]
    apply eventually_atTop.mp
    filter_upwards [eventually_jointSmall hθ hθ₂ (by positivity : 0 < w / 4),
      eventually_coverSmall hθ hθ₂ (by positivity : 0 < w / 8),
      eventually_monomial hθ1 (by positivity : 0 < w / 4) 1, trajectory_decay hκ hθ hw (min_le_right ..) cal.R]
      with D hv hc hl ht
    have h : (lengthAt D θ : ℝ) ≤ (D : ℝ) ^ θ := Nat.floor_le (by positivity)
    exact fun _ => ⟨hv, hc, h.trans (by simpa only [one_mul, Real.rpow_one] using hl), ht⟩
  · exact ⟨0, fun _ _ h => (hω h).elim⟩

/-- Joint pin and vacancy bounds and uniform resource trajectories for the sampled nibble. -/
theorem partA_theorem (prun : PruningPkg) :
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
                  Real.exp (- (D : ℝ) ^ (κ_traj ω₀))) := by
  classical
  intro cal
  obtain ⟨κ, hκ, N, hN, pruneTail⟩ := prun.degree_tail cal
  obtain ⟨L, _, kd, marg⟩ := lemma_marginal cal
  let θ := min cal.θ₀ (κ / 4)
  have hθ : 0 < θ := lt_min cal.θ₀_pos (by positivity)
  have hθκ : θ ≤ κ / 4 := min_le_right ..
  have hθ₂ : 2 * θ < cal.ν := by
    have h : θ ≤ cal.θ₀ := min_le_left ..
    linarith only [h, cal.two_θ₀_lt_ν]
  choose J hJ using joint_threshold hθ hκ hθ₂ hθκ
  choose T hT using traj_threshold hθ hκ hθ₂
  let Dbase := max N L
  have hbase : 1 ≤ Dbase := hN.trans (le_max_left ..)
  have hkd (D : ℕ) (hd : Dbase ≤ D) := kd D ((le_max_right N L).trans hd)
  refine ⟨θ, κ, Dbase, J, fun _ => min (θ / 2) (κ / 2), T, hθ, hκ, hbase, hkd,
    fun _ _ => lt_min (half_pos hθ) (half_pos hκ), ?_⟩
  intro D Q hd Res Assign _ _ _ _ H hHyp
  let proc := mkNibbleProcess prun cal D Q (hbase.trans hd) hHyp.H1_Q_ge (hkd D hd) H hHyp
  refine ⟨hkd D hd, proc, ?_⟩
  have laws : HostLaws H cal (hkd D hd) := by
    intro S hS i hi
    obtain ⟨_, hp, hv⟩ := marg D Q ((le_max_right N L).trans hd) H hHyp S hS
    exact ⟨fun x hx => hp x hx i hi, fun v => hv v i hi⟩
  have tail := goodDeg_compl_tail proc (κ := κ)
    (pruneTail D Q ((le_max_left N L).trans hd) H hHyp)
  refine ⟨tail, ?_, ?_⟩
  · intro ε hε hdε i hi F U hm sep size
    obtain ⟨small, half, exc⟩ := hJ ε D hdε hε
    obtain ⟨joint, last⟩ := joint_bounds prun proc hHyp laws hε small half exc tail hi F U hm sep size
    refine ⟨joint, fun eq => ?_⟩
    simpa only [base, center, τAt_last] using last eq
  · intro ω₀ hω hdω U size
    let w := min ω₀ 1
    have hw : 0 < w := lt_min hω zero_lt_one
    obtain ⟨hv, hc, hl, ht⟩ := hT ω₀ D hdω hω
    exact (integrated_bad prun proc hHyp laws hw (min_le_right ..) (min_le_left ..)
      hv hc hl tail U size).trans ht

end

end CFJM.Nibble
