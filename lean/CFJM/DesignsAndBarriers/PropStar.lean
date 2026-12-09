import CFJM.Contracts

/-!
# Proposition 7 (`prop:star`): Binary-Factor Star Collapse Under Short-Cycle Pruning

On a `D`-star with common lists of size `Q = ⌈α D⌉` (`α > 1`) and independent sampling
probability `p = ⌊D^ν⌋ / Q` (`0 < ν < 1`), short incidence-cycle pruning (`T ≥ 6`) leaves
a specified spoke `e₀` empty with probability tending to `1`:
`Pr(∃ c, starBinarySurvives D Q s e₀ c) ≤ Q * p * ((1 - p)^(D - 1) + (D - 1) * p * (1 - p)^(D - 2)) ≤ ε`.
-/

namespace CFJM.DesignsAndBarriers

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools

namespace PropStar

private lemma probOf_single_label_survives {D Q : ℕ} (hD : 2 ≤ D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e₀ : Fin D) (c : Fin Q) :
    (constBernoulliProd (ι := Fin D × Fin Q) p hp0 hp1).probOf
      {s | starBinarySurvives D Q s e₀ c} ≤
      p * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2)) := by
  let μ := constBernoulliProd (ι := Fin D × Fin Q) p hp0 hp1
  let d := fun _ : Fin D × Fin Q => FinDist.bernoulli p hp0 hp1
  let E0 : Set (Fin D × Fin Q → Bool) :=
    ⋂ e ∈ (Finset.univ : Finset (Fin D)),
      {s | s (e, c) = if e = e₀ then true else false}
  let E1 : Fin D → Set (Fin D × Fin Q → Bool) := fun e₁ =>
    ⋂ e ∈ (Finset.univ : Finset (Fin D)),
      {s | s (e, c) = if e = e₀ ∨ e = e₁ then true else false}
  have hsub : {s | starBinarySurvives D Q s e₀ c} ⊆
      E0 ∪ ⋃ e₁ ∈ (Finset.univ.erase e₀ : Finset (Fin D)), E1 e₁ := by
    intro s hs
    rcases hs with ⟨he0, hcard⟩
    let S : Finset (Fin D) := Finset.univ.filter (fun e => e ≠ e₀ ∧ s (e, c) = true)
    have hScard : S.card ≤ 1 := hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hScard with h0 | h1
    · left
      have hSempty : S = ∅ := Finset.card_eq_zero.1 h0
      simp only [E0, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
      intro e
      split_ifs with he
      · subst he; exact he0
      · cases hval : s (e, c)
        · rfl
        · exfalso
          have hmem : e ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ e, he, hval⟩
          rw [hSempty] at hmem
          exact Finset.notMem_empty e hmem
    · right
      rcases Finset.card_eq_one.1 h1 with ⟨e₁, hS1⟩
      have he1_mem : e₁ ∈ S := by rw [hS1]; exact Finset.mem_singleton_self e₁
      rcases (Finset.mem_filter.1 he1_mem).2 with ⟨he1_ne, he1_true⟩
      refine Set.mem_biUnion (Finset.mem_erase.2 ⟨he1_ne, Finset.mem_univ e₁⟩) ?_
      simp only [E1, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
      intro e
      split_ifs with h
      · rcases h with rfl | rfl
        · exact he0
        · exact he1_true
      · push Not at h
        cases hval : s (e, c)
        · rfl
        · exfalso
          have hmem : e ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ e, h.1, hval⟩
          rw [hS1, Finset.mem_singleton] at hmem
          exact h.2 hmem
  have hdisj : ((Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint
      (fun e => ({(e, c)} : Finset (Fin D × Fin Q))) := by
    intro a _ b _ hab
    exact Finset.disjoint_singleton.2 (fun h => hab (congrArg Prod.fst h))
  have hprob_coord : ∀ (e : Fin D) (b : Bool),
      (prodDist d).probOf {s | s (e, c) = b} = if b then p else 1 - p := by
    intro e b
    have hEq : {s : Fin D × Fin Q → Bool | s (e, c) = b} = {s | s (e, c) ∈ ({b} : Set Bool)} := rfl
    rw [hEq, prodDist_probOf_coord]
    cases b <;> simp [d]
  have hE0 : μ.probOf E0 = p * (1 - p) ^ (D - 1) := by
    change (prodDist d).probOf E0 = _
    rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint d Finset.univ
      (fun e => {s | s (e, c) = if e = e₀ then true else false})
      (fun e => {(e, c)})
      (fun e _ s₁ s₂ h => by
        have hEq := h (e, c) (Finset.mem_singleton_self _)
        simp [hEq])
      hdisj]
    have hprod : (∏ e : Fin D, (prodDist d).probOf {s | s (e, c) = if e = e₀ then true else false}) =
        ∏ e : Fin D, if e = e₀ then p else 1 - p := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [hprob_coord]
      by_cases h : e = e₀ <;> simp [h]
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    simp only [ite_true]
    have herase : (∏ e ∈ Finset.univ.erase e₀, if e = e₀ then p else 1 - p) =
        ∏ _e ∈ Finset.univ.erase e₀, (1 - p) := by
      refine Finset.prod_congr rfl fun e he => ?_
      simp [(Finset.mem_erase.1 he).1]
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ e₀),
      Finset.card_univ, Fintype.card_fin]
  have hE1 : ∀ e₁ ∈ (Finset.univ.erase e₀ : Finset (Fin D)),
      μ.probOf (E1 e₁) = p * p * (1 - p) ^ (D - 2) := by
    intro e₁ he₁
    have he1_ne : e₁ ≠ e₀ := (Finset.mem_erase.1 he₁).1
    change (prodDist d).probOf (E1 e₁) = _
    rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint d Finset.univ
      (fun e => {s | s (e, c) = if e = e₀ ∨ e = e₁ then true else false})
      (fun e => {(e, c)})
      (fun e _ s₁ s₂ h => by
        have hEq := h (e, c) (Finset.mem_singleton_self _)
        simp [hEq])
      hdisj]
    have hprod : (∏ e : Fin D, (prodDist d).probOf {s | s (e, c) = if e = e₀ ∨ e = e₁ then true else false}) =
        ∏ e : Fin D, if e = e₀ ∨ e = e₁ then p else 1 - p := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [hprob_coord]
      by_cases h : e = e₀ ∨ e = e₁ <;> simp [h]
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    simp only [true_or, ite_true]
    rw [← Finset.mul_prod_erase (Finset.univ.erase e₀) _ he₁]
    simp only [or_true, ite_true]
    have herase : (∏ e ∈ (Finset.univ.erase e₀).erase e₁, if e = e₀ ∨ e = e₁ then p else 1 - p) =
        ∏ _e ∈ (Finset.univ.erase e₀).erase e₁, (1 - p) := by
      refine Finset.prod_congr rfl fun e he => ?_
      have hne1 : e ≠ e₁ := (Finset.mem_erase.1 he).1
      have hne0 : e ≠ e₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 he).2).1
      simp [hne0, hne1]
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem he₁,
      Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, Fintype.card_fin]
    have hsub2 : D - 1 - 1 = D - 2 := by omega
    rw [hsub2]
    ring
  have hbound : μ.probOf {s | starBinarySurvives D Q s e₀ c} ≤
      μ.probOf E0 + ∑ e₁ ∈ (Finset.univ.erase e₀ : Finset (Fin D)), μ.probOf (E1 e₁) := by
    exact (μ.probOf_mono hsub).trans ((μ.probOf_union_le _ _).trans
      (add_le_add le_rfl (μ.probOf_biUnion_le _ _)))
  have hsumE1 : (∑ e₁ ∈ (Finset.univ.erase e₀ : Finset (Fin D)), μ.probOf (E1 e₁)) =
      ((D - 1 : ℕ) : ℝ) * (p * p * (1 - p) ^ (D - 2)) := by
    rw [Finset.sum_congr rfl hE1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hE0, hsumE1] at hbound
  linarith

private lemma exp_neg_le_six_div_cube {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ 6 / t ^ 3 := by
  have hsum : t ^ 3 / 6 ≤ Real.exp t := by
    have hmem : 3 ∈ Finset.range 4 := by decide
    have h1 := Finset.single_le_sum (f := fun i => t ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    have h2 := Real.sum_le_exp_of_nonneg ht.le 4
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac] at h1
    exact h1.trans h2
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hexp_pos (pow_pos ht 3)]
  have h6 : t ^ 3 ≤ 6 * Real.exp t := by linarith
  linarith

end PropStar

/-- **Proposition 7 (`prop:star`)**: Binary-factor short-cycle pruning collapse on a `D`-star. -/
theorem prop7_star : Section10PropStarStmt := by
  intro α ν hα hν0 hν1 ε hε
  let c₀ : ℝ := 1 / (8 * α)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let M : ℝ := max 2 (12 / (c₀ ^ 3 * ε))
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let D₀ : ℕ := max 4 (Nat.ceil (M ^ ν⁻¹) + 1)
  refine ⟨D₀, fun D hD => ?_⟩
  dsimp only
  intro hp0 hp1 e₀
  have hD4 : 4 ≤ D := le_trans (le_max_left _ _) hD
  have hD2 : 2 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  set Q : ℕ := Nat.ceil (α * (D : ℝ))
  set d : ℕ := Nat.floor ((D : ℝ) ^ ν)
  set p : ℝ := (d : ℝ) / (Q : ℝ)
  let μ := constBernoulliProd (ι := Fin D × Fin Q) p hp0 hp1
  have hfirst : μ.probOf {s | ∃ c : Fin Q, starBinarySurvives D Q s e₀ c} ≤
      (Q : ℝ) * p * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2)) := by
    have hev : {s : Fin D × Fin Q → Bool | ∃ c : Fin Q, starBinarySurvives D Q s e₀ c} =
        ⋃ c ∈ (Finset.univ : Finset (Fin Q)), {s | starBinarySurvives D Q s e₀ c} := by
      ext s; simp
    rw [hev]
    calc
      μ.probOf (⋃ c ∈ (Finset.univ : Finset (Fin Q)), {s | starBinarySurvives D Q s e₀ c})
        ≤ ∑ c : Fin Q, μ.probOf {s | starBinarySurvives D Q s e₀ c} :=
          μ.probOf_biUnion_le _ _
      _ ≤ ∑ _c : Fin Q, p * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2)) :=
          Finset.sum_le_sum fun c _ => PropStar.probOf_single_label_survives hD2 hp0 hp1 e₀ c
      _ = (Q : ℝ) * p * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  let X : ℝ := (D : ℝ) ^ ν
  have hXM : M ≤ X := by
    have hD_ceil : M ^ ν⁻¹ ≤ (D : ℝ) := by
      have h1 : Nat.ceil (M ^ ν⁻¹) ≤ D := by
        have := le_trans (le_max_right 4 _) hD
        omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le ν⁻¹) hD_ceil hν0.le
    rw [Real.rpow_inv_rpow hM_pos.le hν0.ne'] at hrpow
    exact hrpow
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hXM
  have hX_eps : 12 / (c₀ ^ 3 * ε) ≤ X := (le_max_right _ _).trans hXM
  have hX_pos : 0 < X := by linarith
  have hd_le_X : (d : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hd_ge_half : X / 2 ≤ (d : ℝ) := by
    have hlt : X - 1 < (d : ℝ) := Nat.sub_one_lt_floor X
    linarith
  have hQ_ge : α * (D : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_ge_D : (D : ℝ) ≤ (Q : ℝ) := by nlinarith
  have hQ_pos : 0 < (Q : ℝ) := lt_of_lt_of_le hD_pos hQ_ge_D
  have hQ_le : (Q : ℝ) ≤ 2 * α * (D : ℝ) := by
    have hlt : (Q : ℝ) < α * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    nlinarith
  have hQp : (Q : ℝ) * p = (d : ℝ) := by
    dsimp [p]
    field_simp [hQ_pos.ne']
  have hD1p : ((D - 1 : ℕ) : ℝ) * p ≤ X := by
    have h1 : ((D - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by
      have : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.2 (Nat.sub_le D 1)
      exact this.trans hQ_ge_D
    have h2 : ((D - 1 : ℕ) : ℝ) * p ≤ (Q : ℝ) * p := mul_le_mul_of_nonneg_right h1 hp0
    rw [hQp] at h2
    exact h2.trans hd_le_X
  have hD2p : c₀ * X ≤ ((D - 2 : ℕ) : ℝ) * p := by
    have hD2_ge : (D : ℝ) / 2 ≤ ((D - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hD2]
      have hD4r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
      norm_num
      linarith
    have hp_ge : (X / 2) / (2 * α * (D : ℝ)) ≤ p := by
      dsimp [p]
      calc
        (X / 2) / (2 * α * (D : ℝ)) ≤ (d : ℝ) / (2 * α * (D : ℝ)) :=
          div_le_div_of_nonneg_right hd_ge_half (by positivity)
        _ ≤ (d : ℝ) / (Q : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) hQ_pos hQ_le
    calc
      c₀ * X = ((D : ℝ) / 2) * ((X / 2) / (2 * α * (D : ℝ))) := by
        dsimp [c₀]; field_simp [hD_pos.ne', (show (0 : ℝ) < α by linarith).ne']; ring
      _ ≤ ((D - 2 : ℕ) : ℝ) * p :=
        mul_le_mul hD2_ge hp_ge (by positivity) (Nat.cast_nonneg _)
  have hpow_le : (1 - p) ^ (D - 1) ≤ (1 - p) ^ (D - 2) := by
    have hsub1 : D - 1 = (D - 2) + 1 := by omega
    rw [hsub1, pow_succ]
    have h1p0 : 0 ≤ 1 - p := by linarith
    have h1p1 : 1 - p ≤ 1 := by linarith
    nlinarith [pow_nonneg h1p0 (D - 2)]
  have hexp_bound : (1 - p) ^ (D - 2) ≤ 6 / (c₀ * X) ^ 3 := by
    have h1p_exp : (1 - p) ^ (D - 2) ≤ Real.exp (- (((D - 2 : ℕ) : ℝ) * p)) := by
      calc
        (1 - p) ^ (D - 2) ≤ (Real.exp (-p)) ^ (D - 2) :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) _
        _ = Real.exp (- (((D - 2 : ℕ) : ℝ) * p)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    exact h1p_exp.trans ((Real.exp_le_exp.2 (neg_le_neg hD2p)).trans
      (PropStar.exp_neg_le_six_div_cube (mul_pos hc₀_pos hX_pos)))
  have hpow_nn : 0 ≤ (1 - p) ^ (D - 2) := pow_nonneg (by linarith) _
  calc
    (Q : ℝ) * p * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2))
      = (d : ℝ) * ((1 - p) ^ (D - 1) + ((D - 1 : ℕ) : ℝ) * p * (1 - p) ^ (D - 2)) := by rw [hQp]
    _ ≤ X * ((1 - p) ^ (D - 2) + X * (1 - p) ^ (D - 2)) := by
        refine mul_le_mul hd_le_X ?_ (by positivity) hX_pos.le
        exact add_le_add hpow_le (mul_le_mul_of_nonneg_right hD1p hpow_nn)
    _ = X * (1 + X) * (1 - p) ^ (D - 2) := by ring
    _ ≤ (2 * X ^ 2) * (6 / (c₀ * X) ^ 3) := by
        refine mul_le_mul (by nlinarith) hexp_bound hpow_nn (by positivity)
    _ = 12 / (c₀ ^ 3 * X) := by
        field_simp [hc₀_pos.ne', hX_pos.ne']
        ring
    _ ≤ ε := by
        rw [div_le_iff₀ (mul_pos (pow_pos hc₀_pos 3) hX_pos)]
        rw [div_le_iff₀ (mul_pos (pow_pos hc₀_pos 3) hε)] at hX_eps
        nlinarith

end CFJM.DesignsAndBarriers
