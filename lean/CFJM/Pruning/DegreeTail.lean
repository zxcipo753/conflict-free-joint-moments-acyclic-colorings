import CFJM.Pruning.WitnessBound

/-!
# Retained Degree Concentration Tail (Lemma 2.1 Eq. `(2.2)`)

Proves Field 3 (`degree_tail`) of `CFJM.Contracts.PruningPkg`: for every resource `v`,
under the independent `p = d / Q` sample `sampleDist`,
`|d_*(v) - d * d_v / Q| > ζ * d` occurs with probability at most `exp(- D ^ κ₁)`.

The proof decomposes the deviation into five rare events:
1. Initial sample upper tail (`binomial_upper_chernoff`),
2. Initial sample lower tail (`binomial_lower_chernoff`),
3. Stage-1 short-cycle removals at `v` (`shortIncCycle_tail_case1`),
4. Stage-2 resource-cap violation at any `w ∈ ⋃_{x ∈ assignsAt v} H.res x` (`chernoff_upper_le_one`),
5. Stage-2 conflict-degree-cap violation at any `x ∈ assignsAt v` and `j ∈ [2, ℓ]`
   (using girth `> cal.T ≥ 4` in `S₁`, which forces all active rank-`j` conflicts at `x` to be
   pairwise disjoint outside `{x}`, yielding a factorial union bound `≤ exp(-2d)`).
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section ElementaryBounds

private lemma descFactorial_le_pow_nat (n : ℕ) : ∀ m : ℕ, n.descFactorial m ≤ n ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le n m) (descFactorial_le_pow_nat n m)

private lemma nat_choose_le_pow_div_factorial (n m : ℕ) :
    (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
  have hfac : n.descFactorial m = m.factorial * n.choose m :=
    Nat.descFactorial_eq_factorial_mul_choose n m
  have hdesc : n.descFactorial m ≤ n ^ m := descFactorial_le_pow_nat n m
  have hprod : (m.factorial : ℝ) * (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
    exact_mod_cast (hfac ▸ hdesc)
  exact (le_div_iff₀' (Nat.cast_pos.2 (Nat.factorial_pos m))).2 hprod

private lemma one_div_factorial_le_exp_div_pow {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hmpow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hm_pos.le (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (m : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact hsingle.trans hsum
  have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hterm
  have hdiv : ((m : ℝ) ^ m / (m.factorial : ℝ)) / (m : ℝ) ^ m ≤
      (Real.exp 1) ^ m / (m : ℝ) ^ m :=
    div_le_div_of_nonneg_right hterm hmpow_pos.le
  rw [div_pow]
  have hsimp : ((m : ℝ) ^ m / (m.factorial : ℝ)) / (m : ℝ) ^ m = (1 : ℝ) / (m.factorial : ℝ) := by
    field_simp [hmpow_pos.ne']
  rwa [hsimp] at hdiv

private lemma exp_one_div_four_le_exp_neg_quarter :
    Real.exp 1 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have h2 : Real.exp (1 / 8 : ℝ) ≤ (8 / 7 : ℝ) := by
    have hinv : (Real.exp (-(1 / 8 : ℝ)))⁻¹ ≤ (7 / 8 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    have heq : Real.exp (1 / 8 : ℝ) = (Real.exp (-(1 / 8 : ℝ)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [heq]
    linarith [hinv]
  have h3 : Real.exp 1 = (Real.exp (1 / 8 : ℝ)) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : Real.exp 1 ≤ (8 / 7 : ℝ) ^ 8 :=
    h3 ▸ pow_le_pow_left₀ (Real.exp_pos _).le h2 8
  have h5 : (8 / 7 : ℝ) ^ 8 ≤ 3 := by norm_num
  have h6 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  linarith

end ElementaryBounds

section Stage1AndChernoffPieces

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

private lemma resDegIn_sampleFinset_eq_boolCount
    (H : MatchingHostSpec Res Assign) (s : Assign → Bool) (v : Res) :
    (resDegIn H (sampleFinset s) v : ℝ) = boolCount (H.assignsAt v) s := by
  rw [boolCount_eq_card]
  unfold resDegIn sampleFinset MatchingHostSpec.assignsAt
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- Because `stage1Prune` destroys all incidence cycles of length `≤ cal.T` (and `4 ≤ cal.T`),
any two distinct active conflicts containing `x ∈ S₁` are disjoint outside `{x}`. -/
private lemma stage1_confs_disjoint_erase
    (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (S₀ : Finset Assign) {x : Assign}
    (hx : x ∈ stage1Prune H confs cal.T S₀)
    {C₁ C₂ : Finset Assign}
    (hC₁ : C₁ ∈ confs) (hC₁sub : C₁ ⊆ stage1Prune H confs cal.T S₀) (hxC₁ : x ∈ C₁)
    (hC₂ : C₂ ∈ confs) (hC₂sub : C₂ ⊆ stage1Prune H confs cal.T S₀) (hxC₂ : x ∈ C₂)
    (hne : C₁ ≠ C₂) :
    Disjoint (C₁.erase x) (C₂.erase x) := by
  classical
  by_contra hnot
  rcases Finset.not_disjoint_iff.1 hnot with ⟨y, hy1, hy2⟩
  rcases Finset.mem_erase.1 hy1 with ⟨hyx, hyC₁⟩
  rcases Finset.mem_erase.1 hy2 with ⟨_, hyC₂⟩
  have hsub10 : stage1Prune H confs cal.T S₀ ⊆ S₀ := stage1Prune_subset H confs cal.T S₀
  have hxS₀ : x ∈ S₀ := hsub10 hx
  have hC₁S₀ : C₁ ⊆ S₀ := hC₁sub.trans hsub10
  have hC₂S₀ : C₂ ⊆ S₀ := hC₂sub.trans hsub10
  have hyS₀ : y ∈ S₀ := hC₁S₀ hyC₁
  let G := incGraph H confs S₀
  have he1 : G.Adj (Sum.inl x) (Sum.inr (Sum.inr C₁)) := ⟨hxS₀, hC₁, hC₁S₀, hxC₁⟩
  have he2 : G.Adj (Sum.inr (Sum.inr C₁)) (Sum.inl y) := ⟨hyS₀, hC₁, hC₁S₀, hyC₁⟩
  have he3 : G.Adj (Sum.inl y) (Sum.inr (Sum.inr C₂)) := ⟨hyS₀, hC₂, hC₂S₀, hyC₂⟩
  have he4 : G.Adj (Sum.inr (Sum.inr C₂)) (Sum.inl x) := ⟨hxS₀, hC₂, hC₂S₀, hxC₂⟩
  let p : G.Walk (Sum.inl x) (Sum.inl x) :=
    SimpleGraph.Walk.cons he1
      (SimpleGraph.Walk.cons he2
        (SimpleGraph.Walk.cons he3
          (SimpleGraph.Walk.cons he4 SimpleGraph.Walk.nil)))
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [p]
      simp [SimpleGraph.Walk.isTrail_def, hyx, hyx.symm, hne]
    · dsimp only [p]
      simp
    · dsimp only [p]
      simp [hyx, hne]
  have hlen : p.length ≤ cal.T := by
    have h4 : p.length = 4 := rfl
    rw [h4]
    unfold MetaCalendar.T
    omega
  have hon : OnShortIncCycle H confs S₀ cal.T x := ⟨hxS₀, p, hcyc, hlen⟩
  have hxnot : ¬ OnShortIncCycle H confs S₀ cal.T x := (Finset.mem_filter.1 hx).2
  exact hxnot hon

/-- Initial-sample upper deviation tail for any resource `v`:
`Pr[d_S0(v) > μ_v + ζ d] ≤ exp(- (ζ^2 / 3) * d)`. -/
private lemma probOf_initial_upper_le
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hD1 : 1 ≤ D) (hHyp : H.SatisfiesHypotheses cal.hp D Q) (v : Res) :
    (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge).probOf
        {s | (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) + cal.ζ * (cal.d D : ℝ) <
          (resDegIn H (sampleFinset s) v : ℝ)} ≤
      Real.exp (- (cal.ζ ^ 2 / 3) * (cal.d D : ℝ)) := by
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) := by exact_mod_cast one_le_d cal hD1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1) hHyp.H1_Q_ge)
  have hζ_pos : 0 < cal.ζ := cal.hζ0
  have hζ_le1 : cal.ζ ≤ 1 := by linarith [cal.hζ, cal.hξ]
  let p : ℝ := cal.pEdge D Q
  let μ_v : ℝ := (H.resDeg v : ℝ) * p
  have hμ_eq : (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) = μ_v := by
    dsimp [μ_v, p, MetaCalendar.pEdge]; ring
  by_cases hdeg0 : H.resDeg v = 0
  · have hemp : {s : Assign → Bool |
        (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) + cal.ζ * (cal.d D : ℝ) <
          (resDegIn H (sampleFinset s) v : ℝ)} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hcard0 : (H.assignsAt v).card = 0 := hdeg0
      rw [resDegIn_sampleFinset_eq_boolCount, boolCount_eq_card,
        Finset.card_eq_zero.1 hcard0, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        hdeg0, Nat.cast_zero, mul_zero, zero_div, zero_add]
      exact mul_nonneg hζ_pos.le hd_pos.le
    rw [hemp, (sampleDist cal hD1 hHyp.H1_Q_ge).probOf_empty]
    exact (Real.exp_pos _).le
  · have hdeg_pos : (0 : ℝ) < (H.resDeg v : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hdeg0)
    have hp_pos : 0 < p := div_pos hd_pos hQ_pos
    have hμ_pos : 0 < μ_v := mul_pos hdeg_pos hp_pos
    have hμ_le_d : μ_v ≤ (cal.d D : ℝ) := by
      have hle : (H.resDeg v : ℝ) ≤ (Q : ℝ) := Nat.cast_le.2 (resDeg_le_Q hHyp v)
      have h1 : (H.resDeg v : ℝ) * p ≤ (Q : ℝ) * p := mul_le_mul_of_nonneg_right hle hp_pos.le
      have hQp : (Q : ℝ) * p = (cal.d D : ℝ) := by
        dsimp [p, MetaCalendar.pEdge]; exact mul_div_cancel₀ _ hQ_pos.ne'
      exact h1.trans_eq hQp
    let δ : ℝ := cal.ζ * (cal.d D : ℝ) / μ_v
    have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg hζ_pos.le hd_pos.le) hμ_pos.le
    have hthresh : (1 + δ) * ((H.assignsAt v).card : ℝ) * p = μ_v + cal.ζ * (cal.d D : ℝ) := by
      have hcard : ((H.assignsAt v).card : ℝ) = (H.resDeg v : ℝ) := rfl
      rw [hcard, mul_assoc]
      change (1 + δ) * μ_v = μ_v + cal.ζ * (cal.d D : ℝ)
      dsimp [δ]
      field_simp [hμ_pos.ne']
    have hsub : {s : Assign → Bool |
        (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) + cal.ζ * (cal.d D : ℝ) <
          (resDegIn H (sampleFinset s) v : ℝ)} ⊆
        {s | (1 + δ) * (((H.assignsAt v).card : ℝ) * p) ≤ boolCount (H.assignsAt v) s} := by
      intro s hs
      dsimp only [Set.mem_ofPred_eq] at hs ⊢
      rw [resDegIn_sampleFinset_eq_boolCount, hμ_eq] at hs
      rw [← mul_assoc, hthresh]
      exact hs.le
    have hch := binomial_upper_chernoff (H.assignsAt v) p
      (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD1 hHyp.H1_Q_ge) hδ0
    refine ((sampleDist cal hD1 hHyp.H1_Q_ge).probOf_mono hsub).trans (hch.trans ?_)
    refine Real.exp_le_exp.2 ?_
    have hcard_eq : ((H.assignsAt v).card : ℝ) * p = μ_v := rfl
    rw [hcard_eq]
    have hden_pos : 0 < 2 * μ_v + cal.ζ * (cal.d D : ℝ) := by positivity
    have hden_le : 2 * μ_v + cal.ζ * (cal.d D : ℝ) ≤ 3 * (cal.d D : ℝ) := by nlinarith
    have hid : δ ^ 2 / (2 + δ) * μ_v =
        (cal.ζ * (cal.d D : ℝ)) ^ 2 / (2 * μ_v + cal.ζ * (cal.d D : ℝ)) := by
      dsimp [δ]
      field_simp [hμ_pos.ne', hden_pos.ne']
    have hlow : (cal.ζ ^ 2 / 3) * (cal.d D : ℝ) ≤
        (cal.ζ * (cal.d D : ℝ)) ^ 2 / (2 * μ_v + cal.ζ * (cal.d D : ℝ)) := by
      have h1 : (cal.ζ * (cal.d D : ℝ)) ^ 2 / (3 * (cal.d D : ℝ)) ≤
          (cal.ζ * (cal.d D : ℝ)) ^ 2 / (2 * μ_v + cal.ζ * (cal.d D : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      have h2 : (cal.ζ * (cal.d D : ℝ)) ^ 2 / (3 * (cal.d D : ℝ)) =
          (cal.ζ ^ 2 / 3) * (cal.d D : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    linarith [hid, hlow]

/-- Initial-sample lower deviation tail for any resource `v`:
`Pr[d_S0(v) < μ_v - (ζ / 2) * d] ≤ exp(- (ζ^2 / 8) * d)`. -/
private lemma probOf_initial_lower_le
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hD1 : 1 ≤ D) (hHyp : H.SatisfiesHypotheses cal.hp D Q) (v : Res) :
    (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge).probOf
        {s | (resDegIn H (sampleFinset s) v : ℝ) <
          (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) - (cal.ζ / 2) * (cal.d D : ℝ)} ≤
      Real.exp (- (cal.ζ ^ 2 / 8) * (cal.d D : ℝ)) := by
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) := by exact_mod_cast one_le_d cal hD1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1) hHyp.H1_Q_ge)
  have hζ_pos : 0 < cal.ζ := cal.hζ0
  let p : ℝ := cal.pEdge D Q
  let μ_v : ℝ := (H.resDeg v : ℝ) * p
  have hμ_eq : (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) = μ_v := by
    dsimp [μ_v, p, MetaCalendar.pEdge]; ring
  by_cases hsmall : μ_v < (cal.ζ / 2) * (cal.d D : ℝ)
  · have hemp : {s : Assign → Bool |
        (resDegIn H (sampleFinset s) v : ℝ) <
          (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) - (cal.ζ / 2) * (cal.d D : ℝ)} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hμ_eq]
      have h0 : (0 : ℝ) ≤ (resDegIn H (sampleFinset s) v : ℝ) := Nat.cast_nonneg _
      linarith
    rw [hemp, (sampleDist cal hD1 hHyp.H1_Q_ge).probOf_empty]
    exact (Real.exp_pos _).le
  · push Not at hsmall
    have hμ_pos : 0 < μ_v := lt_of_lt_of_le (by positivity) hsmall
    have hμ_le_d : μ_v ≤ (cal.d D : ℝ) := by
      have hp0 : 0 ≤ p := cal.pEdge_nonneg D Q
      have hle : (H.resDeg v : ℝ) ≤ (Q : ℝ) := Nat.cast_le.2 (resDeg_le_Q hHyp v)
      have h1 : (H.resDeg v : ℝ) * p ≤ (Q : ℝ) * p := mul_le_mul_of_nonneg_right hle hp0
      have hQp : (Q : ℝ) * p = (cal.d D : ℝ) := by
        dsimp [p, MetaCalendar.pEdge]; exact mul_div_cancel₀ _ hQ_pos.ne'
      exact h1.trans_eq hQp
    let δ : ℝ := (cal.ζ / 2) * (cal.d D : ℝ) / μ_v
    have hδ0 : 0 ≤ δ := div_nonneg (by positivity) hμ_pos.le
    have hδ1 : δ ≤ 1 := (div_le_one hμ_pos).2 hsmall
    have hthresh : (1 - δ) * (((H.assignsAt v).card : ℝ) * p) = μ_v - (cal.ζ / 2) * (cal.d D : ℝ) := by
      have hcard_eq : ((H.assignsAt v).card : ℝ) * p = μ_v := rfl
      rw [hcard_eq]
      dsimp [δ]
      field_simp [hμ_pos.ne']
    have hsub : {s : Assign → Bool |
        (resDegIn H (sampleFinset s) v : ℝ) <
          (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ) - (cal.ζ / 2) * (cal.d D : ℝ)} ⊆
        {s | boolCount (H.assignsAt v) s ≤ (1 - δ) * (((H.assignsAt v).card : ℝ) * p)} := by
      intro s hs
      dsimp only [Set.mem_ofPred_eq] at hs ⊢
      rw [resDegIn_sampleFinset_eq_boolCount, hμ_eq] at hs
      rw [hthresh]
      exact hs.le
    have hch := binomial_lower_chernoff (H.assignsAt v) p
      (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD1 hHyp.H1_Q_ge) hδ0 hδ1
    refine ((sampleDist cal hD1 hHyp.H1_Q_ge).probOf_mono hsub).trans (hch.trans ?_)
    refine Real.exp_le_exp.2 ?_
    have hcard_eq : ((H.assignsAt v).card : ℝ) * p = μ_v := rfl
    rw [hcard_eq]
    have hid : δ ^ 2 * μ_v / 2 = ((cal.ζ / 2) * (cal.d D : ℝ)) ^ 2 / (2 * μ_v) := by
      dsimp [δ]
      field_simp [hμ_pos.ne']
    have hlow : (cal.ζ ^ 2 / 8) * (cal.d D : ℝ) ≤
        ((cal.ζ / 2) * (cal.d D : ℝ)) ^ 2 / (2 * μ_v) := by
      have h1 : ((cal.ζ / 2) * (cal.d D : ℝ)) ^ 2 / (2 * (cal.d D : ℝ)) ≤
          ((cal.ζ / 2) * (cal.d D : ℝ)) ^ 2 / (2 * μ_v) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h2 : ((cal.ζ / 2) * (cal.d D : ℝ)) ^ 2 / (2 * (cal.d D : ℝ)) =
          (cal.ζ ^ 2 / 8) * (cal.d D : ℝ) := by
        field_simp [hd_pos.ne']
        ring
      linarith
    linarith [hid, hlow]

/-- Single-resource cap-violation probability:
`Pr[(1 + ζ) * d < d_S0(w)] ≤ exp(- (ζ^2 / 3) * d)`. -/
private lemma probOf_res_cap_single_le
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hD1 : 1 ≤ D) (hHyp : H.SatisfiesHypotheses cal.hp D Q) (w : Res) :
    (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge).probOf
        {s | (1 + cal.ζ) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} ≤
      Real.exp (- cal.ζ ^ 2 * (cal.d D : ℝ) / 3) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1) hHyp.H1_Q_ge)
  let p : ℝ := cal.pEdge D Q
  have hp0 : 0 ≤ p := cal.pEdge_nonneg D Q
  have hp1 : p ≤ 1 := cal.pEdge_le_one hD1 hHyp.H1_Q_ge
  let X : Assign → (Assign → Bool) → ℝ := fun x s => cond (s x) (1 : ℝ) 0
  have hind : MutuallyIndepVars (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge)
      (H.assignsAt w) X := by
    unfold sampleDist constBernoulliProd
    exact MutuallyIndepVars.of_coords (fun _ => FinDist.bernoulli p hp0 hp1) (H.assignsAt w)
      (fun _ b => cond b (1 : ℝ) 0)
  have hsum_le : ∑ x ∈ H.assignsAt w,
      (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge).expect (X x) ≤ (cal.d D : ℝ) := by
    have hterm : ∀ x ∈ H.assignsAt w,
        (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge).expect (X x) = p := fun x _ => by
      simpa [sampleDist, constBernoulliProd, bernoulliProd, X] using
        expect_boolIndicator_bernoulliProd (fun _ : Assign => p) (fun _ => hp0) (fun _ => hp1) x
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hle : ((H.assignsAt w).card : ℝ) ≤ (Q : ℝ) :=
      Nat.cast_le.2 (card_assignsAt_le_Q hHyp w)
    have hQp : (Q : ℝ) * p = (cal.d D : ℝ) := by
      dsimp [p, MetaCalendar.pEdge]; exact mul_div_cancel₀ _ hQ_pos.ne'
    exact (mul_le_mul_of_nonneg_right hle hp0).trans_eq hQp
  have hsub : {s : Assign → Bool |
      (1 + cal.ζ) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} ⊆
      {s | (1 + cal.ζ) * (cal.d D : ℝ) ≤ ∑ x ∈ H.assignsAt w, X x s} := by
    intro s hs
    dsimp only [Set.mem_ofPred_eq] at hs ⊢
    rw [resDegIn_sampleFinset_eq_boolCount] at hs
    exact hs.le
  have hζ1 : cal.ζ ≤ 1 := by linarith [cal.hζ, cal.hξ]
  exact ((sampleDist cal hD1 hHyp.H1_Q_ge).probOf_mono hsub).trans
    (chernoff_upper_le_one (sampleDist cal hD1 hHyp.H1_Q_ge) (H.assignsAt w) hind
      (fun x _ s => by dsimp [X]; cases s x <;> norm_num)
      (fun x _ s => by dsimp [X]; cases s x <;> norm_num)
      hsum_le (Nat.cast_nonneg _) cal.hζ0.le hζ1)

/-- Single `(x, j)` Stage-2 conflict-degree-cap violation probability:
`Pr[x ∈ S₁ ∧ 4 * Γ' * d^(j-1) < confDegIn confs S₁ j x] ≤ exp(- 2 * d)`. -/
private lemma probOf_conf_cap_single_le
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hD1 : 1 ≤ D) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (haug_C2 : ∀ j ∈ Finset.Icc 2 cal.hp.ℓ, ∀ x : Assign,
      (confDegIn (augConflicts H cal.hp D) Finset.univ j x : ℝ) ≤
        (cal.hp.Γ + 1) * (D : ℝ) ^ (j - 1))
    (x : Assign) {j : ℕ} (hj : j ∈ Finset.Icc 2 cal.hp.ℓ) :
    let confs := augConflicts H cal.hp D
    (sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge).probOf
        {s | x ∈ stage1Prune H confs cal.T (sampleFinset s) ∧
          4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1) <
            (confDegIn confs (stage1Prune H confs cal.T (sampleFinset s)) j x : ℝ)} ≤
      Real.exp (- 2 * (cal.d D : ℝ)) := by
  classical
  dsimp only
  let confs := augConflicts H cal.hp D
  let μ := sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge
  let p : ℝ := cal.pEdge D Q
  have hd1 : 1 ≤ cal.d D := one_le_d cal hD1
  have hd1R : (1 : ℝ) ≤ (cal.d D : ℝ) := by exact_mod_cast hd1
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) := lt_of_lt_of_le zero_lt_one hd1R
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1) hHyp.H1_Q_ge)
  have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1
  have hΓ'2 : 2 ≤ cal.Γ' := cal.Γ'_ge_two
  let thresh : ℝ := 4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1)
  let m : ℕ := Nat.floor thresh + 1
  have hthresh_lt_m : thresh < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one thresh
  have hd_le_pow : (cal.d D : ℝ) ≤ (cal.d D : ℝ) ^ (j - 1) := by
    simpa [pow_one] using pow_le_pow_right₀ hd1R (by omega : 1 ≤ j - 1)
  have h8d_le_thresh : 8 * (cal.d D : ℝ) ≤ thresh := by
    dsimp [thresh]
    nlinarith
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  let 𝒜 : Finset (Finset Assign) :=
    confs.filter (fun C => C.card = j ∧ C ⊆ Finset.univ ∧ x ∈ C)
  let GoodSets : Finset (Finset (Finset Assign)) :=
    (𝒜.powersetCard m).filter
      (fun ℬ => (ℬ : Set (Finset Assign)).PairwiseDisjoint (fun C => C.erase x))
  have hsub :
      {s : Assign → Bool | x ∈ stage1Prune H confs cal.T (sampleFinset s) ∧
        thresh < (confDegIn confs (stage1Prune H confs cal.T (sampleFinset s)) j x : ℝ)} ⊆
      ⋃ ℬ ∈ GoodSets, {s | ℬ.biUnion (fun C => C.erase x) ⊆ sampleFinset s} := by
    intro s ⟨hxS₁, hgt⟩
    let S₁ := stage1Prune H confs cal.T (sampleFinset s)
    let ℱ := confs.filter (fun C => C.card = j ∧ C ⊆ S₁ ∧ x ∈ C)
    have hm_le_F : m ≤ ℱ.card := by
      have hfloor_lt : Nat.floor thresh < ℱ.card := by
        have hfl : (Nat.floor thresh : ℝ) ≤ thresh := Nat.floor_le (by dsimp [thresh]; positivity)
        have : (Nat.floor thresh : ℝ) < (ℱ.card : ℝ) := lt_of_le_of_lt hfl hgt
        exact_mod_cast this
      exact Nat.succ_le_of_lt hfloor_lt
    obtain ⟨ℬ, hℬF, hℬcard⟩ := Finset.exists_subset_card_eq hm_le_F
    have hℬA : ℬ ⊆ 𝒜 := by
      intro C hC
      rcases Finset.mem_filter.1 (hℬF hC) with ⟨hCc, hcard, _, hxC⟩
      exact Finset.mem_filter.2 ⟨hCc, hcard, Finset.subset_univ _, hxC⟩
    have hpd : (ℬ : Set (Finset Assign)).PairwiseDisjoint (fun C => C.erase x) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_filter.1 (hℬF hC₁) with ⟨hC₁c, _, hC₁sub, hxC₁⟩
      rcases Finset.mem_filter.1 (hℬF hC₂) with ⟨hC₂c, _, hC₂sub, hxC₂⟩
      exact stage1_confs_disjoint_erase H confs cal (sampleFinset s) hxS₁
        hC₁c hC₁sub hxC₁ hC₂c hC₂sub hxC₂ hne
    have hℬgood : ℬ ∈ GoodSets :=
      Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hℬA, hℬcard⟩, hpd⟩
    refine Set.mem_biUnion hℬgood ?_
    intro y hy
    rcases Finset.mem_biUnion.1 hy with ⟨C, hCℬ, hyC⟩
    have hCsub : C ⊆ S₁ := (Finset.mem_filter.1 (hℬF hCℬ)).2.2.1
    exact stage1Prune_subset H confs cal.T (sampleFinset s) (hCsub (Finset.mem_erase.1 hyC).2)
  have hsingle : ∀ ℬ ∈ GoodSets,
      μ.probOf {s | ℬ.biUnion (fun C => C.erase x) ⊆ sampleFinset s} ≤ (p ^ (j - 1)) ^ m := by
    intro ℬ hℬ
    rcases Finset.mem_filter.1 hℬ with ⟨hℬpc, hpd⟩
    rcases Finset.mem_powersetCard.1 hℬpc with ⟨hℬA, hℬcard⟩
    have hcard_bi : (ℬ.biUnion (fun C => C.erase x)).card = (j - 1) * m := by
      rw [Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hpd hC₁ hC₂ hne)]
      have hterm : ∀ C ∈ ℬ, (C.erase x).card = j - 1 := fun C hC => by
        rcases Finset.mem_filter.1 (hℬA hC) with ⟨_, hCcard, _, hxC⟩
        rw [Finset.card_erase_of_mem hxC, hCcard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hℬcard, mul_comm]
    rw [sampleDist_probOf_subset cal hD1 hHyp.H1_Q_ge, hcard_bi, pow_mul]
  have hGood_card : (GoodSets.card : ℝ) ≤ (𝒜.card.choose m : ℝ) := by
    have h1 : GoodSets.card ≤ (𝒜.powersetCard m).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powersetCard] at h1
    exact_mod_cast h1
  have h𝒜_le : (𝒜.card : ℝ) ≤ cal.Γ' * (D : ℝ) ^ (j - 1) := by
    simpa [𝒜, confDegIn, MetaCalendar.Γ'] using haug_C2 j hj x
  have hp_le : p ≤ (cal.d D : ℝ) / (D : ℝ) := by
    dsimp [p, MetaCalendar.pEdge]
    exact div_le_div_of_nonneg_left hd_pos.le hD_pos (Nat.cast_le.2 hHyp.H1_Q_ge)
  have hAp_le : (𝒜.card : ℝ) * p ^ (j - 1) ≤ cal.Γ' * (cal.d D : ℝ) ^ (j - 1) := by
    have hp_pow : p ^ (j - 1) ≤ ((cal.d D : ℝ) / (D : ℝ)) ^ (j - 1) :=
      pow_le_pow_left₀ (cal.pEdge_nonneg D Q) hp_le (j - 1)
    have hmul := mul_le_mul h𝒜_le hp_pow (pow_nonneg (cal.pEdge_nonneg D Q) _) (by positivity)
    have hcancel : (cal.Γ' * (D : ℝ) ^ (j - 1)) * ((cal.d D : ℝ) / (D : ℝ)) ^ (j - 1) =
        cal.Γ' * (cal.d D : ℝ) ^ (j - 1) := by
      rw [div_pow]
      have hDpow_ne : (D : ℝ) ^ (j - 1) ≠ 0 := (pow_pos hD_pos _).ne'
      field_simp [hDpow_ne]
    exact hmul.trans_eq hcancel
  have hbase_le : Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) / (m : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have hnum : Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) ≤ Real.exp 1 * (thresh / 4) := by
      have h1 : (𝒜.card : ℝ) * p ^ (j - 1) ≤ thresh / 4 := by
        dsimp [thresh]; linarith
      calc
        Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) = Real.exp 1 * ((𝒜.card : ℝ) * p ^ (j - 1)) := by
          ring
        _ ≤ Real.exp 1 * (thresh / 4) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hdiv1 : Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) / (m : ℝ) ≤
        (Real.exp 1 * (thresh / 4)) / (m : ℝ) :=
      div_le_div_of_nonneg_right hnum hm_posR.le
    have hdiv2 : (Real.exp 1 * (thresh / 4)) / (m : ℝ) ≤ Real.exp 1 / 4 := by
      rw [div_le_div_iff₀ hm_posR (by norm_num : (0 : ℝ) < 4)]
      have : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    exact (hdiv1.trans hdiv2).trans exp_one_div_four_le_exp_neg_quarter
  have hchoose_bound :
      (𝒜.card.choose m : ℝ) * (p ^ (j - 1)) ^ m ≤
        (Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) / (m : ℝ)) ^ m := by
    have h1 := nat_choose_le_pow_div_factorial 𝒜.card m
    have h2 := one_div_factorial_le_exp_div_pow hm_pos
    have hnn : 0 ≤ (𝒜.card : ℝ) ^ m * (p ^ (j - 1)) ^ m :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (pow_nonneg (cal.pEdge_nonneg D Q) _) _)
    calc
      (𝒜.card.choose m : ℝ) * (p ^ (j - 1)) ^ m
          ≤ ((𝒜.card : ℝ) ^ m / (m.factorial : ℝ)) * (p ^ (j - 1)) ^ m :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (pow_nonneg (cal.pEdge_nonneg D Q) _) _)
      _ = ((1 : ℝ) / (m.factorial : ℝ)) * ((𝒜.card : ℝ) ^ m * (p ^ (j - 1)) ^ m) := by ring
      _ ≤ (Real.exp 1 / (m : ℝ)) ^ m * ((𝒜.card : ℝ) ^ m * (p ^ (j - 1)) ^ m) :=
            mul_le_mul_of_nonneg_right h2 hnn
      _ = (Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) / (m : ℝ)) ^ m := by
            rw [← mul_pow, ← mul_pow]
            congr 1; ring
  have hpow_exp : (Real.exp (-(1 / 4 : ℝ))) ^ m ≤ Real.exp (- 2 * (cal.d D : ℝ)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    linarith
  have hunion : μ.probOf (⋃ ℬ ∈ GoodSets, {s | ℬ.biUnion (fun C => C.erase x) ⊆ sampleFinset s}) ≤
      (𝒜.card.choose m : ℝ) * (p ^ (j - 1)) ^ m := by
    calc
      μ.probOf (⋃ ℬ ∈ GoodSets, {s | ℬ.biUnion (fun C => C.erase x) ⊆ sampleFinset s})
          ≤ ∑ ℬ ∈ GoodSets, μ.probOf {s | ℬ.biUnion (fun C => C.erase x) ⊆ sampleFinset s} :=
            μ.probOf_biUnion_le GoodSets _
      _ ≤ ∑ _ℬ ∈ GoodSets, (p ^ (j - 1)) ^ m := Finset.sum_le_sum hsingle
      _ = (GoodSets.card : ℝ) * (p ^ (j - 1)) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (𝒜.card.choose m : ℝ) * (p ^ (j - 1)) ^ m :=
            mul_le_mul_of_nonneg_right hGood_card
              (pow_nonneg (pow_nonneg (cal.pEdge_nonneg D Q) _) _)
  have hbase_nn : 0 ≤ Real.exp 1 * (𝒜.card : ℝ) * p ^ (j - 1) / (m : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _))
      (pow_nonneg (cal.pEdge_nonneg D Q) _)) hm_posR.le
  exact ((μ.probOf_mono hsub).trans hunion).trans
    (hchoose_bound.trans ((pow_le_pow_left₀ hbase_nn hbase_le m).trans hpow_exp))

end Stage1AndChernoffPieces

section DegreeTailTheorem

/-- **`PruningPkg` Field 3 (`degree_tail`)**:
Lemma 2.1 Eq. `(2.2)` retained degree concentration `|d_*(v) - d * d_v / Q| ≤ ζ * d`
except with stretched-exponential probability `≤ exp(- D ^ κ₁)`. -/
theorem degree_tail (cal : MetaCalendar) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∃ D₁ : ℕ, ∃ hD₁ : 1 ≤ D₁,
      ∀ (D Q : ℕ) (hD : D₁ ≤ D),
        ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res]
          [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q),
          ∀ v : Res,
            (sampleDist cal (hD₁.trans hD) hHyp.H1_Q_ge).probOf
              {s | cal.ζ * (cal.d D : ℝ) <
                |(resDegIn H (prunedSet H cal D s) v : ℝ) -
                  (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)|} ≤
              Real.exp (- (D : ℝ) ^ κ₁) := by
  let κ₁ : ℝ := cal.θ₀ / 4
  have hκ₁_pos : 0 < κ₁ := div_pos cal.θ₀_pos (by norm_num)
  have hκ₁_lt_half : κ₁ < cal.θ₀ / 2 := by dsimp [κ₁]; linarith [cal.θ₀_pos]
  have hκ₁_lt_ν : κ₁ < cal.ν := by dsimp [κ₁]; linarith [cal.two_θ₀_lt_ν, cal.θ₀_pos]
  have hν_sub_θ₀ : 0 < cal.ν - cal.θ₀ := by linarith [cal.two_θ₀_lt_ν, cal.θ₀_pos]
  have hζ_pos : 0 < cal.ζ := cal.hζ0
  have hC₀_pos : 0 < cal.hp.C₀ := lt_of_lt_of_le zero_lt_one cal.hp.hC₀
  obtain ⟨D_aug, hD_aug, haug⟩ := exists_D_aug cal.hp
  obtain ⟨D_short, hD_short, hshort⟩ := shortIncCycle_tail_case1 cal
  obtain ⟨D_d, _, hD_d⟩ := eventually_half_rpow_le_d cal
  obtain ⟨D_θ, _, hD_θ⟩ := exists_nat_rpow_ge (4 / cal.ζ) (cal.ν - cal.θ₀) hν_sub_θ₀
  obtain ⟨N_up, _, hN_up⟩ := eventually_poly_exp_le_fifth 0 (cal.ζ ^ 2 / 6) cal.ν κ₁
    le_rfl (by positivity) hκ₁_pos hκ₁_lt_ν
  obtain ⟨N_lo, _, hN_lo⟩ := eventually_poly_exp_le_fifth 0 (cal.ζ ^ 2 / 16) cal.ν κ₁
    le_rfl (by positivity) hκ₁_pos hκ₁_lt_ν
  obtain ⟨N_cyc, _, hN_cyc⟩ := eventually_poly_exp_le_fifth 0 1 (cal.θ₀ / 2) κ₁
    le_rfl zero_lt_one hκ₁_pos hκ₁_lt_half
  obtain ⟨N_cap1, _, hN_cap1⟩ := eventually_poly_exp_le_fifth
    ((cal.hp.s : ℝ) * cal.hp.C₀) (cal.ζ ^ 2 / 6) cal.ν κ₁
    (by positivity) (by positivity) hκ₁_pos hκ₁_lt_ν
  obtain ⟨N_cap2, _, hN_cap2⟩ := eventually_poly_exp_le_fifth
    ((cal.hp.ℓ : ℝ) * cal.hp.C₀) 1 cal.ν κ₁
    (by positivity) zero_lt_one hκ₁_pos hκ₁_lt_ν
  let D₁ : ℕ := max (max (max D_aug D_short) (max D_d D_θ))
    (max (max N_up N_lo) (max N_cyc (max N_cap1 N_cap2)))
  have hD₁ : 1 ≤ D₁ := by
    have : D_aug ≤ D₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    exact hD_aug.trans this
  refine ⟨κ₁, hκ₁_pos, D₁, hD₁, fun D Q hD Res Assign _ _ _ _ H hHyp v => ?_⟩
  classical
  have hD1 : 1 ≤ D := hD₁.trans hD
  have hD_aug_le : D_aug ≤ D := by omega
  have hD_short_le : D_short ≤ D := by omega
  have hD_d_le : D_d ≤ D := by omega
  have hD_θ_le : D_θ ≤ D := by omega
  have hN_up_le : N_up ≤ D := by omega
  have hN_lo_le : N_lo ≤ D := by omega
  have hN_cyc_le : N_cyc ≤ D := by omega
  have hN_cap1_le : N_cap1 ≤ D := by omega
  have hN_cap2_le : N_cap2 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD1)
  have hd_half : (1 / 2 : ℝ) * (D : ℝ) ^ cal.ν ≤ (cal.d D : ℝ) := hD_d D hD_d_le
  have hDθ_le : (D : ℝ) ^ cal.θ₀ ≤ (cal.ζ / 2) * (cal.d D : ℝ) := by
    have h4 : 4 / cal.ζ ≤ (D : ℝ) ^ (cal.ν - cal.θ₀) := hD_θ D hD_θ_le
    have hmul := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hDpos.le cal.θ₀)
    rw [← Real.rpow_add hDpos, sub_add_cancel] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ cal.ζ / 4)
    have hsimp : (cal.ζ / 4) * (4 / cal.ζ * (D : ℝ) ^ cal.θ₀) = (D : ℝ) ^ cal.θ₀ := by
      field_simp [hζ_pos.ne']
    rw [hsimp] at hmul2
    nlinarith
  obtain ⟨_, haug_C2, _, _⟩ := haug D Q hD_aug_le H hHyp
  let confs := augConflicts H cal.hp D
  let μ := sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge
  let μ_v : ℝ := (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)
  let W_v : Finset Res := (H.assignsAt v).biUnion H.res
  let E_up : Set (Assign → Bool) :=
    {s | μ_v + cal.ζ * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) v : ℝ)}
  let E_lo : Set (Assign → Bool) :=
    {s | (resDegIn H (sampleFinset s) v : ℝ) < μ_v - (cal.ζ / 2) * (cal.d D : ℝ)}
  let E_cyc : Set (Assign → Bool) :=
    {s | Nat.floor ((D : ℝ) ^ cal.θ₀) ≤ (badAtRes H cal D s v).card}
  let E_cap1 : Set (Assign → Bool) :=
    ⋃ w ∈ W_v, {s | (1 + cal.ζ) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)}
  let E_cap2 : Set (Assign → Bool) :=
    ⋃ x ∈ H.assignsAt v, ⋃ j ∈ Finset.Icc 2 cal.hp.ℓ,
      {s | x ∈ stage1Prune H confs cal.T (sampleFinset s) ∧
        4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1) <
          (confDegIn confs (stage1Prune H confs cal.T (sampleFinset s)) j x : ℝ)}
  -- Containment of the bad degree event in the union of the five rare events
  have hcover :
      {s : Assign → Bool | cal.ζ * (cal.d D : ℝ) <
        |(resDegIn H (prunedSet H cal D s) v : ℝ) - μ_v|} ⊆
      E_up ∪ (E_lo ∪ (E_cyc ∪ (E_cap1 ∪ E_cap2))) := by
    intro s hs
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_up, hnot_lo, hnot_cyc, hnot_cap1, hnot_cap2⟩
    have hnot_up' : (resDegIn H (sampleFinset s) v : ℝ) ≤ μ_v + cal.ζ * (cal.d D : ℝ) :=
      not_lt.1 hnot_up
    have hnot_lo' : μ_v - (cal.ζ / 2) * (cal.d D : ℝ) ≤ (resDegIn H (sampleFinset s) v : ℝ) :=
      not_lt.1 hnot_lo
    have hnot_cyc' : (badAtRes H cal D s v).card < Nat.floor ((D : ℝ) ^ cal.θ₀) :=
      not_le.1 hnot_cyc
    have hsub_star : prunedSet H cal D s ⊆ sampleFinset s := prunedSet_subset H cal D s
    have hup_star : (resDegIn H (prunedSet H cal D s) v : ℝ) ≤ μ_v + cal.ζ * (cal.d D : ℝ) :=
      (Nat.cast_le.2 (resDegIn_mono H hsub_star v)).trans hnot_up'
    -- Stage 2 removes no assignment incident to `v`
    let S₁ := stage1Prune H confs cal.T (sampleFinset s)
    have hS1_eq_star : resDegIn H (prunedSet H cal D s) v = resDegIn H S₁ v := by
      unfold resDegIn
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hx, hvx⟩
        exact ⟨stage2Prune_subset H confs cal D S₁ hx, hvx⟩
      · intro ⟨hxS₁, hvx⟩
        refine ⟨?_, hvx⟩
        change x ∈ stage2Prune H confs cal D S₁
        rw [stage2Prune, Finset.mem_filter]
        refine ⟨hxS₁, fun hmark => ?_⟩
        have hx_at : x ∈ H.assignsAt v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvx⟩
        rcases hmark with ⟨w, hwx, hwgt⟩ | ⟨j, hj, hjgt⟩
        · apply hnot_cap1
          refine Set.mem_biUnion (Finset.mem_biUnion.2 ⟨x, hx_at, hwx⟩) ?_
          have hmono : (resDegIn H S₁ w : ℝ) ≤ (resDegIn H (sampleFinset s) w : ℝ) :=
            Nat.cast_le.2 (resDegIn_mono H (stage1Prune_subset H confs cal.T (sampleFinset s)) w)
          exact lt_of_lt_of_le hwgt hmono
        · apply hnot_cap2
          exact Set.mem_biUnion hx_at (Set.mem_biUnion hj ⟨hxS₁, hjgt⟩)
    -- Stage 1 removes only members of `badAtRes H cal D s v`
    have hS0_le : resDegIn H (sampleFinset s) v ≤
        resDegIn H S₁ v + (badAtRes H cal D s v).card := by
      have hsub_u : (sampleFinset s).filter (fun x => v ∈ H.res x) ⊆
          S₁.filter (fun x => v ∈ H.res x) ∪ badAtRes H cal D s v := by
        intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxs, hvx⟩
        by_cases hon : OnShortIncCycle H confs (sampleFinset s) cal.T x
        · exact Finset.mem_union_right _
            ((mem_badAtRes_iff H cal D s v x).2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hvx⟩, hxs, hon⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxs, hon⟩, hvx⟩)
      exact (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hbad_lt : ((badAtRes H cal D s v).card : ℝ) < (cal.ζ / 2) * (cal.d D : ℝ) := by
      have h1 : ((badAtRes H cal D s v).card : ℝ) < (Nat.floor ((D : ℝ) ^ cal.θ₀) : ℝ) := by
        exact_mod_cast hnot_cyc'
      have h2 : (Nat.floor ((D : ℝ) ^ cal.θ₀) : ℝ) ≤ (D : ℝ) ^ cal.θ₀ :=
        Nat.floor_le (Real.rpow_nonneg hDpos.le _)
      exact lt_of_lt_of_le h1 (h2.trans hDθ_le)
    have hS0_leR : (resDegIn H (sampleFinset s) v : ℝ) ≤
        (resDegIn H (prunedSet H cal D s) v : ℝ) + ((badAtRes H cal D s v).card : ℝ) := by
      rw [hS1_eq_star]
      exact_mod_cast hS0_le
    have hlo_star : μ_v - cal.ζ * (cal.d D : ℝ) ≤ (resDegIn H (prunedSet H cal D s) v : ℝ) := by
      linarith
    have habs : |(resDegIn H (prunedSet H cal D s) v : ℝ) - μ_v| ≤ cal.ζ * (cal.d D : ℝ) :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    exact (not_lt.2 habs) hs
  -- Bound each of the five pieces by `(1 / 5) * exp(- D ^ κ₁)`
  have hP_up : μ.probOf E_up ≤ (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := probOf_initial_upper_le hD1 hHyp v
    have h2 : Real.exp (- (cal.ζ ^ 2 / 3) * (cal.d D : ℝ)) ≤
        Real.exp (- (cal.ζ ^ 2 / 6) * (D : ℝ) ^ cal.ν) := by
      refine Real.exp_le_exp.2 ?_
      have hsq : 0 ≤ cal.ζ ^ 2 := sq_nonneg cal.ζ
      nlinarith
    have h3 := hN_up D hN_up_le
    simp only [zero_mul, add_zero, one_mul] at h3
    exact (h1.trans h2).trans h3
  have hP_lo : μ.probOf E_lo ≤ (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := probOf_initial_lower_le hD1 hHyp v
    have h2 : Real.exp (- (cal.ζ ^ 2 / 8) * (cal.d D : ℝ)) ≤
        Real.exp (- (cal.ζ ^ 2 / 16) * (D : ℝ) ^ cal.ν) := by
      refine Real.exp_le_exp.2 ?_
      have hsq : 0 ≤ cal.ζ ^ 2 := sq_nonneg cal.ζ
      nlinarith
    have h3 := hN_lo D hN_lo_le
    simp only [zero_mul, add_zero, one_mul] at h3
    exact (h1.trans h2).trans h3
  have hP_cyc : μ.probOf E_cyc ≤ (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := hshort D Q hD_short_le H hHyp v
    have h3 := hN_cyc D hN_cyc_le
    simp only [zero_mul, add_zero, one_mul, neg_mul] at h3
    exact h1.trans h3
  have hP_cap1 : μ.probOf E_cap1 ≤ (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have hW_card : (W_v.card : ℝ) ≤ (cal.hp.s : ℝ) * cal.hp.C₀ * (D : ℝ) := by
      have h1 : W_v.card ≤ ∑ x ∈ H.assignsAt v, (H.res x).card := Finset.card_biUnion_le
      have h2 : ∑ x ∈ H.assignsAt v, (H.res x).card ≤ ∑ _x ∈ H.assignsAt v, cal.hp.s :=
        Finset.sum_le_sum fun x _ => (hHyp.H1_size x).2
      rw [Finset.sum_const, smul_eq_mul] at h2
      have h3 : (H.assignsAt v).card * cal.hp.s ≤ Q * cal.hp.s :=
        Nat.mul_le_mul_right _ (card_assignsAt_le_Q hHyp v)
      have h4 : (W_v.card : ℝ) ≤ (Q : ℝ) * (cal.hp.s : ℝ) := by
        exact_mod_cast (h1.trans (h2.trans h3))
      have hQle : (Q : ℝ) ≤ cal.hp.C₀ * (D : ℝ) := hHyp.H1_Q_le
      nlinarith [Nat.cast_nonneg (α := ℝ) cal.hp.s]
    have hexp_le : Real.exp (- cal.ζ ^ 2 * (cal.d D : ℝ) / 3) ≤
        Real.exp (- (cal.ζ ^ 2 / 6) * (D : ℝ) ^ cal.ν) := by
      refine Real.exp_le_exp.2 ?_
      have hsq : 0 ≤ cal.ζ ^ 2 := sq_nonneg cal.ζ
      nlinarith
    have hsum : μ.probOf E_cap1 ≤
        (1 + ((cal.hp.s : ℝ) * cal.hp.C₀) * (D : ℝ)) *
          Real.exp (- (cal.ζ ^ 2 / 6) * (D : ℝ) ^ cal.ν) := by
      calc
        μ.probOf E_cap1
            ≤ ∑ w ∈ W_v, μ.probOf
                {s | (1 + cal.ζ) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} :=
              μ.probOf_biUnion_le W_v _
        _ ≤ ∑ _w ∈ W_v, Real.exp (- cal.ζ ^ 2 * (cal.d D : ℝ) / 3) :=
              Finset.sum_le_sum fun w _ => probOf_res_cap_single_le hD1 hHyp w
        _ = (W_v.card : ℝ) * Real.exp (- cal.ζ ^ 2 * (cal.d D : ℝ) / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 + ((cal.hp.s : ℝ) * cal.hp.C₀) * (D : ℝ)) *
              Real.exp (- (cal.ζ ^ 2 / 6) * (D : ℝ) ^ cal.ν) :=
              mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
    exact hsum.trans (hN_cap1 D hN_cap1_le)
  have hP_cap2 : μ.probOf E_cap2 ≤ (1 / 5 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have hQ_le : ((H.assignsAt v).card : ℝ) ≤ cal.hp.C₀ * (D : ℝ) :=
      (Nat.cast_le.2 (card_assignsAt_le_Q hHyp v)).trans hHyp.H1_Q_le
    have hIcc_le : ((Finset.Icc 2 cal.hp.ℓ).card : ℝ) ≤ (cal.hp.ℓ : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : cal.hp.ℓ + 1 - 2 ≤ cal.hp.ℓ)
    have hexp_le : Real.exp (- 2 * (cal.d D : ℝ)) ≤
        Real.exp (- 1 * (D : ℝ) ^ cal.ν) := by
      refine Real.exp_le_exp.2 ?_
      linarith
    have hsum : μ.probOf E_cap2 ≤
        (1 + ((cal.hp.ℓ : ℝ) * cal.hp.C₀) * (D : ℝ)) *
          Real.exp (- 1 * (D : ℝ) ^ cal.ν) := by
      have hinner : ∀ x ∈ H.assignsAt v,
          μ.probOf (⋃ j ∈ Finset.Icc 2 cal.hp.ℓ,
            {s | x ∈ stage1Prune H confs cal.T (sampleFinset s) ∧
              4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1) <
                (confDegIn confs (stage1Prune H confs cal.T (sampleFinset s)) j x : ℝ)}) ≤
            (cal.hp.ℓ : ℝ) * Real.exp (- 2 * (cal.d D : ℝ)) := fun x _ => by
        calc
          μ.probOf (⋃ j ∈ Finset.Icc 2 cal.hp.ℓ, _)
              ≤ ∑ j ∈ Finset.Icc 2 cal.hp.ℓ, μ.probOf _ := μ.probOf_biUnion_le _ _
          _ ≤ ∑ _j ∈ Finset.Icc 2 cal.hp.ℓ, Real.exp (- 2 * (cal.d D : ℝ)) :=
                Finset.sum_le_sum fun j hj => probOf_conf_cap_single_le hD1 hHyp haug_C2 x hj
          _ = ((Finset.Icc 2 cal.hp.ℓ).card : ℝ) * Real.exp (- 2 * (cal.d D : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (cal.hp.ℓ : ℝ) * Real.exp (- 2 * (cal.d D : ℝ)) :=
                mul_le_mul_of_nonneg_right hIcc_le (Real.exp_pos _).le
      calc
        μ.probOf E_cap2
            ≤ ∑ x ∈ H.assignsAt v, μ.probOf (⋃ j ∈ Finset.Icc 2 cal.hp.ℓ, _) :=
              μ.probOf_biUnion_le (H.assignsAt v) _
        _ ≤ ∑ _x ∈ H.assignsAt v, ((cal.hp.ℓ : ℝ) * Real.exp (- 2 * (cal.d D : ℝ))) :=
              Finset.sum_le_sum hinner
        _ = ((H.assignsAt v).card : ℝ) * ((cal.hp.ℓ : ℝ) * Real.exp (- 2 * (cal.d D : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((H.assignsAt v).card : ℝ) * (cal.hp.ℓ : ℝ)) * Real.exp (- 2 * (cal.d D : ℝ)) := by
              ring
        _ ≤ (1 + ((cal.hp.ℓ : ℝ) * cal.hp.C₀) * (D : ℝ)) *
              Real.exp (- 1 * (D : ℝ) ^ cal.ν) := by
              have hcard_prod : ((H.assignsAt v).card : ℝ) * (cal.hp.ℓ : ℝ) ≤
                  1 + ((cal.hp.ℓ : ℝ) * cal.hp.C₀) * (D : ℝ) := by
                have := mul_le_mul_of_nonneg_right hQ_le (Nat.cast_nonneg (α := ℝ) cal.hp.ℓ)
                linarith
              exact mul_le_mul hcard_prod hexp_le (Real.exp_pos _).le (by positivity)
    exact hsum.trans (hN_cap2 D hN_cap2_le)
  -- Assemble the 5-way union bound
  have hcomb : μ.probOf (E_up ∪ (E_lo ∪ (E_cyc ∪ (E_cap1 ∪ E_cap2)))) ≤
      Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := μ.probOf_union_le E_up (E_lo ∪ (E_cyc ∪ (E_cap1 ∪ E_cap2)))
    have h2 := μ.probOf_union_le E_lo (E_cyc ∪ (E_cap1 ∪ E_cap2))
    have h3 := μ.probOf_union_le E_cyc (E_cap1 ∪ E_cap2)
    have h4 := μ.probOf_union_le E_cap1 E_cap2
    linarith
  exact (μ.probOf_mono hcover).trans hcomb

end DegreeTailTheorem

end CFJM.Pruning
