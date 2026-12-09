import CFJM.Contracts

/-!
# Shared Conditioning & Girth-Conflict Machinery for Theorem 5(a)

Provides two reusable engines shared by BOTH the Complete and Partite design models:
1. `exists_conditioned_design_law`: given `Theorem1MetaStmt.{0, 0}`, fixed `hp : HostParams`,
   and `γ, η > 0`, produces uniform `ξ, θ > 0` and thresholds `D_min, N_min` such that any
   regular uniform host `H` with `D_min ≤ D` and `N_min ≤ |Res|` has a conditioned law
   `μ : FinDist (Finset Assign)` supported on conflict-free matchings of size
   `≥ (1 - γ) |Res| / hp.s` and satisfying the mixed moment bound `(1.5)`.
2. `PointDesign`: generic point-set conflict family (`minGirthConflicts`), equivalence with
   `HasGirthGt`, absence of size-2 conflicts (`pairNbrs = ∅`), and the uniform pin-degree
   upper bound for both 1-pin `(C2)` and multi-pin `(C3)`.
-/

namespace CFJM.DesignsAndBarriers

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools

/-! ## Section 1: Conditional Distribution & Density Conditioning via Theorem 1 -/

section Conditioning

private lemma half_pow_le_inv_succ : ∀ b : ℕ, ((1 / 2 : ℝ)) ^ b ≤ 1 / ((b + 1 : ℕ) : ℝ)
  | 0 => by norm_num
  | b + 1 => by
    have ih := half_pow_le_inv_succ b
    have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hb2 : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := by positivity
    calc
      ((1 / 2 : ℝ)) ^ (b + 1) = (1 / 2 : ℝ) * ((1 / 2 : ℝ)) ^ b := by rw [pow_succ']
      _ ≤ (1 / 2 : ℝ) * (1 / ((b + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ 1 / ((b + 2 : ℕ) : ℝ) := by
          rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) hb2]
          push_cast
          linarith

/-- Condition a finite distribution `ν` on an event `Good` of positive probability. -/
private noncomputable def condDist {Ω : Type*} [Fintype Ω] (ν : FinDist Ω)
    (Good : Set Ω) (hpos : 0 < ν.probOf Good) : FinDist Ω where
  prob x := by
    classical
    exact if x ∈ Good then ν.prob x / ν.probOf Good else 0
  nonneg x := by
    classical
    split_ifs
    · exact div_nonneg (ν.nonneg x) hpos.le
    · exact le_rfl
  sum_eq_one := by
    classical
    calc
      ∑ x : Ω, (if x ∈ Good then ν.prob x / ν.probOf Good else 0)
        = ∑ x : Ω, (if x ∈ Good then ν.prob x else 0) / ν.probOf Good := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
      _ = (∑ x : Ω, if x ∈ Good then ν.prob x else 0) / ν.probOf Good :=
          (Finset.sum_div _ _ _).symm
      _ = ν.probOf Good / ν.probOf Good := rfl
      _ = 1 := div_self hpos.ne'

private lemma condDist_mem_of_prob_pos {Ω : Type*} [Fintype Ω] {ν : FinDist Ω}
    {Good : Set Ω} (hpos : 0 < ν.probOf Good) {x : Ω}
    (hx : 0 < (condDist ν Good hpos).prob x) : x ∈ Good := by
  classical
  by_contra hnot
  have h0 : (condDist ν Good hpos).prob x = 0 := by simp [condDist, hnot]
  linarith

private lemma condDist_probOf_eq {Ω : Type*} [Fintype Ω] (ν : FinDist Ω)
    (Good : Set Ω) (hpos : 0 < ν.probOf Good) (E : Set Ω) :
    (condDist ν Good hpos).probOf E = ν.probOf (E ∩ Good) / ν.probOf Good := by
  classical
  unfold FinDist.probOf condDist
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hE : x ∈ E <;> by_cases hG : x ∈ Good <;> simp [hE, hG, FinDist.probOf]

private lemma condDist_probOf_le {Ω : Type*} [Fintype Ω] (ν : FinDist Ω)
    (Good : Set Ω) (hpos : 0 < ν.probOf Good) (E : Set Ω) :
    (condDist ν Good hpos).probOf E ≤ ν.probOf E / ν.probOf Good := by
  rw [condDist_probOf_eq]
  exact div_le_div_of_nonneg_right (ν.probOf_mono Set.inter_subset_left) hpos.le

private lemma matching_card_ge_of_vac_le {Res Assign : Type}
    [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) {s : ℕ} (hs : 1 ≤ s)
    (hsize : ∀ x : Assign, (H.res x).card = s)
    {S : Finset Assign} (hM : H.IsMatching S)
    {γ : ℝ} (hvac : ((H.vac S).card : ℝ) ≤ γ * (Fintype.card Res : ℝ)) :
    (1 - γ) * (Fintype.card Res : ℝ) / (s : ℝ) ≤ (S.card : ℝ) := by
  have hcov : S.biUnion H.res = (Finset.univ : Finset Res) \ H.vac S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
      MatchingHostSpec.vac, Finset.mem_filter, not_forall, Classical.not_not]
    exact ⟨fun ⟨a, ha, hv⟩ => ⟨a, ha, hv⟩, fun ⟨a, ha, hv⟩ => ⟨a, ha, hv⟩⟩
  have hdisj : (S : Set Assign).PairwiseDisjoint H.res := fun x hx y hy hxy =>
    hM x hx y hy hxy
  have hcard_biUnion : (S.biUnion H.res).card = S.card * s := by
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ x ∈ S, (H.res x).card = ∑ _x ∈ S, s := Finset.sum_congr rfl fun x _ => hsize x
      _ = S.card * s := by rw [Finset.sum_const, smul_eq_mul]
  have hsub : H.vac S ⊆ (Finset.univ : Finset Res) := Finset.subset_univ _
  have hcard_sdiff : ((Finset.univ : Finset Res) \ H.vac S).card =
      Fintype.card Res - (H.vac S).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
  have hsum_nat : S.card * s + (H.vac S).card = Fintype.card Res := by
    have hle : (H.vac S).card ≤ Fintype.card Res := by
      simpa using Finset.card_le_card hsub
    rw [← hcard_biUnion, hcov, hcard_sdiff]
    omega
  have hsum_real : (S.card : ℝ) * (s : ℝ) + ((H.vac S).card : ℝ) = (Fintype.card Res : ℝ) := by
    exact_mod_cast hsum_nat
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [div_le_iff₀ hs_pos]
  linarith

/-- Shared Theorem-1 density-conditioning engine for regular uniform design hosts. -/
theorem exists_conditioned_design_law
    (hmeta : Theorem1MetaStmt.{0, 0}) (hp : HostParams)
    (γ η : ℝ) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ (ξ θ : ℝ), 0 < ξ ∧ 0 < θ ∧
      ∃ (D_min N_min : ℕ), 1 ≤ D_min ∧ 1 ≤ N_min ∧
        ∀ (D : ℕ) {Res Assign : Type}
          [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign),
          D_min ≤ D →
          N_min ≤ Fintype.card Res →
          H.SatisfiesHypotheses hp D D →
          (∀ v : Res, H.resDeg v = D) →
          (∀ x : Assign, (H.res x).card = hp.s) →
          ∃ μ : FinDist (Finset Assign),
            (∀ S, 0 < μ.prob S →
              H.IsConflictFree S ∧
              (1 - γ) * (Fintype.card Res : ℝ) / (hp.s : ℝ) ≤ (S.card : ℝ)) ∧
            (∀ (F : Finset Assign) (Hset : Finset Res),
              F.card + Hset.card ≤ Nat.floor ((D : ℝ) ^ θ) →
              μ.probOf {S | F ⊆ S ∧ Hset ⊆ H.vac S} ≤
                ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η ^ Hset.card) := by
  let γ₁ : ℝ := min γ 1
  let η₁ : ℝ := min η 1
  have hγ₁0 : 0 < γ₁ := lt_min hγ zero_lt_one
  have hγ₁1 : γ₁ ≤ 1 := min_le_right _ _
  have hη₁0 : 0 < η₁ := lt_min hη zero_lt_one
  have hη₁1 : η₁ ≤ 1 := min_le_right _ _
  let ξ : ℝ := min γ₁ η₁ / 16
  let ζ : ℝ := ξ / 8
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  have hξ_le : ξ ≤ 1 / 16 := by
    have : min γ₁ η₁ ≤ 1 := le_trans (min_le_left _ _) hγ₁1
    dsimp [ξ]; linarith
  have hξ_lt : ξ < 1 / 8 := by linarith
  have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
  have hζ_le : ζ ≤ ξ / 8 := le_rfl
  obtain ⟨R, rLoc, θ, κ, _hR, hθ, _hκ, D_deg, D_joint, _κ_traj, _D_traj,
    _σ_leg, _κ_leg, _D_leg, _κ_safe, _D_safe, _, _, _, hhosts⟩ :=
    hmeta hp ξ ζ hξ0 hξ_lt hζ0 hζ_le
  let ε₀ : ℝ := ξ / 4
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  let a' : ℝ := (1 - ξ) + ε₀
  let η' : ℝ := ξ + ζ + ε₀
  have ha'_pos : 0 < a' := by dsimp [a', ε₀]; linarith
  have ha'_lt : a' < 1 - ξ / 2 := by dsimp [a', ε₀]; linarith
  have h1ξ2_pos : 0 < 1 - ξ / 2 := by linarith
  have hη'_pos : 0 < η' := by dsimp [η', ζ, ε₀]; positivity
  have hη'_le_min : η' ≤ (11 / 128 : ℝ) * min γ₁ η₁ := by
    dsimp [η', ζ, ε₀, ξ]; linarith
  have hη'_lt_η₁ : η' < η₁ := by
    have h1 : min γ₁ η₁ ≤ η₁ := min_le_right _ _
    nlinarith
  have h2η'_le_half : 2 * η' / γ₁ ≤ 1 / 2 := by
    have h1 : min γ₁ η₁ ≤ γ₁ := min_le_left _ _
    rw [div_le_iff₀ hγ₁0]
    nlinarith
  let c_slack : ℝ := max (a' / (1 - ξ / 2)) (η' / η₁)
  have hc_pos : 0 < c_slack := lt_of_lt_of_le (div_pos ha'_pos h1ξ2_pos) (le_max_left _ _)
  have hc_lt_one : c_slack < 1 := by
    refine max_lt ?_ ?_
    · exact (div_lt_one h1ξ2_pos).2 ha'_lt
    · exact (div_lt_one hη₁0).2 hη'_lt_η₁
  have h1mc_pos : 0 < 1 - c_slack := sub_pos.2 hc_lt_one
  let b : ℕ := max 1 (Nat.ceil (1 / (1 - c_slack)))
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hhalf_b : ((1 / 2 : ℝ)) ^ b ≤ 1 - c_slack := by
    have h1 := half_pow_le_inv_succ b
    have h2 : 1 / (1 - c_slack) ≤ (b : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    have h3 : 1 / ((b + 1 : ℕ) : ℝ) ≤ 1 - c_slack := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ h1mc_pos] at h2
      push_cast
      nlinarith
    exact h1.trans h3
  let D_b : ℕ := Nat.ceil ((b : ℝ) ^ θ⁻¹) + 1
  let D_min : ℕ := max 1 (max D_deg (max (D_joint ε₀) D_b))
  let N_min : ℕ := max 1 (Nat.ceil (2 * (b : ℝ) / γ₁))
  refine ⟨ξ, θ, hξ0, hθ, D_min, N_min, le_max_left _ _, le_max_left _ _, ?_⟩
  intro D Res Assign _ _ _ _ H hD_min hN_min hHyp hdeg hcard
  have hD_pos_nat : 1 ≤ D := le_trans (le_max_left _ _) hD_min
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_deg : D_deg ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD_min
  have hD_joint : D_joint ε₀ ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hD_min
  have hD_b : D_b ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hD_min
  have hb_le_floor : b ≤ Nat.floor ((D : ℝ) ^ θ) := by
    refine Nat.le_floor ?_
    have h1 : (b : ℝ) ^ θ⁻¹ ≤ (D : ℝ) := by
      have : Nat.ceil ((b : ℝ) ^ θ⁻¹) ≤ D := by dsimp [D_b] at hD_b; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 this)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hb_pos.le θ⁻¹) h1 hθ.le
    rw [Real.rpow_inv_rpow hb_pos.le hθ.ne'] at h2
    exact h2
  have hN_ge : 2 * (b : ℝ) / γ₁ ≤ (Fintype.card Res : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hN_min))
  have hb_le_half_γN : (b : ℝ) ≤ γ₁ * (Fintype.card Res : ℝ) / 2 := by
    rw [div_le_iff₀ hγ₁0] at hN_ge
    linarith
  obtain ⟨Tape, instF, dist, M, goodDeg, _hM0, _hMmono, hMcf, _hMloc, _hGloc, _hGtail,
    hJoint, _hTraj, _hLeg, _hSafe⟩ := hhosts D D H hD_deg hHyp
  let _ := instF
  let μ₀ := prodDist dist
  have hJointR : ∀ (F : Finset Assign) (Hset : Finset Res),
      H.IsMatching F →
      (∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x) →
      F.card + Hset.card ≤ Nat.floor ((D : ℝ) ^ θ) →
      μ₀.probOf {ω | F ⊆ M R ω ∧ Hset ⊆ H.vac (M R ω)} ≤
        (a' / (D : ℝ)) ^ F.card * η' ^ Hset.card := by
    intro F Hset hMF hFH hsz
    have h := (hJoint ε₀ hε₀ hD_joint R le_rfl F Hset hMF hFH hsz).2 rfl
    have hprod : (∏ v ∈ Hset, min (1 : ℝ) (1 - (1 - ξ) * (H.resDeg v : ℝ) / (D : ℝ) + ζ + ε₀)) =
        η' ^ Hset.card := by
      have hterm : ∀ v ∈ Hset,
          min (1 : ℝ) (1 - (1 - ξ) * (H.resDeg v : ℝ) / (D : ℝ) + ζ + ε₀) = η' := by
        intro v _
        rw [hdeg v]
        have hdiv : (1 - ξ) * (D : ℝ) / (D : ℝ) = 1 - ξ := by field_simp [hD_pos.ne']
        rw [hdiv]
        have hval : 1 - (1 - ξ) + ζ + ε₀ = η' := by dsimp [η']; ring
        rw [hval]
        exact min_eq_right (le_trans hη'_lt_η₁.le hη₁1)
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    simpa [μ₀, a', hprod] using h
  -- Falling-factorial tail for total vacancies `|H.vac (M R ω)| ≥ γ₁ * N`
  have hvac_tail : μ₀.probOf {ω | γ₁ * (Fintype.card Res : ℝ) ≤ ((H.vac (M R ω)).card : ℝ)} ≤
      1 - c_slack := by
    let Ev : Res → (∀ x, Tape x) → Prop := fun v ω => v ∈ H.vac (M R ω)
    have hlt_b : (b : ℝ) < γ₁ * (Fintype.card Res : ℝ) := by linarith
    have htail := falling_factorial_card_filter_tail μ₀ (Finset.univ : Finset Res) Ev b
      hη'_pos.le hlt_b (fun f => by
        let Hset : Finset Res := Finset.univ.image (fun j : Fin b => (f j).1)
        have hHcard : Hset.card = b := by
          dsimp [Hset]
          rw [Finset.card_image_of_injective _ (fun i j hij => f.injective (Subtype.ext hij)),
            Finset.card_univ, Fintype.card_fin]
        have hev : {ω | ∀ j : Fin b, Ev (f j).1 ω} = {ω | (∅ : Finset Assign) ⊆ M R ω ∧ Hset ⊆ H.vac (M R ω)} := by
          ext ω
          simp [Ev, Hset, Finset.image_subset_iff]
        rw [hev]
        have hm := hJointR ∅ Hset (by intro x hx; exact (Finset.notMem_empty x hx).elim)
          (by intro x hx; exact (Finset.notMem_empty x hx).elim) (by simpa [hHcard] using hb_le_floor)
        simpa [hHcard] using hm)
    have hcount : ∀ ω, countPred (Finset.univ : Finset Res) Ev ω = (H.vac (M R ω)).card := by
      intro ω
      unfold countPred
      congr 1
      ext v
      simp [Ev]
    simp_rw [hcount] at htail
    have hbase : ((Finset.univ : Finset Res).card : ℝ) * η' / (γ₁ * (Fintype.card Res : ℝ) - (b : ℝ)) ≤
        1 / 2 := by
      rw [Finset.card_univ]
      have hden_pos : 0 < γ₁ * (Fintype.card Res : ℝ) - (b : ℝ) := by linarith
      have hden_ge : γ₁ * (Fintype.card Res : ℝ) / 2 ≤ γ₁ * (Fintype.card Res : ℝ) - (b : ℝ) := by
        linarith
      calc
        (Fintype.card Res : ℝ) * η' / (γ₁ * (Fintype.card Res : ℝ) - (b : ℝ))
          ≤ (Fintype.card Res : ℝ) * η' / (γ₁ * (Fintype.card Res : ℝ) / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hη'_pos.le)
              (by linarith) hden_ge
        _ = 2 * η' / γ₁ := by
            have hN_pos : (0 : ℝ) < (Fintype.card Res : ℝ) := by
              have : 1 ≤ Fintype.card Res := le_trans (le_max_left _ _) hN_min
              exact_mod_cast (show 0 < Fintype.card Res by omega)
            field_simp [hN_pos.ne', hγ₁0.ne']
        _ ≤ 1 / 2 := h2η'_le_half
    have hbase_nn : 0 ≤ ((Finset.univ : Finset Res).card : ℝ) * η' /
        (γ₁ * (Fintype.card Res : ℝ) - (b : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hη'_pos.le) (by linarith)
    exact htail.trans ((pow_le_pow_left₀ hbase_nn hbase b).trans hhalf_b)
  -- Push forward to `Finset Assign` and condition on `Good`
  let ν : FinDist (Finset Assign) := μ₀.map (M R)
  let Good : Set (Finset Assign) :=
    {S | H.IsConflictFree S ∧ ((H.vac S).card : ℝ) ≤ γ₁ * (Fintype.card Res : ℝ)}
  have hGood_ge : c_slack ≤ ν.probOf Good := by
    have hmap : ν.probOf Good = μ₀.probOf (M R ⁻¹' Good) := FinDist.map_probOf μ₀ (M R) Good
    rw [hmap]
    have hcompl_sub : (M R ⁻¹' Good)ᶜ ⊆
        {ω | γ₁ * (Fintype.card Res : ℝ) ≤ ((H.vac (M R ω)).card : ℝ)} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_preimage, Good, Set.mem_ofPred_eq, not_and_or,
        not_le] at hω
      rcases hω with hnotcf | hgt
      · exact False.elim (hnotcf (hMcf R ω le_rfl))
      · exact le_of_lt hgt
    have hcompl_le : μ₀.probOf (M R ⁻¹' Good)ᶜ ≤ 1 - c_slack :=
      (μ₀.probOf_mono hcompl_sub).trans hvac_tail
    linarith [μ₀.probOf_add_compl (M R ⁻¹' Good)]
  have hGood_pos : 0 < ν.probOf Good := lt_of_lt_of_le hc_pos hGood_ge
  let μ : FinDist (Finset Assign) := condDist ν Good hGood_pos
  refine ⟨μ, ?_, ?_⟩
  · intro S hS
    have hmem : S ∈ Good := condDist_mem_of_prob_pos hGood_pos hS
    refine ⟨hmem.1, ?_⟩
    have hγ_card := matching_card_ge_of_vac_le H hp.hs hcard hmem.1.1 hmem.2
    have hmono : (1 - γ) * (Fintype.card Res : ℝ) / (hp.s : ℝ) ≤
        (1 - γ₁) * (Fintype.card Res : ℝ) / (hp.s : ℝ) := by
      have hle : 1 - γ ≤ 1 - γ₁ := by have : γ₁ ≤ γ := min_le_left _ _; linarith
      have hs_pos : (0 : ℝ) < (hp.s : ℝ) := by exact_mod_cast (show 0 < hp.s by have := hp.hs; omega)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hs_pos.le
    exact hmono.trans hγ_card
  · intro F Hset hsz
    by_cases hempty : F.card + Hset.card = 0
    · have hF0 : F.card = 0 := by omega
      have hH0 : Hset.card = 0 := by omega
      rw [hF0, hH0, pow_zero, pow_zero, mul_one]
      exact μ.probOf_le_one _
    · by_cases hcompat : H.IsMatching F ∧ ∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x
      · have hle_cond := condDist_probOf_le ν Good hGood_pos {S | F ⊆ S ∧ Hset ⊆ H.vac S}
        have hmap_ev : ν.probOf {S | F ⊆ S ∧ Hset ⊆ H.vac S} =
            μ₀.probOf {ω | F ⊆ M R ω ∧ Hset ⊆ H.vac (M R ω)} :=
          FinDist.map_probOf μ₀ (M R) {S | F ⊆ S ∧ Hset ⊆ H.vac S}
        have hjoint_fh := hJointR F Hset hcompat.1 hcompat.2 hsz
        have hfactor : (a' / (D : ℝ)) ^ F.card * η' ^ Hset.card ≤
            c_slack * (((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card) := by
          have ha_ratio : a' / (D : ℝ) = (a' / (1 - ξ / 2)) * ((1 - ξ / 2) / (D : ℝ)) := by
            rw [div_mul_div_comm, mul_comm a', mul_div_mul_left _ _ h1ξ2_pos.ne']
          have hη_ratio : η' = (η' / η₁) * η₁ := by field_simp [hη₁0.ne']
          rw [ha_ratio, mul_pow]
          conv_lhs => rw [hη_ratio, mul_pow]
          have hpow_le : (a' / (1 - ξ / 2)) ^ F.card * (η' / η₁) ^ Hset.card ≤ c_slack := by
            have h1 : (a' / (1 - ξ / 2)) ^ F.card ≤ c_slack ^ F.card :=
              pow_le_pow_left₀ (div_nonneg ha'_pos.le h1ξ2_pos.le) (le_max_left _ _) _
            have h2 : (η' / η₁) ^ Hset.card ≤ c_slack ^ Hset.card :=
              pow_le_pow_left₀ (div_nonneg hη'_pos.le hη₁0.le) (le_max_right _ _) _
            have h3 : (a' / (1 - ξ / 2)) ^ F.card * (η' / η₁) ^ Hset.card ≤
                c_slack ^ (F.card + Hset.card) := by
              rw [pow_add]
              exact mul_le_mul h1 h2 (pow_nonneg (div_nonneg hη'_pos.le hη₁0.le) _)
                (pow_nonneg hc_pos.le _)
            have h4 : c_slack ^ (F.card + Hset.card) ≤ c_slack ^ 1 :=
              pow_le_pow_of_le_one hc_pos.le hc_lt_one.le (by omega)
            simpa using h3.trans h4
          have hrhs_nn : 0 ≤ ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card := by positivity
          calc
            (a' / (1 - ξ / 2)) ^ F.card * ((1 - ξ / 2) / (D : ℝ)) ^ F.card *
                ((η' / η₁) ^ Hset.card * η₁ ^ Hset.card)
              = ((a' / (1 - ξ / 2)) ^ F.card * (η' / η₁) ^ Hset.card) *
                  (((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card) := by ring
            _ ≤ c_slack * (((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card) :=
                mul_le_mul_of_nonneg_right hpow_le hrhs_nn
        have hη_mono : η₁ ^ Hset.card ≤ η ^ Hset.card :=
          pow_le_pow_left₀ hη₁0.le (min_le_left _ _) _
        calc
          μ.probOf {S | F ⊆ S ∧ Hset ⊆ H.vac S}
            ≤ ν.probOf {S | F ⊆ S ∧ Hset ⊆ H.vac S} / ν.probOf Good := hle_cond
          _ = μ₀.probOf {ω | F ⊆ M R ω ∧ Hset ⊆ H.vac (M R ω)} / ν.probOf Good := by rw [hmap_ev]
          _ ≤ ((a' / (D : ℝ)) ^ F.card * η' ^ Hset.card) / ν.probOf Good :=
              div_le_div_of_nonneg_right hjoint_fh hGood_pos.le
          _ ≤ (c_slack * (((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card)) / ν.probOf Good :=
              div_le_div_of_nonneg_right hfactor hGood_pos.le
          _ ≤ (c_slack * (((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card)) / c_slack :=
              div_le_div_of_nonneg_left (by positivity) hc_pos hGood_ge
          _ = ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η₁ ^ Hset.card := by
              field_simp [hc_pos.ne']
          _ ≤ ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η ^ Hset.card :=
              mul_le_mul_of_nonneg_left hη_mono (by positivity)
      · -- Incompatible `(F, Hset)` has probability 0 under `μ`
        have hzero : μ.probOf {S | F ⊆ S ∧ Hset ⊆ H.vac S} = 0 := by
          classical
          unfold FinDist.probOf
          refine Finset.sum_eq_zero fun S _ => ?_
          split_ifs with hS
          · by_contra hne
            have hpos_S : 0 < μ.prob S := lt_of_le_of_ne (μ.nonneg S) (Ne.symm hne)
            have hG : S ∈ Good := condDist_mem_of_prob_pos hGood_pos hpos_S
            apply hcompat
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              exact hG.1.1 x (hS.1 hx) y (hS.1 hy) hxy
            · intro x hx v hv
              have hv_vac : v ∈ H.vac S := hS.2 hv
              exact (Finset.mem_filter.1 hv_vac).2 x (hS.1 hx)
          · rfl
        rw [hzero]
        positivity

end Conditioning

/-! ## Section 2: Shared Point-Set Girth Conflicts & Pin-Degree Bounds -/

section PointDesign

variable {Pt Block : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Block] [DecidableEq Block]

/-- Packing condition on a family `T` of `q`-blocks: pairwise intersections have size `< r`. -/
def IsPtsPacking (pts : Block → Finset Pt) (r : ℕ) (T : Finset Block) : Prop :=
  ∀ B₁ ∈ T, ∀ B₂ ∈ T, B₁ ≠ B₂ → (pts B₁ ∩ pts B₂).card < r

/-- Girth `> g` condition for a family `S` of `q`-blocks. -/
def HasPtsGirthGt (pts : Block → Finset Pt) (q r g : ℕ) (S : Finset Block) : Prop :=
  ∀ T : Finset Block, T ⊆ S → 2 ≤ T.card → T.card ≤ g →
    T.card * (q - r) + r < (T.biUnion pts).card

/-- A compatible bad configuration of size `2 ≤ |T| ≤ g` violating girth `> g`. -/
def IsBadGirthConfig (pts : Block → Finset Pt) (q r g : ℕ) (T : Finset Block) : Prop :=
  IsPtsPacking pts r T ∧ 2 ≤ T.card ∧ T.card ≤ g ∧
    (T.biUnion pts).card ≤ T.card * (q - r) + r

/-- Inclusion-minimal bad girth configurations (`conflicts` of the design host). -/
noncomputable def minGirthConflicts (pts : Block → Finset Pt) (q r g : ℕ) :
    Finset (Finset Block) := by
  classical
  exact Finset.univ.filter fun T =>
    IsBadGirthConfig pts q r g T ∧ ∀ T' : Finset Block, T' ⊂ T → ¬ IsBadGirthConfig pts q r g T'

omit [Fintype Pt] in
lemma minGirthConflicts_minimal (pts : Block → Finset Pt) (q r g : ℕ)
    {C₁ C₂ : Finset Block}
    (hC₁ : C₁ ∈ minGirthConflicts pts q r g) (hC₂ : C₂ ∈ minGirthConflicts pts q r g)
    (hsub : C₁ ⊆ C₂) : C₁ = C₂ := by
  classical
  by_contra hne
  have hss : C₁ ⊂ C₂ := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
  exact (Finset.mem_filter.1 hC₂).2.2 C₁ hss (Finset.mem_filter.1 hC₁).2.1

omit [Fintype Pt] in
lemma minGirthConflicts_no_two (pts : Block → Finset Pt) {q r g : ℕ} (hrq : r < q)
    (hunif : ∀ B : Block, (pts B).card = q)
    {C : Finset Block} (hC : C ∈ minGirthConflicts pts q r g) : C.card ≠ 2 := by
  classical
  intro h2
  have hbad := (Finset.mem_filter.1 hC).2.1
  rcases Finset.card_eq_two.1 h2 with ⟨B₁, B₂, hne, rfl⟩
  have hinter : (pts B₁ ∩ pts B₂).card < r :=
    hbad.1 B₁ (Finset.mem_insert_self _ _) B₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
  have hunion : (({B₁, B₂} : Finset Block).biUnion pts).card = (pts B₁ ∪ pts B₂).card := by
    simp
  have hadd := Finset.card_union_add_card_inter (pts B₁) (pts B₂)
  rw [hunif B₁, hunif B₂] at hadd
  have hspan := hbad.2.2.2
  rw [hunion, Finset.card_pair hne] at hspan
  omega

omit [Fintype Pt] in
lemma avoid_minGirthConflicts_iff (pts : Block → Finset Pt) (q r g : ℕ)
    {S : Finset Block} (hpack : IsPtsPacking pts r S) :
    (∀ C ∈ minGirthConflicts pts q r g, ¬ C ⊆ S) ↔ HasPtsGirthGt pts q r g S := by
  classical
  constructor
  · intro havoid T hTS hT2 hTg
    by_contra hle
    push Not at hle
    have hTbad : IsBadGirthConfig pts q r g T :=
      ⟨fun B₁ h1 B₂ h2 hne => hpack B₁ (hTS h1) B₂ (hTS h2) hne, hT2, hTg, hle⟩
    let badSubs : Finset (Finset Block) := T.powerset.filter (IsBadGirthConfig pts q r g)
    have hne_bad : badSubs.Nonempty := ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hTbad⟩⟩
    obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image badSubs Finset.card hne_bad
    have hCsubT : C ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 hCmem).1
    have hCbad : IsBadGirthConfig pts q r g C := (Finset.mem_filter.1 hCmem).2
    have hC_in : C ∈ minGirthConflicts pts q r g := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ C, hCbad, ?_⟩
      intro C' hC'ss hC'bad
      have hC'mem : C' ∈ badSubs :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hC'ss.subset.trans hCsubT), hC'bad⟩
      have hcard_le := hCmin C' hC'mem
      have hcard_lt := Finset.card_lt_card hC'ss
      omega
    exact havoid C hC_in (hCsubT.trans hTS)
  · intro hgirth C hC hCS
    have hbad := (Finset.mem_filter.1 hC).2.1
    have hgt := hgirth C hCS hbad.2.1 hbad.2.2.1
    have hle := hbad.2.2.2
    omega

private lemma nat_choose_le_pow (n : ℕ) : ∀ k : ℕ, Nat.choose n k ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
    have hfac : 1 ≤ (k + 1).factorial := Nat.factorial_pos (k + 1)
    have h1 : Nat.choose n (k + 1) ≤ (k + 1).factorial * Nat.choose n (k + 1) :=
      Nat.le_mul_of_pos_left _ hfac
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact h1.trans (Nat.descFactorial_le_pow n (k + 1))

omit [Fintype Block] [DecidableEq Block] in
/-- Generic cardinality bound for families `S` of blocks containing `P`, with at most `m` extra
ground points beyond `P` and at most `M_U` total ground points. -/
lemma card_families_bounded_extra (pts : Block → Finset Pt) (hpts_inj : Function.Injective pts)
    (hPt : 1 ≤ Fintype.card Pt) (P : Finset Block) (m M_U : ℕ)
    (S : Finset (Finset Block))
    (hS : ∀ C ∈ S, P ⊆ C ∧ ((C.biUnion pts) \ (P.biUnion pts)).card ≤ m ∧
      (C.biUnion pts).card ≤ M_U) :
    S.card ≤ (m + 1) * (Fintype.card Pt) ^ m * 2 ^ (2 ^ M_U) := by
  classical
  let U_P : Finset Pt := P.biUnion pts
  let extra : Finset Block → Finset Pt := fun C => (C.biUnion pts) \ U_P
  let extras : Finset (Finset Pt) :=
    (Finset.range (m + 1)).biUnion fun k => Finset.powersetCard k (Finset.univ : Finset Pt)
  have hmaps : ∀ C ∈ S, extra C ∈ extras := by
    intro C hC
    refine Finset.mem_biUnion.2 ⟨(extra C).card, ?_, ?_⟩
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (hS C hC).2.1)
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
  have hfib : S.card = ∑ E ∈ extras, (S.filter (fun C => extra C = E)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := extra) (s := S) (t := extras) hmaps
  have hfiber_le : ∀ E ∈ extras, (S.filter (fun C => extra C = E)).card ≤ 2 ^ (2 ^ M_U) := by
    intro E _
    by_cases hne : (S.filter (fun C => extra C = E)).Nonempty
    · rcases hne with ⟨C₀, hC₀⟩
      rcases Finset.mem_filter.1 hC₀ with ⟨hC₀S, hC₀E⟩
      have hU_eq : U_P ∪ E = C₀.biUnion pts := by
        rw [← hC₀E]
        exact Finset.union_sdiff_of_subset (Finset.biUnion_subset_biUnion_of_subset_left pts (hS C₀ hC₀S).1)
      have hU_card : (U_P ∪ E).card ≤ M_U := by rw [hU_eq]; exact (hS C₀ hC₀S).2.2
      let imgMap : Finset Block → Finset (Finset Pt) := fun C => C.image pts
      have himg_inj : Function.Injective imgMap := by
        intro A B hAB
        dsimp [imgMap] at hAB
        ext b
        have hmem : pts b ∈ A.image pts ↔ pts b ∈ B.image pts := by rw [hAB]
        simp only [Finset.mem_image] at hmem
        constructor
        · intro hb
          rcases hmem.1 ⟨b, hb, rfl⟩ with ⟨b', hb', hEq⟩
          exact (hpts_inj hEq) ▸ hb'
        · intro hb
          rcases hmem.2 ⟨b, hb, rfl⟩ with ⟨b', hb', hEq⟩
          exact (hpts_inj hEq) ▸ hb'
      have himg_sub : (S.filter (fun C => extra C = E)).image imgMap ⊆
          (U_P ∪ E).powerset.powerset := by
        intro X hX
        rcases Finset.mem_image.1 hX with ⟨C, hC, rfl⟩
        rcases Finset.mem_filter.1 hC with ⟨hCS, hCE⟩
        refine Finset.mem_powerset.2 ?_
        intro A hA
        rcases Finset.mem_image.1 hA with ⟨B, hBC, rfl⟩
        refine Finset.mem_powerset.2 ?_
        have hC_union : U_P ∪ E = C.biUnion pts := by
          rw [← hCE]
          exact Finset.union_sdiff_of_subset (Finset.biUnion_subset_biUnion_of_subset_left pts (hS C hCS).1)
        rw [hC_union]
        exact Finset.subset_biUnion_of_mem pts hBC
      calc
        (S.filter (fun C => extra C = E)).card
          = ((S.filter (fun C => extra C = E)).image imgMap).card :=
            (Finset.card_image_of_injective _ himg_inj).symm
        _ ≤ (U_P ∪ E).powerset.powerset.card := Finset.card_le_card himg_sub
        _ = 2 ^ (2 ^ (U_P ∪ E).card) := by simp [Finset.card_powerset]
        _ ≤ 2 ^ (2 ^ M_U) := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hU_card)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  have hextras_le : extras.card ≤ (m + 1) * (Fintype.card Pt) ^ m := by
    calc
      extras.card ≤ ∑ k ∈ Finset.range (m + 1),
          (Finset.powersetCard k (Finset.univ : Finset Pt)).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (m + 1), Nat.choose (Fintype.card Pt) k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Finset.card_univ]
      _ ≤ ∑ k ∈ Finset.range (m + 1), (Fintype.card Pt) ^ k :=
          Finset.sum_le_sum fun k _ => nat_choose_le_pow (Fintype.card Pt) k
      _ ≤ ∑ _k ∈ Finset.range (m + 1), (Fintype.card Pt) ^ m :=
          Finset.sum_le_sum fun k hk =>
            Nat.pow_le_pow_right hPt (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
      _ = (m + 1) * (Fintype.card Pt) ^ m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    S.card = ∑ E ∈ extras, (S.filter (fun C => extra C = E)).card := hfib
    _ ≤ ∑ _E ∈ extras, 2 ^ (2 ^ M_U) := Finset.sum_le_sum hfiber_le
    _ = extras.card * 2 ^ (2 ^ M_U) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (m + 1) * (Fintype.card Pt) ^ m * 2 ^ (2 ^ M_U) :=
        Nat.mul_le_mul_right _ hextras_le

/-- 1-pin bound on `minGirthConflicts`: for `2 ≤ j ≤ g`, the number of rank-`j` conflicts
containing `x` is at most `((j - 1)(q - r) + 1) * |Pt|^{(j - 1)(q - r)} * 2^{2^{gq}}`. -/
lemma minGirthConflicts_one_pin_card (pts : Block → Finset Pt)
    (hpts_inj : Function.Injective pts) {q r g : ℕ} (hrq : r < q)
    (hunif : ∀ B : Block, (pts B).card = q)
    (hPt : 1 ≤ Fintype.card Pt) {j : ℕ} (hj2 : 2 ≤ j) (hjg : j ≤ g) (x : Block) :
    ((minGirthConflicts pts q r g).filter (fun C => C.card = j ∧ ({x} : Finset Block) ⊆ C)).card ≤
      ((j - 1) * (q - r) + 1) * (Fintype.card Pt) ^ ((j - 1) * (q - r)) * 2 ^ (2 ^ (g * q)) := by
  classical
  refine card_families_bounded_extra pts hpts_inj hPt {x} ((j - 1) * (q - r)) (g * q) _ ?_
  intro C hC
  rcases Finset.mem_filter.1 hC with ⟨hCmem, hCj, hxC⟩
  have hbad := (Finset.mem_filter.1 hCmem).2.1
  have hsubU : ({x} : Finset Block).biUnion pts ⊆ C.biUnion pts :=
    Finset.biUnion_subset_biUnion_of_subset_left pts hxC
  have hUx : (({x} : Finset Block).biUnion pts).card = q := by simp [hunif x]
  have hUC : (C.biUnion pts).card ≤ j * (q - r) + r := hCj ▸ hbad.2.2.2
  have hdiff : ((C.biUnion pts) \ ({x} : Finset Block).biUnion pts).card ≤ (j - 1) * (q - r) := by
    rw [Finset.card_sdiff_of_subset hsubU, hUx]
    have hmul : j * (q - r) = (j - 1) * (q - r) + (q - r) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hUC_gq : (C.biUnion pts).card ≤ g * q := by
    have h1 : j * (q - r) + r ≤ j * q := by
      have hqr : j * (q - r) + j * r = j * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hrq)]
      have hjr : r ≤ j * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    exact hUC.trans (h1.trans (Nat.mul_le_mul_right q hjg))
  exact ⟨hxC, hdiff, hUC_gq⟩

/-- Multi-pin bound on `minGirthConflicts`: for `2 ≤ b < j ≤ g` and `|P| = b`, the number of
rank-`j` conflicts containing `P` is at most
`((j - b)(q - r)) * |Pt|^{(j - b)(q - r) - 1} * 2^{2^{gq}}`. -/
lemma minGirthConflicts_multi_pin_card (pts : Block → Finset Pt)
    (hpts_inj : Function.Injective pts) {q r g : ℕ} (hrq : r < q)
    (hPt : 1 ≤ Fintype.card Pt) {j b : ℕ} (hjg : j ≤ g) (hb2 : 2 ≤ b) (hbj : b < j)
    {P : Finset Block} (hPb : P.card = b) :
    ((minGirthConflicts pts q r g).filter (fun C => C.card = j ∧ P ⊆ C)).card ≤
      ((j - b) * (q - r)) * (Fintype.card Pt) ^ ((j - b) * (q - r) - 1) * 2 ^ (2 ^ (g * q)) := by
  classical
  have hm_pos : 1 ≤ (j - b) * (q - r) := Nat.mul_pos (by omega) (by omega)
  have hm_eq : ((j - b) * (q - r) - 1) + 1 = (j - b) * (q - r) := by omega
  rw [← hm_eq]
  refine card_families_bounded_extra pts hpts_inj hPt P ((j - b) * (q - r) - 1) (g * q) _ ?_
  intro C hC
  rcases Finset.mem_filter.1 hC with ⟨hCmem, hCj, hPC⟩
  rcases (Finset.mem_filter.1 hCmem).2 with ⟨hbad, hmin⟩
  have hPss : P ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨hPC, fun hEq => by subst hEq; omega⟩
  have hnotBadP : ¬ IsBadGirthConfig pts q r g P := hmin P hPss
  have hPpack : IsPtsPacking pts r P := fun B₁ h1 B₂ h2 hne =>
    hbad.1 B₁ (hPC h1) B₂ (hPC h2) hne
  have hUP_gt : b * (q - r) + r < (P.biUnion pts).card := by
    by_contra hle
    push Not at hle
    exact hnotBadP ⟨hPpack, hPb ▸ hb2, hPb ▸ (Nat.le_of_lt hbj).trans hjg, hPb ▸ hle⟩
  have hsubU : P.biUnion pts ⊆ C.biUnion pts :=
    Finset.biUnion_subset_biUnion_of_subset_left pts hPC
  have hUC : (C.biUnion pts).card ≤ j * (q - r) + r := hCj ▸ hbad.2.2.2
  have hdiff : ((C.biUnion pts) \ (P.biUnion pts)).card ≤ (j - b) * (q - r) - 1 := by
    rw [Finset.card_sdiff_of_subset hsubU]
    have hmul : j * (q - r) = (j - b) * (q - r) + b * (q - r) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hbj)]
    omega
  have hUC_gq : (C.biUnion pts).card ≤ g * q := by
    have h1 : j * (q - r) + r ≤ j * q := by
      have hqr : j * (q - r) + j * r = j * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hrq)]
      have hjr : r ≤ j * r := Nat.le_mul_of_pos_left r (by omega)
      omega
    exact hUC.trans (h1.trans (Nat.mul_le_mul_right q hjg))
  exact ⟨hPC, hdiff, hUC_gq⟩

/-- Polynomial lower bound on `Nat.choose m k`: `(m - k) ^ k ≤ k! * Nat.choose m k`. -/
lemma sub_pow_le_factorial_mul_choose (m : ℕ) :
    ∀ k : ℕ, (m - k) ^ k ≤ k.factorial * Nat.choose m k
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have ih := sub_pow_le_factorial_mul_choose m k
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at ih
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.le_succ k) m)
      ((Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ k) m) k).trans ih)

/-- Real asymptotic comparison helper: converts `K * n^m` into `D^{(j-b) - 1/(2u)}` when
`c_u * n^u ≤ D`, `m = (j - b) * u - 1`, and `n ≥ (K / c_u^g)^2`. -/
lemma multipin_rpow_bound {u g j b n D : ℕ} {c_u K : ℝ}
    (hu : 1 ≤ u) (hbj : b < j) (hjg : j ≤ g)
    (hc0 : 0 < c_u) (hc1 : c_u ≤ 1) (hK0 : 0 ≤ K)
    (hn1 : 1 ≤ n) (hD_ge : c_u * (n : ℝ) ^ u ≤ (D : ℝ))
    (hn_large : (K / c_u ^ g) ^ 2 ≤ (n : ℝ)) :
    K * ((n : ℝ) ^ ((j - b) * u - 1)) ≤
      (D : ℝ) ^ (((j - b : ℕ) : ℝ) - 1 / (2 * (u : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hjb_ge1 : 1 ≤ j - b := by omega
  have hjb_le_g : j - b ≤ g := by omega
  let e : ℝ := ((j - b : ℕ) : ℝ) - 1 / (2 * (u : ℝ))
  have he_pos : 0 < e := by
    dsimp [e]
    have h1 : (1 : ℝ) ≤ ((j - b : ℕ) : ℝ) := by exact_mod_cast hjb_ge1
    have h2 : 1 / (2 * (u : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      linarith
    linarith
  have he_le_g : e ≤ (g : ℝ) := by
    dsimp [e]
    have h1 : ((j - b : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hjb_le_g
    have h2 : 0 < 1 / (2 * (u : ℝ)) := by positivity
    linarith
  have hK_le : K ≤ c_u ^ g * (n : ℝ) ^ ((1 / 2 : ℝ)) := by
    have hcg_pos : 0 < c_u ^ g := pow_pos hc0 g
    have hsq := Real.rpow_le_rpow (sq_nonneg (K / c_u ^ g)) hn_large (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ((K / c_u ^ g) ^ 2) ^ ((1 / 2 : ℝ)) = K / c_u ^ g := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hK0 hcg_pos.le)]
      norm_num
    rw [hlhs, div_le_iff₀ hcg_pos] at hsq
    linarith
  have hcg_le : c_u ^ g ≤ c_u ^ e := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1 he_le_g
  have hm_ge1 : 1 ≤ (j - b) * u := Nat.mul_pos hjb_ge1 hu
  have hexp_eq : (1 / 2 : ℝ) + (((j - b) * u - 1 : ℕ) : ℝ) = (u : ℝ) * e := by
    rw [Nat.cast_sub hm_ge1, Nat.cast_mul, Nat.cast_one]
    dsimp [e]
    field_simp [hu_pos.ne']
    ring
  calc
    K * ((n : ℝ) ^ ((j - b) * u - 1))
      ≤ (c_u ^ g * (n : ℝ) ^ ((1 / 2 : ℝ))) * ((n : ℝ) ^ ((j - b) * u - 1)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = c_u ^ g * ((n : ℝ) ^ ((1 / 2 : ℝ)) * (n : ℝ) ^ (((j - b) * u - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = c_u ^ g * (n : ℝ) ^ ((u : ℝ) * e) := by
        rw [← Real.rpow_add hn_pos, hexp_eq]
    _ = c_u ^ g * ((n : ℝ) ^ u) ^ e := by
        rw [← Real.rpow_natCast (n : ℝ) u, ← Real.rpow_mul hn_pos.le]
    _ ≤ c_u ^ e * ((n : ℝ) ^ u) ^ e :=
        mul_le_mul_of_nonneg_right hcg_le (Real.rpow_nonneg (by positivity) e)
    _ = (c_u * (n : ℝ) ^ u) ^ e :=
        (Real.mul_rpow hc0.le (by positivity)).symm
    _ ≤ (D : ℝ) ^ e :=
        Real.rpow_le_rpow (by positivity) hD_ge he_pos.le

end PointDesign

end CFJM.DesignsAndBarriers
