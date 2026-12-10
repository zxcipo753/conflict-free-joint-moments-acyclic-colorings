import CFJM.DesignsAndBarriers.DesignConditioning

/-!
# Theorem 5(a) (`thm:partial`(a)): Complete and Partite High-Girth Partial Design Laws

Instantiates the shared Theorem-1 conditioning engine (`exists_conditioned_design_law`) and
point-set girth conflict bounds (`DesignConditioning.lean`) on BOTH:
1. The **Complete** `(n, q, r)`-packing model (`CompleteRes n r`, `CompleteBlock n q`,
   `N = choose n r`, `D = choose (n - r) (q - r)`, `s = choose q r`);
2. The **Partite Transversal** `(q × n, r)`-packing model (`PartiteRes q n r`, `PartiteBlock q n`,
   `N = choose q r * n^r`, `D = n^(q - r)`, `s = choose q r`).
-/

namespace CFJM.DesignsAndBarriers

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools

namespace Designs

/-! ## Section 1: Unified HostParams & Point-Set Hypothesis Verification -/

private noncomputable def designCu (q r : ℕ) : ℝ :=
  (((2 ^ (q - r) * (q - r).factorial : ℕ) : ℝ))⁻¹

private lemma designCu_pos (q r : ℕ) : 0 < designCu q r := by
  dsimp [designCu]
  positivity

private lemma designCu_le_one (q r : ℕ) : designCu q r ≤ 1 := by
  dsimp [designCu]
  have h1 : (1 : ℝ) ≤ ((2 ^ (q - r) * (q - r).factorial : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ (q - r) * (q - r).factorial :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.factorial_pos _)
    exact_mod_cast this
  exact inv_le_one_of_one_le₀ h1

private noncomputable def designConstK (q r g : ℕ) : ℝ :=
  ((g * (q - r) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (g * (q - r)) * ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ)

private lemma designConstK_ge_one {q r g : ℕ} (hq : 1 ≤ q) : 1 ≤ designConstK q r g := by
  dsimp [designConstK]
  have h1 : (1 : ℝ) ≤ ((g * (q - r) + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (g * (q - r)) := one_le_pow₀ (by exact_mod_cast hq)
  have h3 : (1 : ℝ) ≤ ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_pow _ _ (by norm_num))
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

private noncomputable def designHostParams (q r g : ℕ) (hrq : r < q) (hg : 2 ≤ g) : HostParams where
  s := Nat.choose q r
  hs := Nat.choose_pos (Nat.le_of_lt hrq)
  ℓ := g
  hℓ := hg
  C₀ := 1
  hC₀ := le_rfl
  Γ := max 1 (designConstK q r g * (designCu q r)⁻¹ ^ g)
  hΓ := le_max_left _ _
  β := 1 / (2 * ((q - r : ℕ) : ℝ))
  hβ0 := by
    have hu : (0 : ℝ) < ((q - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - r by omega)
    positivity
  hβ1 := by
    have hu : (1 : ℝ) ≤ ((q - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q - r by omega)
    rw [div_le_one (by linarith)]
    linarith
  δ₀ := 0
  hδ₀0 := le_rfl
  hδ₀1 := zero_lt_one

/-- Unified verification of `MatchingHostSpec.SatisfiesHypotheses` for any point-set design host. -/
private lemma pointDesign_satisfiesHypotheses
    {Pt Res Block : Type} [Fintype Pt] [DecidableEq Pt]
    [Fintype Res] [DecidableEq Res] [Fintype Block] [DecidableEq Block]
    {q r g n D : ℕ} (hrq : r < q) (hg : 2 ≤ g)
    (pts : Block → Finset Pt) (hpts_inj : Function.Injective pts)
    (hunif : ∀ B : Block, (pts B).card = q)
    (H : MatchingHostSpec Res Block)
    (htargets : H.targets = Finset.univ)
    (hconfs : H.conflicts = minGirthConflicts pts q r g)
    (hmatch_iff : ∀ B₁ B₂ : Block, B₁ ≠ B₂ →
      (Disjoint (H.res B₁) (H.res B₂) ↔ (pts B₁ ∩ pts B₂).card < r))
    (hres_card : ∀ B : Block, (H.res B).card = Nat.choose q r)
    (hdeg : ∀ v : Res, H.resDeg v = D)
    (hcodeg : ∀ v₁ v₂ : Res, v₁ ≠ v₂ → H.codeg v₁ v₂ ≤ n ^ (q - r - 1))
    (hPt1 : 1 ≤ Fintype.card Pt) (hPt_le : Fintype.card Pt ≤ q * n)
    (hn1 : 1 ≤ n)
    (hD_ge : designCu q r * (n : ℝ) ^ (q - r) ≤ (D : ℝ))
    (hn_large : (designConstK q r g / (designCu q r) ^ g) ^ 2 ≤ (n : ℝ)) :
    H.SatisfiesHypotheses (designHostParams q r g hrq hg) D D := by
  let hp := designHostParams q r g hrq hg
  let u := q - r
  have hu : 1 ≤ u := by omega
  have hq1 : 1 ≤ q := by omega
  have hc0 : 0 < designCu q r := designCu_pos q r
  have hc1 : designCu q r ≤ 1 := designCu_le_one q r
  have hK1 : 1 ≤ designConstK q r g := designConstK_ge_one hq1
  have hK0 : 0 ≤ designConstK q r g := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < designCu q r * (n : ℝ) ^ u := by positivity
    linarith
  have hpair_empty : ∀ x : Block, H.pairNbrs x = ∅ := by
    intro x
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rcases (Finset.mem_filter.1 hy).2 with ⟨hne, hmem⟩
    rw [hconfs] at hmem
    exact minGirthConflicts_no_two pts hrq hunif hmem (Finset.card_pair (Ne.symm hne))
  refine
    { H1_size := fun x => ⟨by rw [hres_card x]; exact hp.hs, by rw [hres_card x]; rfl⟩
      H1_Q_ge := le_rfl
      H1_Q_le := by simp [designHostParams]
      H1_target_deg := fun v _ => by simp [designHostParams, hdeg v]
      H1_other_deg := fun v hv => by exfalso; rw [htargets] at hv; exact hv (Finset.mem_univ v)
      H2_codeg := fun v₁ v₂ hne => by
        have hc_nat : (H.codeg v₁ v₂ : ℝ) ≤ (n : ℝ) ^ (u - 1) := by exact_mod_cast hcodeg v₁ v₂ hne
        have hn_one : (1 / (designCu q r) ^ g) ^ 2 ≤ (n : ℝ) := by
          have hle : 1 / (designCu q r) ^ g ≤ designConstK q r g / (designCu q r) ^ g :=
            div_le_div_of_nonneg_right hK1 (pow_nonneg hc0.le g)
          exact (pow_le_pow_left₀ (by positivity) hle 2).trans hn_large
        have hmp := multipin_rpow_bound (u := u) (g := g) (j := 2) (b := 1) (n := n) (D := D)
          (c_u := designCu q r) (K := 1) hu (by omega) hg hc0 hc1 zero_le_one hn1 hD_ge hn_one
        simpa [hp, designHostParams, u] using hc_nat.trans (by simpa using hmp)
      C1_matching := fun C hC => by
        classical
        rw [hconfs] at hC
        have hbad := (Finset.mem_filter.1 hC).2.1
        refine ⟨fun B₁ h1 B₂ h2 hne => (hmatch_iff B₁ B₂ hne).2 (hbad.1 B₁ h1 B₂ h2 hne),
          hbad.2.1, hbad.2.2.1⟩
      C1_minimal := fun C₁ hC₁ C₂ hC₂ hsub => by
        rw [hconfs] at hC₁ hC₂
        exact minGirthConflicts_minimal pts q r g hC₁ hC₂ hsub
      C2_one_pin := fun j hj2 hjg x => by
        change j ≤ g at hjg
        have hpin_eq : H.pinDeg j {x} =
            ((minGirthConflicts pts q r g).filter (fun C => C.card = j ∧ ({x} : Finset Block) ⊆ C)).card := by
          unfold MatchingHostSpec.pinDeg MatchingHostSpec.conflictsOfSize
          rw [hconfs, Finset.filter_filter]
        rw [hpin_eq]
        have hcard_le := minGirthConflicts_one_pin_card pts hpts_inj hrq hunif hPt1 hj2 hjg x
        have hcard_r : (((minGirthConflicts pts q r g).filter
            (fun C => C.card = j ∧ ({x} : Finset Block) ⊆ C)).card : ℝ) ≤
            (((j - 1) * u + 1 : ℕ) : ℝ) * (Fintype.card Pt : ℝ) ^ ((j - 1) * u) *
              ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) := by exact_mod_cast hcard_le
        have hcoeff_le : (((j - 1) * u + 1 : ℕ) : ℝ) ≤ ((g * u + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right u (by omega)) 1)
        have hPt_r : (Fintype.card Pt : ℝ) ≤ (q : ℝ) * (n : ℝ) := by exact_mod_cast hPt_le
        have hq_pow : (q : ℝ) ^ ((j - 1) * u) ≤ (q : ℝ) ^ (g * u) :=
          pow_le_pow_right₀ (by exact_mod_cast hq1) (Nat.mul_le_mul_right u (by omega))
        have hnu_le : (n : ℝ) ^ u ≤ (designCu q r)⁻¹ * (D : ℝ) := by
          rw [inv_mul_eq_div, le_div_iff₀ hc0]
          linarith
        have hnu_pow : ((n : ℝ) ^ u) ^ (j - 1) ≤ ((designCu q r)⁻¹ * (D : ℝ)) ^ (j - 1) :=
          pow_le_pow_left₀ (by positivity) hnu_le (j - 1)
        have hc_inv_ge : 1 ≤ (designCu q r)⁻¹ := one_le_inv₀ hc0 |>.2 hc1
        have hc_inv_pow : (designCu q r)⁻¹ ^ (j - 1) ≤ (designCu q r)⁻¹ ^ g :=
          pow_le_pow_right₀ hc_inv_ge (by omega)
        calc
          (((minGirthConflicts pts q r g).filter
              (fun C => C.card = j ∧ ({x} : Finset Block) ⊆ C)).card : ℝ)
            ≤ (((j - 1) * u + 1 : ℕ) : ℝ) * ((q : ℝ) * (n : ℝ)) ^ ((j - 1) * u) *
                ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) := by
              refine hcard_r.trans ?_
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hPt_r _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = (((j - 1) * u + 1 : ℕ) : ℝ) * (q : ℝ) ^ ((j - 1) * u) *
                ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) * ((n : ℝ) ^ u) ^ (j - 1) := by
              rw [mul_pow, ← pow_mul, mul_comm (j - 1) u]; ring
          _ ≤ designConstK q r g * ((designCu q r)⁻¹ * (D : ℝ)) ^ (j - 1) := by
              refine mul_le_mul ?_ hnu_pow (by positivity) hK0
              dsimp [designConstK]
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hcoeff_le hq_pow (by positivity) (by positivity)) (by positivity)
          _ = (designConstK q r g * (designCu q r)⁻¹ ^ (j - 1)) * (D : ℝ) ^ (j - 1) := by
              rw [mul_pow]; ring
          _ ≤ (designConstK q r g * (designCu q r)⁻¹ ^ g) * (D : ℝ) ^ (j - 1) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc_inv_pow hK0) (by positivity)
          _ ≤ hp.Γ * (D : ℝ) ^ (j - 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      C3_multi_pin := fun j _ hjg b hb2 hbj P hPb => by
        change j ≤ g at hjg
        have hpin_eq : H.pinDeg j P =
            ((minGirthConflicts pts q r g).filter (fun C => C.card = j ∧ P ⊆ C)).card := by
          unfold MatchingHostSpec.pinDeg MatchingHostSpec.conflictsOfSize
          rw [hconfs, Finset.filter_filter]
        rw [hpin_eq]
        have hcard_le := minGirthConflicts_multi_pin_card pts hpts_inj hrq hPt1 hjg hb2 hbj hPb
        have hcard_r : (((minGirthConflicts pts q r g).filter
            (fun C => C.card = j ∧ P ⊆ C)).card : ℝ) ≤
            (((j - b) * u : ℕ) : ℝ) * (Fintype.card Pt : ℝ) ^ ((j - b) * u - 1) *
              ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) := by exact_mod_cast hcard_le
        have hcoeff_le : (((j - b) * u : ℕ) : ℝ) ≤ ((g * u + 1 : ℕ) : ℝ) := by
          have : (j - b) * u ≤ g * u := Nat.mul_le_mul_right u (by omega)
          exact_mod_cast (Nat.le_succ_of_le this)
        have hPt_r : (Fintype.card Pt : ℝ) ≤ (q : ℝ) * (n : ℝ) := by exact_mod_cast hPt_le
        have hq_pow : (q : ℝ) ^ ((j - b) * u - 1) ≤ (q : ℝ) ^ (g * u) :=
          pow_le_pow_right₀ (by exact_mod_cast hq1)
            (Nat.le_trans (Nat.sub_le _ 1) (Nat.mul_le_mul_right u (by omega)))
        have hK_bound : (((minGirthConflicts pts q r g).filter
            (fun C => C.card = j ∧ P ⊆ C)).card : ℝ) ≤
            designConstK q r g * (n : ℝ) ^ ((j - b) * u - 1) := by
          calc
            (((minGirthConflicts pts q r g).filter
                (fun C => C.card = j ∧ P ⊆ C)).card : ℝ)
              ≤ (((j - b) * u : ℕ) : ℝ) * ((q : ℝ) * (n : ℝ)) ^ ((j - b) * u - 1) *
                  ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) := by
                refine hcard_r.trans ?_
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hPt_r _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            _ = (((j - b) * u : ℕ) : ℝ) * (q : ℝ) ^ ((j - b) * u - 1) *
                  ((2 ^ (2 ^ (g * q)) : ℕ) : ℝ) * (n : ℝ) ^ ((j - b) * u - 1) := by
                rw [mul_pow]; ring
            _ ≤ designConstK q r g * (n : ℝ) ^ ((j - b) * u - 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                dsimp [designConstK]
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul hcoeff_le hq_pow (by positivity) (by positivity)) (by positivity)
        exact hK_bound.trans (multipin_rpow_bound hu hbj hjg hc0 hc1 hK0 hn1 hD_ge hn_large)
      C4_pair_res := fun x v => by
        rw [hpair_empty x]; simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg D) _
      C5_pair_common := fun x y _ => by
        rw [hpair_empty x]; simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg D) _ }

/-! ## Section 2: Complete `(n, q, r)`-Packing Model -/

private noncomputable def completeHost (n q r g : ℕ) :
    MatchingHostSpec (CompleteRes n r) (CompleteBlock n q) where
  res B := Finset.univ.filter fun A : CompleteRes n r => A.1 ⊆ B.1
  targets := Finset.univ
  conflicts := minGirthConflicts (fun B : CompleteBlock n q => B.1) q r g

private lemma card_completeRes (n r : ℕ) :
    Fintype.card (CompleteRes n r) = Nat.choose n r := by
  have h1 : Fintype.card (CompleteRes n r) =
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, A.2⟩⟩
        invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.1 A.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma completeHost_vac_eq {n q r g : ℕ} (S : Finset (CompleteBlock n q)) :
    (completeHost n q r g).vac S = completeVac S := by
  ext A
  simp [MatchingHostSpec.vac, completeVac, completeHost]

private lemma completeHost_disjoint_iff {n q r g : ℕ} (B₁ B₂ : CompleteBlock n q) :
    Disjoint ((completeHost n q r g).res B₁) ((completeHost n q r g).res B₂) ↔
      (B₁.1 ∩ B₂.1).card < r := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    by_contra hge
    push Not at hge
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
    have h1 : (⟨A, hAcard⟩ : CompleteRes n r) ∈ (completeHost n q r g).res B₁ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hAsub.trans Finset.inter_subset_left⟩
    have h2 : (⟨A, hAcard⟩ : CompleteRes n r) ∈ (completeHost n q r g).res B₂ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hAsub.trans Finset.inter_subset_right⟩
    exact hdisj h1 h2
  · intro hlt A h1 h2
    have hsub : A.1 ⊆ B₁.1 ∩ B₂.1 :=
      Finset.subset_inter (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have hle := Finset.card_le_card hsub
    rw [A.2] at hle
    omega

private lemma completeHost_res_card {n q r g : ℕ} (B : CompleteBlock n q) :
    ((completeHost n q r g).res B).card = Nat.choose q r := by
  have hbij : ((completeHost n q r g).res B).card = (Finset.powersetCard r B.1).card := by
    refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_powersetCard.2 ⟨(Finset.mem_filter.1 hA).2, A.2⟩
    · intro A₁ _ A₂ _ h; exact Subtype.ext h
    · intro s hs
      rcases Finset.mem_powersetCard.1 hs with ⟨hsub, hcard⟩
      exact ⟨⟨s, hcard⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, B.2]

private lemma completeHost_resDeg {n q r g : ℕ} (hrq : r ≤ q) (A : CompleteRes n r) :
    (completeHost n q r g).resDeg A = Nat.choose (n - r) (q - r) := by
  unfold MatchingHostSpec.resDeg MatchingHostSpec.assignsAt
  have hbij : (Finset.univ.filter (fun B : CompleteBlock n q => A ∈ (completeHost n q r g).res B)).card =
      (Finset.powersetCard (q - r) ((Finset.univ : Finset (Fin n)) \ A.1)).card := by
    refine Finset.card_bij (fun B _ => B.1 \ A.1) ?_ ?_ ?_
    · intro B hB
      have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hB).2).2
      refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, (Finset.mem_sdiff.1 hx).2⟩
      · rw [Finset.card_sdiff_of_subset hAB, B.2, A.2]
    · intro B₁ hB₁ B₂ hB₂ hEq
      have h1 : A.1 ⊆ B₁.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hB₁).2).2
      have h2 : A.1 ⊆ B₂.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hB₂).2).2
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
    · intro T hT
      rcases Finset.mem_powersetCard.1 hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint A.1 T := by
        rw [Finset.disjoint_right]
        intro x hx
        exact (Finset.mem_sdiff.1 (hTsub hx)).2
      have hBcard : (A.1 ∪ T).card = q := by
        rw [Finset.card_union_of_disjoint hdisj, A.2, hTcard]
        omega
      refine ⟨⟨A.1 ∪ T, hBcard⟩, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨(hxA | hxT), hnotA⟩
          · exact False.elim (hnotA hxA)
          · exact hxT
        · intro hxT
          exact ⟨Or.inr hxT, fun hxA => Finset.disjoint_right.1 hdisj hxT hxA⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, A.2]

private lemma completeHost_codeg {n q r g : ℕ} (hrq : r < q) (hn : 1 ≤ n)
    {A₁ A₂ : CompleteRes n r} (hne : A₁ ≠ A₂) :
    (completeHost n q r g).codeg A₁ A₂ ≤ n ^ (q - r - 1) := by
  unfold MatchingHostSpec.codeg
  let U := A₁.1 ∪ A₂.1
  have hU_gt : r + 1 ≤ U.card := by
    have hsub1 : A₁.1 ⊆ U := Finset.subset_union_left
    have hnot_eq : A₁.1 ≠ U := by
      intro hEq
      have h2sub1 : A₂.1 ⊆ A₁.1 := by rw [hEq]; exact Finset.subset_union_right
      have hEq12 : A₂.1 = A₁.1 := Finset.eq_of_subset_of_card_le h2sub1 (by rw [A₁.2, A₂.2])
      exact hne (Subtype.ext hEq12.symm)
    have hss : A₁.1 ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hsub1, hnot_eq⟩
    have hlt := Finset.card_lt_card hss
    rw [A₁.2] at hlt
    omega
  by_cases hUq : U.card ≤ q
  · have hle_pow :
        (Finset.univ.filter fun B : CompleteBlock n q =>
          A₁ ∈ (completeHost n q r g).res B ∧ A₂ ∈ (completeHost n q r g).res B).card ≤
        (Finset.powersetCard (q - U.card) (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_le_card_of_injOn (fun B => B.1 \ U) ?_ ?_
      · intro B hB
        rcases (Finset.mem_filter.1 hB).2 with ⟨h1, h2⟩
        have hUB : U ⊆ B.1 := Finset.union_subset (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
        refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff_of_subset hUB, B.2]
      · intro B₁ hB₁ B₂ hB₂ hEq
        rcases (Finset.mem_filter.1 hB₁).2 with ⟨h11, h12⟩
        rcases (Finset.mem_filter.1 hB₂).2 with ⟨h21, h22⟩
        have hUB1 : U ⊆ B₁.1 := Finset.union_subset (Finset.mem_filter.1 h11).2 (Finset.mem_filter.1 h12).2
        have hUB2 : U ⊆ B₂.1 := Finset.union_subset (Finset.mem_filter.1 h21).2 (Finset.mem_filter.1 h22).2
        apply Subtype.ext
        dsimp only at hEq
        rw [← Finset.union_sdiff_of_subset hUB1, ← Finset.union_sdiff_of_subset hUB2, hEq]
    have hchoose : (Finset.powersetCard (q - U.card) (Finset.univ : Finset (Fin n))).card ≤
        n ^ (q - U.card) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hfac : 1 ≤ (q - U.card).factorial := Nat.factorial_pos _
      have h1 : Nat.choose n (q - U.card) ≤ (q - U.card).factorial * Nat.choose n (q - U.card) :=
        Nat.le_mul_of_pos_left _ hfac
      rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
      exact h1.trans (Nat.descFactorial_le_pow n (q - U.card))
    exact hle_pow.trans (hchoose.trans (Nat.pow_le_pow_right hn (by omega)))
  · have hempty : (Finset.univ.filter fun B : CompleteBlock n q =>
        A₁ ∈ (completeHost n q r g).res B ∧ A₂ ∈ (completeHost n q r g).res B) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      rcases (Finset.mem_filter.1 hB).2 with ⟨h1, h2⟩
      have hUB : U ⊆ B.1 := Finset.union_subset (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      have hle := Finset.card_le_card hUB
      rw [B.2] at hle
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private theorem complete_design_law (hmeta : Theorem1MetaStmt.{0, 0})
    (q r g : ℕ) (γ η : ℝ) (hr : 2 ≤ r) (hrq : r < q) (hg : 2 ≤ g) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ (ξ θ : ℝ), 0 < ξ ∧ 0 < θ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N : ℕ := Nat.choose n r
      let D : ℕ := Nat.choose (n - r) (q - r)
      let s : ℕ := Nat.choose q r
      ∃ μ : FinDist (Finset (CompleteBlock n q)),
        (∀ S, 0 < μ.prob S →
          IsCompletePacking r S ∧ HasCompleteGirthGt r g S ∧
          (1 - γ) * (N : ℝ) / (s : ℝ) ≤ (S.card : ℝ)) ∧
        (∀ (F : Finset (CompleteBlock n q)) (H : Finset (CompleteRes n r)),
          F.card + H.card ≤ Nat.floor ((D : ℝ) ^ θ) →
          μ.probOf {S | F ⊆ S ∧ H ⊆ completeVac S} ≤
            ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η ^ H.card) := by
  let hp := designHostParams q r g hrq hg
  obtain ⟨ξ, θ, hξ, hθ, D_min, N_min, hDmin1, hNmin1, hcond⟩ :=
    exists_conditioned_design_law hmeta hp γ η hγ hη
  let u := q - r
  have hu : 1 ≤ u := by omega
  let c_u := designCu q r
  have hc_u_pos : 0 < c_u := designCu_pos q r
  let c_r : ℝ := (((2 ^ r * r.factorial : ℕ) : ℝ))⁻¹
  have hc_r_pos : 0 < c_r := by dsimp [c_r]; positivity
  let n_D : ℕ := Nat.ceil ((D_min : ℝ) / c_u) + 1
  let n_N : ℕ := Nat.ceil ((N_min : ℝ) / c_r) + 1
  let n_K : ℕ := Nat.ceil ((designConstK q r g / c_u ^ g) ^ 2) + 1
  let n₀ : ℕ := max (2 * q) (max n_D (max n_N n_K))
  refine ⟨ξ, θ, hξ, hθ, n₀, fun n hn => ?_⟩
  have hn2q : 2 * q ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hD_ge : c_u * (n : ℝ) ^ u ≤ (Nat.choose (n - r) u : ℝ) := by
    have hnat := sub_pow_le_factorial_mul_choose (n - r) u
    have hsub : (n : ℝ) / 2 ≤ (((n - r) - u : ℕ) : ℝ) := by
      have hle : q ≤ n := by omega
      have hsub_eq : (n - r) - u = n - q := by omega
      rw [hsub_eq, Nat.cast_sub hle]
      have h2q : (2 : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2q
      linarith
    have hpow : ((n : ℝ) / 2) ^ u ≤ (u.factorial : ℝ) * (Nat.choose (n - r) u : ℝ) := by
      have h1 : ((n : ℝ) / 2) ^ u ≤ (((n - r) - u : ℕ) : ℝ) ^ u :=
        pow_le_pow_left₀ (by positivity) hsub u
      have h2 : (((n - r) - u : ℕ) : ℝ) ^ u ≤ (u.factorial : ℝ) * (Nat.choose (n - r) u : ℝ) := by
        exact_mod_cast hnat
      exact h1.trans h2
    dsimp [c_u, designCu]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    rw [div_pow] at hpow
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    rw [div_le_iff₀ h2u_pos] at hpow
    push_cast
    linarith
  have hN_ge : c_r * (n : ℝ) ^ r ≤ (Nat.choose n r : ℝ) := by
    have hnat := sub_pow_le_factorial_mul_choose n r
    have hsub : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
      have hle : r ≤ n := by omega
      rw [Nat.cast_sub hle]
      have h2r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
      linarith
    have hpow : ((n : ℝ) / 2) ^ r ≤ (r.factorial : ℝ) * (Nat.choose n r : ℝ) := by
      have h1 : ((n : ℝ) / 2) ^ r ≤ ((n - r : ℕ) : ℝ) ^ r :=
        pow_le_pow_left₀ (by positivity) hsub r
      have h2 : ((n - r : ℕ) : ℝ) ^ r ≤ (r.factorial : ℝ) * (Nat.choose n r : ℝ) := by
        exact_mod_cast hnat
      exact h1.trans h2
    dsimp [c_r]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    rw [div_pow] at hpow
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    rw [div_le_iff₀ h2r_pos] at hpow
    push_cast
    linarith
  have hD_min_le : D_min ≤ Nat.choose (n - r) u := by
    have hn_ge_D : (D_min : ℝ) / c_u ≤ (n : ℝ) := by
      have : Nat.ceil ((D_min : ℝ) / c_u) ≤ n := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
        dsimp [n_D] at this; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 this)
    have h1 : (D_min : ℝ) ≤ c_u * (n : ℝ) := by rwa [div_le_iff₀ hc_u_pos, mul_comm] at hn_ge_D
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ u := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) hu
    exact_mod_cast h1.trans ((mul_le_mul_of_nonneg_left h2 hc_u_pos.le).trans hD_ge)
  have hN_min_le : N_min ≤ Fintype.card (CompleteRes n r) := by
    rw [card_completeRes]
    have hn_ge_N : (N_min : ℝ) / c_r ≤ (n : ℝ) := by
      have : Nat.ceil ((N_min : ℝ) / c_r) ≤ n := by
        have := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
        dsimp [n_N] at this; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 this)
    have h1 : (N_min : ℝ) ≤ c_r * (n : ℝ) := by rwa [div_le_iff₀ hc_r_pos, mul_comm] at hn_ge_N
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) (show 1 ≤ r by omega)
    exact_mod_cast h1.trans ((mul_le_mul_of_nonneg_left h2 hc_r_pos.le).trans hN_ge)
  have hn_large : (designConstK q r g / c_u ^ g) ^ 2 ≤ (n : ℝ) := by
    have : Nat.ceil ((designConstK q r g / c_u ^ g) ^ 2) ≤ n := by
      have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      dsimp [n_K] at this; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 this)
  have hHyp : (completeHost n q r g).SatisfiesHypotheses hp (Nat.choose (n - r) u) (Nat.choose (n - r) u) :=
    pointDesign_satisfiesHypotheses hrq hg (fun B : CompleteBlock n q => B.1)
      (fun _ _ h => Subtype.ext h) (fun B => B.2) (completeHost n q r g) rfl rfl
      (fun B₁ B₂ _ => completeHost_disjoint_iff B₁ B₂)
      completeHost_res_card
      (completeHost_resDeg (Nat.le_of_lt hrq))
      (fun A₁ A₂ hne => completeHost_codeg hrq hn1 hne)
      (by rw [Fintype.card_fin]; exact hn1)
      (by rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_left n (by omega))
      hn1 hD_ge hn_large
  obtain ⟨μ, hsupp, hmom⟩ := hcond (Nat.choose (n - r) u) (completeHost n q r g) hD_min_le hN_min_le
    hHyp (completeHost_resDeg (Nat.le_of_lt hrq)) completeHost_res_card
  refine ⟨μ, ?_, ?_⟩
  · intro S hS
    obtain ⟨hcf, hcard⟩ := hsupp S hS
    have hpack : IsCompletePacking r S := fun B₁ h1 B₂ h2 hne =>
      (completeHost_disjoint_iff B₁ B₂).1 (hcf.1 B₁ h1 B₂ h2 hne)
    have hgirth : HasCompleteGirthGt r g S :=
      (avoid_minGirthConflicts_iff (fun B : CompleteBlock n q => B.1) q r g hpack).1 hcf.2
    rw [card_completeRes] at hcard
    exact ⟨hpack, hgirth, hcard⟩
  · intro F H hsz
    have h := hmom F H hsz
    simpa [completeHost_vac_eq] using h

/-! ## Section 3: Partite Transversal `(q × n, r)`-Packing Model -/

private lemma partiteBlockPts_card {q n : ℕ} (f : PartiteBlock q n) :
    (partiteBlockPts f).card = q := by
  unfold partiteBlockPts
  rw [Finset.card_image_of_injective _ (fun i j hij => congrArg Prod.fst hij),
    Finset.card_univ, Fintype.card_fin]

private lemma partiteBlockPts_inj {q n : ℕ} :
    Function.Injective (partiteBlockPts (q := q) (n := n)) := by
  intro f₁ f₂ hEq
  funext i
  have hmem : (i, f₁ i) ∈ partiteBlockPts f₂ := by
    rw [← hEq]
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  rcases Finset.mem_image.1 hmem with ⟨j, _, hj⟩
  have hji : j = i := congrArg Prod.fst hj
  subst hji
  exact (congrArg Prod.snd hj).symm

private noncomputable def partiteHost (q n r g : ℕ) :
    MatchingHostSpec (PartiteRes q n r) (PartiteBlock q n) where
  res f := Finset.univ.filter fun A : PartiteRes q n r => A.1 ⊆ partiteBlockPts f
  targets := Finset.univ
  conflicts := minGirthConflicts (partiteBlockPts (q := q) (n := n)) q r g

private lemma partiteRes_fst_inj {q n r : ℕ} (A : PartiteRes q n r) :
    Set.InjOn Prod.fst (A.1 : Set (Fin q × Fin n)) := by
  intro p₁ h1 p₂ h2 hEq
  exact A.2.2 p₁ h1 p₂ h2 hEq

private lemma partiteRes_proj_card {q n r : ℕ} (A : PartiteRes q n r) :
    (A.1.image Prod.fst).card = r := by
  rw [Finset.card_image_of_injOn (partiteRes_fst_inj A), A.2.1]

private lemma card_partiteRes (q n r : ℕ) :
    Fintype.card (PartiteRes q n r) = Nat.choose q r * n ^ r := by
  classical
  let proj : PartiteRes q n r → Finset (Fin q) := fun A => A.1.image Prod.fst
  let targets : Finset (Finset (Fin q)) := Finset.powersetCard r (Finset.univ : Finset (Fin q))
  have hmaps : ∀ A ∈ (Finset.univ : Finset (PartiteRes q n r)), proj A ∈ targets := fun A _ =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, partiteRes_proj_card A⟩
  have hfib : (Finset.univ : Finset (PartiteRes q n r)).card =
      ∑ I ∈ targets, ((Finset.univ : Finset (PartiteRes q n r)).filter (fun A => proj A = I)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber_card : ∀ I ∈ targets,
      ((Finset.univ : Finset (PartiteRes q n r)).filter (fun A => proj A = I)).card = n ^ r := by
    intro I hI
    have hIcard : I.card = r := (Finset.mem_powersetCard.1 hI).2
    let mkRes : ({i : Fin q // i ∈ I} → Fin n) → PartiteRes q n r := fun g =>
      let S : Finset (Fin q × Fin n) := I.attach.image (fun i => (i.1, g i))
      have hScard : S.card = r := by
        dsimp [S]
        rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h)),
          Finset.card_attach, hIcard]
      have hStrans : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁ = p₂ := by
        intro p₁ h1 p₂ h2 hfst
        rcases Finset.mem_image.1 h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨i₂, _, rfl⟩
        have hi : i₁ = i₂ := Subtype.ext hfst
        subst hi; rfl
      ⟨S, hScard, hStrans⟩
    have hbij : (Finset.univ : Finset ({i : Fin q // i ∈ I} → Fin n)).card =
        ((Finset.univ : Finset (PartiteRes q n r)).filter (fun A => proj A = I)).card := by
      refine Finset.card_bij (fun g _ => mkRes g) ?_ ?_ ?_
      · intro g _
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        ext i
        simp only [proj, mkRes, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact hj
        · intro hi; exact ⟨(i, g ⟨i, hi⟩), ⟨i, hi, rfl⟩, rfl⟩
      · intro g₁ _ g₂ _ hEq
        funext i
        have hmem : (i.1, g₁ i) ∈ (mkRes g₂).1 := by
          have h1 : (i.1, g₁ i) ∈ (mkRes g₁).1 :=
            Finset.mem_image.2 ⟨i, Finset.mem_attach _ _, rfl⟩
          rwa [hEq] at h1
        rcases Finset.mem_image.1 hmem with ⟨j, _, hj⟩
        have hji : j = i := Subtype.ext (congrArg Prod.fst hj)
        subst hji
        exact (congrArg Prod.snd hj).symm
      · intro A hA
        have hproj : A.1.image Prod.fst = I := (Finset.mem_filter.1 hA).2
        have hmem_img : ∀ i : {i : Fin q // i ∈ I}, ∃ p ∈ A.1, p.1 = i.1 := fun i =>
          Finset.mem_image.1 (by rw [hproj]; exact i.2)
        let g : {i : Fin q // i ∈ I} → Fin n := fun i => (Classical.choose (hmem_img i)).2
        refine ⟨g, Finset.mem_univ g, ?_⟩
        apply Subtype.ext
        ext ⟨i, x⟩
        simp only [mkRes, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨j, hj, hpair⟩
          have hji : j = i := congrArg Prod.fst hpair
          subst hji
          have hspec := Classical.choose_spec (hmem_img ⟨j, hj⟩)
          have hsnd : (Classical.choose (hmem_img ⟨j, hj⟩)).2 = x := congrArg Prod.snd hpair
          have hp_eq : Classical.choose (hmem_img ⟨j, hj⟩) = (j, x) :=
            Prod.ext hspec.2 hsnd
          exact hp_eq ▸ hspec.1
        · intro hmem
          have hiA : i ∈ A.1.image Prod.fst := Finset.mem_image.2 ⟨(i, x), hmem, rfl⟩
          have hiI : i ∈ I := hproj ▸ hiA
          refine ⟨i, hiI, ?_⟩
          refine Prod.ext rfl ?_
          dsimp [g]
          have hspec := Classical.choose_spec (hmem_img ⟨i, hiI⟩)
          exact congrArg Prod.snd (A.2.2 _ hspec.1 (i, x) hmem hspec.2)
    rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hIcard]
  rw [← Finset.card_univ, hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma partiteHost_vac_eq {q n r g : ℕ} (S : Finset (PartiteBlock q n)) :
    (partiteHost q n r g).vac S = partiteVac S := by
  ext A
  simp [MatchingHostSpec.vac, partiteVac, partiteHost]

private lemma partiteHost_disjoint_iff {q n r g : ℕ} (f₁ f₂ : PartiteBlock q n) :
    Disjoint ((partiteHost q n r g).res f₁) ((partiteHost q n r g).res f₂) ↔
      (partiteBlockPts f₁ ∩ partiteBlockPts f₂).card < r := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    by_contra hge
    push Not at hge
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
    have htrans : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ h1 p₂ h2 hfst
      have hp1 := Finset.mem_image.1 (Finset.inter_subset_left (hAsub h1))
      have hp2 := Finset.mem_image.1 (Finset.inter_subset_left (hAsub h2))
      rcases hp1 with ⟨i₁, _, rfl⟩
      rcases hp2 with ⟨i₂, _, rfl⟩
      have : i₁ = i₂ := hfst
      subst this; rfl
    have h1 : (⟨A, hAcard, htrans⟩ : PartiteRes q n r) ∈ (partiteHost q n r g).res f₁ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hAsub.trans Finset.inter_subset_left⟩
    have h2 : (⟨A, hAcard, htrans⟩ : PartiteRes q n r) ∈ (partiteHost q n r g).res f₂ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hAsub.trans Finset.inter_subset_right⟩
    exact hdisj h1 h2
  · intro hlt A h1 h2
    have hsub : A.1 ⊆ partiteBlockPts f₁ ∩ partiteBlockPts f₂ :=
      Finset.subset_inter (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have hle := Finset.card_le_card hsub
    rw [A.2.1] at hle
    omega

private lemma partiteHost_res_card {q n r g : ℕ} (f : PartiteBlock q n) :
    ((partiteHost q n r g).res f).card = Nat.choose q r := by
  have hbij : ((partiteHost q n r g).res f).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin q))).card := by
    refine Finset.card_bij (fun A _ => A.1.image Prod.fst) ?_ ?_ ?_
    · intro A _
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, partiteRes_proj_card A⟩
    · intro A₁ h1 A₂ h2 hEq
      have hsub1 : A₁.1 ⊆ partiteBlockPts f := (Finset.mem_filter.1 h1).2
      have hsub2 : A₂.1 ⊆ partiteBlockPts f := (Finset.mem_filter.1 h2).2
      apply Subtype.ext
      ext ⟨i, x⟩
      constructor
      · intro hmem
        have hf : x = f i := by
          rcases Finset.mem_image.1 (hsub1 hmem) with ⟨j, _, hj⟩
          have : j = i := congrArg Prod.fst hj
          subst this; exact (congrArg Prod.snd hj).symm
        have hi : i ∈ A₂.1.image Prod.fst := by
          rw [← hEq]; exact Finset.mem_image.2 ⟨(i, x), hmem, rfl⟩
        rcases Finset.mem_image.1 hi with ⟨⟨i', x'⟩, hmem', hi'⟩
        dsimp only at hi'; subst hi'
        have hf' : x' = f i' := by
          rcases Finset.mem_image.1 (hsub2 hmem') with ⟨j, _, hj⟩
          have : j = i' := congrArg Prod.fst hj
          subst this; exact (congrArg Prod.snd hj).symm
        rw [hf, ← hf']; exact hmem'
      · intro hmem
        have hf : x = f i := by
          rcases Finset.mem_image.1 (hsub2 hmem) with ⟨j, _, hj⟩
          have : j = i := congrArg Prod.fst hj
          subst this; exact (congrArg Prod.snd hj).symm
        have hi : i ∈ A₁.1.image Prod.fst := by
          rw [hEq]; exact Finset.mem_image.2 ⟨(i, x), hmem, rfl⟩
        rcases Finset.mem_image.1 hi with ⟨⟨i', x'⟩, hmem', hi'⟩
        dsimp only at hi'; subst hi'
        have hf' : x' = f i' := by
          rcases Finset.mem_image.1 (hsub1 hmem') with ⟨j, _, hj⟩
          have : j = i' := congrArg Prod.fst hj
          subst this; exact (congrArg Prod.snd hj).symm
        rw [hf, ← hf']; exact hmem'
    · intro I hI
      rcases Finset.mem_powersetCard.1 hI with ⟨_, hIcard⟩
      let S : Finset (Fin q × Fin n) := I.image (fun i => (i, f i))
      have hScard : S.card = r := by
        dsimp [S]
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), hIcard]
      have hStrans : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁ = p₂ := by
        intro p₁ h1 p₂ h2 hfst
        rcases Finset.mem_image.1 h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨i₂, _, rfl⟩
        have : i₁ = i₂ := hfst
        subst this; rfl
      refine ⟨⟨S, hScard, hStrans⟩, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨i, _, rfl⟩
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
      · ext i
        simp [S]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma partiteHost_resDeg {q n r g : ℕ} (A : PartiteRes q n r) :
    (partiteHost q n r g).resDeg A = n ^ (q - r) := by
  classical
  unfold MatchingHostSpec.resDeg MatchingHostSpec.assignsAt
  let I : Finset (Fin q) := A.1.image Prod.fst
  have hIcard : I.card = r := partiteRes_proj_card A
  have hsub_iff : ∀ f : PartiteBlock q n,
      A ∈ (partiteHost q n r g).res f ↔ ∀ p ∈ A.1, f p.1 = p.2 := by
    intro f
    simp only [partiteHost, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff,
      partiteBlockPts, Finset.mem_image]
    constructor
    · intro h p hp
      rcases h hp with ⟨j, hj⟩
      have hjp : j = p.1 := congrArg Prod.fst hj
      subst hjp
      exact congrArg Prod.snd hj
    · intro h p hp
      exact ⟨p.1, Prod.ext rfl (h p hp)⟩
  have hbij : (Finset.univ.filter (fun f : PartiteBlock q n => A ∈ (partiteHost q n r g).res f)).card =
      Fintype.card ({i : Fin q // i ∉ I} → Fin n) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f _ => fun i : {i : Fin q // i ∉ I} => f i.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ h1 f₂ h2 hEq
      have hf1 := (hsub_iff f₁).1 (Finset.mem_filter.1 h1).2
      have hf2 := (hsub_iff f₂).1 (Finset.mem_filter.1 h2).2
      funext i
      by_cases hi : i ∈ I
      · rcases Finset.mem_image.1 hi with ⟨p, hpA, rfl⟩
        rw [hf1 p hpA, hf2 p hpA]
      · exact congrFun hEq ⟨i, hi⟩
    · intro g _
      let f : PartiteBlock q n := fun i =>
        if hi : i ∈ I then (Classical.choose (Finset.mem_image.1 hi)).2 else g ⟨i, hi⟩
      refine ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsub_iff f).2 ?_⟩, ?_⟩
      · intro p hp
        have hi : p.1 ∈ I := Finset.mem_image.2 ⟨p, hp, rfl⟩
        simp only [f, hi, ↓reduceDIte]
        have hspec := Classical.choose_spec (Finset.mem_image.1 hi)
        exact congrArg Prod.snd (A.2.2 _ hspec.1 p hp hspec.2)
      · funext ⟨i, hi⟩
        simp only [f, hi, ↓reduceDIte]
  rw [hbij, Fintype.card_fun, Fintype.card_fin]
  have hcompl_card : Fintype.card {i : Fin q // i ∉ I} = q - r := by
    have h1 : Fintype.card {i : Fin q // i ∉ I} = (Finset.univ \ I).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hIcard]
  rw [hcompl_card]

private lemma partiteHost_codeg {q n r g : ℕ} (hrq : r < q) (hn : 1 ≤ n)
    {A₁ A₂ : PartiteRes q n r} (hne : A₁ ≠ A₂) :
    (partiteHost q n r g).codeg A₁ A₂ ≤ n ^ (q - r - 1) := by
  classical
  unfold MatchingHostSpec.codeg
  let S := Finset.univ.filter fun f : PartiteBlock q n =>
    A₁ ∈ (partiteHost q n r g).res f ∧ A₂ ∈ (partiteHost q n r g).res f
  change S.card ≤ n ^ (q - r - 1)
  by_cases hneS : S.Nonempty
  · rcases hneS with ⟨f₀, hf₀⟩
    rcases (Finset.mem_filter.1 hf₀).2 with ⟨h1₀, h2₀⟩
    let U := A₁.1 ∪ A₂.1
    have hUf₀ : U ⊆ partiteBlockPts f₀ :=
      Finset.union_subset (Finset.mem_filter.1 h1₀).2 (Finset.mem_filter.1 h2₀).2
    have hU_gt : r + 1 ≤ U.card := by
      have hnot_eq : A₁.1 ≠ U := by
        intro hEq
        have h2sub1 : A₂.1 ⊆ A₁.1 := by rw [hEq]; exact Finset.subset_union_right
        have hEq12 : A₂.1 = A₁.1 := Finset.eq_of_subset_of_card_le h2sub1 (by rw [A₁.2.1, A₂.2.1])
        exact hne (Subtype.ext hEq12.symm)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, hnot_eq⟩)
      have hUdef : U.card = (A₁.1 ∪ A₂.1).card := rfl
      rw [A₁.2.1] at hlt
      omega
    let I : Finset (Fin q) := U.image Prod.fst
    have hIcard : I.card = U.card := by
      refine Finset.card_image_of_injOn fun p₁ h1 p₂ h2 hfst => ?_
      rcases Finset.mem_image.1 (hUf₀ h1) with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.1 (hUf₀ h2) with ⟨i₂, _, rfl⟩
      have : i₁ = i₂ := hfst
      subst this; rfl
    have hle_fun : S.card ≤ Fintype.card ({i : Fin q // i ∉ I} → Fin n) := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun f => fun i : {i : Fin q // i ∉ I} => f i.1)
        (fun _ _ => Finset.mem_univ _) ?_
      intro f₁ hf1 f₂ hf2 hEq
      rcases (Finset.mem_filter.1 hf1).2 with ⟨h11, h12⟩
      rcases (Finset.mem_filter.1 hf2).2 with ⟨h21, h22⟩
      have hUf1 : U ⊆ partiteBlockPts f₁ :=
        Finset.union_subset (Finset.mem_filter.1 h11).2 (Finset.mem_filter.1 h12).2
      have hUf2 : U ⊆ partiteBlockPts f₂ :=
        Finset.union_subset (Finset.mem_filter.1 h21).2 (Finset.mem_filter.1 h22).2
      funext i
      by_cases hi : i ∈ I
      · rcases Finset.mem_image.1 hi with ⟨p, hpU, rfl⟩
        have h1 : f₁ p.1 = p.2 := by
          rcases Finset.mem_image.1 (hUf1 hpU) with ⟨j, _, hj⟩
          have : j = p.1 := congrArg Prod.fst hj
          subst this; exact congrArg Prod.snd hj
        have h2 : f₂ p.1 = p.2 := by
          rcases Finset.mem_image.1 (hUf2 hpU) with ⟨j, _, hj⟩
          have : j = p.1 := congrArg Prod.fst hj
          subst this; exact congrArg Prod.snd hj
        rw [h1, h2]
      · exact congrFun hEq ⟨i, hi⟩
    have hcompl_card : Fintype.card {i : Fin q // i ∉ I} = q - U.card := by
      have h1 : Fintype.card {i : Fin q // i ∉ I} = (Finset.univ \ I).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hIcard]
    rw [Fintype.card_fun, Fintype.card_fin, hcompl_card] at hle_fun
    exact hle_fun.trans (Nat.pow_le_pow_right hn (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hneS, Finset.card_empty]
    exact Nat.zero_le _

private theorem partite_design_law (hmeta : Theorem1MetaStmt.{0, 0})
    (q r g : ℕ) (γ η : ℝ) (hr : 2 ≤ r) (hrq : r < q) (hg : 2 ≤ g) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ (ξ θ : ℝ), 0 < ξ ∧ 0 < θ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N : ℕ := Nat.choose q r * n ^ r
      let D : ℕ := n ^ (q - r)
      let s : ℕ := Nat.choose q r
      ∃ μ : FinDist (Finset (PartiteBlock q n)),
        (∀ S, 0 < μ.prob S →
          IsPartitePacking r S ∧ HasPartiteGirthGt r g S ∧
          (1 - γ) * (N : ℝ) / (s : ℝ) ≤ (S.card : ℝ)) ∧
        (∀ (F : Finset (PartiteBlock q n)) (H : Finset (PartiteRes q n r)),
          F.card + H.card ≤ Nat.floor ((D : ℝ) ^ θ) →
          μ.probOf {S | F ⊆ S ∧ H ⊆ partiteVac S} ≤
            ((1 - ξ / 2) / (D : ℝ)) ^ F.card * η ^ H.card) := by
  let hp := designHostParams q r g hrq hg
  obtain ⟨ξ, θ, hξ, hθ, D_min, N_min, _hDmin1, _hNmin1, hcond⟩ :=
    exists_conditioned_design_law hmeta hp γ η hγ hη
  let u := q - r
  have hu : 1 ≤ u := by omega
  let c_u := designCu q r
  have hc_u_le : c_u ≤ 1 := designCu_le_one q r
  let n_K : ℕ := Nat.ceil ((designConstK q r g / c_u ^ g) ^ 2) + 1
  let n₀ : ℕ := max 1 (max D_min (max N_min n_K))
  refine ⟨ξ, θ, hξ, hθ, n₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hD_min_le : D_min ≤ n ^ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn |>.trans
      (Nat.le_self_pow (by omega) n)
  have hN_min_le : N_min ≤ Fintype.card (PartiteRes q n r) := by
    rw [card_partiteRes]
    have h1 : N_min ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have h2 : n ≤ n ^ r := Nat.le_self_pow (by omega) n
    have h3 : n ^ r ≤ Nat.choose q r * n ^ r :=
      Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_of_lt hrq))
    exact h1.trans (h2.trans h3)
  have hD_ge : c_u * (n : ℝ) ^ u ≤ ((n ^ u : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) u]
  have hn_large : (designConstK q r g / c_u ^ g) ^ 2 ≤ (n : ℝ) := by
    have : Nat.ceil ((designConstK q r g / c_u ^ g) ^ 2) ≤ n := by
      have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      dsimp [n_K] at this; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 this)
  have hHyp : (partiteHost q n r g).SatisfiesHypotheses hp (n ^ u) (n ^ u) :=
    pointDesign_satisfiesHypotheses hrq hg (partiteBlockPts (q := q) (n := n))
      partiteBlockPts_inj partiteBlockPts_card (partiteHost q n r g) rfl rfl
      (fun f₁ f₂ _ => partiteHost_disjoint_iff f₁ f₂)
      partiteHost_res_card
      partiteHost_resDeg
      (fun A₁ A₂ hne => partiteHost_codeg hrq hn1 hne)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_pos (by omega) hn1)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
      hn1 hD_ge hn_large
  obtain ⟨μ, hsupp, hmom⟩ := hcond (n ^ u) (partiteHost q n r g) hD_min_le hN_min_le
    hHyp partiteHost_resDeg partiteHost_res_card
  refine ⟨μ, ?_, ?_⟩
  · intro S hS
    obtain ⟨hcf, hcard⟩ := hsupp S hS
    have hpack : IsPartitePacking r S := fun f₁ h1 f₂ h2 hne =>
      (partiteHost_disjoint_iff f₁ f₂).1 (hcf.1 f₁ h1 f₂ h2 hne)
    have hgirth : HasPartiteGirthGt r g S :=
      (avoid_minGirthConflicts_iff (partiteBlockPts (q := q) (n := n)) q r g hpack).1 hcf.2
    rw [card_partiteRes] at hcard
    exact ⟨hpack, hgirth, hcard⟩
  · intro F H hsz
    have h := hmom F H hsz
    simpa [partiteHost_vac_eq] using h

end Designs

/-- **Theorem 5(a) (`thm:partial`(a))**: High-girth partial design laws with guaranteed packing
density `(1 - γ) N / s`, girth `> g`, and mixed inclusion/vacancy estimate `(1.4)`, for both
the complete model and the partite transversal model. -/
theorem theorem5a_designs (metaPkg : CFJM.Contracts.MetaTheoremPkg) : Theorem5aDesignStmt := by
  intro q r g γ η hr hrq hg hγ hη
  exact ⟨Designs.complete_design_law metaPkg.theorem1_meta_type0 q r g γ η hr hrq hg hγ hη,
    Designs.partite_design_law metaPkg.theorem1_meta_type0 q r g γ η hr hrq hg hγ hη⟩

end CFJM.DesignsAndBarriers
