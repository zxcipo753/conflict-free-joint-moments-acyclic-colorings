import CFJM.Contracts

/-!
# Corollary 8.1 (`cor:ext`): Rooted Logarithmic Configurations

Under the mixed inclusion/vacancy law `(1.5)` for configurations of size at most
`⌊(log D)^2⌋`, any family `W` of witnesses whose unused completion weight from any
record of size `< k₀` is at most `B` satisfies
`Pr(X ≥ k₀ + 10 * B) ≤ 10⁻¹ ^ k₀`.
-/

namespace CFJM.DesignsAndBarriers

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools

private lemma sum_embed_union_weight_le
    {Block Res : Type*} [Fintype Block] [DecidableEq Block] [Fintype Res] [DecidableEq Res]
    (p_des η B : ℝ) (k₀ : ℕ) (W : Finset (ConfigWitness Block Res))
    (hp : 0 ≤ p_des) (hη : 0 ≤ η)
    (hext : ∀ R : Finset (ConfigWitness Block Res), R ⊆ W → R.card < k₀ →
      let P : Finset Block := R.biUnion ConfigWitness.blocks
      let V : Finset Res := R.biUnion ConfigWitness.holes
      ∑ w ∈ W \ R, p_des ^ (w.blocks \ P).card * η ^ (w.holes \ V).card ≤ B) :
    ∀ m : ℕ, m ≤ k₀ →
      ∑ f : Fin m ↪ {w // w ∈ W},
        p_des ^ ((Finset.univ.biUnion fun j : Fin m => (f j).1.blocks).card) *
        η ^ ((Finset.univ.biUnion fun j : Fin m => (f j).1.holes).card) ≤
      B ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    have : Unique (Fin 0 ↪ {w // w ∈ W}) :=
      { default := Function.Embedding.ofIsEmpty
        uniq := fun f => by ext j; exact Fin.elim0 j }
    rw [Fintype.sum_unique]
    simp
  | succ m ih =>
    intro hm
    have hm_lt : m < k₀ := Nat.lt_of_succ_le hm
    have ih' := ih (Nat.le_of_succ_le hm)
    let R_of : (Fin m ↪ {w // w ∈ W}) → Finset (ConfigWitness Block Res) :=
      fun g => Finset.univ.image fun j : Fin m => (g j).1
    let e : (Fin (m + 1) ↪ {w // w ∈ W}) ≃
        Σ g : Fin m ↪ {w // w ∈ W}, {w : ConfigWitness Block Res // w ∈ W \ R_of g} :=
      { toFun := fun f =>
          let g : Fin m ↪ {w // w ∈ W} :=
            ⟨fun j => f j.castSucc, fun a b h => Fin.castSucc_inj.1 (f.injective h)⟩
          let w := (f (Fin.last m)).1
          have hw : w ∈ W \ R_of g := by
            refine Finset.mem_sdiff.2 ⟨(f (Fin.last m)).2, ?_⟩
            intro hmem
            rcases Finset.mem_image.1 hmem with ⟨j, _, hj⟩
            have hsub : f j.castSucc = f (Fin.last m) := Subtype.ext hj
            have hfin := f.injective hsub
            exact Fin.castSucc_ne_last j hfin
          ⟨g, ⟨w, hw⟩⟩
        invFun := fun ⟨g, ⟨w, hw⟩⟩ =>
          ⟨Fin.lastCases ⟨w, (Finset.mem_sdiff.1 hw).1⟩ (fun j => g j), by
            intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
            · intro _; rfl
            · intro h
              exfalso
              have hw_not : w ∉ R_of g := (Finset.mem_sdiff.1 hw).2
              apply hw_not
              refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩
              have hval := congrArg Subtype.val h
              simpa using hval.symm
            · intro h
              exfalso
              have hw_not : w ∉ R_of g := (Finset.mem_sdiff.1 hw).2
              apply hw_not
              refine Finset.mem_image.2 ⟨i, Finset.mem_univ i, ?_⟩
              have hval := congrArg Subtype.val h
              simpa using hval
            · intro h
              simp only [Fin.lastCases_castSucc] at h
              exact congrArg Fin.castSucc (g.injective h)⟩
        left_inv := fun f => by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp
          · simp; rfl
        right_inv := fun ⟨g, ⟨w, hw⟩⟩ => by
          dsimp only
          let f0 : Fin (m + 1) → {w // w ∈ W} :=
            Fin.lastCases ⟨w, (Finset.mem_sdiff.1 hw).1⟩ (fun j => g j)
          have hcast : ∀ j : Fin m, f0 j.castSucc = g j := fun j => Fin.lastCases_castSucc j
          have hlast : f0 (Fin.last m) = ⟨w, (Finset.mem_sdiff.1 hw).1⟩ := Fin.lastCases_last
          refine Sigma.ext (by ext j; exact congrArg Subtype.val (hcast j)) ?_
          refine (Subtype.heq_iff_coe_eq (fun x => ?_)).2 ?_
          · have hR : R_of (⟨fun j => f0 j.castSucc,
                fun a b h => g.injective ((hcast a).symm.trans (h.trans (hcast b)))⟩ : Fin m ↪ {w // w ∈ W}) = R_of g := by
              congr 1; ext j; exact congrArg Subtype.val (hcast j)
            exact iff_of_eq (congrArg (fun S => x ∈ W \ S) hR)
          · exact congrArg Subtype.val hlast }
    have hsum_eq :
        (∑ f : Fin (m + 1) ↪ {w // w ∈ W},
          p_des ^ ((Finset.univ.biUnion fun j : Fin (m + 1) => (f j).1.blocks).card) *
          η ^ ((Finset.univ.biUnion fun j : Fin (m + 1) => (f j).1.holes).card)) =
        ∑ g : Fin m ↪ {w // w ∈ W},
          (p_des ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.blocks).card) *
           η ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.holes).card)) *
          (∑ w ∈ W \ R_of g,
            p_des ^ (w.blocks \ ((R_of g).biUnion ConfigWitness.blocks)).card *
            η ^ (w.holes \ ((R_of g).biUnion ConfigWitness.holes)).card) := by
      rw [Fintype.sum_equiv e _ (fun p =>
        let g := p.1
        let w := p.2.1
        let P := (R_of g).biUnion ConfigWitness.blocks
        let V := (R_of g).biUnion ConfigWitness.holes
        (p_des ^ P.card * η ^ V.card) *
          (p_des ^ (w.blocks \ P).card * η ^ (w.holes \ V).card))]
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hP_eq : (R_of g).biUnion ConfigWitness.blocks =
            Finset.univ.biUnion (fun j : Fin m => (g j).1.blocks) := by
          ext x
          simp [R_of]
        have hV_eq : (R_of g).biUnion ConfigWitness.holes =
            Finset.univ.biUnion (fun j : Fin m => (g j).1.holes) := by
          ext x
          simp [R_of]
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (W \ R_of g)]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only
        rw [hP_eq, hV_eq]
      · intro f
        let g := (e f).1
        let w := (e f).2.1
        let P := (R_of g).biUnion ConfigWitness.blocks
        let V := (R_of g).biUnion ConfigWitness.holes
        have hFb :
            (Finset.univ.biUnion fun j : Fin (m + 1) => (f j).1.blocks) = P ∪ w.blocks := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, P, R_of,
            Finset.mem_image, e, g, w]
          constructor
          · rintro ⟨j, hj⟩
            refine Fin.lastCases ?_ (fun i => ?_) j hj
            · intro hlast; exact Or.inr hlast
            · intro hi; exact Or.inl ⟨(f i.castSucc).1, ⟨i, rfl⟩, hi⟩
          · rintro (⟨u, ⟨i, rfl⟩, hu⟩ | hw_mem)
            · exact ⟨i.castSucc, hu⟩
            · exact ⟨Fin.last m, hw_mem⟩
        have hVh :
            (Finset.univ.biUnion fun j : Fin (m + 1) => (f j).1.holes) = V ∪ w.holes := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, V, R_of,
            Finset.mem_image, e, g, w]
          constructor
          · rintro ⟨j, hj⟩
            refine Fin.lastCases ?_ (fun i => ?_) j hj
            · intro hlast; exact Or.inr hlast
            · intro hi; exact Or.inl ⟨(f i.castSucc).1, ⟨i, rfl⟩, hi⟩
          · rintro (⟨u, ⟨i, rfl⟩, hu⟩ | hw_mem)
            · exact ⟨i.castSucc, hu⟩
            · exact ⟨Fin.last m, hw_mem⟩
        have hcardF : (P ∪ w.blocks).card = P.card + (w.blocks \ P).card := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
        have hcardV : (V ∪ w.holes).card = V.card + (w.holes \ V).card := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
        change p_des ^ (Finset.univ.biUnion fun j : Fin (m + 1) => (f j).1.blocks).card *
            η ^ (Finset.univ.biUnion fun j : Fin (m + 1) => (f j).1.holes).card =
          (p_des ^ P.card * η ^ V.card) *
            (p_des ^ (w.blocks \ P).card * η ^ (w.holes \ V).card)
        rw [hFb, hVh, hcardF, hcardV, pow_add, pow_add]
        ring
    rw [hsum_eq]
    calc
      ∑ g : Fin m ↪ {w // w ∈ W},
          (p_des ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.blocks).card) *
           η ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.holes).card)) *
          (∑ w ∈ W \ R_of g,
            p_des ^ (w.blocks \ ((R_of g).biUnion ConfigWitness.blocks)).card *
            η ^ (w.holes \ ((R_of g).biUnion ConfigWitness.holes)).card)
        ≤ ∑ g : Fin m ↪ {w // w ∈ W},
            (p_des ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.blocks).card) *
             η ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.holes).card)) * B := by
          refine Finset.sum_le_sum fun g _ => ?_
          have hsub : R_of g ⊆ W := by
            intro w hw
            rcases Finset.mem_image.1 hw with ⟨j, _, rfl⟩
            exact (g j).2
          have hcardR : (R_of g).card = m := by
            dsimp [R_of]
            rw [Finset.card_image_of_injective _ (fun a b h => g.injective (Subtype.ext h)),
              Finset.card_univ, Fintype.card_fin]
          have hnn : 0 ≤ p_des ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.blocks).card) *
              η ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.holes).card) :=
            mul_nonneg (pow_nonneg hp _) (pow_nonneg hη _)
          exact mul_le_mul_of_nonneg_left (hext (R_of g) hsub (hcardR ▸ hm_lt)) hnn
      _ = (∑ g : Fin m ↪ {w // w ∈ W},
            p_des ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.blocks).card) *
            η ^ ((Finset.univ.biUnion fun j : Fin m => (g j).1.holes).card)) * B :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ B ^ m * B := mul_le_mul_of_nonneg_right ih' (by
          have h0 := hext ∅ (Finset.empty_subset W) (by simp; omega)
          have hnn : 0 ≤ ∑ w ∈ W \ ∅,
              p_des ^ (w.blocks \ (∅ : Finset (ConfigWitness Block Res)).biUnion ConfigWitness.blocks).card *
              η ^ (w.holes \ (∅ : Finset (ConfigWitness Block Res)).biUnion ConfigWitness.holes).card :=
            Finset.sum_nonneg fun w _ => mul_nonneg (pow_nonneg hp _) (pow_nonneg hη _)
          exact hnn.trans h0)
      _ = B ^ (m + 1) := by rw [pow_succ]

/-- **Corollary 8.1 (`cor:ext`)**: Rooted logarithmic configurations under the mixed law `(1.5)`. -/
theorem corollary8_log_conf : Corollary8LogConfStmt := by
  intro Block Res _ _ _ _ vac μ D p_des η θ B k₀ W hp hη hη1 hθ hB hk₀ hWsize hkL hlaw hext
  let E : ConfigWitness Block Res → Finset Block → Prop :=
    fun w S => w.blocks ⊆ S ∧ w.holes ⊆ vac S
  have hexp_le : μ.expect (fun S => ((countPred W E S).descFactorial k₀ : ℝ)) ≤ B ^ k₀ := by
    have hEq :
        (fun S => ((countPred W E S).descFactorial k₀ : ℝ)) =
        fun S => ∑ f : Fin k₀ ↪ {w // w ∈ W}, FinDist.ind {S' | ∀ j, E (f j).1 S'} S := by
      ext S
      exact descFactorial_card_filter_eq_sum W E k₀ S
    rw [hEq, μ.expect_sum]
    calc
      ∑ f : Fin k₀ ↪ {w // w ∈ W}, μ.expect (FinDist.ind {S' | ∀ j, E (f j).1 S'})
        = ∑ f : Fin k₀ ↪ {w // w ∈ W}, μ.probOf {S' | ∀ j, E (f j).1 S'} :=
          Finset.sum_congr rfl fun f _ => μ.expect_ind _
      _ ≤ ∑ f : Fin k₀ ↪ {w // w ∈ W},
            p_des ^ ((Finset.univ.biUnion fun j : Fin k₀ => (f j).1.blocks).card) *
            η ^ ((Finset.univ.biUnion fun j : Fin k₀ => (f j).1.holes).card) := by
          refine Finset.sum_le_sum fun f _ => ?_
          let Ff : Finset Block := Finset.univ.biUnion fun j : Fin k₀ => (f j).1.blocks
          let Hf : Finset Res := Finset.univ.biUnion fun j : Fin k₀ => (f j).1.holes
          have hev : {S' | ∀ j, E (f j).1 S'} = {S' | Ff ⊆ S' ∧ Hf ⊆ vac S'} := by
            ext S'
            simp [E, Ff, Hf, forall_and]
          rw [hev]
          have hcard_le : Ff.card + Hf.card ≤ Nat.floor ((D : ℝ) ^ θ) := by
            have hF : Ff.card ≤ ∑ j : Fin k₀, (f j).1.blocks.card := Finset.card_biUnion_le
            have hH : Hf.card ≤ ∑ j : Fin k₀, (f j).1.holes.card := Finset.card_biUnion_le
            have hsum : ∑ j : Fin k₀, ((f j).1.blocks.card + (f j).1.holes.card) ≤
                k₀ * Nat.floor ((Real.log (D : ℝ)) ^ 2) := by
              calc
                ∑ j : Fin k₀, ((f j).1.blocks.card + (f j).1.holes.card)
                  ≤ ∑ _j : Fin k₀, Nat.floor ((Real.log (D : ℝ)) ^ 2) :=
                    Finset.sum_le_sum fun j _ => hWsize (f j).1 (f j).2
                _ = k₀ * Nat.floor ((Real.log (D : ℝ)) ^ 2) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [Finset.sum_add_distrib] at hsum
            exact (Nat.add_le_add hF hH).trans (hsum.trans hkL)
          exact hlaw Ff Hf hcard_le
      _ ≤ B ^ k₀ :=
          sum_embed_union_weight_le p_des η B k₀ W hp.le hη.le hext k₀ le_rfl
  have hlt : (k₀ : ℝ) < (k₀ : ℝ) + 10 * B := by linarith
  have htail := probOf_ge_le_expect_descFactorial_div μ (countPred W E) k₀ hexp_le hlt
  have hsub_eq : (k₀ : ℝ) + 10 * B - (k₀ : ℝ) = 10 * B := by ring
  rw [hsub_eq] at htail
  have hdiv : B ^ k₀ / (10 * B) ^ k₀ = ((10 : ℝ)⁻¹) ^ k₀ := by
    rw [mul_pow, inv_pow]
    have hBne : B ^ k₀ ≠ 0 := pow_ne_zero k₀ hB.ne'
    field_simp [hBne]
  rw [hdiv] at htail
  have hcount : ∀ S, countPred W E S =
      (W.filter (fun w => w.blocks ⊆ S ∧ w.holes ⊆ vac S)).card := by
    intro S
    unfold countPred
    congr 1
    ext w
    simp [E]
  simpa [hcount] using htail

end CFJM.DesignsAndBarriers
