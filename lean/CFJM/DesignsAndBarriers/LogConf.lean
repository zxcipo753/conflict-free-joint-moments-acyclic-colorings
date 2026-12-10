import CFJM.Contracts
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Compatible witness records and simultaneous logarithmic tails -/

namespace CFJM.DesignsAndBarriers

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.ProbTools

private def recordOf {A : Type*} [DecidableEq A] {W : Finset A} {m : ℕ}
    (f : Fin m ↪ {x // x ∈ W}) : Finset A :=
  Finset.univ.image fun i => (f i).1

/-- Sum the mass of ordered tuples one extension at a time. A zero-mass prefix contributes
nothing when its extensions also have zero mass. -/
private lemma prefix_mass_bound {A : Type*} [DecidableEq A] (W : Finset A) (k₀ : ℕ)
    (mass : Finset A → ℝ) (B : ℝ) (hB : 0 ≤ B) (hempty : mass ∅ ≤ 1)
    (step : ∀ R ⊆ W, R.card < k₀ → ∑ w ∈ W \ R, mass (insert w R) ≤ mass R * B) :
    ∀ m ≤ k₀, (∑ f : Fin m ↪ {w // w ∈ W}, mass (recordOf f)) ≤ B ^ m := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    let : Unique (Fin 0 ↪ {w // w ∈ W}) :=
      { default := Function.Embedding.ofIsEmpty
        uniq := fun f => by ext j; exact Fin.elim0 j }
    rw [Fintype.sum_unique]
    simpa [recordOf] using hempty
  | succ m ih =>
    intro hm
    let R_of : (Fin m ↪ {w // w ∈ W}) → Finset A :=
      fun g => Finset.univ.image fun j : Fin m => (g j).1
    let e : (Fin (m + 1) ↪ {w // w ∈ W}) ≃
        Σ g : Fin m ↪ {w // w ∈ W}, {w : A // w ∈ W \ R_of g} :=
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
    have hrec (f : Fin (m+1) ↪ {w // w ∈ W}) :
        recordOf f = insert (e f).2.1 (R_of (e f).1) := by
      ext x
      simp only [recordOf, R_of, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, e]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun j hj => Or.inr ⟨j,hj⟩) i hi
        exact fun h => Or.inl h.symm
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨Fin.last m, rfl⟩
        · exact ⟨i.castSucc, hi⟩
    calc
      _ = ∑ g : Fin m ↪ {w // w ∈ W}, ∑ w ∈ W \ R_of g, mass (insert w (R_of g)) := by
        rw [Fintype.sum_equiv e _ (fun z => mass (insert z.2.1 (R_of z.1)))
          (fun f => congrArg mass (hrec f)), Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_coe_sort (W \ R_of g) (fun w => mass (insert w (R_of g)))
      _ ≤ ∑ g : Fin m ↪ {w // w ∈ W}, mass (recordOf g) * B := by
        refine Finset.sum_le_sum fun g _ => step (R_of g) ?_ ?_
        · intro w hw
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hw
          exact (g i).2
        · dsimp [R_of]
          rw [Finset.card_image_of_injective _ (fun a b h => g.injective (Subtype.ext h)),
            Finset.card_univ, Fintype.card_fin]
          omega
      _ = (∑ g : Fin m ↪ {w // w ∈ W}, mass (recordOf g)) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ B ^ (m+1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) hB

private lemma card_union_new {α : Type*} [DecidableEq α] (P S : Finset α) : (S ∪ P).card = P.card + (S \ P).card := by
  rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint disjoint_sdiff_self_right]

/-- Corollary 9.1, for any downward-closed class of compatible records containing
every record with positive probability. Its extension condition sums only compatible children. -/
theorem compatible_log_conf
    {Block Res : Type*} [Fintype Block] [DecidableEq Block] [Fintype Res] [DecidableEq Res]
    (vac : Finset Block → Finset Res) (μ : FinDist (Finset Block))
    (D : ℕ) (p_des η θ B : ℝ) (k₀ : ℕ) (W : Finset (ConfigWitness Block Res))
    (ok : Finset (ConfigWitness Block Res) → Prop)
    (down : ∀ {R T}, R ⊆ T → ok T → ok R)
    (realized : ∀ R S, 0 < μ.prob S →
      (∀ w ∈ R, w.blocks ⊆ S ∧ w.holes ⊆ vac S) → ok R)
    (hp : 0 < p_des) (hη : 0 < η) (hB : 0 < B)
    (hWsize : ∀ w ∈ W, w.blocks.card + w.holes.card ≤ Nat.floor ((Real.log (D : ℝ)) ^ 2))
    (hkL : k₀ * Nat.floor ((Real.log (D : ℝ)) ^ 2) ≤ Nat.floor ((D : ℝ) ^ θ))
    (hlaw : ∀ (F : Finset Block) (H : Finset Res),
      F.card + H.card ≤ Nat.floor ((D : ℝ) ^ θ) →
      μ.probOf {S | F ⊆ S ∧ H ⊆ vac S} ≤ p_des ^ F.card * η ^ H.card)
    (hext : ∀ R ⊆ W, R.card < k₀ → ok R →
      ∑ w ∈ (W \ R).filter (fun w => ok (insert w R)),
        p_des ^ (w.blocks \ R.biUnion ConfigWitness.blocks).card *
        η ^ (w.holes \ R.biUnion ConfigWitness.holes).card ≤ B) :
    μ.probOf {S | (k₀ : ℝ) + 10 * B ≤
      ((W.filter (fun w => w.blocks ⊆ S ∧ w.holes ⊆ vac S)).card : ℝ)} ≤
      ((10 : ℝ)⁻¹) ^ k₀ := by
  classical
  let E : ConfigWitness Block Res → Finset Block → Prop :=
    fun w S => w.blocks ⊆ S ∧ w.holes ⊆ vac S
  let weight (R : Finset (ConfigWitness Block Res)) :=
    p_des ^ (R.biUnion ConfigWitness.blocks).card * η ^ (R.biUnion ConfigWitness.holes).card
  let mass (R : Finset (ConfigWitness Block Res)) := if ok R then weight R else 0
  have weight_step (R : Finset (ConfigWitness Block Res)) (w : ConfigWitness Block Res) :
      weight (insert w R) = weight R * (p_des ^ (w.blocks \ R.biUnion ConfigWitness.blocks).card *
        η ^ (w.holes \ R.biUnion ConfigWitness.holes).card) := by
    simp only [weight, Finset.biUnion_insert, card_union_new, pow_add]
    ring
  have tree := prefix_mass_bound W k₀ mass B hB.le (by
    by_cases ho : ok ∅ <;> simp [mass, weight, ho]) (by
    intro R hR hk
    by_cases ho : ok R
    · calc
        _ = ∑ w ∈ (W \ R).filter (fun w => ok (insert w R)), weight (insert w R) := by
          simp [Finset.sum_filter, mass]
        _ = weight R * ∑ w ∈ (W \ R).filter (fun w => ok (insert w R)),
              p_des ^ (w.blocks \ R.biUnion ConfigWitness.blocks).card *
              η ^ (w.holes \ R.biUnion ConfigWitness.holes).card := by
          simp only [weight_step, Finset.mul_sum]
        _ ≤ mass R * B := by
          simp [mass, ho]
          exact mul_le_mul_of_nonneg_left (hext R hR hk ho) (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hη.le _))
    · have hno (w : ConfigWitness Block Res) : ¬ ok (insert w R) :=
        fun h => ho (down (Finset.subset_insert _ _) h)
      simp [mass, ho, hno]) k₀ le_rfl
  have hexp_le : μ.expect (fun S => ((countPred W E S).descFactorial k₀ : ℝ)) ≤ B ^ k₀ := by
    have hEq :
        (fun S => ((countPred W E S).descFactorial k₀ : ℝ)) =
        fun S => ∑ f : Fin k₀ ↪ {w // w ∈ W}, FinDist.ind {S' | ∀ j, E (f j).1 S'} S := by
      ext S
      exact descFactorial_card_filter_eq_sum W E k₀ S
    rw [hEq, μ.expect_sum]
    apply le_trans _ tree
    refine Finset.sum_le_sum fun f _ => ?_
    rw [μ.expect_ind]
    by_cases hok : ok (recordOf f)
    · simp [mass, hok]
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
      have hb : (recordOf f).biUnion ConfigWitness.blocks = Ff := by ext x; simp [recordOf,Ff]
      have hh : (recordOf f).biUnion ConfigWitness.holes = Hf := by ext x; simp [recordOf,Hf]
      simpa only [weight, hb, hh] using hlaw Ff Hf hcard_le
    · simp [mass, hok]
      by_contra! hpos
      obtain ⟨S, hS, hμ⟩ := μ.exists_mem_of_probOf_pos hpos
      apply hok (realized (recordOf f) S hμ ?_)
      rintro w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hw
      exact hS j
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

/-- The earlier unrestricted-extension interface follows by declaring every record compatible. -/
theorem corollary8_log_conf : Corollary8LogConfStmt := by
  intro Block Res _ _ _ _ vac μ D p η θ B k W hp hη _ _ hB _ hW hsize hlaw hext
  apply compatible_log_conf vac μ D p η θ B k W (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) hp hη hB hW hsize hlaw
  intro R hR hk _
  simpa using hext R hR hk

/-- A union over any polynomial number of roots, lengths and witness families. The index
enumerates their triples and no independence between the events is required. -/
theorem polynomial_family_tail (K : ℕ) :
    ∀ᶠ D : ℕ in Filter.atTop, ∀ {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
      (I : Finset ι) (events : ι → Set Ω) (k : ℕ),
      I.card ≤ D ^ K → 2 * (Real.log (D : ℝ)) ^ 3 ≤ (k : ℝ) →
      (∀ i ∈ I, μ.probOf (events i) ≤ ((10:ℝ)⁻¹) ^ k) →
      μ.probOf (⋃ i ∈ I, events i) ≤ (10:ℝ) ^ (-(Real.log (D : ℝ)) ^ 3) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((K : ℝ)+1)
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with D hL hD
  intro Ω ι _ μ I events k hc hk hprob
  change (K : ℝ)+1 ≤ Real.log (D : ℝ) at hL
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let x := Real.log (D : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hten : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hx3 : (K : ℝ) * x ≤ x ^ 3 := by
    have hK : (K : ℝ) ≤ x := by dsimp [x]; linarith
    calc
      _ ≤ x*x := mul_le_mul_of_nonneg_right hK (by linarith)
      _ ≤ x^3 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have hpow : (D : ℝ)^K ≤ (10 : ℝ) ^ (x ^ 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10)]
    apply Real.exp_le_exp.mpr
    change x * (K : ℝ) ≤ Real.log 10 * x ^ 3
    nlinarith [mul_nonneg (sub_nonneg.mpr hten) (pow_nonneg (show 0 ≤ x by linarith) 3)]
  calc
    _ ≤ ∑ i ∈ I, μ.probOf (events i) := μ.probOf_biUnion_le I events
    _ ≤ ∑ _i ∈ I, ((10:ℝ)⁻¹)^k := Finset.sum_le_sum hprob
    _ = (I.card:ℝ) * ((10:ℝ)⁻¹)^k := by simp
    _ ≤ (10:ℝ)^(x^3) * ((10:ℝ)⁻¹)^k :=
      mul_le_mul_of_nonneg_right ((show (I.card:ℝ) ≤ (D:ℝ)^K by exact_mod_cast hc).trans hpow) (by positivity)
    _ = (10:ℝ)^(x^3 - (k:ℝ)) := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<10), Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    _ ≤ (10:ℝ)^(-x^3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change 2*x^3 ≤ _ at hk; linarith)

end CFJM.DesignsAndBarriers
