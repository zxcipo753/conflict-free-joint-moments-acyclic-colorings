import CFJM.Nibble.Basic

namespace CFJM.Nibble

open scoped BigOperators
open CFJM.SpecGate CFJM.ProbTools CFJM.Contracts

noncomputable section

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
variable (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)

local notation "𝒞" => augConflicts H cal.hp D

def SetAgreesBall (x : Assign) (r : ℕ) (A B : Finset Assign) : Prop :=
  ∀ y ∈ H.assignBall x r, y ∈ A ↔ y ∈ B

private theorem near_previous {x y z : Assign} {i s : ℕ} (hs : s < i)
    (hy : y ∈ H.assignBall x 2) (hz : z ∈ H.assignBall y (2 * (s + 1))) :
    z ∈ H.assignBall x (2 * (i + 1)) :=
  assignBall_mono H x (show 2 + 2 * (s + 1) ≤ 2 * (i + 1) by omega)
    (assignBall_trans H hy hz)

theorem activeFactorsAt_congr {x : Assign} {A B : Finset Assign}
    (hab : SetAgreesBall H x 2 A B) :
    activeFactorsAt H 𝒞 A x = activeFactorsAt H 𝒞 B x := by
  ext h
  cases h with
  | inl v => simp only [mem_activeFactorsAt_inl_iff]
  | inr C =>
    simp only [mem_activeFactorsAt_inr_iff]
    constructor
    · rintro ⟨hc, hA, hx⟩
      exact ⟨hc, fun ⦃y⦄ hy => (hab y (mem_assignBall_two_of_augConflict H hc hx hy)).mp (hA hy), hx⟩
    · rintro ⟨hc, hB, hx⟩
      exact ⟨hc, fun ⦃y⦄ hy => (hab y (mem_assignBall_two_of_augConflict H hc hx hy)).mpr (hB hy), hx⟩

private theorem factorMembers_congr {x : Assign} {A B : Finset Assign} {h : Factor Res Assign}
    (hh : h ∈ activeFactorsAt H 𝒞 A x) (hab : SetAgreesBall H x 2 A B) :
    factorMembers H A h = factorMembers H B h := by
  ext y
  cases h with
  | inl v =>
    have hx := (mem_activeFactorsAt_inl_iff H _ A x v).mp hh
    by_cases hy : v ∈ H.res y
    · simpa only [mem_factorMembers_inl_iff, hy, and_true] using
        hab y (mem_assignBall_two_of_res H hx hy)
    · simp only [mem_factorMembers_inl_iff, hy, and_false]
  | inr C =>
    obtain ⟨hc, _, hx⟩ := (mem_activeFactorsAt_inr_iff H _ A x C).mp hh
    by_cases hy : y ∈ C
    · simpa only [mem_factorMembers_inr_iff, hy, true_and] using
        hab y (mem_assignBall_two_of_augConflict H hc hx hy)
    · simp only [mem_factorMembers_inr_iff, hy, false_and]

theorem passProb_congr {x : Assign} {A B : Finset Assign} {i : ℕ} {h : Factor Res Assign}
    (hh : h ∈ activeFactorsAt H 𝒞 A x) (hab : SetAgreesBall H x 2 A B)
    (hw : ∀ y ∈ H.assignBall x 2, ∀ h', ∀ s < i,
      wProb H 𝒞 cal D A s y h' = wProb H 𝒞 cal D B s y h') :
    passProb H 𝒞 cal D A i h x = passProb H 𝒞 cal D B i h x := by
  have hm := factorMembers_congr H cal D hh hab
  have hz (u : Assign) (hu : u ∈ (factorMembers H A h).erase x) :
      zProb H 𝒞 cal D A i u h = zProb H 𝒞 cal D B i u h := by
    unfold zProb
    apply congrArg (cal.μ D + ·)
    exact Finset.sum_congr rfl fun s _ =>
      hw u (mem_assignBall_two_of_factor H hh (Finset.mem_of_mem_erase hu)) h s.val s.isLt
  cases h with
  | inl v =>
    simp only [passProb, ← hm]
    exact Finset.prod_congr rfl fun u hu => congrArg (1 - ·) (hz u hu)
  | inr C =>
    simp only [passProb, ← hm]
    exact congrArg (1 - ·) (Finset.prod_congr rfl hz)

private theorem aProb_congr_of_pass {x : Assign} {A B : Finset Assign} {i : ℕ}
    (ha : activeFactorsAt H 𝒞 A x = activeFactorsAt H 𝒞 B x)
    (hp : ∀ h ∈ activeFactorsAt H 𝒞 A x,
      passProb H 𝒞 cal D A i h x = passProb H 𝒞 cal D B i h x) :
    aProb H 𝒞 cal D A i x = aProb H 𝒞 cal D B i x := by
  have hb : bProb H 𝒞 cal D A i x = bProb H 𝒞 cal D B i x := by
    unfold bProb
    rw [← ha]
    exact Finset.prod_congr rfl hp
  simp only [aProb, hb]

theorem wProb_dependsOn_assignBall {A B : Finset Assign} (i : ℕ) (x : Assign)
    (h : Factor Res Assign) (hab : SetAgreesBall H x (2 * (i + 1)) A B) :
    wProb H 𝒞 cal D A i x h = wProb H 𝒞 cal D B i x h := by
  induction i using Nat.strong_induction_on generalizing x h with
  | h i ih =>
    have h₂ : SetAgreesBall H x 2 A B := fun y hy =>
      hab y (assignBall_mono H x (show 2 ≤ 2 * (i + 1) by omega) hy)
    have ha := activeFactorsAt_congr H cal D h₂
    have hp (f : Factor Res Assign) (hf : f ∈ activeFactorsAt H 𝒞 A x) :=
      passProb_congr H cal D (i := i) hf h₂ fun y hy g s hs =>
        ih s hs y g fun z hz => hab z (near_previous H hs hy hz)
    rw [wProb_eq_unfold H _ cal D A, wProb_eq_unfold H _ cal D B,
      aProb_congr_of_pass H cal D ha hp]
    apply congrArg (fun p : ℝ => cal.μ D * aProb H 𝒞 cal D B i x * p)
    rw [← ha]
    exact Finset.prod_congr rfl fun f hf => hp f (Finset.mem_of_mem_erase hf)

theorem aProb_dependsOn_assignBall {A B : Finset Assign} (i : ℕ) (x : Assign)
    (hab : SetAgreesBall H x (2 * (i + 1)) A B) :
    aProb H 𝒞 cal D A i x = aProb H 𝒞 cal D B i x := by
  have h₂ : SetAgreesBall H x 2 A B := fun y hy =>
    hab y (assignBall_mono H x (show 2 ≤ 2 * (i + 1) by omega) hy)
  apply aProb_congr_of_pass H cal D (activeFactorsAt_congr H cal D h₂)
  intro f hf
  exact passProb_congr H cal D hf h₂ fun y hy g s hs =>
    wProb_dependsOn_assignBall H cal D s y g fun z hz => hab z (near_previous H hs hy hz)

theorem aProbClamped_dependsOn_assignBall {A B : Finset Assign} (i : ℕ) (x : Assign)
    (hab : SetAgreesBall H x (2 * (i + 1)) A B) :
    aProbClamped H 𝒞 cal D A i x = aProbClamped H 𝒞 cal D B i x :=
  congrArg (max 0) (aProb_dependsOn_assignBall H cal D i x hab)

irreducible_def rKeep (cal : MetaCalendar) : ℕ := 2 * cal.R + cal.rPrune

theorem rKeep_eq (cal : MetaCalendar) : rKeep cal = 2 * cal.R + cal.rPrune :=
  rKeep_def cal

irreducible_def keepBall (cal : MetaCalendar) (x : Assign) : Finset Assign :=
  H.assignBall x (rKeep cal)

theorem keepBall_eq (cal : MetaCalendar) (x : Assign) :
    keepBall H cal x = H.assignBall x (rKeep cal) :=
  keepBall_def H cal x

abbrev LocalAssignSample (cal : MetaCalendar) (x : Assign) :=
  {y : Assign // y ∈ keepBall H cal x} → Bool

def restrictAssignSample (cal : MetaCalendar) (x : Assign) (s : Assign → Bool) :
    LocalAssignSample H cal x :=
  fun y => s y.1

def extendAssignSample (cal : MetaCalendar) (x : Assign) (sl : LocalAssignSample H cal x) :
    Assign → Bool :=
  fun y => if hy : y ∈ keepBall H cal x then sl ⟨y, hy⟩ else false

def aLocal (x : Assign) (sl : LocalAssignSample H cal x) (i : Fin cal.R) : ℝ :=
  aProbClamped H 𝒞 cal D (prunedSet H cal D (extendAssignSample H cal x sl)) i.val x

theorem aLocal_nonneg (x : Assign) (sl : LocalAssignSample H cal x) (i : Fin cal.R) :
    0 ≤ aLocal H cal D x sl i := aProbClamped_nonneg H _ cal D _ _ _

theorem aLocal_le_one (x : Assign) (sl : LocalAssignSample H cal x) (i : Fin cal.R) :
    aLocal H cal D x sl i ≤ 1 := aProbClamped_le_one H _ cal D _ _ _

private theorem mem_keepBall_of_trans {x y z : Assign} {r₁ r₂ : ℕ}
    (hr : r₁ + r₂ ≤ rKeep cal) (hy : y ∈ H.assignBall x r₁) (hz : z ∈ H.assignBall y r₂) :
    z ∈ keepBall H cal x := by
  rw [keepBall_eq]
  exact assignBall_mono H x hr (assignBall_trans H hy hz)

private theorem prunedSet_dependsOn_of_le (prun : PruningPkg) {r : ℕ} (hr : cal.rPrune ≤ r)
    (x : Assign) (s₁ s₂ : Assign → Bool)
    (h : ∀ y ∈ H.assignBall x r, s₁ y = s₂ y) :
    x ∈ prunedSet H cal D s₁ ↔ x ∈ prunedSet H cal D s₂ := by
  have hdep := prun.prunedSet_dependsOn H cal D x s₁ s₂
  generalize cal.rPrune = r₀ at hdep hr
  exact hdep fun y hy => h y (assignBall_mono H x hr hy)

theorem aLocal_eq_aProbClamped (prun : PruningPkg) (s : Assign → Bool) (x : Assign)
    (i : Fin cal.R) :
    aLocal H cal D x (restrictAssignSample H cal x s) i =
      aProbClamped H 𝒞 cal D (prunedSet H cal D s) i.val x := by
  apply aProbClamped_dependsOn_assignBall
  intro y hy
  have hdep := prun.prunedSet_dependsOn H cal D y (extendAssignSample H cal x (restrictAssignSample H cal x s)) s
  have hle : 2 * (i.val + 1) + cal.rPrune ≤ rKeep cal := by
    rw [rKeep_eq]
    have := i.isLt
    omega
  generalize cal.rPrune = r₀ at hdep hle
  refine hdep fun z hz => ?_
  have hm : z ∈ keepBall H cal x := mem_keepBall_of_trans H cal hle hy hz
  simp [extendAssignSample, restrictAssignSample, hm]

abbrev AssignTape (x : Assign) : Type :=
  Bool × Option (Fin cal.R) × (LocalAssignSample H cal x → Fin cal.R → Bool)

def tapeSampleFn (ω : ∀ x, AssignTape H cal x) : Assign → Bool := fun x => (ω x).1

def tapeRawFn (ω : ∀ x, AssignTape H cal x) : Assign → Option (Fin cal.R) := fun x => (ω x).2.1

def tapeKeepFn (ω : ∀ x, AssignTape H cal x) : Assign → Fin cal.R → Bool :=
  fun x => (ω x).2.2 (restrictAssignSample H cal x (tapeSampleFn H cal ω))

def keepLocalDist (x : Assign) (sl : LocalAssignSample H cal x) :
    FinDist (Fin cal.R → Bool) :=
  prodDist fun i => FinDist.bernoulli (aLocal H cal D x sl i)
    (aLocal_nonneg H cal D x sl i) (aLocal_le_one H cal D x sl i)

variable {D} {Q : ℕ}

private abbrev RawKeep (x : Assign) :=
  Option (Fin cal.R) × (LocalAssignSample H cal x → Fin cal.R → Bool)

private def rawKeepDist (hKd : cal.K ≤ cal.d D) (x : Assign) : FinDist (RawKeep H cal x) :=
  (rawTimeDist cal hKd).prod (prodDist (keepLocalDist H cal D x))

def assignTapeDist (hD : 1 ≤ D) (hDQ : D ≤ Q) (hKd : cal.K ≤ cal.d D) (x : Assign) :
    FinDist (AssignTape H cal x) :=
  (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prod
    (rawKeepDist H cal hKd x)

/-- Coordinatewise images of independent tapes still have a product distribution. -/
private theorem map_prod_bool {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ x, Fintype (α x)] (d : ∀ x, FinDist (α x)) (f : ∀ x, α x → Bool) :
    (prodDist d).map (fun ω x => f x (ω x)) = prodDist (fun x => (d x).map (f x)) := by
  classical
  apply finDist_ext
  intro m
  simp only [FinDist.map, Finset.sum_filter, prodDist_prob]
  rw [Fintype.prod_sum (fun x a => if f x a = m x then (d x).prob a else 0)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases he : (fun x => f x (ω x)) = m
  · have hx (x : ι) : f x (ω x) = m x := congrFun he x
    rw [ite_eq_left he]
    exact Finset.prod_congr rfl fun x _ => (ite_eq_left (hx x)).symm
  · obtain ⟨x, hx⟩ : ∃ x, f x (ω x) ≠ m x := by
      by_contra! hall
      exact he (funext hall)
    rw [ite_eq_right he]
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

private def tapeMark (x : Assign) (t : AssignTape H cal x) : Bool := t.1 && t.2.1.isSome

private theorem tapeMark_law (hD : 1 ≤ D) (hDQ : D ≤ Q) (hKd : cal.K ≤ cal.d D) (x : Assign) :
    (assignTapeDist H cal hD hDQ hKd x).map (tapeMark H cal x) =
      FinDist.bernoulli ((cal.K : ℝ) / Q) (cal.K_div_Q_nonneg Q) (cal.K_div_Q_le_one hD hDQ hKd) := by
  let μ := (assignTapeDist H cal hD hDQ hKd x).map (tapeMark H cal x)
  have ht : μ.prob true = (cal.K : ℝ) / Q := by
    have hset : tapeMark H cal x ⁻¹' ({true} : Set Bool) =
        ({true} : Set Bool) ×ˢ {rk : RawKeep H cal x | rk.1.isSome} := by
      ext t
      simp [tapeMark]
    have hfst : (rawKeepDist H cal hKd x).probOf {rk : RawKeep H cal x | rk.1.isSome} =
        (cal.K : ℝ) / cal.d D := by
      rw [rawKeepDist]
      exact (FinDist.prod_probOf_fst (rawTimeDist cal hKd) _
        {t : Option (Fin cal.R) | t.isSome}).trans (rawTimeDist_probOf_isSome_eq_div cal hKd)
    calc
      μ.prob true = μ.probOf {true} := by simp [FinDist.probOf]
      _ = cal.pEdge D Q * ((cal.K : ℝ) / cal.d D) := by
        rw [FinDist.map_probOf, hset, assignTapeDist, FinDist.prod_probOf_prod,
          FinDist.bernoulli_probOf_true, hfst]
      _ = _ := by
        have hd : (cal.d D : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cal.K_pos.trans hKd))).ne'
        unfold MetaCalendar.pEdge
        have hQ : (Q : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hD.trans hDQ))).ne'
        field_simp [hd, hQ]
  apply finDist_ext
  intro b
  cases b with
  | true => exact ht
  | false =>
    change μ.prob false = 1 - (cal.K : ℝ) / Q
    have hsum := μ.sum_eq_one
    rw [Fintype.sum_bool] at hsum
    linarith

theorem assignTape_mark_marginal (hD : 1 ≤ D) (hDQ : D ≤ Q) (hKd : cal.K ≤ cal.d D)
    (E : Set (Assign → Bool)) :
    (prodDist (assignTapeDist H cal hD hDQ hKd)).probOf
        {ω | (fun x => tapeSampleFn H cal ω x && (tapeRawFn H cal ω x).isSome) ∈ E} =
      (constBernoulliProd ((cal.K : ℝ) / Q) (cal.K_div_Q_nonneg Q)
        (cal.K_div_Q_le_one hD hDQ hKd)).probOf E := by
  let d := assignTapeDist H cal hD hDQ hKd
  change (prodDist d).probOf ((fun ω x => tapeMark H cal x (ω x)) ⁻¹' E) = _
  rw [← FinDist.map_probOf, map_prod_bool]
  simp only [d, tapeMark_law, constBernoulliProd]

private def tapeSplitEquiv :
    (∀ x, AssignTape H cal x) ≃ (Assign → Bool) × (∀ x, RawKeep H cal x) where
  toFun ω := (tapeSampleFn H cal ω, fun x => (ω x).2)
  invFun q x := (q.1 x, q.2 x)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tapeDist_split (hD : 1 ≤ D) (hDQ : D ≤ Q) (hKd : cal.K ≤ cal.d D) :
    prodDist (assignTapeDist H cal hD hDQ hKd) =
      FinDist.mapEquiv (tapeSplitEquiv H cal).symm
        ((sampleDist cal hD hDQ).prod (prodDist (rawKeepDist H cal hKd))) := by
  apply finDist_ext
  intro ω
  change (∏ x : Assign,
    (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prob
      (ω x).1 * (rawKeepDist H cal hKd x).prob (ω x).2) = _
  exact Finset.prod_mul_distrib

private abbrev Unused (s : Assign → Bool) (x : Assign) :=
  {sl : LocalAssignSample H cal x // sl ≠ restrictAssignSample H cal x s}

private def rkSplitEquiv (s : Assign → Bool) :
    (∀ x, RawKeep H cal x) ≃
      (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) ×
        (∀ x, Unused H cal s x → Fin cal.R → Bool) where
  toFun rk := (fun x => ((rk x).1, (rk x).2 (restrictAssignSample H cal x s)),
    fun x sl => (rk x).2 sl.1)
  invFun p x := ((p.1 x).1, fun sl =>
    if he : sl = restrictAssignSample H cal x s then (p.1 x).2 else p.2 x ⟨sl, he⟩)
  left_inv rk := by
    funext x
    apply Prod.ext
    · rfl
    · funext sl
      dsimp only
      split_ifs with he
      · subst sl
        rfl
      · rfl
  right_inv p := by
    apply Prod.ext
    · funext x
      apply Prod.ext
      · rfl
      · simp
    · funext x sl
      simp [sl.property]

private def unusedKeepDist (s : Assign → Bool) :
    FinDist (∀ x, Unused H cal s x → Fin cal.R → Bool) :=
  prodDist fun x => prodDist fun sl : Unused H cal s x => keepLocalDist H cal D x sl.val

private theorem condAllDist_eq_mapEquiv (prun : PruningPkg) (hKd : cal.K ≤ cal.d D)
    (s : Assign → Bool) :
    prodDist (rawKeepDist H cal hKd) =
      FinDist.mapEquiv (rkSplitEquiv H cal s).symm
        ((nibbleCondDist H 𝒞 cal hKd (prunedSet H cal D s)).prod
          (unusedKeepDist H cal (D := D) s)) := by
  classical
  apply finDist_ext
  intro rk
  let sl₀ (x : Assign) : LocalAssignSample H cal x := restrictAssignSample H cal x s
  let w (x : Assign) (sl : LocalAssignSample H cal x) :=
    (keepLocalDist H cal D x sl).prob ((rk x).2 sl)
  have hkeep (x : Assign) :
      (∏ sl, w x sl) = w x (sl₀ x) * ∏ sl : Unused H cal s x, w x sl.val := by
    rw [← Finset.mul_prod_erase Finset.univ (w x) (Finset.mem_univ (sl₀ x))]
    apply congrArg (w x (sl₀ x) * ·)
    rw [← Finset.prod_coe_sort]
    let e : {sl // sl ∈ Finset.univ.erase (sl₀ x)} ≃ Unused H cal s x :=
      Equiv.subtypeEquivRight fun sl => by simp [sl₀]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  have hcond (x : Assign) :
      (prodDist fun i : Fin cal.R =>
        FinDist.bernoulli (aProbClamped H 𝒞 cal D (prunedSet H cal D s) i.val x)
          (aProbClamped_nonneg H 𝒞 cal D _ _ _) (aProbClamped_le_one H 𝒞 cal D _ _ _)).prob
        ((rk x).2 (sl₀ x)) = w x (sl₀ x) := by
    unfold w keepLocalDist
    simp only [prodDist_prob]
    apply Finset.prod_congr rfl
    intro i _
    have he := aLocal_eq_aProbClamped H cal D prun s x i
    cases ((rk x).2 (sl₀ x) i) <;> simp [FinDist.bernoulli, sl₀, he]
  have hn : (nibbleCondDist H 𝒞 cal hKd (prunedSet H cal D s)).prob
        ((rkSplitEquiv H cal s rk).1) =
      ∏ x, (rawTimeDist cal hKd).prob (rk x).1 * w x (sl₀ x) := by
    unfold nibbleCondDist
    rw [prodDist_prob]
    exact Finset.prod_congr rfl fun x _ => congrArg ((rawTimeDist cal hKd).prob (rk x).1 * ·)
      (hcond x)
  rw [FinDist.mapEquiv_prob, Equiv.symm_symm, FinDist.prod_prob, hn]
  change (∏ x, (rawTimeDist cal hKd).prob (rk x).1 * ∏ sl, w x sl) =
    (∏ x, (rawTimeDist cal hKd).prob (rk x).1 * w x (sl₀ x)) *
      ∏ x, ∏ sl : Unused H cal s x, w x sl.val
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => by rw [hkeep, mul_assoc]

theorem assignTape_fubini_sample (prun : PruningPkg) (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (hKd : cal.K ≤ cal.d D)
    (E : (Assign → Bool) → (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) → Prop) :
    (prodDist (assignTapeDist H cal hD hDQ hKd)).probOf
        {ω | E (tapeSampleFn H cal ω) (fun x => (tapeRawFn H cal ω x, tapeKeepFn H cal ω x))} =
      ∑ s : Assign → Bool, (sampleDist cal hD hDQ).prob s *
        (nibbleCondDist H 𝒞 cal hKd (prunedSet H cal D s)).probOf {rk | E s rk} := by
  rw [tapeDist_split H cal hD hDQ hKd, FinDist.mapEquiv_probOf, FinDist.prod_probOf_fubini]
  refine Finset.sum_congr rfl fun s _ => congrArg ((sampleDist cal hD hDQ).prob s * ·) ?_
  change (prodDist (rawKeepDist H cal hKd)).probOf
    {rk | (rkSplitEquiv H cal s rk).1 ∈ {a | E s a}} = _
  rw [condAllDist_eq_mapEquiv H cal prun hKd s, FinDist.mapEquiv_probOf]
  have he : (rkSplitEquiv H cal s).symm ⁻¹' {rk | (rkSplitEquiv H cal s rk).1 ∈ {a | E s a}} =
      {p | p.1 ∈ {a | E s a}} := by
    ext p
    simp
  rw [he, FinDist.prod_probOf_fst]

theorem assignTape_fubini_sample_only (prun : PruningPkg) (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (hKd : cal.K ≤ cal.d D) (P : (Assign → Bool) → Prop) :
    (prodDist (assignTapeDist H cal hD hDQ hKd)).probOf {ω | P (tapeSampleFn H cal ω)} =
      (sampleDist cal hD hDQ).probOf {s | P s} := by
  classical
  rw [assignTape_fubini_sample H cal prun hD hDQ hKd (fun s _ => P s)]
  unfold FinDist.probOf
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : P s
  · simp [hs, FinDist.sum_eq_one]
  · simp [hs]

theorem sampleDist_probOf_all_true (hD : 1 ≤ D) (hDQ : D ≤ Q) (F : Finset Assign) :
    (sampleDist cal hD hDQ).probOf {s | ∀ x ∈ F, s x = true} = cal.pEdge D Q ^ F.card := by
  let d := fun _ : Assign =>
    FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)
  let A : Set (Assign → Bool) := {s | ∀ x ∈ F, s x = true}
  have he := prodDist_probOf_not_all_true d F
  change (prodDist d).probOf Aᶜ = _ at he
  rw [FinDist.probOf_compl] at he
  simp only [d, FinDist.bernoulli_prob_true, Finset.prod_const] at he
  change (prodDist d).probOf A = _
  linarith

variable (D)

section Selection

variable {R : ℕ} {A B : Finset Assign}
variable {raw₁ raw₂ : Assign → Option (Fin R)} {keep₁ keep₂ : Assign → Fin R → Bool}

def InputsAgree (x : Assign) (r : ℕ) (A B : Finset Assign)
    (raw₁ raw₂ : Assign → Option (Fin R)) (keep₁ keep₂ : Assign → Fin R → Bool) : Prop :=
  ∀ y ∈ H.assignBall x r, (y ∈ A ↔ y ∈ B) ∧ raw₁ y = raw₂ y ∧ ∀ s, keep₁ y s = keep₂ y s

private theorem factorPasses_congr {i : ℕ} {x : Assign} {f : Factor Res Assign}
    (hf : f ∈ activeFactorsAt H 𝒞 A x)
    (ha : InputsAgree H x 2 A B raw₁ raw₂ keep₁ keep₂)
    (hw : ∀ y ∈ H.assignBall x 2, ∀ s : Fin i,
      willing H 𝒞 A raw₁ keep₁ s.val y f = willing H 𝒞 B raw₂ keep₂ s.val y f) :
    factorPassesAt H 𝒞 A raw₁ keep₁ i x f = true ↔
      factorPassesAt H 𝒞 B raw₂ keep₂ i x f = true := by
  have hm := factorMembers_congr H cal D hf (fun y hy => (ha y hy).1)
  have hsig (y : Assign) (hy : y ∈ (factorMembers H A f).erase x) :
      signalsAt H 𝒞 A raw₁ keep₁ i y f = false ↔ signalsAt H 𝒞 B raw₂ keep₂ i y f = false := by
    have hb := mem_assignBall_two_of_factor H hf (Finset.mem_of_mem_erase hy)
    rw [Bool.eq_false_iff, Bool.eq_false_iff]
    apply not_congr
    simp only [signalsAt_eq_true_iff, (ha y hb).2.1, hw y hb]
  simp only [factorPassesAt_eq_true_iff]
  cases f with
  | inl v =>
    change (∀ y ∈ (factorMembers H A (.inl v)).erase x, _) ↔
      (∀ y ∈ (factorMembers H B (.inl v)).erase x, _)
    rw [← hm]
    exact forall₂_congr hsig
  | inr C =>
    change (∃ y ∈ (factorMembers H A (.inr C)).erase x, _) ↔
      (∃ y ∈ (factorMembers H B (.inr C)).erase x, _)
    rw [← hm]
    exact exists_congr fun y => and_congr_right (hsig y)

theorem willing_dependsOn_inputs (i : ℕ) (x : Assign) (h : Factor Res Assign)
    (ha : InputsAgree H x (2 * (i + 1)) A B raw₁ raw₂ keep₁ keep₂) :
    willing H 𝒞 A raw₁ keep₁ i x h = willing H 𝒞 B raw₂ keep₂ i x h := by
  induction i using Nat.strong_induction_on generalizing x h with
  | h i ih =>
    have h₂ : InputsAgree H x 2 A B raw₁ raw₂ keep₁ keep₂ := fun y hy =>
      ha y (assignBall_mono H x (show 2 ≤ 2 * (i + 1) by omega) hy)
    have hx := h₂ x (mem_assignBall_self H x 2)
    have hact := activeFactorsAt_congr H cal D (fun y hy => (h₂ y hy).1)
    apply Bool.eq_iff_iff.mpr
    simp only [willing_eq_true_iff, hx.1, hx.2.1, hx.2.2, ← hact]
    refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => forall₂_congr fun f hf => ?_
    exact factorPasses_congr H cal D (Finset.mem_of_mem_erase hf) h₂ fun y hy s =>
      ih s.val s.isLt y f fun z hz => ha z (near_previous H s.isLt hy hz)

theorem selectedAt_dependsOn_inputs (i : ℕ) (x : Assign)
    (ha : InputsAgree H x (2 * (i + 1)) A B raw₁ raw₂ keep₁ keep₂) :
    selectedAt H 𝒞 A raw₁ keep₁ i x = selectedAt H 𝒞 B raw₂ keep₂ i x := by
  have h₂ : InputsAgree H x 2 A B raw₁ raw₂ keep₁ keep₂ := fun y hy =>
    ha y (assignBall_mono H x (show 2 ≤ 2 * (i + 1) by omega) hy)
  have hx := h₂ x (mem_assignBall_self H x 2)
  have hact := activeFactorsAt_congr H cal D (fun y hy => (h₂ y hy).1)
  apply Bool.eq_iff_iff.mpr
  simp only [selectedAt_eq_true_iff, hx.1, hx.2.1, hx.2.2, ← hact]
  refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun f hf => ?_
  exact factorPasses_congr H cal D hf h₂ fun y hy s =>
    willing_dependsOn_inputs H cal D s.val y f fun z hz => ha z (near_previous H s.isLt hy hz)

theorem selectedBy_dependsOn_inputs (k : ℕ) (hk : k ≤ cal.R) (x : Assign)
    (ha : InputsAgree H x (2 * cal.R) A B raw₁ raw₂ keep₁ keep₂) :
    selectedBy H 𝒞 A raw₁ keep₁ k x ↔ selectedBy H 𝒞 B raw₂ keep₂ k x := by
  unfold selectedBy
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have he := selectedAt_dependsOn_inputs H cal D (A := A) (B := B)
    (raw₁ := raw₁) (raw₂ := raw₂) (keep₁ := keep₁) (keep₂ := keep₂) i x fun y hy =>
      ha y (assignBall_mono H x (show 2 * (i + 1) ≤ 2 * cal.R by omega) hy)
  rw [he]

end Selection

private theorem keep_radius_le : 2 * cal.R + rKeep cal ≤ cal.rLoc := by
  rw [rKeep_eq]
  unfold MetaCalendar.rPrune MetaCalendar.rLoc MetaCalendar.t
  omega

private theorem nibbleMatching_tape_dependsOn_of_le (prun : PruningPkg) (i : ℕ) (hi : i ≤ cal.R)
    (x : Assign) (r : ℕ) (hr : 2 * cal.R + rKeep cal ≤ r) :
    EventDependsOn
      {ω | x ∈ nibbleMatching H 𝒞 (prunedSet H cal D (tapeSampleFn H cal ω))
        (tapeRawFn H cal ω) (tapeKeepFn H cal ω) i} (H.assignBall x r) := by
  intro ω₁ ω₂ hω
  simp only [Set.mem_ofPred_eq, mem_nibbleMatching_iff]
  apply selectedBy_dependsOn_inputs H cal D i hi x
  intro y hy
  have hlocal (z : Assign) (hz : z ∈ keepBall H cal y) : ω₁ z = ω₂ z := by
    rw [keepBall_eq] at hz
    exact hω z (assignBall_mono H x hr (assignBall_trans H hy hz))
  have hs (z : Assign) (hz : z ∈ keepBall H cal y) :
      tapeSampleFn H cal ω₁ z = tapeSampleFn H cal ω₂ z := congrArg Prod.fst (hlocal z hz)
  have hy_self : y ∈ keepBall H cal y := by
    rw [keepBall_eq]
    exact mem_assignBall_self H y (rKeep cal)
  have he := hlocal y hy_self
  have hpr : y ∈ prunedSet H cal D (tapeSampleFn H cal ω₁) ↔
      y ∈ prunedSet H cal D (tapeSampleFn H cal ω₂) := by
    apply prunedSet_dependsOn_of_le H cal D prun (r := rKeep cal) (by rw [rKeep_eq]; omega)
    intro z hz
    have hzk : z ∈ keepBall H cal y := by
      rw [keepBall_eq]
      exact hz
    exact hs z hzk
  refine ⟨hpr, congrArg (fun t => t.2.1) he, ?_⟩
  have hrest : restrictAssignSample H cal y (tapeSampleFn H cal ω₁) =
      restrictAssignSample H cal y (tapeSampleFn H cal ω₂) := funext fun z => hs z.val z.property
  intro j
  simp only [tapeKeepFn, he, hrest]

theorem nibbleMatching_tape_dependsOn (prun : PruningPkg) (i : ℕ) (hi : i ≤ cal.R) (x : Assign) :
    EventDependsOn
      {ω | x ∈ nibbleMatching H 𝒞 (prunedSet H cal D (tapeSampleFn H cal ω))
        (tapeRawFn H cal ω) (tapeKeepFn H cal ω) i} (H.assignBall x cal.rLoc) :=
  nibbleMatching_tape_dependsOn_of_le H cal D prun i hi x cal.rLoc (keep_radius_le cal)

private theorem goodDeg_tape_dependsOn_of_le (prun : PruningPkg) (Q : ℕ) (v : Res)
    (r : ℕ) (hr : cal.rPrune ≤ r) :
    EventDependsOn
      {ω | |(resDegIn H (prunedSet H cal D (tapeSampleFn H cal ω)) v : ℝ) -
        (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)| ≤ cal.ζ * (cal.d D : ℝ)}
      (H.resBall v r) := by
  intro ω₁ ω₂ hω
  have hmem (x : Assign) (hv : v ∈ H.res x) :
      x ∈ prunedSet H cal D (tapeSampleFn H cal ω₁) ↔
        x ∈ prunedSet H cal D (tapeSampleFn H cal ω₂) := by
    apply prunedSet_dependsOn_of_le H cal D prun hr
    intro y hy
    have hx : x ∈ H.assignsAt v := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv⟩
    have hy' : y ∈ H.resBall v r := by
      unfold MatchingHostSpec.resBall
      exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
    exact congrArg Prod.fst (hω y hy')
  have hdeg : resDegIn H (prunedSet H cal D (tapeSampleFn H cal ω₁)) v =
      resDegIn H (prunedSet H cal D (tapeSampleFn H cal ω₂)) v := by
    unfold resDegIn
    apply congrArg Finset.card
    ext x
    by_cases hv : v ∈ H.res x
    · simp only [Finset.mem_filter, hv, and_true]
      exact hmem x hv
    · simp only [Finset.mem_filter, hv, and_false]
  simp only [Set.mem_ofPred_eq, hdeg]

theorem goodDeg_tape_dependsOn (prun : PruningPkg) (Q : ℕ) (v : Res) :
    EventDependsOn
      {ω | |(resDegIn H (prunedSet H cal D (tapeSampleFn H cal ω)) v : ℝ) -
        (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)| ≤ cal.ζ * (cal.d D : ℝ)}
      (H.resBall v cal.rLoc) :=
  goodDeg_tape_dependsOn_of_le H cal D prun Q v cal.rLoc (by
    unfold MetaCalendar.rPrune MetaCalendar.rLoc
    omega)

end

noncomputable section

def mkNibbleProcess (prun : PruningPkg) (cal : MetaCalendar)
    (D Q : ℕ) (hD : 1 ≤ D) (hDQ : D ≤ Q) (hKd : cal.K ≤ cal.d D)
    {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q) :
    NibbleProcess cal D Q hD hDQ hKd H where
  Tape := AssignTape H cal
  instF := fun _ => inferInstance
  dist := assignTapeDist H cal hD hDQ hKd
  tapeSample := tapeSampleFn H cal
  tapeRaw := tapeRawFn H cal
  tapeKeep := tapeKeepFn H cal
  mark_marginal := assignTape_mark_marginal H cal hD hDQ hKd
  fubini_sample := assignTape_fubini_sample H cal prun hD hDQ hKd
  M_zero := fun _ => nibbleMatching_zero H _ _ _ _
  M_mono := fun i _ _ => nibbleMatching_mono H _ _ _ _ (Nat.le_succ i)
  M_conflictFree := fun i _ _ => nibbleMatching_isConflictFree H hHyp _ _ _ i
  M_selected_marked := by
    intro i ω _ x hx
    have hs := nibbleMatching_subset_S H _ _ _ _ i hx
    have hm := (prun.prunedSet_isPrunedHost H cal D (tapeSampleFn H cal ω)).1 hs
    obtain ⟨j, _, hj⟩ := (mem_nibbleMatching_iff H _ _ _ _ i x).mp hx
    obtain ⟨_, _, hr, _, _⟩ := (selectedAt_eq_true_iff H _ _ _ _ j x).mp hj
    exact ⟨(Finset.mem_filter.mp hm).2, by rw [hr]; rfl⟩
  M_dependsOn := nibbleMatching_tape_dependsOn H cal D prun
  goodDeg_dependsOn := goodDeg_tape_dependsOn H cal D prun Q

end

end CFJM.Nibble
