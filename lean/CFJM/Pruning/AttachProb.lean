import CFJM.Pruning.AttachProp

/-!
# Single-Step Probability Induction for `AttachProp`

Proves `probOf_attachProp_le` via 16 standalone per-branch counting lemmas, uniformly for any
finite distribution `μ` and marginal upper bound `π ≥ 0` with `1 ≤ Q * π`.
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section ProbHelpers

private lemma rpow_neg_le_one {D : ℕ} (hD : 1 ≤ D) {e : ℝ} (he : 0 ≤ e) :
    (D : ℝ) ^ (-e) ≤ 1 := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith : -e ≤ 0)
  simpa using h

private lemma rpow_neg_le_rpow_neg {D : ℕ} (hD : 1 ≤ D) {a b : ℝ} (hab : b ≤ a) :
    (D : ℝ) ^ (-a) ≤ (D : ℝ) ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD) (by linarith)

private lemma D_pow_rpow_mul_pi_pow {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    {π : ℝ} (hπ0 : 0 ≤ π) (n : ℕ) {e : ℝ} :
    (D : ℝ) ^ ((n : ℝ) - e) * π ^ n ≤ ((Q : ℝ) * π) ^ n * (D : ℝ) ^ (-e) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsplit : (D : ℝ) ^ ((n : ℝ) - e) = (D : ℝ) ^ n * (D : ℝ) ^ (-e) := by
    rw [sub_eq_add_neg, Real.rpow_add hDpos, Real.rpow_natCast]
  rw [hsplit]
  have hDπ : (D : ℝ) * π ≤ (Q : ℝ) * π := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hDQ) hπ0
  calc
    (D : ℝ) ^ n * (D : ℝ) ^ (-e) * π ^ n
        = ((D : ℝ) * π) ^ n * (D : ℝ) ^ (-e) := by rw [mul_pow]; ring
    _ ≤ ((Q : ℝ) * π) ^ n * (D : ℝ) ^ (-e) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hDpos.le hπ0) hDπ n)
          (Real.rpow_nonneg hDpos.le _)

private lemma card_union_of_inter_eq {α : Type*} [DecidableEq α] {S C P : Finset α}
    (h : C ∩ S = P) : (S ∪ C).card = S.card + (C.card - P.card) := by
  have h1 := Finset.card_union_add_card_inter S C
  rw [Finset.inter_comm, h] at h1
  have hle : P.card ≤ C.card := h ▸ Finset.card_le_card Finset.inter_subset_left
  omega

private lemma probOf_biUnion_bound {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (E : ι → Set Ω) {C B : ℝ}
    (hcard : (s.card : ℝ) ≤ C) (hB0 : 0 ≤ B) (hB : ∀ i ∈ s, μ.probOf (E i) ≤ B) :
    μ.probOf (⋃ i ∈ s, E i) ≤ C * B := by
  calc
    μ.probOf (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.probOf (E i) := μ.probOf_biUnion_le s E
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * B := mul_le_mul_of_nonneg_right hcard hB0

private lemma probOf_and_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (P : Prop) (Q : Ω → Prop) {B : ℝ} (hB0 : 0 ≤ B) (h : P → μ.probOf {u | Q u} ≤ B) :
    μ.probOf {u | P ∧ Q u} ≤ B := by
  by_cases hP : P
  · exact (μ.probOf_mono (fun _ hu => hu.2)).trans (h hP)
  · have hemp : {u : Ω | P ∧ Q u} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hu => hP hu.1
    rw [hemp, μ.probOf_empty]
    exact hB0

private lemma probOf_pair_next_le {Assign : Type} [Fintype Assign] [DecidableEq Assign]
    (μ : FinDist (Assign → Bool)) (S : Finset Assign) (cur z : Assign)
    (hcurS : cur ∈ S) (Next : Finset Assign → Assign → Bool → (Assign → Bool) → Prop)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hih : ∀ z' ∈ insert z S, z ∉ S → μ.probOf {u | Next (insert z S) z' false u} ≤ B) :
    μ.probOf (⋃ z' ∈ ({cur, z} : Finset Assign), {u | z ∉ S ∧ Next (insert z S) z' false u}) ≤
      2 * B := by
  have hpair : (({cur, z} : Finset Assign).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  refine probOf_biUnion_bound μ ({cur, z} : Finset Assign) _ hpair hB0 fun z' hz' => ?_
  refine probOf_and_le μ (z ∉ S) (fun u => Next (insert z S) z' false u) hB0 fun hzS => ?_
  have hw' : z' ∈ insert z S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
    rcases hz' with rfl | rfl
    · exact Or.inr hcurS
    · exact Or.inl rfl
  exact hih z' hw' hzS

end ProbHelpers

section BranchBounds

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Bundle of inductive-step parameters passed to each standalone branch-bound lemma. -/
private structure StepCtx (H : MatchingHostSpec Res Assign) (hp : HostParams) (D Q : ℕ) where
  hD : 1 ≤ D
  hHyp : H.SatisfiesHypotheses hp D Q
  hpart_le : ∀ x : Assign, ((partnersOf H hp D x).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) / 3
  haug_C2 : ∀ j ∈ Finset.Icc 2 hp.ℓ, ∀ x : Assign,
    (confDegIn (augConflicts H hp D) Finset.univ j x : ℝ) ≤ (hp.Γ + 1) * (D : ℝ) ^ (j - 1)
  haug_C4 : ∀ x : Assign, ∀ v : Res,
    (((augPairNbrs H hp D x).filter (fun y => v ∈ H.res y)).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2)
  haug_C5 : ∀ x y : Assign, x ≠ y →
    ((augPairNbrs H hp D x ∩ augPairNbrs H hp D y).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2)
  μ : FinDist (Assign → Bool)
  π : ℝ
  hπ0 : 0 ≤ π
  hRπ1 : 1 ≤ (Q : ℝ) * π
  M : ℝ
  hM1 : 1 ≤ M
  tailW : ℝ
  htailW0 : 0 ≤ tailW
  S : Finset Assign
  cur : Assign
  hcurS : cur ∈ S
  hSM : (S.card : ℝ) ≤ M
  needBreak : Bool
  Next : Finset Assign → Assign → Bool → (Assign → Bool) → Prop
  hih_eq : ∀ z' ∈ S, μ.probOf {u | Next S z' needBreak u} ≤
    (if needBreak then (D : ℝ) ^ (-(hp.β / 3)) else 1) * tailW
  hih_ins : ∀ z' w' nb, z' ∉ S → w' ∈ insert z' S →
    μ.probOf {u | Next (insert z' S) w' nb u} ≤
      π * ((if nb then (D : ℝ) ^ (-(hp.β / 3)) else 1) * tailW)
  hih_union : ∀ C w' nb n, (S ∪ C).card = S.card + n → n ≤ hp.ℓ → w' ∈ S ∪ C →
    μ.probOf {u | Next (S ∪ C) w' nb u} ≤
      π ^ n * ((if nb then (D : ℝ) ^ (-(hp.β / 3)) else 1) * tailW)

namespace StepCtx

variable {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
variable (ctx : StepCtx H hp D Q)

private def Rπ : ℝ := (Q : ℝ) * ctx.π
private noncomputable def saveFac : ℝ := if ctx.needBreak then (D : ℝ) ^ (-(hp.β / 3)) else 1
private noncomputable def unitW : ℝ := ctx.M ^ hp.ℓ * ctx.Rπ ^ hp.ℓ * ctx.saveFac * ctx.tailW

private lemma hDpos (ctx : StepCtx H hp D Q) : (0 : ℝ) < (D : ℝ) := by
  exact_mod_cast (by have := ctx.hD; omega : 0 < D)
private lemma hD1R (ctx : StepCtx H hp D Q) : (1 : ℝ) ≤ (D : ℝ) := by
  exact_mod_cast ctx.hD
private lemma hM0 : 0 ≤ ctx.M := le_trans zero_le_one ctx.hM1
private lemma hRπ0 : 0 ≤ ctx.Rπ := le_trans zero_le_one ctx.hRπ1
private lemma hℓ1 (_ctx : StepCtx H hp D Q) : 1 ≤ hp.ℓ := by have := hp.hℓ; omega
private lemma hsave0 : 0 ≤ ctx.saveFac := by
  unfold saveFac
  split_ifs
  · exact Real.rpow_nonneg ctx.hDpos.le _
  · exact zero_le_one
private lemma hunit0 : 0 ≤ ctx.unitW := by
  dsimp [unitW]
  have := ctx.hM0; have := ctx.hRπ0; have := ctx.hsave0; have := ctx.htailW0
  positivity

private lemma hDε'_le_save : (D : ℝ) ^ (-(hp.β / 3)) ≤ ctx.saveFac := by
  unfold saveFac
  split_ifs
  · exact le_rfl
  · exact rpow_neg_le_one ctx.hD (div_nonneg hp.hβ0.le (by norm_num))

private lemma hDβ_le_Dε' (ctx : StepCtx H hp D Q) :
    (D : ℝ) ^ (-hp.β) ≤ (D : ℝ) ^ (-(hp.β / 3)) :=
  rpow_neg_le_rpow_neg ctx.hD (by linarith [hp.hβ0])

private lemma hDβ2_le_Dε' (ctx : StepCtx H hp D Q) :
    (D : ℝ) ^ (-(hp.β / 2)) ≤ (D : ℝ) ^ (-(hp.β / 3)) :=
  rpow_neg_le_rpow_neg ctx.hD (by linarith [hp.hβ0])

private lemma hsave_lift {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ hp.ℓ) (hk₂ : k₂ ≤ hp.ℓ) :
    ctx.M ^ k₁ * ctx.Rπ ^ k₂ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW ≤ ctx.unitW := by
  dsimp [unitW]
  have h1 : ctx.M ^ k₁ ≤ ctx.M ^ hp.ℓ := pow_le_pow_right₀ ctx.hM1 hk₁
  have h2 : ctx.Rπ ^ k₂ ≤ ctx.Rπ ^ hp.ℓ := pow_le_pow_right₀ ctx.hRπ1 hk₂
  have h3 := ctx.hDε'_le_save
  have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0
  have := ctx.hDpos
  gcongr

private lemma hbase_lift {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ hp.ℓ) (hk₂ : k₂ ≤ hp.ℓ) :
    ctx.M ^ k₁ * ctx.Rπ ^ k₂ * ctx.saveFac * ctx.tailW ≤ ctx.unitW := by
  dsimp [unitW]
  have h1 : ctx.M ^ k₁ ≤ ctx.M ^ hp.ℓ := pow_le_pow_right₀ ctx.hM1 hk₁
  have h2 : ctx.Rπ ^ k₂ ≤ ctx.Rπ ^ hp.ℓ := pow_le_pow_right₀ ctx.hRπ1 hk₂
  have := ctx.hM0; have := ctx.hRπ0; have := ctx.hsave0; have := ctx.htailW0
  gcongr

private lemma hused_le : ((usedRes H ctx.S).card : ℝ) ≤ (hp.s : ℝ) * ctx.M := by
  have hc : ((usedRes H ctx.S).card : ℝ) ≤ (hp.s : ℝ) * (ctx.S.card : ℝ) := by
    exact_mod_cast card_usedRes_le ctx.hHyp ctx.S
  exact hc.trans (mul_le_mul_of_nonneg_left ctx.hSM (Nat.cast_nonneg _))

private lemma hpowerset_le {k : ℕ} (hk : k ≤ hp.ℓ) :
    ((ctx.S.powersetCard k).card : ℝ) ≤ ctx.M ^ hp.ℓ := by
  have hnat : ((ctx.S.powersetCard k).card : ℝ) ≤ (ctx.S.card : ℝ) ^ k := by
    exact_mod_cast card_powersetCard_le_pow ctx.S k
  exact hnat.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) ctx.hSM k).trans
    (pow_le_pow_right₀ ctx.hM1 hk))

private lemma hDπ1_β : (D : ℝ) ^ (1 - hp.β) * ctx.π ≤ ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3)) := by
  have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 1 (e := hp.β)
  simp only [Nat.cast_one, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left ctx.hDβ_le_Dε' ctx.hRπ0)

private lemma hDπ1_β2 : (D : ℝ) ^ (1 - hp.β / 2) * ctx.π ≤ ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3)) := by
  have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 1 (e := hp.β / 2)
  simp only [Nat.cast_one, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left ctx.hDβ2_le_Dε' ctx.hRπ0)

private lemma hih_false_ins {z' w' : Assign} (hz' : z' ∉ ctx.S) (hw' : w' ∈ insert z' ctx.S) :
    ctx.μ.probOf {u | ctx.Next (insert z' ctx.S) w' false u} ≤ ctx.π * ctx.tailW := by
  simpa using ctx.hih_ins z' w' false hz' hw'

private lemma hih_false_union {C : Finset Assign} {w' : Assign} {n : ℕ}
    (hcard : (ctx.S ∪ C).card = ctx.S.card + n) (hn : n ≤ hp.ℓ) (hw' : w' ∈ ctx.S ∪ C) :
    ctx.μ.probOf {u | ctx.Next (ctx.S ∪ C) w' false u} ≤ ctx.π ^ n * ctx.tailW := by
  simpa using ctx.hih_union C w' false n hcard hn hw'

private lemma bound_B1 :
    ctx.μ.probOf {u | ∃ z' ∈ ctx.S, ctx.Next ctx.S z' ctx.needBreak u} ≤ 1 * ctx.unitW := by
  have hsub : {u | ∃ z' ∈ ctx.S, ctx.Next ctx.S z' ctx.needBreak u} ⊆
      ⋃ z' ∈ ctx.S, {u | ctx.Next ctx.S z' ctx.needBreak u} := fun _ ⟨z', hz', h⟩ =>
    Set.mem_biUnion hz' h
  have h1 := (ctx.μ.probOf_mono hsub).trans
    (probOf_biUnion_bound ctx.μ ctx.S _ ctx.hSM (mul_nonneg ctx.hsave0 ctx.htailW0) ctx.hih_eq)
  calc
    _ ≤ ctx.M ^ 1 * ctx.Rπ ^ 0 * ctx.saveFac * ctx.tailW := by
      rw [pow_one, pow_zero, mul_one]; exact h1.trans_eq (by ring)
    _ ≤ 1 * ctx.unitW := by rw [one_mul]; exact ctx.hbase_lift ctx.hℓ1 (Nat.zero_le _)

private lemma bound_B2a :
    ctx.μ.probOf {u | ∃ v ∈ H.res ctx.cur, ∃ w ∈ usedRes H ctx.S, w ≠ v ∧
      ∃ z' ∈ H.assignsAt v, z' ∉ ctx.S ∧ w ∈ H.res z' ∧
        ctx.Next (insert z' ctx.S) z' false u} ≤ (hp.s : ℝ) ^ 2 * ctx.unitW := by
  classical
  have hsub : {u | ∃ v ∈ H.res ctx.cur, ∃ w ∈ usedRes H ctx.S, w ≠ v ∧
      ∃ z' ∈ H.assignsAt v, z' ∉ ctx.S ∧ w ∈ H.res z' ∧
        ctx.Next (insert z' ctx.S) z' false u} ⊆
      ⋃ v ∈ H.res ctx.cur, ⋃ w ∈ (usedRes H ctx.S).filter (· ≠ v),
        ⋃ z' ∈ Finset.univ.filter (fun z => v ∈ H.res z ∧ w ∈ H.res z),
          {u | z' ∉ ctx.S ∧ ctx.Next (insert z' ctx.S) z' false u} := by
    intro u ⟨v, hv, w, hw, hwv, z', hz'v, hz'S, hwz', hN⟩
    exact Set.mem_biUnion hv (Set.mem_biUnion (Finset.mem_filter.2 ⟨hw, hwv⟩)
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz'v).2, hwz'⟩)
        ⟨hz'S, hN⟩))
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  refine le_trans (b := (hp.s : ℝ) * (((hp.s : ℝ) * ctx.M) *
      ((D : ℝ) ^ (1 - hp.β) * (ctx.π * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (H.res ctx.cur) _ (Nat.cast_le.2 (ctx.hHyp.H1_size ctx.cur).2)
        (by have := ctx.hM0; positivity) fun v _ => ?_)
    have hwcard : (((usedRes H ctx.S).filter (· ≠ v)).card : ℝ) ≤ (hp.s : ℝ) * ctx.M :=
      (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans ctx.hused_le
    refine probOf_biUnion_bound ctx.μ ((usedRes H ctx.S).filter (· ≠ v)) _ hwcard (by positivity)
      fun w hw => ?_
    have hwv : v ≠ w := (Finset.mem_filter.1 hw).2.symm
    refine probOf_biUnion_bound ctx.μ (Finset.univ.filter (fun z => v ∈ H.res z ∧ w ∈ H.res z)) _
      (ctx.hHyp.H2_codeg v w hwv) hπW0 fun z' _ => ?_
    exact probOf_and_le ctx.μ _ _ hπW0 fun hz'S =>
      ctx.hih_false_ins hz'S (Finset.mem_insert_self _ _)
  · calc
      (hp.s : ℝ) * (((hp.s : ℝ) * ctx.M) * ((D : ℝ) ^ (1 - hp.β) * (ctx.π * ctx.tailW)))
          = (hp.s : ℝ) ^ 2 * (ctx.M * ((D : ℝ) ^ (1 - hp.β) * ctx.π) * ctx.tailW) := by ring
      _ ≤ (hp.s : ℝ) ^ 2 * (ctx.M * (ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
        have := ctx.hDπ1_β; have := ctx.hM0; have := ctx.htailW0; gcongr
      _ = (hp.s : ℝ) ^ 2 * (ctx.M ^ 1 * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.s : ℝ) ^ 2 * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 ctx.hℓ1) (sq_nonneg _)

private lemma bound_B2b :
    ctx.μ.probOf {u | ∃ v ∈ H.res ctx.cur, ∃ w ∈ ctx.S, ∃ z' ∈ augPairNbrs H hp D w,
      z' ∉ ctx.S ∧ v ∈ H.res z' ∧ ctx.Next (insert z' ctx.S) z' false u} ≤
      (hp.s : ℝ) * ctx.unitW := by
  classical
  have hsub : {u | ∃ v ∈ H.res ctx.cur, ∃ w ∈ ctx.S, ∃ z' ∈ augPairNbrs H hp D w,
      z' ∉ ctx.S ∧ v ∈ H.res z' ∧ ctx.Next (insert z' ctx.S) z' false u} ⊆
      ⋃ v ∈ H.res ctx.cur, ⋃ w ∈ ctx.S,
        ⋃ z' ∈ (augPairNbrs H hp D w).filter (fun z => v ∈ H.res z),
          {u | z' ∉ ctx.S ∧ ctx.Next (insert z' ctx.S) z' false u} := by
    intro u ⟨v, hv, w, hw, z', hzn, hz'S, hvz', hN⟩
    exact Set.mem_biUnion hv (Set.mem_biUnion hw
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hzn, hvz'⟩) ⟨hz'S, hN⟩))
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  refine le_trans (b := (hp.s : ℝ) * (ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * (ctx.π * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (H.res ctx.cur) _ (Nat.cast_le.2 (ctx.hHyp.H1_size ctx.cur).2)
        (by have := ctx.hM0; positivity) fun v _ => ?_)
    refine probOf_biUnion_bound ctx.μ ctx.S _ ctx.hSM (by positivity) fun w _ => ?_
    refine probOf_biUnion_bound ctx.μ ((augPairNbrs H hp D w).filter (fun z => v ∈ H.res z)) _
      (ctx.haug_C4 w v) hπW0 fun z' _ => ?_
    exact probOf_and_le ctx.μ _ _ hπW0 fun hz'S =>
      ctx.hih_false_ins hz'S (Finset.mem_insert_self _ _)
  · calc
      (hp.s : ℝ) * (ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * (ctx.π * ctx.tailW)))
          = (hp.s : ℝ) * (ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * ctx.π) * ctx.tailW) := by ring
      _ ≤ (hp.s : ℝ) * (ctx.M * (ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
        have := ctx.hDπ1_β2; have := ctx.hM0; have := ctx.htailW0; gcongr
      _ = (hp.s : ℝ) * (ctx.M ^ 1 * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.s : ℝ) * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 ctx.hℓ1) (Nat.cast_nonneg _)

private lemma bound_B2c :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ P ∈ ctx.S.powersetCard (j - 1),
      ∃ C ∈ H.conflictsOfSize j, P ⊆ C ∧ ∃ z' ∈ C, z' ∉ ctx.S ∧
        ctx.Next (insert z' ctx.S) z' false u} ≤ (hp.ℓ : ℝ) ^ 2 * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ P ∈ ctx.S.powersetCard (j - 1),
      ∃ C ∈ H.conflictsOfSize j, P ⊆ C ∧ ∃ z' ∈ C, z' ∉ ctx.S ∧
        ctx.Next (insert z' ctx.S) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 3 hp.ℓ, ⋃ P ∈ ctx.S.powersetCard (j - 1),
        ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => P ⊆ C),
          ⋃ z' ∈ C, {u | z' ∉ ctx.S ∧ ctx.Next (insert z' ctx.S) z' false u} := by
    intro u ⟨j, hj, P, hP, C, hC, hPC, z', hz'C, hz'S, hN⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion hP
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC, hPC⟩) (Set.mem_biUnion hz'C ⟨hz'S, hN⟩)))
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  have hIcc : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ *
      ((D : ℝ) ^ (1 - hp.β) * ((hp.ℓ : ℝ) * (ctx.π * ctx.tailW))))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc (by have := ctx.hM0; positivity)
        fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    refine probOf_biUnion_bound ctx.μ (ctx.S.powersetCard (j - 1)) _
      (ctx.hpowerset_le (by omega)) (by positivity) fun P hP => ?_
    have hc3 := ctx.hHyp.C3_multi_pin j (by omega) hjl (j - 1) (by omega) (by omega) P
      (Finset.mem_powersetCard.1 hP).2
    have hcast : (((j - (j - 1) : ℕ) : ℝ) - hp.β) = 1 - hp.β := by
      rw [show j - (j - 1) = 1 by omega]; norm_num
    rw [hcast] at hc3
    refine probOf_biUnion_bound ctx.μ ((H.conflictsOfSize j).filter (fun C => P ⊆ C)) _
      hc3 (by positivity) fun C hC => ?_
    have hCc : (C.card : ℝ) ≤ (hp.ℓ : ℝ) := by
      have hc := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
      exact_mod_cast (hc.le.trans hjl)
    refine probOf_biUnion_bound ctx.μ C _ hCc hπW0 fun z' _ => ?_
    exact probOf_and_le ctx.μ _ _ hπW0 fun hz'S =>
      ctx.hih_false_ins hz'S (Finset.mem_insert_self _ _)
  · calc
      (hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ * ((D : ℝ) ^ (1 - hp.β) * ((hp.ℓ : ℝ) * (ctx.π * ctx.tailW))))
          = (hp.ℓ : ℝ) ^ 2 * (ctx.M ^ hp.ℓ * ((D : ℝ) ^ (1 - hp.β) * ctx.π) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 2 * (ctx.M ^ hp.ℓ * (ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
        have := ctx.hDπ1_β; have := ctx.hM0; have := ctx.htailW0; gcongr
      _ = (hp.ℓ : ℝ) ^ 2 * (ctx.M ^ hp.ℓ * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 2 * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift le_rfl ctx.hℓ1) (sq_nonneg _)

private lemma bound_B2d :
    ctx.μ.probOf {u | ∃ v ∈ H.res ctx.cur, ∃ z' ∈ H.assignsAt v, z' ∉ ctx.S ∧
      ctx.Next (insert z' ctx.S) z' ctx.needBreak u} ≤ (hp.s : ℝ) * ctx.unitW := by
  have hsub : {u | ∃ v ∈ H.res ctx.cur, ∃ z' ∈ H.assignsAt v, z' ∉ ctx.S ∧
      ctx.Next (insert z' ctx.S) z' ctx.needBreak u} ⊆
      ⋃ v ∈ H.res ctx.cur, ⋃ z' ∈ H.assignsAt v,
        {u | z' ∉ ctx.S ∧ ctx.Next (insert z' ctx.S) z' ctx.needBreak u} := by
    intro u ⟨v, hv, z', hz'v, hz'S, hN⟩
    exact Set.mem_biUnion hv (Set.mem_biUnion hz'v ⟨hz'S, hN⟩)
  have hB0 : 0 ≤ ctx.π * (ctx.saveFac * ctx.tailW) :=
    mul_nonneg ctx.hπ0 (mul_nonneg ctx.hsave0 ctx.htailW0)
  have h1 : ctx.μ.probOf {u | ∃ v ∈ H.res ctx.cur, ∃ z' ∈ H.assignsAt v, z' ∉ ctx.S ∧
      ctx.Next (insert z' ctx.S) z' ctx.needBreak u} ≤
      (hp.s : ℝ) * ((Q : ℝ) * (ctx.π * (ctx.saveFac * ctx.tailW))) := by
    refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (H.res ctx.cur) _ (Nat.cast_le.2 (ctx.hHyp.H1_size ctx.cur).2)
        (by positivity) fun v _ => ?_)
    refine probOf_biUnion_bound ctx.μ (H.assignsAt v) _
      (Nat.cast_le.2 (card_assignsAt_le_Q ctx.hHyp v)) hB0 fun z' _ => ?_
    exact probOf_and_le ctx.μ _ _ hB0 fun hz'S =>
      ctx.hih_ins z' z' ctx.needBreak hz'S (Finset.mem_insert_self _ _)
  calc
    _ ≤ (hp.s : ℝ) * (ctx.M ^ 0 * ctx.Rπ ^ 1 * ctx.saveFac * ctx.tailW) :=
      h1.trans_eq (by dsimp [Rπ]; ring)
    _ ≤ (hp.s : ℝ) * ctx.unitW :=
      mul_le_mul_of_nonneg_left (ctx.hbase_lift (Nat.zero_le _) ctx.hℓ1) (Nat.cast_nonneg _)

private lemma bound_B3a :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ b ∈ Finset.Ico 2 j, ∃ P ∈ ctx.S.powersetCard b,
      ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = P ∧ ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ≤
      (hp.ℓ : ℝ) ^ 3 * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ b ∈ Finset.Ico 2 j, ∃ P ∈ ctx.S.powersetCard b,
      ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = P ∧ ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 3 hp.ℓ, ⋃ b ∈ Finset.Ico 2 j, ⋃ P ∈ ctx.S.powersetCard b,
        ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => P ⊆ C),
          ⋃ z' ∈ C, {u | C ∩ ctx.S = P ∧ ctx.Next (ctx.S ∪ C) z' false u} := by
    intro u ⟨j, hj, b, hb, P, hP, C, hC, hCS, z', hz'C, hN⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion hb (Set.mem_biUnion hP
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC, hCS ▸ Finset.inter_subset_left⟩)
        (Set.mem_biUnion hz'C ⟨hCS, hN⟩))))
  have hDpos := ctx.hDpos
  have hIcc : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ *
      ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW))))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc
        (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    have hbc : ((Finset.Ico 2 j).card : ℝ) ≤ (hp.ℓ : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : j - 2 ≤ hp.ℓ)
    refine probOf_biUnion_bound ctx.μ (Finset.Ico 2 j) _ hbc
      (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun b hb => ?_
    rcases Finset.mem_Ico.1 hb with ⟨hb2, hbj⟩
    refine probOf_biUnion_bound ctx.μ (ctx.S.powersetCard b) _ (ctx.hpowerset_le (by omega))
      (by have := ctx.hRπ0; have := ctx.htailW0; positivity) fun P hP => ?_
    have hPc : P.card = b := (Finset.mem_powersetCard.1 hP).2
    have hc3 := ctx.hHyp.C3_multi_pin j (by omega) hjl b hb2 hbj P hPc
    have hB0 : 0 ≤ ctx.π ^ (j - b) * ctx.tailW := mul_nonneg (pow_nonneg ctx.hπ0 _) ctx.htailW0
    refine le_trans (b := (D : ℝ) ^ (((j - b : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - b) * ctx.tailW))) ?_ ?_
    · refine probOf_biUnion_bound ctx.μ ((H.conflictsOfSize j).filter (fun C => P ⊆ C)) _ hc3
        (by positivity) fun C hC => ?_
      have hCc : C.card = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
      refine probOf_biUnion_bound ctx.μ C _ (by exact_mod_cast (hCc.le.trans hjl)) hB0 fun z' hz'C => ?_
      exact probOf_and_le ctx.μ _ _ hB0 fun hCS =>
        ctx.hih_false_union (by rw [card_union_of_inter_eq hCS, hCc, hPc]) (by omega)
          (Finset.mem_union_right _ hz'C)
    · have hDπ : (D : ℝ) ^ (((j - b : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - b) ≤
          ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) := by
        have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 (j - b) (e := hp.β)
        exact h.trans (mul_le_mul (pow_le_pow_right₀ ctx.hRπ1 (by omega)) ctx.hDβ_le_Dε'
          (Real.rpow_nonneg hDpos.le _) (pow_nonneg ctx.hRπ0 _))
      calc
        (D : ℝ) ^ (((j - b : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - b) * ctx.tailW))
            = (hp.ℓ : ℝ) * (((D : ℝ) ^ (((j - b : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - b)) * ctx.tailW) := by ring
        _ ≤ (hp.ℓ : ℝ) * ((ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
          have := ctx.htailW0; gcongr
        _ = (hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
  · calc
      (hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW))))
          = (hp.ℓ : ℝ) ^ 3 * (ctx.M ^ hp.ℓ * ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 3 * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift le_rfl le_rfl) (by positivity)

private lemma bound_B3b :
    ctx.μ.probOf {u | ∃ z ∈ partnersOf H hp D ctx.cur, z ∉ ctx.S ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ≤
      2 * ctx.unitW := by
  have hsub : {u | ∃ z ∈ partnersOf H hp D ctx.cur, z ∉ ctx.S ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ⊆
      ⋃ z ∈ partnersOf H hp D ctx.cur, ⋃ z' ∈ ({ctx.cur, z} : Finset Assign),
        {u | z ∉ ctx.S ∧ ctx.Next (insert z ctx.S) z' false u} := by
    intro u ⟨z, hz, hzS, z', hz', hN⟩
    exact Set.mem_biUnion hz (Set.mem_biUnion hz' ⟨hzS, hN⟩)
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  have hp_le : ((partnersOf H hp D ctx.cur).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) := by
    linarith [ctx.hpart_le ctx.cur, Real.rpow_nonneg hDpos.le (1 - hp.β / 2)]
  have h1 := (ctx.μ.probOf_mono hsub).trans
    (probOf_biUnion_bound ctx.μ (partnersOf H hp D ctx.cur) _ hp_le (by positivity) fun z _ =>
      probOf_pair_next_le ctx.μ ctx.S ctx.cur z ctx.hcurS ctx.Next hπW0
        fun z' hw' hzS => ctx.hih_false_ins hzS hw')
  calc
    _ ≤ 2 * (((D : ℝ) ^ (1 - hp.β / 2) * ctx.π) * ctx.tailW) := h1.trans_eq (by ring)
    _ ≤ 2 * ((ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
      have := ctx.hDπ1_β2; have := ctx.htailW0; gcongr
    _ = 2 * (ctx.M ^ 0 * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
    _ ≤ 2 * ctx.unitW := mul_le_mul_of_nonneg_left (ctx.hsave_lift (Nat.zero_le _) ctx.hℓ1) (by norm_num)

private lemma bound_B3c1 :
    ctx.μ.probOf {u | ∃ w ∈ usedRes H ctx.S, ∃ z ∈ H.pairNbrs ctx.cur, z ∉ ctx.S ∧ w ∈ H.res z ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ≤
      2 * (hp.s : ℝ) * ctx.unitW := by
  classical
  have hsub : {u | ∃ w ∈ usedRes H ctx.S, ∃ z ∈ H.pairNbrs ctx.cur, z ∉ ctx.S ∧ w ∈ H.res z ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ⊆
      ⋃ w ∈ usedRes H ctx.S, ⋃ z ∈ (H.pairNbrs ctx.cur).filter (fun z => w ∈ H.res z),
        ⋃ z' ∈ ({ctx.cur, z} : Finset Assign),
          {u | z ∉ ctx.S ∧ ctx.Next (insert z ctx.S) z' false u} := by
    intro u ⟨w, hw, z, hzn, hzS, hwz, z', hz', hN⟩
    exact Set.mem_biUnion hw (Set.mem_biUnion (Finset.mem_filter.2 ⟨hzn, hwz⟩)
      (Set.mem_biUnion hz' ⟨hzS, hN⟩))
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  refine le_trans (b := ((hp.s : ℝ) * ctx.M) * ((D : ℝ) ^ (1 - hp.β) * (2 * (ctx.π * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (usedRes H ctx.S) _ ctx.hused_le (by positivity) fun w _ => ?_)
    exact probOf_biUnion_bound ctx.μ ((H.pairNbrs ctx.cur).filter (fun z => w ∈ H.res z)) _
      (ctx.hHyp.C4_pair_res ctx.cur w) (by positivity) fun z _ =>
        probOf_pair_next_le ctx.μ ctx.S ctx.cur z ctx.hcurS ctx.Next hπW0
          fun z' hw' hzS => ctx.hih_false_ins hzS hw'
  · calc
      ((hp.s : ℝ) * ctx.M) * ((D : ℝ) ^ (1 - hp.β) * (2 * (ctx.π * ctx.tailW)))
          = 2 * (hp.s : ℝ) * (ctx.M * ((D : ℝ) ^ (1 - hp.β) * ctx.π) * ctx.tailW) := by ring
      _ ≤ 2 * (hp.s : ℝ) * (ctx.M * (ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
        have := ctx.hDπ1_β; have := ctx.hM0; have := ctx.htailW0; gcongr
      _ = 2 * (hp.s : ℝ) * (ctx.M ^ 1 * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ 2 * (hp.s : ℝ) * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 ctx.hℓ1) (by positivity)

private lemma bound_B3c2 :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ usedRes H ctx.S, ∃ z ∈ H.assignsAt w,
      z ≠ ctx.cur ∧ ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = {ctx.cur} ∧ z ∈ C ∧
      ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ≤ (hp.ℓ : ℝ) ^ 2 * (hp.s : ℝ) * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ usedRes H ctx.S, ∃ z ∈ H.assignsAt w,
      z ≠ ctx.cur ∧ ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = {ctx.cur} ∧ z ∈ C ∧
      ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 3 hp.ℓ, ⋃ w ∈ usedRes H ctx.S,
        ⋃ z ∈ (H.assignsAt w).filter (· ≠ ctx.cur),
          ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => ({ctx.cur, z} : Finset Assign) ⊆ C),
            ⋃ z' ∈ C, {u | C ∩ ctx.S = {ctx.cur} ∧ ctx.Next (ctx.S ∪ C) z' false u} := by
    intro u ⟨j, hj, w, hw, z, hzw, hzne, C, hC, hCS, hzC, z', hz'C, hN⟩
    have hcurC : ctx.cur ∈ C := (Finset.mem_inter.1 (hCS.symm ▸ Finset.mem_singleton_self ctx.cur)).1
    have hpSub : ({ctx.cur, z} : Finset Assign) ⊆ C := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exact hcurC; exact hzC
    exact Set.mem_biUnion hj (Set.mem_biUnion hw (Set.mem_biUnion (Finset.mem_filter.2 ⟨hzw, hzne⟩)
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC, hpSub⟩) (Set.mem_biUnion hz'C ⟨hCS, hN⟩))))
  have hDpos := ctx.hDpos
  have hIcc : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * (((hp.s : ℝ) * ctx.M) *
      ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc
        (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    refine probOf_biUnion_bound ctx.μ (usedRes H ctx.S) _ ctx.hused_le
      (by have := ctx.hRπ0; have := ctx.htailW0; positivity) fun w _ => ?_
    have hzw_c : (((H.assignsAt w).filter (· ≠ ctx.cur)).card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_assignsAt_le_Q ctx.hHyp w)
    have hB0 : 0 ≤ ctx.π ^ (j - 1) * ctx.tailW := mul_nonneg (pow_nonneg ctx.hπ0 _) ctx.htailW0
    refine le_trans (b := (Q : ℝ) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW)))) ?_ ?_
    · refine probOf_biUnion_bound ctx.μ ((H.assignsAt w).filter (· ≠ ctx.cur)) _ hzw_c (by positivity) fun z hz => ?_
      have hzne : z ≠ ctx.cur := (Finset.mem_filter.1 hz).2
      have hc3 := ctx.hHyp.C3_multi_pin j (by omega) hjl 2 le_rfl (by omega) {ctx.cur, z} (Finset.card_pair hzne.symm)
      refine probOf_biUnion_bound ctx.μ
        ((H.conflictsOfSize j).filter (fun C => ({ctx.cur, z} : Finset Assign) ⊆ C)) _ hc3 (by positivity) fun C hC => ?_
      have hCc : C.card = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
      refine probOf_biUnion_bound ctx.μ C _ (by exact_mod_cast (hCc.le.trans hjl)) hB0 fun z' hz'C => ?_
      exact probOf_and_le ctx.μ _ _ hB0 fun hCS =>
        ctx.hih_false_union (by rw [card_union_of_inter_eq hCS, hCc, Finset.card_singleton])
          (by omega) (Finset.mem_union_right _ hz'C)
    · have hDπ : (Q : ℝ) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 1)) ≤
          ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) := by
        have hps : ctx.π ^ (j - 1) = ctx.π * ctx.π ^ (j - 2) := by
          rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
        rw [hps]
        have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 (j - 2) (e := hp.β)
        calc
          (Q : ℝ) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * (ctx.π * ctx.π ^ (j - 2)))
              = ctx.Rπ * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 2)) := by dsimp [Rπ]; ring
          _ ≤ ctx.Rπ * (ctx.Rπ ^ (j - 2) * (D : ℝ) ^ (-hp.β)) := mul_le_mul_of_nonneg_left h ctx.hRπ0
          _ = ctx.Rπ ^ (j - 1) * (D : ℝ) ^ (-hp.β) := by
              rw [← mul_assoc, ← pow_succ', show j - 2 + 1 = j - 1 by omega]
          _ ≤ ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) :=
              mul_le_mul (pow_le_pow_right₀ ctx.hRπ1 (by omega)) ctx.hDβ_le_Dε'
                (Real.rpow_nonneg hDpos.le _) (pow_nonneg ctx.hRπ0 _)
      calc
        (Q : ℝ) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW)))
            = (hp.ℓ : ℝ) * (((Q : ℝ) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 1))) * ctx.tailW) := by ring
        _ ≤ (hp.ℓ : ℝ) * ((ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
          have := ctx.htailW0; gcongr
        _ = (hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
  · calc
      (hp.ℓ : ℝ) * (((hp.s : ℝ) * ctx.M) * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))
          = (hp.ℓ : ℝ) ^ 2 * (hp.s : ℝ) * (ctx.M ^ 1 * ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 2 * (hp.s : ℝ) * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 le_rfl) (by positivity)

private lemma bound_B3d1 :
    ctx.μ.probOf {u | ∃ w ∈ ctx.S, ∃ z ∈ partnersOf H hp D w, z ∉ ctx.S ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ≤
      2 * ctx.unitW := by
  have hsub : {u | ∃ w ∈ ctx.S, ∃ z ∈ partnersOf H hp D w, z ∉ ctx.S ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ⊆
      ⋃ w ∈ ctx.S, ⋃ z ∈ partnersOf H hp D w, ⋃ z' ∈ ({ctx.cur, z} : Finset Assign),
        {u | z ∉ ctx.S ∧ ctx.Next (insert z ctx.S) z' false u} := by
    intro u ⟨w, hw, z, hzp, hzS, z', hz', hN⟩
    exact Set.mem_biUnion hw (Set.mem_biUnion hzp (Set.mem_biUnion hz' ⟨hzS, hN⟩))
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  refine le_trans (b := ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * (2 * (ctx.π * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ ctx.S _ ctx.hSM (by positivity) fun w _ => ?_)
    have hp_le : ((partnersOf H hp D w).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) := by
      linarith [ctx.hpart_le w, Real.rpow_nonneg hDpos.le (1 - hp.β / 2)]
    exact probOf_biUnion_bound ctx.μ (partnersOf H hp D w) _ hp_le (by positivity) fun z _ =>
      probOf_pair_next_le ctx.μ ctx.S ctx.cur z ctx.hcurS ctx.Next hπW0
        fun z' hw' hzS => ctx.hih_false_ins hzS hw'
  · calc
      ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * (2 * (ctx.π * ctx.tailW)))
          = 2 * (ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * ctx.π) * ctx.tailW) := by ring
      _ ≤ 2 * (ctx.M * (ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
        have := ctx.hDπ1_β2; have := ctx.hM0; have := ctx.htailW0; gcongr
      _ = 2 * (ctx.M ^ 1 * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ 2 * ctx.unitW := mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 ctx.hℓ1) (by norm_num)

private lemma bound_B3d2 :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ ctx.S, ∃ z ∈ partnersOf H hp D w,
      z ≠ ctx.cur ∧ ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = {ctx.cur} ∧ z ∈ C ∧
      ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ≤ (hp.ℓ : ℝ) ^ 2 * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ ctx.S, ∃ z ∈ partnersOf H hp D w,
      z ≠ ctx.cur ∧ ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = {ctx.cur} ∧ z ∈ C ∧
      ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 3 hp.ℓ, ⋃ w ∈ ctx.S,
        ⋃ z ∈ (partnersOf H hp D w).filter (· ≠ ctx.cur),
          ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => ({ctx.cur, z} : Finset Assign) ⊆ C),
            ⋃ z' ∈ C, {u | C ∩ ctx.S = {ctx.cur} ∧ ctx.Next (ctx.S ∪ C) z' false u} := by
    intro u ⟨j, hj, w, hw, z, hzp, hzne, C, hC, hCS, hzC, z', hz'C, hN⟩
    have hcurC : ctx.cur ∈ C := (Finset.mem_inter.1 (hCS.symm ▸ Finset.mem_singleton_self ctx.cur)).1
    have hpSub : ({ctx.cur, z} : Finset Assign) ⊆ C := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exact hcurC; exact hzC
    exact Set.mem_biUnion hj (Set.mem_biUnion hw (Set.mem_biUnion (Finset.mem_filter.2 ⟨hzp, hzne⟩)
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC, hpSub⟩) (Set.mem_biUnion hz'C ⟨hCS, hN⟩))))
  have hDpos := ctx.hDpos
  have hIcc : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * (ctx.M *
      ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc
        (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    refine probOf_biUnion_bound ctx.μ ctx.S _ ctx.hSM
      (by have := ctx.hRπ0; have := ctx.htailW0; positivity) fun w _ => ?_
    have hp_le : (((partnersOf H hp D w).filter (· ≠ ctx.cur)).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) := by
      have h1 : (((partnersOf H hp D w).filter (· ≠ ctx.cur)).card : ℝ) ≤ ((partnersOf H hp D w).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))
      linarith [ctx.hpart_le w, Real.rpow_nonneg hDpos.le (1 - hp.β / 2)]
    have hB0 : 0 ≤ ctx.π ^ (j - 1) * ctx.tailW := mul_nonneg (pow_nonneg ctx.hπ0 _) ctx.htailW0
    refine le_trans (b := (D : ℝ) ^ (1 - hp.β / 2) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW)))) ?_ ?_
    · refine probOf_biUnion_bound ctx.μ ((partnersOf H hp D w).filter (· ≠ ctx.cur)) _ hp_le (by positivity) fun z hz => ?_
      have hzne : z ≠ ctx.cur := (Finset.mem_filter.1 hz).2
      have hc3 := ctx.hHyp.C3_multi_pin j (by omega) hjl 2 le_rfl (by omega) {ctx.cur, z} (Finset.card_pair hzne.symm)
      refine probOf_biUnion_bound ctx.μ
        ((H.conflictsOfSize j).filter (fun C => ({ctx.cur, z} : Finset Assign) ⊆ C)) _ hc3 (by positivity) fun C hC => ?_
      have hCc : C.card = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
      refine probOf_biUnion_bound ctx.μ C _ (by exact_mod_cast (hCc.le.trans hjl)) hB0 fun z' hz'C => ?_
      exact probOf_and_le ctx.μ _ _ hB0 fun hCS =>
        ctx.hih_false_union (by rw [card_union_of_inter_eq hCS, hCc, Finset.card_singleton])
          (by omega) (Finset.mem_union_right _ hz'C)
    · have hDπ : (D : ℝ) ^ (1 - hp.β / 2) * (D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 1) ≤
          ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) := by
        have hcomb : (D : ℝ) ^ (1 - hp.β / 2) * (D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) =
            (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - (3 * hp.β / 2)) := by
          rw [← Real.rpow_add hDpos]
          congr 1
          have hjc : ((j - 1 : ℕ) : ℝ) = 1 + ((j - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j - 1 = 1 + (j - 2))
          linarith
        rw [hcomb]
        have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 (j - 1) (e := 3 * hp.β / 2)
        have hD32 : (D : ℝ) ^ (-(3 * hp.β / 2)) ≤ (D : ℝ) ^ (-(hp.β / 3)) :=
          rpow_neg_le_rpow_neg ctx.hD (by linarith [hp.hβ0])
        exact h.trans (mul_le_mul (pow_le_pow_right₀ ctx.hRπ1 (by omega)) hD32
          (Real.rpow_nonneg hDpos.le _) (pow_nonneg ctx.hRπ0 _))
      calc
        (D : ℝ) ^ (1 - hp.β / 2) * ((D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW)))
            = (hp.ℓ : ℝ) * (((D : ℝ) ^ (1 - hp.β / 2) * (D : ℝ) ^ (((j - 2 : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 1)) * ctx.tailW) := by ring
        _ ≤ (hp.ℓ : ℝ) * ((ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
          have := ctx.htailW0; gcongr
        _ = (hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
  · calc
      (hp.ℓ : ℝ) * (ctx.M * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))
          = (hp.ℓ : ℝ) ^ 2 * (ctx.M ^ 1 * ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 2 * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 le_rfl) (sq_nonneg _)

private lemma bound_B3e :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ j' ∈ Finset.Icc 2 hp.ℓ, ∃ p' ∈ Finset.Ico 1 j',
      ∃ P' ∈ ctx.S.powersetCard p', ∃ C' ∈ augConflicts H hp D,
        C'.card = j' ∧ C' ∩ ctx.S = P' ∧
        ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = {ctx.cur} ∧ (C' \ P') ⊆ C ∧ (C' \ P').card < j - 1 ∧
        ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ≤ (hp.ℓ : ℝ) ^ 4 * (hp.Γ + 1) * ctx.unitW := by
  classical
  let fc : ℕ → Finset Assign → Finset (Finset Assign) := fun j' P' =>
    (augConflicts H hp D).filter (fun C' => C'.card = j' ∧ P' ⊆ C')
  have hsub : {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ j' ∈ Finset.Icc 2 hp.ℓ, ∃ p' ∈ Finset.Ico 1 j',
      ∃ P' ∈ ctx.S.powersetCard p', ∃ C' ∈ augConflicts H hp D,
        C'.card = j' ∧ C' ∩ ctx.S = P' ∧
        ∃ C ∈ H.conflictsOfSize j, C ∩ ctx.S = {ctx.cur} ∧ (C' \ P') ⊆ C ∧ (C' \ P').card < j - 1 ∧
        ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 3 hp.ℓ, ⋃ j' ∈ Finset.Icc 2 hp.ℓ,
        ⋃ p' ∈ Finset.Ico 1 j', ⋃ P' ∈ ctx.S.powersetCard p',
          ⋃ C' ∈ fc j' P',
            {u | C' ∩ ctx.S = P' ∧ ∃ C ∈ H.conflictsOfSize j,
              C ∩ ctx.S = {ctx.cur} ∧ (C' \ P') ⊆ C ∧ (C' \ P').card < j - 1 ∧
              ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} := by
    intro u ⟨j, hj, j', hj', p', hp', P', hP', C', hC'a, hC'c, hC'S, C, hC, hCS, hsubC, hlt, z', hz'C, hN⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion hj' (Set.mem_biUnion hp' (Set.mem_biUnion hP'
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC'a, hC'c, hC'S ▸ Finset.inter_subset_left⟩)
        ⟨hC'S, C, hC, hCS, hsubC, hlt, z', hz'C, hN⟩))))
  have hDpos := ctx.hDpos
  have hΓ1 : 0 ≤ hp.Γ + 1 := by linarith [hp.hΓ]
  have hIcc3 : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  have hIcc2 : ((Finset.Icc 2 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 2 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ *
      ((hp.Γ + 1) * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW))))))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc3
        (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    refine probOf_biUnion_bound ctx.μ (Finset.Icc 2 hp.ℓ) _ hIcc2
      (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j' hj' => ?_
    rcases Finset.mem_Icc.1 hj' with ⟨hj'2, hj'l⟩
    have hp'c : ((Finset.Ico 1 j').card : ℝ) ≤ (hp.ℓ : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : j' - 1 ≤ hp.ℓ)
    refine probOf_biUnion_bound ctx.μ (Finset.Ico 1 j') _ hp'c
      (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun p' hp' => ?_
    rcases Finset.mem_Ico.1 hp' with ⟨hp'1, hp'lt⟩
    refine probOf_biUnion_bound ctx.μ (ctx.S.powersetCard p') _ (ctx.hpowerset_le (by omega))
      (by have := ctx.hRπ0; have := ctx.htailW0; positivity) fun P' hP' => ?_
    have hP'c : P'.card = p' := (Finset.mem_powersetCard.1 hP').2
    let a : ℕ := j' - p'
    have hC'_count : ((fc j' P').card : ℝ) ≤ (hp.Γ + 1) * (D : ℝ) ^ a := by
      by_cases hp'eq : p' = 1
      · rcases Finset.card_eq_one.1 (hP'c.trans hp'eq) with ⟨w, hw⟩
        have hle : (fc j' P').card ≤ confDegIn (augConflicts H hp D) Finset.univ j' w := by
          unfold confDegIn
          refine Finset.card_le_card fun C' hC' => ?_
          rcases Finset.mem_filter.1 hC' with ⟨hC'a, hC'c, hP'C'⟩
          exact Finset.mem_filter.2 ⟨hC'a, hC'c, Finset.subset_univ _,
            hP'C' (hw.symm ▸ Finset.mem_singleton_self w)⟩
        have haeq : a = j' - 1 := by omega
        rw [haeq]
        exact (Nat.cast_le.2 hle).trans (ctx.haug_C2 j' hj' w)
      · have hle : (fc j' P').card ≤ H.pinDeg j' P' := by
          unfold MatchingHostSpec.pinDeg
          refine Finset.card_le_card fun C' hC' => ?_
          rcases Finset.mem_filter.1 hC' with ⟨hC'a, hC'c, hP'C'⟩
          have hsz := augConflicts_mem_conflictsOfSize_of_three_le hC'a (by omega)
          rw [hC'c] at hsz
          exact Finset.mem_filter.2 ⟨hsz, hP'C'⟩
        have hc3 := ctx.hHyp.C3_multi_pin j' hj'2 hj'l p' (by omega) hp'lt P' hP'c
        have hDle : (D : ℝ) ^ (((a : ℕ) : ℝ) - hp.β) ≤ (hp.Γ + 1) * (D : ℝ) ^ a := by
          have h1 := Real.rpow_le_rpow_of_exponent_le ctx.hD1R (by linarith [hp.hβ0] : ((a : ℕ) : ℝ) - hp.β ≤ (a : ℕ))
          rw [Real.rpow_natCast] at h1
          have hΓge1 : 1 ≤ hp.Γ + 1 := by linarith [hp.hΓ]
          nlinarith [pow_nonneg hDpos.le a]
        exact (Nat.cast_le.2 hle).trans (hc3.trans hDle)
    by_cases ha_lt : a < j - 1
    · have hB0 : 0 ≤ ctx.π ^ (j - 1) * ctx.tailW := mul_nonneg (pow_nonneg ctx.hπ0 _) ctx.htailW0
      refine le_trans (b := ((hp.Γ + 1) * (D : ℝ) ^ a) *
          ((D : ℝ) ^ (((j - (a + 1) : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW)))) ?_ ?_
      · refine probOf_biUnion_bound ctx.μ (fc j' P') _ hC'_count (by positivity) fun C' hC' => ?_
        rcases Finset.mem_filter.1 hC' with ⟨_, hC'c, hP'C'⟩
        refine probOf_and_le ctx.μ _ _ (by positivity) fun hC'S => ?_
        let Z' := C' \ P'
        let Qpins := insert ctx.cur Z'
        have hZ'c : Z'.card = a := by dsimp [Z', a]; rw [Finset.card_sdiff_of_subset hP'C', hC'c, hP'c]
        have hcur_notZ' : ctx.cur ∉ Z' := fun h => by
          rcases Finset.mem_sdiff.1 h with ⟨h1, h2⟩
          exact h2 (hC'S ▸ Finset.mem_inter.2 ⟨h1, ctx.hcurS⟩)
        have hQc : Qpins.card = a + 1 := by rw [Finset.card_insert_of_notMem hcur_notZ', hZ'c]
        have hc3 := ctx.hHyp.C3_multi_pin j (by omega) hjl (a + 1) (by omega) (by omega) Qpins hQc
        have hsubC : {u | ∃ C ∈ H.conflictsOfSize j,
            C ∩ ctx.S = {ctx.cur} ∧ Z' ⊆ C ∧ Z'.card < j - 1 ∧ ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u} ⊆
            ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => Qpins ⊆ C),
              ⋃ z' ∈ C, {u | C ∩ ctx.S = {ctx.cur} ∧ ctx.Next (ctx.S ∪ C) z' false u} := by
          intro u ⟨C, hC, hCS, hZ'C, _, z', hz'C, hN⟩
          have hcurC : ctx.cur ∈ C := (Finset.mem_inter.1 (hCS.symm ▸ Finset.mem_singleton_self ctx.cur)).1
          exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hC, Finset.insert_subset_iff.2 ⟨hcurC, hZ'C⟩⟩)
            (Set.mem_biUnion hz'C ⟨hCS, hN⟩)
        refine (ctx.μ.probOf_mono hsubC).trans
          (probOf_biUnion_bound ctx.μ ((H.conflictsOfSize j).filter (fun C => Qpins ⊆ C)) _ hc3
            (by positivity) fun C hC => ?_)
        have hCc : C.card = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
        refine probOf_biUnion_bound ctx.μ C _ (by exact_mod_cast (hCc.le.trans hjl)) hB0 fun z' hz'C => ?_
        exact probOf_and_le ctx.μ _ _ hB0 fun hCS =>
          ctx.hih_false_union (by rw [card_union_of_inter_eq hCS, hCc, Finset.card_singleton])
            (by omega) (Finset.mem_union_right _ hz'C)
      · have hDπ : (D : ℝ) ^ a * (D : ℝ) ^ (((j - (a + 1) : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 1) ≤
            ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) := by
          have hcomb : (D : ℝ) ^ a * (D : ℝ) ^ (((j - (a + 1) : ℕ) : ℝ) - hp.β) =
              (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β) := by
            rw [← Real.rpow_natCast (D : ℝ) a, ← Real.rpow_add hDpos]
            congr 1
            have hnat : ((a : ℕ) : ℝ) + ((j - (a + 1) : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : a + (j - (a + 1)) = j - 1)
            linarith
          rw [hcomb]
          have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 (j - 1) (e := hp.β)
          exact h.trans (mul_le_mul (pow_le_pow_right₀ ctx.hRπ1 (by omega)) ctx.hDβ_le_Dε'
            (Real.rpow_nonneg hDpos.le _) (pow_nonneg ctx.hRπ0 _))
        calc
          ((hp.Γ + 1) * (D : ℝ) ^ a) *
              ((D : ℝ) ^ (((j - (a + 1) : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW)))
              = (hp.Γ + 1) * ((hp.ℓ : ℝ) * (((D : ℝ) ^ a *
                (D : ℝ) ^ (((j - (a + 1) : ℕ) : ℝ) - hp.β) * ctx.π ^ (j - 1)) * ctx.tailW)) := by ring
          _ ≤ (hp.Γ + 1) * ((hp.ℓ : ℝ) * ((ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW)) := by
            have := ctx.htailW0; gcongr
          _ = (hp.Γ + 1) * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)) := by ring
    · have hemp : (⋃ C' ∈ fc j' P',
          {u | C' ∩ ctx.S = P' ∧ ∃ C ∈ H.conflictsOfSize j,
            C ∩ ctx.S = {ctx.cur} ∧ (C' \ P') ⊆ C ∧ (C' \ P').card < j - 1 ∧
            ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' false u}) = ∅ := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro C' hC' ⟨_, C, _, _, _, hlt, _⟩
        rcases Finset.mem_filter.1 hC' with ⟨_, hC'c, hP'C'⟩
        have hcard : (C' \ P').card = a := by rw [Finset.card_sdiff_of_subset hP'C', hC'c, hP'c]
        omega
      rw [hemp, ctx.μ.probOf_empty]
      have := ctx.hRπ0; have := ctx.htailW0; positivity
  · calc
      (hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ *
          ((hp.Γ + 1) * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW))))))
          = (hp.ℓ : ℝ) ^ 4 * (hp.Γ + 1) *
            (ctx.M ^ hp.ℓ * ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 4 * (hp.Γ + 1) * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift le_rfl le_rfl) (by positivity)

private lemma bound_B3f :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ j' ∈ Finset.Icc 3 hp.ℓ, ∃ p' ∈ Finset.Ico 2 j',
      ∃ P' ∈ ctx.S.powersetCard p', ∃ C' ∈ H.conflictsOfSize j',
        C' ∩ ctx.S = P' ∧ j' - p' = j - 1 ∧
        ∃ z' ∈ insert ctx.cur (C' \ P'), ctx.Next (ctx.S ∪ insert ctx.cur (C' \ P')) z' false u} ≤
      (hp.ℓ : ℝ) ^ 4 * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ j' ∈ Finset.Icc 3 hp.ℓ, ∃ p' ∈ Finset.Ico 2 j',
      ∃ P' ∈ ctx.S.powersetCard p', ∃ C' ∈ H.conflictsOfSize j',
        C' ∩ ctx.S = P' ∧ j' - p' = j - 1 ∧
        ∃ z' ∈ insert ctx.cur (C' \ P'), ctx.Next (ctx.S ∪ insert ctx.cur (C' \ P')) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 2 hp.ℓ, ⋃ j' ∈ Finset.Icc 3 hp.ℓ,
        ⋃ p' ∈ Finset.Ico 2 j', ⋃ P' ∈ ctx.S.powersetCard p',
          ⋃ C' ∈ (H.conflictsOfSize j').filter (fun C' => P' ⊆ C'),
            ⋃ z' ∈ insert ctx.cur (C' \ P'),
              {u | (C' ∩ ctx.S = P' ∧ j' - p' = j - 1) ∧
                ctx.Next (ctx.S ∪ insert ctx.cur (C' \ P')) z' false u} := by
    intro u ⟨j, hj, j', hj', p', hp', P', hP', C', hC', hC'S, hdiff, z', hz', hN⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion hj' (Set.mem_biUnion hp' (Set.mem_biUnion hP'
      (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC', hC'S ▸ Finset.inter_subset_left⟩)
        (Set.mem_biUnion hz' ⟨⟨hC'S, hdiff⟩, hN⟩)))))
  have hDpos := ctx.hDpos
  have hIcc2 : ((Finset.Icc 2 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 2 ≤ hp.ℓ)
  have hIcc3 : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ *
      ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 2 hp.ℓ) _ hIcc2
        (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨_, hjl⟩
    refine probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc3
      (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j' hj' => ?_
    rcases Finset.mem_Icc.1 hj' with ⟨hj'3, hj'l⟩
    have hp'c : ((Finset.Ico 2 j').card : ℝ) ≤ (hp.ℓ : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : j' - 2 ≤ hp.ℓ)
    refine probOf_biUnion_bound ctx.μ (Finset.Ico 2 j') _ hp'c
      (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun p' hp' => ?_
    rcases Finset.mem_Ico.1 hp' with ⟨hp'2, hp'lt⟩
    refine probOf_biUnion_bound ctx.μ (ctx.S.powersetCard p') _ (ctx.hpowerset_le (by omega))
      (by have := ctx.hRπ0; have := ctx.htailW0; positivity) fun P' hP' => ?_
    have hP'c : P'.card = p' := (Finset.mem_powersetCard.1 hP').2
    have hc3 := ctx.hHyp.C3_multi_pin j' (by omega) hj'l p' hp'2 hp'lt P' hP'c
    have hB0 : 0 ≤ ctx.π ^ (j' - p') * ctx.tailW := mul_nonneg (pow_nonneg ctx.hπ0 _) ctx.htailW0
    refine le_trans (b := (D : ℝ) ^ (((j' - p' : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j' - p') * ctx.tailW))) ?_ ?_
    · refine probOf_biUnion_bound ctx.μ ((H.conflictsOfSize j').filter (fun C' => P' ⊆ C')) _ hc3
        (by positivity) fun C' hC' => ?_
      have hC'c : C'.card = j' := (Finset.mem_filter.1 (Finset.mem_filter.1 hC').1).2
      have hP'C' : P' ⊆ C' := (Finset.mem_filter.1 hC').2
      have hZ'c : (C' \ P').card = j' - p' := by rw [Finset.card_sdiff_of_subset hP'C', hC'c, hP'c]
      have hins_c : ((insert ctx.cur (C' \ P')).card : ℝ) ≤ (hp.ℓ : ℝ) := by
        have hle := Finset.card_insert_le ctx.cur (C' \ P')
        exact_mod_cast (by omega : (insert ctx.cur (C' \ P')).card ≤ hp.ℓ)
      refine probOf_biUnion_bound ctx.μ (insert ctx.cur (C' \ P')) _ hins_c hB0 fun z' hz' => ?_
      refine probOf_and_le ctx.μ _ _ hB0 fun ⟨hC'S, _⟩ => ?_
      have hdisj : Disjoint (C' \ P') ctx.S := by
        rw [Finset.disjoint_left]
        intro y hy hyS
        rcases Finset.mem_sdiff.1 hy with ⟨hyC', hyP'⟩
        exact hyP' (hC'S ▸ Finset.mem_inter.2 ⟨hyC', hyS⟩)
      have hSU_eq : ctx.S ∪ insert ctx.cur (C' \ P') = ctx.S ∪ (C' \ P') := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h); exact Or.inl h; exact Or.inl ctx.hcurS; exact Or.inr h
        · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      have hUcard : (ctx.S ∪ insert ctx.cur (C' \ P')).card = ctx.S.card + (j' - p') := by
        rw [hSU_eq, Finset.card_union_of_disjoint hdisj.symm, hZ'c]
      exact ctx.hih_false_union hUcard (by omega) (Finset.mem_union_right _ hz')
    · have hDπ : (D : ℝ) ^ (((j' - p' : ℕ) : ℝ) - hp.β) * ctx.π ^ (j' - p') ≤
          ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) := by
        have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 (j' - p') (e := hp.β)
        exact h.trans (mul_le_mul (pow_le_pow_right₀ ctx.hRπ1 (by omega)) ctx.hDβ_le_Dε'
          (Real.rpow_nonneg hDpos.le _) (pow_nonneg ctx.hRπ0 _))
      calc
        (D : ℝ) ^ (((j' - p' : ℕ) : ℝ) - hp.β) * ((hp.ℓ : ℝ) * (ctx.π ^ (j' - p') * ctx.tailW))
            = (hp.ℓ : ℝ) * (((D : ℝ) ^ (((j' - p' : ℕ) : ℝ) - hp.β) * ctx.π ^ (j' - p')) * ctx.tailW) := by ring
        _ ≤ (hp.ℓ : ℝ) * ((ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
          have := ctx.htailW0; gcongr
        _ = (hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
  · calc
      (hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * ((hp.ℓ : ℝ) * (ctx.M ^ hp.ℓ *
          ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))))
          = (hp.ℓ : ℝ) ^ 4 * (ctx.M ^ hp.ℓ * ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 4 * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift le_rfl le_rfl) (by positivity)

private lemma bound_B3g1 :
    ctx.μ.probOf {u | ∃ w ∈ ctx.S, w ≠ ctx.cur ∧
      ∃ z ∈ augPairNbrs H hp D ctx.cur ∩ augPairNbrs H hp D w, z ∉ ctx.S ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ≤
      2 * ctx.unitW := by
  classical
  have hsub : {u | ∃ w ∈ ctx.S, w ≠ ctx.cur ∧
      ∃ z ∈ augPairNbrs H hp D ctx.cur ∩ augPairNbrs H hp D w, z ∉ ctx.S ∧
      ∃ z' ∈ ({ctx.cur, z} : Finset Assign), ctx.Next (insert z ctx.S) z' false u} ⊆
      ⋃ w ∈ ctx.S.filter (· ≠ ctx.cur),
        ⋃ z ∈ augPairNbrs H hp D ctx.cur ∩ augPairNbrs H hp D w,
          ⋃ z' ∈ ({ctx.cur, z} : Finset Assign),
            {u | z ∉ ctx.S ∧ ctx.Next (insert z ctx.S) z' false u} := by
    intro u ⟨w, hw, hne, z, hz, hzS, z', hz', hN⟩
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hw, hne⟩)
      (Set.mem_biUnion hz (Set.mem_biUnion hz' ⟨hzS, hN⟩))
  have hπW0 : 0 ≤ ctx.π * ctx.tailW := mul_nonneg ctx.hπ0 ctx.htailW0
  have hDpos := ctx.hDpos
  have hSc : ((ctx.S.filter (· ≠ ctx.cur)).card : ℝ) ≤ ctx.M :=
    (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans ctx.hSM
  refine le_trans (b := ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * (2 * (ctx.π * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (ctx.S.filter (· ≠ ctx.cur)) _ hSc (by positivity) fun w hw => ?_)
    have hne : ctx.cur ≠ w := (Finset.mem_filter.1 hw).2.symm
    exact probOf_biUnion_bound ctx.μ (augPairNbrs H hp D ctx.cur ∩ augPairNbrs H hp D w) _
      (ctx.haug_C5 ctx.cur w hne) (by positivity) fun z _ =>
        probOf_pair_next_le ctx.μ ctx.S ctx.cur z ctx.hcurS ctx.Next hπW0
          fun z' hw' hzS => ctx.hih_false_ins hzS hw'
  · calc
      ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * (2 * (ctx.π * ctx.tailW)))
          = 2 * (ctx.M * ((D : ℝ) ^ (1 - hp.β / 2) * ctx.π) * ctx.tailW) := by ring
      _ ≤ 2 * (ctx.M * (ctx.Rπ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
        have := ctx.hDπ1_β2; have := ctx.hM0; have := ctx.htailW0; gcongr
      _ = 2 * (ctx.M ^ 1 * ctx.Rπ ^ 1 * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ 2 * ctx.unitW := mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 ctx.hℓ1) (by norm_num)

private lemma bound_B3g2 :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ ctx.S, w ≠ ctx.cur ∧
      ¬ arePartners H hp D ctx.cur w ∧
      ∃ Z ∈ H.link (j - 1) ctx.cur ∩ H.link (j - 1) w,
        Z.card = j - 1 ∧ Disjoint Z ctx.S ∧
        ∃ z' ∈ insert ctx.cur Z, ctx.Next (ctx.S ∪ insert ctx.cur Z) z' false u} ≤
      (hp.ℓ : ℝ) ^ 2 * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ ctx.S, w ≠ ctx.cur ∧
      ¬ arePartners H hp D ctx.cur w ∧
      ∃ Z ∈ H.link (j - 1) ctx.cur ∩ H.link (j - 1) w,
        Z.card = j - 1 ∧ Disjoint Z ctx.S ∧
        ∃ z' ∈ insert ctx.cur Z, ctx.Next (ctx.S ∪ insert ctx.cur Z) z' false u} ⊆
      ⋃ j ∈ Finset.Icc 3 hp.ℓ,
        ⋃ w ∈ ctx.S.filter (fun w => w ≠ ctx.cur ∧ ¬ arePartners H hp D ctx.cur w),
          ⋃ Z ∈ H.link (j - 1) ctx.cur ∩ H.link (j - 1) w,
            {u | (Z.card = j - 1 ∧ Disjoint Z ctx.S) ∧
              ∃ z' ∈ insert ctx.cur Z, ctx.Next (ctx.S ∪ insert ctx.cur Z) z' false u} := by
    intro u ⟨j, hj, w, hw, hne, hnp, Z, hZ, hZc, hZdisj, z', hz', hN⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion (Finset.mem_filter.2 ⟨hw, hne, hnp⟩)
      (Set.mem_biUnion hZ ⟨⟨hZc, hZdisj⟩, z', hz', hN⟩))
  have hDpos := ctx.hDpos
  have hIcc : ((Finset.Icc 3 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 3 ≤ hp.ℓ)
  have hSc : ((ctx.S.filter (fun w => w ≠ ctx.cur ∧ ¬ arePartners H hp D ctx.cur w)).card : ℝ) ≤ ctx.M :=
    (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans ctx.hSM
  refine le_trans (b := (hp.ℓ : ℝ) * (ctx.M *
      ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 3 hp.ℓ) _ hIcc
        (by have := ctx.hM0; have := ctx.hRπ0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
    refine probOf_biUnion_bound ctx.μ
      (ctx.S.filter (fun w => w ≠ ctx.cur ∧ ¬ arePartners H hp D ctx.cur w)) _ hSc
      (by have := ctx.hRπ0; have := ctx.htailW0; positivity) fun w hw => ?_
    rcases (Finset.mem_filter.1 hw).2 with ⟨hne, hnp⟩
    have hlink_le : ((H.link (j - 1) ctx.cur ∩ H.link (j - 1) w).card : ℝ) ≤
        (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β / 3) := by
      by_contra hgt
      exact hnp ⟨hne.symm, j - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, lt_of_not_ge hgt⟩
    have hB0 : 0 ≤ ctx.π ^ (j - 1) * ctx.tailW := mul_nonneg (pow_nonneg ctx.hπ0 _) ctx.htailW0
    refine le_trans (b := (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β / 3) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW))) ?_ ?_
    · refine probOf_biUnion_bound ctx.μ (H.link (j - 1) ctx.cur ∩ H.link (j - 1) w) _ hlink_le
        (by positivity) fun Z _ => ?_
      refine probOf_and_le ctx.μ _ _ (by positivity) fun ⟨hZc, hZdisj⟩ => ?_
      have hins_c : ((insert ctx.cur Z).card : ℝ) ≤ (hp.ℓ : ℝ) := by
        have := Finset.card_insert_le ctx.cur Z
        exact_mod_cast (by omega : (insert ctx.cur Z).card ≤ hp.ℓ)
      have hsubz : {u | ∃ z' ∈ insert ctx.cur Z, ctx.Next (ctx.S ∪ insert ctx.cur Z) z' false u} ⊆
          ⋃ z' ∈ insert ctx.cur Z, {u | ctx.Next (ctx.S ∪ insert ctx.cur Z) z' false u} :=
        fun _ ⟨z', hz', hN⟩ => Set.mem_biUnion hz' hN
      refine (ctx.μ.probOf_mono hsubz).trans
        (probOf_biUnion_bound ctx.μ (insert ctx.cur Z) _ hins_c hB0 fun z' hz' => ?_)
      have hSU_eq : ctx.S ∪ insert ctx.cur Z = ctx.S ∪ Z := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h); exact Or.inl h; exact Or.inl ctx.hcurS; exact Or.inr h
        · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      have hUcard : (ctx.S ∪ insert ctx.cur Z).card = ctx.S.card + (j - 1) := by
        rw [hSU_eq, Finset.card_union_of_disjoint hZdisj.symm, hZc]
      exact ctx.hih_false_union hUcard (by omega) (Finset.mem_union_right _ hz')
    · have hDπ : (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β / 3) * ctx.π ^ (j - 1) ≤
          ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) := by
        have h := D_pow_rpow_mul_pi_pow ctx.hD ctx.hHyp.H1_Q_ge ctx.hπ0 (j - 1) (e := hp.β / 3)
        exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ctx.hRπ1 (by omega))
          (Real.rpow_nonneg hDpos.le _))
      calc
        (D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β / 3) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * ctx.tailW))
            = (hp.ℓ : ℝ) * (((D : ℝ) ^ (((j - 1 : ℕ) : ℝ) - hp.β / 3) * ctx.π ^ (j - 1)) * ctx.tailW) := by ring
        _ ≤ (hp.ℓ : ℝ) * ((ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3))) * ctx.tailW) := by
          have := ctx.htailW0; gcongr
        _ = (hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
  · calc
      (hp.ℓ : ℝ) * (ctx.M * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW)))
          = (hp.ℓ : ℝ) ^ 2 * (ctx.M ^ 1 * ctx.Rπ ^ hp.ℓ * (D : ℝ) ^ (-(hp.β / 3)) * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 2 * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hsave_lift ctx.hℓ1 le_rfl) (sq_nonneg _)

private lemma bound_B3h :
    ctx.μ.probOf {u | ∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ C ∈ H.conflictsOfSize j,
      C ∩ ctx.S = {ctx.cur} ∧ ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' ctx.needBreak u} ≤
      (hp.ℓ : ℝ) ^ 2 * (hp.Γ + 1) * ctx.unitW := by
  classical
  have hsub : {u | ∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ C ∈ H.conflictsOfSize j,
      C ∩ ctx.S = {ctx.cur} ∧ ∃ z' ∈ C, ctx.Next (ctx.S ∪ C) z' ctx.needBreak u} ⊆
      ⋃ j ∈ Finset.Icc 2 hp.ℓ,
        ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => ({ctx.cur} : Finset Assign) ⊆ C),
          ⋃ z' ∈ C, {u | C ∩ ctx.S = {ctx.cur} ∧ ctx.Next (ctx.S ∪ C) z' ctx.needBreak u} := by
    intro u ⟨j, hj, C, hC, hCS, z', hz'C, hN⟩
    have hcurC : ctx.cur ∈ C := (Finset.mem_inter.1 (hCS.symm ▸ Finset.mem_singleton_self ctx.cur)).1
    exact Set.mem_biUnion hj (Set.mem_biUnion
      (Finset.mem_filter.2 ⟨hC, Finset.singleton_subset_iff.2 hcurC⟩)
      (Set.mem_biUnion hz'C ⟨hCS, hN⟩))
  have hDpos := ctx.hDpos
  have hΓ1 : 0 ≤ hp.Γ + 1 := by linarith [hp.hΓ]
  have hIcc : ((Finset.Icc 2 hp.ℓ).card : ℝ) ≤ (hp.ℓ : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : hp.ℓ + 1 - 2 ≤ hp.ℓ)
  refine le_trans (b := (hp.ℓ : ℝ) * ((hp.Γ + 1) *
      ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * ctx.saveFac * ctx.tailW)))) ?_ ?_
  · refine (ctx.μ.probOf_mono hsub).trans
      (probOf_biUnion_bound ctx.μ (Finset.Icc 2 hp.ℓ) _ hIcc
        (by have := ctx.hRπ0; have := ctx.hsave0; have := ctx.htailW0; positivity) fun j hj => ?_)
    rcases Finset.mem_Icc.1 hj with ⟨hj2, hjl⟩
    have hc2 : (H.pinDeg j {ctx.cur} : ℝ) ≤ (hp.Γ + 1) * (D : ℝ) ^ (j - 1) := by
      have h := ctx.hHyp.C2_one_pin j hj2 hjl ctx.cur
      have hpow0 : 0 ≤ (D : ℝ) ^ (j - 1) := pow_nonneg hDpos.le _
      linarith
    have hB0 : 0 ≤ ctx.π ^ (j - 1) * (ctx.saveFac * ctx.tailW) :=
      mul_nonneg (pow_nonneg ctx.hπ0 _) (mul_nonneg ctx.hsave0 ctx.htailW0)
    refine le_trans (b := ((hp.Γ + 1) * (D : ℝ) ^ (j - 1)) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * (ctx.saveFac * ctx.tailW)))) ?_ ?_
    · refine probOf_biUnion_bound ctx.μ
        ((H.conflictsOfSize j).filter (fun C => ({ctx.cur} : Finset Assign) ⊆ C)) _ hc2
        (by positivity) fun C hC => ?_
      have hCc : C.card = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
      refine probOf_biUnion_bound ctx.μ C _ (by exact_mod_cast (hCc.le.trans hjl)) hB0 fun z' hz'C => ?_
      exact probOf_and_le ctx.μ _ _ hB0 fun hCS =>
        ctx.hih_union C z' ctx.needBreak (j - 1)
          (by rw [card_union_of_inter_eq hCS, hCc, Finset.card_singleton]) (by omega)
          (Finset.mem_union_right _ hz'C)
    · have hDπ : (D : ℝ) ^ (j - 1) * ctx.π ^ (j - 1) ≤ ctx.Rπ ^ hp.ℓ := by
        rw [← mul_pow]
        have h1 : (D : ℝ) * ctx.π ≤ ctx.Rπ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 ctx.hHyp.H1_Q_ge) ctx.hπ0
        exact (pow_le_pow_left₀ (mul_nonneg hDpos.le ctx.hπ0) h1 _).trans
          (pow_le_pow_right₀ ctx.hRπ1 (by omega))
      calc
        ((hp.Γ + 1) * (D : ℝ) ^ (j - 1)) * ((hp.ℓ : ℝ) * (ctx.π ^ (j - 1) * (ctx.saveFac * ctx.tailW)))
            = (hp.Γ + 1) * ((hp.ℓ : ℝ) * (((D : ℝ) ^ (j - 1) * ctx.π ^ (j - 1)) * ctx.saveFac * ctx.tailW)) := by ring
        _ ≤ (hp.Γ + 1) * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * ctx.saveFac * ctx.tailW)) := by
          have := ctx.hsave0; have := ctx.htailW0; gcongr
  · calc
      (hp.ℓ : ℝ) * ((hp.Γ + 1) * ((hp.ℓ : ℝ) * (ctx.Rπ ^ hp.ℓ * ctx.saveFac * ctx.tailW)))
          = (hp.ℓ : ℝ) ^ 2 * (hp.Γ + 1) * (ctx.M ^ 0 * ctx.Rπ ^ hp.ℓ * ctx.saveFac * ctx.tailW) := by ring
      _ ≤ (hp.ℓ : ℝ) ^ 2 * (hp.Γ + 1) * ctx.unitW :=
        mul_le_mul_of_nonneg_left (ctx.hbase_lift (Nat.zero_le _) le_rfl) (by positivity)

end StepCtx

/-- **Unified `AttachProp` Probability Bound** (shared by Case 1 and Case 2). -/
theorem probOf_attachProp_le
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hD : 1 ≤ D) (hHyp : H.SatisfiesHypotheses hp D Q)
    (hpart_le : ∀ x : Assign, ((partnersOf H hp D x).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2) / 3)
    (haug_C2 : ∀ j ∈ Finset.Icc 2 hp.ℓ, ∀ x : Assign,
      (confDegIn (augConflicts H hp D) Finset.univ j x : ℝ) ≤ (hp.Γ + 1) * (D : ℝ) ^ (j - 1))
    (haug_C4 : ∀ x : Assign, ∀ v : Res,
      (((augPairNbrs H hp D x).filter (fun y => v ∈ H.res y)).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2))
    (haug_C5 : ∀ x y : Assign, x ≠ y →
      ((augPairNbrs H hp D x ∩ augPairNbrs H hp D y).card : ℝ) ≤ (D : ℝ) ^ (1 - hp.β / 2))
    (μ : FinDist (Assign → Bool)) {π : ℝ} (hπ0 : 0 ≤ π) (hRπ1 : 1 ≤ (Q : ℝ) * π)
    (Cont : Finset Assign → (Assign → Bool) → Prop)
    (M Ψ : ℝ) (hM1 : 1 ≤ M) (hΨ0 : 0 ≤ Ψ)
    (hCont : ∀ S' : Finset Assign, (S'.card : ℝ) ≤ M → μ.probOf {u | Cont S' u} ≤ π ^ S'.card * Ψ) :
    ∀ (r : ℕ) (S : Finset Assign) (cur : Assign) (needBreak : Bool),
      cur ∈ S →
      (S.card : ℝ) + (r : ℝ) * (hp.ℓ : ℝ) ≤ M →
      μ.probOf {u | AttachProp H hp D Cont S cur r needBreak u} ≤
        (cBranch hp * M ^ hp.ℓ * ((Q : ℝ) * π) ^ hp.ℓ) ^ r *
          (if needBreak then (D : ℝ) ^ (-(hp.β / 3)) else 1) *
          π ^ S.card * Ψ := by
  let Rπ : ℝ := (Q : ℝ) * π
  let stepF : ℝ := cBranch hp * M ^ hp.ℓ * Rπ ^ hp.ℓ
  have hℓ2 : 2 ≤ hp.ℓ := hp.hℓ
  intro r
  induction r with
  | zero =>
      intro S cur needBreak _ hcap
      simp only [Nat.cast_zero, zero_mul, add_zero] at hcap
      cases needBreak
      · simp only [AttachProp, pow_zero, one_mul, Bool.false_eq_true, ↓reduceIte, true_and]
        exact hCont S hcap
      · have hemp : {u : Assign → Bool | AttachProp H hp D Cont S cur 0 true u} = ∅ := by
          ext u; simp [AttachProp]
        rw [hemp, μ.probOf_empty]
        have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
        positivity
  | succ r ih =>
      intro S cur needBreak hcurS hcap
      let tailW : ℝ := stepF ^ r * (π ^ S.card * Ψ)
      have htailW0 : 0 ≤ tailW := by
        have := cBranch_pos hp
        have := le_trans zero_le_one hM1
        have := le_trans zero_le_one hRπ1
        positivity
      have hSM : (S.card : ℝ) ≤ M := by
        have hnn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (hp.ℓ : ℝ) := by positivity
        linarith
      have hcap_add : ∀ {S' : Finset Assign}, S'.card ≤ S.card + hp.ℓ →
          (S'.card : ℝ) + (r : ℝ) * (hp.ℓ : ℝ) ≤ M := by
        intro S' hS'
        have h1 : (S'.card : ℝ) ≤ (S.card : ℝ) + (hp.ℓ : ℝ) := by exact_mod_cast hS'
        push_cast at hcap
        linarith
      let ctx : StepCtx H hp D Q :=
        { hD := hD
          hHyp := hHyp
          hpart_le := hpart_le
          haug_C2 := haug_C2
          haug_C4 := haug_C4
          haug_C5 := haug_C5
          μ := μ
          π := π
          hπ0 := hπ0
          hRπ1 := hRπ1
          M := M
          hM1 := hM1
          tailW := tailW
          htailW0 := htailW0
          S := S
          cur := cur
          hcurS := hcurS
          hSM := hSM
          needBreak := needBreak
          Next := fun S' z' nb u => AttachProp H hp D Cont S' z' r nb u
          hih_eq := fun z' hz' =>
            (ih S z' needBreak hz' (hcap_add (Nat.le_add_right _ _))).trans_eq
              (by dsimp [tailW, stepF, Rπ]; ring)
          hih_ins := fun z' w' nb hz' hw' => by
            have hc : (insert z' S).card = S.card + 1 := Finset.card_insert_of_notMem hz'
            have h := ih (insert z' S) w' nb hw' (hcap_add (by omega))
            rw [hc, pow_succ] at h
            exact h.trans_eq (by dsimp [tailW, stepF, Rπ]; ring)
          hih_union := fun C w' nb n hcard hn hw' => by
            have h := ih (S ∪ C) w' nb hw' (hcap_add (by omega))
            rw [hcard, pow_add] at h
            exact h.trans_eq (by dsimp [tailW, stepF, Rπ]; ring) }
      have h1 := ctx.bound_B1
      have h2a := ctx.bound_B2a
      have h2b := ctx.bound_B2b
      have h2c := ctx.bound_B2c
      have h2d := ctx.bound_B2d
      have h3a := ctx.bound_B3a
      have h3b := ctx.bound_B3b
      have h3c1 := ctx.bound_B3c1
      have h3c2 := ctx.bound_B3c2
      have h3d1 := ctx.bound_B3d1
      have h3d2 := ctx.bound_B3d2
      have h3e := ctx.bound_B3e
      have h3f := ctx.bound_B3f
      have h3g1 := ctx.bound_B3g1
      have h3g2 := ctx.bound_B3g2
      have h3h := ctx.bound_B3h
      have hunion : {u | AttachProp H hp D Cont S cur (r + 1) needBreak u} ⊆
          {u | ∃ z' ∈ S, ctx.Next S z' needBreak u} ∪
          ({u | ∃ v ∈ H.res cur, ∃ w ∈ usedRes H S, w ≠ v ∧
            ∃ z' ∈ H.assignsAt v, z' ∉ S ∧ w ∈ H.res z' ∧ ctx.Next (insert z' S) z' false u} ∪
          ({u | ∃ v ∈ H.res cur, ∃ w ∈ S, ∃ z' ∈ augPairNbrs H hp D w,
            z' ∉ S ∧ v ∈ H.res z' ∧ ctx.Next (insert z' S) z' false u} ∪
          ({u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ P ∈ S.powersetCard (j - 1),
            ∃ C ∈ H.conflictsOfSize j, P ⊆ C ∧ ∃ z' ∈ C, z' ∉ S ∧ ctx.Next (insert z' S) z' false u} ∪
          ({u | ∃ v ∈ H.res cur, ∃ z' ∈ H.assignsAt v, z' ∉ S ∧ ctx.Next (insert z' S) z' needBreak u} ∪
          ({u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ b ∈ Finset.Ico 2 j, ∃ P ∈ S.powersetCard b,
            ∃ C ∈ H.conflictsOfSize j, C ∩ S = P ∧ ∃ z' ∈ C, ctx.Next (S ∪ C) z' false u} ∪
          ({u | ∃ z ∈ partnersOf H hp D cur, z ∉ S ∧
            ∃ z' ∈ ({cur, z} : Finset Assign), ctx.Next (insert z S) z' false u} ∪
          ({u | ∃ w ∈ usedRes H S, ∃ z ∈ H.pairNbrs cur, z ∉ S ∧ w ∈ H.res z ∧
            ∃ z' ∈ ({cur, z} : Finset Assign), ctx.Next (insert z S) z' false u} ∪
          ({u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ usedRes H S, ∃ z ∈ H.assignsAt w, z ≠ cur ∧
            ∃ C ∈ H.conflictsOfSize j, C ∩ S = {cur} ∧ z ∈ C ∧ ∃ z' ∈ C, ctx.Next (S ∪ C) z' false u} ∪
          ({u | ∃ w ∈ S, ∃ z ∈ partnersOf H hp D w, z ∉ S ∧
            ∃ z' ∈ ({cur, z} : Finset Assign), ctx.Next (insert z S) z' false u} ∪
          ({u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ S, ∃ z ∈ partnersOf H hp D w, z ≠ cur ∧
            ∃ C ∈ H.conflictsOfSize j, C ∩ S = {cur} ∧ z ∈ C ∧ ∃ z' ∈ C, ctx.Next (S ∪ C) z' false u} ∪
          ({u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ j' ∈ Finset.Icc 2 hp.ℓ, ∃ p' ∈ Finset.Ico 1 j',
            ∃ P' ∈ S.powersetCard p', ∃ C' ∈ augConflicts H hp D,
              C'.card = j' ∧ C' ∩ S = P' ∧
              ∃ C ∈ H.conflictsOfSize j, C ∩ S = {cur} ∧ (C' \ P') ⊆ C ∧ (C' \ P').card < j - 1 ∧
              ∃ z' ∈ C, ctx.Next (S ∪ C) z' false u} ∪
          ({u | ∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ j' ∈ Finset.Icc 3 hp.ℓ, ∃ p' ∈ Finset.Ico 2 j',
            ∃ P' ∈ S.powersetCard p', ∃ C' ∈ H.conflictsOfSize j',
              C' ∩ S = P' ∧ j' - p' = j - 1 ∧
              ∃ z' ∈ insert cur (C' \ P'), ctx.Next (S ∪ insert cur (C' \ P')) z' false u} ∪
          ({u | ∃ w ∈ S, w ≠ cur ∧ ∃ z ∈ augPairNbrs H hp D cur ∩ augPairNbrs H hp D w,
            z ∉ S ∧ ∃ z' ∈ ({cur, z} : Finset Assign), ctx.Next (insert z S) z' false u} ∪
          ({u | ∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ S, w ≠ cur ∧ ¬ arePartners H hp D cur w ∧
            ∃ Z ∈ H.link (j - 1) cur ∩ H.link (j - 1) w,
              Z.card = j - 1 ∧ Disjoint Z S ∧
              ∃ z' ∈ insert cur Z, ctx.Next (S ∪ insert cur Z) z' false u} ∪
           {u | ∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ C ∈ H.conflictsOfSize j,
            C ∩ S = {cur} ∧ ∃ z' ∈ C, ctx.Next (S ∪ C) z' needBreak u})))))))))))))) :=
        fun _ hu => hu
      have htot : μ.probOf {u | AttachProp H hp D Cont S cur (r + 1) needBreak u} ≤
          cBranch hp * ctx.unitW := by
        have hm := μ.probOf_mono hunion
        have hchain : μ.probOf {u | AttachProp H hp D Cont S cur (r + 1) needBreak u} ≤
            1 * ctx.unitW +
            ((hp.s : ℝ) ^ 2 * ctx.unitW +
            ((hp.s : ℝ) * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 2 * ctx.unitW +
            ((hp.s : ℝ) * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 3 * ctx.unitW +
            (2 * ctx.unitW +
            (2 * (hp.s : ℝ) * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 2 * (hp.s : ℝ) * ctx.unitW +
            (2 * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 2 * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 4 * (hp.Γ + 1) * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 4 * ctx.unitW +
            (2 * ctx.unitW +
            ((hp.ℓ : ℝ) ^ 2 * ctx.unitW +
             (hp.ℓ : ℝ) ^ 2 * (hp.Γ + 1) * ctx.unitW)))))))))))))) := by
          refine hm.trans ((μ.probOf_union_le _ _).trans (add_le_add h1 ?_))
          refine (μ.probOf_union_le _ _).trans (add_le_add h2a ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h2b ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h2c ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h2d ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3a ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3b ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3c1 ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3c2 ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3d1 ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3d2 ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3e ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3f ?_)
          refine (μ.probOf_union_le _ _).trans (add_le_add h3g1 ?_)
          exact (μ.probOf_union_le _ _).trans (add_le_add h3g2 h3h)
        refine hchain.trans_eq ?_
        unfold cBranch
        ring
      refine htot.trans_eq ?_
      change cBranch hp * (M ^ hp.ℓ * Rπ ^ hp.ℓ * (if needBreak then (D : ℝ) ^ (-(hp.β / 3)) else 1) *
          (stepF ^ r * (π ^ S.card * Ψ))) =
        stepF ^ (r + 1) * (if needBreak then (D : ℝ) ^ (-(hp.β / 3)) else 1) * π ^ S.card * Ψ
      rw [pow_succ']
      dsimp [stepF]
      ring

end BranchBounds

end CFJM.Pruning
