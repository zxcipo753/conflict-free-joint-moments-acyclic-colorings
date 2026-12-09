import CFJM.Erasure.Asymptotics

/-!
# Witness-Family Moment Engine for `CFJM.Erasure`

Provides:
1. `Family α`: lightweight finite branching tree of witness prescriptions with compositional
   `eval` and `Has` lemmas.
2. `moment_tail_of_expansion`: unified `k`-th moment induction turning a one-step witness cover
   `X ω ≤ C_omit + (Ext j st).eval ...` and joint prescription bound `pStar^|F| * η^|H|` into
   `Pr(T < X) ≤ (10⁻¹)^k`.
3. `joint_uncond_le_of_meta`: converts Theorem 1(a1) at `i = R` into an unconditional
   compatibility-free bound `Pr(F ⊆ M ∧ H ⊆ vac M) ≤ pStar^|F| * η^|H|` for all `F, H` within the
   cardinality budget.
-/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

/-- Finite branching family of witness values, remembering branch indices even when values collide. -/
structure Family (α : Type) where
  Index : Type
  nodes : Finset Index
  value : Index → α

namespace Family

def one {α : Type} (a : α) : Family α :=
  ⟨Unit, {()}, fun _ => a⟩

def empty {α : Type} : Family α :=
  ⟨Empty, ∅, Empty.elim⟩

def guard {α : Type} (P : Prop) (s : Family α) : Family α := by
  classical
  exact if P then s else empty

def branch {α β : Type} (s : Finset β) (f : β → Family α) : Family α :=
  ⟨Σ i, (f i).Index, s.sigma (fun i => (f i).nodes), fun i => (f i.1).value i.2⟩

def mapVal {α β : Type} (g : α → β) (s : Family α) : Family β :=
  ⟨s.Index, s.nodes, fun i => g (s.value i)⟩

def append {α : Type} (s t : Family α) : Family α :=
  ⟨s.Index ⊕ t.Index, s.nodes.disjSum t.nodes, Sum.elim s.value t.value⟩

def eval {α : Type} (s : Family α) (f : α → ℝ) : ℝ :=
  ∑ i ∈ s.nodes, f (s.value i)

def Has {α : Type} (s : Family α) (a : α) : Prop :=
  ∃ i ∈ s.nodes, s.value i = a

@[simp] lemma eval_one {α : Type} (a : α) (f : α → ℝ) : (one a).eval f = f a := by
  simp [eval, one]

@[simp] lemma eval_empty {α : Type} (f : α → ℝ) : (empty : Family α).eval f = 0 := by
  simp [eval, empty]

lemma eval_guard {α : Type} (P : Prop) (s : Family α) (f : α → ℝ) :
    (guard P s).eval f = if P then s.eval f else 0 := by
  classical
  unfold guard
  split_ifs <;> simp

lemma eval_guard_le {α : Type} (P : Prop) (s : Family α) {f : α → ℝ}
    (hf : ∀ a, s.Has a → 0 ≤ f a) :
    (guard P s).eval f ≤ s.eval f := by
  rw [eval_guard]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun i hi => hf _ ⟨i, hi, rfl⟩

@[simp] lemma eval_branch {α β : Type} (s : Finset β) (t : β → Family α) (f : α → ℝ) :
    (branch s t).eval f = ∑ i ∈ s, (t i).eval f := by
  simp [eval, branch, Finset.sum_sigma]

@[simp] lemma eval_mapVal {α β : Type} (g : α → β) (s : Family α) (f : β → ℝ) :
    (mapVal g s).eval f = s.eval (fun a => f (g a)) := rfl

@[simp] lemma eval_append {α : Type} (s t : Family α) (f : α → ℝ) :
    (s.append t).eval f = s.eval f + t.eval f := by
  simp [eval, append, Finset.sum_disjSum]

lemma eval_mono {α : Type} (s : Family α) {f g : α → ℝ} (h : ∀ a, s.Has a → f a ≤ g a) :
    s.eval f ≤ s.eval g :=
  Finset.sum_le_sum fun i hi => h _ ⟨i, hi, rfl⟩

lemma eval_nonneg {α : Type} (s : Family α) {f : α → ℝ} (h : ∀ a, s.Has a → 0 ≤ f a) :
    0 ≤ s.eval f :=
  Finset.sum_nonneg fun i hi => h _ ⟨i, hi, rfl⟩

lemma eval_const_mul {α : Type} (s : Family α) (c : ℝ) (f : α → ℝ) :
    s.eval (fun a => c * f a) = c * s.eval f := by
  simp [eval, Finset.mul_sum]

lemma has_one {α : Type} (a : α) : (one a).Has a :=
  ⟨(), Finset.mem_singleton_self _, rfl⟩

lemma has_one_iff {α : Type} {a b : α} : (one a).Has b ↔ a = b := by
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · rintro rfl; exact has_one a

lemma has_empty_iff {α : Type} {a : α} : ¬ (empty : Family α).Has a := by
  rintro ⟨i, _⟩
  exact Empty.elim i

lemma has_guard {α : Type} {P : Prop} (h : P) {s : Family α} {a : α} (ha : s.Has a) :
    (guard P s).Has a := by
  classical
  simpa [guard, h] using ha

lemma has_guard_iff {α : Type} {P : Prop} {s : Family α} {a : α} :
    (guard P s).Has a ↔ P ∧ s.Has a := by
  classical
  unfold guard
  by_cases h : P
  · simp [h]
  · simp [h, has_empty_iff]

lemma has_branch {α β : Type} (s : Finset β) (f : β → Family α) {b : β} (hb : b ∈ s)
    {a : α} (ha : (f b).Has a) : (branch s f).Has a := by
  rcases ha with ⟨i, hi, rfl⟩
  exact ⟨⟨b, i⟩, Finset.mem_sigma.2 ⟨hb, hi⟩, rfl⟩

lemma has_branch_iff {α β : Type} {s : Finset β} {f : β → Family α} {a : α} :
    (branch s f).Has a ↔ ∃ b ∈ s, (f b).Has a := by
  constructor
  · rintro ⟨⟨b, i⟩, hmem, rfl⟩
    rcases Finset.mem_sigma.1 hmem with ⟨hb, hi⟩
    exact ⟨b, hb, i, hi, rfl⟩
  · rintro ⟨b, hb, ha⟩
    exact has_branch s f hb ha

lemma has_mapVal {α β : Type} (g : α → β) {s : Family α} {a : α} (h : s.Has a) :
    (mapVal g s).Has (g a) := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

lemma has_mapVal_iff {α β : Type} {g : α → β} {s : Family α} {b : β} :
    (mapVal g s).Has b ↔ ∃ a, s.Has a ∧ g a = b := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨s.value i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact has_mapVal g ha

lemma has_append_left {α : Type} {s t : Family α} {a : α} (h : s.Has a) :
    (s.append t).Has a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨Sum.inl i, Finset.inl_mem_disjSum.2 hi, rfl⟩

lemma has_append_right {α : Type} {s t : Family α} {a : α} (h : t.Has a) :
    (s.append t).Has a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨Sum.inr i, Finset.inr_mem_disjSum.2 hi, rfl⟩

lemma has_append_iff {α : Type} {s t : Family α} {a : α} :
    (s.append t).Has a ↔ s.Has a ∨ t.Has a := by
  constructor
  · rintro ⟨i | i, hi, rfl⟩
    · exact Or.inl ⟨i, Finset.inl_mem_disjSum.1 hi, rfl⟩
    · exact Or.inr ⟨i, Finset.inr_mem_disjSum.1 hi, rfl⟩
  · rintro (h | h)
    · exact has_append_left h
    · exact has_append_right h

/-- If a `Family` of `(State, obj)` pairs covers every element of a realized set `S` via some
realized branch, then `S.card ≤ eval` of the realized indicators. -/
lemma card_le_eval_of_cover {α β : Type} [DecidableEq β]
    (fam : Family (α × β)) (S : Finset β) (Real : α → Prop)
    (hcov : ∀ b ∈ S, ∃ a, fam.Has (a, b) ∧ Real a) :
    (S.card : ℝ) ≤ fam.eval (fun p => if Real p.1 then (1 : ℝ) else 0) := by
  classical
  have hsub : S ⊆ (fam.nodes.filter (fun i => Real (fam.value i).1)).image
      (fun i => (fam.value i).2) := by
    intro b hb
    rcases hcov b hb with ⟨a, ⟨i, hi, hval⟩, hreal⟩
    refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, ?_⟩, ?_⟩
    · rw [hval]; exact hreal
    · rw [hval]
  calc (S.card : ℝ)
      ≤ (((fam.nodes.filter (fun i => Real (fam.value i).1)).image
          (fun i => (fam.value i).2)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((fam.nodes.filter (fun i => Real (fam.value i).1)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
    _ = fam.eval (fun p => if Real p.1 then (1 : ℝ) else 0) := by
          simp [eval, Finset.sum_boole]

end Family

/-- **Unified Moment-Expansion Tail Theorem**:
If a nonnegative integer random variable `X` admits a one-step witness family `Ext j st` expanding
any reachable state `st` (tracking prescribed assignments `stF st`, vacant resources `stH st`, and
optional auxiliary history) with omitted count `≤ C_omit` and incremental weight `≤ A₀`, then
`E[X^k] ≤ (C_omit + A₀)^k` and (when `10 * (C_omit + A₀) ≤ T`) `Pr(T < X) ≤ (10⁻¹)^k`. -/
theorem moment_tail_of_expansion
    {Ω : Type*} {Assign Res State : Type} [Fintype Ω] [DecidableEq Assign] [DecidableEq Res]
    (μ : FinDist Ω)
    (M : Ω → Finset Assign) (vac : Ω → Finset Res)
    (X : Ω → ℕ)
    (stF : State → Finset Assign) (stH : State → Finset Res)
    (Inv : ℕ → State → Prop)
    (hInv_mono : ∀ j st, Inv j st → Inv (j + 1) st)
    (st₀ : State) (hF₀ : stF st₀ = ∅) (hH₀ : stH st₀ = ∅) (hInv₀ : Inv 0 st₀)
    (k : ℕ) {pStar η C_omit A₀ T : ℝ}
    (hpStar : 0 ≤ pStar) (hη : 0 ≤ η) (hC : 0 ≤ C_omit) (hA : 0 ≤ A₀) (hT : 0 < T)
    (hjoint : ∀ st : State, Inv k st →
      μ.probOf {ω | stF st ⊆ M ω ∧ stH st ⊆ vac ω} ≤
        pStar ^ (stF st).card * η ^ (stH st).card)
    (Ext : ∀ (_j : ℕ), State → Family State)
    (hExt_inv : ∀ j < k, ∀ st, Inv j st → ∀ st', (Ext j st).Has st' →
      Inv (j + 1) st' ∧ stF st ⊆ stF st' ∧ stH st ⊆ stH st')
    (hExt_cover : ∀ j < k, ∀ st, Inv j st → ∀ ω,
      stF st ⊆ M ω → stH st ⊆ vac ω →
      (X ω : ℝ) ≤ C_omit +
        (Ext j st).eval (fun st' => if stF st' ⊆ M ω ∧ stH st' ⊆ vac ω then 1 else 0))
    (hExt_weight : ∀ j < k, ∀ st, Inv j st →
      (Ext j st).eval (fun st' =>
        pStar ^ ((stF st').card - (stF st).card) * η ^ ((stH st').card - (stH st).card)) ≤ A₀)
    (hCA : 10 * (C_omit + A₀) ≤ T) :
    μ.probOf {ω | T < (X ω : ℝ)} ≤ (10 : ℝ)⁻¹ ^ k := by
  classical
  let Realized : State → Ω → Prop := fun st ω => stF st ⊆ M ω ∧ stH st ⊆ vac ω
  have hInv_le : ∀ {a b : ℕ} {st : State}, a ≤ b → Inv a st → Inv b st := by
    intro a b st hab h
    induction hab with
    | refl => exact h
    | step _ ih => exact hInv_mono _ _ ih
  have hmain : ∀ m : ℕ, m ≤ k → ∀ st : State, Inv (k - m) st →
      μ.expect (fun ω => if Realized st ω then (X ω : ℝ) ^ m else 0) ≤
        pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m := by
    intro m
    induction m with
    | zero =>
      intro _ st hInv
      have hEq : μ.expect (fun ω => if Realized st ω then (X ω : ℝ) ^ 0 else 0) =
          μ.probOf {ω | Realized st ω} := by
        rw [← μ.expect_ind]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : Realized st ω <;> simp [FinDist.ind, h]
      rw [hEq, pow_zero, mul_one]
      exact hjoint st (by simpa using hInv)
    | succ m ih =>
      intro hmk st hInv
      let j : ℕ := k - (m + 1)
      have hjk : j < k := by dsimp [j]; omega
      have hj1 : j + 1 = k - m := by dsimp [j]; omega
      have hInv_j : Inv j st := hInv
      have hInv_j1 : Inv (k - m) st := hj1 ▸ hInv_mono j st hInv_j
      have hpt : ∀ ω : Ω,
          (if Realized st ω then (X ω : ℝ) ^ (m + 1) else 0) ≤
            C_omit * (if Realized st ω then (X ω : ℝ) ^ m else 0) +
              ∑ i ∈ (Ext j st).nodes,
                (if Realized ((Ext j st).value i) ω then (X ω : ℝ) ^ m else 0) := by
        intro ω
        by_cases hR : Realized st ω
        · simp only [hR, ↓reduceIte, pow_succ']
          have hcov := hExt_cover j hjk st hInv_j ω hR.1 hR.2
          have hmul := mul_le_mul_of_nonneg_right hcov (pow_nonneg (Nat.cast_nonneg (X ω)) m)
          rw [add_mul, Family.eval, Finset.sum_mul] at hmul
          refine hmul.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
          by_cases hR' : Realized ((Ext j st).value i) ω
          · simp [Realized] at hR' ⊢
          · simp [Realized] at hR' ⊢
        · simp only [hR, ↓reduceIte, mul_zero, zero_add]
          exact Finset.sum_nonneg fun i _ => by
            split_ifs
            · exact pow_nonneg (Nat.cast_nonneg _) m
            · exact le_rfl
      have hexp := μ.expect_mono hpt
      rw [μ.expect_add, μ.expect_const_mul, μ.expect_sum] at hexp
      have hterm1 : C_omit * μ.expect (fun ω => if Realized st ω then (X ω : ℝ) ^ m else 0) ≤
          C_omit * (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) :=
        mul_le_mul_of_nonneg_left (ih (by omega) st hInv_j1) hC
      have hterm2 : ∑ i ∈ (Ext j st).nodes,
            μ.expect (fun ω => if Realized ((Ext j st).value i) ω then (X ω : ℝ) ^ m else 0) ≤
          (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) * A₀ := by
        have hstep : ∀ i ∈ (Ext j st).nodes,
            μ.expect (fun ω => if Realized ((Ext j st).value i) ω then (X ω : ℝ) ^ m else 0) ≤
              (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) *
                (pStar ^ ((stF ((Ext j st).value i)).card - (stF st).card) *
                  η ^ ((stH ((Ext j st).value i)).card - (stH st).card)) := by
          intro i hi
          have ⟨hInv', hFsub, hHsub⟩ := hExt_inv j hjk st hInv_j _ ⟨i, hi, rfl⟩
          have hih := ih (by omega) _ (hj1 ▸ hInv')
          have hFc : (stF st).card ≤ (stF ((Ext j st).value i)).card := Finset.card_le_card hFsub
          have hHc : (stH st).card ≤ (stH ((Ext j st).value i)).card := Finset.card_le_card hHsub
          have hpF : pStar ^ (stF ((Ext j st).value i)).card =
              pStar ^ (stF st).card * pStar ^ ((stF ((Ext j st).value i)).card - (stF st).card) := by
            rw [← pow_add, Nat.add_sub_of_le hFc]
          have hpH : η ^ (stH ((Ext j st).value i)).card =
              η ^ (stH st).card * η ^ ((stH ((Ext j st).value i)).card - (stH st).card) := by
            rw [← pow_add, Nat.add_sub_of_le hHc]
          rw [hpF, hpH] at hih
          calc μ.expect (fun ω => if Realized ((Ext j st).value i) ω then (X ω : ℝ) ^ m else 0)
              ≤ pStar ^ (stF st).card * pStar ^ ((stF ((Ext j st).value i)).card - (stF st).card) *
                  (η ^ (stH st).card * η ^ ((stH ((Ext j st).value i)).card - (stH st).card)) *
                  (C_omit + A₀) ^ m := hih
            _ = (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) *
                  (pStar ^ ((stF ((Ext j st).value i)).card - (stF st).card) *
                    η ^ ((stH ((Ext j st).value i)).card - (stH st).card)) := by ring
        calc ∑ i ∈ (Ext j st).nodes,
              μ.expect (fun ω => if Realized ((Ext j st).value i) ω then (X ω : ℝ) ^ m else 0)
            ≤ ∑ i ∈ (Ext j st).nodes,
                (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) *
                  (pStar ^ ((stF ((Ext j st).value i)).card - (stF st).card) *
                    η ^ ((stH ((Ext j st).value i)).card - (stH st).card)) :=
              Finset.sum_le_sum hstep
          _ = (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) *
                (Ext j st).eval (fun st' =>
                  pStar ^ ((stF st').card - (stF st).card) *
                    η ^ ((stH st').card - (stH st).card)) := by
              rw [← Finset.mul_sum]; rfl
          _ ≤ (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) * A₀ :=
              mul_le_mul_of_nonneg_left (hExt_weight j hjk st hInv_j)
                (mul_nonneg (mul_nonneg (pow_nonneg hpStar _) (pow_nonneg hη _))
                  (pow_nonneg (add_nonneg hC hA) _))
      calc μ.expect (fun ω => if Realized st ω then (X ω : ℝ) ^ (m + 1) else 0)
          ≤ C_omit * (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) +
              (pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ m) * A₀ :=
            hexp.trans (add_le_add hterm1 hterm2)
        _ = pStar ^ (stF st).card * η ^ (stH st).card * (C_omit + A₀) ^ (m + 1) := by
            rw [pow_succ]; ring
  have hmom := hmain k le_rfl st₀ (by simpa using hInv₀)
  have hReal0 : ∀ ω, Realized st₀ ω := fun ω => ⟨by simp [hF₀], by simp [hH₀]⟩
  simp only [hReal0, ↓reduceIte, hF₀, hH₀, Finset.card_empty, pow_zero, one_mul] at hmom
  exact tail_of_moment_pow μ X k (add_nonneg hC hA) hT hCA hmom

/-- Converts Theorem 1(a1) at `i = R` into a compatibility-free joint bound: incompatible `(F, H)`
automatically have probability `0 ≤ pStar^|F| * η^|H|`. -/
lemma joint_uncond_le_of_meta
    {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign)
    {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset Assign)
    (hcf : ∀ ω, H.IsConflictFree (M ω))
    {Q M_cap : ℕ} {τ ζ ε pStar η : ℝ}
    (hpStar_nn : 0 ≤ pStar) (hη_nn : 0 ≤ η)
    (hpStar_ge : (τ + ε) / (Q : ℝ) ≤ pStar)
    (hη_fac_nn : ∀ v : Res, v ∈ H.targets →
      0 ≤ min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε))
    (hη_ge : ∀ v : Res, v ∈ H.targets →
      min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε) ≤ η)
    (hmeta : ∀ (F : Finset Assign) (Hset : Finset Res),
      H.IsMatching F →
      (∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x) →
      F.card + Hset.card ≤ M_cap →
      μ.probOf {ω | F ⊆ M ω ∧ Hset ⊆ H.vac (M ω)} ≤
        ((τ + ε) / (Q : ℝ)) ^ F.card *
          ∏ v ∈ Hset, min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε))
    (hτ_nn : 0 ≤ (τ + ε) / (Q : ℝ))
    (F : Finset Assign) (Hset : Finset Res)
    (hHtgt : Hset ⊆ H.targets)
    (hcard : F.card + Hset.card ≤ M_cap) :
    μ.probOf {ω | F ⊆ M ω ∧ Hset ⊆ H.vac (M ω)} ≤ pStar ^ F.card * η ^ Hset.card := by
  by_cases hcomp : H.IsMatching F ∧ (∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x)
  · have hraw := hmeta F Hset hcomp.1 hcomp.2 hcard
    have hFpow : ((τ + ε) / (Q : ℝ)) ^ F.card ≤ pStar ^ F.card :=
      pow_le_pow_left₀ hτ_nn hpStar_ge F.card
    have hHprod : ∏ v ∈ Hset, min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε) ≤
        η ^ Hset.card := by
      calc ∏ v ∈ Hset, min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε)
          ≤ ∏ _v ∈ Hset, η := Finset.prod_le_prod₀ (fun v hv => hη_fac_nn v (hHtgt hv))
              (fun v hv => hη_ge v (hHtgt hv))
        _ = η ^ Hset.card := by simp
    have hHnn : 0 ≤ ∏ v ∈ Hset, min (1 : ℝ) (1 - τ * (H.resDeg v : ℝ) / (Q : ℝ) + ζ + ε) :=
      Finset.prod_nonneg fun v hv => hη_fac_nn v (hHtgt hv)
    exact hraw.trans (mul_le_mul hFpow hHprod hHnn (pow_nonneg hpStar_nn _))
  · have hempty : {ω | F ⊆ M ω ∧ Hset ⊆ H.vac (M ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hFM, hHv⟩
      apply hcomp
      refine ⟨fun x hx y hy hne => (hcf ω).1 x (hFM hx) y (hFM hy) hne, fun x hx v hv => ?_⟩
      exact (Finset.mem_filter.1 (hHv hv)).2 x (hFM hx)
    rw [hempty, μ.probOf_empty]
    exact mul_nonneg (pow_nonneg hpStar_nn _) (pow_nonneg hη_nn _)

end

end CFJM.Erasure
