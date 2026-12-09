import CFJM.Nibble.TreeSupports
import CFJM.ProbTools.Inequalities

/-! # Fixed-host marginals of the conditional nibble -/

namespace CFJM.Nibble

open scoped BigOperators
open CFJM.SpecGate CFJM.ProbTools CFJM.Contracts

noncomputable section

private theorem prob_exists_le {α ι : Type*} [Fintype α] (μ : FinDist α) (t : Finset ι)
    (E : ι → Set α) {b : ℝ} (hb : ∀ j ∈ t, μ.probOf (E j) ≤ b) :
    μ.probOf {ω | ∃ j ∈ t, ω ∈ E j} ≤ (t.card : ℝ) * b := by
  classical
  have he : {ω | ∃ j ∈ t, ω ∈ E j} = ⋃ j ∈ t, E j := by ext; simp
  rw [he]
  exact (μ.probOf_biUnion_le t E).trans ((Finset.sum_le_sum hb).trans_eq (by simp))

private theorem pairs_card_le {α : Type*} (t : Finset α) :
    ((t.powersetCard 2).card : ℝ) ≤ (t.card : ℝ)^2 / 2 := by
  rw [Finset.card_powersetCard, Nat.choose_two_right, le_div_iff₀ (by norm_num : (0:ℝ) < 2), sq]
  exact_mod_cast (Nat.div_mul_le_self (t.card * (t.card - 1)) 2).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le ..))

section Host

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
variable (H : MatchingHostSpec Res Assign) (𝒞 : Finset (Finset Assign)) (cal : MetaCalendar) {D : ℕ}
variable (hKd : cal.K ≤ cal.d D) {S : Finset Assign}

local notation "Ω" => Assign → Option (Fin cal.R) × (Fin cal.R → Bool)
local notation "P" => nibbleCondDist H 𝒞 cal hKd S
local notation "F" => Factor Res Assign

variable (hS : IsPrunedHost H 𝒞 cal D S)

set_option quotPrecheck false
local notation "W" => fun (rk : Ω) => willing H 𝒞 S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Sig" => fun (rk : Ω) => signalsAt H 𝒞 S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Pass" => fun (rk : Ω) => factorPassesAt H 𝒞 S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Sel" => fun (rk : Ω) => selectedAt H 𝒞 S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "ByRound" => fun (rk : Ω) => selectedBy H 𝒞 S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "M" => fun (rk : Ω) => nibbleMatching H 𝒞 S (fun y => (rk y).1) (fun y => (rk y).2)

private abbrev coord (x : Assign) :=
  (rawTimeDist cal hKd).prod (prodDist fun i : Fin cal.R =>
    FinDist.bernoulli (aProbClamped H 𝒞 cal D S i.val x)
      (aProbClamped_nonneg H 𝒞 cal D S i.val x) (aProbClamped_le_one H 𝒞 cal D S i.val x))

private theorem signals_step {i : ℕ} (hi : i < cal.R) {y : Assign} {h : F}
    (ih : ∀ s : Fin i, (P).probOf {rk | W rk s.val y h = true} = wProb H 𝒞 cal D S s.val y h) :
    (P).probOf {rk | Sig rk i y h = true} = zProb H 𝒞 cal D S i y h := by
  classical
  let A : Set Ω := {rk | (rk y).1 = some ⟨i, hi⟩}
  let B (s : Fin i) : Set Ω := {rk | W rk s.val y h = true}
  have he : {rk : Ω | Sig rk i y h = true} = A ∪ ⋃ s ∈ Finset.univ, B s := by
    ext rk
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_const,
      A, B, signalsAt_eq_true_iff, exists_prop_of_true hi]
  have raw (rk : Ω) (s : Fin i) (hs : rk ∈ B s) :
      (rk y).1 = some ⟨s.val, s.isLt.trans hi⟩ :=
    (willing_implies_raw (show W rk s.val y h = true from hs)).choose_spec.2.1
  rw [he, (P).probOf_union_eq_of_disjoint, probOf_disjoint_union, zProb]
  · exact congrArg₂ (· + ·) (nibbleCondDist_probOf_raw_some H 𝒞 cal hKd S y _)
      (Finset.sum_congr rfl fun s _ => ih s)
  · intro a _ b _ hn
    apply Set.disjoint_left.mpr
    intro rk ha hb
    have hra : (rk y).1 = some ⟨a.val, a.isLt.trans hi⟩ := raw rk a ha
    have hrb : (rk y).1 = some ⟨b.val, b.isLt.trans hi⟩ := raw rk b hb
    exact hn (Fin.ext (congrArg (fun x : Fin cal.R => x.val) (Option.some.inj (hra.symm.trans hrb))))
  · apply Set.disjoint_left.mpr
    intro rk ha hb
    obtain ⟨s, _, hs⟩ := Set.mem_iUnion₂.mp hb
    have hrs : (rk y).1 = some ⟨s.val, s.isLt.trans hi⟩ := raw rk s hs
    exact s.isLt.ne (congrArg Fin.val (Option.some.inj (hrs.symm.trans ha)))

include hS in
private theorem passes_step (i : Fin cal.R)
    (hz : ∀ y ∈ S, ∀ h ∈ activeFactorsAt H 𝒞 S y,
      (P).probOf {rk | Sig rk i.val y h = true} = zProb H 𝒞 cal D S i.val y h)
    {x : Assign} {h : F} (hh : h ∈ activeFactorsAt H 𝒞 S x) :
    (P).probOf {rk | Pass rk i.val x h = true} = passProb H 𝒞 cal D S i.val h x := by
  classical
  let t := (factorMembers H S h).erase x
  let A (y : Assign) : Set Ω := {rk | Sig rk i.val y h = true}
  let supp (y : Assign) := branchSupp H 𝒞 S (.inl y) (.inr h) (2 * i.val)
  have ht (y : Assign) (hy : y ∈ t) : y ∈ S ∧ h ∈ activeFactorsAt H 𝒞 S y :=
    mem_factorMembers_of_active H 𝒞 S hh (Finset.mem_of_mem_erase hy)
  have dep (y : Assign) (hy : y ∈ t) : EventDependsOn (A y) (supp y) :=
    signalsAt_dependsOn_branchSupp H 𝒞 hS (ht y hy).1 (ht y hy).2 i.isLt
  have adj (y : Assign) (hy : y ∈ t) : (incGraph H 𝒞 S).Adj (.inr h) (.inl y) :=
    (incMeets_iff_mem_activeFactorsAt H 𝒞 S y h).2 (ht y hy)
  have hd : (t : Set Assign).PairwiseDisjoint supp := by
    intro y hy z hz hn
    apply branchSupp_disjoint_of_adj H 𝒞 hS (adj y hy) (adj z hz) (by simpa using hn)
    have := i.isLt
    unfold MetaCalendar.T MetaCalendar.t
    omega
  cases h with
  | inl v =>
    have he : {rk : Ω | Pass rk i.val x (.inl v) = true} = ⋂ y ∈ t, (A y)ᶜ := by
      ext rk
      change (Pass rk i.val x (.inl v) = true) ↔ _
      rw [factorPassesAt_eq_true_iff]
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      exact forall₂_congr fun _ _ => Bool.eq_false_iff
    have hind := prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
      (coord H 𝒞 cal hKd (S := S)) t (fun y => (A y)ᶜ) supp
      (fun y hy => eventDependsOn_compl (dep y hy)) hd
    change (P).probOf (⋂ y ∈ t, (A y)ᶜ) = _ at hind
    rw [he, hind]
    exact Finset.prod_congr rfl fun y hy => ((P).probOf_compl (A y)).trans
      (congrArg (1 - ·) (hz y (ht y hy).1 _ (ht y hy).2))
  | inr C =>
    have he : {rk : Ω | Pass rk i.val x (.inr C) = true} = (⋂ y ∈ t, A y)ᶜ := by
      ext rk
      change (Pass rk i.val x (.inr C) = true) ↔ _
      rw [factorPassesAt_eq_true_iff]
      simp only [Set.mem_compl_iff, Set.mem_iInter]
      constructor
      · rintro ⟨y, hy, hf⟩ hall
        exact (Bool.eq_false_iff.mp hf) (hall y hy)
      · intro hn
        by_contra hnone
        apply hn
        intro y hy
        exact Bool.eq_true_of_ne_false fun hf => hnone ⟨y, hy, hf⟩
    have hind := prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
      (coord H 𝒞 cal hKd (S := S)) t A supp dep hd
    change (P).probOf (⋂ y ∈ t, A y) = _ at hind
    rw [he, (P).probOf_compl, hind]
    exact congrArg (1 - ·) (Finset.prod_congr rfl fun y hy => hz y (ht y hy).1 _ (ht y hy).2)

include hS in
private theorem passes_with_coin (i : Fin cal.R) {x : Assign} (hx : x ∈ S)
    (t : Finset F) (ht : t ⊆ activeFactorsAt H 𝒞 S x)
    (hp : ∀ h ∈ activeFactorsAt H 𝒞 S x,
      (P).probOf {rk | Pass rk i.val x h = true} = passProb H 𝒞 cal D S i.val h x) :
    (P).probOf {rk | ((rk x).1 = some i ∧ (rk x).2 i = true) ∧
        ∀ h ∈ t, Pass rk i.val x h = true} =
      cal.μ D * aProb H 𝒞 cal D S i.val x * ∏ h ∈ t, passProb H 𝒞 cal D S i.val h x := by
  classical
  have hb : 0 ≤ bProb H 𝒞 cal D S i.val x := by
    apply Finset.prod_nonneg
    intro h hh
    rw [← hp h hh]
    exact (P).probOf_nonneg _
  have ha : aProbClamped H 𝒞 cal D S i.val x = aProb H 𝒞 cal D S i.val x := by
    apply max_eq_right
    dsimp only [aProb]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (div_nonneg cal.τ_pos.le (mul_nonneg (Nat.cast_nonneg _) hb))
  let A : Set Ω := {rk | (rk x).1 = some i ∧ (rk x).2 i = true}
  let B (h : F) : Set Ω := {rk | Pass rk i.val x h = true}
  let supp (h : F) := branchSupp H 𝒞 S (.inr h) (.inl x) (2 * i.val + 1)
  have dep (h) (hh : h ∈ t) : EventDependsOn (B h) (supp h) :=
    factorPassesAt_dependsOn_branchSupp H 𝒞 hS hx (ht hh) i.isLt
  have hA : EventDependsOn A {x} := by
    intro a b hab
    simp only [A, Set.mem_ofPred_eq, hab x (Finset.mem_singleton_self x)]
  have hdis : Disjoint {x} (t.biUnion supp) := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_biUnion, not_exists, not_and] using
      (show ∀ h ∈ t, x ∉ supp h from fun _ _ => notMem_branchSupp_self H 𝒞)
  have adj (h) (hh : h ∈ t) : (incGraph H 𝒞 S).Adj (.inl x) (.inr h) :=
    (incMeets_iff_mem_activeFactorsAt H 𝒞 S x h).2 ⟨hx, ht hh⟩
  have hd : (t : Set F).PairwiseDisjoint supp := by
    intro a ha b hb' hn
    apply branchSupp_disjoint_of_adj H 𝒞 hS (adj a ha) (adj b hb') (by simpa using hn)
    have := i.isLt
    unfold MetaCalendar.T MetaCalendar.t
    omega
  have he : {rk : Ω | ((rk x).1 = some i ∧ (rk x).2 i = true) ∧
      ∀ h ∈ t, Pass rk i.val x h = true} = A ∩ ⋂ h ∈ t, B h := by ext rk; simp [A, B]
  have hinter := prodDist_probOf_inter_eq_mul_of_disjoint (coord H 𝒞 cal hKd (S := S)) hA
    (eventDependsOn_biInter t B supp dep) hdis
  have hbi := prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint (coord H 𝒞 cal hKd (S := S))
    t B supp dep hd
  change (P).probOf (A ∩ ⋂ h ∈ t, B h) = (P).probOf A * (P).probOf (⋂ h ∈ t, B h) at hinter
  change (P).probOf (⋂ h ∈ t, B h) = ∏ h ∈ t, (P).probOf (B h) at hbi
  rw [he, ← ha, hinter, hbi, nibbleCondDist_probOf_raw_keep H 𝒞 cal hKd S x i]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun h hh => hp h (ht hh))

include hS in
theorem willing_probOf_eq_wProb {i : ℕ} (hi : i < cal.R) {x : Assign} (hx : x ∈ S)
    {h : F} (hh : h ∈ activeFactorsAt H 𝒞 S x) :
    (P).probOf {rk | W rk i x h = true} = wProb H 𝒞 cal D S i x h := by
  suffices hall : ∀ n, n < cal.R → ∀ y ∈ S, ∀ g ∈ activeFactorsAt H 𝒞 S y,
      (P).probOf {rk | W rk n y g = true} = wProb H 𝒞 cal D S n y g by
    exact hall i hi x hx h hh
  intro n
  induction n using Nat.strong_induction_on with
  | h i ih =>
    intro hi x hx h _hh
    have hz (y : Assign) (hy : y ∈ S) (g : F) (hg : g ∈ activeFactorsAt H 𝒞 S y) :
        (P).probOf {rk | Sig rk i y g = true} = zProb H 𝒞 cal D S i y g :=
      signals_step H 𝒞 cal hKd hi fun s => ih s.val s.isLt (s.isLt.trans hi) y hy g hg
    rw [wProb_eq_unfold]
    refine Eq.trans ?_ (passes_with_coin H 𝒞 cal hKd hS ⟨i, hi⟩ hx _
      (Finset.erase_subset h _) (fun _ hg => passes_step H 𝒞 cal hKd hS ⟨i, hi⟩ hz hg))
    apply (P).probOf_congr
    intro rk
    simp only [Set.mem_ofPred_eq, willing_eq_true_iff, exists_prop_of_true hi, hx, true_and,
      and_assoc]

include hS in
theorem signalsAt_probOf_eq_zProb {i : ℕ} (hi : i < cal.R) {y : Assign} (hy : y ∈ S)
    {h : F} (hh : h ∈ activeFactorsAt H 𝒞 S y) :
    (P).probOf {rk | Sig rk i y h = true} = zProb H 𝒞 cal D S i y h :=
  signals_step H 𝒞 cal hKd hi fun s => willing_probOf_eq_wProb H 𝒞 cal hKd hS (s.isLt.trans hi) hy hh

include hS in
theorem factorPassesAt_probOf_eq_passProb {i : ℕ} (hi : i < cal.R) {x : Assign}
    {h : F} (hh : h ∈ activeFactorsAt H 𝒞 S x) :
    (P).probOf {rk | Pass rk i x h = true} = passProb H 𝒞 cal D S i h x :=
  passes_step H 𝒞 cal hKd hS ⟨i, hi⟩ (fun _ hy _ hg => signalsAt_probOf_eq_zProb H 𝒞 cal hKd hS hi hy hg) hh

include hS in
theorem selectedAt_probOf_eq {x : Assign} (hx : x ∈ S) {i : ℕ} (hi : i < cal.R) :
    (P).probOf {rk | Sel rk i x = true} =
      cal.μ D * aProb H 𝒞 cal D S i x * bProb H 𝒞 cal D S i x := by
  refine Eq.trans ?_ (passes_with_coin H 𝒞 cal hKd hS ⟨i, hi⟩ hx _ (fun _ h => h)
    (fun _ hh => factorPassesAt_probOf_eq_passProb H 𝒞 cal hKd hS hi hh))
  apply (P).probOf_congr
  intro rk
  simp only [Set.mem_ofPred_eq, selectedAt_eq_true_iff, exists_prop_of_true hi, hx, true_and,
    and_assoc]

include hS in
theorem selectedAt_probOf_le {x : Assign} (hx : x ∈ S) {i : ℕ} (hi : i < cal.R) :
    (P).probOf {rk | Sel rk i x = true} ≤ cal.τ / ((cal.R : ℝ) * cal.d D) := by
  rw [selectedAt_probOf_eq H 𝒞 cal hKd hS hx hi]
  have hb : 0 ≤ bProb H 𝒞 cal D S i x := by
    apply Finset.prod_nonneg
    intro h hh
    rw [← factorPassesAt_probOf_eq_passProb H 𝒞 cal hKd hS hi hh]
    exact (P).probOf_nonneg _
  rcases hb.eq_or_lt with he | hpos
  · rw [← he, mul_zero]
    exact div_nonneg cal.τ_pos.le (by positivity)
  · have ha : aProb H 𝒞 cal D S i x ≤ cal.τ / ((cal.K : ℝ) * bProb H 𝒞 cal D S i x) := by
      dsimp only [aProb]
      rw [ite_eq_right hpos.ne']
      exact min_le_right ..
    calc
      _ ≤ cal.μ D * (cal.τ / ((cal.K : ℝ) * bProb H 𝒞 cal D S i x)) *
            bProb H 𝒞 cal D S i x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (μ_nonneg cal D)) hpos.le
      _ = _ := by
        have hK : (0 : ℝ) < cal.K := Nat.cast_pos.mpr cal.K_pos
        unfold MetaCalendar.μ
        field_simp

private theorem selectedBy_sum (x : Assign) {k : ℕ} (hk : k ≤ cal.R) :
    (P).probOf {rk | ByRound rk k x} =
      ∑ j : Fin k, (P).probOf {rk | Sel rk j.val x = true} := by
  classical
  let E (j : Fin k) : Set Ω := {rk | Sel rk j.val x = true}
  have he : {rk : Ω | ByRound rk k x} = ⋃ j ∈ Finset.univ, E j := by
    ext rk
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_ofPred_eq, selectedBy, E]
    exact ⟨fun ⟨j, hj, hs⟩ => ⟨⟨j, hj⟩, hs⟩, fun ⟨j, hs⟩ => ⟨j.val, j.isLt, hs⟩⟩
  rw [he]
  apply probOf_disjoint_union
  intro a _ b _ hn
  apply Set.disjoint_left.mpr
  intro rk ha hb
  have raw (j : Fin k) (hs : rk ∈ E j) : (rk x).1 = some (j.castLE hk) := by
    obtain ⟨_, _, hr, _⟩ := (selectedAt_eq_true_iff H 𝒞 S _ _ j.val x).1
      (show Sel rk j.val x = true from hs)
    exact hr
  exact hn (Fin.ext (congrArg (fun x : Fin cal.R => x.val) (Option.some.inj ((raw a ha).symm.trans (raw b hb)))))

include hS in
theorem selectedBy_probOf_le {x : Assign} (hx : x ∈ S) {k : ℕ} (hk : k ≤ cal.R) :
    (P).probOf {rk | ByRound rk k x} ≤ cal.τ / (cal.d D : ℝ) := by
  rw [selectedBy_sum H 𝒞 cal hKd x hk]
  calc
    _ ≤ ∑ _j : Fin k, cal.τ / ((cal.R : ℝ) * cal.d D) :=
      Finset.sum_le_sum fun j _ => selectedAt_probOf_le H 𝒞 cal hKd hS hx (j.isLt.trans_le hk)
    _ = (k : ℝ) * cal.τ / ((cal.R : ℝ) * cal.d D) := by simp [mul_div_assoc]
    _ = cal.τAt k / (cal.d D : ℝ) := by rw [MetaCalendar.τAt, div_mul_eq_div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (τAt_bounds cal hk).2 (Nat.cast_nonneg _)

private theorem raw_all_prob (t : Finset Assign) (E : Set (Option (Fin cal.R))) :
    (P).probOf {rk | ∀ y ∈ t, (rk y).1 ∈ E} = (rawTimeDist cal hKd).probOf E ^ t.card := by
  classical
  let A (y : Assign) : Set Ω := {rk | (rk y).1 ∈ E}
  have he : {rk : Ω | ∀ y ∈ t, (rk y).1 ∈ E} = ⋂ y ∈ t, A y := by ext; simp [A]
  rw [he]
  refine (prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint (coord H 𝒞 cal hKd (S := S)) t A
    (fun y => {y}) ?_ ?_).trans (Finset.prod_eq_pow_card ?_)
  · intro y _ a b hab
    simp [A, hab y (Finset.mem_singleton_self _)]
  · intro a _ b _ hn
    simpa using hn
  · intro y _
    exact (prodDist_probOf_coord (coord H 𝒞 cal hKd (S := S)) y {v | v.1 ∈ E}).trans
      (FinDist.prod_probOf_fst _ _ E)

include hKd hS in
theorem zProb_conflict_le
    (hsizes : ∀ C ∈ 𝒞, 2 ≤ C.card ∧ C.card ≤ cal.hp.ℓ)
    (hpow : 2 * (cal.K : ℝ)^2 ≤ (cal.d D : ℝ))
    {C : Finset Assign} (hC : C ∈ 𝒞) (hc : C ⊆ S) {y : Assign} (hy : y ∈ C)
    {i : ℕ} (hi : i < cal.R) : zProb H 𝒞 cal D S i y (.inr C) ≤ 2 / (cal.d D : ℝ) := by
  classical
  let A : Set Ω := {rk | (rk y).1 = some ⟨i, hi⟩}
  let B : Set Ω := {rk | ByRound rk i y}
  let E : Set Ω := {rk | ∀ z ∈ C, (rk z).1.isSome}
  have sub : {rk : Ω | Sig rk i y (.inr C) = true} ⊆ A ∪ (B ∪ E) := by
    intro rk hs
    obtain ⟨_, hr | ⟨j, hw⟩⟩ := (signalsAt_eq_true_iff H 𝒞 S _ _ i y (.inr C)).1
      (show Sig rk i y (.inr C) = true from hs)
    · exact Or.inl hr
    · right
      rcases willing_selected_or_fails hw with hsel | hf
      · exact Or.inl ⟨j.val, j.isLt, hsel⟩
      · right
        intro z hz
        by_cases he : z = y
        · subst z
          obtain ⟨_, _, hr, _⟩ := willing_implies_raw hw
          simp [hr]
        · apply signal_raw_isSome (H := H) (confs := 𝒞) (S := S) (keep := fun a => (rk a).2)
            (i := j.val) (h := .inr C) (raw := fun a => (rk a).1)
          apply Bool.eq_true_of_ne_false
          intro hn
          apply (Bool.eq_false_iff.mp hf)
          exact (factorPassesAt_eq_true_iff H 𝒞 S _ _ j.val y (.inr C)).2
            ⟨z, Finset.mem_erase.mpr ⟨he, (mem_factorMembers_inr_iff H S C z).2 ⟨hz, hc hz⟩⟩, hn⟩
  have hd : (0 : ℝ) < cal.d D := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cal.K_pos.trans hKd))
  have hk : (cal.K : ℝ) / cal.d D ≤ 1 := (div_le_one hd).2 (Nat.cast_le.mpr hKd)
  have hE : (P).probOf E ≤ (cal.K / (cal.d D : ℝ)) ^ 2 := by
    change (P).probOf {rk | ∀ z ∈ C, (rk z).1 ∈ {t : Option (Fin cal.R) | t.isSome}} ≤ _
    rw [raw_all_prob H 𝒞 cal hKd, rawTimeDist_probOf_isSome_eq_div]
    exact pow_le_pow_of_le_one (by positivity) hk (hsizes C hC).1
  have h2 : (cal.K / (cal.d D : ℝ))^2 ≤ (1/2 : ℝ) / cal.d D := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hd 2) hd]
    nlinarith [mul_le_mul_of_nonneg_right hpow hd.le]
  have hμ : cal.μ D ≤ (1/4 : ℝ) / cal.d D := by
    rw [MetaCalendar.μ, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right cal.K_div_R_le_quarter hd.le
  have hh := (mem_activeFactorsAt_inr_iff H 𝒞 S y C).2 ⟨hC, hc, hy⟩
  rw [← signalsAt_probOf_eq_zProb H 𝒞 cal hKd hS hi (hc hy) hh]
  calc
    _ ≤ (P).probOf A + ((P).probOf B + (P).probOf E) :=
      ((P).probOf_mono sub).trans (((P).probOf_union_le ..).trans
        (add_le_add_right ((P).probOf_union_le B E) _))
    _ ≤ (1/4 : ℝ) / cal.d D + (1 / cal.d D + (1/2 : ℝ) / cal.d D) :=
      add_le_add ((nibbleCondDist_probOf_raw_some H 𝒞 cal hKd S y _).le.trans hμ)
        (add_le_add ((selectedBy_probOf_le H 𝒞 cal hKd hS (hc hy) hi.le).trans
          (div_le_div_of_nonneg_right cal.τ_lt_one.le hd.le)) (hE.trans h2))
    _ = ((1/4 : ℝ) + (1 + 1/2)) / cal.d D := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hd.le

include hKd hS in
theorem passProb_conflict_ge
    (hsizes : ∀ C ∈ 𝒞, 2 ≤ C.card ∧ C.card ≤ cal.hp.ℓ)
    (hd4 : 4 ≤ cal.d D) (hpow : 2 * (cal.K : ℝ)^2 ≤ (cal.d D : ℝ))
    {C : Finset Assign} (hC : C ∈ 𝒞) (hc : C ⊆ S) {x : Assign} (hx : x ∈ C)
    {i : ℕ} (hi : i < cal.R) :
    1 - (2 / (cal.d D : ℝ)) ^ (C.card - 1) ≤ passProb H 𝒞 cal D S i (.inr C) x ∧
    (2 / (cal.d D : ℝ)) ^ (C.card - 1) ≤ 1 / 2 := by
  classical
  have hd : (4 : ℝ) ≤ cal.d D := by exact_mod_cast hd4
  have ht : 2 / (cal.d D : ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  constructor
  · apply sub_le_sub_left
    change (∏ y ∈ (C ∩ S).erase x, zProb H 𝒞 cal D S i y (.inr C)) ≤ _
    rw [Finset.inter_eq_left.mpr hc, ← Finset.card_erase_of_mem hx, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro y hy
      have hym := Finset.mem_of_mem_erase hy
      have hh := (mem_activeFactorsAt_inr_iff H 𝒞 S y C).2 ⟨hC, hc, hym⟩
      rw [← signalsAt_probOf_eq_zProb H 𝒞 cal hKd hS hi (hc hym) hh]
      exact (P).probOf_nonneg _
    · exact fun _ hy => zProb_conflict_le H 𝒞 cal hKd hS hsizes hpow hC hc (Finset.mem_of_mem_erase hy) hi
  · have hlen := (hsizes C hC).1
    calc
      _ ≤ (2 / (cal.d D : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      _ ≤ _ := by simpa using ht

/-- The first earlier willing neighbor either was selected or met a simultaneous raw time. -/
private theorem resource_failure_cover {x : Assign} (v : Res) (i : Fin cal.R)
    (t : Finset Assign) (ht : ∀ y, y ∈ t ↔ y ∈ S ∧ y ≠ x ∧ v ∈ H.res y)
    {rk : Ω} (hf : ¬ Pass rk i.val x (.inl v) = true) :
    (∃ y ∈ t, (rk y).1 = some i) ∨ (∃ y ∈ t, ByRound rk i.val y) ∨
    (rk x).1.isSome ∨ ∃ s : Fin cal.R, ∃ U ∈ t.powersetCard 2, ∀ z ∈ U, (rk z).1 = some s := by
  classical
  have witness {a : Assign} {s : ℕ} (hn : ¬ Pass rk s a (.inl v) = true) :
      ∃ y ∈ S, y ≠ a ∧ v ∈ H.res y ∧ Sig rk s y (.inl v) = true := by
    by_contra h
    apply hn
    apply (factorPassesAt_eq_true_iff H 𝒞 S _ _ s a (.inl v)).2
    intro y hy
    obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyS, hv⟩ := (mem_factorMembers_inl_iff H S v y).1 hym
    exact Bool.eq_false_iff.2 fun hs => h ⟨y, hyS, hne, hv, hs⟩
  obtain ⟨y, hy, hyx, hvy, hsy⟩ := witness hf
  have hyt := (ht y).2 ⟨hy, hyx, hvy⟩
  obtain ⟨_, hr | ⟨j, hw⟩⟩ := (signalsAt_eq_true_iff H 𝒞 S _ _ _ y (.inl v)).1 hsy
  · exact Or.inl ⟨y, hyt, hr⟩
  · let pred (n : ℕ) := ∃ z ∈ t, W rk n z (.inl v) = true
    have hex : ∃ n, pred n := ⟨j.val, y, hyt, hw⟩
    have hmin : Nat.find hex < i.val := (Nat.find_min' hex (show pred j.val from ⟨y, hyt, hw⟩)).trans_lt j.isLt
    let s : Fin cal.R := ⟨Nat.find hex, hmin.trans i.isLt⟩
    obtain ⟨a, ha, hwa⟩ := Nat.find_spec hex
    rcases willing_selected_or_fails hwa with hsel | hfail
    · exact Or.inr (Or.inl ⟨a, ha, s.val, hmin, hsel⟩)
    · obtain ⟨b, hb, hba, hvb, hsb⟩ := witness (Bool.eq_false_iff.1 hfail)
      by_cases hbx : b = x
      · subst b
        exact Or.inr (Or.inr (Or.inl (signal_raw_isSome (H := H) (confs := 𝒞) (S := S)
          (raw := fun z => (rk z).1) (keep := fun z => (rk z).2) hsb)))
      · have hbt := (ht b).2 ⟨hb, hbx, hvb⟩
        have hrb : (rk b).1 = some s := by
          obtain ⟨_, hraw | ⟨k, hwk⟩⟩ := (signalsAt_eq_true_iff H 𝒞 S _ _ s.val b (.inl v)).1 hsb
          · exact hraw
          · exact False.elim (Nat.find_min hex k.isLt ⟨b, hbt, hwk⟩)
        obtain ⟨_, _, hra, _⟩ := willing_implies_raw hwa
        refine Or.inr (Or.inr (Or.inr ⟨s, {b, a}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩))
        · exact Finset.insert_subset hbt (Finset.singleton_subset_iff.mpr ha)
        · simp [hba]
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hrb
          · simpa [Finset.mem_singleton.mp hz] using hra

include hKd hS in
theorem passProb_resource_ge
    (hsmall : (cal.K : ℝ)^2 * (1 + cal.ζ) ≤ (cal.d D : ℝ) * (cal.ξ / 8))
    {x : Assign} (_hx : x ∈ S) (v : Res) (hv : v ∈ H.res x)
    {i : ℕ} (hi : i < cal.R) : cal.ξ / 2 ≤ passProb H 𝒞 cal D S i (.inl v) x := by
  classical
  let s : Fin cal.R := ⟨i, hi⟩
  let t := S.filter fun y => y ≠ x ∧ v ∈ H.res y
  have ht (y : Assign) : y ∈ t ↔ y ∈ S ∧ y ≠ x ∧ v ∈ H.res y := Finset.mem_filter
  let A : Set Ω := {rk | ∃ y ∈ t, (rk y).1 = some s}
  let B : Set Ω := {rk | ∃ y ∈ t, ByRound rk i y}
  let C : Set Ω := {rk | (rk x).1.isSome}
  let tie (j : Fin cal.R) : Set Ω :=
    {rk | ∃ U ∈ t.powersetCard 2, ∀ z ∈ U, (rk z).1 = some j}
  let E : Set Ω := ⋃ j, tie j
  have hfail : {rk : Ω | Pass rk i x (.inl v) = true}ᶜ ⊆ A ∪ (B ∪ (C ∪ E)) := by
    intro rk hn
    rcases resource_failure_cover H 𝒞 cal v s t ht (rk := rk) hn with h | h | h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)))
  have hA : (P).probOf A ≤ t.card * cal.μ D :=
    prob_exists_le (P) t (fun y => {rk | (rk y).1 = some s})
      (fun y _ => (nibbleCondDist_probOf_raw_some H 𝒞 cal hKd S y s).le)
  have hB : (P).probOf B ≤ t.card * (cal.τ / (cal.d D : ℝ)) :=
    prob_exists_le (P) t (fun y => {rk | ByRound rk i y})
      (fun y hy => selectedBy_probOf_le H 𝒞 cal hKd hS ((ht y).mp hy).1 hi.le)
  have htie (j : Fin cal.R) : (P).probOf (tie j) ≤ ((t.powersetCard 2).card : ℝ) * (cal.μ D)^2 := by
    apply prob_exists_le (P) _ (fun U => {rk | ∀ z ∈ U, (rk z).1 ∈ {u | u = some j}})
    intro U hU
    rw [raw_all_prob H 𝒞 cal hKd, rawTimeDist_probOf_some, (Finset.mem_powersetCard.mp hU).2]
  have hE : (P).probOf E ≤ (cal.R : ℝ) * ((t.card : ℝ)^2 / 2 * (cal.μ D)^2) := by
    have hu := prob_exists_le (P) Finset.univ tie (fun j _ => htie j)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_and] at hu
    have he : E = {rk | ∃ j, rk ∈ tie j} := by ext; simp [E]
    rw [he]
    apply hu.trans
    gcongr
    exact pairs_card_le t
  have hd : (0 : ℝ) < cal.d D := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cal.K_pos.trans hKd))
  have hR : (0 : ℝ) < cal.R := Nat.cast_pos.mpr cal.R_pos
  have hK : (1 : ℝ) ≤ cal.K := by exact_mod_cast cal.K_pos
  have hz := cal.hζ0
  have hcard : (t.card : ℝ) ≤ (1 + cal.ζ) * (cal.d D : ℝ) := by
    apply le_trans _ (hS.2.1 v)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨((ht y).mp hy).1, ((ht y).mp hy).2.2⟩
  have hC : (P).probOf C ≤ cal.ξ / 8 := by
    rw [show (P).probOf C = _ from nibbleCondDist_probOf_raw_isSome H 𝒞 cal hKd S x, div_le_iff₀ hd]
    calc
      (cal.K : ℝ) ≤ (cal.K : ℝ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hK) (Nat.cast_nonneg cal.K)]
      _ ≤ (cal.K : ℝ)^2 * (1 + cal.ζ) := by nlinarith [mul_nonneg (sq_nonneg (cal.K : ℝ)) hz.le]
      _ ≤ _ := by linarith
  have hA' : (P).probOf A ≤ (1 + cal.ζ) * cal.K / cal.R := by
    apply hA.trans
    calc
      _ ≤ ((1 + cal.ζ) * (cal.d D : ℝ)) * cal.μ D := mul_le_mul_of_nonneg_right hcard (μ_nonneg cal D)
      _ = _ := by unfold MetaCalendar.μ; field_simp
  have hB' : (P).probOf B ≤ (1 + cal.ζ) * cal.τ := by
    apply hB.trans
    calc
      _ ≤ ((1 + cal.ζ) * (cal.d D : ℝ)) * (cal.τ / (cal.d D : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg cal.τ_pos.le hd.le)
      _ = _ := by field_simp
  have hE' : (P).probOf E ≤ (1 + cal.ζ)^2 * (cal.K : ℝ)^2 / (2 * cal.R) := by
    apply hE.trans
    calc
      _ ≤ (cal.R : ℝ) * (((1 + cal.ζ) * (cal.d D : ℝ))^2 / 2 * (cal.μ D)^2) := by gcongr
      _ = _ := by unfold MetaCalendar.μ; field_simp
  have hh := (mem_activeFactorsAt_inl_iff H 𝒞 S x v).2 hv
  have hf := (P).probOf_mono hfail
  rw [(P).probOf_compl, show (P).probOf {rk | Pass rk i x (.inl v) = true} = _ from
    factorPassesAt_probOf_eq_passProb H 𝒞 cal hKd hS hi hh] at hf
  have hcap : (1 + cal.ζ) * cal.τ + cal.ξ / 4 + cal.ξ / 8 ≤ 1 - cal.ξ / 2 := by
    unfold MetaCalendar.τ
    nlinarith [cal.hζ, mul_nonneg cal.hζ0.le cal.hξ0.le]
  have hslack : (1 + cal.ζ) * cal.K / cal.R +
      (1 + cal.ζ)^2 * (cal.K : ℝ)^2 / (2 * cal.R) ≤ cal.ξ / 4 := by
    calc
      _ = ((1 + cal.ζ) * cal.K + (1 + cal.ζ)^2 * (cal.K : ℝ)^2 / 2) / cal.R := by
        rw [add_div, div_mul_eq_div_div]
      _ ≤ _ := cal.calendar_slack_le
  linarith [(P).probOf_union_le A (B ∪ (C ∪ E)), (P).probOf_union_le B (C ∪ E),
    (P).probOf_union_le C E]

include hKd hS in
theorem bProb_ge_cStar {Q : ℕ} (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (hsizes : ∀ C ∈ 𝒞, 2 ≤ C.card ∧ C.card ≤ cal.hp.ℓ)
    (hd4 : 4 ≤ cal.d D)
    (hsmall : (cal.K : ℝ)^2 * (1 + cal.ζ) ≤ (cal.d D : ℝ) * (cal.ξ / 8))
    (hpow : 2 * (cal.K : ℝ)^2 ≤ (cal.d D : ℝ))
    {x : Assign} (hx : x ∈ S) {i : ℕ} (hi : i < cal.R) : cal.cStar ≤ bProb H 𝒞 cal D S i x := by
  classical
  let Cset := (𝒞).filter (fun C => C ⊆ S ∧ x ∈ C)
  let weight (C : Finset Assign) := (2 / (cal.d D : ℝ)) ^ (C.card - 1)
  have hfac : activeFactorsAt H 𝒞 S x = (H.res x).disjSum Cset := by
    ext h
    cases h with
    | inl v => rw [mem_activeFactorsAt_inl_iff, Finset.inl_mem_disjSum]
    | inr C => rw [mem_activeFactorsAt_inr_iff, Finset.inr_mem_disjSum, Finset.mem_filter]
  have hbase : 0 ≤ cal.ξ / 2 := by linarith [cal.hξ0]
  have hr : (cal.ξ / 2)^cal.hp.s ≤ ∏ v ∈ H.res x, passProb H 𝒞 cal D S i (.inl v) x := by
    calc
      _ ≤ (cal.ξ / 2)^(H.res x).card :=
        pow_le_pow_of_le_one hbase (by linarith [cal.hξ]) (hHyp.H1_size x).2
      _ = ∏ _v ∈ H.res x, cal.ξ / 2 := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hbase)
        (fun v hv => passProb_resource_ge H 𝒞 cal hKd hS hsmall hx v hv hi)
  have hw (C) (hc : C ∈ Cset) :
      1 - weight C ≤ passProb H 𝒞 cal D S i (.inr C) x ∧ weight C ≤ 1 / 2 := by
    obtain ⟨hC, hsub, hmem⟩ := Finset.mem_filter.mp hc
    exact passProb_conflict_ge H 𝒞 cal hKd hS hsizes hd4 hpow hC hsub hmem hi
  let ranks := Finset.Icc 2 cal.hp.ℓ
  have hs : ∑ C ∈ Cset, weight C ≤ 4 * cal.Γ' * ∑ j ∈ ranks, (2 : ℝ) ^ (j - 1) := by
    have maps (C) (hc : C ∈ Cset) : C.card ∈ ranks :=
      Finset.mem_Icc.mpr (hsizes C (Finset.mem_filter.mp hc).1)
    rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let U := Cset.filter fun C => C.card = j
    have hcard : U.card = confDegIn 𝒞 S j x := by
      unfold confDegIn
      apply congrArg Finset.card
      ext C
      simp only [U, Cset, Finset.mem_filter]
      tauto
    have hd : (0 : ℝ) < cal.d D := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cal.K_pos.trans hKd))
    calc
      _ = ∑ _C ∈ U, (2 / (cal.d D : ℝ)) ^ (j - 1) := by
        apply Finset.sum_congr rfl
        intro C hc
        exact congrArg (fun n : ℕ => (2 / (cal.d D : ℝ)) ^ (n - 1)) (Finset.mem_filter.mp hc).2
      _ = (confDegIn 𝒞 S j x : ℝ) * (2 / (cal.d D : ℝ)) ^ (j - 1) := by simp [hcard]
      _ ≤ (4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1)) * (2 / (cal.d D : ℝ)) ^ (j - 1) :=
        mul_le_mul_of_nonneg_right (hS.2.2 x hx j hj) (by positivity)
      _ = _ := by rw [div_pow]; field_simp
  have hg : 0 ≤ cal.Γ' := by linarith [cal.Γ'_ge_two]
  have hsum : 0 ≤ ∑ j ∈ ranks, (2 : ℝ) ^ (j - 1) := Finset.sum_nonneg fun _ _ => by positivity
  have hc : Real.exp (-16 * cal.Γ' * ∑ j ∈ ranks, (2 : ℝ) ^ (j - 1)) ≤
      ∏ C ∈ Cset, passProb H 𝒞 cal D S i (.inr C) x := by
    calc
      _ ≤ Real.exp (-2 * ∑ C ∈ Cset, weight C) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg hg hsum])
      _ ≤ ∏ C ∈ Cset, (1 - weight C) := exp_neg_two_mul_sum_le_prod_one_sub Cset
        (fun C _ => by dsimp [weight]; positivity) (fun C hC => (hw C hC).2)
      _ ≤ _ := Finset.prod_le_prod₀ (fun C hC => by linarith [(hw C hC).2]) (fun C hC => (hw C hC).1)
  rw [bProb, hfac, Finset.prod_disjSum]
  exact mul_le_mul hr hc (Real.exp_pos _).le ((pow_nonneg hbase _).trans hr)

theorem aProb_eq_div_of_cStar_le {i : ℕ} {x : Assign} (hb : cal.cStar ≤ bProb H 𝒞 cal D S i x) :
    aProb H 𝒞 cal D S i x = cal.τ / ((cal.K : ℝ) * bProb H 𝒞 cal D S i x) := by
  have hpos := cal.cStar_pos.trans_le hb
  have hden : 1 ≤ (cal.K : ℝ) * bProb H 𝒞 cal D S i x :=
    (one_le_K_mul_cStar cal).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have hdiv := (div_le_one (zero_lt_one.trans_le hden)).2 (cal.τ_lt_one.le.trans hden)
  dsimp only [aProb]
  rw [ite_eq_right hpos.ne', min_eq_right hdiv]

include hS in
theorem selectedAt_probOf_eq_tau {x : Assign} (hx : x ∈ S) (s : Fin cal.R)
    (hb : cal.cStar ≤ bProb H 𝒞 cal D S s.val x) :
    (P).probOf {rk | Sel rk s.val x = true} = cal.τ / ((cal.R : ℝ) * cal.d D) := by
  rw [selectedAt_probOf_eq H 𝒞 cal hKd hS hx s.isLt, aProb_eq_div_of_cStar_le H 𝒞 cal hb]
  have hK : (0 : ℝ) < cal.K := Nat.cast_pos.mpr cal.K_pos
  have hpos := cal.cStar_pos.trans_le hb
  unfold MetaCalendar.μ
  field_simp

include hS in
theorem selectedBy_probOf_eq {x : Assign} (hx : x ∈ S) {k : ℕ} (hk : k ≤ cal.R)
    (hb : ∀ j < k, cal.cStar ≤ bProb H 𝒞 cal D S j x) :
    (P).probOf {rk | ByRound rk k x} = cal.τAt k / (cal.d D : ℝ) := by
  rw [selectedBy_sum H 𝒞 cal hKd x hk]
  calc
    _ = ∑ _j : Fin k, cal.τ / ((cal.R : ℝ) * cal.d D) := Finset.sum_congr rfl fun j _ =>
      selectedAt_probOf_eq_tau H 𝒞 cal hKd hS hx (j.castLE hk) (hb j.val j.isLt)
    _ = _ := by simp [MetaCalendar.τAt, div_mul_eq_div_div, mul_div_assoc]

include hS in
theorem vac_probOf_eq (v : Res) {k : ℕ} (hk : k ≤ cal.R)
    (hb : ∀ x ∈ factorMembers H S (.inl v), ∀ j < k, cal.cStar ≤ bProb H 𝒞 cal D S j x) :
    (P).probOf {rk | v ∈ H.vac (M rk k)} =
      1 - (resDegIn H S v : ℝ) * cal.τAt k / (cal.d D : ℝ) := by
  classical
  let t := factorMembers H S (.inl v)
  let A (x : Assign) : Set Ω := {rk | ByRound rk k x}
  have he : {rk : Ω | v ∈ H.vac (M rk k)} = (⋃ x ∈ t, A x)ᶜ := by
    ext rk
    simp [mem_vac_nibbleMatching_iff, t, A]
  rw [he, (P).probOf_compl, probOf_disjoint_union]
  · congr 1
    calc
      _ = ∑ _x ∈ t, cal.τAt k / (cal.d D : ℝ) := Finset.sum_congr rfl fun x hx =>
        selectedBy_probOf_eq H 𝒞 cal hKd hS ((mem_factorMembers_inl_iff H S v x).1 hx).1 hk (hb x hx)
      _ = _ := by
        change (∑ _x ∈ t, cal.τAt k / (cal.d D : ℝ)) = (t.card : ℝ) * cal.τAt k / (cal.d D : ℝ)
        simp [mul_div_assoc]
  · intro x hx y hy hn
    apply Set.disjoint_left.mpr
    intro rk hs ht
    exact selectedBy_unique_at_resource (show ByRound rk k x from hs) (show ByRound rk k y from ht)
      hn ((mem_factorMembers_inl_iff H S v x).1 hx).2 ((mem_factorMembers_inl_iff H S v y).1 hy).2

end Host

/-- A uniform threshold for the branch-survival, selection and vacancy laws at every round. -/
theorem lemma_marginal (cal : MetaCalendar) :
    ∃ D_law : ℕ, 1 ≤ D_law ∧ ∃ hKd_all : ∀ D ≥ D_law, cal.K ≤ cal.d D,
      ∀ (D Q : ℕ) (hD : D_law ≤ D),
        ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign) (_hHyp : H.SatisfiesHypotheses cal.hp D Q)
          (S : Finset Assign), IsPrunedHost H (augConflicts H cal.hp D) cal D S →
          (∀ x ∈ S, ∀ i < cal.R, cal.cStar ≤ bProb H (augConflicts H cal.hp D) cal D S i x) ∧
          (∀ x ∈ S, ∀ k ≤ cal.R,
            (nibbleCondDist H (augConflicts H cal.hp D) cal (hKd_all D hD) S).probOf
              {rk | selectedBy H (augConflicts H cal.hp D) S
                (fun y => (rk y).1) (fun y => (rk y).2) k x} = cal.τAt k / (cal.d D : ℝ)) ∧
          (∀ v : Res, ∀ k ≤ cal.R,
            (nibbleCondDist H (augConflicts H cal.hp D) cal (hKd_all D hD) S).probOf
              {rk | v ∈ H.vac (nibbleMatching H (augConflicts H cal.hp D) S
                (fun y => (rk y).1) (fun y => (rk y).2) k)} =
                1 - (resDegIn H S v : ℝ) * cal.τAt k / (cal.d D : ℝ)) := by
  let m := ⌈(cal.K : ℝ)^2 * (1 + cal.ζ) / (cal.ξ / 8)⌉₊
  obtain ⟨N, hN⟩ := exists_D_d_ge cal (max cal.K (max 4 (max m (2 * cal.K^2))))
  have caps (D : ℕ) (hD : max 1 N ≤ D) := hN D ((le_max_right 1 N).trans hD)
  let hKd_all : ∀ D ≥ max 1 N, cal.K ≤ cal.d D := fun D hD => (max_le_iff.mp (caps D hD)).1
  refine ⟨max 1 N, le_max_left .., hKd_all, ?_⟩
  intro D Q hD Res Assign _ _ _ _ H hHyp S hS
  obtain ⟨hd4, hm, hpow⟩ := (show 4 ≤ cal.d D ∧ m ≤ cal.d D ∧ 2 * cal.K^2 ≤ cal.d D by
    simpa only [max_le_iff] using (max_le_iff.mp (caps D hD)).2)
  have hsmall : (cal.K : ℝ)^2 * (1 + cal.ζ) ≤ (cal.d D : ℝ) * (cal.ξ / 8) :=
    (div_le_iff₀ (by linarith [cal.hξ0])).mp (Nat.ceil_le.mp hm)
  have hp : 2 * (cal.K : ℝ)^2 ≤ (cal.d D : ℝ) := by exact_mod_cast hpow
  let 𝒞 := augConflicts H cal.hp D
  have hsizes : ∀ C ∈ 𝒞, 2 ≤ C.card ∧ C.card ≤ cal.hp.ℓ :=
    fun _ hC => augConflicts_card_bounds H hHyp hC
  have hb := fun x (hx : x ∈ S) i (hi : i < cal.R) =>
    bProb_ge_cStar H 𝒞 cal (hKd_all D hD) hS hHyp hsizes hd4 hsmall hp hx hi
  refine ⟨hb, ?_, ?_⟩
  · intro x hx k hk
    exact selectedBy_probOf_eq H 𝒞 cal (hKd_all D hD) hS hx hk (fun j hj => hb x hx j (hj.trans_le hk))
  · intro v k hk
    exact vac_probOf_eq H 𝒞 cal (hKd_all D hD) hS v hk fun x hx j hj =>
      hb x ((mem_factorMembers_inl_iff H S v x).1 hx).1 j (hj.trans_le hk)

theorem fixed_host_law_theorem :
    ∀ (cal : MetaCalendar),
      ∃ D_law : ℕ, 1 ≤ D_law ∧ ∃ hKd_all : ∀ D ≥ D_law, cal.K ≤ cal.d D,
        ∀ (D Q : ℕ) (hD : D_law ≤ D),
          ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
            (H : MatchingHostSpec Res Assign) (_hHyp : H.SatisfiesHypotheses cal.hp D Q)
            (S : Finset Assign),
            IsPrunedHost H (augConflicts H cal.hp D) cal D S →
            (∀ x ∈ S,
              (nibbleCondDist H (augConflicts H cal.hp D) cal (hKd_all D hD) S).probOf
                {rk | x ∈ nibbleMatching H (augConflicts H cal.hp D) S
                  (fun y => (rk y).1) (fun y => (rk y).2) cal.R} =
                cal.τ / (cal.d D : ℝ)) ∧
            (∀ x ∈ S,
              EventDependsOn
                {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
                  x ∈ nibbleMatching H (augConflicts H cal.hp D) S
                    (fun y => (rk y).1) (fun y => (rk y).2) cal.R}
                (incAssignBall H (augConflicts H cal.hp D) S x cal.t)) := by
  intro cal
  obtain ⟨N, hN, hKd, law⟩ := lemma_marginal cal
  refine ⟨N, hN, hKd, ?_⟩
  intro D Q hD Res Assign _ _ _ _ H hHyp S hS
  obtain ⟨_, hsel, _⟩ := law D Q hD H hHyp S hS
  constructor
  · intro x hx
    simpa only [mem_nibbleMatching_iff, τAt_last] using hsel x hx cal.R le_rfl
  · intro x hx
    exact nibbleMatching_dependsOn_incAssignBall H _ hS le_rfl hx

end

end CFJM.Nibble
