import CFJM.Nibble.TreeSupports

/-! # Joint prescriptions on a fixed pruned host -/

namespace CFJM.Nibble

open scoped BigOperators
open CFJM.SpecGate CFJM.ProbTools CFJM.Contracts

noncomputable section

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Assignments incident with at least two prescribed vacant resources. -/
def sharedAssigns (H : MatchingHostSpec Res Assign) (S : Finset Assign) (Hset : Finset Res) :
    Finset Assign :=
  S.filter fun y => 2 ≤ (H.res y ∩ Hset).card

def bMin (cal : MetaCalendar) : ℝ := 1 - (1 + cal.ζ) * cal.τ

theorem bMin_pos (cal : MetaCalendar) : 0 < bMin cal := by
  unfold bMin MetaCalendar.τ
  nlinarith [cal.hζ, cal.hξ0, mul_pos cal.hζ0 cal.hξ0]

theorem bMin_le_one (cal : MetaCalendar) : bMin cal ≤ 1 := by
  unfold bMin
  have hz := cal.hζ0
  exact sub_le_self _ (mul_nonneg (by linarith) cal.τ_pos.le)

theorem sum_powerset_pow_card {α : Type*} [DecidableEq α] (Y : Finset α) (c : ℝ) :
    ∑ A ∈ Y.powerset, c ^ A.card = (1 + c) ^ Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert y Y hy ih =>
    rw [Finset.sum_powerset_insert hy, Finset.card_insert_of_notMem hy, pow_succ]
    have step (A : Finset α) (hA : A ∈ Y.powerset) :
        c ^ (insert y A).card = c ^ A.card * c := by
      rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_powerset.mp hA h)), pow_succ]
    rw [Finset.sum_congr rfl step, ← Finset.sum_mul, ih]
    ring

namespace SplitProof

open SimpleGraph.Walk

private theorem countWitnesses {A B : Type*} (s : Finset A) (t : Finset B) (rel : A → B → Prop)
    (ex : ∀ a ∈ s, ∃ b ∈ t, rel a b)
    (uniq : ∀ a ∈ s, ∀ a' ∈ s, ∀ b, rel a b → rel a' b → a = a') : s.card ≤ t.card := by
  classical
  let f (a : s) : t := ⟨(ex a a.property).choose, (ex a a.property).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro a a' eq
  apply Subtype.ext
  apply uniq a a.property a' a'.property (f a)
  · exact (ex a a.property).choose_spec.2
  · rw [eq]
    exact (ex a' a'.property).choose_spec.2

end SplitProof

theorem sharedAssigns_card_le_choose (H : MatchingHostSpec Res Assign)
    {confs : Finset (Finset Assign)} {cal : MetaCalendar} {D : ℕ} {S : Finset Assign}
    (hS : IsPrunedHost H confs cal D S) (Hset : Finset Res) :
    (sharedAssigns H S Hset).card ≤ Nat.choose Hset.card 2 := by
  classical
  rw [← Finset.card_powersetCard]
  apply SplitProof.countWitnesses _ _ (fun y (P : Finset Res) => P.card = 2 ∧ P ⊆ H.res y)
  · intro y hy
    obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hy).2
    exact ⟨P, Finset.mem_powersetCard.mpr ⟨hP.trans Finset.inter_subset_right, hcard⟩,
      hcard, hP.trans Finset.inter_subset_left⟩
  intro x hx y hy P hPx hPy
  have hcard : P.card = 2 := hPx.1
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  by_contra hxy
  let I := incGraph H confs S
  have edge (z : Assign) (hz : z ∈ sharedAssigns H S Hset) (hzP : P ⊆ H.res z)
      (w : Res) (hw : w ∈ P) : I.Adj (.inr (.inl w)) (.inl z) :=
    ⟨(Finset.mem_filter.mp hz).1, hzP hw⟩
  have path (z : Assign) (hz : z ∈ sharedAssigns H S Hset) (hzP : P ⊆ H.res z) :
      ReachAvoid I (.inl z) (.inr (.inl u)) 1 (.inr (.inl v)) :=
    ⟨.cons (edge z hz hzP v hv).symm .nil, le_rfl, by simp [huv]⟩
  exact reachAvoid_disjoint_of_girth hS.1 (edge x hx hPx.2 u hu) (edge y hy hPy.2 u hu)
    (by simpa using hxy) (r := 1) (by unfold MetaCalendar.T; omega) _
    ⟨path x hx hPx.2, path y hy hPy.2⟩

namespace SplitProof

open SimpleGraph.Walk

variable {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {cal : MetaCalendar} {D : ℕ} {S : Finset Assign}

local notation "Center" => Assign ⊕ Res
local notation "Key" => Finset Assign ⊕ (Res × Assign)
local notation "Node" => IncNode Res Assign
local notation "Fac" => Factor Res Assign
local notation "I" => incGraph H confs S
local notation "Ω" => Assign → Option (Fin cal.R) × (Fin cal.R → Bool)
set_option quotPrecheck false
local notation "Sel" => fun (rk : Ω) => selectedBy H confs S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Mat" => fun (rk : Ω) => nibbleMatching H confs S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Sig" => fun (rk : Ω) => signalsAt H confs S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Pass" => fun (rk : Ω) => factorPassesAt H confs S (fun y => (rk y).1) (fun y => (rk y).2)
local notation "Will" => fun (rk : Ω) => willing H confs S (fun y => (rk y).1) (fun y => (rk y).2)

private def toNode : Center → Node := Sum.elim Sum.inl (fun v => .inr (.inl v))

private def eligible (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (x : Assign) : Key → Prop
  | .inl C => C ∈ confs ∧ C ⊆ S ∧ x ∈ C
  | .inr (v, y) => v ∈ H.res x ∧ y ∈ S ∧ y ≠ x ∧ v ∈ H.res y

variable (H confs cal S) in
private def toward (x : Assign) : Key → Center → Prop
  | .inl C, b => ReachAvoid I (.inr (.inr C)) (.inl x) (2 * cal.t - 1) (toNode b)
  | .inr (v, y), b => ReachAvoid I (.inl y) (.inr (.inl v)) (2 * cal.t - 2) (toNode b)

private def cutWitness (C : Finset Center) (a : Center) (rel : Center → Prop) : Prop :=
  ∃ b ∈ C, b ≠ a ∧ rel b

variable (H confs cal S) in
private def colorCuts (C : Finset Center) (x : Assign) : Finset Key := by
  classical
  exact Finset.univ.filter fun k => eligible H confs S x k ∧
    cutWitness C (.inl x) (toward H confs cal S x k)

private theorem mem_colorCuts {C : Finset Center} {x : Assign} {k : Key} :
    k ∈ colorCuts H confs cal S C x ↔
      eligible H confs S x k ∧ cutWitness C (.inl x) (toward H confs cal S x k) := by
  classical
  simp [colorCuts]

variable (H confs cal S) in
private def blankToward (v : Res) (y : Assign) (b : Center) : Prop :=
  ReachAvoid I (.inl y) (.inr (.inl v)) (2 * cal.t - 1) (toNode b)

variable (H confs cal S) in
private def cutChildrenBlank (C : Finset Center) (v : Res) : Finset Assign := by
  classical
  exact (factorMembers H S (.inl v)).filter fun y =>
    cutWitness C (.inr v) (blankToward H confs cal S v y)

private theorem colorCuts_card (hS : IsPrunedHost H confs cal D S) (C : Finset Center) {x : Assign}
    (hx : x ∈ S) : (colorCuts H confs cal S C x).card ≤ C.card := by
  classical
  obtain ⟨hT, ht⟩ := four_mul_t_le_T cal
  let first : Key → Fac := Sum.elim Sum.inr (fun a => .inl a.1)
  have adj (k : Key) (he : eligible H confs S x k) : (I).Adj (.inl x) (.inr (first k)) := by
    cases k with
    | inl c => exact ⟨hx, he.1, he.2⟩
    | inr a => exact ⟨hx, he.1⟩
  have reach (k : Key) (he : eligible H confs S x k) (b : Center) (h : toward H confs cal S x k b) :
      ReachAvoid I (.inr (first k)) (.inl x) (2 * cal.t - 1) (toNode b) := by
    cases k with
    | inl c => exact h
    | inr a =>
      have hy : (I).Adj (.inr (.inl a.1)) (.inl a.2) := ⟨he.2.1, he.2.2.2⟩
      have ha : (I).Adj (.inr (.inl a.1)) (.inl x) := ⟨hx, he.1⟩
      exact reachAvoid_mono (by omega : 2 * cal.t - 2 + 1 ≤ 2 * cal.t - 1)
        (reachAvoid_lift hS.1 hy (by simp) (by simpa using he.2.2.1) (Or.inl ha)
          (by omega) h)
  apply le_trans _ (Finset.card_le_card (Finset.erase_subset (.inl x) C))
  apply countWitnesses _ _ (toward H confs cal S x)
  · intro k hk
    obtain ⟨b, hb, hn, h⟩ := (mem_colorCuts.mp hk).2
    exact ⟨b, Finset.mem_erase.mpr ⟨hn, hb⟩, h⟩
  intro k hk l hl b h₁ h₂
  have ek : eligible H confs S x k := (mem_colorCuts.mp hk).1
  have el : eligible H confs S x l := (mem_colorCuts.mp hl).1
  have eq : first k = first l := by
    by_contra hn
    exact reachAvoid_disjoint_of_girth hS.1 (adj k ek) (adj l el) (by simpa using hn)
      (by omega) _ ⟨reach k ek b h₁, reach l el b h₂⟩
  cases k with
  | inl c =>
    cases l with
    | inl d => simpa [first] using eq
    | inr a => simp [first] at eq
  | inr a =>
    rcases a with ⟨r, y⟩
    cases l with
    | inl c => simp [first] at eq
    | inr a =>
      rcases a with ⟨r', y'⟩
      obtain rfl : r = r' := by simpa [first] using eq
      suffices y = y' by simp [this]
      by_contra hn
      have hy : (I).Adj (.inr (.inl r)) (.inl y) := ⟨ek.2.1, ek.2.2.2⟩
      have hy' : (I).Adj (.inr (.inl r)) (.inl y') := ⟨el.2.1, el.2.2.2⟩
      exact reachAvoid_disjoint_of_girth hS.1 hy hy' (by simpa using hn)
        (by omega : 2 * (2 * cal.t - 2) + 2 ≤ cal.T) _ ⟨h₁, h₂⟩

private theorem cutChildrenBlank_card (hS : IsPrunedHost H confs cal D S) (C : Finset Center) (e : Res) :
    (cutChildrenBlank H confs cal S C e).card ≤ C.card := by
  classical
  have adj (y : Assign) (hy : y ∈ cutChildrenBlank H confs cal S C e) : (I).Adj (.inr (.inl e)) (.inl y) := by
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
    exact ⟨hs, hm⟩
  apply le_trans _ (Finset.card_le_card (Finset.erase_subset (.inr e) C))
  apply countWitnesses _ _ (blankToward H confs cal S e)
  · intro y hy
    obtain ⟨b, hb, hn, h⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨b, Finset.mem_erase.mpr ⟨hn, hb⟩, h⟩
  intro y hy y' hy' b h h'
  by_contra hn
  have := four_mul_t_le_T cal
  exact reachAvoid_disjoint_of_girth hS.1 (adj y hy) (adj y' hy')
    (by simpa using hn) (by omega : 2 * (2 * cal.t - 1) + 2 ≤ cal.T) _ ⟨h, h'⟩

variable (H confs cal S) in
private def test (rk : Ω) (x : Assign) (s : Fin cal.R) : Key → Prop
  | .inl C => Pass rk s.val x (.inr C) = true
  | .inr (v, y) => Sig rk s.val y (.inl v) = false

variable (H confs cal S) in
private def colorEvent (C : Finset Center) (i : ℕ) (x : Assign) : Set Ω :=
  {rk | ∃ s : Fin cal.R, s.val < i ∧ x ∈ S ∧ (rk x).1 = some s ∧ (rk x).2 s = true ∧
    ∀ k, eligible H confs S x k → k ∉ colorCuts H confs cal S C x → test H confs cal S rk x s k}

private theorem passes_iff_tests (rk : Ω) (x : Assign) (s : Fin cal.R) :
    (∀ h ∈ activeFactorsAt H confs S x, Pass rk s.val x h = true) ↔
      ∀ k, eligible H confs S x k → test H confs cal S rk x s k := by
  constructor
  · intro hp k he
    cases k with
    | inl C => exact hp _ ((mem_activeFactorsAt_inr_iff ..).2 he)
    | inr a =>
      have hp' := (factorPassesAt_eq_true_iff H confs S _ _ s.val x (.inl a.1)).1
        (hp _ ((mem_activeFactorsAt_inl_iff ..).2 he.1))
      exact hp' a.2 (Finset.mem_erase.mpr ⟨he.2.2.1, (mem_factorMembers_inl_iff ..).2
        ⟨he.2.1, he.2.2.2⟩⟩)
  · intro hp h ha
    cases h with
    | inr C => exact hp (.inl C) ((mem_activeFactorsAt_inr_iff ..).1 ha)
    | inl v =>
      apply (factorPassesAt_eq_true_iff H confs S _ _ s.val x (.inl v)).2
      intro y hy
      obtain ⟨hn, hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨hs, hv⟩ := (mem_factorMembers_inl_iff ..).1 hy
      exact hp (.inr (v, y)) ⟨(mem_activeFactorsAt_inl_iff ..).1 ha, hs, hn, hv⟩

private theorem selected_subset (C : Finset Center) (i : ℕ) (x : Assign) :
    {rk : Ω | Sel rk i x} ⊆ colorEvent H confs cal S C i x := by
  rintro rk ⟨j, hj, h⟩
  obtain ⟨hr, hx, ht, hk, hp⟩ := (selectedAt_eq_true_iff H confs S _ _ j x).1 h
  exact ⟨⟨j, hr⟩, hj, hx, ht, hk, fun k he _ =>
    (passes_iff_tests rk x ⟨j, hr⟩).mp hp k he⟩

variable (H confs cal S) in
private def keySupport (x : Assign) : Key → Finset Assign
  | .inl C => branchSupp H confs S (.inr (.inr C)) (.inl x) (2 * cal.R + 1)
  | .inr (v, y) => branchSupp H confs S (.inl y) (.inr (.inl v)) (2 * cal.R)

variable (H confs cal S) in
private def suppColor (C : Finset Center) (x : Assign) : Finset Assign := by
  classical
  exact insert x ((Finset.univ.filter fun k =>
    eligible H confs S x k ∧ k ∉ colorCuts H confs cal S C x).biUnion (keySupport H confs cal S x))

private theorem color_dep (hS : IsPrunedHost H confs cal D S) (C : Finset Center) (i : ℕ)
    {x : Assign} (hx : x ∈ S) :
    EventDependsOn (colorEvent H confs cal S C i x) (suppColor H confs cal S C x) := by
  classical
  intro a b agree
  have hx' := agree x (Finset.mem_insert_self ..)
  apply exists_congr
  intro s
  simp only [hx', hx, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => forall_congr' fun he => forall_congr' fun hn => ?_
  have eq (z : Assign) (hz : z ∈ keySupport H confs cal S x k) : a z = b z :=
    agree z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hn⟩, hz⟩))
  have hs := s.isLt
  cases k with
  | inl C =>
    exact factorPassesAt_dependsOn_branchSupp H confs hS hx
      ((mem_activeFactorsAt_inr_iff H confs S x C).2 he) hs a b fun z hz =>
        eq z (branchSupp_mono H confs (by omega : 2 * s.val + 1 ≤ 2 * cal.R + 1) hz)
  | inr k =>
    have h := signalsAt_dependsOn_branchSupp H confs hS he.2.1
      ((mem_activeFactorsAt_inl_iff H confs S k.2 k.1).2 he.2.2.2) hs a b fun z hz =>
        eq z (branchSupp_mono H confs (by omega : 2 * s.val ≤ 2 * cal.R) hz)
    have eqSig : Sig a s.val k.2 (.inl k.1) = Sig b s.val k.2 (.inl k.1) :=
      Bool.eq_iff_iff.mpr h
    change Sig a s.val k.2 (.inl k.1) = false ↔ Sig b s.val k.2 (.inl k.1) = false
    rw [eqSig]

private theorem color_avoids (C : Finset Center) {Y : Finset Assign} {x : Assign}
    (hx : x ∉ Y) (targets : ∀ z ∈ Y, Sum.inl z ∈ C) :
    Disjoint (suppColor H confs cal S C x) Y := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hY
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hx hY
  obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hk).2
  apply hn (mem_colorCuts.mpr ⟨he, .inl z, targets z hY, ?_, ?_⟩)
  · exact fun e => hx (Sum.inl.inj e ▸ hY)
  · have ht : cal.t = 2 * cal.R + 4 := rfl
    cases k with
    | inl C =>
      exact reachAvoid_mono (by omega : 2 * cal.R + 1 ≤ 2 * cal.t - 1)
        ((mem_branchSupp H confs).1 hz)
    | inr p =>
      exact reachAvoid_mono (by omega : 2 * cal.R ≤ 2 * cal.t - 2)
        ((mem_branchSupp H confs).1 hz)

open Classical in
/-- Fix the same witness for a failed conflict at every possible raw time. -/
private def representative {α β : Type} (x : α) : Finset α ⊕ (β × α) → α
  | .inl C => if h : ∃ y ∈ C, y ≠ x then h.choose else x
  | .inr p => p.2

private theorem representative_spec {α β : Type} {x : α} {C : Finset α} (hc : 2 ≤ C.card) :
    representative (β := β) x (.inl C) ∈ C ∧
      representative (β := β) x (.inl C) ≠ x := by
  classical
  have h := Finset.exists_mem_ne hc x
  simpa only [representative, dite_eq_left h] using h.choose_spec

private theorem rep_ne {x : Assign} {k : Key} (sizes : ∀ C ∈ confs, 2 ≤ C.card)
    (he : eligible H confs S x k) : representative x k ≠ x := by
  cases k with
  | inl C => exact (representative_spec (β := Res) (sizes C he.1)).2
  | inr p => exact he.2.2.1

private theorem failed_marked (rk : Ω) (x : Assign) (s : Fin cal.R) (k : Key)
    (sizes : ∀ C ∈ confs, 2 ≤ C.card) (he : eligible H confs S x k)
    (hf : ¬ test H confs cal S rk x s k) : (rk (representative x k)).1.isSome := by
  cases k with
  | inl C =>
    obtain ⟨hm, hn⟩ := representative_spec (β := Res) (x := x) (sizes C he.1)
    apply signal_raw_isSome (H := H) (confs := confs) (S := S) (keep := fun z => (rk z).2)
      (i := s.val) (h := .inr C) (raw := fun z => (rk z).1)
    apply Bool.eq_true_of_not_eq_false
    intro hfalse
    apply hf
    apply (factorPassesAt_eq_true_iff H confs S _ _ s.val x (.inr C)).2
    exact ⟨_, Finset.mem_erase.mpr ⟨hn, (mem_factorMembers_inr_iff ..).2 ⟨hm, he.2.1 hm⟩⟩,
      hfalse⟩
  | inr a =>
    exact signal_raw_isSome (H := H) (confs := confs) (S := S) (raw := fun z => (rk z).1)
      (keep := fun z => (rk z).2) (i := s.val) (y := a.2) (h := .inl a.1)
      (Bool.eq_true_of_not_eq_false hf)

private theorem raw_pair (hKd : cal.K ≤ cal.d D) (x y : Assign) (hne : y ≠ x) :
    (nibbleCondDist H confs cal hKd S).probOf {rk | (rk x).1.isSome ∧ (rk y).1.isSome} =
      ((cal.K : ℝ) / cal.d D) ^ 2 := by
  classical
  let A (z : Assign) : Set Ω := {rk | (rk z).1.isSome}
  have dep (z : Assign) : EventDependsOn (A z) {z} := by
    intro a b eq
    change (a z).1.isSome = true ↔ (b z).1.isSome = true
    rw [eq z (Finset.mem_singleton_self z)]
  change (nibbleCondDist H confs cal hKd S).probOf (A x ∩ A y) = _
  rw [show (nibbleCondDist H confs cal hKd S).probOf (A x ∩ A y) = _ from
    prodDist_probOf_inter_eq_mul_of_disjoint _ (dep x) (dep y) (by simpa using hne.symm)]
  change (nibbleCondDist H confs cal hKd S).probOf (A x) * (nibbleCondDist H confs cal hKd S).probOf (A y) = _
  simp only [A, nibbleCondDist_probOf_raw_isSome, sq]

private theorem enlarged_prob {α β : Type*} [Fintype α] (μ : FinDist α) (U E : Set α)
    (s : Finset β) (B : β → Set α) (b : ℝ) (cover : ∀ a ∈ U, a ∈ E ∨ ∃ j ∈ s, a ∈ B j)
    (hb : ∀ j ∈ s, μ.probOf (B j) ≤ b) :
    μ.probOf U ≤ μ.probOf E + (s.card : ℝ) * b := by
  classical
  apply (μ.probOf_mono (B := E ∪ ⋃ j ∈ s, B j) ?_).trans
  · exact (μ.probOf_union_le _ _).trans
      (add_le_add le_rfl ((μ.probOf_biUnion_le s B).trans ((Finset.sum_le_sum hb).trans_eq
        (by simp))))
  · intro a ha
    simpa only [Set.mem_union, Set.mem_iUnion, exists_prop] using cover a ha

private theorem color_prob (sizes : ∀ C ∈ confs, 2 ≤ C.card)
    (hS : IsPrunedHost H confs cal D S) (hKd : cal.K ≤ cal.d D)
    (C : Finset Center) (i : ℕ) {x : Assign} (hx : x ∈ S) :
    (nibbleCondDist H confs cal hKd S).probOf (colorEvent H confs cal S C i x) ≤
      (nibbleCondDist H confs cal hKd S).probOf {rk | Sel rk i x} +
      (C.card : ℝ) * (cal.K : ℝ) ^ 2 / (cal.d D : ℝ) ^ 2 := by
  classical
  let B (k : Key) : Set Ω := {rk | (rk x).1.isSome ∧ (rk (representative x k)).1.isSome}
  apply (enlarged_prob (nibbleCondDist H confs cal hKd S) (colorEvent H confs cal S C i x) {rk | Sel rk i x}
    (colorCuts H confs cal S C x) B (((cal.K : ℝ) / cal.d D) ^ 2) ?_ ?_).trans
  · rw [div_pow, mul_div_assoc (C.card : ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (colorCuts_card hS C hx)) (by positivity))
  · rintro rk ⟨s, hs, hx, hr, hk, hp⟩
    by_cases hf : ∀ k, eligible H confs S x k → test H confs cal S rk x s k
    · exact Or.inl ⟨s.val, hs, (selectedAt_eq_true_iff H confs S _ _ s.val x).2
        ⟨s.isLt, hx, hr, hk, (passes_iff_tests rk x s).mpr hf⟩⟩
    · simp only [not_forall] at hf
      obtain ⟨k, he, hn⟩ := hf
      exact Or.inr ⟨k, Classical.byContradiction (fun h => hn (hp k he h)),
        by simp [hr], failed_marked rk x s k sizes he hn⟩
  · intro k hk
    exact (raw_pair (H := H) (confs := confs) (S := S) hKd x _ (rep_ne sizes (mem_colorCuts.mp hk).1)).le

section Partition

variable {α : Type*} [DecidableEq α] {R : ℕ}
local notation "Tape" => α → Option (Fin R) × (Fin R → Bool)

private def partEvent (Y A : Finset α) : Set Tape :=
  {rk | (∀ y ∈ A, (rk y).1.isSome) ∧ (∀ y ∈ Y \ A, (rk y).1 = none)}

private theorem part_iff {Y A : Finset α} (hA : A ⊆ Y) (rk : Tape) :
    rk ∈ partEvent Y A ↔ A = Y.filter (fun y => (rk y).1.isSome) := by
  classical
  constructor
  · rintro ⟨ha, hn⟩
    ext y
    constructor
    · exact fun h => Finset.mem_filter.mpr ⟨hA h, ha y h⟩
    · intro h
      obtain ⟨hy, hs⟩ := Finset.mem_filter.mp h
      by_contra h
      simp [hn y (Finset.mem_sdiff.mpr ⟨hy, h⟩)] at hs
  · rintro rfl
    refine ⟨fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
    intro y hy
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    cases e : (rk y).1 with
    | none => rfl
    | some s => exact False.elim (hn (Finset.mem_filter.mpr ⟨hy, by simp [e]⟩))

private theorem part_dep {Y A : Finset α} (hA : A ⊆ Y) :
    EventDependsOn (partEvent (R := R) Y A) Y := by
  intro a b agree
  apply and_congr
  · exact forall₂_congr fun y hy => by rw [agree y (hA hy)]
  · exact forall₂_congr fun y hy => by rw [agree y (Finset.mem_sdiff.mp hy).1]

private theorem part_disjoint (Y : Finset α) :
    (Y.powerset : Set (Finset α)).PairwiseDisjoint (partEvent (R := R) Y) := by
  intro A hA B hB hn
  exact Set.disjoint_left.mpr fun rk ha hb => hn (((part_iff (Finset.mem_powerset.mp hA) rk).1 ha).trans
    ((part_iff (Finset.mem_powerset.mp hB) rk).1 hb).symm)

private theorem part_covers (Y : Finset α) :
    (⋃ A ∈ Y.powerset, partEvent (R := R) Y A) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro rk
  let A := Y.filter fun y => (rk y).1.isSome
  have sub : A ⊆ Y := Finset.filter_subset _ _
  exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_powerset.mpr sub, (part_iff sub rk).2 rfl⟩

end Partition

/-- The raw times on a specified set of coordinates form a cylinder event. -/
private theorem raw_cylinder (hKd : cal.K ≤ cal.d D) (A : Finset Assign)
    (P : Option (Fin cal.R) → Prop) (q : ℝ)
    (hP : ∀ x, (nibbleCondDist H confs cal hKd S).probOf {rk | P (rk x).1} = q) :
    (nibbleCondDist H confs cal hKd S).probOf {rk | ∀ x ∈ A, P (rk x).1} = q ^ A.card := by
  classical
  let E (x : Assign) : Set Ω := {rk | P (rk x).1}
  have dep (x : Assign) : EventDependsOn (E x) {x} := by
    intro a b eq
    change P (a x).1 ↔ P (b x).1
    rw [eq x (Finset.mem_singleton_self _)]
  have eq : {rk : Ω | ∀ x ∈ A, P (rk x).1} = ⋂ x ∈ A, E x := by ext; simp [E]
  rw [eq]
  calc
    _ = ∏ x ∈ A, (nibbleCondDist H confs cal hKd S).probOf (E x) :=
      prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ A E (fun x => {x})
        (fun x _ => dep x) (fun _ _ _ _ hn => Finset.disjoint_singleton.mpr hn)
    _ = q ^ A.card := by simp [E, hP]

private theorem part_prob (hKd : cal.K ≤ cal.d D) {Y A : Finset Assign} (hA : A ⊆ Y) :
    (nibbleCondDist H confs cal hKd S).probOf (partEvent Y A) =
      ((cal.K : ℝ) / cal.d D) ^ A.card *
        (1 - (cal.K : ℝ) / cal.d D) ^ (Y.card - A.card) := by
  classical
  let E : Set Ω := {rk | ∀ y ∈ A, (rk y).1.isSome}
  let N : Set Ω := {rk | ∀ y ∈ Y \ A, (rk y).1 = none}
  have e : EventDependsOn E A := fun a b eq => forall₂_congr fun y hy => by rw [eq y hy]
  have n : EventDependsOn N (Y \ A) := fun a b eq => forall₂_congr fun y hy => by rw [eq y hy]
  change (nibbleCondDist H confs cal hKd S).probOf (E ∩ N) = _
  calc
    _ = (nibbleCondDist H confs cal hKd S).probOf E * (nibbleCondDist H confs cal hKd S).probOf N :=
      prodDist_probOf_inter_eq_mul_of_disjoint _ e n Finset.sdiff_disjoint.symm
    _ = _ := by
      dsimp only [E, N]
      rw [raw_cylinder hKd A (fun t => t.isSome) _
          (nibbleCondDist_probOf_raw_isSome H confs cal hKd S),
        raw_cylinder hKd (Y \ A) (· = none) _ (nibbleCondDist_probOf_raw_none H confs cal hKd S),
        Finset.card_sdiff_of_subset hA]

/-- Erase just the designated raw times. Their keep coins cannot produce a signal. -/
private def rkCut {α : Type*} [DecidableEq α] {R : ℕ} (t : Finset α)
    (rk : α → Option (Fin R) × (Fin R → Bool)) : α → Option (Fin R) × (Fin R → Bool) :=
  fun z => (if z ∈ t then none else (rk z).1, (rk z).2)

private def marked {α : Type*} {R : ℕ} (t : Finset α) : Set (α → Option (Fin R) × (Fin R → Bool)) :=
  {rk | ∃ z ∈ t, (rk z).1.isSome}

private theorem nibbleMatching_congr_raw (t : Finset Assign) (rk : Ω) (i : ℕ)
    (noneAt : ∀ z ∈ t, (rk z).1 = none) : Mat (rkCut t rk) i = Mat rk i := by
  have eq : rkCut t rk = rk := by
    funext z
    apply Prod.ext
    · by_cases hz : z ∈ t
      · simpa only [rkCut, ite_eq_left hz] using (noneAt z hz).symm
      · simp only [rkCut, ite_eq_right hz]
    · rfl
  rw [eq]

private def retained (H : MatchingHostSpec Res Assign) (Hset : Finset Res)
    (A : Finset Assign) : Finset Res := by
  classical
  exact Hset.filter fun v => ∀ y ∈ A, v ∉ H.res y

variable (H confs cal S) in
private def blankEvent (Y : Finset Assign) (C : Finset Center) (i : ℕ) (v : Res) : Set Ω :=
  let t := cutChildrenBlank H confs cal S C v
  marked (t \ Y) ∪ {rk | v ∈ H.vac (Mat (rkCut t rk) i)}

private theorem blank_on_part {Y A : Finset Assign} {Hset : Finset Res}
    (C : Finset Center) (i : ℕ) {v : Res} (hv : v ∈ retained H Hset A)
    {rk : Ω} (hpart : rk ∈ partEvent Y A) (hb : v ∈ H.vac (Mat rk i)) :
    rk ∈ blankEvent H confs cal S Y C i v := by
  classical
  let t := cutChildrenBlank H confs cal S C v
  change rk ∈ marked (t \ Y) ∨ v ∈ H.vac (Mat (rkCut t rk) i)
  by_cases hm : rk ∈ marked (t \ Y)
  · exact Or.inl hm
  right
  rw [nibbleMatching_congr_raw t rk i]
  · exact hb
  · intro z hz
    by_cases hY : z ∈ Y
    · have hres := (mem_factorMembers_inl_iff H S v z).mp (Finset.mem_filter.mp hz).1
      exact hpart.2 z (Finset.mem_sdiff.mpr ⟨hY,
        fun ha => (Finset.mem_filter.mp hv).2 z ha hres.2⟩)
    · cases e : (rk z).1 with
      | none => rfl
      | some s => exact False.elim (hm ⟨z, Finset.mem_sdiff.mpr ⟨hz, hY⟩, by simp [e]⟩)

private theorem blank_cover (Y : Finset Assign) (C : Finset Center) (i : ℕ) (v : Res) :
    blankEvent H confs cal S Y C i v ⊆
      marked (cutChildrenBlank H confs cal S C v) ∪ {rk | v ∈ H.vac (Mat rk i)} := by
  classical
  let t := cutChildrenBlank H confs cal S C v
  intro rk h
  rcases h with ⟨z, hz, hs⟩ | hb
  · exact Or.inl ⟨z, (Finset.mem_sdiff.mp hz).1, hs⟩
  by_cases hm : rk ∈ marked t
  · exact Or.inl hm
  right
  change v ∈ H.vac (Mat (rkCut t rk) i) at hb
  rw [nibbleMatching_congr_raw t rk i] at hb
  · exact hb
  · intro z hz
    cases e : (rk z).1 with
    | none => rfl
    | some s => exact False.elim (hm ⟨z, hz, by simp [e]⟩)

private theorem blank_prob (hS : IsPrunedHost H confs cal D S) (hKd : cal.K ≤ cal.d D)
    (Y : Finset Assign) (C : Finset Center) (i : ℕ) (v : Res) :
    (nibbleCondDist H confs cal hKd S).probOf (blankEvent H confs cal S Y C i v) ≤
      min 1 ((nibbleCondDist H confs cal hKd S).probOf {rk | v ∈ H.vac (Mat rk i)} +
        (C.card : ℝ) * cal.K / cal.d D) := by
  apply le_min ((nibbleCondDist H confs cal hKd S).probOf_le_one _)
  rw [mul_div_assoc]
  apply (enlarged_prob (nibbleCondDist H confs cal hKd S) (blankEvent H confs cal S Y C i v)
    {rk | v ∈ H.vac (Mat rk i)}
    (cutChildrenBlank H confs cal S C v) (fun y => {rk | (rk y).1.isSome}) ((cal.K : ℝ) / cal.d D)
    (fun _ h => (blank_cover Y C i v h).symm)
    (fun y _ => (nibbleCondDist_probOf_raw_isSome H confs cal hKd S y).le)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (cutChildrenBlank_card hS C v)) (by positivity))

variable (H confs cal S) in
private def suppBlank (Y : Finset Assign) (C : Finset Center) (v : Res) : Finset Assign :=
  let t := cutChildrenBlank H confs cal S C v
  (t \ Y) ∪ ((factorMembers H S (.inl v)) \ t).biUnion fun y =>
    branchSupp H confs S (.inl y) (.inr (.inl v)) (2 * cal.R)

private theorem selectedAt_resource (rk : Ω) (j : ℕ) (y : Assign) (v : Res) (hv : v ∈ H.res y) :
    selectedAt H confs S (fun z => (rk z).1) (fun z => (rk z).2) j y = true ↔
      Will rk j y (.inl v) = true ∧ Pass rk j y (.inl v) = true := by
  constructor
  · intro h
    exact ⟨selectedAt_implies_willing h _, ((selectedAt_eq_true_iff H confs S _ _ j y).1 h).2.2.2.2
      _ ((mem_activeFactorsAt_inl_iff ..).2 hv)⟩
  · rintro ⟨hw, hp⟩
    rcases willing_selected_or_fails hw with hs | hf
    · exact hs
    · simp [hp] at hf

private theorem blank_dep (hS : IsPrunedHost H confs cal D S) (Y : Finset Assign)
    (C : Finset Center) (i : ℕ) (hi : i ≤ cal.R) (v : Res) :
    EventDependsOn (blankEvent H confs cal S Y C i v) (suppBlank H confs cal S Y C v) := by
  classical
  let t := cutChildrenBlank H confs cal S C v
  intro a b agree
  change (_ ∨ v ∈ H.vac (Mat (rkCut t a) i)) ↔ (_ ∨ v ∈ H.vac (Mat (rkCut t b) i))
  apply or_congr
  · exact exists_congr fun z => and_congr_right fun hz => by
      rw [agree z (Finset.mem_union_left _ hz)]
  rw [mem_vac_nibbleMatching_iff, mem_vac_nibbleMatching_iff]
  have branch {y : Assign} (hy : y ∈ factorMembers H S (.inl v)) (hn : y ∉ t)
      (z : Assign) (hz : z ∈ branchSupp H confs S (.inl y) (.inr (.inl v)) (2 * cal.R)) :
      rkCut t a z = rkCut t b z := by
    have eq := agree z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨hy, hn⟩, hz⟩))
    simp [rkCut, eq]
  have sig {j : ℕ} (hj : j < cal.R) {y : Assign} (hy : y ∈ factorMembers H S (.inl v)) :
      Sig (rkCut t a) j y (.inl v) = Sig (rkCut t b) j y (.inl v) := by
    apply Bool.eq_iff_iff.mpr
    by_cases hn : y ∈ t
    · have no (rk : Ω) (hs : Sig (rkCut t rk) j y (.inl v) = true) : False := by
        simpa [rkCut, hn] using signal_raw_isSome hs
      exact ⟨fun h => (no a h).elim, fun h => (no b h).elim⟩
    · obtain ⟨hyS, hv⟩ := (mem_factorMembers_inl_iff ..).1 hy
      exact signalsAt_dependsOn_branchSupp H confs hS hyS
        ((mem_activeFactorsAt_inl_iff H confs S y v).2 hv) hj _ _ fun z hz =>
          branch hy hn z (branchSupp_mono H confs (by omega : 2 * j ≤ 2 * cal.R) hz)
  refine forall₂_congr fun y hy => not_congr (exists_congr fun j =>
    and_congr_right fun hji => ?_)
  have hj := lt_of_lt_of_le hji hi
  obtain ⟨hyS, hv⟩ := (mem_factorMembers_inl_iff ..).1 hy
  by_cases hn : y ∈ t
  · simp [selectedAt_eq_true_iff, rkCut, hn]
  rw [selectedAt_resource (rkCut t a) j y v hv, selectedAt_resource (rkCut t b) j y v hv]
  apply and_congr
  · exact Bool.eq_iff_iff.mp (willing_dependsOn_branchSupp H confs hS hyS
      ((mem_activeFactorsAt_inl_iff ..).2 hv) hj _ _ fun z hz =>
        branch hy hn z (branchSupp_mono H confs (by omega : 2 * j + 2 ≤ 2 * cal.R) hz))
  · rw [factorPassesAt_eq_true_iff, factorPassesAt_eq_true_iff]
    exact forall₂_congr fun z hz => by
      have hsig := sig hj (Finset.mem_of_mem_erase hz)
      dsimp only at hsig
      rw [hsig]

private theorem blank_avoids (C : Finset Center) (Y : Finset Assign) (v : Res)
    (targets : ∀ z ∈ Y, Sum.inl z ∈ C) : Disjoint (suppBlank H confs cal S Y C v) Y := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hY
  rcases Finset.mem_union.mp hz with hz | hz
  · exact (Finset.mem_sdiff.mp hz).2 hY
  obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
  have ht : cal.t = 2 * cal.R + 4 := rfl
  exact hn (Finset.mem_filter.mpr ⟨hy, .inl z, targets z hY, by simp,
    reachAvoid_mono (by omega : 2 * cal.R ≤ 2 * cal.t - 1) ((mem_branchSupp H confs).1 hz)⟩)

private def centralPiece (H : MatchingHostSpec Res Assign) (S Y : Finset Assign) : Center → Set Node
  | .inl x, .inl y => y = x
  | .inl x, .inr (.inl v) => v ∈ H.res x
  | .inl _, .inr (.inr _) => False
  | .inr v, .inl y => y ∈ S ∧ v ∈ H.res y ∧ y ∉ Y
  | .inr v, .inr h => h = .inl v

private def otherNode (C : Finset Center) (c : Center) (v : Node) : Prop :=
  ∃ b ∈ C, b ≠ c ∧ toNode b = v

private def PrefixMeeting {ι : Type*} [DecidableEq ι] {A : SimpleGraph ι}
    (B : Set ι) (other : ι → Prop) (t : ℕ) {a z : ι} (q : A.Walk a z) : Prop :=
  ∀ w (hw : w ∈ q.support) b, other b → ∀ r : A.Walk b w, r.length ≤ t →
    (∀ u, u ∈ (q.takeUntil w hw).support → u ∈ r.support → u = w) → w ∈ B

private theorem meeting_cons {ι : Type*} [DecidableEq ι] {A : SimpleGraph ι}
    {B : Set ι} {other : ι → Prop} {t : ℕ} {a v z : ι} (ha : a ∈ B)
    (av : A.Adj a v) {q : A.Walk v z} (hq : PrefixMeeting B other t q) :
    PrefixMeeting B other t (.cons av q) := by
  intro w hw b hb r hr meet
  by_cases eq : a = w
  · exact eq ▸ ha
  have hw' : w ∈ q.support := (List.mem_cons.mp hw).resolve_left (Ne.symm eq)
  apply hq w hw' b hb r hr
  intro u hu
  apply meet
  rw [takeUntil_cons hw' eq]
  exact (q.takeUntil w hw').support_subset_support_cons av hu

private theorem meeting_branch {ι : Type*} [DecidableEq ι] {A : SimpleGraph ι}
    {B : Set ι} {other : ι → Prop} {t n : ℕ} {a v z : ι} (ha : a ∈ B)
    (av : A.Adj a v) (q : A.Walk v z) (avoid : a ∉ q.support) (hl : q.length + t ≤ n)
    (retain : ∀ b, other b → ¬ ReachAvoid A v a n b) : PrefixMeeting B other t (.cons av q) := by
  intro w hw b hb r hr meet
  by_cases eq : a = w
  · exact eq ▸ ha
  exfalso
  apply retain b hb
  have hw' : w ∈ q.support := (List.mem_cons.mp hw).resolve_left (Ne.symm eq)
  refine ⟨(q.takeUntil w hw').append r.reverse, ?_, ?_⟩
  · rw [length_append, length_reverse]
    have := q.length_takeUntil_le_length hw'
    omega
  · rw [mem_support_append_iff]
    rintro (h | h)
    · exact avoid (q.support_takeUntil_subset_support hw' h)
    · exact eq (meet a (by rw [takeUntil_cons hw' eq]; exact start_mem_support _) (by simpa using h))

private theorem mem_shared_of_two {Hset : Finset Res} {u v : Res} {y : Assign}
    (hy : y ∈ S) (hu : u ∈ Hset) (hv : v ∈ Hset) (hn : u ≠ v)
    (hyu : u ∈ H.res y) (hyv : v ∈ H.res y) : y ∈ sharedAssigns H S Hset := by
  classical
  apply Finset.mem_filter.mpr ⟨hy, ?_⟩
  exact Finset.one_lt_card.mpr ⟨u, Finset.mem_inter.mpr ⟨hyu, hu⟩,
    v, Finset.mem_inter.mpr ⟨hyv, hv⟩, hn⟩

private theorem central_disjoint {F : Finset Assign} {B Hset : Finset Res} (hB : B ⊆ Hset)
    (hMatch : H.IsMatching F) (hSep : ∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x)
    {a b : Center} (ha : a ∈ F.disjSum B) (hb : b ∈ F.disjSum B) (hne : a ≠ b) {w : Node} :
    w ∈ centralPiece H S (sharedAssigns H S Hset) a →
      w ∈ centralPiece H S (sharedAssigns H S Hset) b → False := by
  cases a with
  | inl x =>
    have hx := Finset.inl_mem_disjSum.mp ha
    cases b with
    | inl y =>
      have hy := Finset.inl_mem_disjSum.mp hb
      have hn : x ≠ y := fun e => hne (congrArg Sum.inl e)
      cases w with
      | inl z => exact fun h h' => hn (h.symm.trans h')
      | inr f =>
        cases f with
        | inl v => exact fun h h' => Finset.disjoint_left.mp (hMatch x hx y hy hn) h h'
        | inr C => exact fun h _ => h
    | inr v =>
      have hv := hB (Finset.inr_mem_disjSum.mp hb)
      cases w with
      | inl z =>
        intro h h'
        obtain rfl : z = x := h
        exact hSep _ hx _ hv h'.2.1
      | inr f =>
        intro h h'
        obtain rfl : f = .inl v := h'
        exact hSep _ hx _ hv h
  | inr u =>
    have hu := hB (Finset.inr_mem_disjSum.mp ha)
    cases b with
    | inl x =>
      have hx := Finset.inl_mem_disjSum.mp hb
      cases w with
      | inl z =>
        intro h h'
        obtain rfl : z = x := h'
        exact hSep _ hx _ hu h.2.1
      | inr f =>
        intro h h'
        obtain rfl : f = .inl u := h
        exact hSep _ hx _ hu h'
    | inr v =>
      have hv := hB (Finset.inr_mem_disjSum.mp hb)
      cases w with
      | inl z =>
        intro h h'
        exact h.2.2 (mem_shared_of_two h.1 hu hv (fun eq => hne (congrArg Sum.inr eq))
          h.2.1 h'.2.1)
      | inr f =>
        intro h h'
        have eq : (Sum.inl u : Fac) = .inl v := h.symm.trans h'
        exact hne (congrArg Sum.inr (Sum.inl.inj eq))

variable (H confs cal) in
open Classical in
private def HasCenterWalk (S Y : Finset Assign) (C : Finset Center) (c : Center) (z : Assign) : Prop :=
  ∃ q : (incGraph H confs S).Walk (toNode c) (.inl z),
    q.IsPath ∧ q.length ≤ cal.t ∧ PrefixMeeting (centralPiece H S Y c) (otherNode C c) cal.t q

private theorem color_walk (hS : IsPrunedHost H confs cal D S) (Y : Finset Assign) (C : Finset Center) {x z : Assign}
    (hx : x ∈ S) (hz : z ∈ suppColor H confs cal S C x) : HasCenterWalk H confs cal S Y C (.inl x) z := by
  classical
  simp only [HasCenterWalk, toNode, Sum.elim_inl]
  have xt : (Sum.inl x : Node) ∈ centralPiece H S Y (.inl x) := rfl
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact ⟨.nil, IsPath.nil, Nat.zero_le _, fun w hw _ _ _ _ _ => by
      obtain rfl : w = Sum.inl z := List.mem_singleton.mp hw
      exact xt⟩
  obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hk).2
  have retain (b : Center) (hb : b ∈ C) (hne : b ≠ .inl x) : ¬ toward H confs cal S x k b :=
    fun h => hn (mem_colorCuts.mpr ⟨he, b, hb, hne, h⟩)
  have ht : cal.t = 2 * cal.R + 4 := rfl
  cases k with
  | inl c =>
    have adj : (I).Adj (.inl x) (.inr (.inr c)) := ⟨hx, he.1, he.2⟩
    obtain ⟨q, hl, avoid⟩ := (mem_branchSupp H confs).mp hz
    have hq := q.length_bypass_le_length
    have hav := fun h => avoid (q.support_bypass_subset_support h)
    refine ⟨q.bypass.cons adj, q.bypass_isPath.cons hav, by simp only [length_cons]; omega, ?_⟩
    apply meeting_branch xt adj q.bypass hav (n := 2 * cal.t - 1) (by omega)
    rintro _ ⟨b, hb, hne, rfl⟩
    exact retain b hb hne
  | inr a =>
    rcases a with ⟨r, y⟩
    have ax : (I).Adj (.inl x) (.inr (.inl r)) := ⟨hx, he.1⟩
    have ay : (I).Adj (.inr (.inl r)) (.inl y) := ⟨he.2.1, he.2.2.2⟩
    obtain ⟨q, hl, avoid⟩ := (mem_branchSupp H confs).mp hz
    have hq := q.length_bypass_le_length
    have hav := fun h => avoid (q.support_bypass_subset_support h)
    have noX : Sum.inl x ∉ q.bypass.support := by
      intro hm
      have := four_mul_t_le_T cal
      apply reachAvoid_disjoint_of_girth hS.1 ay ax.symm
        (by simpa using he.2.2.1) (r := 2 * cal.R) (by omega) (.inl x)
      exact ⟨⟨q.bypass.takeUntil _ hm, (q.bypass.length_takeUntil_le_length hm).trans (hq.trans hl),
        fun h => hav (q.bypass.support_takeUntil_subset_support hm h)⟩, reachAvoid_self (by simp)⟩
    refine ⟨(q.bypass.cons ay).cons ax, (q.bypass_isPath.cons hav).cons (by simpa using noX),
      by simp only [length_cons]; omega, meeting_cons xt ax ?_⟩
    apply meeting_branch (show Sum.inr (.inl r) ∈ centralPiece H S Y (.inl x) from he.1) ay q.bypass
      hav (n := 2 * cal.t - 2) (by omega)
    rintro _ ⟨b, hb, hne, rfl⟩
    exact retain b hb hne

private theorem blank_walk (Y : Finset Assign) (C : Finset Center) (e : Res) {z : Assign}
    (hz : z ∈ suppBlank H confs cal S Y C e) : HasCenterWalk H confs cal S Y C (.inr e) z := by
  classical
  simp only [HasCenterWalk, toNode, Sum.elim_inr]
  have root : Sum.inr (.inl e) ∈ centralPiece H S Y (.inr e) := rfl
  have ht : cal.t = 2 * cal.R + 4 := rfl
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨hz, hout⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hs, he⟩ := (mem_factorMembers_inl_iff H S e z).1 (Finset.mem_filter.mp hz).1
    have adj : (I).Adj (.inr (.inl e)) (.inl z) := ⟨hs, he⟩
    refine ⟨.cons adj .nil, IsPath.nil.cons (by simp), by simp only [length_cons, length_nil]; omega,
      meeting_cons root adj ?_⟩
    intro w hw _ _ _ _ _
    obtain rfl : w = Sum.inl z := by simpa using hw
    exact ⟨hs, he, hout⟩
  · obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hy
    have adj : (I).Adj (.inr (.inl e)) (.inl y) := ⟨hs, he⟩
    obtain ⟨q, hl, avoid⟩ := (mem_branchSupp H confs).mp hz
    have hq := q.length_bypass_le_length
    have hav := fun h => avoid (q.support_bypass_subset_support h)
    refine ⟨q.bypass.cons adj, q.bypass_isPath.cons hav, by simp only [length_cons]; omega, ?_⟩
    apply meeting_branch root adj q.bypass hav (n := 2 * cal.t - 1) (by omega)
    rintro _ ⟨b, hb, hne, rfl⟩ h
    exact hn (Finset.mem_filter.mpr ⟨hy, b, hb, hne, h⟩)

variable (H confs cal S) in
private def suppCenter (Y : Finset Assign) (C : Finset Center) : Center → Finset Assign :=
  Sum.elim (suppColor H confs cal S C) (suppBlank H confs cal S Y C)

private theorem suppCenter_pairwiseDisjoint (hS : IsPrunedHost H confs cal D S)
    {F : Finset Assign} {B Hset : Finset Res} (hB : B ⊆ Hset) (hFS : F ⊆ S)
    (hMatch : H.IsMatching F) (hSep : ∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x)
    (C : Finset Center) (hC : F.disjSum B ⊆ C) :
    ((F.disjSum B : Finset Center) : Set Center).PairwiseDisjoint
      (suppCenter H confs cal S (sharedAssigns H S Hset) C) := by
  classical
  let Y := sharedAssigns H S Hset
  have paths (c : Center) (hc : c ∈ F.disjSum B) (z : Assign)
      (hz : z ∈ suppCenter H confs cal S Y C c) : HasCenterWalk H confs cal S Y C c z := by
    cases c with
    | inl x => exact color_walk hS Y C (hFS (Finset.inl_mem_disjSum.mp hc)) hz
    | inr v => exact blank_walk Y C v hz
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro z za zb
  obtain ⟨p₁, h₁, l₁, s₁⟩ := paths a ha z za
  obtain ⟨p₂, h₂, l₂, s₂⟩ := paths b hb z zb
  obtain ⟨w, hw₁, hw₂, q₁, q₂, hq₁, hq₂, lq₁, lq₂, _, _, meet, _⟩ :=
    walk_disjoint_intersection_path p₁ p₂
  have ht := (four_mul_t_le_T cal).1
  have eq₁ := path_eq_takeUntil_of_girth hS.1 q₁ p₁ hq₁ h₁ hw₁ (by omega)
  have eq₂ := path_eq_takeUntil_of_girth hS.1 q₂ p₂ hq₂ h₂ hw₂ (by omega)
  apply central_disjoint hB hMatch hSep ha hb hne (w := w)
  · exact s₁ w hw₁ _ ⟨b, hC hb, hne.symm, rfl⟩ q₂ (lq₂.trans l₂) (eq₁ ▸ meet)
  · apply s₂ w hw₂ _ ⟨a, hC ha, hne, rfl⟩ q₁ (lq₁.trans l₁)
    intro u hu hv
    exact meet u hv (eq₂ ▸ hu)

private theorem disjoint_shared {F : Finset Assign} {Hset : Finset Res}
    (hSep : ∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x) : Disjoint F (sharedAssigns H S Hset) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hd : Disjoint (H.res x) Hset := Finset.disjoint_left.mpr fun v hv h => hSep x hx v h hv
  have hcard := (Finset.mem_filter.mp hy).2
  simp [Finset.disjoint_iff_inter_eq_empty.mp hd] at hcard

private theorem omitted_card {A : Finset Assign} {Hset : Finset Res} {s : ℕ}
    (sizes : ∀ y, (H.res y).card ≤ s) :
    (Hset \ retained H Hset A).card ≤ s * A.card := by
  classical
  have sub : Hset \ retained H Hset A ⊆ A.biUnion H.res := by
    intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    apply hn (Finset.mem_filter.mpr ⟨hv, fun y hy hm => h (Finset.mem_biUnion.mpr ⟨y, hy, hm⟩)⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul A H.res s
    (fun y _ => sizes y)).trans_eq (Nat.mul_comm ..))

private theorem restore_product {α : Type*} [DecidableEq α] {B U : Finset α} {b : α → ℝ}
    {a : ℝ} {s n : ℕ} (ha : 0 < a) (ha1 : a ≤ 1) (hB : B ⊆ U)
    (hsize : (U \ B).card ≤ s * n) (hb : ∀ v ∈ U, a ≤ b v) :
    (∏ v ∈ B, b v) ≤ (∏ v ∈ U, b v) * (a ^ s)⁻¹ ^ n := by
  classical
  have hB0 : 0 ≤ ∏ v ∈ B, b v := Finset.prod_nonneg fun v hv => ha.le.trans (hb v (hB hv))
  have hd : (a ^ s) ^ n ≤ ∏ v ∈ U \ B, b v := by
    rw [← pow_mul]
    apply (pow_le_pow_of_le_one ha.le ha1 hsize).trans
    simpa using (Finset.prod_le_prod₀ (s := U \ B) (f := fun _ => a) (g := b)
      (fun _ _ => ha.le) (fun v hv => hb v (Finset.mem_sdiff.mp hv).1))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (pow_pos ha s) n), mul_comm]
  exact (mul_le_mul_of_nonneg_right hd hB0).trans_eq (Finset.prod_sdiff hB)

private theorem blank_lower (hS : IsPrunedHost H confs cal D S) (hKd : cal.K ≤ cal.d D)
    {i : ℕ} (hi : i ≤ cal.R) (m : ℝ) (hm : 0 ≤ m) (v : Res) :
    bMin cal ≤ min 1 (1 - (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ) +
      m * cal.K / cal.d D) := by
  have hd : 0 < (cal.d D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cal.K_pos.trans hKd))
  have hτ := τAt_bounds cal hi
  have cap := mul_le_mul_of_nonneg_right (hS.2.1 v) hτ.1
  have hζ := cal.hζ0
  have ht := mul_le_mul_of_nonneg_left hτ.2 (show 0 ≤ 1 + cal.ζ by linarith)
  have h : (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ) ≤ (1 + cal.ζ) * cal.τ := by
    apply (div_le_iff₀ hd).2
    calc
      _ ≤ _ := cap
      _ = ((1 + cal.ζ) * cal.τAt i) * (cal.d D : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hd.le
  apply le_min (bMin_le_one cal)
  unfold bMin
  linarith [show 0 ≤ m * (cal.K : ℝ) / (cal.d D : ℝ) by positivity]

variable (H confs cal S) in
private def jointEvent (F : Finset Assign) (Hset : Finset Res) (i : ℕ) : Set Ω :=
  {rk | F ⊆ Mat rk i ∧ Hset ⊆ H.vac (Mat rk i)}

private theorem joint_on_part (hS : IsPrunedHost H confs cal D S) (hKd : cal.K ≤ cal.d D)
    (sizes : ∀ C ∈ confs, 2 ≤ C.card)
    {F : Finset Assign} {Hset : Finset Res} (hFS : F ⊆ S) (hMatch : H.IsMatching F)
    (hSep : ∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x) (i : ℕ) (hi : i ≤ cal.R)
    (hcolor : ∀ x ∈ S, (nibbleCondDist H confs cal hKd S).probOf {rk | Sel rk i x} =
      cal.τAt i / (cal.d D : ℝ))
    (hblank : ∀ v, (nibbleCondDist H confs cal hKd S).probOf {rk | v ∈ H.vac (Mat rk i)} =
      1 - (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ))
    {A : Finset Assign} (hA : A ⊆ sharedAssigns H S Hset) :
    let Y := sharedAssigns H S Hset
    let m : ℝ := ((F.card + Hset.card + Y.card : ℕ) : ℝ)
    let pin := cal.τAt i / (cal.d D : ℝ) + m * (cal.K : ℝ) ^ 2 / (cal.d D : ℝ) ^ 2
    let bv (v : Res) := min (1 : ℝ) (1 - (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ) +
      m * cal.K / cal.d D)
    let μ := nibbleCondDist H confs cal hKd S
    μ.probOf (partEvent Y A ∩ jointEvent H confs cal S F Hset i) ≤
      μ.probOf (partEvent Y A) * (pin ^ F.card * ∏ v ∈ retained H Hset A, bv v) := by
  classical
  intro Y m pin bv μ
  let B := retained H Hset A
  let C := F.disjSum B
  let T := (F ∪ Y).disjSum B
  have hB : B ⊆ Hset := Finset.filter_subset _ _
  have hC : C ⊆ T := Finset.disjSum_mono (Finset.subset_union_left) (Finset.Subset.rfl)
  have hY (z : Assign) (hz : z ∈ Y) : Sum.inl z ∈ T :=
    Finset.inl_mem_disjSum.mpr (Finset.mem_union_right _ hz)
  have hFY : Disjoint F Y := disjoint_shared hSep
  have card : (T.card : ℝ) ≤ m := by
    apply Nat.cast_le.mpr
    change ((F ∪ Y).disjSum B).card ≤ _
    rw [Finset.card_disjSum]
    have hu := Finset.card_union_le F Y
    have hb := Finset.card_le_card hB
    omega
  let U : Center → Set Ω := Sum.elim (colorEvent H confs cal S T i) (blankEvent H confs cal S Y T i)
  let supp := suppCenter H confs cal S Y T
  let bound : Center → ℝ := Sum.elim (fun _ => pin) bv
  have dep (c : Center) (hc : c ∈ C) : EventDependsOn (U c) (supp c) := by
    cases c with
    | inl x => exact color_dep hS T i (hFS (Finset.inl_mem_disjSum.mp hc))
    | inr v => exact blank_dep hS Y T i hi v
  have hd : Disjoint Y (C.biUnion supp) := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    obtain ⟨c, hc, hmem⟩ := Finset.mem_biUnion.mp hm
    cases c with
    | inl x =>
      exact Finset.disjoint_left.mp (color_avoids (H := H) (confs := confs) (cal := cal) (S := S) T
        (Finset.disjoint_left.mp hFY (Finset.inl_mem_disjSum.mp hc)) hY) hmem hz
    | inr v =>
      exact Finset.disjoint_left.mp (blank_avoids (H := H) (confs := confs) (cal := cal) (S := S)
        T Y v hY) hmem hz
  have mass (c : Center) (hc : c ∈ C) : μ.probOf (U c) ≤ bound c := by
    cases c with
    | inl x =>
      have hx := hFS (Finset.inl_mem_disjSum.mp hc)
      have h := color_prob sizes hS hKd T i hx
      rw [hcolor x hx] at h
      apply h.trans
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right card (sq_nonneg _)) (sq_nonneg _))
    | inr v =>
      have h := blank_prob hS hKd Y T i v
      rw [hblank v] at h
      apply h.trans
      exact min_le_min le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right card (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  calc
    _ ≤ μ.probOf (partEvent Y A ∩ ⋂ c ∈ C, U c) := by
      apply μ.probOf_mono
      rintro rk ⟨hp, hF, hH⟩
      refine ⟨hp, Set.mem_iInter₂.mpr ?_⟩
      intro c hc
      cases c with
      | inl x =>
        exact selected_subset T i x ((mem_nibbleMatching_iff H confs S _ _ i x).1
          (hF (Finset.inl_mem_disjSum.mp hc)))
      | inr v =>
        have hv := Finset.inr_mem_disjSum.mp hc
        exact blank_on_part T i hv hp (hH (hB hv))
    _ = μ.probOf (partEvent Y A) * μ.probOf (⋂ c ∈ C, U c) :=
      prodDist_probOf_inter_eq_mul_of_disjoint _ (part_dep hA) (eventDependsOn_biInter C U supp dep) hd
    _ = μ.probOf (partEvent Y A) * ∏ c ∈ C, μ.probOf (U c) := by
      congr 1
      exact prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ C U supp dep
        (suppCenter_pairwiseDisjoint hS hB hFS hMatch hSep T hC)
    _ ≤ μ.probOf (partEvent Y A) * ∏ c ∈ C, bound c :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun c _ => μ.probOf_nonneg (U c)) mass)
        (μ.probOf_nonneg _)
    _ = _ := by simp [bound, C, B, Finset.prod_disjSum]

end SplitProof

open SplitProof in
/-- Joint prescriptions on a fixed host, given its one-center marginal laws. -/
theorem lemma_joint_of_marginals
    {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
    (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) {D Q : ℕ}
    (hKd : cal.K ≤ cal.d D) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (S : Finset Assign) (hS : IsPrunedHost H (augConflicts H cal.hp D) cal D S)
    (F : Finset Assign) (Hset : Finset Res)
    (hFS : F ⊆ S) (hMatch : H.IsMatching F)
    (hSep : ∀ x ∈ F, ∀ v ∈ Hset, v ∉ H.res x)
    (i : ℕ) (hi : i ≤ cal.R)
    (hcolor : ∀ x ∈ S,
      (nibbleCondDist H (augConflicts H cal.hp D) cal hKd S).probOf
        {rk | selectedBy H (augConflicts H cal.hp D) S
          (fun y => (rk y).1) (fun y => (rk y).2) i x} =
        cal.τAt i / (cal.d D : ℝ))
    (hblank : ∀ v : Res,
      (nibbleCondDist H (augConflicts H cal.hp D) cal hKd S).probOf
        {rk | v ∈ H.vac (nibbleMatching H (augConflicts H cal.hp D) S
          (fun y => (rk y).1) (fun y => (rk y).2) i)} =
        1 - (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ)) :
    let Y := sharedAssigns H S Hset
    let mY : ℝ := ((F.card + Hset.card + Y.card : ℕ) : ℝ)
    let pF : ℝ := cal.τAt i / (cal.d D : ℝ) + mY * (cal.K : ℝ) ^ 2 / (cal.d D : ℝ) ^ 2
    let bv : Res → ℝ := fun v =>
      min (1 : ℝ) (1 - (resDegIn H S v : ℝ) * cal.τAt i / (cal.d D : ℝ) +
        mY * (cal.K : ℝ) / (cal.d D : ℝ))
    (nibbleCondDist H (augConflicts H cal.hp D) cal hKd S).probOf
      {rk | F ⊆ nibbleMatching H (augConflicts H cal.hp D) S
          (fun y => (rk y).1) (fun y => (rk y).2) i ∧
        Hset ⊆ H.vac (nibbleMatching H (augConflicts H cal.hp D) S
          (fun y => (rk y).1) (fun y => (rk y).2) i)} ≤
      pF ^ F.card * (∏ v ∈ Hset, bv v) *
        (1 + (cal.K : ℝ) / ((cal.d D : ℝ) * (bMin cal) ^ cal.hp.s)) ^ Y.card := by
  classical
  intro Y mY pF bv
  let confs := augConflicts H cal.hp D
  let μ := nibbleCondDist H confs cal hKd S
  let E := jointEvent H confs cal S F Hset i
  let q : ℝ := (cal.K : ℝ) / cal.d D
  let a := (bMin cal) ^ cal.hp.s
  let base := pF ^ F.card * ∏ v ∈ Hset, bv v
  have hm : 0 ≤ mY := Nat.cast_nonneg _
  have ht := (τAt_bounds cal hi).1
  have hp : 0 ≤ pF := by dsimp only [pF]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hd : 0 < (cal.d D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (cal.K_pos.trans hKd))
  have hq1 : q ≤ 1 := (div_le_one hd).2 (Nat.cast_le.mpr hKd)
  have hb (v : Res) : bMin cal ≤ bv v := blank_lower hS hKd hi mY hm v
  have perPart (A : Finset Assign) (hA : A ∈ Y.powerset) :
      μ.probOf (partEvent Y A ∩ E) ≤ base * (q * a⁻¹) ^ A.card := by
    have sub := Finset.mem_powerset.mp hA
    have h := joint_on_part hS hKd (fun C hc => (augConflicts_card_bounds H hHyp (C := C) hc).1)
      hFS hMatch hSep i hi hcolor hblank sub
    have restore : (∏ v ∈ retained H Hset A, bv v) ≤ (∏ v ∈ Hset, bv v) * a⁻¹ ^ A.card :=
      restore_product (bMin_pos cal) (bMin_le_one cal) (Finset.filter_subset _ _)
        (omitted_card (fun y => (hHyp.H1_size y).2)) (fun v _ => hb v)
    have mass : μ.probOf (partEvent Y A) ≤ q ^ A.card := by
      rw [part_prob hKd sub]
      exact mul_le_of_le_one_right (pow_nonneg hq _)
        (pow_le_one₀ (sub_nonneg.mpr hq1) (sub_le_self _ hq))
    apply h.trans
    calc
      _ ≤ q ^ A.card * (pF ^ F.card * ∏ v ∈ retained H Hset A, bv v) :=
        mul_le_mul_of_nonneg_right mass (mul_nonneg (pow_nonneg hp _) (Finset.prod_nonneg
          fun v _ => (bMin_pos cal).le.trans (hb v)))
      _ ≤ q ^ A.card * (pF ^ F.card * ((∏ v ∈ Hset, bv v) * a⁻¹ ^ A.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left restore (pow_nonneg hp _)) (pow_nonneg hq _)
      _ = base * (q * a⁻¹) ^ A.card := by rw [mul_pow]; dsimp only [base]; ring
  have split : E = ⋃ A ∈ Y.powerset, partEvent Y A ∩ E := by
    ext rk
    constructor
    · intro he
      have cover := part_covers (R := cal.R) Y
      have hall : rk ∈ ⋃ A ∈ Y.powerset, partEvent Y A := by rw [cover]; trivial
      obtain ⟨A, hA, hpA⟩ := Set.mem_iUnion₂.mp hall
      exact Set.mem_iUnion₂.mpr ⟨A, hA, hpA, he⟩
    · intro hall
      obtain ⟨_, _, _, he⟩ := Set.mem_iUnion₂.mp hall
      exact he
  calc
    μ.probOf E = ∑ A ∈ Y.powerset, μ.probOf (partEvent Y A ∩ E) := by
      conv_lhs => rw [split]
      exact probOf_disjoint_union μ _ _ fun _ ha' _ hb' hn =>
        ((part_disjoint (R := cal.R) Y) ha' hb' hn).mono Set.inter_subset_left Set.inter_subset_left
    _ ≤ ∑ A ∈ Y.powerset, base * (q * a⁻¹) ^ A.card := Finset.sum_le_sum perPart
    _ = base * (1 + q * a⁻¹) ^ Y.card := by rw [← Finset.mul_sum, sum_powerset_pow_card]
    _ = _ := by
      have eq : q * a⁻¹ = (cal.K : ℝ) / ((cal.d D : ℝ) * (bMin cal) ^ cal.hp.s) := by
        change ((cal.K : ℝ) / (cal.d D : ℝ)) * a⁻¹ = (cal.K : ℝ) / ((cal.d D : ℝ) * a)
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ac_rfl
      rw [eq]

end

end CFJM.Nibble
