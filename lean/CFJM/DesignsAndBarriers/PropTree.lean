import CFJM.Contracts
import Mathlib.GroupTheory.Perm.Fin

/-!
# Proposition 8 (`prop:tree`): Full-Branching Tree Ball inside a High-Girth `D`-Regular Cayley Graph

For every `D ≥ 3`, `Q ≥ D`, and `R_depth ≥ 2`, constructs:
- `W_N`: the finite set of reduced words of length `≤ N = 2 * R_depth + 2` over `Fin D`;
- `D` distinct nonidentity involutions `π_a ∈ Equiv.Perm W_N` acting by left prepending/cancellation
  within `W_N` (fixing boundary words of length `N` not starting with `a`);
- the simple `D`-regular Cayley graph `G` on `V = Equiv.Perm W_N` with girth `≥ N + 1 = 2 R_depth + 3`;
- the all-pairs permutation cover `C : FullPermCover G Q` (identity on disjoint same-depth-parity
  pairs, `Equiv.swap 0 1` on all other pairs) and constant selection `σ ≡ 0`,
verifying `C.IsProper σ` and full `(D - 1)`-branching `C.IsAllPairsAlternating σ` extensions at
every descending path of length `2 ≤ m < R_depth` from `v₀ = 1`.
-/

namespace CFJM.DesignsAndBarriers

open CFJM.SpecGate

namespace PropTree

/-- A word over `Fin D` is reduced if it has no consecutive equal letters. -/
private def IsReduced {D : ℕ} : List (Fin D) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ b ∧ IsReduced (b :: t)

private lemma isReduced_tail {D : ℕ} {a : Fin D} {t : List (Fin D)}
    (h : IsReduced (a :: t)) : IsReduced t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

private lemma isReduced_cons_iff {D : ℕ} (a : Fin D) (t : List (Fin D)) :
    IsReduced (a :: t) ↔ t.head? ≠ some a ∧ IsReduced t := by
  cases t with
  | nil => simp [IsReduced]
  | cons b t' =>
    simp only [IsReduced, List.head?_cons, ne_eq, Option.some.injEq]
    constructor
    · rintro ⟨hab, ht⟩; exact ⟨Ne.symm hab, ht⟩
    · rintro ⟨hba, ht⟩; exact ⟨Ne.symm hba, ht⟩

/-- Finite set of all reduced words over `Fin D` of length at most `k`. -/
private def redWords (D : ℕ) : ℕ → Finset (List (Fin D))
  | 0 => {[]}
  | k + 1 =>
      redWords D k ∪
        (Finset.univ : Finset (Fin D)).biUnion fun a =>
          ((redWords D k).filter (fun l => l.head? ≠ some a)).image (a :: ·)

private lemma mem_redWords_iff (D : ℕ) :
    ∀ (k : ℕ) (l : List (Fin D)), l ∈ redWords D k ↔ l.length ≤ k ∧ IsReduced l
  | 0, l => by
    cases l with
    | nil => simp [redWords, IsReduced]
    | cons a t => simp [redWords]
  | k + 1, l => by
    simp only [redWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, mem_redWords_iff D k]
    constructor
    · rintro (⟨hlen, hred⟩ | ⟨a, t, ⟨⟨hlen, hred⟩, hhead⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hlen, hred⟩
      · exact ⟨Nat.succ_le_succ hlen, (isReduced_cons_iff a t).2 ⟨hhead, hred⟩⟩
    · rintro ⟨hlen, hred⟩
      cases l with
      | nil => left; exact ⟨Nat.zero_le k, trivial⟩
      | cons a t =>
        right
        have ht := (isReduced_cons_iff a t).1 hred
        exact ⟨a, t, ⟨⟨Nat.le_of_succ_le_succ hlen, ht.2⟩, ht.1⟩, rfl⟩

/-- Finite type of reduced words over `Fin D` of length at most `N`. -/
private abbrev RedWord (D N : ℕ) := {l : List (Fin D) // l ∈ redWords D N}

private def emptyWord (D N : ℕ) : RedWord D N :=
  ⟨[], (mem_redWords_iff D N []).2 ⟨Nat.zero_le N, trivial⟩⟩

/-- Left multiplication / cancellation involution on `RedWord D N`. -/
private def piFun {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) (w : RedWord D N) : RedWord D N :=
  match hw : w.1 with
  | [] => ⟨[a], (mem_redWords_iff D N [a]).2 ⟨hN, trivial⟩⟩
  | b :: t =>
      if hba : b = a then
        ⟨t, (mem_redWords_iff D N t).2 <| by
          have hmem := (mem_redWords_iff D N (b :: t)).1 (hw ▸ w.2)
          exact ⟨Nat.le_trans (Nat.le_succ _) hmem.1, isReduced_tail hmem.2⟩⟩
      else if hlen : (b :: t).length < N then
        ⟨a :: b :: t, (mem_redWords_iff D N (a :: b :: t)).2 <| by
          have hmem := (mem_redWords_iff D N (b :: t)).1 (hw ▸ w.2)
          exact ⟨Nat.succ_le_of_lt hlen, ⟨Ne.symm hba, hmem.2⟩⟩⟩
      else w

private lemma piFun_val_nil {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) (h : [] ∈ redWords D N) :
    (piFun hN a ⟨[], h⟩).1 = [a] := rfl

private lemma piFun_val_cons_eq {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) (t : List (Fin D))
    (h : a :: t ∈ redWords D N) :
    (piFun hN a ⟨a :: t, h⟩).1 = t := by
  simp [piFun]

private lemma piFun_val_cons_ne_lt {D N : ℕ} (hN : 1 ≤ N) (a b : Fin D) (t : List (Fin D))
    (h : b :: t ∈ redWords D N) (hba : b ≠ a) (hlen : (b :: t).length < N) :
    (piFun hN a ⟨b :: t, h⟩).1 = a :: b :: t := by
  have hlen' : t.length + 1 < N := hlen
  simp [piFun, hba, hlen']

private lemma piFun_val_cons_ne_ge {D N : ℕ} (hN : 1 ≤ N) (a b : Fin D) (t : List (Fin D))
    (h : b :: t ∈ redWords D N) (hba : b ≠ a) (hlen : ¬ (b :: t).length < N) :
    (piFun hN a ⟨b :: t, h⟩).1 = b :: t := by
  have hlen' : ¬ t.length + 1 < N := hlen
  simp [piFun, hba, hlen']

private lemma piFun_invol {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) (w : RedWord D N) :
    piFun hN a (piFun hN a w) = w := by
  rcases w with ⟨l, hl⟩
  have hmem := (mem_redWords_iff D N l).1 hl
  apply Subtype.ext
  cases l with
  | nil =>
    have h1 : (piFun hN a ⟨[], hl⟩).1 = [a] := piFun_val_nil hN a hl
    rcases hp1 : piFun hN a ⟨[], hl⟩ with ⟨l1, hl1⟩
    rw [hp1] at h1; dsimp only at h1; subst h1
    exact piFun_val_cons_eq hN a [] hl1
  | cons b t =>
    by_cases hba : b = a
    · subst hba
      have htail := (isReduced_cons_iff b t).1 hmem.2
      have htlen : t.length < N := Nat.lt_of_succ_le hmem.1
      have h1 : (piFun hN b ⟨b :: t, hl⟩).1 = t := piFun_val_cons_eq hN b t hl
      rcases hp1 : piFun hN b ⟨b :: t, hl⟩ with ⟨l1, hl1⟩
      rw [hp1] at h1; dsimp only at h1; subst h1
      cases l1 with
      | nil => exact piFun_val_nil hN b hl1
      | cons c t' =>
        have hcb : c ≠ b := by simpa using htail.1
        exact piFun_val_cons_ne_lt hN b c t' hl1 hcb htlen
    · by_cases hlen : (b :: t).length < N
      · have h1 : (piFun hN a ⟨b :: t, hl⟩).1 = a :: b :: t :=
          piFun_val_cons_ne_lt hN a b t hl hba hlen
        rcases hp1 : piFun hN a ⟨b :: t, hl⟩ with ⟨l1, hl1⟩
        rw [hp1] at h1; dsimp only at h1; subst h1
        exact piFun_val_cons_eq hN a (b :: t) hl1
      · have h1 : (piFun hN a ⟨b :: t, hl⟩).1 = b :: t :=
          piFun_val_cons_ne_ge hN a b t hl hba hlen
        rcases hp1 : piFun hN a ⟨b :: t, hl⟩ with ⟨l1, hl1⟩
        rw [hp1] at h1; dsimp only at h1; subst h1
        exact piFun_val_cons_ne_ge hN a b t hl1 hba hlen

/-- Involution `π_a ∈ Equiv.Perm (RedWord D N)`. -/
private def piPerm {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) : Equiv.Perm (RedWord D N) where
  toFun := piFun hN a
  invFun := piFun hN a
  left_inv := piFun_invol hN a
  right_inv := piFun_invol hN a

private lemma piPerm_mul_self {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) :
    piPerm hN a * piPerm hN a = 1 := by
  apply Equiv.ext
  intro w
  exact piFun_invol hN a w

private lemma piPerm_emptyWord {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) :
    (piPerm hN a (emptyWord D N)).1 = [a] := rfl

private lemma piPerm_inj {D N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (piPerm (D := D) (N := N) hN) := by
  intro a b hab
  have hval := congrArg (fun p : Equiv.Perm (RedWord D N) => (p (emptyWord D N)).1) hab
  rw [piPerm_emptyWord, piPerm_emptyWord] at hval
  injection hval

private lemma piPerm_ne_one {D N : ℕ} (hN : 1 ≤ N) (a : Fin D) :
    piPerm hN a ≠ 1 := by
  intro h
  have hval := congrArg (fun p : Equiv.Perm (RedWord D N) => (p (emptyWord D N)).1) h
  rw [piPerm_emptyWord] at hval
  simp [emptyWord] at hval

/-- Evaluate a word `w` as the product `π_{a₀} * π_{a₁} * ... * π_{a_{k-1}}`. -/
private def evalWord {D N : ℕ} (hN : 1 ≤ N) : List (Fin D) → Equiv.Perm (RedWord D N)
  | [] => 1
  | a :: t => piPerm hN a * evalWord hN t

private lemma evalWord_emptyWord {D N : ℕ} (hN : 1 ≤ N) :
    ∀ (w : List (Fin D)), IsReduced w → w.length ≤ N →
      (evalWord hN w (emptyWord D N)).1 = w
  | [], _, _ => rfl
  | a :: t, hred, hlen => by
    have ht := (isReduced_cons_iff a t).1 hred
    have htlen : t.length < N := Nat.lt_of_succ_le hlen
    have ih := evalWord_emptyWord hN t ht.2 (Nat.le_of_lt htlen)
    change (piFun hN a (evalWord hN t (emptyWord D N))).1 = a :: t
    rcases hres : evalWord hN t (emptyWord D N) with ⟨l, hl⟩
    rw [hres] at ih
    dsimp only at ih
    subst ih
    cases l with
    | nil => exact piFun_val_nil hN a hl
    | cons b t' =>
      have hba : b ≠ a := by simpa using ht.1
      exact piFun_val_cons_ne_lt hN a b t' hl hba htlen

/-- The finite `D`-regular Cayley graph on `Equiv.Perm (RedWord D N)`. -/
private def cayleyGraph {D N : ℕ} (hN : 1 ≤ N) : SimpleGraph (Equiv.Perm (RedWord D N)) where
  Adj g h := ∃ a : Fin D, g * piPerm hN a = h
  symm := ⟨fun g h ⟨a, ha⟩ => ⟨a, by rw [← ha, mul_assoc, piPerm_mul_self, mul_one]⟩⟩
  loopless := ⟨fun g ⟨a, ha⟩ => by
    have h1 : g * piPerm hN a = g * 1 := by simpa using ha
    exact piPerm_ne_one hN a (mul_left_cancel h1)⟩

private instance cayleyGraphDecidableRel {D N : ℕ} (hN : 1 ≤ N) :
    DecidableRel (cayleyGraph (D := D) (N := N) hN).Adj :=
  fun _ _ => inferInstanceAs (Decidable (∃ _ : Fin D, _))

private lemma cayleyGraph_degree {D N : ℕ} (hN : 1 ≤ N) (g : Equiv.Perm (RedWord D N)) :
    (cayleyGraph (D := D) (N := N) hN).degree g = D := by
  have hnb : (cayleyGraph hN).neighborFinset g = Finset.univ.image (fun a : Fin D => g * piPerm hN a) := by
    ext h
    rw [SimpleGraph.mem_neighborFinset]
    simp [cayleyGraph]
  rw [SimpleGraph.degree, hnb, Finset.card_image_of_injective _ (fun a b hab =>
    piPerm_inj hN (mul_left_cancel hab)), Finset.card_univ, Fintype.card_fin]

/-- Extract the letter word of a walk in `cayleyGraph hN`. -/
private noncomputable def walkWord {D N : ℕ} (hN : 1 ≤ N) :
    ∀ {g h : Equiv.Perm (RedWord D N)}, (cayleyGraph hN).Walk g h → List (Fin D)
  | _, _, .nil => []
  | _, _, .cons hadj p => Classical.choose hadj :: walkWord hN p

private lemma walkWord_length {D N : ℕ} (hN : 1 ≤ N) :
    ∀ {g h : Equiv.Perm (RedWord D N)} (p : (cayleyGraph hN).Walk g h),
      (walkWord hN p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp [walkWord, walkWord_length hN p]

private lemma walk_mul_evalWord {D N : ℕ} (hN : 1 ≤ N) :
    ∀ {g h : Equiv.Perm (RedWord D N)} (p : (cayleyGraph hN).Walk g h),
      g * evalWord hN (walkWord hN p) = h
  | g, _, .nil => by simp [walkWord, evalWord]
  | g, _, .cons hadj p => by
    simp only [walkWord, evalWord]
    rw [← mul_assoc, Classical.choose_spec hadj, walk_mul_evalWord hN p]

private lemma walkWord_isReduced_of_edges_nodup {D N : ℕ} (hN : 1 ≤ N) :
    ∀ {g h : Equiv.Perm (RedWord D N)} (p : (cayleyGraph hN).Walk g h),
      p.edges.Nodup → IsReduced (walkWord hN p)
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | g, _, @SimpleGraph.Walk.cons _ _ _ v1 _ h1 (@SimpleGraph.Walk.cons _ _ _ v2 _ h2 p), hnodup => by
    have htail : IsReduced (walkWord hN (.cons h2 p)) :=
      walkWord_isReduced_of_edges_nodup hN (.cons h2 p) (List.nodup_cons.1 hnodup).2
    refine ⟨?_, htail⟩
    intro heq
    have hnotmem := (List.nodup_cons.1 hnodup).1
    let a1 := Classical.choose h1
    let a2 := Classical.choose h2
    have ha : a1 = a2 := heq
    have hstep1 : g * piPerm hN a1 = v1 := Classical.choose_spec h1
    have hstep2 : v1 * piPerm hN a2 = v2 := Classical.choose_spec h2
    have hback : g = v2 := by
      calc
        g = g * (piPerm hN a1 * piPerm hN a1) := by rw [piPerm_mul_self, mul_one]
        _ = (g * piPerm hN a1) * piPerm hN a2 := by rw [mul_assoc, ha]
        _ = v1 * piPerm hN a2 := by rw [hstep1]
        _ = v2 := hstep2
    apply hnotmem
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons]
    refine List.mem_cons.2 (Or.inl ?_)
    change s(g, v1) = s(v1, v2)
    rw [← hback, Sym2.eq_swap]

private lemma cayleyGraph_girth {D N : ℕ} (hN : 1 ≤ N) :
    HasGirthAtLeast (cayleyGraph (D := D) (N := N) hN) (N + 1) := by
  intro g p hp
  by_contra hlt
  have hlen : p.length ≤ N := by omega
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
  have hred : IsReduced (walkWord hN p) := walkWord_isReduced_of_edges_nodup hN p hnodup
  have hmul : g * evalWord hN (walkWord hN p) = g := walk_mul_evalWord hN p
  have heval1 : evalWord hN (walkWord hN p) = 1 :=
    mul_left_cancel (a := g) (by simpa using hmul)
  have hword_len : (walkWord hN p).length = p.length := walkWord_length hN p
  have hev := evalWord_emptyWord hN (walkWord hN p) hred (hword_len ▸ hlen)
  rw [heval1] at hev
  change ([] : List (Fin D)) = walkWord hN p at hev
  have h0 : (walkWord hN p).length = 0 := by rw [← hev]; rfl
  omega

/-- Prefix subwalk of `p` of length `i` (when `i ≤ p.length`). -/
private def prefixWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), G.Walk u (p.getVert i)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h p', i + 1 => .cons h (prefixWalk p' i)

private lemma prefixWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i ≤ p.length → (prefixWalk p i).length = i
  | _, _, .nil, i, hi => by simp at hi; subst hi; rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p', i + 1, hi => by
    simp only [prefixWalk]
    exact congrArg Nat.succ (prefixWalk_length p' i (Nat.le_of_succ_le_succ hi))

private lemma prefixWalk_edges_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), (prefixWalk p i).edges ⊆ p.edges
  | _, _, .nil, _ => by intro e he; exact (List.not_mem_nil he).elim
  | _, _, .cons _ _, 0 => by intro e he; exact (List.not_mem_nil he).elim
  | _, _, .cons _ p', i + 1 => by
    intro e he
    simp only [prefixWalk, SimpleGraph.Walk.edges_cons] at he ⊢
    rcases List.mem_cons.1 he with rfl | he'
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (prefixWalk_edges_subset p' i he'))

private lemma prefixWalk_edges_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), p.edges.Nodup → (prefixWalk p i).edges.Nodup
  | _, _, .nil, _, _ => List.nodup_nil
  | _, _, .cons _ _, 0, _ => List.nodup_nil
  | _, _, .cons _ p', i + 1, hnd => by
    rcases List.nodup_cons.1 hnd with ⟨hnot, hnd'⟩
    exact List.nodup_cons.2
      ⟨fun h => hnot (prefixWalk_edges_subset p' i h), prefixWalk_edges_nodup p' i hnd'⟩

private lemma walk_edges_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.edges.length),
      p.edges[i] = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ p', 0, _ => by
    cases p' <;> simp [SimpleGraph.Walk.edges_cons]
  | _, _, .cons _ p', i + 1, hi => by
    simpa [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.getVert_cons_succ] using
      walk_edges_getElem p' i (Nat.lt_of_succ_lt_succ hi)

private lemma walk_getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have h1 : p.support[i] = p.getVert i := (p.getVert_eq_support_getElem hi).symm
  have h2 : p.support[j] = p.getVert j := (p.getVert_eq_support_getElem hj).symm
  have hsup : p.support[i] = p.support[j] := by rw [h1, h2, heq]
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).1 hsup

/-- Depth of a vertex `g ∈ Equiv.Perm (RedWord D N)` measured by the word length of `g []`. -/
private def vDepth {D N : ℕ} (g : Equiv.Perm (RedWord D N)) : ℕ :=
  (g (emptyWord D N)).1.length

private lemma vDepth_getVert_eq {D N : ℕ} (hN : 1 ≤ N)
    {u : Equiv.Perm (RedWord D N)} (p : (cayleyGraph hN).Walk 1 u)
    (hnd : p.edges.Nodup) (hlen : p.length ≤ N)
    {i : ℕ} (hi : i ≤ p.length) :
    vDepth (p.getVert i) = i := by
  let q := prefixWalk p i
  have hqlen : q.length = i := prefixWalk_length p i hi
  have hqnd : q.edges.Nodup := prefixWalk_edges_nodup p i hnd
  have hqred : IsReduced (walkWord hN q) := walkWord_isReduced_of_edges_nodup hN q hqnd
  have hmul : evalWord hN (walkWord hN q) = p.getVert i := by
    simpa using walk_mul_evalWord hN q
  have hwl : (walkWord hN q).length = i := by rw [walkWord_length, hqlen]
  have hev := evalWord_emptyWord hN (walkWord hN q) hqred (by omega)
  dsimp [vDepth]
  rw [← hmul, hev, hwl]

/-- Edge depth in `cayleyGraph hN`: minimum `vDepth` of its two endpoints. -/
private def edgeDepth {D N : ℕ} (hN : 1 ≤ N)
    (e : (cayleyGraph (D := D) (N := N) hN).edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v => min (vDepth u) (vDepth v), fun _ _ => min_comm _ _⟩ e.1

end PropTree

/-- **Proposition 8 (`prop:tree`)**: Finite `D`-regular high-girth Cayley graph with an all-pairs
permutation cover allowing full `(D - 1)`-branching alternating extensions at every internal step. -/
theorem prop8_tree : Section10PropTreeStmt := by
  intro D Q R_depth hD hDQ hR
  let N : ℕ := 2 * R_depth + 2
  have hN : 1 ≤ N := by omega
  let V := Equiv.Perm (PropTree.RedWord D N)
  let G : SimpleGraph V := PropTree.cayleyGraph hN
  let v₀ : V := 1
  have hQ0 : 0 < Q := by omega
  have hQ1 : 1 < Q := by omega
  let z0 : Fin Q := ⟨0, hQ0⟩
  let z1 : Fin Q := ⟨1, hQ1⟩
  have hz01 : z0 ≠ z1 := by
    intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  let shouldMatch : G.edgeSet → G.edgeSet → Prop := fun e₁ e₂ =>
    ¬ EdgesIncident G e₁ e₂ ∧ PropTree.edgeDepth hN e₁ % 2 = PropTree.edgeDepth hN e₂ % 2
  have hmatch_symm : ∀ e₁ e₂, shouldMatch e₁ e₂ ↔ shouldMatch e₂ e₁ := by
    intro e₁ e₂
    dsimp [shouldMatch]
    have hinc : EdgesIncident G e₁ e₂ ↔ EdgesIncident G e₂ e₁ := by
      constructor <;> rintro ⟨hne, x, hx1, hx2⟩ <;> exact ⟨hne.symm, x, hx2, hx1⟩
    rw [hinc, eq_comm]
  classical
  let C : FullPermCover G Q :=
    { perm := fun {e₁ e₂} _ =>
        if shouldMatch e₁ e₂ then Equiv.refl (Fin Q) else Equiv.swap z0 z1
      symm := fun {e₁ e₂} _ => by
        by_cases h : shouldMatch e₁ e₂
        · have h' : shouldMatch e₂ e₁ := (hmatch_symm e₁ e₂).1 h
          simp [h, h']
        · have h' : ¬ shouldMatch e₂ e₁ := fun hc => h ((hmatch_symm e₁ e₂).2 hc)
          simp [h, h'] }
  let σ : G.edgeSet → Fin Q := fun _ => z0
  refine ⟨V, inferInstance, inferInstance, G, PropTree.cayleyGraphDecidableRel hN, v₀, C, σ,
    PropTree.cayleyGraph_degree hN, PropTree.cayleyGraph_girth hN, ?_, ?_⟩
  · intro e₁ e₂ hinc
    have hnot : ¬ shouldMatch e₁ e₂ := fun hm => hm.1 hinc
    simp [C, σ, hnot, hz01.symm]
  · intro m hm hmR u p hp hplen w hw hw_not
    let p_ext : G.Walk v₀ w := p.concat hw
    let es : List G.edgeSet :=
      p_ext.edges.pmap (fun e he => ⟨e, he⟩) (fun _ he => p_ext.edges_subset_edgeSet he)
    have hp_ext_path : p_ext.IsPath := hp.concat hw_not hw
    have hp_ext_len : p_ext.length = m + 1 := by simp [p_ext, hplen]
    have hp_ext_len_le : p_ext.length ≤ N := by omega
    have hp_ext_nodup : p_ext.edges.Nodup := hp_ext_path.isTrail.edges_nodup
    have hes_len : es.length = p_ext.edges.length := List.length_pmap
    have hes_val : ∀ (i : Fin es.length),
        (es[i] : Sym2 V) = s(p_ext.getVert i.1, p_ext.getVert (i.1 + 1)) := by
      intro i
      have hi : i.1 < p_ext.edges.length := by omega
      have h1 : (es[i] : Sym2 V) = p_ext.edges[i.1] := by
        dsimp [es]
        simp
      rw [h1, PropTree.walk_edges_getElem p_ext i.1 hi]
    have hes_depth : ∀ (i : Fin es.length), PropTree.edgeDepth hN es[i] = i.1 := by
      intro i
      have hi_le : i.1 + 1 ≤ p_ext.length := by
        have hlt := i.2
        have hl1 := hes_len
        have hl2 := p_ext.length_edges
        omega
      have hval : (es[i] : Sym2 V) = s(p_ext.getVert i.1, p_ext.getVert (i.1 + 1)) := hes_val i
      change Sym2.lift ⟨fun u v => min (PropTree.vDepth u) (PropTree.vDepth v),
        fun _ _ => min_comm _ _⟩ (es[i] : Sym2 V) = i.1
      rw [hval]
      simp only [Sym2.lift_mk]
      rw [PropTree.vDepth_getVert_eq hN p_ext hp_ext_nodup hp_ext_len_le (Nat.le_of_succ_le hi_le),
        PropTree.vDepth_getVert_eq hN p_ext hp_ext_nodup hp_ext_len_le hi_le]
      omega
    refine ⟨?_, ?_, ?_⟩
    · refine List.Nodup.pmap (fun a _ b _ h => congrArg Subtype.val h) hp_ext_nodup
    · intro i j hij hpar hne
      have hnot_inc : ¬ EdgesIncident G es[i] es[j] := by
        rintro ⟨_, x, hx1, hx2⟩
        rw [hes_val i, Sym2.mem_iff] at hx1
        rw [hes_val j, Sym2.mem_iff] at hx2
        have hi_len : i.1 + 1 ≤ p_ext.length := by
          have hlt : i.1 < es.length := i.2
          have hl1 := hes_len; have hl2 := p_ext.length_edges; omega
        have hj_len : j.1 + 1 ≤ p_ext.length := by
          have hlt : j.1 < es.length := j.2
          have hl1 := hes_len; have hl2 := p_ext.length_edges; omega
        rcases hx1 with rfl | rfl <;> rcases hx2 with hEq | hEq
        · have := PropTree.walk_getVert_inj_of_isPath hp_ext_path (by omega) (by omega) hEq
          exact hij (Fin.ext this)
        · have := PropTree.walk_getVert_inj_of_isPath hp_ext_path (by omega) (by omega) hEq
          omega
        · have := PropTree.walk_getVert_inj_of_isPath hp_ext_path (by omega) (by omega) hEq
          omega
        · have := PropTree.walk_getVert_inj_of_isPath hp_ext_path (by omega) (by omega) hEq
          exact hij (Fin.ext (by omega))
      have hm_ij : shouldMatch es[i] es[j] := ⟨hnot_inc, by rw [hes_depth i, hes_depth j]; exact hpar⟩
      change (if shouldMatch es[i] es[j] then Equiv.refl (Fin Q) else Equiv.swap z0 z1) z0 = z0
      simp only [hm_ij, ↓reduceIte, Equiv.refl_apply]
    · intro i j hpar hne
      have hnot : ¬ shouldMatch es[i] es[j] := by
        intro hm_ij
        have hp_eq := hm_ij.2
        rw [hes_depth i, hes_depth j] at hp_eq
        exact hpar hp_eq
      change (if shouldMatch es[i] es[j] then Equiv.refl (Fin Q) else Equiv.swap z0 z1) z0 ≠ z0
      simp only [hnot, ↓reduceIte, Equiv.swap_apply_left]
      exact hz01.symm

end CFJM.DesignsAndBarriers
