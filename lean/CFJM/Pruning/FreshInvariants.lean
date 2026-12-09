import CFJM.Pruning.AugBounds
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fresh-Step Invariants and Bipartite Walk Decomposition

Establishes both Section 2 witness invariants for Lemma 2.1 (`lem:prune`):
1. **Case 1 (Augmented Host)**: The deletion-graph invariant `DelInv` (deleting `x₀` leaves
   its incident factor nodes in distinct connected components and `x₀` partner-free),
   preserved by fresh root, resource, and conflict steps.
2. **Case 2 (No-Partner Union Sample)**: The tree-attachment invariant (every fresh
   resource or conflict step attaches a pure tree at one old node, creating no new cycles
   through either `x₀` or a newly exposed conflict factor `h₀`).
Also provides bipartite cycle/walk decomposition into step lists.
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section UsedResourcesAndFresh

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Resources appearing on at least one assignment in `S`. -/
def usedRes (H : MatchingHostSpec Res Assign) (S : Finset Assign) : Finset Res :=
  S.biUnion H.res

lemma mem_usedRes_iff (H : MatchingHostSpec Res Assign) {S : Finset Assign} {v : Res} :
    v ∈ usedRes H S ↔ ∃ x ∈ S, v ∈ H.res x := by
  simp [usedRes]

lemma card_usedRes_le {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q) (S : Finset Assign) :
    (usedRes H S).card ≤ hp.s * S.card := by
  calc
    (usedRes H S).card ≤ ∑ x ∈ S, (H.res x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, hp.s := Finset.sum_le_sum fun x _ => (hHyp.H1_size x).2
    _ = S.card * hp.s := by rw [Finset.sum_const, smul_eq_mul]
    _ = hp.s * S.card := Nat.mul_comm _ _

/-- Freshness of adding a single new assignment `z` via resource `v`: `z` hits no other old
resource in `usedRes H S` and completes no conflict in `confs`. -/
def IsFreshResStep (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (v : Res) (z : Assign) : Prop :=
  (∀ u ∈ H.res z, u ∈ usedRes H S → u = v) ∧
  (∀ C ∈ confs, C ⊆ insert z S → z ∉ C)

/-- Freshness of a Case-1 conflict step `C` anchored at `cur ∈ S`. -/
def IsFreshConfStepCase1 (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (S : Finset Assign) (cur : Assign) (C : Finset Assign) : Prop :=
  C ∈ H.conflicts ∧
  C ∩ S = {cur} ∧
  (∀ z ∈ C.erase cur, Disjoint (H.res z) (usedRes H S)) ∧
  (∀ z ∈ C.erase cur, ∀ w ∈ S, ¬ arePartners H hp D z w) ∧
  (∀ C' ∈ augConflicts H hp D, C' ⊆ S ∪ C →
    (C' ∩ S).Nonempty → (C' ∩ C.erase cur).Nonempty →
      C' = C ∨ ∃ w ∈ S, w ≠ cur ∧ arePartners H hp D cur w ∧ C' = insert w (C.erase cur))

/-- Freshness of a Case-2 conflict step `C` anchored at `cur ∈ S` (no partners). -/
def IsFreshConfStepCase2 (H : MatchingHostSpec Res Assign)
    (S : Finset Assign) (cur : Assign) (C : Finset Assign) : Prop :=
  C ∈ H.conflicts ∧
  C ∩ S = {cur} ∧
  (∀ z ∈ C.erase cur, Disjoint (H.res z) (usedRes H S)) ∧
  (∀ C' ∈ H.conflicts, C' ≠ C → C' ⊆ S ∪ C → C' ⊆ S)

/-- When there are no partners, Case-1 conflict freshness implies Case-2 conflict freshness. -/
lemma isFreshConfStepCase2_of_case1_no_partners
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (hnp : ∀ x y : Assign, ¬ arePartners H hp D x y)
    {S : Finset Assign} {cur : Assign} {C : Finset Assign}
    (hcurS : cur ∈ S)
    (hfresh : IsFreshConfStepCase1 H hp D S cur C) :
    IsFreshConfStepCase2 H S cur C := by
  rcases hfresh with ⟨hCorig, hCint, hdisj, _, hcross⟩
  refine ⟨hCorig, hCint, hdisj, ?_⟩
  intro C' hC'orig hne hC'sub
  by_contra hnotS
  have hZne : (C' ∩ C.erase cur).Nonempty := by
    obtain ⟨z, hzC', hzS⟩ := Finset.not_subset.1 hnotS
    have hzC : z ∈ C := (Finset.mem_union.1 (hC'sub hzC')).resolve_left hzS
    have hz_ne : z ≠ cur := fun h => hzS (h ▸ hcurS)
    exact ⟨z, Finset.mem_inter.2 ⟨hzC', Finset.mem_erase.2 ⟨hz_ne, hzC⟩⟩⟩
  have hSne : (C' ∩ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hC'C : C' ⊆ C := by
      intro z hzC'
      have hzS : z ∉ S := fun h => by
        have : z ∈ C' ∩ S := Finset.mem_inter.2 ⟨hzC', h⟩
        rw [hemp] at this
        exact Finset.notMem_empty _ this
      exact (Finset.mem_union.1 (hC'sub hzC')).resolve_left hzS
    exact hne (hHyp.C1_minimal C' hC'orig C hCorig hC'C)
  have hC'aug : C' ∈ augConflicts H hp D := Finset.mem_union_left _ hC'orig
  rcases hcross C' hC'aug hC'sub hSne hZne with rfl | ⟨w, _, _, hpart, _⟩
  · exact hne rfl
  · exact hnp cur w hpart

end UsedResourcesAndFresh

section CycleHelpersAndBipartiteDecomp

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Vertex `u` lies on some simple cycle in graph `G`. -/
def HasCycleAt {α : Type*} (G : SimpleGraph α) (u : α) : Prop :=
  ∃ p : G.Walk u u, p.IsCycle

private lemma walk_getVert_one {α : Type*} {G : SimpleGraph α} {u w : α} :
    ∀ {p : G.Walk u w}, ¬ p.Nil → p.getVert 1 = p.snd
  | .nil, h => absurd .nil h
  | .cons _ _, _ => rfl

private lemma mem_support_of_mem_edges_sym2 {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (w : G.Walk u v) {e : Sym2 α}, e ∈ w.edges → ∀ {x : α}, x ∈ e → x ∈ w.support
  | _, _, .nil, _, he, _, _ => by simp at he
  | _, _, .cons _ q, e, he, x, hx => by
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact SimpleGraph.Walk.start_mem_support _
        · exact List.mem_cons_of_mem _ q.start_mem_support
      · exact List.mem_cons_of_mem _ (mem_support_of_mem_edges_sym2 q he' hx)

/-- Every vertex on a cycle has two distinct cycle neighbors, each having another neighbor. -/
lemma exists_two_cycle_neighbors_with_deg {α : Type*} {G : SimpleGraph α}
    {v₀ : α} {σ : G.Walk v₀ v₀} (hσ : σ.IsCycle) {u : α} (hu : u ∈ σ.support) :
    ∃ y₁ y₂ : α, y₁ ≠ y₂ ∧ G.Adj u y₁ ∧ G.Adj u y₂ ∧
      y₁ ∈ σ.support ∧ y₂ ∈ σ.support ∧
      (∃ z₁ ≠ u, G.Adj y₁ z₁) ∧ (∃ z₂ ≠ u, G.Adj y₂ z₂) := by
  classical
  let q := σ.rotate u hu
  have hq : q.IsCycle := hσ.rotate hu
  have hlen : 3 ≤ q.length := hq.three_le_length
  have hne := hq.snd_ne_penultimate
  have hnot_nil : ¬ q.Nil := by
    intro h
    have h0 := h.length_eq_zero
    omega
  have hadj1 : G.Adj u q.snd := q.adj_snd hnot_nil
  have hadj2 : G.Adj u q.penultimate := (q.adj_penultimate hnot_nil).symm
  have hsup1 : q.snd ∈ σ.support := by
    have h0len : 0 < q.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have hed0 : s(u, q.snd) ∈ q.edges := by
      have hg := q.getElem_edges h0len
      rw [SimpleGraph.Walk.getVert_zero, walk_getVert_one hnot_nil] at hg
      rw [← hg]
      exact List.getElem_mem h0len
    exact mem_support_of_mem_edges_sym2 σ ((σ.rotate_edges u hu).mem_iff.1 hed0)
      (Sym2.mem_mk_right _ _)
  have hsup2 : q.penultimate ∈ σ.support := by
    have hklen : q.length - 1 < q.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have hed_last : s(q.penultimate, u) ∈ q.edges := by
      have hg := q.getElem_edges hklen
      have hpen : q.getVert (q.length - 1) = q.penultimate := rfl
      have hend : q.getVert (q.length - 1 + 1) = u := by
        have : q.length - 1 + 1 = q.length := by omega
        rw [this]
        exact q.getVert_length
      rw [hpen, hend] at hg
      rw [← hg]
      exact List.getElem_mem hklen
    exact mem_support_of_mem_edges_sym2 σ ((σ.rotate_edges u hu).mem_iff.1 hed_last)
      (Sym2.mem_mk_left _ _)
  have hget2_ne : q.getVert 2 ≠ u := by
    intro heq
    have h := (hq.getVert_endpoint_iff (i := 2) (by omega)).1 heq
    omega
  have hget2_adj : G.Adj q.snd (q.getVert 2) := by
    rw [← walk_getVert_one hnot_nil]
    exact q.adj_getVert_succ (by omega)
  have hget_prev_ne : q.getVert (q.length - 2) ≠ u := by
    intro heq
    have h := (hq.getVert_endpoint_iff (i := q.length - 2) (by omega)).1 heq
    omega
  have hget_prev_adj : G.Adj q.penultimate (q.getVert (q.length - 2)) := by
    have hp : q.penultimate = q.getVert (q.length - 1) := rfl
    rw [hp]
    have hsub : q.length - 1 = (q.length - 2) + 1 := by omega
    rw [hsub]
    exact (q.adj_getVert_succ (i := q.length - 2) (by omega)).symm
  exact ⟨q.snd, q.penultimate, hne, hadj1, hadj2, hsup1, hsup2,
    ⟨q.getVert 2, hget2_ne, hget2_adj⟩, ⟨q.getVert (q.length - 2), hget_prev_ne, hget_prev_adj⟩⟩

lemma not_mem_support_of_unique_link {α : Type*} {G : SimpleGraph α}
    {u : α} {σ : G.Walk u u} (hσ : σ.IsCycle) (y : α)
    (huniq : ∀ y₁ y₂ : α, G.Adj y y₁ → G.Adj y y₂ →
      (∃ z₁ ≠ y, G.Adj y₁ z₁) → (∃ z₂ ≠ y, G.Adj y₂ z₂) → y₁ = y₂) :
    y ∉ σ.support := by
  intro hy
  obtain ⟨y₁, y₂, hne, hadj1, hadj2, _, _, hz1, hz2⟩ :=
    exists_two_cycle_neighbors_with_deg hσ hy
  exact hne (huniq y₁ y₂ hadj1 hadj2 hz1 hz2)

/-- Lifts a cycle in `G₂` to `G₁` whenever all support vertices satisfy `P` and `P`-restricted
edges of `G₂` belong to `G₁`. -/
lemma isCycle_of_subgraph {α : Type*} {G₁ G₂ : SimpleGraph α}
    (P : α → Prop) (hsub : ∀ a b, G₂.Adj a b → P a → P b → G₁.Adj a b)
    {u : α} {σ : G₂.Walk u u} (hσ : σ.IsCycle) (hw : ∀ x ∈ σ.support, P x) :
    HasCycleAt G₁ u := by
  have hwalk : ∀ {a b : α} (w : G₂.Walk a b), (∀ x ∈ w.support, P x) →
      ∃ w₀ : G₁.Walk a b, w₀.support = w.support ∧ w₀.edges = w.edges ∧ w₀.length = w.length := by
    intro a b w hwp
    induction w with
    | nil => exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x y z hadj q ih =>
        have hPx : P x := hwp x (SimpleGraph.Walk.start_mem_support _)
        have hqP : ∀ v ∈ q.support, P v := fun v hv =>
          hwp v (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
        have hPy : P y := hqP y q.start_mem_support
        obtain ⟨q₀, hsup, hed, hlen⟩ := ih hqP
        exact ⟨.cons (hsub x y hadj hPx hPy) q₀,
          by simp [SimpleGraph.Walk.support_cons, hsup],
          by simp [SimpleGraph.Walk.edges_cons, hed],
          by simp [hlen]⟩
  obtain ⟨σ₀, hsup, hed, hlen⟩ := hwalk σ hw
  refine ⟨σ₀, ?_⟩
  rw [SimpleGraph.Walk.isCycle_def] at hσ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, hed]
    exact hσ.1.edges_nodup
  · intro hnil
    have h0 : σ.length = 0 := by rw [← hlen, hnil]; rfl
    exact hσ.2.1 (SimpleGraph.Walk.length_eq_zero_iff.1 h0).eq_nil
  · rw [hsup]
    exact hσ.2.2

/-- Lifts a cycle in `incGraph H confs S'` to `incGraph H confs S` when every assignment and
conflict factor in its support lies inside `S`. -/
lemma incGraph_hasCycleAt_of_avoid
    (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {S S' : Finset Assign} {u : IncNode Res Assign}
    {σ : (incGraph H confs S').Walk u u} (hσ : σ.IsCycle)
    (hy : ∀ y : Assign, Sum.inl y ∈ σ.support → y ∈ S)
    (hC : ∀ C : Finset Assign, Sum.inr (Sum.inr C) ∈ σ.support → C ⊆ S) :
    HasCycleAt (incGraph H confs S) u := by
  let P : IncNode Res Assign → Prop
    | Sum.inl y => y ∈ S
    | Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr C) => C ⊆ S
  refine isCycle_of_subgraph P (fun a b hadj ha hb => ?_) hσ ?_
  · cases a with
    | inl y =>
        cases b with
        | inl _ => exact hadj
        | inr f =>
            refine ⟨ha, ?_⟩
            cases f with
            | inl r => exact hadj.2
            | inr C => exact ⟨hadj.2.1, hb, hadj.2.2.2⟩
    | inr f =>
        cases b with
        | inl y =>
            refine ⟨hb, ?_⟩
            cases f with
            | inl r => exact hadj.2
            | inr C => exact ⟨hadj.2.1, ha, hadj.2.2.2⟩
        | inr _ => exact hadj
  · intro v hv
    cases v with
    | inl y => exact hy y hv
    | inr f =>
        cases f with
        | inl _ => trivial
        | inr C => exact hC C hv

/-- A bipartite alternating chain `(f₁, z₁), (f₂, z₂), ...` starting from assignment `cur`. -/
def IsBipartiteChain (G : SimpleGraph (IncNode Res Assign)) :
    Assign → List (Factor Res Assign × Assign) → Prop
  | _, [] => True
  | cur, (f, z') :: rest =>
      G.Adj (Sum.inl cur) (Sum.inr f) ∧ G.Adj (Sum.inr f) (Sum.inl z') ∧
        IsBipartiteChain G z' rest

/-- Assignments added to `S` by one bipartite step `(f, z')`. -/
def stepAdd : Factor Res Assign × Assign → Finset Assign
  | (Sum.inl _, z') => {z'}
  | (Sum.inr C, _) => C

/-- Final assignment set after executing a list of bipartite steps starting from `S`. -/
def finalSet (S : Finset Assign) : List (Factor Res Assign × Assign) → Finset Assign
  | [] => S
  | st :: rest => finalSet (S ∪ stepAdd st) rest

omit [Fintype Res] [DecidableEq Res] [Fintype Assign] in
lemma subset_finalSet (steps : List (Factor Res Assign × Assign)) (S : Finset Assign) :
    S ⊆ finalSet S steps := by
  induction steps generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons st rest ih => exact Finset.subset_union_left.trans (ih (S ∪ stepAdd st))

omit [Fintype Res] [DecidableEq Res] [Fintype Assign] in
lemma stepAdd_subset_finalSet (steps : List (Factor Res Assign × Assign)) (S : Finset Assign) :
    ∀ {st}, st ∈ steps → stepAdd st ⊆ finalSet S steps := by
  induction steps generalizing S with
  | nil => intro st h; simp at h
  | cons st₀ rest ih =>
      intro st hst
      simp only [List.mem_cons] at hst
      rcases hst with rfl | hmem
      · exact Finset.subset_union_right.trans (subset_finalSet rest (S ∪ stepAdd st))
      · exact ih (S ∪ stepAdd st₀) hmem

omit [Fintype Res] [DecidableEq Res] [Fintype Assign] in
lemma finalSet_subset_of_steps (steps : List (Factor Res Assign × Assign))
    {S S₀ : Finset Assign} (hSS₀ : S ⊆ S₀) (hsteps : ∀ st ∈ steps, stepAdd st ⊆ S₀) :
    finalSet S steps ⊆ S₀ := by
  induction steps generalizing S with
  | nil => exact hSS₀
  | cons st rest ih =>
      refine ih (Finset.union_subset hSS₀ (hsteps st List.mem_cons_self))
        (fun st' hst' => hsteps st' (List.mem_cons_of_mem _ hst'))

omit [Fintype Res] [DecidableEq Res] [Fintype Assign] in
lemma card_finalSet_le {ℓ : ℕ}
    (steps : List (Factor Res Assign × Assign)) (S : Finset Assign)
    (hcard : ∀ st ∈ steps, (stepAdd st).card ≤ ℓ) :
    (finalSet S steps).card ≤ S.card + steps.length * ℓ := by
  induction steps generalizing S with
  | nil => simp [finalSet]
  | cons st rest ih =>
      have h1 : (S ∪ stepAdd st).card ≤ S.card + ℓ :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hcard st List.mem_cons_self) _)
      have h2 := ih (S ∪ stepAdd st) (fun st' hst' => hcard st' (List.mem_cons_of_mem _ hst'))
      simp only [finalSet, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
      omega

/-- Extract `stepAdd` membership and incidence from `IsBipartiteChain` on `incGraph`. -/
lemma mem_snd_of_mem_steps (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {S₀ : Finset Assign} :
    ∀ {cur : Assign} (steps : List (Factor Res Assign × Assign)),
      IsBipartiteChain (incGraph H confs S₀) cur steps →
      ∀ {st : Factor Res Assign × Assign}, st ∈ steps →
        st.2 ∈ S₀ ∧ IncMeets H confs S₀ st.2 st.1 ∧ stepAdd st ⊆ S₀ ∧
        (∀ C : Finset Assign, st.1 = Sum.inr C → C ∈ confs ∧ C ⊆ S₀ ∧ st.2 ∈ C)
  | _, [], _, _, h => by simp at h
  | cur, (f, z') :: rest, ⟨hadj1, hadj2, hrest⟩, st, hst => by
      simp only [List.mem_cons] at hst
      rcases hst with rfl | hmem
      · refine ⟨hadj2.1, hadj2, ?_, fun C hC => ?_⟩
        · cases f with
          | inl _ => exact Finset.singleton_subset_iff.2 hadj2.1
          | inr C => exact hadj2.2.2.1
        · subst hC
          exact hadj2.2
      · exact mem_snd_of_mem_steps H confs rest hrest hmem

/-- Decompose any walk between two assignment nodes in `incGraph` into a bipartite chain. -/
lemma bipartite_walk_decompose {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {S₀ : Finset Assign} :
    ∀ {a b : Assign} (w : (incGraph H confs S₀).Walk (Sum.inl a) (Sum.inl b)),
      ∃ steps : List (Factor Res Assign × Assign),
        2 * steps.length = w.length ∧
        IsBipartiteChain (incGraph H confs S₀) a steps ∧
        (∀ y : Assign, Sum.inl y ∈ w.support → y = a ∨ ∃ st ∈ steps, st.2 = y) ∧
        (∀ f : Factor Res Assign, Sum.inr f ∈ w.support → ∃ st ∈ steps, st.1 = f)
  | a, _, .nil =>
      ⟨[], by simp, trivial,
        fun y hy => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hy
          exact Or.inl hy,
        fun f hf => by simp at hf⟩
  | a, _, .cons (v := Sum.inl _) hadj1 _ => False.elim hadj1
  | a, _, .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) hadj2 _) => False.elim hadj2
  | a, _, .cons (v := Sum.inr f) hadj1 (.cons (v := Sum.inl z) hadj2 w'') => by
      obtain ⟨rest, hlen, hchain, hy_sup, hf_sup⟩ := bipartite_walk_decompose w''
      refine ⟨(f, z) :: rest, ?_, ⟨hadj1, hadj2, hchain⟩, ?_, ?_⟩
      · simp [SimpleGraph.Walk.length_cons] at hlen ⊢
        omega
      · intro y hy
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with hy1 | hy2 | hy3
        · exact Or.inl (Sum.inl.inj hy1)
        · cases hy2
        · rcases hy_sup y hy3 with rfl | ⟨st, hst, rfl⟩
          · exact Or.inr ⟨(f, y), List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨st, List.mem_cons_of_mem _ hst, rfl⟩
      · intro f' hf'
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hf'
        rcases hf' with h1 | h2 | h3
        · cases h1
        · exact ⟨(f, z), List.mem_cons_self, (Sum.inr.inj h2).symm⟩
        · rcases hf_sup f' h3 with ⟨st, hst, rfl⟩
          exact ⟨st, List.mem_cons_of_mem _ hst, rfl⟩
termination_by _ _ w => w.length
decreasing_by
  simp [SimpleGraph.Walk.length_cons]

/-- Decompose a cycle starting at conflict factor `Sum.inr (Sum.inr h₀)` into a bipartite chain
starting at `x₀ ∈ h₀` whose first step is `(Sum.inr h₀, z₁)`. -/
lemma bipartite_factor_cycle_decompose
    {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)} {S₀ : Finset Assign}
    {x₀ : Assign} {h₀ : Finset Assign}
    (hx₀S₀ : x₀ ∈ S₀) (hh₀ : h₀ ∈ confs) (hh₀S₀ : h₀ ⊆ S₀) (hx₀h₀ : x₀ ∈ h₀)
    {σ : (incGraph H confs S₀).Walk (Sum.inr (Sum.inr h₀)) (Sum.inr (Sum.inr h₀))}
    (hσ : σ.IsCycle) :
    ∃ (z₁ : Assign) (rest : List (Factor Res Assign × Assign)),
      z₁ ∈ h₀ ∧
      2 * (rest.length + 1) = σ.length ∧
      IsBipartiteChain (incGraph H confs S₀) x₀ ((Sum.inr h₀, z₁) :: rest) ∧
      (∀ y : Assign, Sum.inl y ∈ σ.support → y = z₁ ∨ ∃ st ∈ rest, st.2 = y) ∧
      (∀ C : Finset Assign, Sum.inr (Sum.inr C) ∈ σ.support →
        C = h₀ ∨ ∃ st ∈ rest, st.1 = Sum.inr C) := by
  cases σ with
  | nil =>
      have h3 := hσ.three_le_length
      simp at h3
  | @cons _ u _ hadj0 q =>
      cases u with
      | inr _ => exact False.elim hadj0
      | inl z₁ =>
          have hz₁h₀ : z₁ ∈ h₀ := hadj0.2.2.2
          cases hqrev : q.reverse with
          | @cons _ w _ hadjLast qmid_rev =>
              cases w with
              | inr _ => exact False.elim hadjLast
              | inl zm =>
                  let qmid := qmid_rev.reverse
                  obtain ⟨rest, hlen_rest, hchain_rest, hy_mid, hf_mid⟩ :=
                    bipartite_walk_decompose qmid
                  have hq_len : q.length = qmid.length + 1 := by
                    have h1 := congrArg SimpleGraph.Walk.length hqrev
                    simp [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons, qmid] at h1 ⊢
                    exact h1
                  have hlen_tot : 2 * (rest.length + 1) =
                      (SimpleGraph.Walk.cons hadj0 q).length := by
                    simp [SimpleGraph.Walk.length_cons, hq_len]
                    omega
                  have hadj_x0 : (incGraph H confs S₀).Adj (Sum.inl x₀) (Sum.inr (Sum.inr h₀)) :=
                    ⟨hx₀S₀, hh₀, hh₀S₀, hx₀h₀⟩
                  have hq_sup_eq : q.support = (Sum.inr (Sum.inr h₀) :: qmid_rev.support).reverse := by
                    have h1 := congrArg SimpleGraph.Walk.support hqrev
                    rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons] at h1
                    have h2 := congrArg List.reverse h1
                    simpa using h2
                  have hmid_sup : ∀ v : IncNode Res Assign,
                      v ∈ q.support → v = Sum.inr (Sum.inr h₀) ∨ v ∈ qmid.support := by
                    intro v hv
                    rw [hq_sup_eq, List.mem_reverse, List.mem_cons] at hv
                    rcases hv with rfl | hv'
                    · exact Or.inl rfl
                    · exact Or.inr (by simpa [qmid, SimpleGraph.Walk.support_reverse] using hv')
                  refine ⟨z₁, rest, hz₁h₀, hlen_tot, ⟨hadj_x0, hadj0, hchain_rest⟩, ?_, ?_⟩
                  · intro y hy
                    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
                    rcases hy with h1 | h2
                    · cases h1
                    · rcases hmid_sup (Sum.inl y) h2 with h1 | hyq
                      · cases h1
                      · exact hy_mid y hyq
                  · intro C hC
                    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hC
                    rcases hC with h1 | h2
                    · exact Or.inl (Sum.inr.inj (Sum.inr.inj h1))
                    · rcases hmid_sup (Sum.inr (Sum.inr C)) h2 with h1 | hCq
                      · exact Or.inl (Sum.inr.inj (Sum.inr.inj h1))
                      · exact Or.inr (hf_mid (Sum.inr C) hCq)

end CycleHelpersAndBipartiteDecomp

section Case1DeletionInvariant

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- The deletion graph `I(S) \ {x₀}` obtained by deleting `Sum.inl x₀` (leaving factor nodes). -/
def delGraph (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (x₀ : Assign) : SimpleGraph (IncNode Res Assign) where
  Adj u v := (incGraph H confs S).Adj u v ∧ u ≠ Sum.inl x₀ ∧ v ≠ Sum.inl x₀
  symm := ⟨fun _ _ ⟨hadj, hu, hv⟩ => ⟨hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun u ⟨hadj, _, _⟩ => (incGraph H confs S).loopless.irrefl u hadj⟩

/-- Case 1 deletion-graph invariant on `S` containing `x₀`:
1. `x₀` has no partner in `S`;
2. distinct factor neighbors of `x₀` in `I(S)` lie in distinct components of `I(S) \ {x₀}`. -/
def DelInv (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (x₀ : Assign) (S : Finset Assign) : Prop :=
  (∀ w ∈ S, ¬ arePartners H hp D x₀ w) ∧
  (∀ h₁ h₂ : Factor Res Assign, h₁ ≠ h₂ →
    IncMeets H (augConflicts H hp D) S x₀ h₁ →
    IncMeets H (augConflicts H hp D) S x₀ h₂ →
    ¬ (delGraph H (augConflicts H hp D) S x₀).Reachable (Sum.inr h₁) (Sum.inr h₂))

/-- `DelInv` excludes any simple cycle through `Sum.inl x₀`. -/
lemma not_hasCycleAt_of_delInv {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {x₀ : Assign} {S : Finset Assign} (hinv : DelInv H hp D x₀ S) :
    ¬ HasCycleAt (incGraph H (augConflicts H hp D) S) (Sum.inl x₀) := by
  rintro ⟨σ, hσ⟩
  let confs := augConflicts H hp D
  have hlen : 3 ≤ σ.length := hσ.three_le_length
  have hnot_nil : ¬ σ.Nil := by
    intro h
    have h0 := h.length_eq_zero
    omega
  cases σ with
  | nil => simp at hlen
  | @cons _ u _ hadj1 q =>
      cases u with
      | inl _ => exact False.elim hadj1
      | inr h₁ =>
          cases hqrev : q.reverse with
          | @cons _ v _ hadj2 qmid_rev =>
              cases v with
              | inl _ => exact False.elim hadj2
              | inr h₂ =>
                  let qmid := qmid_rev.reverse
                  have hne_h : h₁ ≠ h₂ := by
                    intro heq
                    subst heq
                    have hed_nodup := hσ.edges_nodup
                    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hed_nodup
                    have hmem_rev : s(Sum.inl x₀, Sum.inr h₁) ∈ q.reverse.edges := by
                      rw [hqrev]
                      exact List.mem_cons_self
                    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
                    exact hed_nodup.1 hmem_rev
                  have hqmid_avoid : Sum.inl x₀ ∉ qmid.support := by
                    have hnodup : q.support.Nodup := by
                      simpa [SimpleGraph.Walk.support_cons] using hσ.support_nodup
                    have hrev_nodup : q.reverse.support.Nodup := by
                      rw [SimpleGraph.Walk.support_reverse]
                      exact List.nodup_reverse.2 hnodup
                    rw [hqrev, SimpleGraph.Walk.support_cons, List.nodup_cons] at hrev_nodup
                    intro hmem
                    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
                    exact hrev_nodup.1 hmem
                  have hlift : ∀ {a b : IncNode Res Assign}
                      (w : (incGraph H confs S).Walk a b),
                      Sum.inl x₀ ∉ w.support →
                      (delGraph H confs S x₀).Reachable a b := by
                    intro a b w
                    induction w with
                    | nil => intro _; exact SimpleGraph.Reachable.refl _
                    | @cons p₁ p₂ p₃ hadj rest ih =>
                        intro hnot
                        have hp1 : p₁ ≠ Sum.inl x₀ := fun h =>
                          hnot (h ▸ SimpleGraph.Walk.start_mem_support _)
                        have hp2 : p₂ ≠ Sum.inl x₀ := fun h =>
                          hnot (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
                        have hrest : Sum.inl x₀ ∉ rest.support := fun h =>
                          hnot (List.mem_cons_of_mem _ h)
                        have hadj' : (delGraph H confs S x₀).Adj p₁ p₂ := ⟨hadj, hp1, hp2⟩
                        exact hadj'.reachable.trans (ih hrest)
                  have hreach : (delGraph H confs S x₀).Reachable (Sum.inr h₁) (Sum.inr h₂) :=
                    hlift qmid hqmid_avoid
                  exact hinv.2 h₁ h₂ hne_h hadj1 hadj2 hreach

/-- Helper: a walk-projection lemma for `Reachable`. -/
private lemma reachable_map_of_adj {α : Type*} {G₁ G₂ : SimpleGraph α}
    (proj : α → α) (hproj : ∀ a b, G₂.Adj a b → G₁.Reachable (proj a) (proj b))
    {u v : α} (h : G₂.Reachable u v) :
    G₁.Reachable (proj u) (proj v) := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hproj _ _ hadj).trans ih

/-- Transition 0 (Case 1): a fresh root step `insert x₀ U` establishes `DelInv`. -/
lemma delInv_of_fresh_root {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {U : Finset Assign} {v₀ : Res} {x₀ : Assign}
    (hx₀U : x₀ ∉ U) (hfresh : IsFreshResStep H (augConflicts H hp D) U v₀ x₀) :
    DelInv H hp D x₀ (insert x₀ U) := by
  let confs := augConflicts H hp D
  refine ⟨?_, ?_⟩
  · intro w hw hpart
    rcases Finset.mem_insert.1 hw with rfl | hwU
    · exact hpart.1 rfl
    · have hpair : ({x₀, w} : Finset Assign) ∈ confs :=
        Finset.mem_union_right _ ((pair_mem_partnerPairs_iff H hp D).2 hpart)
      have hsub : ({x₀, w} : Finset Assign) ⊆ insert x₀ U := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hwU
      exact hfresh.2 _ hpair hsub (Finset.mem_insert_self _ _)
  · intro h₁ h₂ hne hm₁ hm₂ hreach
    have hno_conf : ∀ C : Finset Assign, ¬ IncMeets H confs (insert x₀ U) x₀ (Sum.inr C) := by
      intro C hmC
      exact hfresh.2 C hmC.2.1 hmC.2.2.1 hmC.2.2.2
    cases h₁ with
    | inr C => exact hno_conf C hm₁
    | inl u₁ =>
        cases h₂ with
        | inr C => exact hno_conf C hm₂
        | inl u₂ =>
            have hu_ne : u₁ ≠ u₂ := fun h => hne (congrArg Sum.inl h)
            have hisol : ∀ u ∈ H.res x₀, u ≠ v₀ →
                ∀ w, ¬ (delGraph H confs (insert x₀ U) x₀).Adj (Sum.inr (Sum.inl u)) w := by
              intro u hux₀ huv₀ w hadj
              cases w with
              | inr _ => exact hadj.1
              | inl y =>
                  have hy_ne : y ≠ x₀ := fun h => hadj.2.2 (congrArg Sum.inl h)
                  have hyU : y ∈ U := (Finset.mem_insert.1 hadj.1.1).resolve_left hy_ne
                  have hu_used : u ∈ usedRes H U := (mem_usedRes_iff H).2 ⟨y, hyU, hadj.1.2⟩
                  exact huv₀ (hfresh.1 u hux₀ hu_used)
            have hstep_from_isol : ∀ u ∈ H.res x₀, u ≠ v₀ →
                ∀ a, (delGraph H confs (insert x₀ U) x₀).Reachable (Sum.inr (Sum.inl u)) a →
                a = Sum.inr (Sum.inl u) := by
              intro u hux₀ huv₀ a ⟨w⟩
              cases w with
              | nil => rfl
              | cons hadj _ => exact False.elim (hisol u hux₀ huv₀ _ hadj)
            by_cases hu1 : u₁ = v₀
            · have hu2 : u₂ ≠ v₀ := fun h => hu_ne (hu1.trans h.symm)
              have heq := hstep_from_isol u₂ hm₂.2 hu2 _ hreach.symm
              exact hne (Sum.inr.inj heq)
            · have heq := hstep_from_isol u₁ hm₁.2 hu1 _ hreach
              exact hne (Sum.inr.inj heq).symm

/-- Transition 1 (Case 1): a fresh resource step preserves `DelInv`. -/
lemma delInv_of_fresh_resStep {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {x₀ : Assign} {S : Finset Assign} {v : Res} {z : Assign}
    (hx₀S : x₀ ∈ S) (hzS : z ∉ S)
    (hfresh : IsFreshResStep H (augConflicts H hp D) S v z)
    (hinv : DelInv H hp D x₀ S) :
    DelInv H hp D x₀ (insert z S) := by
  classical
  let confs := augConflicts H hp D
  refine ⟨?_, ?_⟩
  · intro w hw hpart
    rcases Finset.mem_insert.1 hw with rfl | hwS
    · have hpair : ({x₀, w} : Finset Assign) ∈ confs :=
        Finset.mem_union_right _ ((pair_mem_partnerPairs_iff H hp D).2 hpart)
      have hsub : ({x₀, w} : Finset Assign) ⊆ insert w S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_insert_of_mem hx₀S
        · exact Finset.mem_insert_self _ _
      exact hfresh.2 _ hpair hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · exact hinv.1 w hwS hpart
  · intro h₁ h₂ hne hm₁ hm₂ hreach
    have hm_old : ∀ h, IncMeets H confs (insert z S) x₀ h → IncMeets H confs S x₀ h := by
      intro h hm
      refine ⟨hx₀S, ?_⟩
      cases h with
      | inl u => exact hm.2
      | inr C =>
          have hzC : z ∉ C := hfresh.2 C hm.2.1 hm.2.2.1
          refine ⟨hm.2.1, ?_, hm.2.2.2⟩
          intro y hyC
          have hy_ne : y ≠ z := fun heq => hzC (heq ▸ hyC)
          exact (Finset.mem_insert.1 (hm.2.2.1 hyC)).resolve_left hy_ne
    let IsOld : IncNode Res Assign → Prop
      | Sum.inl y => y ∈ S
      | Sum.inr (Sum.inl u) => ¬ (u ∈ H.res z ∧ u ≠ v)
      | Sum.inr (Sum.inr C) => C ⊆ S
    let proj : IncNode Res Assign → IncNode Res Assign := fun u =>
      if IsOld u then u else Sum.inr (Sum.inl v)
    have hproj_adj : ∀ a b, (delGraph H confs (insert z S) x₀).Adj a b →
        (delGraph H confs S x₀).Reachable (proj a) (proj b) := by
      have hcross : ∀ a b, IsOld a → ¬ IsOld b →
          (delGraph H confs (insert z S) x₀).Adj a b → a = Sum.inr (Sum.inl v) := by
        intro a b ha hb hadj
        cases a with
        | inl y =>
            cases b with
            | inl _ => exact False.elim hadj.1
            | inr f =>
                cases f with
                | inl u =>
                    exfalso
                    have hu_used : u ∈ usedRes H S := (mem_usedRes_iff H).2 ⟨y, ha, hadj.1.2⟩
                    have hnot : u ∈ H.res z ∧ u ≠ v := by simpa [IsOld] using hb
                    exact hnot.2 (hfresh.1 u hnot.1 hu_used)
                | inr C =>
                    exfalso
                    have hzC : z ∉ C := hfresh.2 C hadj.1.2.1 hadj.1.2.2.1
                    have hCS : C ⊆ S := fun w hwC =>
                      (Finset.mem_insert.1 (hadj.1.2.2.1 hwC)).resolve_left
                        (fun heq => hzC (heq ▸ hwC))
                    exact hb hCS
        | inr f =>
            cases b with
            | inr _ => exact False.elim hadj.1
            | inl y =>
                have hyz : y = z := (Finset.mem_insert.1 hadj.1.1).resolve_right hb
                subst hyz
                cases f with
                | inl u =>
                    have huv : u = v := by
                      by_contra hne'
                      exact ha ⟨hadj.1.2, hne'⟩
                    rw [huv]
                | inr C =>
                    exact False.elim (hzS (ha hadj.1.2.2.2))
      intro a b hadj
      by_cases ha : IsOld a <;> by_cases hb : IsOld b
      · simp only [proj, ha, hb, ↓reduceIte]
        refine SimpleGraph.Adj.reachable ⟨?_, hadj.2.1, hadj.2.2⟩
        cases a with
        | inl y =>
            cases b with
            | inl _ => exact hadj.1
            | inr f =>
                refine ⟨ha, ?_⟩
                cases f with
                | inl u => exact hadj.1.2
                | inr C => exact ⟨hadj.1.2.1, hb, hadj.1.2.2.2⟩
        | inr f =>
            cases b with
            | inl y =>
                refine ⟨hb, ?_⟩
                cases f with
                | inl u => exact hadj.1.2
                | inr C => exact ⟨hadj.1.2.1, ha, hadj.1.2.2.2⟩
            | inr _ => exact hadj.1
      · have ha_eq : a = Sum.inr (Sum.inl v) := hcross a b ha hb hadj
        simp only [proj, ha, hb, ↓reduceIte]
        rw [ha_eq]
      · have hb_eq : b = Sum.inr (Sum.inl v) := hcross b a hb ha hadj.symm
        simp only [proj, ha, hb, ↓reduceIte]
        rw [hb_eq]
      · simp only [proj, ha, hb, ↓reduceIte]
        exact SimpleGraph.Reachable.refl _
    have hm_isOld : ∀ h, IncMeets H confs S x₀ h → IsOld (Sum.inr h) := by
      intro h hm
      cases h with
      | inl u =>
          intro ⟨huz, huv⟩
          exact huv (hfresh.1 u huz ((mem_usedRes_iff H).2 ⟨x₀, hx₀S, hm.2⟩))
      | inr C => exact hm.2.2.1
    have h1_old := hm_old h₁ hm₁
    have h2_old := hm_old h₂ hm₂
    have hmapped := reachable_map_of_adj proj hproj_adj hreach
    simp only [proj, hm_isOld h₁ h1_old, hm_isOld h₂ h2_old, ↓reduceIte] at hmapped
    exact hinv.2 h₁ h₂ hne h1_old h2_old hmapped

/-- Transition 2 (Case 1): a fresh conflict step `S ∪ C` anchored at `cur ∈ S` preserves `DelInv`. -/
lemma delInv_of_fresh_confStep {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {x₀ cur : Assign} {S C : Finset Assign}
    (hx₀S : x₀ ∈ S) (hcurS : cur ∈ S)
    (hfresh : IsFreshConfStepCase1 H hp D S cur C)
    (hinv : DelInv H hp D x₀ S) :
    DelInv H hp D x₀ (S ∪ C) := by
  classical
  let confs := augConflicts H hp D
  let Z := C.erase cur
  rcases hfresh with ⟨hCorig, hCint, hdisj, hnopart, hcross⟩
  have hZ_sub : Z ⊆ C := Finset.erase_subset _ _
  have hSC_eq : S ∪ C = S ∪ Z := by
    ext y
    simp only [Finset.mem_union, Z, Finset.mem_erase]
    constructor
    · rintro (hyS | hyC)
      · exact Or.inl hyS
      · by_cases hyc : y = cur
        · exact Or.inl (hyc ▸ hcurS)
        · exact Or.inr ⟨hyc, hyC⟩
    · rintro (hyS | ⟨_, hyC⟩)
      · exact Or.inl hyS
      · exact Or.inr hyC
  have hZ_notS : ∀ z ∈ Z, z ∉ S := by
    intro z hz hzS
    have hmem : z ∈ C ∩ S := Finset.mem_inter.2 ⟨hZ_sub hz, hzS⟩
    rw [hCint, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.1 hz).1 hmem
  refine ⟨?_, ?_⟩
  · intro w hw hpart
    rw [hSC_eq, Finset.mem_union] at hw
    rcases hw with hwS | hwZ
    · exact hinv.1 w hwS hpart
    · exact hnopart w hwZ x₀ hx₀S (arePartners_symm hpart)
  · let IsOld : IncNode Res Assign → Prop
      | Sum.inl y => y ∈ S
      | Sum.inr (Sum.inl u) => ∀ z ∈ Z, u ∉ H.res z
      | Sum.inr (Sum.inr C') => C' ⊆ S
    have hold_edge : ∀ a b, IsOld a → IsOld b →
        (delGraph H confs (S ∪ C) x₀).Adj a b → (delGraph H confs S x₀).Adj a b := by
      intro a b ha hb hadj
      refine ⟨?_, hadj.2.1, hadj.2.2⟩
      cases a with
      | inl y =>
          cases b with
          | inl _ => exact hadj.1
          | inr f =>
              refine ⟨ha, ?_⟩
              cases f with
              | inl u => exact hadj.1.2
              | inr C' => exact ⟨hadj.1.2.1, hb, hadj.1.2.2.2⟩
      | inr f =>
          cases b with
          | inl y =>
              refine ⟨hb, ?_⟩
              cases f with
              | inl u => exact hadj.1.2
              | inr C' => exact ⟨hadj.1.2.1, ha, hadj.1.2.2.2⟩
          | inr _ => exact hadj.1
    have hboundary : ∀ a b, IsOld a → ¬ IsOld b →
        (incGraph H confs (S ∪ C)).Adj a b →
        ∃ y ∈ S, a = Sum.inl y ∧ (y = cur ∨ arePartners H hp D cur y) := by
      intro a b ha hb hadj
      cases a with
      | inl y =>
          cases b with
          | inl _ => exact False.elim hadj
          | inr f =>
              cases f with
              | inl u =>
                  exfalso
                  have hu_used : u ∈ usedRes H S := (mem_usedRes_iff H).2 ⟨y, ha, hadj.2⟩
                  have ⟨z, hzZ, huz⟩ : ∃ z ∈ Z, u ∈ H.res z := by
                    simpa [IsOld] using hb
                  exact Finset.disjoint_left.1 (hdisj z hzZ) huz hu_used
              | inr C' =>
                  have hSne : (C' ∩ S).Nonempty := ⟨y, Finset.mem_inter.2 ⟨hadj.2.2.2, ha⟩⟩
                  have hZne : (C' ∩ Z).Nonempty := by
                    obtain ⟨z, hzC', hzS⟩ := Finset.not_subset.1 hb
                    have hzZ : z ∈ Z := (Finset.mem_union.1 (hSC_eq ▸ hadj.2.2.1 hzC')).resolve_left hzS
                    exact ⟨z, Finset.mem_inter.2 ⟨hzC', hzZ⟩⟩
                  rcases hcross C' hadj.2.1 hadj.2.2.1 hSne hZne with rfl | ⟨w, hwS, _, hpart, rfl⟩
                  · have hy_cur : y = cur := by
                      have hmem : y ∈ C' ∩ S := Finset.mem_inter.2 ⟨hadj.2.2.2, ha⟩
                      rwa [hCint, Finset.mem_singleton] at hmem
                    exact ⟨y, ha, rfl, Or.inl hy_cur⟩
                  · have hy_w : y = w := by
                      rcases Finset.mem_insert.1 hadj.2.2.2 with rfl | hyZ
                      · rfl
                      · exact False.elim (hZ_notS y hyZ ha)
                    exact ⟨y, ha, rfl, Or.inr (hy_w ▸ hpart)⟩
      | inr f =>
          cases b with
          | inr _ => exact False.elim hadj
          | inl y =>
              exfalso
              have hyZ : y ∈ Z := (Finset.mem_union.1 (hSC_eq ▸ hadj.1)).resolve_left hb
              cases f with
              | inl u => exact ha y hyZ hadj.2
              | inr C' => exact hZ_notS y hyZ (ha hadj.2.2.2)
    have hOld_of_meets_S : ∀ h, IncMeets H confs S x₀ h → IsOld (Sum.inr h) := by
      intro h hm
      cases h with
      | inl u =>
          intro z hzZ huz
          exact Finset.disjoint_left.1 (hdisj z hzZ) huz ((mem_usedRes_iff H).2 ⟨x₀, hx₀S, hm.2⟩)
      | inr C' => exact hm.2.2.1
    by_cases hcur_eq : cur = x₀
    · -- Subcase A: `cur = x₀`. In `delGraph (S ∪ C) x₀`, ZERO edges cross between Old and New.
      subst hcur_eq
      have hno_cross_del : ∀ a b, IsOld a → ¬ IsOld b →
          ¬ (delGraph H confs (S ∪ C) cur).Adj a b := by
        intro a b ha hb hadj
        obtain ⟨y, hyS, ha_eq, hy_case⟩ := hboundary a b ha hb hadj.1
        rcases hy_case with rfl | hpart
        · exact hadj.2.1 ha_eq
        · exact hinv.1 y hyS hpart
      have hreach_stay_old : ∀ {u v : IncNode Res Assign},
          (delGraph H confs (S ∪ C) cur).Reachable u v →
          IsOld u → IsOld v ∧ (delGraph H confs S cur).Reachable u v := by
        intro u v ⟨w⟩ hu
        induction w with
        | nil => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
        | @cons a b c hadj rest ih =>
            have hb : IsOld b := by
              by_contra hnb
              exact hno_cross_del a b hu hnb hadj
            obtain ⟨hc, hrest⟩ := ih hb
            exact ⟨hc, (SimpleGraph.Adj.reachable (hold_edge a b hu hb hadj)).trans hrest⟩
      have hx0_nbr : ∀ h, IncMeets H confs (S ∪ C) cur h →
          IncMeets H confs S cur h ∨ h = Sum.inr C := by
        intro h hm
        cases h with
        | inl u => exact Or.inl ⟨hx₀S, hm.2⟩
        | inr C' =>
            by_cases hsub : C' ⊆ S
            · exact Or.inl ⟨hx₀S, hm.2.1, hsub, hm.2.2.2⟩
            · right
              have hSne : (C' ∩ S).Nonempty := ⟨cur, Finset.mem_inter.2 ⟨hm.2.2.2, hx₀S⟩⟩
              have hZne : (C' ∩ Z).Nonempty := by
                obtain ⟨z, hzC', hzS⟩ := Finset.not_subset.1 hsub
                have hzZ : z ∈ Z := (Finset.mem_union.1 (hSC_eq ▸ hm.2.2.1 hzC')).resolve_left hzS
                exact ⟨z, Finset.mem_inter.2 ⟨hzC', hzZ⟩⟩
              rcases hcross C' hm.2.1 hm.2.2.1 hSne hZne with rfl | ⟨w, hwS, _, hpart, _⟩
              · rfl
              · exact False.elim (hinv.1 w hwS hpart)
      intro h₁ h₂ hne hm₁ hm₂ hreach
      by_cases hCS : C ⊆ S
      · -- Degenerate guard: if `C ⊆ S`, then `S ∪ C = S`.
        have hEq : S ∪ C = S := Finset.union_eq_left.2 hCS
        rw [hEq] at hm₁ hm₂ hreach
        exact hinv.2 h₁ h₂ hne hm₁ hm₂ hreach
      · have hC_not_old : ¬ IsOld (Sum.inr (Sum.inr C)) := hCS
        rcases hx0_nbr h₁ hm₁ with h1S | rfl
        · rcases hx0_nbr h₂ hm₂ with h2S | rfl
          · exact hinv.2 h₁ h₂ hne h1S h2S (hreach_stay_old hreach (hOld_of_meets_S h₁ h1S)).2
          · exact hC_not_old (hreach_stay_old hreach (hOld_of_meets_S h₁ h1S)).1
        · rcases hx0_nbr h₂ hm₂ with h2S | h2C
          · exact hC_not_old (hreach_stay_old hreach.symm (hOld_of_meets_S h₂ h2S)).1
          · exact hne h2C.symm
    · -- Subcase B: `cur ≠ x₀`. Project all New vertices onto `Sum.inl cur`.
      let proj : IncNode Res Assign → IncNode Res Assign := fun u =>
        if IsOld u then u else Sum.inl cur
      have hpart_reach : ∀ y ∈ S, arePartners H hp D cur y →
          (delGraph H confs S x₀).Reachable (Sum.inl y) (Sum.inl cur) := by
        intro y hyS hpart
        have hy_ne : y ≠ x₀ := fun h => hinv.1 cur hcurS (h ▸ arePartners_symm hpart)
        have hpair : ({cur, y} : Finset Assign) ∈ confs :=
          Finset.mem_union_right _ ((pair_mem_partnerPairs_iff H hp D).2 hpart)
        have hsub : ({cur, y} : Finset Assign) ⊆ S := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hcurS
          · exact hyS
        have hadj1 : (delGraph H confs S x₀).Adj (Sum.inl y) (Sum.inr (Sum.inr {cur, y})) :=
          ⟨⟨hyS, hpair, hsub, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩,
            fun h => hy_ne (Sum.inl.inj h), by simp⟩
        have hadj2 : (delGraph H confs S x₀).Adj (Sum.inr (Sum.inr {cur, y})) (Sum.inl cur) :=
          ⟨⟨hcurS, hpair, hsub, Finset.mem_insert_self cur {y}⟩,
            by simp, fun h => hcur_eq (Sum.inl.inj h)⟩
        exact (SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2)
      have hproj_adj : ∀ a b, (delGraph H confs (S ∪ C) x₀).Adj a b →
          (delGraph H confs S x₀).Reachable (proj a) (proj b) := by
        intro a b hadj
        by_cases ha : IsOld a <;> by_cases hb : IsOld b
        · simp only [proj, ha, hb, ↓reduceIte]
          exact SimpleGraph.Adj.reachable (hold_edge a b ha hb hadj)
        · simp only [proj, ha, hb, ↓reduceIte]
          obtain ⟨y, hyS, rfl, hy_case⟩ := hboundary a b ha hb hadj.1
          rcases hy_case with rfl | hpart
          · exact SimpleGraph.Reachable.refl _
          · exact hpart_reach y hyS hpart
        · simp only [proj, ha, hb, ↓reduceIte]
          obtain ⟨y, hyS, rfl, hy_case⟩ := hboundary b a hb ha hadj.1.symm
          rcases hy_case with rfl | hpart
          · exact SimpleGraph.Reachable.refl _
          · exact (hpart_reach y hyS hpart).symm
        · simp only [proj, ha, hb, ↓reduceIte]
          exact SimpleGraph.Reachable.refl _
      have hm_old : ∀ h, IncMeets H confs (S ∪ C) x₀ h → IncMeets H confs S x₀ h := by
        intro h hm
        by_cases hOld : IsOld (Sum.inr h)
        · refine ⟨hx₀S, ?_⟩
          cases h with
          | inl u => exact hm.2
          | inr C' => exact ⟨hm.2.1, hOld, hm.2.2.2⟩
        · exfalso
          obtain ⟨y, hyS, hy_eq, hy_case⟩ :=
            hboundary (Sum.inl x₀) (Sum.inr h) hx₀S hOld hm
          have hyx : y = x₀ := Sum.inl.inj hy_eq.symm
          subst hyx
          rcases hy_case with hEq | hpart
          · exact hcur_eq hEq.symm
          · exact hinv.1 cur hcurS (arePartners_symm hpart)
      intro h₁ h₂ hne hm₁ hm₂ hreach
      have h1S := hm_old h₁ hm₁
      have h2S := hm_old h₂ hm₂
      have hmapped := reachable_map_of_adj proj hproj_adj hreach
      simp only [proj, hOld_of_meets_S h₁ h1S, hOld_of_meets_S h₂ h2S, ↓reduceIte] at hmapped
      exact hinv.2 h₁ h₂ hne h1S h2S hmapped

end Case1DeletionInvariant

section Case2TreeInvariant

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Predicate asserting that `target` is already an old node of `S`. -/
def IsOldTarget (H : MatchingHostSpec Res Assign) (S : Finset Assign) :
    IncNode Res Assign → Prop
  | Sum.inl y => y ∈ S
  | Sum.inr (Sum.inl v) => v ∈ usedRes H S
  | Sum.inr (Sum.inr C) => C ⊆ S

lemma isOldTarget_mono (H : MatchingHostSpec Res Assign) {S₁ S₂ : Finset Assign}
    (h : S₁ ⊆ S₂) {target : IncNode Res Assign} (ht : IsOldTarget H S₁ target) :
    IsOldTarget H S₂ target := by
  cases target with
  | inl y => exact h ht
  | inr f =>
      cases f with
      | inl v =>
          rcases (mem_usedRes_iff H).1 ht with ⟨x, hx, hvx⟩
          exact (mem_usedRes_iff H).2 ⟨x, h hx, hvx⟩
      | inr C => exact ht.trans h

/-- A fresh resource step `insert z S` creates no cycles through `Sum.inl z` or any old `target`. -/
lemma fresh_resStep_cycle_avoid_case2 {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {S : Finset Assign} {v : Res} {z : Assign}
    (hzS : z ∉ S) (hfresh : IsFreshResStep H confs S v z)
    {u : IncNode Res Assign} {σ : (incGraph H confs (insert z S)).Walk u u} (hσ : σ.IsCycle) :
    Sum.inl z ∉ σ.support ∧
      (∀ y : Assign, Sum.inl y ∈ σ.support → y ∈ S) ∧
      (∀ C : Finset Assign, Sum.inr (Sum.inr C) ∈ σ.support → C ⊆ S) := by
  have hz_not_sup : Sum.inl z ∉ σ.support := by
    refine not_mem_support_of_unique_link hσ (Sum.inl z) ?_
    intro y₁ y₂ hadj1 hadj2 ⟨w₁, hw1_ne, hadj_w1⟩ ⟨w₂, hw2_ne, hadj_w2⟩
    have hmust_v : ∀ y, (incGraph H confs (insert z S)).Adj (Sum.inl z) y →
        (∃ w ≠ Sum.inl z, (incGraph H confs (insert z S)).Adj y w) →
        y = Sum.inr (Sum.inl v) := by
      intro y hadj ⟨w, hw_ne, hadjw⟩
      cases y with
      | inl _ => exact False.elim hadj
      | inr f =>
          cases f with
          | inr C => exact False.elim (hfresh.2 C hadj.2.1 hadj.2.2.1 hadj.2.2.2)
          | inl r =>
              cases w with
              | inr _ => exact False.elim hadjw
              | inl y' =>
                  have hy'_ne : y' ≠ z := fun h => hw_ne (congrArg Sum.inl h)
                  have hy'S : y' ∈ S := (Finset.mem_insert.1 hadjw.1).resolve_left hy'_ne
                  have hr_used : r ∈ usedRes H S := (mem_usedRes_iff H).2 ⟨y', hy'S, hadjw.2⟩
                  rw [hfresh.1 r hadj.2 hr_used]
    rw [hmust_v y₁ hadj1 ⟨w₁, hw1_ne, hadj_w1⟩, hmust_v y₂ hadj2 ⟨w₂, hw2_ne, hadj_w2⟩]
  refine ⟨hz_not_sup, ?_, ?_⟩
  · intro y hy
    obtain ⟨f, _, _, hadj, _, _, _, _, _⟩ := exists_two_cycle_neighbors_with_deg hσ hy
    have hy_in : y ∈ insert z S := by
      cases f with
      | inl _ => exact False.elim hadj
      | inr _ => exact hadj.1
    have hy_ne : y ≠ z := fun h => hz_not_sup (h ▸ hy)
    exact (Finset.mem_insert.1 hy_in).resolve_left hy_ne
  · intro C hC
    obtain ⟨a, _, _, hadj, _, _, _, _, _⟩ := exists_two_cycle_neighbors_with_deg hσ hC
    have hCsub : C ∈ confs ∧ C ⊆ insert z S := by
      cases a with
      | inr _ => exact False.elim hadj
      | inl _ => exact ⟨hadj.2.1, hadj.2.2.1⟩
    have hzC : z ∉ C := hfresh.2 C hCsub.1 hCsub.2
    intro y hyC
    have hy_ne : y ≠ z := fun h => hzC (h ▸ hyC)
    exact (Finset.mem_insert.1 (hCsub.2 hyC)).resolve_left hy_ne

lemma not_hasCycleAt_of_fresh_root_case2 {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {U : Finset Assign} {v₀ : Res} {x₀ : Assign}
    (hx₀U : x₀ ∉ U) (hfresh : IsFreshResStep H confs U v₀ x₀) :
    ¬ HasCycleAt (incGraph H confs (insert x₀ U)) (Sum.inl x₀) := by
  rintro ⟨σ, hσ⟩
  exact (fresh_resStep_cycle_avoid_case2 hx₀U hfresh hσ).1 σ.start_mem_support

lemma not_hasCycleAt_of_fresh_resStep_case2 {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {S : Finset Assign} {v : Res} {z : Assign}
    {target : IncNode Res Assign}
    (hzS : z ∉ S) (hfresh : IsFreshResStep H confs S v z)
    (hno : ¬ HasCycleAt (incGraph H confs S) target) :
    ¬ HasCycleAt (incGraph H confs (insert z S)) target := by
  rintro ⟨σ, hσ⟩
  obtain ⟨_, hy, hC⟩ := fresh_resStep_cycle_avoid_case2 hzS hfresh hσ
  exact hno (incGraph_hasCycleAt_of_avoid H confs hσ hy hC)

/-- A Case-2 fresh conflict step `S ∪ C` attaches a pure tree at `Sum.inl cur`: no cycle in
`incGraph H H.conflicts (S ∪ C)` can visit `Sum.inr (Sum.inr C)` or any new vertex, hence
every cycle already lives in `incGraph H H.conflicts S`. -/
lemma fresh_confStep_cycle_avoid_case2 {H : MatchingHostSpec Res Assign}
    {hp : HostParams} {D Q : ℕ} (hHyp : H.SatisfiesHypotheses hp D Q)
    {S C : Finset Assign} {cur : Assign} (hcurS : cur ∈ S)
    (hfresh : IsFreshConfStepCase2 H S cur C)
    {u : IncNode Res Assign} {σ : (incGraph H H.conflicts (S ∪ C)).Walk u u} (hσ : σ.IsCycle) :
    Sum.inr (Sum.inr C) ∉ σ.support ∧
      (∀ y : Assign, Sum.inl y ∈ σ.support → y ∈ S) ∧
      (∀ C' : Finset Assign, Sum.inr (Sum.inr C') ∈ σ.support → C' ⊆ S) := by
  rcases hfresh with ⟨hCorig, hCint, hdisj, hcross⟩
  let Z := C.erase cur
  have hmatch : H.IsMatching C := (hHyp.C1_matching C hCorig).1
  have hZ_sub : Z ⊆ C := Finset.erase_subset _ _
  have hZ_notS : ∀ z ∈ Z, z ∉ S := by
    intro z hz hzS
    have hmem : z ∈ C ∩ S := Finset.mem_inter.2 ⟨hZ_sub hz, hzS⟩
    rw [hCint, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.1 hz).1 hmem
  have hSC_eq : S ∪ C = S ∪ Z := by
    ext y
    simp only [Finset.mem_union, Z, Finset.mem_erase]
    constructor
    · rintro (hyS | hyC)
      · exact Or.inl hyS
      · by_cases hyc : y = cur
        · exact Or.inl (hyc ▸ hcurS)
        · exact Or.inr ⟨hyc, hyC⟩
    · rintro (hyS | ⟨_, hyC⟩)
      · exact Or.inl hyS
      · exact Or.inr hyC
  -- Step 1: Every `z ∈ Z` avoids `σ.support` because its only degree-≥2 neighbor is `C`.
  have hz_not_sup : ∀ z ∈ Z, Sum.inl z ∉ σ.support := by
    intro z hzZ
    refine not_mem_support_of_unique_link hσ (Sum.inl z) ?_
    have hmust_C : ∀ y, (incGraph H H.conflicts (S ∪ C)).Adj (Sum.inl z) y →
        (∃ w ≠ Sum.inl z, (incGraph H H.conflicts (S ∪ C)).Adj y w) →
        y = Sum.inr (Sum.inr C) := by
      intro y hadj ⟨w, hw_ne, hadjw⟩
      cases y with
      | inl _ => exact False.elim hadj
      | inr f =>
          cases f with
          | inl r =>
              exfalso
              cases w with
              | inr _ => exact False.elim hadjw
              | inl y' =>
                  have hy'_ne : y' ≠ z := fun h => hw_ne (congrArg Sum.inl h)
                  rcases Finset.mem_union.1 hadjw.1 with hy'S | hy'C
                  · exact Finset.disjoint_left.1 (hdisj z hzZ) hadj.2
                      ((mem_usedRes_iff H).2 ⟨y', hy'S, hadjw.2⟩)
                  · exact Finset.disjoint_left.1 (hmatch z (hZ_sub hzZ) y' hy'C hy'_ne.symm)
                      hadj.2 hadjw.2
          | inr C' =>
              have hC'_eq : C' = C := by
                by_contra hne
                have hC'S : C' ⊆ S := hcross C' hadj.2.1 hne hadj.2.2.1
                exact hZ_notS z hzZ (hC'S hadj.2.2.2)
              rw [hC'_eq]
    intro y₁ y₂ hadj1 hadj2 hw1 hw2
    rw [hmust_C y₁ hadj1 hw1, hmust_C y₂ hadj2 hw2]
  -- Step 2: `Sum.inr (Sum.inr C)` has at most one neighbor in `σ.support` (`Sum.inl cur`).
  have hC_not_sup : Sum.inr (Sum.inr C) ∉ σ.support := by
    intro hCmem
    obtain ⟨y₁, y₂, hne, hadj1, hadj2, hy1_sup, hy2_sup, _, _⟩ :=
      exists_two_cycle_neighbors_with_deg hσ hCmem
    have hmust_cur : ∀ y, (incGraph H H.conflicts (S ∪ C)).Adj (Sum.inr (Sum.inr C)) y →
        y ∈ σ.support → y = Sum.inl cur := by
      intro y hadj hy_sup
      cases y with
      | inr _ => exact False.elim hadj
      | inl x =>
          by_cases hxc : x = cur
          · rw [hxc]
          · exfalso
            exact hz_not_sup x (Finset.mem_erase.2 ⟨hxc, hadj.2.2.2⟩) hy_sup
    exact hne ((hmust_cur y₁ hadj1 hy1_sup).trans (hmust_cur y₂ hadj2 hy2_sup).symm)
  refine ⟨hC_not_sup, ?_, ?_⟩
  · intro y hy
    obtain ⟨f, _, _, hadj, _, _, _, _, _⟩ := exists_two_cycle_neighbors_with_deg hσ hy
    have hy_in : y ∈ S ∪ Z := by
      rw [← hSC_eq]
      cases f with
      | inl _ => exact False.elim hadj
      | inr _ => exact hadj.1
    rcases Finset.mem_union.1 hy_in with hyS | hyZ
    · exact hyS
    · exact False.elim (hz_not_sup y hyZ hy)
  · intro C' hC'
    have hne : C' ≠ C := fun h => hC_not_sup (h ▸ hC')
    obtain ⟨a, _, _, hadj, _, _, _, _, _⟩ := exists_two_cycle_neighbors_with_deg hσ hC'
    cases a with
    | inr _ => exact False.elim hadj
    | inl _ => exact hcross C' hadj.2.1 hne hadj.2.2.1

lemma not_hasCycleAt_new_conf_case2 {H : MatchingHostSpec Res Assign}
    {hp : HostParams} {D Q : ℕ} (hHyp : H.SatisfiesHypotheses hp D Q)
    {S C : Finset Assign} {cur : Assign} (hcurS : cur ∈ S)
    (hfresh : IsFreshConfStepCase2 H S cur C) :
    ¬ HasCycleAt (incGraph H H.conflicts (S ∪ C)) (Sum.inr (Sum.inr C)) := by
  rintro ⟨σ, hσ⟩
  exact (fresh_confStep_cycle_avoid_case2 hHyp hcurS hfresh hσ).1 σ.start_mem_support

lemma not_hasCycleAt_of_fresh_confStep_case2 {H : MatchingHostSpec Res Assign}
    {hp : HostParams} {D Q : ℕ} (hHyp : H.SatisfiesHypotheses hp D Q)
    {S C : Finset Assign} {cur : Assign} {target : IncNode Res Assign}
    (hcurS : cur ∈ S) (hfresh : IsFreshConfStepCase2 H S cur C)
    (hno : ¬ HasCycleAt (incGraph H H.conflicts S) target) :
    ¬ HasCycleAt (incGraph H H.conflicts (S ∪ C)) target := by
  rintro ⟨σ, hσ⟩
  obtain ⟨_, hy, hC⟩ := fresh_confStep_cycle_avoid_case2 hHyp hcurS hfresh hσ
  exact hno (incGraph_hasCycleAt_of_avoid H H.conflicts hσ hy hC)

end Case2TreeInvariant

end CFJM.Pruning
