import CFJM.Contracts
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Theorem 4(a): Regular Linear Hypergraph Lower Bound (`thm:berge`(a))

Proves `CFJM.SpecGate.Theorem4aBergeLowerStmt` via the bipartite forest incidence bound
`|E(B)| + 1 ≤ |V(B)|` summed over all unordered pairs of distinct colors `{i, j}`.
-/

namespace CFJM.ColoringApps

open scoped BigOperators
open CFJM.SpecGate
open CFJM.Contracts

universe u v

/-! ### Part 1: Every finite nonempty acyclic simple graph satisfies `|E(G)| + 1 ≤ |V(G)|` -/

section ForestBound

private lemma exists_degree_le_one_of_isAcyclic {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hne : Nonempty U) (hac : G.IsAcyclic) :
    ∃ v : U, G.degree v ≤ 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨v₀⟩ := hne
  have hlong : ∀ k : ℕ, ∃ (u : U) (p : G.Walk u v₀), p.IsPath ∧ p.length = k := by
    intro k
    induction k with
    | zero => exact ⟨v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | succ k ih =>
      obtain ⟨u, p, hp, hlen⟩ := ih
      have hdeg : 2 ≤ (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]
        have := hno u
        omega
      cases p with
      | nil =>
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (G.neighborFinset v₀).card)
        have hwu : G.Adj w v₀ := ((G.mem_neighborFinset v₀ w).1 hw).symm
        have hne_wu : w ≠ v₀ := hwu.ne
        have hk0 : k = 0 := by simpa using hlen.symm
        refine ⟨w, SimpleGraph.Walk.cons hwu SimpleGraph.Walk.nil, ?_, by simp [hk0]⟩
        rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hne_wu]⟩
      | @cons _ v _ huv q =>
        have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
        have herase_pos : 0 < ((G.neighborFinset u).erase v).card := by
          rw [Finset.card_erase_of_mem hv_mem]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 herase_pos
        have hw_ne_v : w ≠ v := (Finset.mem_erase.1 hw).1
        have hwu : G.Adj w u := ((G.mem_neighborFinset u w).1 (Finset.mem_erase.1 hw).2).symm
        have hwu_ne : w ≠ u := hwu.ne
        have hq_path : q.IsPath := hp.of_cons
        have hu_notin_q : u ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff huv q).1 hp |>.2
        have hw_notin : w ∉ (SimpleGraph.Walk.cons huv q).support := by
          intro hw_mem
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw_mem
          rcases hw_mem with rfl | hw_q
          · exact hwu_ne rfl
          · let q' : G.Walk v w := q.takeUntil w hw_q
            have hq'_path : q'.IsPath := hq_path.takeUntil hw_q
            have hq'_sub : ∀ z ∈ q'.support, z ∈ q.support := fun z hz =>
              SimpleGraph.Walk.support_takeUntil_subset_support q hw_q hz
            have hu_notin_q' : u ∉ q'.support := fun hu => hu_notin_q (hq'_sub u hu)
            let r : G.Walk u w := SimpleGraph.Walk.cons huv q'
            have hr_path : r.IsPath :=
              (SimpleGraph.Walk.cons_isPath_iff huv q').2 ⟨hq'_path, hu_notin_q'⟩
            have hnot_mem_edges : s(w, u) ∉ r.edges := by
              intro hmem
              simp only [r, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
              rcases hmem with heq | hmem_q'
              · rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hwu_ne rfl
                · exact hw_ne_v rfl
              · exact hu_notin_q' (SimpleGraph.Walk.fst_mem_support_of_mem_edges q'
                  (by simpa [Sym2.eq_swap] using hmem_q'))
            have hcyc : (SimpleGraph.Walk.cons hwu r).IsCycle :=
              { edges_nodup := List.nodup_cons.2 ⟨hnot_mem_edges, hr_path.edges_nodup⟩
                ne_nil := by simp
                support_nodup := hr_path.support_nodup }
            exact hac (SimpleGraph.Walk.cons hwu r) hcyc
        refine ⟨w, SimpleGraph.Walk.cons hwu (SimpleGraph.Walk.cons huv q), ?_, by simp [hlen]⟩
        exact (SimpleGraph.Walk.cons_isPath_iff hwu _).2 ⟨hp, hw_notin⟩
  obtain ⟨u, p, hp, hlen⟩ := hlong (Fintype.card U)
  have hle : p.support.length ≤ Fintype.card U := hp.support_nodup.length_le_card
  have hsup : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  omega

private lemma card_edgeFinset_add_one_le_card_of_isAcyclic :
    ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U]
      (G : SimpleGraph U) [DecidableRel G.Adj],
      Fintype.card U = n → 1 ≤ n → G.IsAcyclic →
      G.edgeFinset.card + 1 ≤ n
  | 0, _, _, _, _, _, _, h1, _ => by omega
  | 1, U, _, _, G, _, hcard, _, _ => by
    have h0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.1 he
        have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.1 (by omega)
        exact hab.ne (Subsingleton.elim a b)
    omega
  | n + 2, U, _, _, G, _, hcard, _, hac => by
    classical
    have hne : Nonempty U := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v, hv_deg⟩ := exists_degree_le_one_of_isAcyclic G hne hac
    let U' := {x : U // x ≠ v}
    let G' : SimpleGraph U' := G.induce {x : U | x ≠ v}
    have hcard' : Fintype.card U' = n + 1 := by
      have h := Fintype.card_subtype_compl (fun x : U => x = v)
      simp [U', hcard]
    have hac' : G'.IsAcyclic := by
      intro x p hp
      let hom : G' →g G := SimpleGraph.Embedding.induce {x : U | x ≠ v} |>.toHom
      have hinj : Function.Injective hom := Subtype.val_injective
      exact hac (p.map hom) (hp.map hinj)
    have hih := card_edgeFinset_add_one_le_card_of_isAcyclic (n + 1) G' hcard' (by omega) hac'
    let mapEdge : Sym2 U' → Sym2 U := Sym2.map Subtype.val
    have hmap_inj : Function.Injective mapEdge := Sym2.map.injective Subtype.val_injective
    have hsub : G.edgeFinset ⊆ G'.edgeFinset.image mapEdge ∪ G.incidenceFinset v := by
      intro e he
      rw [Finset.mem_union]
      by_cases hve : v ∈ e
      · right
        exact G.mem_incidenceFinset.2 ⟨G.mem_edgeFinset.1 he, hve⟩
      · left
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ≠ v := fun h => hve (by simp [h])
          have hb : b ≠ v := fun h => hve (by simp [h])
          have hadj : G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := G.mem_edgeFinset.1 he
          exact Finset.mem_image.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), G'.mem_edgeFinset.2 hadj, rfl⟩
    have hle_union : G.edgeFinset.card ≤ G'.edgeFinset.card + G.degree v := by
      calc
        G.edgeFinset.card ≤ (G'.edgeFinset.image mapEdge ∪ G.incidenceFinset v).card :=
          Finset.card_le_card hsub
        _ ≤ (G'.edgeFinset.image mapEdge).card + (G.incidenceFinset v).card :=
          Finset.card_union_le _ _
        _ = G'.edgeFinset.card + G.degree v := by
          rw [Finset.card_image_of_injective _ hmap_inj, G.card_incidenceFinset_eq_degree]
    omega

end ForestBound

/-! ### Part 2: Bipartite incidence forest for two color classes -/

section BipartiteForest

variable {V : Type u} {E : Type v} {r Q : ℕ}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private abbrev PairEdges (c : E → Fin Q) (i j : Fin Q) :=
  {e : E // c e = i ∨ c e = j}

private abbrev PairVerts (H : UniformHypergraph V E r) (c : E → Fin Q) (i j : Fin Q) :=
  {x : V // ∃ e : PairEdges c i j, x ∈ H.verts e.1}

private def pairBipGraph (H : UniformHypergraph V E r) (c : E → Fin Q) (i j : Fin Q) :
    SimpleGraph (PairVerts H c i j ⊕ PairEdges c i j) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inr e => x.1 ∈ H.verts e.1
    | Sum.inr e, Sum.inl x => x.1 ∈ H.verts e.1
    | _, _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

private lemma bipWalk_parity_and_adj {A B : Type*} {G : SimpleGraph (A ⊕ B)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {x y : A ⊕ B} (p : G.Walk x y) :
    ∀ t (ht : t < p.support.length),
      (x.isLeft → ((p.support[t]).isLeft ↔ t % 2 = 0)) ∧
      (x.isRight → ((p.support[t]).isRight ↔ t % 2 = 0)) := by
  induction p with
  | nil =>
    intro t ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    simp
  | @cons u v w huv q ih =>
    intro t ht
    cases t with
    | zero => simp
    | succ t' =>
      have ht' : t' < q.support.length := by simpa using ht
      have hih := ih t' ht'
      have hstep := hbip u v huv
      constructor
      · intro huL
        have hvR : v.isRight := by
          rcases hstep with ⟨_, hR⟩ | ⟨hR, _⟩
          · exact hR
          · cases u <;> simp at huL hR
        have hq := hih.2 hvR
        have hiff : (q.support[t']).isLeft ↔ ¬ (q.support[t']).isRight := by
          cases q.support[t'] <;> simp
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ, hiff, hq]
        omega
      · intro huR
        have hvL : v.isLeft := by
          rcases hstep with ⟨hL, _⟩ | ⟨_, hL⟩
          · cases u <;> simp at huR hL
          · exact hL
        have hq := hih.1 hvL
        have hiff : (q.support[t']).isRight ↔ ¬ (q.support[t']).isLeft := by
          cases q.support[t'] <;> simp
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ, hiff, hq]
        omega

private lemma walk_getElem_adj {W : Type*} {G : SimpleGraph W} {x y : W} (p : G.Walk x y)
    (t : ℕ) (ht : t + 1 < p.support.length) :
    G.Adj p.support[t] p.support[t + 1] := by
  induction p generalizing t with
  | nil => simp at ht
  | @cons u v w huv q ih =>
    cases t with
    | zero =>
      cases q with
      | nil => simpa using huv
      | cons _ _ => simpa using huv
    | succ t' =>
      simpa using ih t' (by simpa using ht)

private lemma walk_support_last {W : Type*} {G : SimpleGraph W} {x y : W} (p : G.Walk x y) :
    p.support[p.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = y := by
  induction p with
  | nil => rfl
  | @cons u v w huv q ih => simp [ih]

private lemma pairBipGraph_isAcyclic (H : UniformHypergraph V E r)
    (hlin : H.IsLinear) {c : E → Fin Q} (hac : IsBergeAcyclicEdgeColoring H c)
    (i j : Fin Q) :
    (pairBipGraph H c i j).IsAcyclic := by
  let B := pairBipGraph H c i j
  have hbip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h
    cases u <;> cases v <;> simp [B, pairBipGraph] at h ⊢
  intro x₀ p₀ hp₀
  -- Obtain a cycle `p` starting at a `Sum.inl` vertex
  have hex_left : ∃ (x : PairVerts H c i j) (p : B.Walk (Sum.inl x) (Sum.inl x)), p.IsCycle := by
    cases x₀ with
    | inl x => exact ⟨x, p₀, hp₀⟩
    | inr e =>
      cases p₀ with
      | nil => exact absurd rfl hp₀.ne_nil
      | @cons _ y _ hey q =>
        cases y with
        | inr e' => simp [pairBipGraph] at hey
        | inl x =>
          have hx_mem : Sum.inl x ∈ (SimpleGraph.Walk.cons hey q).support := by simp
          exact ⟨x, (SimpleGraph.Walk.cons hey q).rotate (Sum.inl x) hx_mem, hp₀.rotate hx_mem⟩
  obtain ⟨x, p, hp⟩ := hex_left
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hsup_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have heven : p.length % 2 = 0 := by
    have hlast_eq : p.support[p.length]'(by omega) = Sum.inl x := walk_support_last p
    have hpar := (bipWalk_parity_and_adj hbip p p.length (by omega)).1 (by simp)
    rw [hlast_eq] at hpar
    exact hpar.1 (by simp)
  let k := p.length / 2
  have hk2 : 2 ≤ k := by omega
  have h2k : 2 * k = p.length := by omega
  have hget_left : ∀ t : Fin k, ∃ v : PairVerts H c i j,
      p.support[2 * t.1]'(by omega) = Sum.inl v := by
    intro t
    have hpar := (bipWalk_parity_and_adj hbip p (2 * t.1) (by omega)).1 (by simp)
    have hL : (p.support[2 * t.1]'(by omega)).isLeft := hpar.2 (by omega)
    cases h : p.support[2 * t.1]'(by omega) with
    | inl v => exact ⟨v, rfl⟩
    | inr e => simp [h] at hL
  have hget_right : ∀ t : Fin k, ∃ e : PairEdges c i j,
      p.support[2 * t.1 + 1]'(by omega) = Sum.inr e := by
    intro t
    have hpar := (bipWalk_parity_and_adj hbip p (2 * t.1 + 1) (by omega)).1 (by simp)
    have hnotL : ¬ (p.support[2 * t.1 + 1]'(by omega)).isLeft := by
      intro hL; have := hpar.1 hL; omega
    cases h : p.support[2 * t.1 + 1]'(by omega) with
    | inl v => simp [h] at hnotL
    | inr e => exact ⟨e, rfl⟩
  let vs' : Fin k → PairVerts H c i j := fun t => (hget_left t).choose
  let es' : Fin k → PairEdges c i j := fun t => (hget_right t).choose
  have hvs'_eq : ∀ t : Fin k, p.support[2 * t.1]'(by omega) = Sum.inl (vs' t) :=
    fun t => (hget_left t).choose_spec
  have hes'_eq : ∀ t : Fin k, p.support[2 * t.1 + 1]'(by omega) = Sum.inr (es' t) :=
    fun t => (hget_right t).choose_spec
  have hnodup_dropLast : p.support.dropLast.Nodup := by
    have htail : p.support.tail.Nodup := hp.support_nodup
    have hrot : p.support.dropLast.length = p.length := by simp [hsup_len]
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    have ha_lt : a.1 < p.length := by omega
    have hb_lt : b.1 < p.length := by omega
    have hga : p.support.dropLast[a.1] = p.support[a.1]'(by omega) := List.getElem_dropLast _
    have hgb : p.support.dropLast[b.1] = p.support[b.1]'(by omega) := List.getElem_dropLast _
    rw [hga, hgb] at hab
    have hp0_eq : p.support[0]'(by omega) = Sum.inl x := by
      cases p with
      | nil => exact absurd rfl hp.ne_nil
      | cons _ _ => rfl
    have htail_len : p.support.tail.length = p.length := by simp [hsup_len]
    have hlast_eq : p.support[p.length]'(by omega) = Sum.inl x := walk_support_last p
    by_cases ha0 : a.1 = 0
    · by_cases hb0 : b.1 = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · exfalso
        have h1 : p.support.tail[b.1 - 1]'(by omega) = p.support[b.1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have h2 : p.support.tail[p.length - 1]'(by omega) = p.support[p.length]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have heq_tail :
            p.support.tail[b.1 - 1]'(by omega) = p.support.tail[p.length - 1]'(by omega) := by
          rw [h1, h2, hlast_eq, ← hab]
          simp [ha0]
        have hinj := (List.nodup_iff_injective_getElem.1 htail)
          (a₁ := ⟨b.1 - 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) heq_tail
        have hval : b.1 - 1 = p.length - 1 := congrArg Fin.val hinj
        omega
    · by_cases hb0 : b.1 = 0
      · exfalso
        have h1 : p.support.tail[a.1 - 1]'(by omega) = p.support[a.1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have h2 : p.support.tail[p.length - 1]'(by omega) = p.support[p.length]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have heq_tail :
            p.support.tail[a.1 - 1]'(by omega) = p.support.tail[p.length - 1]'(by omega) := by
          rw [h1, h2, hlast_eq, hab]
          simp [hb0]
        have hinj := (List.nodup_iff_injective_getElem.1 htail)
          (a₁ := ⟨a.1 - 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) heq_tail
        have hval : a.1 - 1 = p.length - 1 := congrArg Fin.val hinj
        omega
      · have h1 : p.support.tail[a.1 - 1]'(by omega) = p.support[a.1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have h2 : p.support.tail[b.1 - 1]'(by omega) = p.support[b.1]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        have hinj := (List.nodup_iff_injective_getElem.1 htail)
          (a₁ := ⟨a.1 - 1, by omega⟩) (a₂ := ⟨b.1 - 1, by omega⟩) (by dsimp only; rw [h1, h2, hab])
        have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val hinj
        exact Fin.ext (by omega)
  have hdl_len : p.support.dropLast.length = p.length := by simp [hsup_len]
  let cyc : BergeCycle H k :=
    { hk := hk2
      vs := fun t => (vs' t).1
      es := fun t => (es' t).1
      vs_inj := by
        intro a b hab
        have hsub : vs' a = vs' b := Subtype.ext hab
        have hsup_eq : p.support[2 * a.1]'(by omega) = p.support[2 * b.1]'(by omega) := by
          rw [hvs'_eq a, hvs'_eq b, hsub]
        have hdl_eq :
            p.support.dropLast[2 * a.1]'(by omega) = p.support.dropLast[2 * b.1]'(by omega) := by
          simpa [List.getElem_dropLast] using hsup_eq
        have hinj := (List.nodup_iff_injective_getElem.1 hnodup_dropLast)
          (a₁ := ⟨2 * a.1, by omega⟩) (a₂ := ⟨2 * b.1, by omega⟩) hdl_eq
        have hval : 2 * a.1 = 2 * b.1 := congrArg Fin.val hinj
        exact Fin.ext (by omega)
      es_inj := by
        intro a b hab
        have hsub : es' a = es' b := Subtype.ext hab
        have hsup_eq : p.support[2 * a.1 + 1]'(by omega) = p.support[2 * b.1 + 1]'(by omega) := by
          rw [hes'_eq a, hes'_eq b, hsub]
        have hdl_eq :
            p.support.dropLast[2 * a.1 + 1]'(by omega) =
              p.support.dropLast[2 * b.1 + 1]'(by omega) := by
          simpa [List.getElem_dropLast] using hsup_eq
        have hinj := (List.nodup_iff_injective_getElem.1 hnodup_dropLast)
          (a₁ := ⟨2 * a.1 + 1, by omega⟩) (a₂ := ⟨2 * b.1 + 1, by omega⟩) hdl_eq
        have hval : 2 * a.1 + 1 = 2 * b.1 + 1 := congrArg Fin.val hinj
        exact Fin.ext (by omega)
      inc_left := by
        intro t
        have hadj := walk_getElem_adj p (2 * t.1) (by omega)
        rw [hvs'_eq t, hes'_eq t] at hadj
        exact hadj
      inc_right := by
        intro t
        have hadj := walk_getElem_adj p (2 * t.1 + 1) (by omega)
        rw [hes'_eq t] at hadj
        by_cases hlast : t.1 + 1 < k
        · have hidx : 2 * t.1 + 1 + 1 = 2 * ((t.1 + 1) % k) := by
            rw [Nat.mod_eq_of_lt hlast]; omega
          have hnext : p.support[2 * t.1 + 1 + 1]'(by omega) =
              Sum.inl (vs' ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
            simpa [hidx] using hvs'_eq ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
          rw [hnext] at hadj
          exact hadj
        · have ht_eq : t.1 + 1 = k := by omega
          have hmod0 : (t.1 + 1) % k = 0 := by rw [ht_eq, Nat.mod_self]
          have hidx : 2 * t.1 + 1 + 1 = p.length := by omega
          have hlast_eq : p.support[2 * t.1 + 1 + 1]'(by omega) = Sum.inl x := by
            simp [hidx, walk_support_last p]
          have h0_eq : p.support[0]'(by omega) = Sum.inl x := by
            cases p with
            | nil => exact absurd rfl hp.ne_nil
            | cons _ _ => rfl
          have hvs0 : vs' ⟨0, by omega⟩ = x := by
            have htmp : p.support[0]'(by omega) = Sum.inl (vs' ⟨0, by omega⟩) := by
              simpa using hvs'_eq ⟨0, by omega⟩
            rw [h0_eq] at htmp
            exact Sum.inl.inj htmp.symm
          have hnext : p.support[2 * t.1 + 1 + 1]'(by omega) =
              Sum.inl (vs' ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
            rw [hlast_eq]
            have hfin : (⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
              Fin.ext hmod0
            rw [hfin, hvs0]
          rw [hnext] at hadj
          exact hadj }
  by_cases hk4 : 4 ≤ k
  · obtain ⟨t, hti, htj⟩ := hac.2 k hk4 cyc i j
    rcases (es' t).2 with h | h
    · exact hti h
    · exact htj h
  · by_cases hk2_eq : k = 2
    · exact no_bergeCycle_two_of_linear hlin (hk2_eq ▸ cyc)
    · have hk3 : k = 3 := by omega
      have hne_adj : ∀ a b : Fin k, a ≠ b → ¬ Disjoint (H.verts (cyc.es a)) (H.verts (cyc.es b)) →
          c (cyc.es a) ≠ c (cyc.es b) := fun a b hab hnd =>
        hac.1 (cyc.es a) (cyc.es b) (fun h => hab (cyc.es_inj h)) hnd
      have h01 : c (cyc.es ⟨0, by omega⟩) ≠ c (cyc.es ⟨1, by omega⟩) := by
        apply hne_adj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
        rw [Finset.not_disjoint_iff]
        refine ⟨cyc.vs ⟨1, by omega⟩, ?_, cyc.inc_left ⟨1, by omega⟩⟩
        have hm1 : (0 + 1) % k = 1 := by rw [hk3]
        simpa [hm1] using cyc.inc_right ⟨0, by omega⟩
      have h12 : c (cyc.es ⟨1, by omega⟩) ≠ c (cyc.es ⟨2, by omega⟩) := by
        apply hne_adj ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
        rw [Finset.not_disjoint_iff]
        refine ⟨cyc.vs ⟨2, by omega⟩, ?_, cyc.inc_left ⟨2, by omega⟩⟩
        have hm2 : (1 + 1) % k = 2 := by rw [hk3]
        simpa [hm2] using cyc.inc_right ⟨1, by omega⟩
      have h20 : c (cyc.es ⟨2, by omega⟩) ≠ c (cyc.es ⟨0, by omega⟩) := by
        apply hne_adj ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp)
        rw [Finset.not_disjoint_iff]
        refine ⟨cyc.vs ⟨0, by omega⟩, ?_, cyc.inc_left ⟨0, by omega⟩⟩
        have hm0 : (2 + 1) % k = 0 := by rw [hk3]
        simpa [hm0] using cyc.inc_right ⟨2, by omega⟩
      rcases (es' ⟨0, by omega⟩).2 with h0 | h0 <;>
      rcases (es' ⟨1, by omega⟩).2 with h1 | h1 <;>
      rcases (es' ⟨2, by omega⟩).2 with h2 | h2
      · exact h01 (h0.trans h1.symm)
      · exact h01 (h0.trans h1.symm)
      · exact h20 (h2.trans h0.symm)
      · exact h12 (h1.trans h2.symm)
      · exact h12 (h1.trans h2.symm)
      · exact h20 (h2.trans h0.symm)
      · exact h01 (h0.trans h1.symm)
      · exact h01 (h0.trans h1.symm)

private def pairDegTwo (H : UniformHypergraph V E r) (c : E → Fin Q) (i j : Fin Q) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun x : V =>
      (∃ e₁ : E, x ∈ H.verts e₁ ∧ c e₁ = i) ∧ (∃ e₂ : E, x ∈ H.verts e₂ ∧ c e₂ = j)

private lemma pair_n2_bound (H : UniformHypergraph V E r)
    (hlin : H.IsLinear) {c : E → Fin Q} (hac : IsBergeAcyclicEdgeColoring H c)
    {i j : Fin Q} (hij : i ≠ j) [Decidable (Nonempty (PairEdges c i j))] :
    (pairDegTwo H c i j).card + (if Nonempty (PairEdges c i j) then 1 else 0) ≤
      Fintype.card (PairEdges c i j) := by
  classical
  by_cases hne : Nonempty (PairEdges c i j)
  · simp only [hne, ↓reduceIte]
    let B := pairBipGraph H c i j
    have hB_ac : B.IsAcyclic := pairBipGraph_isAcyclic H hlin hac i j
    have hW_pos : 1 ≤ Fintype.card (PairVerts H c i j ⊕ PairEdges c i j) := by
      have : Nonempty (PairVerts H c i j ⊕ PairEdges c i j) := ⟨Sum.inr (Classical.arbitrary _)⟩
      exact Fintype.card_pos_iff.2 this
    have hforest := card_edgeFinset_add_one_le_card_of_isAcyclic
      (Fintype.card (PairVerts H c i j ⊕ PairEdges c i j)) B rfl hW_pos hB_ac
    -- Count edges of `B` as `r * |PairEdges|`
    have hB_edges : B.edgeFinset.card = r * Fintype.card (PairEdges c i j) := by
      let S := (Finset.univ : Finset (PairEdges c i j)).sigma (fun e => H.verts e.1)
      have hcard_S : S.card = r * Fintype.card (PairEdges c i j) := by
        rw [Finset.card_sigma]
        simp [H.unif, mul_comm]
      rw [← hcard_S]
      refine Finset.card_bij
        (fun a ha =>
          let x : PairVerts H c i j := ⟨a.2, ⟨a.1, (Finset.mem_sigma.1 ha).2⟩⟩
          s(Sum.inl x, Sum.inr a.1)) ?_ ?_ ?_ |>.symm
      · intro a ha
        exact B.mem_edgeFinset.2 (Finset.mem_sigma.1 ha).2
      · intro a₁ ha₁ a₂ ha₂ heq
        rcases Sym2.eq_iff.1 heq with ⟨hx, he⟩ | ⟨hbad, _⟩
        · have he' : a₁.1 = a₂.1 := Sum.inr.inj he
          have hx' : a₁.2 = a₂.2 := congrArg Subtype.val (Sum.inl.inj hx)
          exact Sigma.ext he' (heq_of_eq hx')
        · exact absurd hbad (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : B.Adj u v := B.mem_edgeFinset.1 he
          cases u with
          | inl x =>
            cases v with
            | inl _ => simp [B, pairBipGraph] at hadj
            | inr f =>
              refine ⟨⟨f, x.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hadj⟩, ?_⟩
              simp
          | inr f =>
            cases v with
            | inr _ => simp [B, pairBipGraph] at hadj
            | inl x =>
              refine ⟨⟨f, x.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hadj⟩, ?_⟩
              simp [Sym2.eq_swap]
    -- Count incidences from the `PairVerts` side: `r * |PairEdges| = |PairVerts| + |pairDegTwo|`
    have hinc_verts :
        r * Fintype.card (PairEdges c i j) =
          Fintype.card (PairVerts H c i j) + (pairDegTwo H c i j).card := by
      let degIn : PairVerts H c i j → ℕ := fun x =>
        (Finset.univ.filter (fun e : PairEdges c i j => x.1 ∈ H.verts e.1)).card
      have hsum_deg : ∑ x : PairVerts H c i j, degIn x = r * Fintype.card (PairEdges c i j) := by
        calc
          ∑ x : PairVerts H c i j, degIn x
              = ∑ x : PairVerts H c i j, ∑ e : PairEdges c i j, if x.1 ∈ H.verts e.1 then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                simp [degIn]
          _ = ∑ e : PairEdges c i j, ∑ x : PairVerts H c i j, if x.1 ∈ H.verts e.1 then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ e : PairEdges c i j, r := by
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [← Finset.card_filter]
                have hbij :
                    (Finset.univ.filter (fun x : PairVerts H c i j => x.1 ∈ H.verts e.1)).card =
                      (H.verts e.1).card := by
                  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                  · intro x hx; exact (Finset.mem_filter.1 hx).2
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro v hv
                    exact ⟨⟨v, ⟨e, hv⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
                rw [hbij, H.unif]
          _ = r * Fintype.card (PairEdges c i j) := by simp [mul_comm]
      have hdeg_val : ∀ x : PairVerts H c i j,
          degIn x = 1 + if x.1 ∈ pairDegTwo H c i j then 1 else 0 := by
        intro x
        have huniq : ∀ (col : Fin Q) (e₁ e₂ : PairEdges c i j),
            x.1 ∈ H.verts e₁.1 → c e₁.1 = col →
            x.1 ∈ H.verts e₂.1 → c e₂.1 = col → e₁ = e₂ := by
          intro col e₁ e₂ h1 hc1 h2 hc2
          by_contra hne_e
          have hne_val : e₁.1 ≠ e₂.1 := fun h => hne_e (Subtype.ext h)
          apply hac.1 e₁.1 e₂.1 hne_val _ (hc1.trans hc2.symm)
          rw [Finset.not_disjoint_iff]
          exact ⟨x.1, h1, h2⟩
        let Fi := Finset.univ.filter (fun e : PairEdges c i j => x.1 ∈ H.verts e.1 ∧ c e.1 = i)
        let Fj := Finset.univ.filter (fun e : PairEdges c i j => x.1 ∈ H.verts e.1 ∧ c e.1 = j)
        have hdisj : Disjoint Fi Fj := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hij ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
        have hunion :
            Finset.univ.filter (fun e : PairEdges c i j => x.1 ∈ H.verts e.1) = Fi ∪ Fj := by
          ext e
          simp only [Fi, Fj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx; rcases e.2 with h | h <;> [left; right] <;> exact ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hFi_le : Fi.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
          huniq i a b (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 ha).2.2
            (Finset.mem_filter.1 hb).2.1 (Finset.mem_filter.1 hb).2.2
        have hFj_le : Fj.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
          huniq j a b (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 ha).2.2
            (Finset.mem_filter.1 hb).2.1 (Finset.mem_filter.1 hb).2.2
        have hFi_pos : 0 < Fi.card ↔ ∃ e₁ : E, x.1 ∈ H.verts e₁ ∧ c e₁ = i := by
          rw [Finset.card_pos]
          constructor
          · rintro ⟨e, he⟩; exact ⟨e.1, (Finset.mem_filter.1 he).2⟩
          · rintro ⟨e, hxe, hce⟩
            exact ⟨⟨e, Or.inl hce⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe, hce⟩⟩
        have hFj_pos : 0 < Fj.card ↔ ∃ e₂ : E, x.1 ∈ H.verts e₂ ∧ c e₂ = j := by
          rw [Finset.card_pos]
          constructor
          · rintro ⟨e, he⟩; exact ⟨e.1, (Finset.mem_filter.1 he).2⟩
          · rintro ⟨e, hxe, hce⟩
            exact ⟨⟨e, Or.inr hce⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe, hce⟩⟩
        have hdeg_pos : 1 ≤ degIn x := by
          obtain ⟨e₀, he₀⟩ := x.2
          exact Finset.card_pos.2 ⟨e₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀⟩⟩
        have hdeg_eq : degIn x = Fi.card + Fj.card := by
          dsimp [degIn]; rw [hunion, Finset.card_union_of_disjoint hdisj]
        by_cases hmem : x.1 ∈ pairDegTwo H c i j
        · simp only [hmem, ↓reduceIte]
          rcases (Finset.mem_filter.1 hmem).2 with ⟨hi_ex, hj_ex⟩
          have h1 : 0 < Fi.card := hFi_pos.2 hi_ex
          have h2 : 0 < Fj.card := hFj_pos.2 hj_ex
          omega
        · simp only [hmem, ↓reduceIte]
          have hnot_both : ¬ (0 < Fi.card ∧ 0 < Fj.card) := by
            rintro ⟨h1, h2⟩
            exact hmem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hFi_pos.1 h1, hFj_pos.1 h2⟩)
          omega
      have hcard_two :
          (Finset.univ.filter (fun x : PairVerts H c i j => x.1 ∈ pairDegTwo H c i j)).card =
            (pairDegTwo H c i j).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.1 hx).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro v hv
          rcases (Finset.mem_filter.1 hv).2 with ⟨⟨e₁, hv1, hc1⟩, _⟩
          exact ⟨⟨v, ⟨⟨e₁, Or.inl hc1⟩, hv1⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [← hsum_deg]
      calc
        ∑ x : PairVerts H c i j, degIn x
            = ∑ x : PairVerts H c i j, (1 + if x.1 ∈ pairDegTwo H c i j then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => hdeg_val x
        _ = Fintype.card (PairVerts H c i j) +
              (Finset.univ.filter (fun x : PairVerts H c i j => x.1 ∈ pairDegTwo H c i j)).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                mul_one, ← Finset.card_filter]
        _ = Fintype.card (PairVerts H c i j) + (pairDegTwo H c i j).card := by rw [hcard_two]
    rw [hB_edges, hinc_verts, Fintype.card_sum] at hforest
    omega
  · simp only [hne, ↓reduceIte, add_zero]
    have h0 : (pairDegTwo H c i j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases (Finset.mem_filter.1 hv).2 with ⟨⟨e₁, _, hc1⟩, _⟩
      exact hne ⟨⟨e₁, Or.inl hc1⟩⟩
    omega

end BipartiteForest

/-! ### Part 3: Proof of Theorem 4(a) (`thm:berge`(a)) -/

/-- **Theorem 4(a) (`thm:berge`(a))**: Regular linear lower bound on Berge-acyclic edge coloring. -/
theorem theorem4a_berge_lower : Theorem4aBergeLowerStmt.{u, v} := by
  constructor
  · intro r D hr hD V E _ _ _ _ H hneV hreg hlin Q c hac
    classical
    let Pairs : Finset (Fin Q × Fin Q) := Finset.univ.filter (fun p => p.1 < p.2)
    have hsum_ineq :
        (∑ p ∈ Pairs, (pairDegTwo H c p.1 p.2).card) +
          (∑ p ∈ Pairs, if Nonempty (PairEdges c p.1 p.2) then 1 else 0) ≤
        ∑ p ∈ Pairs, Fintype.card (PairEdges c p.1 p.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      exact pair_n2_bound H hlin hac (ne_of_lt (Finset.mem_filter.1 hp).2)
    -- Lower bound: at least one pair is nonempty (using a vertex `v₀` of degree `D ≥ 2`)
    have hpos_comp : 1 ≤ ∑ p ∈ Pairs, if Nonempty (PairEdges c p.1 p.2) then 1 else 0 := by
      obtain ⟨v₀⟩ := hneV
      have hdeg_v0 : (Finset.univ.filter (fun e : E => v₀ ∈ H.verts e)).card = D := hreg v₀
      obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (Finset.univ.filter (fun e : E => v₀ ∈ H.verts e)).card)
      have hv1 : v₀ ∈ H.verts e₁ := (Finset.mem_filter.1 he₁).2
      have hv2 : v₀ ∈ H.verts e₂ := (Finset.mem_filter.1 he₂).2
      have hcne : c e₁ ≠ c e₂ := by
        apply hac.1 e₁ e₂ hne12
        rw [Finset.not_disjoint_iff]
        exact ⟨v₀, hv1, hv2⟩
      have hex_pair : ∃ p ∈ Pairs, Nonempty (PairEdges c p.1 p.2) := by
        rcases lt_or_gt_of_ne hcne with hlt | hgt
        · exact ⟨(c e₁, c e₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, ⟨⟨e₁, Or.inl rfl⟩⟩⟩
        · exact ⟨(c e₂, c e₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, ⟨⟨e₂, Or.inl rfl⟩⟩⟩
      obtain ⟨p₀, hp₀, hp₀_ne⟩ := hex_pair
      have hsingle := Finset.single_le_sum
        (f := fun p : Fin Q × Fin Q => if Nonempty (PairEdges c p.1 p.2) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hp₀
      simpa [hp₀_ne] using hsingle
    -- LHS sum = `|V| * D.choose 2`
    have hlhs : ∑ p ∈ Pairs, (pairDegTwo H c p.1 p.2).card = Fintype.card V * Nat.choose D 2 := by
      calc
        ∑ p ∈ Pairs, (pairDegTwo H c p.1 p.2).card
            = ∑ p ∈ Pairs, ∑ v : V, if v ∈ pairDegTwo H c p.1 p.2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => by simp
        _ = ∑ v : V, ∑ p ∈ Pairs, if v ∈ pairDegTwo H c p.1 p.2 then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ v : V, Nat.choose D 2 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              let Cv : Finset (Fin Q) :=
                (Finset.univ.filter (fun e : E => v ∈ H.verts e)).image c
              have hCv_card : Cv.card = D := by
                rw [Finset.card_image_of_injOn]
                · exact hreg v
                · intro e₁ he₁ e₂ he₂ heq
                  by_contra hne_e
                  apply hac.1 e₁ e₂ hne_e _ heq
                  rw [Finset.not_disjoint_iff]
                  exact ⟨v, (Finset.mem_filter.1 he₁).2, (Finset.mem_filter.1 he₂).2⟩
              rw [← Finset.card_filter, ← hCv_card, ← Finset.card_powersetCard]
              refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin Q))) ?_ ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.1 hp with ⟨hpP, hvP⟩
                have hlt : p.1 < p.2 := (Finset.mem_filter.1 hpP).2
                rcases (Finset.mem_filter.1 hvP).2 with ⟨⟨e₁, hv1, hc1⟩, ⟨e₂, hv2, hc2⟩⟩
                refine Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
                intro col hcol
                rcases Finset.mem_insert.1 hcol with rfl | hcol2
                · exact Finset.mem_image.2 ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩, hc1⟩
                · rw [Finset.mem_singleton.1 hcol2]
                  exact Finset.mem_image.2 ⟨e₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2⟩, hc2⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₁).1).2
                have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₂).1).2
                have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin Q)) := by
                  rw [← heq]; simp
                have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin Q)) := by
                  rw [← heq]; simp
                rcases Finset.mem_insert.1 hmem1 with ha | ha <;>
                rcases Finset.mem_insert.1 hmem2 with hb | hb
                · exact absurd (ha.trans hb.symm) (ne_of_lt h1)
                · exact Prod.ext ha (Finset.mem_singleton.1 hb)
                · rw [Finset.mem_singleton.1 ha] at h1
                  rw [hb] at h1
                  exact absurd h1 (not_lt_of_gt h2)
                · have ha' := Finset.mem_singleton.1 ha
                  have hb' := Finset.mem_singleton.1 hb
                  exact absurd (ha'.trans hb'.symm) (ne_of_lt h1)
              · intro s hs
                rcases Finset.mem_powersetCard.1 hs with ⟨hsub, hcard2⟩
                obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard2
                have haC : a ∈ Cv := hsub (by simp)
                have hbC : b ∈ Cv := hsub (by simp)
                rcases Finset.mem_image.1 haC with ⟨ea, hea, hca⟩
                rcases Finset.mem_image.1 hbC with ⟨eb, heb, hcb⟩
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      ⟨ea, (Finset.mem_filter.1 hea).2, hca⟩,
                      ⟨eb, (Finset.mem_filter.1 heb).2, hcb⟩⟩⟩, rfl⟩
                · refine ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      ⟨eb, (Finset.mem_filter.1 heb).2, hcb⟩,
                      ⟨ea, (Finset.mem_filter.1 hea).2, hca⟩⟩⟩, Finset.pair_comm b a⟩
        _ = Fintype.card V * Nat.choose D 2 := by simp
    -- RHS sum = `(Q - 1) * |E|`
    have hrhs : ∑ p ∈ Pairs, Fintype.card (PairEdges c p.1 p.2) = (Q - 1) * Fintype.card E := by
      calc
        ∑ p ∈ Pairs, Fintype.card (PairEdges c p.1 p.2)
            = ∑ p ∈ Pairs, ∑ e : E, if c e = p.1 ∨ c e = p.2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Fintype.card_subtype, Finset.card_filter]
        _ = ∑ e : E, ∑ p ∈ Pairs, if c e = p.1 ∨ c e = p.2 then 1 else 0 := Finset.sum_comm
        _ = ∑ e : E, (Q - 1) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.card_filter]
              have hbij :
                  (Pairs.filter (fun p => c e = p.1 ∨ c e = p.2)).card =
                    ((Finset.univ : Finset (Fin Q)).erase (c e)).card := by
                refine Finset.card_bij
                  (fun p _ => if p.1 = c e then p.2 else p.1) ?_ ?_ ?_
                · intro p hp
                  rcases Finset.mem_filter.1 hp with ⟨hpP, hce⟩
                  have hlt : p.1 < p.2 := (Finset.mem_filter.1 hpP).2
                  split_ifs with h1
                  · exact Finset.mem_erase.2 ⟨ne_of_gt (h1 ▸ hlt), Finset.mem_univ _⟩
                  · have h2 : c e = p.2 := by
                      rcases hce with h | h
                      · exact absurd h.symm h1
                      · exact h
                    exact Finset.mem_erase.2 ⟨ne_of_lt (h2 ▸ hlt), Finset.mem_univ _⟩
                · intro p₁ hp₁ p₂ hp₂ heq
                  rcases Finset.mem_filter.1 hp₁ with ⟨hp₁P, hce₁⟩
                  rcases Finset.mem_filter.1 hp₂ with ⟨hp₂P, hce₂⟩
                  have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.1 hp₁P).2
                  have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.1 hp₂P).2
                  split_ifs at heq with h1 h2 h2
                  · exact Prod.ext (h1.trans h2.symm) heq
                  · exfalso
                    have hp22 : c e = p₂.2 := by rcases hce₂ with h | h; exact absurd h.symm h2; exact h
                    rw [← h1] at hp22
                    rw [← heq] at hlt₂
                    rw [← hp22] at hlt₂
                    exact lt_asymm hlt₁ hlt₂
                  · exfalso
                    have hp12 : c e = p₁.2 := by rcases hce₁ with h | h; exact absurd h.symm h1; exact h
                    rw [← h2] at hp12
                    rw [heq] at hlt₁
                    rw [← hp12] at hlt₁
                    exact lt_asymm hlt₁ hlt₂
                  · have hp12 : c e = p₁.2 := by rcases hce₁ with h | h; exact absurd h.symm h1; exact h
                    have hp22 : c e = p₂.2 := by rcases hce₂ with h | h; exact absurd h.symm h2; exact h
                    exact Prod.ext heq (hp12.symm.trans hp22)
                · intro col hcol
                  have hne_col : col ≠ c e := (Finset.mem_erase.1 hcol).1
                  rcases lt_or_gt_of_ne hne_col with hlt | hgt
                  · refine ⟨(col, c e), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
                      Or.inr rfl⟩, ?_⟩
                    simp [hne_col]
                  · refine ⟨(c e, col), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩,
                      Or.inl rfl⟩, ?_⟩
                    simp
              rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        _ = (Q - 1) * Fintype.card E := by simp [mul_comm]
    -- Double-counting `r * |E| = |V| * D`
    have hdouble : r * Fintype.card E = Fintype.card V * D := by
      calc
        r * Fintype.card E = ∑ e : E, (H.verts e).card := by simp [H.unif, mul_comm]
        _ = ∑ e : E, ∑ v : V, if v ∈ H.verts e then 1 else 0 := by
              refine Finset.sum_congr rfl fun e _ => by simp
        _ = ∑ v : V, ∑ e : E, if v ∈ H.verts e then 1 else 0 := Finset.sum_comm
        _ = ∑ v : V, H.deg v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [UniformHypergraph.deg]
        _ = Fintype.card V * D := by
              have hreg' : ∑ v : V, H.deg v = ∑ _ : V, D :=
                Finset.sum_congr rfl fun v _ => hreg v
              rw [hreg']
              simp
    have hstrict_nat : Fintype.card V * Nat.choose D 2 < (Q - 1) * Fintype.card E := by
      rw [hlhs, hrhs] at hsum_ineq
      omega
    have hQ_pos : 1 ≤ Q := by
      obtain ⟨v₀⟩ := hneV
      have hdeg_v0 : (Finset.univ.filter (fun e : E => v₀ ∈ H.verts e)).card = D := hreg v₀
      obtain ⟨e₀, _⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun e : E => v₀ ∈ H.verts e)).card)
      have := (c e₀).isLt
      omega
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hneV)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hstrict_real :
        (Fintype.card V : ℝ) * ((Nat.choose D 2 : ℕ) : ℝ) < ((Q - 1 : ℕ) : ℝ) * (Fintype.card E : ℝ) := by
      exact_mod_cast hstrict_nat
    have hchoose2 : ((Nat.choose D 2 : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ D * (D - 1) := Nat.even_mul_pred_self D |>.two_dvd
      have hcast : ((D * (D - 1) / 2 : ℕ) : ℝ) * 2 = ((D * (D - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel heven
      have hD1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D)]; simp
      push_cast at hcast
      rw [hD1] at hcast
      linarith
    have hE_real : (Fintype.card E : ℝ) = (Fintype.card V : ℝ) * (D : ℝ) / (r : ℝ) := by
      have hd : (r : ℝ) * (Fintype.card E : ℝ) = (Fintype.card V : ℝ) * (D : ℝ) := by
        exact_mod_cast hdouble
      field_simp [hr_pos.ne']
      linarith
    have hQ1 : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
      rw [Nat.cast_sub hQ_pos]; simp
    rw [hchoose2, hE_real, hQ1] at hstrict_real
    have hmul_pos : (0 : ℝ) < (Fintype.card V : ℝ) * (D : ℝ) / (r : ℝ) := by positivity
    have hrewrite :
        (Fintype.card V : ℝ) * ((D : ℝ) * ((D : ℝ) - 1) / 2) =
          ((r : ℝ) / 2 * ((D : ℝ) - 1)) * ((Fintype.card V : ℝ) * (D : ℝ) / (r : ℝ)) := by
      field_simp [hr_pos.ne']
    rw [hrewrite] at hstrict_real
    have hlt_Q1 : (r : ℝ) / 2 * ((D : ℝ) - 1) < (Q : ℝ) - 1 :=
      lt_of_mul_lt_mul_right hstrict_real hmul_pos.le
    linarith
  · intro r hr V E _ _ _ _ H hneV hreg _
    have hdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (H.verts e₁) (H.verts e₂) := by
      intro e₁ e₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hpair : ({e₁, e₂} : Finset E) ⊆ Finset.univ.filter (fun e : E => v ∈ H.verts e) := by
        intro e he
        rcases Finset.mem_insert.1 he with rfl | he2
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩
        · rw [Finset.mem_singleton.1 he2]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2⟩
      have hcard : 2 ≤ H.deg v := by
        have h2 : ({e₁, e₂} : Finset E).card = 2 := Finset.card_pair hne
        exact h2 ▸ Finset.card_le_card hpair
      have h1 := hreg v
      omega
    constructor
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro e₁ e₂ hne hnd
        exact absurd (hdisj e₁ e₂ hne) hnd
      · intro k hk cyc c₁ c₂
        exfalso
        have h01 : cyc.es ⟨0, by omega⟩ ≠ cyc.es ⟨1, by omega⟩ := fun h => by
          have := cyc.es_inj h; simp at this
        have hm : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        have hinc := cyc.inc_right ⟨0, by omega⟩
        simp only [hm] at hinc
        exact Finset.disjoint_left.1 (hdisj _ _ h01) hinc (cyc.inc_left ⟨1, by omega⟩)
    · intro c _
      obtain ⟨v₀⟩ := hneV
      have hdeg : (Finset.univ.filter (fun e : E => v₀ ∈ H.verts e)).card = 1 := hreg v₀
      obtain ⟨e₀, _⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun e : E => v₀ ∈ H.verts e)).card)
      exact Fin.elim0 (c e₀)

end CFJM.ColoringApps
