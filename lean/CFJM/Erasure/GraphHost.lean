import CFJM.Erasure.MomentEngine
import CFJM.Erasure.HyperHost
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Rev

/-! # Simple graph coloring hosts and indexed cycle witnesses -/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

/-! ## Section 1: Graph Neighborhoods, Endpoints, and Ground Balls -/

section GraphBalls

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- All edges of `G` incident to vertex `v`. -/
def graphEdgesAt (v : Fin n) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))

section Endpoints

omit [DecidableRel G.Adj]

/-- The endpoint of edge `e` opposite `v` (returns `v` when `v ∉ e`). -/
def graphOtherEnd (e : G.edgeSet) (v : Fin n) : Fin n :=
  if h : v ∈ (e : Sym2 (Fin n)) then Sym2.Mem.other h else v

lemma graphOtherEnd_mem {e : G.edgeSet} {v : Fin n} (hv : v ∈ (e : Sym2 (Fin n))) :
    graphOtherEnd G e v ∈ (e : Sym2 (Fin n)) := by
  simp only [graphOtherEnd, hv, ↓reduceDIte]
  exact Sym2.other_mem hv

lemma graphOtherEnd_eq_sym2 {e : G.edgeSet} {v : Fin n} (hv : v ∈ (e : Sym2 (Fin n))) :
    s(v, graphOtherEnd G e v) = (e : Sym2 (Fin n)) := by
  simp only [graphOtherEnd, hv, ↓reduceDIte]
  exact Sym2.other_spec hv

lemma graphOtherEnd_adj {e : G.edgeSet} {v : Fin n} (hv : v ∈ (e : Sym2 (Fin n))) :
    G.Adj v (graphOtherEnd G e v) := by
  rw [← G.mem_edgeSet, graphOtherEnd_eq_sym2 G hv]
  exact e.2

lemma graphOtherEnd_ne {e : G.edgeSet} {v : Fin n} (hv : v ∈ (e : Sym2 (Fin n))) :
    graphOtherEnd G e v ≠ v :=
  (graphOtherEnd_adj G hv).ne'

lemma graphOtherEnd_s (u v : Fin n) (h : G.Adj u v) :
    graphOtherEnd G ⟨s(u, v), h⟩ u = v := by
  exact Sym2.congr_right.1 (graphOtherEnd_eq_sym2 G (e := ⟨s(u, v), h⟩) (Sym2.mem_mk_left u v))

lemma graphEdge_unique_of_mem {u v : Fin n} (huv : u ≠ v) {e₁ e₂ : G.edgeSet}
    (hu1 : u ∈ (e₁ : Sym2 (Fin n))) (hv1 : v ∈ (e₁ : Sym2 (Fin n)))
    (hu2 : u ∈ (e₂ : Sym2 (Fin n))) (hv2 : v ∈ (e₂ : Sym2 (Fin n))) : e₁ = e₂ := by
  exact Subtype.ext (((Sym2.mem_and_mem_iff huv).1 ⟨hu1, hv1⟩).trans
    ((Sym2.mem_and_mem_iff huv).1 ⟨hu2, hv2⟩).symm)

end Endpoints

lemma card_graphEdgesAt_le {D : ℕ} (hdeg : G.maxDegree ≤ D) (v : Fin n) :
    (graphEdgesAt G v).card ≤ D := by
  have himg : (graphEdgesAt G v).image (fun e => graphOtherEnd G e v) ⊆ G.neighborFinset v := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨e, he, rfl⟩
    exact (G.mem_neighborFinset v _).2 (graphOtherEnd_adj G (Finset.mem_filter.1 he).2)
  have hinj : Set.InjOn (fun e => graphOtherEnd G e v) (graphEdgesAt G v : Set G.edgeSet) := by
    intro e₁ he₁ e₂ he₂ heq
    have hv1 : v ∈ (e₁ : Sym2 (Fin n)) := (Finset.mem_filter.1 he₁).2
    have hv2 : v ∈ (e₂ : Sym2 (Fin n)) := (Finset.mem_filter.1 he₂).2
    apply Subtype.ext
    change graphOtherEnd G e₁ v = graphOtherEnd G e₂ v at heq
    rw [← graphOtherEnd_eq_sym2 G hv1, ← graphOtherEnd_eq_sym2 G hv2, heq]
  calc (graphEdgesAt G v).card
      = ((graphEdgesAt G v).image (fun e => graphOtherEnd G e v)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card himg
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ D := (G.degree_le_maxDegree v).trans hdeg

/-- Vertices of `G` within graph distance `rad` of `u`. -/
def graphVertexBall (u : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u}
  | r + 1 =>
      let prev := graphVertexBall u r
      prev ∪ prev.biUnion fun v => G.neighborFinset v

/-- Edges of `G` having at least one endpoint in `graphVertexBall G u rad`. -/
def graphEdgeBall (u : Fin n) (rad : ℕ) : Finset G.edgeSet :=
  (graphVertexBall G u rad).biUnion fun v => graphEdgesAt G v

lemma self_mem_graphVertexBall (u : Fin n) (rad : ℕ) : u ∈ graphVertexBall G u rad := by
  induction rad with
  | zero => simp [graphVertexBall]
  | succ k ih => exact Finset.mem_union_left _ ih

lemma graphVertexBall_mono (u : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    graphVertexBall G u r₁ ⊆ graphVertexBall G u r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma graphEdgeBall_mono (u : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    graphEdgeBall G u r₁ ⊆ graphEdgeBall G u r₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (graphVertexBall_mono G u h)

lemma graphVertexBall_step {u v w : Fin n} {rad : ℕ}
    (hv : v ∈ graphVertexBall G u rad) (hvw : G.Adj v w) :
    w ∈ graphVertexBall G u (rad + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, (G.mem_neighborFinset v w).2 hvw⟩)

lemma graphVertexBall_step_edge {u v w : Fin n} {rad : ℕ} {e : G.edgeSet}
    (hv : v ∈ graphVertexBall G u rad) (hve : v ∈ (e : Sym2 (Fin n)))
    (hwe : w ∈ (e : Sym2 (Fin n))) : w ∈ graphVertexBall G u (rad + 1) := by
  by_cases hvw : v = w
  · subst hvw; exact graphVertexBall_mono G u (Nat.le_succ _) hv
  · have he := (Sym2.mem_and_mem_iff hvw).1 ⟨hve, hwe⟩
    exact graphVertexBall_step G hv (G.mem_edgeSet.1 (he ▸ e.property))

lemma graphVertexBall_trans {u v w : Fin n} {r₁ r₂ : ℕ}
    (hv : v ∈ graphVertexBall G u r₁) (hw : w ∈ graphVertexBall G v r₂) :
    w ∈ graphVertexBall G u (r₁ + r₂) := by
  induction r₂ generalizing w with
  | zero => simp only [graphVertexBall, Finset.mem_singleton] at hw; exact hw.symm ▸ hv
  | succ k ih =>
    rcases Finset.mem_union.1 hw with hw' | hw'
    · exact graphVertexBall_mono G u (by omega) (ih hw')
    · rcases Finset.mem_biUnion.1 hw' with ⟨z, hz, hzw⟩
      rw [show r₁ + (k + 1) = (r₁ + k) + 1 by omega]
      exact graphVertexBall_step G (ih hz) ((G.mem_neighborFinset z w).1 hzw)

lemma graphVertexBall_symm {u v : Fin n} {rad : ℕ}
    (hv : v ∈ graphVertexBall G u rad) : u ∈ graphVertexBall G v rad := by
  induction rad generalizing v with
  | zero => simp only [graphVertexBall, Finset.mem_singleton] at hv; subst hv; simp [graphVertexBall]
  | succ k ih =>
    rcases Finset.mem_union.1 hv with hv' | hv'
    · exact graphVertexBall_mono G v (Nat.le_succ _) (ih hv')
    · rcases Finset.mem_biUnion.1 hv' with ⟨z, hz, hzv⟩
      have h1 : z ∈ graphVertexBall G v 1 :=
        graphVertexBall_step G (self_mem_graphVertexBall G v 0) ((G.mem_neighborFinset z v).1 hzv).symm
      have h2 := graphVertexBall_trans G h1 (ih hz)
      rwa [show 1 + k = k + 1 by omega] at h2

lemma graphVertexBall_of_inter_graphEdgeBall {u v : Fin n} {r₁ r₂ : ℕ}
    (h : ¬ Disjoint (graphEdgeBall G u r₁) (graphEdgeBall G v r₂)) :
    v ∈ graphVertexBall G u (r₁ + r₂ + 1) := by
  rw [Finset.not_disjoint_iff] at h
  rcases h with ⟨e, heu, hev⟩
  rcases Finset.mem_biUnion.1 heu with ⟨x, hxu, hxe⟩
  rcases Finset.mem_biUnion.1 hev with ⟨y, hyv, hye⟩
  have hy_u := graphVertexBall_step_edge G hxu (Finset.mem_filter.1 hxe).2 (Finset.mem_filter.1 hye).2
  have hv_u := graphVertexBall_trans G hy_u (graphVertexBall_symm G hyv)
  rwa [show r₁ + 1 + r₂ = r₁ + r₂ + 1 by omega] at hv_u

lemma card_graphVertexBall_le {D : ℕ} (hdeg : G.maxDegree ≤ D) (u : Fin n) (rad : ℕ) :
    (graphVertexBall G u rad).card ≤ (D + 1) ^ rad := by
  induction rad with
  | zero => simp [graphVertexBall]
  | succ k ih =>
    have hsub : graphVertexBall G u (k + 1) ⊆
        (graphVertexBall G u k).biUnion fun v => insert v (G.neighborFinset v) := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw' | hw'
      · exact Finset.mem_biUnion.2 ⟨w, hw', Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_biUnion.1 hw' with ⟨v, hv, hvw⟩
        exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_insert_of_mem hvw⟩
    calc (graphVertexBall G u (k + 1)).card
        ≤ ∑ v ∈ graphVertexBall G u k, (insert v (G.neighborFinset v)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ graphVertexBall G u k, (D + 1) := Finset.sum_le_sum fun v _ =>
          (Finset.card_insert_le _ _).trans (by
            rw [G.card_neighborFinset_eq_degree v]
            exact Nat.add_le_add_right ((G.degree_le_maxDegree v).trans hdeg) 1)
      _ = (graphVertexBall G u k).card * (D + 1) := by simp
      _ ≤ (D + 1) ^ k * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = (D + 1) ^ (k + 1) := by rw [pow_succ]

omit [DecidableRel G.Adj] in
lemma sym2_toFinset_card_of_edge (e : G.edgeSet) : (e : Sym2 (Fin n)).toFinset.card = 2 := by
  exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)

end GraphBalls

/-! ## Section 2: Indexed Simple Paths, Cycles, and Walk Bridges -/

section GraphPathsCycles

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Indexed simple path of length `len` in `G`. -/
structure GraphPath (len : ℕ) where
  vs : Fin (len + 1) → Fin n
  es : Fin len → G.edgeSet
  vs_inj : Function.Injective vs
  edge_eq : ∀ i : Fin len, (es i : Sym2 (Fin n)) = s(vs i.castSucc, vs i.succ)

lemma GraphPath.adj {len : ℕ} (P : GraphPath G len) (i : Fin len) :
    G.Adj (P.vs i.castSucc) (P.vs i.succ) := by
  rw [← G.mem_edgeSet, ← P.edge_eq i]; exact (P.es i).2

lemma GraphPath.es_inj {len : ℕ} (P : GraphPath G len) : Function.Injective P.es := by
  intro i j hij
  have hs : s(P.vs i.castSucc, P.vs i.succ) = s(P.vs j.castSucc, P.vs j.succ) := by
    rw [← P.edge_eq i, ← P.edge_eq j, hij]
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective _ (P.vs_inj h1)
  · have ha := congrArg Fin.val (P.vs_inj h1)
    have hb := congrArg Fin.val (P.vs_inj h2)
    dsimp only [Fin.val_castSucc, Fin.val_succ] at ha hb
    omega

/-- Reverse an indexed simple path. -/
def GraphPath.reverse {len : ℕ} (P : GraphPath G len) : GraphPath G len where
  vs i := P.vs i.rev
  es i := P.es i.rev
  vs_inj := P.vs_inj.comp Fin.rev_injective
  edge_eq i := by
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (P.edge_eq i.rev).trans Sym2.eq_swap

/-- Successor in the cyclic order on the indices. -/
def graphNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma graphNext_add {k : ℕ} [NeZero k] (i : Fin k) : graphNext i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % k = (i.val + 1 % k) % k
  rw [Nat.add_mod_mod]

/-- Indexed simple cycle of length `k ≥ 3` in `G`. -/
structure GraphCycle (k : ℕ) where
  hk : 3 ≤ k
  vs : Fin k → Fin n
  es : Fin k → G.edgeSet
  vs_inj : Function.Injective vs
  edge_eq : ∀ i, (es i : Sym2 (Fin n)) = s(vs i, vs (graphNext i))

namespace GraphCycle

variable {G} {k : ℕ}

def idx (C : GraphCycle G k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ (by have := C.hk; omega)⟩

@[simp] lemma idx_val (C : GraphCycle G k) (i : Fin k) : C.idx i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma next_idx (C : GraphCycle G k) (t : ℕ) : graphNext (C.idx t) = C.idx (t+1) :=
  Fin.ext (Nat.mod_add_mod _ _ _)

lemma adj (C : GraphCycle G k) (i : Fin k) : G.Adj (C.vs i) (C.vs (graphNext i)) := by
  rw [← G.mem_edgeSet, ← C.edge_eq i]
  exact (C.es i).property

lemma es_inj (C : GraphCycle G k) : Function.Injective C.es := by
  intro i j h
  have hk := C.hk
  have hs := (C.edge_eq i).symm.trans ((congrArg Subtype.val h).trans (C.edge_eq j))
  rcases Sym2.eq_iff.1 hs with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact C.vs_inj h₁
  · have h₁ := congrArg Fin.val (C.vs_inj h₁)
    have h₂ := congrArg Fin.val (C.vs_inj h₂)
    dsimp [graphNext] at h₁ h₂
    have step (t : Fin k) : (t.val + 1) % k = if t.val + 1 < k then t.val + 1 else 0 := by
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [show t.val + 1 = k by omega, Nat.mod_self]
    rw [step j] at h₁
    rw [step i] at h₂
    split at h₁ <;> split at h₂ <;> omega

lemma edge_at (C : GraphCycle G k) (t : ℕ) :
    (C.es (C.idx t) : Sym2 (Fin n)) = s(C.vs (C.idx t), C.vs (C.idx (t+1))) := by
  rw [C.edge_eq, C.next_idx]

lemma adj_at (C : GraphCycle G k) (t : ℕ) : G.Adj (C.vs (C.idx t)) (C.vs (C.idx (t+1))) := by
  simpa only [C.next_idx] using C.adj (C.idx t)

end GraphCycle

def graphCycleRotate {k : ℕ} (C : GraphCycle G k) (s : Fin k) : GraphCycle G k := by
  letI : NeZero k := ⟨by have := C.hk; omega⟩
  exact {
    hk := C.hk
    vs := fun i => C.vs (s+i)
    es := fun i => C.es (s+i)
    vs_inj := fun _ _ h => add_left_cancel (C.vs_inj h)
    edge_eq := fun i => by rw [C.edge_eq]; simp only [graphNext_add, add_assoc]
  }

/-- Reverse direction while retaining the same zeroth edge. -/
def graphCycle_reverse {k : ℕ} (C : GraphCycle G k) : GraphCycle G k := by
  letI : NeZero k := ⟨by have := C.hk; omega⟩
  exact {
    hk := C.hk
    vs := fun i => C.vs (1-i)
    es := fun i => C.es (-i)
    vs_inj := fun _ _ h => sub_right_inj.mp (C.vs_inj h)
    edge_eq := fun i => by
      rw [C.edge_eq, Sym2.eq_swap (a := C.vs (-i)), graphNext_add, graphNext_add]
      rw [show -i + 1 = 1 - i by abel, show 1 - (i + 1) = -i by abel]
  }

section PathBalls

variable [DecidableRel G.Adj]

/-- The prefix to vertex index `i` uses exactly `i.val` steps. -/
lemma graphPath_vs_mem_ball {len : ℕ} (P : GraphPath G len) (i : Fin (len + 1)) :
    P.vs i ∈ graphVertexBall G (P.vs 0) i.1 := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact self_mem_graphVertexBall G _ 0
  | succ t ih =>
    exact graphVertexBall_step G (ih (by omega)) (P.adj G ⟨t, by omega⟩)

lemma graphPath_es_mem_ball {len : ℕ} (P : GraphPath G len) (i : Fin len) :
    P.es i ∈ graphEdgeBall G (P.vs 0) len :=
  Finset.mem_biUnion.2 ⟨P.vs i.castSucc,
    graphVertexBall_mono G _ (by omega) (graphPath_vs_mem_ball G P i.castSucc),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [P.edge_eq i]; simp⟩⟩

lemma graphCycle_vs_mem_ball {k : ℕ} (C : GraphCycle G k) (i : Fin k) :
    C.vs i ∈ graphVertexBall G (C.vs ⟨0, by have := C.hk; omega⟩) i.1 := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact self_mem_graphVertexBall G _ 0
  | succ t ih =>
    apply graphVertexBall_step G (ih (by omega))
    simpa only [GraphCycle.idx, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : t < k)]
      using C.adj_at t

lemma graphCycle_es_mem_ball {k : ℕ} (C : GraphCycle G k) {v : Fin n} {i₀ : Fin k}
    (hv : v ∈ (C.es i₀ : Sym2 (Fin n))) (i : Fin k) :
    C.es i ∈ graphEdgeBall G v k := by
  let : NeZero k := ⟨by have := C.hk; omega⟩
  let T := graphCycleRotate G C i₀
  have hroot : T.vs ⟨0, by have := C.hk; omega⟩ = C.vs i₀ := by
    have hz : (⟨0,by have := C.hk; omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod _).symm
    change C.vs (i₀ + ⟨0,_⟩) = _
    rw [hz,add_zero]
  have hbase := graphVertexBall_step_edge G (self_mem_graphVertexBall G v 0) hv
    (show C.vs i₀ ∈ (C.es i₀ : Sym2 (Fin n)) by rw [C.edge_eq]; simp)
  let j := i - i₀
  have hj : T.es j = C.es i := by
    change C.es (i₀ + (i - i₀)) = _
    congr 1
    abel
  have hball := graphCycle_vs_mem_ball G T j
  rw [hroot] at hball
  have hvertex := graphVertexBall_trans G hbase hball
  rw [← hj]
  exact Finset.mem_biUnion.2 ⟨T.vs j, graphVertexBall_mono G v (by have := j.isLt; omega) hvertex,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [T.edge_eq]; simp⟩⟩

end PathBalls

private def walkEdge {x y : Fin n} (w : G.Walk x y) (i : Fin w.length) : G.edgeSet :=
  ⟨s(w.getVert i.val, w.getVert (i.val+1)), w.adj_getVert_succ i.isLt⟩

private lemma walkEdge_mem {x y : Fin n} (w : G.Walk x y) (i : Fin w.length) :
    (walkEdge G w i : Sym2 (Fin n)) ∈ w.edges :=
  (w.mk_mem_edges_iff_exists).2 ⟨i.val, i.isLt, rfl⟩

private lemma walkEdge_covers {x y : Fin n} (w : G.Walk x y) (e : G.edgeSet)
    (he : (e : Sym2 (Fin n)) ∈ w.edges) : ∃ i, walkEdge G w i = e := by
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 he
  exact ⟨⟨j, by simpa only [w.length_edges] using hj⟩,
    Subtype.ext ((SimpleGraph.Walk.getElem_edges hj).symm.trans heq)⟩

/-- Convert a simple `G.Walk` path into a `GraphPath`. -/
lemma graphWalk_to_graphPath {x y : Fin n} {w : G.Walk x y} (hw : w.IsPath) :
    ∃ P : GraphPath G w.length,
      P.vs 0 = x ∧ P.vs ⟨w.length, Nat.lt_succ_self _⟩ = y ∧
      (∀ i : Fin w.length, (P.es i : Sym2 (Fin n)) ∈ w.edges) ∧
      (∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ w.edges → ∃ i : Fin w.length, P.es i = e) := by
  refine ⟨{
    vs := fun i => w.getVert i.1
    es := walkEdge G w
    vs_inj := fun i j h => Fin.ext (hw.getVert_injOn (show i.val ≤ w.length by omega)
      (show j.val ≤ w.length by omega) h)
    edge_eq := fun _ => rfl
  }, w.getVert_zero, w.getVert_length, walkEdge_mem G w, walkEdge_covers G w⟩

/-- Convert a simple `G.Walk` cycle into a `GraphCycle`. -/
lemma graphWalk_to_graphCycle {w₀ : Fin n} {p : G.Walk w₀ w₀} (hp : p.IsCycle) :
    ∃ C : GraphCycle G p.length,
      (∀ i : Fin p.length, C.vs i ∈ p.support) ∧
      (∀ v ∈ p.support, ∃ i : Fin p.length, C.vs i = v) ∧
      (∀ i : Fin p.length, (C.es i : Sym2 (Fin n)) ∈ p.edges) ∧
      (∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges → ∃ i : Fin p.length, C.es i = e) := by
  have hk : 3 ≤ p.length := hp.three_le_length
  have wrap (i : Fin p.length) : p.getVert (graphNext i).val = p.getVert (i.val+1) := by
    change p.getVert ((i.val+1) % p.length) = _
    by_cases h : i.val+1 < p.length
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i.val+1 = p.length by omega, Nat.mod_self, p.getVert_zero, p.getVert_length]
  refine ⟨{
    hk := hk
    vs := fun i => p.getVert i.val
    es := walkEdge G p
    vs_inj := fun i j h => Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length-1 by omega)
      (show j.val ≤ p.length-1 by omega) h)
    edge_eq := fun i => by unfold walkEdge; rw [wrap]
  }, fun i => p.getVert_mem_support i.val, ?_, walkEdge_mem G p, walkEdge_covers G p⟩
  intro v hv
  obtain ⟨t, htv, ht⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hv
  by_cases h : t < p.length
  · exact ⟨⟨t,h⟩, htv⟩
  · have hlast : t = p.length := by omega
    exact ⟨⟨0, by omega⟩, by simpa only [hlast, p.getVert_length, p.getVert_zero] using htv⟩

/-- In a proper partial coloring, any bichromatic `GraphCycle` has even length `≥ 4` and alternates. -/
lemma graphCycle_bichromatic_even_alt {N k : ℕ} {Φ : G.edgeSet → Option (Fin N)}
    (hprop : IsProperPartialGraphColoring G Φ) (C : GraphCycle G k) {c₁ c₂ : Fin N}
    (hcol : ∀ i : Fin k, Φ (C.es i) = some c₁ ∨ Φ (C.es i) = some c₂) :
    4 ≤ k ∧ Even k ∧ ∃ a b : Fin N, a ≠ b ∧ {a, b} = ({c₁, c₂} : Finset (Fin N)) ∧
      ∀ i : Fin k, Φ (C.es i) = some (if Even i.1 then a else b) := by
  have hk := C.hk
  have hadj_ne : ∀ i : Fin k, Φ (C.es i) ≠ Φ (C.es ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i heq
    have hne : i ≠ ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun h => by
      have hh := congrArg Fin.val h
      change i.val = (i.val + 1) % k at hh
      by_cases ht : i.val+1 < k
      · rw [Nat.mod_eq_of_lt ht] at hh; omega
      · rw [show i.val+1 = k by omega, Nat.mod_self] at hh; omega
    rcases hcol i with h | h <;> exact hprop _ _ (fun h' => hne (C.es_inj h'))
      ⟨C.vs (graphNext i),
        by rw [C.edge_eq i]; exact Sym2.mem_mk_right _ _,
        by rw [C.edge_eq]; exact Sym2.mem_mk_left _ _⟩ _ h (heq.symm.trans h)
  have hcne : c₁ ≠ c₂ := by
    intro h; subst h
    have h0 := hcol ⟨0, by omega⟩; have h1 := hcol ⟨1 % k, Nat.mod_lt _ (by omega)⟩
    simp only [or_self] at h0 h1
    exact hadj_ne ⟨0, by omega⟩ (h0.trans h1.symm)
  have hbuild : ∀ (a b : Fin N), a ≠ b → Φ (C.es ⟨0, by omega⟩) = some a →
      (∀ i : Fin k, Φ (C.es i) = some a ∨ Φ (C.es i) = some b) →
      Even k ∧ ∀ i : Fin k, Φ (C.es i) = some (if Even i.1 then a else b) := by
    intro a b _ h0 h2
    have halt : ∀ t : ℕ, ∀ ht : t < k, Φ (C.es ⟨t, ht⟩) = some (if Even t then a else b) := by
      intro t
      induction t with
      | zero => intro _; simpa using h0
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        have hne := hadj_ne ⟨s, by omega⟩
        have hmod : (s + 1) % k = s + 1 := Nat.mod_eq_of_lt hs
        simp only [hmod] at hne
        rcases h2 ⟨s + 1, hs⟩ with ha | hb
        · by_cases hev : Even s
          · simp only [hev, ↓reduceIte] at hprev; exact (hne (hprev.trans ha.symm)).elim
          · have hev' : Even (s + 1) := Nat.even_add_one.2 hev
            simp only [hev', ↓reduceIte]; exact ha
        · by_cases hev : Even s
          · have hev' : ¬ Even (s + 1) := fun h => (Nat.even_add_one.1 h) hev
            simp only [hev', ↓reduceIte]; exact hb
          · simp only [hev, ↓reduceIte] at hprev; exact (hne (hprev.trans hb.symm)).elim
    have hlast := halt (k - 1) (by omega)
    have hne := hadj_ne ⟨k - 1, by omega⟩
    have hmod : (k - 1 + 1) % k = 0 := by rw [show k - 1 + 1 = k by omega, Nat.mod_self]
    simp only [hmod] at hne
    have hev : Even k := by
      by_contra hodd
      have hp : Even (k - 1) := by
        rw [Nat.even_iff] at hodd ⊢
        omega
      simp only [hp, ↓reduceIte] at hlast
      exact hne (hlast.trans h0.symm)
    exact ⟨hev, fun i => halt i.1 i.2⟩
  rcases hcol ⟨0, by omega⟩ with h0 | h0
  · obtain ⟨hev, halt⟩ := hbuild c₁ c₂ hcne h0 hcol
    exact ⟨by obtain ⟨q, hq⟩ := hev; omega, hev, c₁, c₂, hcne, rfl, halt⟩
  · obtain ⟨hev, halt⟩ := hbuild c₂ c₁ hcne.symm h0 fun i => (hcol i).symm
    exact ⟨by obtain ⟨q, hq⟩ := hev; omega, hev, c₂, c₁, hcne.symm, Finset.pair_comm _ _, halt⟩

/-- In a proper partial coloring, any bichromatic `GraphPath` (`1 ≤ len`) alternates strictly. -/
lemma graphPath_bichromatic_alt {N len : ℕ} (hlen : 1 ≤ len) {Φ : G.edgeSet → Option (Fin N)}
    (hprop : IsProperPartialGraphColoring G Φ) (P : GraphPath G len) {c₁ c₂ : Fin N}
    (hcne : c₁ ≠ c₂) (hcol : ∀ i : Fin len, Φ (P.es i) = some c₁ ∨ Φ (P.es i) = some c₂) :
    ∃ a b : Fin N, a ≠ b ∧ (min a b, max a b) = (min c₁ c₂, max c₁ c₂) ∧
      ∀ i : Fin len, Φ (P.es i) = some (if Even i.1 then a else b) := by
  have hbuild : ∀ (a b : Fin N), Φ (P.es ⟨0, by omega⟩) = some a →
      (∀ i : Fin len, Φ (P.es i) = some a ∨ Φ (P.es i) = some b) →
      ∀ i : Fin len, Φ (P.es i) = some (if Even i.1 then a else b) := by
    intro a b h0 h2 ⟨t, ht⟩
    induction t with
    | zero => simpa using h0
    | succ s ih =>
      have hprev := ih (by omega)
      have hne : Φ (P.es ⟨s, by omega⟩) ≠ Φ (P.es ⟨s + 1, ht⟩) := fun heq =>
        hprop _ _ (fun h => by have := congrArg Fin.val (P.es_inj G h); dsimp only at this; omega)
          ⟨P.vs ⟨s + 1, by omega⟩, by rw [P.edge_eq]; simp, by rw [P.edge_eq]; simp⟩ _
          hprev (heq.symm.trans hprev)
      rcases h2 ⟨s + 1, ht⟩ with ha | hb
      · by_cases hev : Even s
        · simp only [hev, ↓reduceIte] at hprev; exact (hne (hprev.trans ha.symm)).elim
        · simp only [Nat.even_add_one.2 hev, ↓reduceIte]; exact ha
      · by_cases hev : Even s
        · simp only [show ¬ Even (s + 1) from fun h => (Nat.even_add_one.1 h) hev, ↓reduceIte]; exact hb
        · simp only [hev, ↓reduceIte] at hprev; exact (hne (hprev.trans hb.symm)).elim
  rcases hcol ⟨0, by omega⟩ with h0 | h0
  · exact ⟨c₁, c₂, hcne, rfl, hbuild c₁ c₂ h0 hcol⟩
  · exact ⟨c₂, c₁, hcne.symm, Prod.ext (min_comm _ _) (max_comm _ _),
      hbuild c₂ c₁ h0 fun i => (hcol i).symm⟩

end GraphPathsCycles

/-! ## Section 3: Rigid (3-Total-Color) Cycle Structure and Edge-Disjointness -/

section RigidCycles

/-- Period-3 vertex color template `(a, b, c, a, b, c, ...)`. -/
def cycle3Vert {N : ℕ} (a b c : Fin N) (t : ℕ) : Fin N :=
  if t % 3 = 0 then a else if t % 3 = 1 then b else c

/-- Period-3 forced edge color template `(c, a, b, c, a, b, ...)` for vertex colors `(a, b, c, ...)`. -/
def rigidCycleEdgeCol {N : ℕ} (a b c : Fin N) (t : ℕ) : Fin N :=
  if t % 3 = 0 then c else if t % 3 = 1 then a else b

/-- An indexed `GraphCycle` is rigid under `(φ, Φ)` if all its edges are colored and vertices +
edges together use at most 3 colors. -/
def IsRigidGraphCycle {n N : ℕ} (G : SimpleGraph (Fin n))
    (φ : Fin n → Fin N) (Φ : G.edgeSet → Option (Fin N)) {k : ℕ} (C : GraphCycle G k) : Prop :=
  (∀ i : Fin k, (Φ (C.es i)).isSome) ∧
  ∃ c₁ c₂ c₃ : Fin N,
    (∀ i : Fin k, φ (C.vs i) = c₁ ∨ φ (C.vs i) = c₂ ∨ φ (C.vs i) = c₃) ∧
    (∀ i : Fin k, Φ (C.es i) = some c₁ ∨ Φ (C.es i) = some c₂ ∨ Φ (C.es i) = some c₃)

lemma isOldRigidCycle_to_graphCycle {n N : ℕ} {G : SimpleGraph (Fin n)}
    {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)} {w₀ : Fin n} {p : G.Walk w₀ w₀}
    (hr : IsOldRigidCycle G φ Φ p) :
    ∃ C : GraphCycle G p.length, IsRigidGraphCycle G φ Φ C ∧
      (∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges → ∃ i : Fin p.length, C.es i = e) := by
  obtain ⟨C, hv_in, _, he_in, hrev⟩ := graphWalk_to_graphCycle G hr.1
  rcases hr.2.2 with ⟨c₁, c₂, c₃, hvc, hec⟩
  exact ⟨C, ⟨fun i => hr.2.1 _ (he_in i), c₁, c₂, c₃, fun i => hvc _ (hv_in i),
    fun i => hec _ (he_in i)⟩, hrev⟩


variable {n Q k : ℕ} {G : SimpleGraph (Fin n)}
  {φ : Fin n → Fin Q} {Φ : G.edgeSet → Option (Fin Q)}

/-- Vertex and edge colors differ at every colored incidence. -/
def GraphCompatible (G : SimpleGraph (Fin n)) (φ : Fin n → Fin Q)
    (Φ : G.edgeSet → Option (Fin Q)) : Prop :=
  ∀ (e : G.edgeSet) v c, v ∈ (e : Sym2 (Fin n)) → Φ e = some c → c ≠ φ v

private lemma third_color_unique {α : Type*} {p q r a b c d : α}
    (ha : a = p ∨ a = q ∨ a = r) (hb : b = p ∨ b = q ∨ b = r)
    (hc : c = p ∨ c = q ∨ c = r) (hd : d = p ∨ d = q ∨ d = r)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    c = d := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

lemma rigidGraphCycle_edge_uniquely_extends
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (C : GraphCycle G k) (hr : IsRigidGraphCycle G φ Φ C)
    (t : ℕ) :
    Φ (C.es (C.idx (t+1))) = some (φ (C.vs (C.idx t))) ∧
    Φ (C.es (C.idx t)) = some (φ (C.vs (C.idx (t+2)))) := by
  obtain ⟨hs, p, q, r, hv, he⟩ := hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs (C.idx t))
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs (C.idx (t+1)))
  have ha3 := he (C.idx t)
  have hb3 := he (C.idx (t+1))
  rw [ha] at ha3
  rw [hb] at hb3
  simp only [Option.some.injEq] at ha3 hb3
  have hl (s : ℕ) : C.vs (C.idx s) ∈ (C.es (C.idx s) : Sym2 (Fin n)) := by
    rw [C.edge_at]; exact Sym2.mem_mk_left _ _
  have hh (s : ℕ) : C.vs (C.idx (s+1)) ∈ (C.es (C.idx s) : Sym2 (Fin n)) := by
    rw [C.edge_at]; exact Sym2.mem_mk_right _ _
  have hv₀ := hφ _ _ (C.adj_at t)
  have hv₁ := hφ _ _ (C.adj_at (t+1))
  have ha₀ := hc _ _ _ (hl t) ha
  have ha₁ := hc _ _ _ (hh t) ha
  have hb₁ := hc _ _ _ (hl (t+1)) hb
  have hb₂ := hc _ _ _ (hh (t+1)) hb
  have hab : a ≠ b := by
    rintro rfl
    apply hp _ _ _ ⟨_, hh t, hl (t+1)⟩ _ ha hb
    intro h
    exact (C.adj_at t).ne (congrArg C.vs (C.es_inj h))
  have hfirst := third_color_unique (hv (C.idx (t+1))) ha3 hb3 (hv (C.idx t))
    ha₁.symm hb₁ hab.symm hv₀ ha₀.symm
  have hsecond := third_color_unique (hv (C.idx (t+1))) hb3 ha3 (hv (C.idx (t+2)))
    hb₁.symm ha₁ hab hv₁.symm hb₂.symm
  exact ⟨hb.trans (congrArg some hfirst), ha.trans (congrArg some hsecond)⟩

lemma rigidGraphCycle_structure
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (C : GraphCycle G k) (hr : IsRigidGraphCycle G φ Φ C) :
    let a := φ (C.vs (C.idx 0))
    let b := φ (C.vs (C.idx 1))
    let c := φ (C.vs (C.idx 2))
    3 ∣ k ∧ 3 ≤ k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ t, φ (C.vs (C.idx t)) = cycle3Vert a b c t) ∧
      (∀ t, Φ (C.es (C.idx t)) = some (rigidCycleEdgeCol a b c t)) := by
  let V := fun t => φ (C.vs (C.idx t))
  have step := rigidGraphCycle_edge_uniquely_extends hφ hp hc C hr
  have hthree (t : ℕ) : V (t+3) = V t :=
    Option.some.inj ((step (t+1)).2.symm.trans (step t).1)
  have period (t : ℕ) : V t = V (t % 3) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < 3
      · rw [Nat.mod_eq_of_lt ht]
      · have hsub : t - 3 + 3 = t := by omega
        calc V t = V (t-3) := hsub ▸ hthree (t-3)
             _ = V ((t-3) % 3) := ih (t-3) (by omega)
             _ = V (t % 3) := congrArg V (by omega)
  have vertex (t : ℕ) : V t = cycle3Vert (V 0) (V 1) (V 2) t := by
    rw [period t]
    unfold cycle3Vert
    split <;> rename_i h
    · rw [h]
    · split
      · rename_i h'; rw [h']
      · rw [show t % 3 = 2 by omega]
  have hab : V 0 ≠ V 1 := hφ _ _ (C.adj_at 0)
  have hbc : V 1 ≠ V 2 := hφ _ _ (C.adj_at 1)
  have hac : V 0 ≠ V 2 := (hc (C.es (C.idx 0)) _ _ (by rw [C.edge_at]; exact Sym2.mem_mk_left _ _)
    (step 0).2).symm
  have wrap : V k = V 0 := by simp only [V, GraphCycle.idx, Nat.mod_self, Nat.zero_mod]
  have hdiv : 3 ∣ k := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    have hval := (period k).symm.trans wrap
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with h₁ | h₂
    · exact hab (h₁ ▸ hval).symm
    · exact hac (h₂ ▸ hval).symm
  refine ⟨hdiv, C.hk, hab, hac, hbc, vertex, fun t => (step t).2.trans (congrArg some ?_)⟩
  change V (t+2) = rigidCycleEdgeCol (V 0) (V 1) (V 2) t
  rw [vertex (t+2)]
  unfold cycle3Vert rigidCycleEdgeCol
  split_ifs <;> first | rfl | omega

lemma rigidGraphCycle_forced_cols
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (C : GraphCycle G k) (hr : IsRigidGraphCycle G φ Φ C)
    {c : Fin Q} (hroot : Φ (C.es (C.idx 0)) = some c) (t : ℕ) :
    Φ (C.es (C.idx t)) =
      some (rigidCycleEdgeCol (φ (C.vs (C.idx 0))) (φ (C.vs (C.idx 1))) c t) := by
  have h := rigidGraphCycle_edge_uniquely_extends hφ hp hc C hr 0
  rw [Option.some.inj (hroot.symm.trans h.2)]
  exact (rigidGraphCycle_structure hφ hp hc C hr).2.2.2.2.2.2 t


private lemma rigid_continuation_in_cycle
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (C : GraphCycle G k) (hr : IsRigidGraphCycle G φ Φ C)
    (i : Fin k) {u v : Fin n} (he : (C.es i : Sym2 (Fin n)) = s(u,v)) :
    ∃ j, v ∈ (C.es j : Sym2 (Fin n)) ∧ Φ (C.es j) = some (φ u) := by
  have step := rigidGraphCycle_edge_uniquely_extends hφ hp hc C hr
  have h := C.edge_at i.val
  rw [C.idx_val, he] at h
  rcases Sym2.eq_iff.1 h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · refine ⟨C.idx (i.val+1), ?_, ?_⟩
    · rw [hv, C.edge_at]; exact Sym2.mem_mk_left _ _
    · simpa only [hu, C.idx_val] using (step i.val).1
  · let t := i.val + k - 1
    have hi : t + 1 = i.val + k := by have := C.hk; dsimp [t]; omega
    have hi₁ : C.idx (t+1) = i := by
      apply Fin.ext
      simp only [GraphCycle.idx, hi, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hi₂ : C.idx (t+2) = C.idx (i.val+1) := by
      apply Fin.ext
      change (t+2) % k = (i.val+1) % k
      rw [show t+2 = (i.val+1)+k by omega, Nat.add_mod_right]
    refine ⟨C.idx t, ?_, ?_⟩
    · rw [hv, C.edge_at, hi₁]; exact Sym2.mem_mk_right _ _
    · simpa only [hu, hi₂] using (step t).2

lemma rigidGraphCycle_mem_of_edge {k₁ k₂ : ℕ}
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ)
    (A : GraphCycle G k₁) (B : GraphCycle G k₂)
    (hA : IsRigidGraphCycle G φ Φ A) (hB : IsRigidGraphCycle G φ Φ B)
    {i : Fin k₁} {j : Fin k₂} (h : A.es i = B.es j) :
    Finset.univ.image (fun t => (A.es t, Φ (A.es t))) =
      Finset.univ.image (fun t => (B.es t, Φ (B.es t))) := by
  have cover {m l : ℕ} (X : GraphCycle G m) (Y : GraphCycle G l)
      (hx : IsRigidGraphCycle G φ Φ X) (hy : IsRigidGraphCycle G φ Φ Y)
      {a : Fin m} {b : Fin l} (hab : X.es a = Y.es b) (z : Fin m) : ∃ w, X.es z = Y.es w := by
    have next (t : ℕ) (w : Fin l) (hw : X.es (X.idx t) = Y.es w) :
        ∃ w', X.es (X.idx (t+1)) = Y.es w' := by
      obtain ⟨w', hinc, hcol⟩ := rigid_continuation_in_cycle hφ hp hc Y hy w
        ((congrArg Subtype.val hw.symm).trans (X.edge_at t))
      refine ⟨w', by
        by_contra hne
        exact hp _ _ hne ⟨_, by rw [X.edge_at]; exact Sym2.mem_mk_left _ _, hinc⟩ _
          (rigidGraphCycle_edge_uniquely_extends hφ hp hc X hx t).1 hcol⟩
    have walk (s : ℕ) : ∃ w, X.es (X.idx (a.val+s)) = Y.es w := by
      induction s with
      | zero => simpa only [Nat.add_zero, X.idx_val] using (show ∃ w, X.es a = Y.es w from ⟨b,hab⟩)
      | succ s ih => obtain ⟨w,hw⟩ := ih; exact next (a.val+s) w hw
    let d := z.val + m - a.val
    have hz : X.idx (a.val+d) = z := by
      apply Fin.ext
      change (a.val+d) % m = z.val
      rw [show a.val+d = z.val+m by dsimp [d]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
    simpa only [hz] using walk d
  apply Finset.Subset.antisymm
  · intro p hp'
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨w, hw⟩ := cover A B hA hB h t
    exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, by rw [hw]⟩
  · intro p hp'
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨w, hw⟩ := cover B A hB hA h.symm t
    exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, by rw [hw]⟩

lemma rigidGraphCycle_vertex_mod_three
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (C : GraphCycle G k) (hr : IsRigidGraphCycle G φ Φ C)
    (i : Fin k) : φ (C.vs i) = φ (C.vs ⟨i.val % 3,by have := C.hk; omega⟩) := by
  obtain ⟨_,_,_,_,_,hv,_⟩ := rigidGraphCycle_structure hφ hp hc C hr
  let j : Fin k := ⟨i.val % 3,by have := C.hk; omega⟩
  have h₁ := hv i.val
  have h₂ := hv j.val
  simp only [C.idx_val] at h₁ h₂
  change φ (C.vs i) = φ (C.vs j)
  rw [h₁,h₂]
  simp only [j,cycle3Vert,Nat.mod_mod]

lemma rigidGraphCycle_next_vertex_unique {k₁ k₂ : ℕ}
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (A : GraphCycle G k₁) (B : GraphCycle G k₂)
    (hA : IsRigidGraphCycle G φ Φ A) (hB : IsRigidGraphCycle G φ Φ B) (t s : ℕ)
    (hu : A.vs (A.idx t) = B.vs (B.idx s)) (hv : A.vs (A.idx (t+1)) = B.vs (B.idx (s+1))) :
    A.vs (A.idx (t+2)) = B.vs (B.idx (s+2)) := by
  have h₁ := (rigidGraphCycle_edge_uniquely_extends hφ hp hc A hA t).1
  have h₂ := (rigidGraphCycle_edge_uniquely_extends hφ hp hc B hB s).1
  have he : A.es (A.idx (t+1)) = B.es (B.idx (s+1)) := by
    by_contra hn
    exact hp _ _ hn ⟨A.vs (A.idx (t+1)),by rw [A.edge_at]; exact Sym2.mem_mk_left _ _,
      by rw [B.edge_at, hv]; exact Sym2.mem_mk_left _ _⟩ _ h₁ (hu.symm ▸ h₂)
  have h := congrArg Subtype.val he
  rw [A.edge_at,B.edge_at,hv] at h
  exact Sym2.congr_right.1 h

end RigidCycles

section WalkFamilies

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def graphOpenFam : ℕ → Fin n → Family (List G.edgeSet)
  | 0, _ => Family.one []
  | d+1, u => Family.branch (graphEdgesAt G u) fun e =>
      Family.mapVal (List.cons e) (graphOpenFam d (graphOtherEnd G e u))

def graphGapFam : ℕ → Fin n → Fin n → Family (List G.edgeSet)
  | 0, u, v => Family.guard (u = v) (Family.one [])
  | 1, u, v => if h : G.Adj u v then Family.one [⟨s(u,v),h⟩] else Family.empty
  | d+2, u, v => Family.branch (graphEdgesAt G u) fun e =>
      Family.mapVal (List.cons e) (graphGapFam (d+1) (graphOtherEnd G e u) v)

lemma graphOpenFam_length {d u es} (h : (graphOpenFam G d u).Has es) : es.length = d := by
  induction d generalizing u es with
  | zero => obtain rfl := Family.has_one_iff.1 h; rfl
  | succ d ih =>
    obtain ⟨e, _, he⟩ := Family.has_branch_iff.1 h
    obtain ⟨tl, ht, rfl⟩ := Family.has_mapVal_iff.1 he
    simp only [List.length_cons, ih ht]

lemma graphGapFam_length {d u v es} (h : (graphGapFam G d u v).Has es) : es.length = d := by
  induction d generalizing u es with
  | zero => obtain rfl := Family.has_one_iff.1 (Family.has_guard_iff.1 h).2; rfl
  | succ d ih =>
    cases d with
    | zero =>
      unfold graphGapFam at h
      split at h
      · obtain rfl := Family.has_one_iff.1 h; rfl
      · exact (Family.has_empty_iff h).elim
    | succ d =>
      obtain ⟨e, _, he⟩ := Family.has_branch_iff.1 h
      obtain ⟨tl, ht, rfl⟩ := Family.has_mapVal_iff.1 he
      simp only [List.length_cons, ih ht]

private lemma graphBranch_eval {α : Type} {D : ℕ} (hd : G.maxDegree ≤ D) (u : Fin n)
    (f : G.edgeSet → Family α) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ e ∈ graphEdgesAt G u, (f e).eval (fun _ => 1) ≤ B) :
    (Family.branch (graphEdgesAt G u) f).eval (fun _ => 1) ≤ B * D := by
  rw [Family.eval_branch]
  calc _ ≤ ∑ _e ∈ graphEdgesAt G u, B := Finset.sum_le_sum hf
       _ = B * (graphEdgesAt G u).card := by simp [mul_comm]
       _ ≤ B * D := mul_le_mul_of_nonneg_left (by exact_mod_cast card_graphEdgesAt_le G hd u) hB

lemma graphOpenFam_eval_one_le {D : ℕ} (hd : G.maxDegree ≤ D) (d : ℕ) (u : Fin n) :
    (graphOpenFam G d u).eval (fun _ => 1) ≤ (D : ℝ)^d := by
  induction d generalizing u with
  | zero => simp [graphOpenFam]
  | succ d ih =>
    rw [pow_succ]
    exact graphBranch_eval G hd u _ (by positivity) fun e _ => ih (graphOtherEnd G e u)

lemma graphGapFam_eval_one_le {D : ℕ} (hd : G.maxDegree ≤ D) {d : ℕ} (hd' : 1 ≤ d)
    (u v : Fin n) : (graphGapFam G d u v).eval (fun _ => 1) ≤ (D : ℝ)^(d-1) := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => unfold graphGapFam; split <;> simp
    | succ d =>
      change _ ≤ (D : ℝ)^(d+1)
      rw [pow_succ]
      exact graphBranch_eval G hd u _ (by positivity) fun e _ =>
        ih (by omega) (graphOtherEnd G e u)

private lemma chain_head {d : ℕ} (vs : Fin (d+2) → Fin n) (es : Fin (d+1) → G.edgeSet)
    (he : ∀ i : Fin (d+1), (es i : Sym2 (Fin n)) = s(vs i.castSucc,vs i.succ)) :
    es 0 ∈ graphEdgesAt G (vs 0) ∧ graphOtherEnd G (es 0) (vs 0) = vs 1 := by
  have h : (es 0 : Sym2 (Fin n)) = s(vs 0, vs 1) := he 0
  have hm : vs 0 ∈ (es 0 : Sym2 (Fin n)) := h.symm ▸ Sym2.mem_mk_left _ _
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,hm⟩,
    Sym2.congr_right.1 ((graphOtherEnd_eq_sym2 G hm).trans h)⟩

lemma graphOpenFam_has_of_chain {d : ℕ} (vs : Fin (d+1) → Fin n) (es : Fin d → G.edgeSet)
    (he : ∀ i, (es i : Sym2 (Fin n)) = s(vs i.castSucc,vs i.succ)) :
    (graphOpenFam G d (vs 0)).Has (List.ofFn es) := by
  induction d with
  | zero => simpa only [graphOpenFam, List.ofFn_zero] using Family.has_one ([] : List G.edgeSet)
  | succ d ih =>
    obtain ⟨hm, ho⟩ := chain_head G vs es he
    rw [List.ofFn_succ]
    apply Family.has_branch _ _ hm
    apply Family.has_mapVal
    rw [ho]
    exact ih (fun i => vs i.succ) (fun i => es i.succ) (fun i => he i.succ)

lemma graphGapFam_has_of_chain {d : ℕ} (vs : Fin (d+1) → Fin n) (es : Fin d → G.edgeSet)
    (he : ∀ i, (es i : Sym2 (Fin n)) = s(vs i.castSucc,vs i.succ)) :
    (graphGapFam G d (vs 0) (vs (Fin.last d))).Has (List.ofFn es) := by
  induction d with
  | zero => exact Family.has_guard rfl (by simpa only [List.ofFn_zero] using Family.has_one ([] : List G.edgeSet))
  | succ d ih =>
    cases d with
    | zero =>
      have h := he 0
      have ha : G.Adj (vs 0) (vs (Fin.last 1)) := G.mem_edgeSet.1 (h ▸ (es 0).property)
      simp only [graphGapFam, ha, ↓reduceDIte, Family.has_one_iff, List.ofFn_succ, List.ofFn_zero]
      exact congrArg (fun e => [e]) (Subtype.ext h.symm)
    | succ d =>
      obtain ⟨hm, ho⟩ := chain_head G vs es he
      rw [List.ofFn_succ]
      apply Family.has_branch _ _ hm
      apply Family.has_mapVal
      rw [ho]
      exact ih (fun i => vs i.succ) (fun i => es i.succ) (fun i => he i.succ)

def graphFillGapsFam : List (Fin n × Fin n × ℕ) → Family (List (List G.edgeSet))
  | [] => Family.one []
  | (u,v,d)::ss =>
    let gaps := graphGapFam G d u v
    Family.branch gaps.nodes fun i => Family.mapVal (List.cons (gaps.value i)) (graphFillGapsFam ss)

lemma graphFillGapsFam_has {ss : List (Fin n × Fin n × ℕ)} {ls : List (List G.edgeSet)} :
    (graphFillGapsFam G ss).Has ls ↔
      List.Forall₂ (fun (s : Fin n × Fin n × ℕ) l => (graphGapFam G s.2.2 s.1 s.2.1).Has l) ss ls := by
  induction ss generalizing ls with
  | nil => cases ls <;> simp [graphFillGapsFam, Family.has_one_iff]
  | cons s ss ih =>
    obtain ⟨u,v,d⟩ := s
    constructor
    · intro h
      obtain ⟨i, hi, h'⟩ := Family.has_branch_iff.1 h
      obtain ⟨tl, ht, rfl⟩ := Family.has_mapVal_iff.1 h'
      exact .cons ⟨i,hi,rfl⟩ (ih.1 ht)
    · intro h
      cases h with
      | cons h₁ ht =>
        obtain ⟨i,hi,rfl⟩ := h₁
        exact Family.has_branch _ _ hi (Family.has_mapVal _ (ih.2 ht))

lemma graphFillGapsFam_length {ss : List (Fin n × Fin n × ℕ)} {ls : List (List G.edgeSet)}
    (h : (graphFillGapsFam G ss).Has ls) :
    ls.map List.length = ss.map (fun s => s.2.2) := by
  have hp := (graphFillGapsFam_has G).1 h
  clear h
  induction hp with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, graphGapFam_length G h, ih]

lemma graphFillGapsFam_eval_one_le {D : ℕ} (hd : G.maxDegree ≤ D) (ss : List (Fin n × Fin n × ℕ)) :
    (graphFillGapsFam G ss).eval (fun _ => 1) ≤ (D : ℝ)^(sumGapLen ss-posGapCount ss) := by
  induction ss with
  | nil => simp [graphFillGapsFam, sumGapLen, posGapCount]
  | cons s ss ih =>
    obtain ⟨u,v,d⟩ := s
    have hg : (graphGapFam G d u v).eval (fun _ => 1) ≤ (D : ℝ)^(d-1) := by
      cases d with
      | zero => simp only [graphGapFam, Family.eval_guard, Family.eval_one]; split <;> norm_num
      | succ d => exact graphGapFam_eval_one_le G hd (by omega) u v
    have hm := mul_le_mul hg ih (Family.eval_nonneg _ (fun _ _ => zero_le_one)) (by positivity)
    have hexp : d-1 + (sumGapLen ss-posGapCount ss) =
        sumGapLen ((u,v,d)::ss) - posGapCount ((u,v,d)::ss) := by
      have := posGapCount_le_sumGapLen ss
      simp only [sumGapLen, posGapCount]
      split <;> omega
    rw [← hexp, pow_add]
    rw [graphFillGapsFam, Family.eval_branch]
    simp only [Family.eval_mapVal, Finset.sum_const, nsmul_eq_mul]
    simpa only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one] using hm

end WalkFamilies

section GraphColorHost

abbrev GraphRes {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) := G.edgeSet ⊕ (Fin n × Fin N)

abbrev GraphAssign {n N : ℕ} {G : SimpleGraph (Fin n)} (L' : G.edgeSet → Finset (Fin N)) :=
  {p : G.edgeSet × Fin N // p.2 ∈ L' p.1}

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N))

section Resources

omit [DecidableRel G.Adj]

def graphAssignRes (x : GraphAssign L') : Finset (GraphRes G N) :=
  insert (.inl x.val.1) (x.val.1.val.toFinset.image fun v => .inr (v,x.val.2))

@[simp] lemma graphAssignRes_inl {x : GraphAssign L'} {e : G.edgeSet} :
    Sum.inl e ∈ graphAssignRes G L' x ↔ e = x.val.1 := by simp [graphAssignRes]

@[simp] lemma graphAssignRes_inr {x : GraphAssign L'} {v : Fin n} {c : Fin N} :
    Sum.inr (v,c) ∈ graphAssignRes G L' x ↔ v ∈ (x.val.1 : Sym2 (Fin n)) ∧ x.val.2 = c := by
  simp [graphAssignRes]

lemma graphAssignRes_card (x : GraphAssign L') : (graphAssignRes G L' x).card = 3 := by
  unfold graphAssignRes
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (by
    intro a b h; exact (Prod.mk.inj (Sum.inr.inj h)).1), sym2_toFinset_card_of_edge]

end Resources

section ListedAssignments

variable {G}

/-- The assignments prescribed by a color sequence, restricted to the original lists. -/
def graphListSet (es : List G.edgeSet) (col : ℕ → Fin N) : Finset (GraphAssign L') :=
  Finset.univ.filter fun x => ∃ i : Fin es.length, es[i.val] = x.val.1 ∧ col i.val = x.val.2

def graphAltListSet (es : List G.edgeSet) (a b : Fin N) : Finset (GraphAssign L') :=
  graphListSet L' es fun t => if Even t then a else b

def graphRigidListSet (es : List G.edgeSet) (a b c : Fin N) : Finset (GraphAssign L') :=
  graphListSet L' es (rigidCycleEdgeCol a b c)

lemma graphListSet_mem {es : List G.edgeSet} {f : ℕ → Fin N} {x : GraphAssign L'} :
    x ∈ graphListSet L' es f ↔ ∃ i : Fin es.length, es[i.val] = x.val.1 ∧ f i.val = x.val.2 :=
  by simp [graphListSet]

lemma graphListSet_card_le (es : List G.edgeSet) (f : ℕ → Fin N) :
    (graphListSet L' es f).card ≤ es.length := by
  let s := graphListSet L' es f
  have pick (x : s) := (graphListSet_mem L').1 x.property
  have inj : Function.Injective (fun x : s => (pick x).choose) := by
    intro x y h
    have hx := (pick x).choose_spec
    have hy := (pick y).choose_spec
    change (pick x).choose = (pick y).choose at h
    rw [h] at hx
    exact Subtype.ext (Subtype.ext (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2)))
  simpa only [Fintype.card_coe, Fintype.card_fin, s] using Fintype.card_le_of_injective _ inj

lemma graphListSet_ofFn_mem {k : ℕ} (es : Fin k → G.edgeSet) (f : ℕ → Fin N)
    (x : GraphAssign L') :
    x ∈ graphListSet L' (List.ofFn es) f ↔ ∃ i : Fin k, es i = x.val.1 ∧ f i.val = x.val.2 := by
  rw [graphListSet_mem]
  constructor
  · rintro ⟨⟨i,hi⟩,he,hc⟩
    exact ⟨⟨i, by simpa using hi⟩, by simpa only [List.getElem_ofFn] using he, hc⟩
  · rintro ⟨⟨i,hi⟩,he,hc⟩
    exact ⟨⟨i, by simpa using hi⟩, by simpa only [List.getElem_ofFn] using he, hc⟩

lemma graphAltListSet_card_le (es : List G.edgeSet) (a b : Fin N) :
    (graphAltListSet L' es a b).card ≤ es.length := graphListSet_card_le L' es _

lemma graphRigidListSet_card_le (es : List G.edgeSet) (a b c : Fin N) :
    (graphRigidListSet L' es a b c).card ≤ es.length := graphListSet_card_le L' es _

lemma graphListSet_mem_edges {es : List G.edgeSet} {f : ℕ → Fin N} {x : GraphAssign L'}
    (h : x ∈ graphListSet L' es f) : x.val.1 ∈ es := by
  obtain ⟨i,he,_⟩ := (graphListSet_mem L').1 h
  exact he ▸ List.getElem_mem (n := i.val) i.isLt

lemma graphListSet_ofFn_subset {k : ℕ} (es : Fin k → G.edgeSet) (f : ℕ → Fin N)
    {C : Finset (GraphAssign L')}
    (h : ∀ i, ∀ hc : f i.val ∈ L' (es i), ⟨(es i,f i.val),hc⟩ ∈ C) :
    graphListSet L' (List.ofFn es) f ⊆ C := by
  intro x hx
  obtain ⟨i,he,hc⟩ := (graphListSet_ofFn_mem L' es f x).1 hx
  have hm : f i.val ∈ L' (es i) := by rw [he,hc]; exact x.property
  exact (show (⟨(es i,f i.val),hm⟩ : GraphAssign L') = x from Subtype.ext (Prod.ext he hc)) ▸ h i hm

lemma graphListSet_ofFn_card {k : ℕ} (es : Fin k → G.edgeSet) (f : ℕ → Fin N)
    (hi : Function.Injective es) (hl : ∀ i, f i.val ∈ L' (es i)) :
    (graphListSet L' (List.ofFn es) f).card = k := by
  let x (i : Fin k) : GraphAssign L' := ⟨(es i,f i.val),hl i⟩
  have inj : Function.Injective x := fun _ _ h =>
    hi (congrArg (fun a : GraphAssign L' => a.val.1) h)
  have heq : graphListSet L' (List.ofFn es) f = Finset.univ.image x := by
    ext y
    rw [graphListSet_ofFn_mem,Finset.mem_image]
    constructor
    · rintro ⟨i,he,hc⟩
      exact ⟨i,Finset.mem_univ _,Subtype.ext (Prod.ext he hc)⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨i,rfl,rfl⟩
  rw [heq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

end ListedAssignments

def GraphPattern {j : ℕ} (C : Finset (GraphAssign L')) (cyc : GraphCycle G j)
    (f : ℕ → Fin N) : Prop :=
  ∀ x, x ∈ C ↔ ∃ i, cyc.es i = x.val.1 ∧ f i.val = x.val.2

def graphRawConflicts (g : ℕ) (φ : Option (Fin n → Fin N)) : Finset (Finset (GraphAssign L')) :=
  Finset.univ.filter fun C =>
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (graphAssignRes G L' x) (graphAssignRes G L' y)) ∧
    ∃ cyc : GraphCycle G C.card,
      (4 ≤ C.card ∧ C.card ≤ g-2 ∧ Even C.card ∧ ∃ a b, a ≠ b ∧
        GraphPattern G L' C cyc (fun t => if Even t then a else b)) ∨
      (C.card < g ∧ 3 ∣ C.card ∧ ∃ ψ a b c, φ = some ψ ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (∀ i, ψ (cyc.vs i) = cycle3Vert a b c i.val) ∧
        GraphPattern G L' C cyc (rigidCycleEdgeCol a b c))

def graphColorHost (g : ℕ) (φ : Option (Fin n → Fin N)) :
    MatchingHostSpec (GraphRes G N) (GraphAssign L') where
  res := graphAssignRes G L'
  targets := Finset.univ.image Sum.inl
  conflicts := (graphRawConflicts G L' g φ).filter fun C =>
    ∀ S ∈ graphRawConflicts G L' g φ, S ⊆ C → S = C

def graphListHostParams (g : ℕ) : HostParams where
  s := 3
  hs := by decide
  ℓ := max 2 (g-2)
  hℓ := le_max_left _ _
  C₀ := 2
  hC₀ := by norm_num
  Γ := 2
  hΓ := by norm_num
  β := 1/2
  hβ0 := by norm_num
  hβ1 := by norm_num
  δ₀ := 1/8
  hδ₀0 := by norm_num
  hδ₀1 := by norm_num

def graphTotalHostParams (g : ℕ) : HostParams :=
  { graphListHostParams g with
    ℓ := max 2 (g-1), hℓ := le_max_left _ _, C₀ := 3, hC₀ := by norm_num,
    Γ := 4, hΓ := by norm_num }

lemma graphColorHost_isOneJob (g : ℕ) (φ : Option (Fin n → Fin N)) :
    (graphColorHost G L' g φ).IsOneJob := by
  intro x
  have he : ((graphAssignRes G L' x).filter (· ∈ (graphColorHost G L' g φ).targets)) =
      {Sum.inl x.val.1} := by
    ext r
    cases r <;> simp [graphColorHost, graphAssignRes]
  change ((graphAssignRes G L' x).filter _).card = 1
  rw [he, Finset.card_singleton]

lemma graphColorHost_list_isOneJob (g : ℕ) : (graphColorHost G L' g none).IsOneJob :=
  graphColorHost_isOneJob G L' g none

lemma graphColorHost_target_deg (g : ℕ) (φ : Option (Fin n → Fin N)) (e : G.edgeSet) :
    (graphColorHost G L' g φ).resDeg (.inl e) = (L' e).card := by
  apply Finset.card_bij (fun (x : GraphAssign L') _ => x.val.2)
  · intro x hx
    have he := (graphAssignRes_inl G L').1 (Finset.mem_filter.1 hx).2
    exact he.symm ▸ x.property
  · intro x hx y hy h
    have he := (graphAssignRes_inl G L').1 (Finset.mem_filter.1 hx).2
    have hf := (graphAssignRes_inl G L').1 (Finset.mem_filter.1 hy).2
    exact Subtype.ext (Prod.ext (he.symm.trans hf) h)
  · intro c hc
    exact ⟨⟨(e,c),hc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, rfl⟩

lemma graphColorHost_other_deg {D : ℕ} (hd : G.maxDegree ≤ D) (g : ℕ)
    (φ : Option (Fin n → Fin N)) (u : Fin n) (c : Fin N) :
    (graphColorHost G L' g φ).resDeg (.inr (u,c)) ≤ D := by
  apply le_trans _ (card_graphEdgesAt_le G hd u)
  apply Finset.card_le_card_of_injOn (fun x : GraphAssign L' => x.val.1)
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((graphAssignRes_inr G L').1 (Finset.mem_filter.1 hx).2).1⟩
  · intro x hx y hy h
    have h₁ := ((graphAssignRes_inr G L').1 (Finset.mem_filter.1 hx).2).2
    have h₂ := ((graphAssignRes_inr G L').1 (Finset.mem_filter.1 hy).2).2
    exact Subtype.ext (Prod.ext h (h₁.trans h₂.symm))

section InducedColor

omit [DecidableRel G.Adj]

variable {G}

/-- Choose a color from the assignments at the given edge. -/
def graphColoringOf (M : Finset (GraphAssign L')) (e : G.edgeSet) : Option (Fin N) :=
  let S := M.filter (fun x => x.val.1 = e)
  if h : S.Nonempty then some h.choose.val.2 else none

lemma graphColoringOf_mem {M : Finset (GraphAssign L')} {e : G.edgeSet} {c : Fin N}
    (h : graphColoringOf L' M e = some c) : ∃ hc : c ∈ L' e, ⟨(e,c),hc⟩ ∈ M := by
  dsimp only [graphColoringOf] at h
  split at h
  next hs =>
    obtain ⟨hm,he⟩ := Finset.mem_filter.1 hs.choose_spec
    have hcol := Option.some.inj h
    have hc : c ∈ L' e := he ▸ hcol ▸ hs.choose.property
    exact ⟨hc, (show hs.choose = ⟨(e,c),hc⟩ from Subtype.ext (Prod.ext he hcol)) ▸ hm⟩
  next => contradiction

end InducedColor

lemma graphColoringOf_eq_some_iff {g φ} {M : Finset (GraphAssign L')}
    (hM : (graphColorHost G L' g φ).IsMatching M) {e : G.edgeSet} {c : Fin N} :
    graphColoringOf L' M e = some c ↔ ∃ hc : c ∈ L' e, ⟨(e,c),hc⟩ ∈ M := by
  refine ⟨graphColoringOf_mem L', ?_⟩
  rintro ⟨hc, hm⟩
  let x : GraphAssign L' := ⟨(e,c),hc⟩
  have hs : (M.filter fun a => a.val.1 = e).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hm,rfl⟩⟩
  simp only [graphColoringOf, hs, ↓reduceDIte, Option.some.injEq]
  have hh := Finset.mem_filter.1 hs.choose_spec
  have heq : hs.choose = x := by
    by_contra hne
    exact Finset.disjoint_left.1 (hM _ hh.1 x hm hne)
      ((graphAssignRes_inl G L').2 hh.2.symm) ((graphAssignRes_inl G L').2 rfl)
  exact congrArg (fun z : GraphAssign L' => z.val.2) heq

lemma graphColoringOf_eq_none_iff {g φ} {M : Finset (GraphAssign L')} {e : G.edgeSet} :
    graphColoringOf L' M e = none ↔ Sum.inl e ∈ (graphColorHost G L' g φ).vac M := by
  simp only [MatchingHostSpec.vac, Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ∀ x ∈ M, Sum.inl e ∉ graphAssignRes G L' x
  simp only [graphAssignRes_inl]
  dsimp only [graphColoringOf]
  split
  next h =>
    have hh := Finset.mem_filter.1 h.choose_spec
    constructor
    · intro he; cases he
    · intro hn; exact (hn _ hh.1 hh.2.symm).elim
  next h =>
    exact ⟨fun _ x hx he => h ⟨x,Finset.mem_filter.2 ⟨hx,he.symm⟩⟩,fun _ => rfl⟩

lemma graphColoringOf_proper {g φ} {M : Finset (GraphAssign L')}
    (hM : (graphColorHost G L' g φ).IsMatching M) :
    IsProperPartialGraphColoring G (graphColoringOf L' M) := by
  rintro e f hef ⟨v,hv,hw⟩ c he hf
  obtain ⟨hc,hm⟩ := graphColoringOf_mem L' he
  obtain ⟨hc',hm'⟩ := graphColoringOf_mem L' hf
  have hd := hM _ hm _ hm' (fun h => hef (congrArg (fun x : GraphAssign L' => x.val.1) h))
  exact Finset.disjoint_left.1 hd ((graphAssignRes_inr G L').2 ⟨hv,rfl⟩)
    ((graphAssignRes_inr G L').2 ⟨hw,rfl⟩)

lemma graphColorHost_no_raw {g φ} {M C : Finset (GraphAssign L')}
    (hM : (graphColorHost G L' g φ).IsConflictFree M) (hC : C ∈ graphRawConflicts G L' g φ) :
    ¬ C ⊆ M := by
  intro hs
  let S := (graphRawConflicts G L' g φ).filter (· ⊆ C)
  have hS : S.Nonempty := ⟨C,Finset.mem_filter.2 ⟨hC,Finset.Subset.rfl⟩⟩
  obtain ⟨B,hB,hmin⟩ := S.exists_min_image Finset.card hS
  obtain ⟨hr,hsub⟩ := Finset.mem_filter.1 hB
  apply hM.2 B _ (hsub.trans hs)
  apply Finset.mem_filter.2
  exact ⟨hr, fun A ha hab => Finset.eq_of_subset_of_card_le hab
    (hmin A (Finset.mem_filter.2 ⟨ha,hab.trans hsub⟩))⟩

private lemma graphPattern_of_colored {g φ} {M : Finset (GraphAssign L')} {k : ℕ}
    (hm : (graphColorHost G L' g φ).IsMatching M) (T : GraphCycle G k) (col : ℕ → Fin N)
    (hf : ∀ i : Fin k, graphColoringOf L' M (T.es i) = some (col i.val)) :
    ∃ S ⊆ M, S.card = k ∧ GraphPattern G L' S T col := by
  have hall i := (graphColoringOf_eq_some_iff G L' hm).1 (hf i)
  let f (i : Fin k) : GraphAssign L' := ⟨(T.es i,col i.val),(hall i).choose⟩
  have hi : Function.Injective f := fun _ _ h => T.es_inj (congrArg (fun x : GraphAssign L' => x.val.1) h)
  refine ⟨Finset.univ.image f, ?_, by simp [Finset.card_image_of_injective _ hi], ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hx
    exact (hall i).choose_spec
  · intro x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun i => ⟨fun h => ⟨congrArg (fun z : GraphAssign L' => z.val.1) h,
      congrArg (fun z : GraphAssign L' => z.val.2) h⟩,
      fun h => Subtype.ext (Prod.ext h.1 h.2)⟩

lemma graphColoringOf_no_short_alt_cycle {g φ} {M : Finset (GraphAssign L')}
    (hm : (graphColorHost G L' g φ).IsConflictFree M)
    {w : Fin n} (p : G.Walk w w) (a b : Fin N) (hlen : p.length ≤ g-2) :
    ¬ IsOldBichromaticCycle G (graphColoringOf L' M) p a b := by
  rintro ⟨hp,hcol⟩
  obtain ⟨T,_,_,he,_⟩ := graphWalk_to_graphCycle G hp
  obtain ⟨h4,hev,c,d,hcd,_,halt⟩ := graphCycle_bichromatic_even_alt G
    (graphColoringOf_proper G L' hm.1) T (fun i => hcol _ (he i))
  obtain ⟨S,hs,hcard,hpat⟩ := graphPattern_of_colored G L' hm.1 T
    (fun t => if Even t then c else d) halt
  apply graphColorHost_no_raw G L' hm _ hs
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _, fun x hx y hy => hm.1 x (hs hx) y (hs hy), ?_⟩
  rw [hcard]
  exact ⟨T, Or.inl ⟨h4,hlen,hev,c,d,hcd,hpat⟩⟩

lemma graphColoringOf_no_short_rigid_cycle {g : ℕ} {φ : Fin n → Fin N}
    {M : Finset (GraphAssign L')} (hm : (graphColorHost G L' g (some φ)).IsConflictFree M)
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hL : ∀ e c, c ∈ L' e → ∀ v ∈ (e : Sym2 (Fin n)), c ≠ φ v)
    {w : Fin n} (p : G.Walk w w) (hlen : p.length < g) :
    ¬ IsOldRigidCycle G φ (graphColoringOf L' M) p := by
  intro hr
  obtain ⟨T,ht,_⟩ := isOldRigidCycle_to_graphCycle hr
  have hc : GraphCompatible G φ (graphColoringOf L' M) :=
    fun e v c hv h => hL e c (graphColoringOf_mem L' h).choose v hv
  obtain ⟨hd,_,hab,hac,hbc,hv,he⟩ :=
    rigidGraphCycle_structure hφ (graphColoringOf_proper G L' hm.1) hc T ht
  obtain ⟨S,hs,hcard,hpat⟩ := graphPattern_of_colored G L' hm.1 T _
    (fun i => by simpa only [T.idx_val] using he i.val)
  apply graphColorHost_no_raw G L' hm _ hs
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _, fun x hx y hy => hm.1 x (hs hx) y (hs hy), ?_⟩
  rw [hcard]
  exact ⟨T,Or.inr ⟨hlen,hd,φ,_,_,_,rfl,hab,hac,hbc,
    fun i => by simpa only [T.idx_val] using hv i.val,hpat⟩⟩


lemma graphColorHost_codeg_le (g : ℕ) (φ : Option (Fin n → Fin N)) (u v : GraphRes G N)
    (huv : u ≠ v) : (graphColorHost G L' g φ).codeg u v ≤ 1 := by
  apply Finset.card_le_one.2
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := (Finset.mem_filter.1 hx).2
  obtain ⟨hy₁,hy₂⟩ := (Finset.mem_filter.1 hy).2
  change u ∈ graphAssignRes G L' x at hx₁
  change u ∈ graphAssignRes G L' y at hy₁
  change v ∈ graphAssignRes G L' x at hx₂
  change v ∈ graphAssignRes G L' y at hy₂
  rcases u with e | ⟨a,c⟩ <;> rcases v with f | ⟨b,d⟩
  · simp only [graphAssignRes_inl] at hx₁ hx₂
    exact (huv (congrArg Sum.inl (hx₁.trans hx₂.symm))).elim
  · simp only [graphAssignRes_inl, graphAssignRes_inr] at hx₁ hx₂ hy₁ hy₂
    exact Subtype.ext (Prod.ext (hx₁.symm.trans hy₁) (hx₂.2.trans hy₂.2.symm))
  · simp only [graphAssignRes_inl, graphAssignRes_inr] at hx₁ hx₂ hy₁ hy₂
    exact Subtype.ext (Prod.ext (hx₂.symm.trans hy₂) (hx₁.2.trans hy₁.2.symm))
  · simp only [graphAssignRes_inr] at hx₁ hx₂ hy₁ hy₂
    have hab : a ≠ b := fun h => huv (congrArg Sum.inr (Prod.ext h (hx₁.2.symm.trans hx₂.2)))
    exact Subtype.ext (Prod.ext (graphEdge_unique_of_mem G hab hx₁.1 hx₂.1 hy₁.1 hy₂.1)
      (hx₁.2.trans hy₁.2.symm))

omit [DecidableRel G.Adj] in
lemma graphTotal_list_card [DecidableRel G.Adj] {φ : Fin n → Fin N} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (e : G.edgeSet) :
    (Finset.univ.filter (fun c : Fin N => ∀ v ∈ (e : Sym2 (Fin n)), c ≠ φ v)).card = N-2 := by
  let u := e.val.out.1
  let v := e.val.out.2
  have he : s(u,v) = e.val := Sym2.mk_fst_out_snd_out _
  have hn := hφ u v (G.mem_edgeSet.1 (he.symm ▸ e.property))
  have hs : (Finset.univ.filter fun c : Fin N => ∀ w ∈ e.val, c ≠ φ w) =
      Finset.univ \ {φ u,φ v} := by
    ext c
    rw [Finset.mem_filter,Finset.mem_sdiff]
    simp only [Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,not_or]
    rw [← he,Sym2.ball]
  rw [hs, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hn]

lemma graphTotal_target_degree_lower {Q : ℕ} (hq : 16 ≤ Q) :
    (1-(1/8 : ℝ)) * Q ≤ ((Q-2 : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega : 2 ≤ Q)]
  have h : (16 : ℝ) ≤ Q := by exact_mod_cast hq
  push_cast
  linarith

lemma graphList_safe_sum {α : ℝ} (ha : 1 < α) (g : ℕ) :
    ∑ j ∈ Finset.Icc 3 (graphListHostParams g).ℓ,
      (if Even j then (1 : ℝ) else 0) * (α⁻¹)^(j-2) ≤ 1/(α-1) := by
  refine le_trans ?_ (sum_inv_pow_le_inv_sub_one ha (graphListHostParams g).ℓ)
  apply Finset.sum_le_sum
  intro j _
  have ha0 : 0 ≤ α := by linarith
  split
  · rw [one_mul]
  · rw [zero_mul]; exact pow_nonneg (inv_nonneg.mpr ha0) _

lemma safeChoice_props {g : ℕ} {M : Finset (GraphAssign L')} {e : G.edgeSet}
    {x : GraphAssign L'} (hx : x ∈ (graphColorHost G L' g none).safeChoices M (.inl e)) :
    x.val.1 = e ∧ x.val.2 ∈ L' e ∧
    IsColorMissingAtEnds G (graphColoringOf L' M) e x.val.2 ∧
    ∀ (w : Fin n) (p : G.Walk w w) (a : Fin N), p.IsCycle → p.length ≤ g-2 →
      (e : Sym2 (Fin n)) ∈ p.edges → a ≠ x.val.2 →
      ¬ (∀ f : G.edgeSet, (f : Sym2 (Fin n)) ∈ p.edges → f ≠ e →
        graphColoringOf L' M f = some a ∨ graphColoringOf L' M f = some x.val.2) := by
  let H := graphColorHost G L' g none
  let M' := insert x (H.removeJob M (.inl e))
  obtain ⟨hat, hs⟩ := Finset.mem_filter.1 hx
  have hxe := ((graphAssignRes_inl G L').1 (Finset.mem_filter.1 hat).2).symm
  have legal : H.IsConflictFree M' := hs
  have hroot : graphColoringOf L' M' e = some x.val.2 := by
    apply (graphColoringOf_eq_some_iff G L' legal.1).2
    exact hxe ▸ (show ∃ h : x.val.2 ∈ L' x.val.1, ⟨(x.val.1,x.val.2),h⟩ ∈ M' from
      ⟨x.property, Finset.mem_insert_self _ _⟩)
  have keep {f : G.edgeSet} (hf : f ≠ e) {c : Fin N} (h : graphColoringOf L' M f = some c) :
      graphColoringOf L' M' f = some c := by
    obtain ⟨hc,hm⟩ := graphColoringOf_mem L' h
    apply (graphColoringOf_eq_some_iff G L' legal.1).2
    exact ⟨hc, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hm,fun hr =>
      hf ((graphAssignRes_inl G L').1 hr).symm⟩)⟩
  refine ⟨hxe,hxe ▸ x.property,?_,?_⟩
  · intro f hf hv hcol
    exact graphColoringOf_proper G L' legal.1 e f hf.symm hv _ hroot (keep hf hcol)
  · intro w p a hp hlen _ _ hall
    apply graphColoringOf_no_short_alt_cycle G L' legal p a x.val.2 hlen
    refine ⟨hp,fun f hf => ?_⟩
    by_cases hfe : f = e
    · exact Or.inr (hfe.symm ▸ hroot)
    · exact (hall f hf hfe).imp (keep hfe) (keep hfe)

lemma graphConflict_geometry {g φ} {S : Finset (GraphAssign L')}
    (h : S ∈ (graphColorHost G L' g φ).conflicts) :
    S.card ≤ g ∧ ∃ T : GraphCycle G S.card, ∀ x ∈ S, ∃ i, T.es i = x.val.1 := by
  obtain ⟨_,T,hT⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2
  rcases hT with ⟨_,hg,_,a,b,_,hp⟩ | ⟨hg,_,ψ,a,b,c,_,_,_,_,_,hp⟩
  all_goals
    exact ⟨by omega,T,fun x hx => ((hp x).1 hx).imp fun _ h' => h'.1⟩

lemma graphAssignAdj_ground {g φ} {x y : GraphAssign L'} {v : Fin n} {r : ℕ}
    (hx : x.val.1 ∈ graphEdgeBall G v r)
    (hy : (graphColorHost G L' g φ).AssignAdj x y) :
    y.val.1 ∈ graphEdgeBall G v (r + max 1 g) := by
  obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.1 hx
  have hxu := (Finset.mem_filter.1 he).2
  rcases hy with hd | ⟨C,hC,hxC,hyC⟩
  · obtain ⟨s,hs,hs'⟩ := Finset.not_disjoint_iff.1 hd
    rcases s with f | ⟨w,c⟩
    · have hf := ((graphAssignRes_inl G L').1 hs).symm.trans ((graphAssignRes_inl G L').1 hs')
      exact hf ▸ graphEdgeBall_mono G v (by omega) hx
    · have h₁ := ((graphAssignRes_inr G L').1 hs).1
      have h₂ := ((graphAssignRes_inr G L').1 hs').1
      have hw := graphVertexBall_step_edge G hu hxu h₁
      exact Finset.mem_biUnion.2 ⟨w,graphVertexBall_mono G v (by omega) hw,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,h₂⟩⟩
  · obtain ⟨hg,T,ht⟩ := graphConflict_geometry G L' hC
    obtain ⟨i,hi⟩ := ht _ hxC
    obtain ⟨j,hj⟩ := ht _ hyC
    have hball := graphCycle_es_mem_ball G T (hi.symm ▸ hxu) j
    obtain ⟨w,hw,hwe⟩ := Finset.mem_biUnion.1 hball
    exact hj ▸ Finset.mem_biUnion.2 ⟨w,graphVertexBall_mono G v (by omega)
      (graphVertexBall_trans G hu hw),hwe⟩

lemma graphColorHost_assignBall_sub_edgeBall {g φ} {u : Fin n} {rad rLoc : ℕ}
    {x y : GraphAssign L'} (hx : x.val.1 ∈ graphEdgeBall G u rad)
    (hy : y ∈ (graphColorHost G L' g φ).assignBall x rLoc) :
    y.val.1 ∈ graphEdgeBall G u (rad + (2*g+2)*rLoc) := by
  induction rLoc generalizing y with
  | zero =>
    have h := Finset.mem_singleton.1 hy
    simpa only [h, Nat.mul_zero, Nat.add_zero] using hx
  | succ r ih =>
    rw [Nat.mul_succ]
    rcases Finset.mem_union.1 hy with h | h
    · exact graphEdgeBall_mono G u (by omega) (ih h)
    · obtain ⟨z,hz,hy'⟩ := (Finset.mem_filter.1 h).2
      exact graphEdgeBall_mono G u (by omega) (graphAssignAdj_ground G L' (ih hz) hy')

/-- Assignment support ball: all assignments whose edge lies in
`graphEdgeBall G v rad`. -/
def graphAssignBall (v : Fin n) (rad : ℕ) : Finset (GraphAssign L') :=
  Finset.univ.filter fun x => x.1.1 ∈ graphEdgeBall G v rad

lemma graphAssignBall_mono (v : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    graphAssignBall G L' v r₁ ⊆ graphAssignBall G L' v r₂ := by
  intro x hx
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    graphEdgeBall_mono G v h (Finset.mem_filter.1 hx).2⟩

/-- If tapes agree on `graphAssignBall G L' v (rad + (2 * g + 2) * rLoc)`, then the resulting
edge colorings agree on every edge in `graphEdgeBall G v rad`. -/
lemma graphColoringOf_eq_on_ball_of_agree
    {Tape : GraphAssign L' → Type} {g rLoc rad : ℕ} {φ : Option (Fin n → Fin N)}
    (M : (∀ x, Tape x) → Finset (GraphAssign L'))
    (hdep : ∀ x : GraphAssign L',
      EventDependsOn {ω | x ∈ M ω} ((graphColorHost G L' g φ).assignBall x rLoc))
    {v : Fin n} {ω₁ ω₂ : ∀ x, Tape x}
    (hagree : ∀ y ∈ graphAssignBall G L' v (rad + (2 * g + 2) * rLoc), ω₁ y = ω₂ y)
    {e : G.edgeSet} (he : e ∈ graphEdgeBall G v rad) :
    graphColoringOf L' (M ω₁) e = graphColoringOf L' (M ω₂) e := by
  have hfilt : (M ω₁).filter (fun x => x.1.1 = e) = (M ω₂).filter (fun x => x.1.1 = e) := by
    ext x
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hxM, hxe⟩ <;> refine ⟨?_, hxe⟩
    · exact (hdep x ω₁ ω₂ (fun y hy => hagree y (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        graphColorHost_assignBall_sub_edgeBall G L' (hxe.symm ▸ he) hy⟩))).1 hxM
    · exact (hdep x ω₁ ω₂ (fun y hy => hagree y (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        graphColorHost_assignBall_sub_edgeBall G L' (hxe.symm ▸ he) hy⟩))).2 hxM
  unfold graphColoringOf
  simp only [hfilt]

/-- Any event determined by `graphColoringOf L' (M ω)` on `graphEdgeBall G v rad` depends only
on the tape coordinates in `graphAssignBall G L' v (rad + (2 * g + 2) * rLoc)`. -/
lemma graph_eventDependsOn_of_ball
    {Tape : GraphAssign L' → Type} {g rLoc rad : ℕ} {φ : Option (Fin n → Fin N)}
    (M : (∀ x, Tape x) → Finset (GraphAssign L'))
    (hdep : ∀ x : GraphAssign L',
      EventDependsOn {ω | x ∈ M ω} ((graphColorHost G L' g φ).assignBall x rLoc))
    {v : Fin n} (P : (G.edgeSet → Option (Fin N)) → Prop)
    (hP : ∀ Φ₁ Φ₂ : G.edgeSet → Option (Fin N),
      (∀ e ∈ graphEdgeBall G v rad, Φ₁ e = Φ₂ e) → (P Φ₁ ↔ P Φ₂)) :
    EventDependsOn {ω | P (graphColoringOf L' (M ω))}
      (graphAssignBall G L' v (rad + (2 * g + 2) * rLoc)) := by
  intro ω₁ ω₂ hagree
  exact hP _ _ fun e he => graphColoringOf_eq_on_ball_of_agree G L' M hdep hagree he

/-- Dependency-graph degree bound for vertex-indexed `graphAssignBall G L' · R_ball` supports. -/
lemma graphAssignBall_depDeg_le {D : ℕ} (hdeg : G.maxDegree ≤ D) (R_ball : ℕ) (v : Fin n) :
    (Finset.univ.filter fun u : Fin n =>
      u ≠ v ∧ ¬ Disjoint (graphAssignBall G L' v R_ball) (graphAssignBall G L' u R_ball)).card ≤
      (D + 1) ^ (2 * R_ball + 1) := by
  have hsub : (Finset.univ.filter fun u : Fin n =>
      u ≠ v ∧ ¬ Disjoint (graphAssignBall G L' v R_ball) (graphAssignBall G L' u R_ball)) ⊆
      graphVertexBall G v (2 * R_ball + 1) := by
    intro u hu
    rcases (Finset.mem_filter.1 hu).2 with ⟨_, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxv, hxu⟩
    have hndE : ¬ Disjoint (graphEdgeBall G v R_ball) (graphEdgeBall G u R_ball) :=
      Finset.not_disjoint_iff.2 ⟨x.1.1, (Finset.mem_filter.1 hxv).2, (Finset.mem_filter.1 hxu).2⟩
    have hmem := graphVertexBall_of_inter_graphEdgeBall G hndE
    rwa [show R_ball + R_ball + 1 = 2 * R_ball + 1 by omega] at hmem
  exact (Finset.card_le_card hsub).trans (card_graphVertexBall_le G hdeg v (2 * R_ball + 1))

lemma graph_init_blankDeg_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {D Q g R : ℕ} {φ : Option (Fin n → Fin N)} {ξ ζ ω₀ κ : ℝ}
    (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hd : G.maxDegree ≤ D) (hDQ : D ≤ Q)
    (hL : ∀ e, Q-2 ≤ (L' e).card ∧ (L' e).card ≤ Q)
    (M : ℕ → Ω → Finset (GraphAssign L'))
    (htraj : ∀ U : Finset (GraphRes G N), U.card ≤ D →
      μ.probOf {ω | ∃ i ≤ R, (ζ+ω₀)*(D : ℝ) <
        |((U \ (graphColorHost G L' g φ).vac (M i ω)).card : ℝ) -
          ((i : ℝ)*(1-ξ)/(R : ℝ)) * ∑ u ∈ U, ((graphColorHost G L' g φ).resDeg u : ℝ)/Q|} ≤
        Real.exp (-(D : ℝ)^κ))
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (v : Fin n) :
    μ.probOf {ω | (ξ+ζ+ω₀)*(D : ℝ)+2 < (graphBlankDeg G (graphColoringOf L' (M R ω)) v : ℝ)} ≤
      Real.exp (-(D : ℝ)^κ) := by
  let H := graphColorHost G L' g φ
  let U : Finset (GraphRes G N) := (graphEdgesAt G v).image Sum.inl
  have hu : U.card ≤ D := by
    rw [show U.card = (graphEdgesAt G v).card from Finset.card_image_of_injective _ Sum.inl_injective]
    exact card_graphEdgesAt_le G hd v
  have hu' : (U.card : ℝ) ≤ D := by exact_mod_cast hu
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdq : (D : ℝ) ≤ Q := by exact_mod_cast hDQ
  have hsum : (U.card : ℝ) - 2 ≤ ∑ u ∈ U, (H.resDeg u : ℝ)/Q := by
    have hh (u : GraphRes G N) (hm : u ∈ U) : (1-2/(Q : ℝ)) ≤ (H.resDeg u : ℝ)/Q := by
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.1 hm
      rw [show H.resDeg (.inl e) = (L' e).card from graphColorHost_target_deg G L' g φ e]
      have hn : Q ≤ (L' e).card + 2 := by have := (hL e).1; omega
      have hr : (Q : ℝ) ≤ (L' e).card + 2 := by exact_mod_cast hn
      field_simp [hq.ne']
      linarith
    calc (U.card : ℝ) - 2 ≤ (U.card : ℝ)*(1-2/(Q : ℝ)) := by
           field_simp [hq.ne']
           nlinarith
         _ = ∑ _u ∈ U, (1-2/(Q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
         _ ≤ _ := Finset.sum_le_sum hh
  apply le_trans (μ.probOf_mono (B := {ω | ∃ i ≤ R, (ζ+ω₀)*(D : ℝ) <
    |((U \ H.vac (M i ω)).card : ℝ) - ((i : ℝ)*(1-ξ)/(R : ℝ)) *
      ∑ u ∈ U, (H.resDeg u : ℝ)/Q|}) ?_) (htraj U hu)
  intro ω hω
  have hr : (R : ℝ) ≠ 0 := (Nat.cast_pos.2 hR).ne'
  refine ⟨R,le_rfl,?_⟩
  rw [show (R : ℝ)*(1-ξ)/R = 1-ξ by field_simp]
  have heq : ((Finset.univ.filter fun e : G.edgeSet =>
      v ∈ e.val ∧ graphColoringOf L' (M R ω) e = none).image (Sum.inl : G.edgeSet → GraphRes G N)) =
      U ∩ H.vac (M R ω) := by
    ext u
    rcases u with e | p
    · simp [U,graphEdgesAt,graphColoringOf_eq_none_iff (G := G) (L' := L') (g := g) (φ := φ),H]
    · simp [U]
  have hbc : graphBlankDeg G (graphColoringOf L' (M R ω)) v = (U ∩ H.vac (M R ω)).card := by
    simp only [graphBlankDeg,← heq,Finset.card_image_of_injective _ Sum.inl_injective]
  have hn := Finset.card_sdiff_add_card_inter U (H.vac (M R ω))
  rw [← hbc] at hn
  have hn' : ((U \ H.vac (M R ω)).card : ℝ) +
      (graphBlankDeg G (graphColoringOf L' (M R ω)) v : ℝ) = U.card := by exact_mod_cast hn
  change (ξ+ζ+ω₀)*(D : ℝ)+2 < (graphBlankDeg G (graphColoringOf L' (M R ω)) v : ℝ) at hω
  have h₁ := mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hξ')
  have h₂ := mul_le_mul_of_nonneg_left hu' hξ
  rw [abs_sub_comm]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith only [h₁,h₂,hξ,hω,hn']

omit [DecidableRel G.Adj] in
private lemma graphPattern_full {j : ℕ} {C : Finset (GraphAssign L')} {T : GraphCycle G j}
    {f : ℕ → Fin N} (hp : GraphPattern G L' C T f) (hcard : C.card = j) :
    ∀ i, ∃ x ∈ C, T.es i = x.val.1 ∧ f i.val = x.val.2 := by
  have wit (x : C) := (hp x.val).1 x.property
  let pos (x : C) := (wit x).choose
  have inj : Function.Injective pos := by
    intro x y h
    have hx := (wit x).choose_spec
    have hy := (wit y).choose_spec
    change (wit x).choose = (wit y).choose at h
    rw [h] at hx
    exact Subtype.ext (Subtype.ext (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2)))
  have surj := ((Fintype.bijective_iff_injective_and_card pos).2
    ⟨inj,by simpa only [Fintype.card_coe,Fintype.card_fin] using hcard⟩).2
  intro i
  obtain ⟨x,rfl⟩ := surj i
  exact ⟨x.val,x.property,(wit x).choose_spec⟩

omit [DecidableRel G.Adj] in
private lemma graphCycle_orient {j : ℕ} (T : GraphCycle G j) (i : Fin j) (e : G.edgeSet)
    (he : T.es i = e) :
    ∃ S : GraphCycle G j, S.vs (S.idx 0) = e.val.out.1 ∧ S.vs (S.idx 1) = e.val.out.2 ∧
      S.es (S.idx 0) = e ∧ Set.range S.es = Set.range T.es ∧ Set.range S.vs = Set.range T.vs := by
  let : NeZero j := ⟨by have := T.hk; omega⟩
  have iz (X : GraphCycle G j) : X.idx 0 = (0 : Fin j) := rfl
  have io (X : GraphCycle G j) : X.idx 1 = (1 : Fin j) := rfl
  let A := graphCycleRotate G T i
  have ae : A.es (A.idx 0) = e := by
    change T.es (i+0) = e
    simpa only [add_zero] using he
  have ar {α : Type} (f : Fin j → α) : Set.range (fun t => f (i+t)) = Set.range f := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨t,rfl⟩; exact ⟨t-i,congrArg f (by abel)⟩
  have edge := (A.edge_at 0).symm.trans ((congrArg Subtype.val ae).trans (Sym2.mk_fst_out_snd_out e.val).symm)
  rcases Sym2.eq_iff.1 edge with hh | hh
  · exact ⟨A,hh.1,hh.2,ae,ar T.es,ar T.vs⟩
  · let B := graphCycle_reverse G A
    refine ⟨B,?_,?_,?_,?_,?_⟩
    · change A.vs (1-0) = _
      simpa only [sub_zero,io] using hh.2
    · change A.vs (1-1) = _
      simpa only [sub_self,iz] using hh.1
    · change A.es (-0) = _
      simpa only [neg_zero,iz] using ae
    · change Set.range (fun t => A.es (-t)) = _
      rw [← ar T.es]
      change Set.range (fun t => A.es (-t)) = Set.range A.es
      ext x
      exact ⟨fun ⟨t,h⟩ => ⟨-t,h⟩,fun ⟨t,h⟩ => ⟨-t,by simpa only [neg_neg] using h⟩⟩
    · change Set.range (fun t => A.vs (1-t)) = _
      rw [← ar T.vs]
      change Set.range (fun t => A.vs (1-t)) = Set.range A.vs
      ext x
      exact ⟨fun ⟨t,h⟩ => ⟨1-t,h⟩,fun ⟨t,h⟩ => ⟨1-t,by simpa only [show 1-(1-t) = t by abel] using h⟩⟩

/-- All possible indexed geometries with the indicated oriented edge at position zero. -/
private def rootedFrames (j : ℕ) (e : G.edgeSet) : Finset (Fin j → Fin n) :=
  Finset.univ.filter fun V => ∃ T : GraphCycle G j, T.vs = V ∧
    T.vs (T.idx 0) = e.val.out.1 ∧ T.vs (T.idx 1) = e.val.out.2

private lemma neighbor_encoding {D : ℕ} (hd : G.maxDegree ≤ D) (u : Fin n) :
    Nonempty ((G.neighborFinset u) ↪ Fin D) := by
  have hc : (G.neighborFinset u).card ≤ D := (G.degree_le_maxDegree u).trans hd
  exact ⟨(G.neighborFinset u).equivFin.toEmbedding.trans (Fin.castLEEmb hc)⟩

/-- Two rooted geometries agree everywhere once their free neighbor choices agree. -/
private lemma card_frames_with_fixed {D j : ℕ} (hd : G.maxDegree ≤ D) (hj : 3 ≤ j)
    (F : Finset (Fin j → Fin n)) (A : Finset (Fin j)) (hz : (⟨0,by omega⟩ : Fin j) ∈ A)
    (hfixed : ∀ X ∈ F, ∀ Y ∈ F, ∀ i ∈ A, X i = Y i)
    (hadj : ∀ X ∈ F, ∀ i : Fin j, G.Adj (X i) (X (graphNext i))) :
    F.card ≤ D^(j-A.card) := by
  let label (v : Fin n) := (neighbor_encoding G hd v).some
  let prev (i : Fin j) : Fin j := ⟨i.val-1,by omega⟩
  have next_prev (i : (Aᶜ : Finset (Fin j))) : graphNext (prev i.val) = i.val := by
    have hn : i.val.val ≠ 0 := fun h => (Finset.mem_compl.1 i.property) ((Fin.ext h : i.val = ⟨0,by omega⟩).symm ▸ hz)
    apply Fin.ext
    change ((i.val.val-1)+1) % j = i.val.val
    rw [show i.val.val-1+1 = i.val.val by omega,Nat.mod_eq_of_lt i.val.isLt]
  have neighbor (X : F) (i : (Aᶜ : Finset (Fin j))) :
      X.val i.val ∈ G.neighborFinset (X.val (prev i.val)) := by
    apply (G.mem_neighborFinset _ _).2
    simpa only [next_prev i] using hadj X.val X.property (prev i.val)
  let enc (X : F) (i : (Aᶜ : Finset (Fin j))) : Fin D :=
    label (X.val (prev i.val)) ⟨X.val i.val, neighbor X i⟩

  have inj : Function.Injective enc := by
    intro X Y he
    apply Subtype.ext
    funext i
    obtain ⟨t,ht⟩ := i
    induction t with
    | zero => exact hfixed X.val X.property Y.val Y.property _ hz
    | succ t ih =>
      let i : Fin j := ⟨t+1,ht⟩
      by_cases hm : i ∈ A
      · exact hfixed X.val X.property Y.val Y.property _ hm
      · let z : (Aᶜ : Finset (Fin j)) := ⟨i,Finset.mem_compl.2 hm⟩
        have hprev : X.val (prev i) = Y.val (prev i) := ih (by omega)
        have recover {u v a b : Fin n} (huv : u = v) (ha : a ∈ G.neighborFinset u)
            (hb : b ∈ G.neighborFinset v)
            (hh : label u ⟨a,ha⟩ = label v ⟨b,hb⟩) : a = b := by
          subst v
          exact congrArg Subtype.val ((label u).injective hh)
        exact recover hprev (neighbor X z) (neighbor Y z) (congrFun he z)
  have hcard := Fintype.card_le_of_injective enc inj
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_compl] using hcard

private lemma card_rootedFrames {D j : ℕ} (hd : G.maxDegree ≤ D) (hj : 3 ≤ j) (e : G.edgeSet) :
    (rootedFrames G j e).card ≤ D^(j-2) := by
  let z : Fin j := ⟨0,by omega⟩
  let o : Fin j := ⟨1,by omega⟩
  let A : Finset (Fin j) := {z,o}
  have hA : A.card = 2 := Finset.card_pair (fun h => Nat.zero_ne_one (congrArg Fin.val h))
  rw [← hA]
  apply card_frames_with_fixed G hd hj _ _ (Finset.mem_insert_self _ _)
  · intro X hX Y hY i hi
    obtain ⟨T,rfl,hz,ho⟩ := (Finset.mem_filter.1 hX).2
    obtain ⟨S,rfl,hz',ho'⟩ := (Finset.mem_filter.1 hY).2
    have base (B : GraphCycle G j) : B.idx 0 = z ∧ B.idx 1 = o :=
      ⟨Fin.ext (Nat.mod_eq_of_lt (by omega)),Fin.ext (Nat.mod_eq_of_lt (by omega))⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simpa only [(base T).1,(base S).1] using hz.trans hz'.symm
    · obtain rfl := Finset.mem_singleton.1 hi
      simpa only [(base T).2,(base S).2] using ho.trans ho'.symm
  · intro X hx
    obtain ⟨T,rfl,_,_⟩ := (Finset.mem_filter.1 hx).2
    exact T.adj

private def GraphPaletteOK (φ : Option (Fin n → Fin N)) : Prop :=
  ∀ ψ, φ = some ψ → (∀ u v, G.Adj u v → ψ u ≠ ψ v) ∧
    (∀ e c, c ∈ L' e → ∀ v ∈ (e : Sym2 (Fin n)), c ≠ ψ v)

private def rootEdgePattern {j : ℕ} (x : GraphAssign L') (φ : Option (Fin n → Fin N))
    (C : Finset (GraphAssign L')) (T : GraphCycle G j) : Prop :=
  T.vs (T.idx 0) = x.val.1.val.out.1 ∧ T.vs (T.idx 1) = x.val.1.val.out.2 ∧
  T.es (T.idx 0) = x.val.1 ∧
    ((Even j ∧ ∃ b ∈ L' (T.es (T.idx 1)), b ≠ x.val.2 ∧
      GraphPattern G L' C T (fun t => if Even t then x.val.2 else b)) ∨
    (∃ ψ, φ = some ψ ∧ GraphPattern G L' C T
      (rigidCycleEdgeCol (ψ x.val.1.val.out.1) (ψ x.val.1.val.out.2) x.val.2)))

private lemma graphConflict_root_pattern {g φ} (hok : GraphPaletteOK G L' φ)
    {C : Finset (GraphAssign L')} (hC : C ∈ (graphColorHost G L' g φ).conflicts)
    {x : GraphAssign L'} (hx : x ∈ C) :
    ∃ T : GraphCycle G C.card, rootEdgePattern G L' x φ C T := by
  obtain ⟨hm,T,hraw⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
  let Φ := graphColoringOf L' C
  have hm' : (graphColorHost G L' g φ).IsMatching C := hm
  have hprop := graphColoringOf_proper G L' hm'
  have hcolor (y : GraphAssign L') (hy : y ∈ C) : Φ y.val.1 = some y.val.2 :=
    (graphColoringOf_eq_some_iff G L' hm').2 ⟨y.property,hy⟩
  have base (f : ℕ → Fin N) (hf : GraphPattern G L' C T f) :
      ∀ i, Φ (T.es i) = some (f i.val) := by
    intro i
    obtain ⟨y,hy,he,hf'⟩ := graphPattern_full G L' hf rfl i
    rw [he,hf']; exact hcolor y hy
  have recover (S : GraphCycle G C.card) (hS : Set.range S.es = Set.range T.es)
      (f d : ℕ → Fin N) (hf : GraphPattern G L' C T f) (hc : ∀ i, Φ (S.es i) = some (d i.val)) :
      GraphPattern G L' C S d := by
    intro y
    constructor
    · intro hy
      obtain ⟨i,hi,_⟩ := (hf y).1 hy
      obtain ⟨j,hj⟩ := hS.symm ▸ (show y.val.1 ∈ Set.range T.es from ⟨i,hi⟩)
      refine ⟨j,hj,Option.some.inj ((hc j).symm.trans ?_)⟩
      rw [hj]; exact hcolor y hy
    · rintro ⟨i,he,hc'⟩
      have hh := hc i
      rw [he,hc'] at hh
      exact ((graphColoringOf_eq_some_iff G L' hm').1 hh).choose_spec
  rcases hraw with ⟨_,_,hev,a,b,_,hf⟩ | ⟨_,_,ψ,a,b,c,hψ,_,_,_,hv,hf⟩
  · obtain ⟨i,hi,_⟩ := (hf x).1 hx
    obtain ⟨S,hz,ho,hr,hes,_⟩ := graphCycle_orient G T i _ hi
    have hp (j : Fin C.card) : Φ (S.es j) = some a ∨ Φ (S.es j) = some b := by
      obtain ⟨l,hl⟩ := hes ▸ (show S.es j ∈ Set.range S.es from ⟨j,rfl⟩)
      rw [← hl,base _ hf]; split <;> simp
    obtain ⟨_,_,a',b',hne,_,halt⟩ := graphCycle_bichromatic_even_alt G hprop S hp
    have hk := S.hk
    have h₀ := halt (S.idx 0)
    have hz' : Even (S.idx 0).val := by simp [GraphCycle.idx]
    simp only [hz',↓reduceIte] at h₀
    have hax : a' = x.val.2 := Option.some.inj (h₀.symm.trans (hr.symm ▸ hcolor x hx))
    subst a'
    have h₁ := halt (S.idx 1)
    have ho' : (S.idx 1).val = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [ho', Nat.not_even_one, ↓reduceIte] at h₁
    exact ⟨S,hz,ho,hr,Or.inl ⟨hev,b',(graphColoringOf_mem L' h₁).choose,hne.symm,
      recover S hes _ _ hf halt⟩⟩
  · obtain ⟨i,hi,_⟩ := (hf x).1 hx
    obtain ⟨S,hz,ho,hr,hes,hvs⟩ := graphCycle_orient G T i _ hi
    have hcols (j : Fin C.card) :
        Φ (S.es j) = some a ∨ Φ (S.es j) = some b ∨ Φ (S.es j) = some c := by
      obtain ⟨l,hl⟩ := hes ▸ (show S.es j ∈ Set.range S.es from ⟨j,rfl⟩)
      rw [← hl,base _ hf]; unfold rigidCycleEdgeCol; split_ifs <;> simp
    have hrig : IsRigidGraphCycle G ψ Φ S := by
      refine ⟨fun j => ?_,a,b,c,fun j => ?_,hcols⟩
      · rcases hcols j with hj | hj | hj <;> simp [hj]
      · obtain ⟨l,hl⟩ := hvs ▸ (show S.vs j ∈ Set.range S.vs from ⟨j,rfl⟩)
        rw [← hl,hv]; unfold cycle3Vert; split_ifs <;> simp
    obtain ⟨hφ,hL⟩ := hok ψ hψ
    have compat : GraphCompatible G ψ Φ :=
      fun e v d hh h => hL e d (graphColoringOf_mem L' h).choose v hh
    have forced := rigidGraphCycle_forced_cols hφ hprop compat S hrig (hr.symm ▸ hcolor x hx)
    refine ⟨S,hz,ho,hr,Or.inr ⟨ψ,hψ,recover S hes _ _ hf (fun j => ?_)⟩⟩
    simpa only [S.idx_val,hz,ho] using forced j.val

omit [DecidableRel G.Adj] in
private lemma graphCycle_ext_es {j : ℕ} {S T : GraphCycle G j} (h : S.vs = T.vs) :
    S.es = T.es := by
  funext i
  apply Subtype.ext
  rw [S.edge_eq,T.edge_eq,h]

omit [DecidableRel G.Adj] in
private lemma graphPattern_unique {j : ℕ} {S T : GraphCycle G j} {f : ℕ → Fin N}
    {C B : Finset (GraphAssign L')} (hS : GraphPattern G L' C S f) (hT : GraphPattern G L' B T f)
    (h : S.vs = T.vs) : C = B := by
  ext x
  rw [hS,hT,graphCycle_ext_es G h]

omit [DecidableRel G.Adj] in
/-- An arbitrary finite set of alternating prescriptions on rooted geometries has at most
one member per geometry and companion color. -/
private lemma alt_fiber_card {j Q : ℕ} (hl : ∀ e, (L' e).card ≤ Q)
    (F : Finset (Finset (GraphAssign L'))) (x : GraphAssign L') (V : Fin j → Fin n)
    (witness : ∀ C ∈ F, ∃ (T : GraphCycle G j), T.vs = V ∧ ∃ b ∈ L' (T.es (T.idx 1)),
      GraphPattern G L' C T (fun t => if Even t then x.val.2 else b)) : F.card ≤ Q := by
  by_cases hF : F.Nonempty
  · obtain ⟨C₀,h₀⟩ := hF
    obtain ⟨A,ha,_,_,_⟩ := witness C₀ h₀
    let T (C : F) := (witness C.val C.property).choose
    have hT (C : F) := (witness C.val C.property).choose_spec
    let b (C : F) := (hT C).2.choose
    have hb (C : F) := (hT C).2.choose_spec
    have hedge (C : F) : (T C).es ((T C).idx 1) = A.es (A.idx 1) :=
      congrFun (graphCycle_ext_es G ((hT C).1.trans ha.symm)) _
    let col (C : F) : L' (A.es (A.idx 1)) := ⟨b C,hedge C ▸ (hb C).1⟩
    have inj : Function.Injective col := by
      intro C B he
      have hh : b C = b B := congrArg Subtype.val he
      apply Subtype.ext
      have hp : GraphPattern G L' C.val (T C) (fun t => if Even t then x.val.2 else b B) :=
        hh ▸ (hb C).2
      exact graphPattern_unique G L' hp (hb B).2 ((hT C).1.trans (hT B).1.symm)
    exact (show F.card ≤ (L' (A.es (A.idx 1))).card by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective col inj).trans (hl _)
  · simp [Finset.not_nonempty_iff_eq_empty.1 hF]

omit [DecidableRel G.Adj] in
private lemma count_by_frames {j K : ℕ} (S : Finset (Finset (GraphAssign L')))
    (F : Finset (Fin j → Fin n)) (wit : Finset (GraphAssign L') → (Fin j → Fin n) → Prop)
    (cover : ∀ C ∈ S, ∃ V ∈ F, wit C V)
    (fiber : ∀ V ∈ F, (S.filter (fun C => wit C V)).card ≤ K) : S.card ≤ K * F.card := by
  have hs : S ⊆ F.biUnion (fun V => S.filter (fun C => wit C V)) := by
    intro C hc
    obtain ⟨V,hV,hw⟩ := cover C hc
    exact Finset.mem_biUnion.2 ⟨V,hV,Finset.mem_filter.2 ⟨hc,hw⟩⟩
  calc _ ≤ ∑ V ∈ F, (S.filter (fun C => wit C V)).card := (Finset.card_le_card hs).trans Finset.card_biUnion_le
       _ ≤ ∑ _V ∈ F, K := Finset.sum_le_sum fiber
       _ = _ := by simp [Nat.mul_comm]

private lemma graphColorHost_one_pin {j D Q g : ℕ} {φ : Option (Fin n → Fin N)}
    (hd : G.maxDegree ≤ D) (hl : ∀ e, (L' e).card ≤ Q) (hok : GraphPaletteOK G L' φ)
    (x : GraphAssign L') :
    (graphColorHost G L' g φ).pinDeg j {x} ≤
      ((if Even j then Q else 0) + (if φ.isSome then 1 else 0)) * D^(j-2) := by
  let H := graphColorHost G L' g φ
  let S := (H.conflictsOfSize j).filter fun C => {x} ⊆ C
  change S.card ≤ _
  by_cases hn : S.Nonempty
  · have wit (C : Finset (GraphAssign L')) (hC : C ∈ S) :
        ∃ T : GraphCycle G j, rootEdgePattern G L' x φ C T := by
      obtain ⟨hr,hpin⟩ := Finset.mem_filter.1 hC
      obtain ⟨hc,hs⟩ := Finset.mem_filter.1 hr
      obtain ⟨T,ht⟩ := graphConflict_root_pattern G L' hok hc (hpin (Finset.mem_singleton_self x))
      subst j
      exact ⟨T,ht⟩
    obtain ⟨C₀,h₀⟩ := hn
    obtain ⟨T₀,_⟩ := wit C₀ h₀
    let W (C : Finset (GraphAssign L')) (V : Fin j → Fin n) :=
      ∃ T : GraphCycle G j, T.vs = V ∧ rootEdgePattern G L' x φ C T
    apply le_trans (count_by_frames G L' S (rootedFrames G j x.val.1) W ?_ ?_)
      (Nat.mul_le_mul_left _ (card_rootedFrames G hd T₀.hk x.val.1))
    · intro C hc
      obtain ⟨T,ht⟩ := wit C hc
      exact ⟨T.vs,Finset.mem_filter.2 ⟨Finset.mem_univ _,T,rfl,ht.1,ht.2.1⟩,T,rfl,ht⟩
    · intro V _
      let B := S.filter (fun C => W C V)
      let Alt (C : Finset (GraphAssign L')) := ∃ T : GraphCycle G j, T.vs = V ∧
        Even j ∧ ∃ b ∈ L' (T.es (T.idx 1)), GraphPattern G L' C T (fun t => if Even t then x.val.2 else b)
      have ha : (B.filter Alt).card ≤ if Even j then Q else 0 := by
        split
        · apply alt_fiber_card G L' hl _ x V
          intro C h
          obtain ⟨T,hv,_,h'⟩ := (Finset.mem_filter.1 h).2
          exact ⟨T,hv,h'⟩
        · have hz : B.filter Alt = ∅ := Finset.filter_eq_empty_iff.2 (fun C _ hh =>
            ‹¬ Even j› (by obtain ⟨_,_,hv,_⟩ := hh; exact hv))
          simp [hz]
      have other (C) (hc : C ∈ B.filter (fun C => ¬ Alt C)) : ∃ T : GraphCycle G j,
          T.vs = V ∧ ∃ ψ, φ = some ψ ∧ GraphPattern G L' C T
          (rigidCycleEdgeCol (ψ x.val.1.val.out.1) (ψ x.val.1.val.out.2) x.val.2) := by
        obtain ⟨hB,hn'⟩ := Finset.mem_filter.1 hc
        obtain ⟨T,hv,_,_,_,ha' | hr⟩ := (Finset.mem_filter.1 hB).2
        · obtain ⟨hev,b,hb,_,ht⟩ := ha'
          exact (hn' ⟨T,hv,hev,b,hb,ht⟩).elim
        · exact ⟨T,hv,hr⟩
      have hb : (B.filter (fun C => ¬ Alt C)).card ≤ if φ.isSome then 1 else 0 := by
        split
        · apply Finset.card_le_one.2
          intro C hC A hA
          obtain ⟨T,ht,ψ₁,hh,hp⟩ := other C hC
          obtain ⟨U,hu,ψ₂,hh',hp'⟩ := other A hA
          obtain rfl := Option.some.inj (hh.symm.trans hh')
          exact graphPattern_unique G L' hp hp' (ht.trans hu.symm)
        next hnone =>
          have hz : B.filter (fun C => ¬ Alt C) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.2
            intro C hc
            obtain ⟨_,_,ψ,hh,_⟩ := other C hc
            exact hnone (by simp [hh])
          simp [hz]
      have hh := Nat.add_le_add ha hb
      rwa [Finset.card_filter_add_card_filter_not] at hh
  · simp [Finset.not_nonempty_iff_eq_empty.1 hn]

lemma graphColorHost_list_one_pin_le {j D Q g : ℕ} (hd : G.maxDegree ≤ D)
    (hl : ∀ e, (L' e).card ≤ Q) (x : GraphAssign L') :
    (graphColorHost G L' g none).pinDeg j {x} ≤ (if Even j then Q else 0) * D^(j-2) := by
  simpa using graphColorHost_one_pin G L' hd hl (φ := none) (fun _ h => by cases h) x (j := j) (g := g)


private def pinEnds (x : GraphAssign L') (rev : Bool) : Fin n × Fin n :=
  if rev then x.val.1.val.out.swap else x.val.1.val.out

private def pinsAt {j : ℕ} (P : Finset (GraphAssign L')) (τ : P → Fin j × Bool)
    (V : Fin j → Fin n) : Prop :=
  ∀ p, (V (τ p).1,V (graphNext (τ p).1)) = pinEnds G L' p.val (τ p).2

omit [DecidableRel G.Adj] in
private lemma choose_positions {j : ℕ} {P : Finset (GraphAssign L')} {T : GraphCycle G j}
    (hits : ∀ x ∈ P, ∃ i, T.es i = x.val.1) :
    ∃ τ : P → Fin j × Bool, pinsAt G L' P τ T.vs := by
  have each (p : P) : ∃ t : Fin j × Bool,
      (T.vs t.1,T.vs (graphNext t.1)) = pinEnds G L' p.val t.2 := by
    obtain ⟨i,hi⟩ := hits _ p.property
    have h := (T.edge_eq i).symm.trans ((congrArg Subtype.val hi).trans
      (Sym2.mk_fst_out_snd_out p.val.val.1.val).symm)
    rcases Sym2.eq_iff.1 h with hh | hh
    · exact ⟨(i,false),Prod.ext hh.1 hh.2⟩
    · exact ⟨(i,true),Prod.ext hh.1 hh.2⟩
  exact ⟨fun p => (each p).choose,fun p => (each p).choose_spec⟩

omit [DecidableRel G.Adj] in
private lemma placed_edge {j : ℕ} {P : Finset (GraphAssign L')} {τ : P → Fin j × Bool}
    {T : GraphCycle G j} (h : pinsAt G L' P τ T.vs) (p : P) :
    T.es (τ p).1 = p.val.val.1 := by
  apply Subtype.ext
  rw [T.edge_eq]
  have hh := h p
  rcases hτ : τ p with ⟨i,b⟩
  have hp : (T.vs i,T.vs (graphNext i)) = pinEnds G L' p.val b := by
    simpa only [hτ] using hh
  cases b
  · exact (congrArg (fun z : Fin n × Fin n => s(z.1,z.2)) hp).trans (Sym2.mk_fst_out_snd_out _)
  · exact (congrArg (fun z : Fin n × Fin n => s(z.1,z.2)) hp).trans
      (Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out _))

private lemma cycle_index_boundary {j : ℕ} (hj : 3 ≤ j) (s : Finset (Fin j))
    (hn : s.Nonempty) (hs : s.card < j) : s.card < (s ∪ s.image graphNext).card := by
  by_contra! hle
  have heq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := s.image graphNext)) hle
  have closed {i : Fin j} (hi : i ∈ s) : graphNext i ∈ s :=
    heq.symm ▸ Finset.mem_union_right s (Finset.mem_image_of_mem _ hi)
  obtain ⟨z,hz⟩ := hn
  let ix (t : ℕ) : Fin j := ⟨(z.val+t)%j,Nat.mod_lt _ (by omega)⟩
  have all (t : ℕ) : ix t ∈ s := by
    induction t with
    | zero => simpa only [ix,Nat.add_zero,Nat.mod_eq_of_lt z.isLt] using hz
    | succ t ih =>
      have he : graphNext (ix t) = ix (t+1) := Fin.ext (Nat.mod_add_mod _ _ _)
      exact he ▸ closed ih
  have huniv : (Finset.univ : Finset (Fin j)) ⊆ s := by
    intro i _
    have he : ix (i.val+j-z.val) = i := by
      apply Fin.ext
      change (z.val + (i.val+j-z.val)) % j = _
      rw [show z.val + (i.val+j-z.val) = i.val+j by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
    exact he ▸ all _
  have hh := Finset.card_le_card huniv
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  omega

private lemma card_placedFrames {D j : ℕ} (hd : G.maxDegree ≤ D) (hD : 1 ≤ D) (hj : 3 ≤ j)
    (P : Finset (GraphAssign L')) (x : GraphAssign L') (hx : x ∈ P) (hb : P.card < j)
    (hm : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (graphAssignRes G L' p) (graphAssignRes G L' q))
    (τ : P → Fin j × Bool) :
    ((rootedFrames G j x.val.1).filter (pinsAt G L' P τ)).card ≤
      D^(j-(if ∀ p ∈ P, p.val.2 = x.val.2 then 2*P.card else P.card+1)) := by
  let F := (rootedFrames G j x.val.1).filter (pinsAt G L' P τ)
  change F.card ≤ _
  by_cases hF : F.Nonempty
  · obtain ⟨V,hV⟩ := hF
    obtain ⟨hV,hpos⟩ := Finset.mem_filter.1 hV
    obtain ⟨T,rfl,_,_⟩ := (Finset.mem_filter.1 hV).2
    let S := Finset.univ.image (fun p : P => (τ p).1)
    have idxInj : Function.Injective (fun p : P => (τ p).1) := by
      intro p q he
      have hedge := (placed_edge G L' hpos p).symm.trans
        ((congrArg T.es he).trans (placed_edge G L' hpos q))
      apply Subtype.ext
      by_contra hn
      exact Finset.disjoint_left.1 (hm _ p.property _ q.property hn)
        ((graphAssignRes_inl G L').2 rfl) ((graphAssignRes_inl G L').2 hedge)
    have hS : S.card = P.card := by
      simp only [S,Finset.card_image_of_injective _ idxInj,Finset.card_univ,Fintype.card_coe]
    let A := insert (⟨0,by omega⟩ : Fin j) (S ∪ S.image graphNext)
    have ha : (S ∪ S.image graphNext).card ≤ A.card := Finset.card_le_card (Finset.subset_insert _ _)
    have hc (X : Fin j → Fin n) (hX : X ∈ F) (Y : Fin j → Fin n) (hY : Y ∈ F)
        (i : Fin j) (hi : i ∈ A) : X i = Y i := by
      obtain ⟨hr,hp⟩ := Finset.mem_filter.1 hX
      obtain ⟨hr',hp'⟩ := Finset.mem_filter.1 hY
      rcases Finset.mem_insert.1 hi with rfl | hi
      · obtain ⟨A,rfl,ha,_⟩ := (Finset.mem_filter.1 hr).2
        obtain ⟨B,rfl,hb,_⟩ := (Finset.mem_filter.1 hr').2
        simpa only [GraphCycle.idx,Nat.zero_mod] using ha.trans hb.symm
      · rcases Finset.mem_union.1 hi with hi | hi
        · obtain ⟨p,_,rfl⟩ := Finset.mem_image.1 hi
          exact congrArg Prod.fst ((hp p).trans (hp' p).symm)
        · obtain ⟨i,hiS,rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨p,_,rfl⟩ := Finset.mem_image.1 hiS
          exact congrArg Prod.snd ((hp p).trans (hp' p).symm)
    have hadj (X) (hX : X ∈ F) : ∀ i, G.Adj (X i) (X (graphNext i)) := by
      obtain ⟨U,rfl,_,_⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hX).1).2
      exact U.adj
    apply le_trans (card_frames_with_fixed G hd hj F A (Finset.mem_insert_self _ _) hc hadj)
    apply Nat.pow_le_pow_right hD
    have hne : S.Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x,hx⟩ : P))⟩
    split
    next hc' =>
      have hdis : Disjoint S (S.image graphNext) := by
        apply Finset.disjoint_left.2
        intro i hi hi'
        obtain ⟨p,_,hp⟩ := Finset.mem_image.1 hi
        obtain ⟨l,hl,hl'⟩ := Finset.mem_image.1 hi'
        obtain ⟨q,_,hq⟩ := Finset.mem_image.1 hl
        have hiq : graphNext (τ q).1 = (τ p).1 := hq.symm ▸ hl'.trans hp.symm
        have hn : q.val ≠ p.val := by
          intro he
          have he' : q = p := Subtype.ext he
          subst p
          exact (T.adj (τ q).1).ne (congrArg T.vs hiq.symm)
        have incq : T.vs (τ p).1 ∈ q.val.val.1.val := by
          rw [← placed_edge G L' hpos q,T.edge_eq,hiq]; exact Sym2.mem_mk_right _ _
        have incp : T.vs (τ p).1 ∈ p.val.val.1.val := by
          rw [← placed_edge G L' hpos p,T.edge_eq]; exact Sym2.mem_mk_left _ _
        exact Finset.disjoint_left.1 (hm _ q.property _ p.property hn)
          ((graphAssignRes_inr G L').2 ⟨incq,hc' _ q.property⟩)
          ((graphAssignRes_inr G L').2 ⟨incp,hc' _ p.property⟩)
      let : NeZero j := ⟨by omega⟩
      have hi : Function.Injective (@graphNext j) := fun a b h =>
        add_right_cancel (by simpa only [graphNext_add] using h : a+1 = b+1)
      rw [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ hi,hS] at ha
      omega
    next =>
      have hh := cycle_index_boundary hj S hne (hS.symm ▸ hb)
      omega
  · simp [Finset.not_nonempty_iff_eq_empty.1 hF]


set_option maxHeartbeats 800000 in
private lemma graphColorHost_multi_pin {D Q j g : ℕ} {φ : Option (Fin n → Fin N)}
    (hd : G.maxDegree ≤ D) (hD : 1 ≤ D) (hQ : Q ≤ 3*D) (hl : ∀ e, (L' e).card ≤ Q)
    (hok : GraphPaletteOK G L' φ) (P : Finset (GraphAssign L')) (hb : 2 ≤ P.card) (hj : P.card < j) :
    (graphColorHost G L' g φ).pinDeg j P ≤ (2*j)^P.card * 4 * D^(j-P.card-1) := by
  let H := graphColorHost G L' g φ
  let S := (H.conflictsOfSize j).filter fun C => P ⊆ C
  change S.card ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
    obtain ⟨C₀,h₀⟩ := hn
    have wit (C : Finset (GraphAssign L')) (hC : C ∈ S) :
        ∃ T : GraphCycle G j, rootEdgePattern G L' x φ C T := by
      obtain ⟨hr,hpin⟩ := Finset.mem_filter.1 hC
      obtain ⟨hc,hs⟩ := Finset.mem_filter.1 hr
      obtain ⟨T,ht⟩ := graphConflict_root_pattern G L' hok hc (hpin hx)
      subst j; exact ⟨T,ht⟩
    have hPmatch : H.IsMatching P := by
      obtain ⟨hr,hsub⟩ := Finset.mem_filter.1 h₀
      have hc := (Finset.mem_filter.1 hr).1
      have hmat := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2.1
      exact fun a ha b hb' => hmat a (hsub ha) b (hsub hb')
    let W (τ : P → Fin j × Bool) (C : Finset (GraphAssign L')) (V : Fin j → Fin n) :=
      ∃ T : GraphCycle G j, T.vs = V ∧ rootEdgePattern G L' x φ C T ∧ pinsAt G L' P τ V
    let F (τ : P → Fin j × Bool) := (rootedFrames G j x.val.1).filter (pinsAt G L' P τ)
    let B (τ : P → Fin j × Bool) := S.filter fun C => ∃ V, W τ C V
    have sub : S ⊆ Finset.univ.biUnion B := by
      intro C hc
      obtain ⟨T,ht⟩ := wit C hc
      have hits : ∀ y ∈ P, ∃ i, T.es i = y.val.1 := by
        intro y hy
        have hyC := (Finset.mem_filter.1 hc).2 hy
        rcases ht.2.2.2 with ⟨_,_,_,_,hp⟩ | ⟨_,_,hp⟩
        all_goals exact ((hp y).1 hyC).imp fun _ h => h.1
      obtain ⟨τ,hτ⟩ := choose_positions G L' hits
      exact Finset.mem_biUnion.2 ⟨τ,Finset.mem_univ _,Finset.mem_filter.2 ⟨hc,T.vs,T,rfl,ht,hτ⟩⟩
    have each (τ : P → Fin j × Bool) : (B τ).card ≤ 4*D^(j-P.card-1) := by
      let mono := ∀ y ∈ P, y.val.2 = x.val.2
      let K := (if mono then Q else 1) + 1
      have cover (C) (hc : C ∈ B τ) : ∃ V ∈ F τ, W τ C V := by
        obtain ⟨V,T,rfl,ht,hτ⟩ := (Finset.mem_filter.1 hc).2
        exact ⟨T.vs, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,T,rfl,ht.1,ht.2.1⟩,hτ⟩,
          T,rfl,ht,hτ⟩
      have fiber (V : Fin j → Fin n) (_ : V ∈ F τ) : ((B τ).filter (fun C => W τ C V)).card ≤ K := by
        let A := (B τ).filter (fun C => W τ C V)
        let Alt (C : Finset (GraphAssign L')) := ∃ T : GraphCycle G j, T.vs = V ∧
          ∃ b ∈ L' (T.es (T.idx 1)), GraphPattern G L' C T (fun t => if Even t then x.val.2 else b)
        have hA : (A.filter Alt).card ≤ if mono then Q else 1 := by
          split
          · exact alt_fiber_card G L' hl _ x V (fun _ hc => (Finset.mem_filter.1 hc).2)
          next hnm =>
            change ¬ ∀ y ∈ P, y.val.2 = x.val.2 at hnm
            push Not at hnm
            obtain ⟨y,hy,hyx⟩ := hnm
            have spec (C) (hc : C ∈ A.filter Alt) : ∃ T : GraphCycle G j, T.vs = V ∧
                GraphPattern G L' C T (fun t => if Even t then x.val.2 else y.val.2) := by
              obtain ⟨hC,T,hT,b,_,hp⟩ := Finset.mem_filter.1 hc
              have hP := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).1).2
              obtain ⟨i,_,hi⟩ := (hp y).1 (hP hy)
              change (if Even i.val then x.val.2 else b) = y.val.2 at hi
              split at hi
              · exact (hyx hi.symm).elim
              · exact ⟨T,hT,hi ▸ hp⟩
            apply Finset.card_le_one.2
            intro C hC U hU
            obtain ⟨T,ht,hp⟩ := spec C hC
            obtain ⟨T',ht',hp'⟩ := spec U hU
            exact graphPattern_unique G L' hp hp' (ht.trans ht'.symm)
        have hR : (A.filter (fun C => ¬ Alt C)).card ≤ 1 := by
          have spec (C) (hc : C ∈ A.filter (fun C => ¬ Alt C)) : ∃ (T : GraphCycle G j) (ψ : Fin n → Fin N),
              T.vs = V ∧ φ = some ψ ∧ GraphPattern G L' C T
                (rigidCycleEdgeCol (ψ x.val.1.val.out.1) (ψ x.val.1.val.out.2) x.val.2) := by
            obtain ⟨hc,hn'⟩ := Finset.mem_filter.1 hc
            obtain ⟨T,ht,hp,_⟩ := (Finset.mem_filter.1 hc).2
            rcases hp.2.2.2 with ⟨_,b,hb,_,hh⟩ | ⟨ψ,hψ,hh⟩
            · exact (hn' ⟨T,ht,b,hb,hh⟩).elim
            · exact ⟨T,ψ,ht,hψ,hh⟩
          apply Finset.card_le_one.2
          intro C hC U hU
          obtain ⟨T,ψ,ht,hh,hp⟩ := spec C hC
          obtain ⟨T',ψ',ht',hh',hp'⟩ := spec U hU
          obtain rfl := Option.some.inj (hh.symm.trans hh')
          exact graphPattern_unique G L' hp hp' (ht.trans ht'.symm)
        have hh := Nat.add_le_add hA hR
        rwa [Finset.card_filter_add_card_filter_not] at hh
      have hcount := count_by_frames G L' (B τ) (F τ) (W τ) cover fiber
      have hgeom := card_placedFrames G L' hd hD (by omega) P x hx hj hPmatch τ
      by_cases hm : mono
      · change (F τ).card ≤ D^(j-(if mono then 2*P.card else P.card+1)) at hgeom
        simp only [hm,↓reduceIte] at hgeom
        by_cases hbig : 2*P.card ≤ j
        · have hcap : K ≤ 4*D := by dsimp only [K]; simp only [hm,↓reduceIte]; omega
          calc (B τ).card ≤ K*(F τ).card := hcount
               _ ≤ (4*D)*D^(j-2*P.card) := Nat.mul_le_mul hcap hgeom
               _ = 4*D^(j-2*P.card+1) := by rw [pow_succ]; ring
               _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (by omega))
        · have hempty : B τ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.2
            intro C hc
            obtain ⟨_,_,T,rfl,_,ht⟩ := cover C hc
            let f (p : P × Bool) : Fin j := if p.2 then graphNext (τ p.1).1 else (τ p.1).1
            have inc (p : P × Bool) : T.vs (f p) ∈ p.1.val.val.1.val := by
              rw [← placed_edge G L' ht p.1,T.edge_eq]; dsimp [f]; split <;> simp
            have fi : Function.Injective f := by
              rintro ⟨a,r⟩ ⟨b,s⟩ hh
              have hab : a = b := by
                apply Subtype.ext
                by_contra hh'
                exact Finset.disjoint_left.1 (hPmatch _ a.property _ b.property hh')
                  ((graphAssignRes_inr G L').2 ⟨inc (a,r),hm _ a.property⟩)
                  ((graphAssignRes_inr G L').2 ⟨hh.symm ▸ inc (b,s),hm _ b.property⟩)
              subst b
              cases r <;> cases s
              all_goals first | rfl | exact ((T.adj (τ a).1).ne (congrArg T.vs hh)).elim |
                exact ((T.adj (τ a).1).ne (congrArg T.vs hh.symm)).elim
            have he := Fintype.card_le_of_injective f fi
            simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] at he
            omega
          simp [hempty]
      · change (F τ).card ≤ D^(j-(if mono then 2*P.card else P.card+1)) at hgeom
        simp only [hm,↓reduceIte] at hgeom
        have hcap : K ≤ 4 := by simp [K,hm]
        exact hcount.trans (Nat.mul_le_mul hcap (by simpa only [Nat.sub_sub] using hgeom))
    calc S.card ≤ ∑ τ, (B τ).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
         _ ≤ ∑ _τ : P → Fin j × Bool, 4*D^(j-P.card-1) := Finset.sum_le_sum fun τ _ => each τ
         _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
           Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe,
           smul_eq_mul, Nat.mul_comm j 2, Nat.mul_assoc]
  · simp [Finset.not_nonempty_iff_eq_empty.1 hn]

omit [DecidableRel G.Adj] in
private lemma pattern_count {j : ℕ} {C : Finset (GraphAssign L')} {T : GraphCycle G j}
    {f : ℕ → Fin N} (hcard : C.card = j) (hp : GraphPattern G L' C T f)
    (p : GraphAssign L' → Prop) (q : Fin j → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ (x : GraphAssign L') (i : Fin j), T.es i = x.val.1 → f i.val = x.val.2 → (p x ↔ q i)) :
    (C.filter p).card = (Finset.univ.filter q).card := by
  have full := graphPattern_full G L' hp hcard
  symm
  apply Finset.card_bij (fun i _ => (full i).choose)
  · intro i hi
    obtain ⟨hm,he,hc⟩ := (full i).choose_spec
    exact Finset.mem_filter.2 ⟨hm,(hpq _ i he hc).2 (Finset.mem_filter.1 hi).2⟩
  · intro i _ j _ h
    exact T.es_inj (((full i).choose_spec.2.1).trans ((congrArg (fun x : GraphAssign L' => x.val.1) h).trans
      (full j).choose_spec.2.1.symm))
  · intro x hx
    obtain ⟨hm,hh⟩ := Finset.mem_filter.1 hx
    obtain ⟨i,he,hc⟩ := (hp x).1 hm
    obtain ⟨_,he',hc'⟩ := (full i).choose_spec
    exact ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,(hpq x i he hc).1 hh⟩,
      Subtype.ext (Prod.ext (he'.symm.trans he) (hc'.symm.trans hc))⟩

section CycleIncidences

omit [DecidableRel G.Adj]

lemma graphCycle_incidence_card {j : ℕ} (T : GraphCycle G j) (v : Fin n) :
    let I := Finset.univ.filter fun i : Fin j => v ∈ (T.es i).val
    Even I.card ∧ I.card ≤ 2 := by
  dsimp only
  let : NeZero j := ⟨by have := T.hk; omega⟩
  by_cases hv : v ∈ Set.range T.vs
  · obtain ⟨z,rfl⟩ := hv
    have hf : (Finset.univ.filter fun i : Fin j => T.vs z ∈ (T.es i).val) = {z,z-1} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,T.edge_eq,Sym2.mem_iff,
        T.vs_inj.eq_iff,graphNext_add,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (eq_sub_iff_add_eq.mpr h.symm)
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (eq_sub_iff_add_eq.mp h).symm
    have hne : z ≠ z-1 := by
      intro h
      have ha : z+1 = z := eq_sub_iff_add_eq.mp h
      exact (T.adj z).ne (congrArg T.vs (by rw [graphNext_add,ha]))
    rw [hf,Finset.card_pair hne]; decide
  · have hnone : (Finset.univ.filter fun i : Fin j => v ∈ (T.es i).val) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro i _ h
      rw [T.edge_eq,Sym2.mem_iff] at h
      exact h.elim (fun hh => hv ⟨_,hh.symm⟩) (fun hh => hv ⟨_,hh.symm⟩)
    rw [hnone,Finset.card_empty]; exact ⟨Even.zero, Nat.zero_le _⟩

def graphCycleEdges {j : ℕ} (T : GraphCycle G j) : Finset G.edgeSet :=
  Finset.univ.image T.es

lemma rigidGraphCycle_same_edges {j k : ℕ} {φ : Fin n → Fin N}
    {Φ : G.edgeSet → Option (Fin N)} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hp : IsProperPartialGraphColoring G Φ) (hc : GraphCompatible G φ Φ)
    {A : GraphCycle G j} {B : GraphCycle G k} (ha : IsRigidGraphCycle G φ Φ A)
    (hb : IsRigidGraphCycle G φ Φ B) {e : G.edgeSet}
    (he : e ∈ graphCycleEdges G A) (he' : e ∈ graphCycleEdges G B) :
    graphCycleEdges G A = graphCycleEdges G B := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.1 he
  obtain ⟨l,_,hl⟩ := Finset.mem_image.1 he'
  have h := rigidGraphCycle_mem_of_edge hφ hp hc A B ha hb (hi.trans hl.symm)
  have proj {m : ℕ} (T : GraphCycle G m) :
      (Finset.univ.image (fun i => (T.es i, Φ (T.es i)))).image Prod.fst = graphCycleEdges G T := by
    rw [Finset.image_image]; rfl
  exact (proj A).symm.trans ((congrArg (Finset.image Prod.fst) h).trans (proj B))

/-- Incident edges used by at least one of the indexed cycles. -/
def graphPreviouslyUsedAt {ι : Type*} (I : Finset ι) {m : ι → ℕ}
    (T : ∀ a, GraphCycle G (m a)) (v : Fin n) : Finset G.edgeSet :=
  I.biUnion fun a => (graphCycleEdges G (T a)).filter fun e => v ∈ e.val

lemma graphPreviouslyUsedAt_card_le {ι : Type*} (I : Finset ι) {m : ι → ℕ}
    (T : ∀ a, GraphCycle G (m a)) (v : Fin n) :
    (graphPreviouslyUsedAt G I T v).card ≤ 2*I.card := by
  have each (a : ι) : ((graphCycleEdges G (T a)).filter (fun e => v ∈ e.val)).card ≤ 2 := by
    let J := Finset.univ.filter fun i => v ∈ ((T a).es i).val
    have cover : (graphCycleEdges G (T a)).filter (fun e => v ∈ e.val) ⊆ J.image (T a).es := by
      intro e he
      obtain ⟨hm,hv⟩ := Finset.mem_filter.1 he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hm
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hv⟩)
    exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (graphCycle_incidence_card G (T a) v).2)
  calc _ ≤ ∑ a ∈ I, ((graphCycleEdges G (T a)).filter (fun e => v ∈ e.val)).card := Finset.card_biUnion_le
       _ ≤ ∑ _a ∈ I, 2 := Finset.sum_le_sum fun a _ => each a
       _ = _ := by simp [Nat.mul_comm]

lemma rigidGraphCycle_retained_disjoint {ι : Type*} (I : Finset ι) {m : ι → ℕ}
    (T : ∀ a, GraphCycle G (m a)) {k : ℕ} (A : GraphCycle G k)
    {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)}
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ) (ha : IsRigidGraphCycle G φ Φ A)
    (ht : ∀ a ∈ I, IsRigidGraphCycle G φ Φ (T a)) {e : G.edgeSet} {v : Fin n}
    (he : e ∈ graphCycleEdges G A) (hv : v ∈ e.val) (hfresh : e ∉ graphPreviouslyUsedAt G I T v) :
    Disjoint (graphCycleEdges G A) (I.biUnion fun a => graphCycleEdges G (T a)) := by
  apply Finset.disjoint_left.2
  intro f hfa hfb
  obtain ⟨a,hi,hf⟩ := Finset.mem_biUnion.1 hfb
  have h := rigidGraphCycle_same_edges G hφ hp hc ha (ht a hi) hfa hf
  exact hfresh (Finset.mem_biUnion.2 ⟨a,hi,Finset.mem_filter.2 ⟨h ▸ he,hv⟩⟩)

end CycleIncidences

private lemma fin_parity_count {j : ℕ} (he : Even j) (r : ℕ) (hr : r < 2) :
    (Finset.univ.filter fun i : Fin j => i.val % 2 = r).card = j/2 := by
  obtain ⟨m,hm⟩ := he
  have h : (Finset.univ.filter fun i : Fin j => i.val % 2 = r).card =
      (Finset.univ : Finset (Fin m)).card := by
    apply Finset.card_bij (fun i _ => (⟨i.val/2,by omega⟩ : Fin m))
    · intro _ _; exact Finset.mem_univ _
    · intro i hi l hl heq
      have h₁ := (Finset.mem_filter.1 hi).2
      have h₂ := (Finset.mem_filter.1 hl).2
      have h₃ := congrArg Fin.val heq
      exact Fin.ext (by dsimp only at h₃; omega)
    · intro i _
      exact ⟨⟨2*i.val+r,by omega⟩,Finset.mem_filter.2 ⟨Finset.mem_univ _,by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  rw [h,Finset.card_univ,Fintype.card_fin]; omega

private lemma list_conflict_profile {C : Finset (GraphAssign L')} {g : ℕ}
    (hC : C ∈ (graphColorHost G L' g none).conflicts) :
    4 ≤ C.card ∧ (∀ v : Fin n, Even ((C.filter fun x => v ∈ x.val.1.val).card)) ∧
      ∀ c : Fin N, (C.filter fun x => x.val.2 = c).card = 0 ∨
        (C.filter fun x => x.val.2 = c).card = C.card/2 := by
  obtain ⟨_,T,h⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
  rcases h with ⟨h4,_,hev,a,b,hab,hp⟩ | ⟨_,_,_,_,_,_,hh,_⟩
  · refine ⟨h4,fun v => ?_,fun c => ?_⟩
    · rw [pattern_count G L' rfl hp (fun x => v ∈ x.val.1.val) (fun i => v ∈ (T.es i).val)
        (fun _ _ he _ => by rw [he])]
      exact (graphCycle_incidence_card G T v).1
    · rw [pattern_count G L' rfl hp (fun x => x.val.2 = c) (fun i => (if Even i.val then a else b) = c)
        (fun _ _ _ hc => by rw [hc])]
      by_cases hac : a = c
      · subst c; right
        have hpred (i : Fin C.card) : ((if Even i.val then a else b) = a) ↔ i.val%2 = 0 := by
          rw [← Nat.even_iff]
          by_cases h : Even i.val <;> simp [h, hab.symm]
        simp only [hpred]
        exact (show (Finset.univ.filter (fun i : Fin C.card => i.val%2 = 0)).card =
          C.card/2 from fin_parity_count hev 0 (by decide))
      by_cases hbc : b = c
      · subst c; right
        have hpred (i : Fin C.card) : ((if Even i.val then a else b) = b) ↔ i.val%2 = 1 := by
          by_cases h : Even i.val
          · simp [h, hab, Nat.even_iff.1 h]
          · have hr : i.val % 2 = 1 := by rw [Nat.even_iff] at h; omega
            simp [h, hr]
        simp only [hpred]
        exact fin_parity_count hev 1 (by decide)
      · left
        have hpred (i : Fin C.card) : (if Even i.val then a else b) ≠ c := by split <;> assumption
        simp [hpred]
  · cases hh

private lemma iff_of_even_counts {s : ℕ} {p q : Prop} [Decidable p] [Decidable q]
    (h₁ : Even (s + if p then 1 else 0)) (h₂ : Even (s + if q then 1 else 0)) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q
  · exact iff_of_true hp hq
  · rw [ite_eq_left hp, Nat.even_add_one] at h₁
    rw [ite_eq_right hq, Nat.add_zero] at h₂
    exact (h₁ h₂).elim
  · rw [ite_eq_right hp, Nat.add_zero] at h₁
    rw [ite_eq_left hq, Nat.even_add_one] at h₂
    exact (h₂ h₁).elim
  · exact iff_of_false hp hq

set_option maxHeartbeats 800000 in
lemma graphColorHost_list_links_disjoint {g b : ℕ} {x y : GraphAssign L'} (hne : x ≠ y) :
    Disjoint ((graphColorHost G L' g none).link b x) ((graphColorHost G L' g none).link b y) := by
  apply Finset.disjoint_left.2
  intro P hx hy
  obtain ⟨C,hC,hPC⟩ := Finset.mem_image.1 hx
  obtain ⟨B,hB,hPB⟩ := Finset.mem_image.1 hy
  obtain ⟨hrx,hxC⟩ := Finset.mem_filter.1 hC
  obtain ⟨hry,hyB⟩ := Finset.mem_filter.1 hB
  obtain ⟨hcx,hcardx⟩ := Finset.mem_filter.1 hrx
  obtain ⟨hcy,hcardy⟩ := Finset.mem_filter.1 hry
  obtain ⟨h4,heven,hcolor⟩ := list_conflict_profile G L' hcx
  obtain ⟨_,heven',hcolor'⟩ := list_conflict_profile G L' hcy
  have hnx : x ∉ P := hPC ▸ Finset.notMem_erase x C
  have hny : y ∉ P := hPB ▸ Finset.notMem_erase y B
  have hix : insert x P = C := hPC ▸ Finset.insert_erase hxC
  have hiy : insert y P = B := hPB ▸ Finset.insert_erase hyB
  have tally (p : GraphAssign L' → Prop) [DecidablePred p] :
      (C.filter p).card = (P.filter p).card + (if p x then 1 else 0) ∧
      (B.filter p).card = (P.filter p).card + (if p y then 1 else 0) := by
    rw [← hix,← hiy]
    by_cases hx' : p x <;> by_cases hy' : p y <;> simp [Finset.filter_insert,hx',hy',hnx,hny]
  have hEdge : x.val.1 = y.val.1 := by
    apply Subtype.ext
    apply Sym2.ext
    intro v
    obtain ⟨hx',hy'⟩ := tally (fun a => v ∈ a.val.1.val)
    exact iff_of_even_counts (hx' ▸ heven v) (hy' ▸ heven' v)
  apply hne
  apply Subtype.ext
  apply Prod.ext hEdge
  by_contra hcol
  obtain ⟨hx',hy'⟩ := tally (fun a => a.val.2 = x.val.2)
  have hyx : y.val.2 ≠ x.val.2 := Ne.symm hcol
  simp only [eq_self, hyx, ↓reduceIte, Nat.add_zero] at hx' hy'
  rw [← hy'] at hx'
  rcases hcolor x.val.2 with h | h <;> rcases hcolor' x.val.2 with h' | h' <;> omega

lemma graphConflictsOfSize_two (g : ℕ) (φ : Option (Fin n → Fin N)) :
    (graphColorHost G L' g φ).conflictsOfSize 2 = ∅ := by
  apply Finset.filter_eq_empty_iff.2
  intro C hc hcard
  obtain ⟨_,T,_⟩ := graphConflict_geometry G L' hc
  have := T.hk
  omega

lemma graphColorHost_list_satisfiesSafeHypotheses (g : ℕ) {D Q : ℕ} {α : ℝ} (ha : 1 < α)
    (hQ : Q = Nat.ceil (α*(D : ℝ))) (hd : G.maxDegree ≤ D) (hl : ∀ e, (L' e).card ≤ Q) :
    (graphColorHost G L' g none).SatisfiesSafeHypotheses (graphListHostParams g) D Q α
      (fun j => if Even j then 1 else 0) (1/(α-1)) where
  hα := ha
  hQ := hQ
  hC2_empty := graphConflictsOfSize_two G L' g none
  hno_partner := fun j _ _ x y hn => by
    rw [Finset.disjoint_iff_inter_eq_empty.1 (graphColorHost_list_links_disjoint G L' hn),
      Finset.card_empty,Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  hΛ_nonneg := fun _ _ _ => by split <;> norm_num
  hpin := fun j _ _ x => by
    have h := graphColorHost_list_one_pin_le G L' hd hl x (j := j) (g := g)
    by_cases he : Even j <;> simp only [he,↓reduceIte,one_mul,zero_mul] at h ⊢ <;> exact_mod_cast h
  hΛStar_nonneg := div_nonneg zero_le_one (sub_nonneg.2 ha.le)
  hΛ_sum := graphList_safe_sum ha g

private def graphHostThreshold (ℓ : ℕ) := max 16 (((2*ℓ)^ℓ*4)^2)

set_option maxHeartbeats 800000 in
private lemma graphHost_verify {D Q g : ℕ} {φ : Option (Fin n → Fin N)} (hp : HostParams)
    (hd : G.maxDegree ≤ D) (hlarge : graphHostThreshold hp.ℓ ≤ D) (hs : hp.s = 3)
    (hβ : hp.β = 1/2) (hdq : D ≤ Q) (hq : (Q : ℝ) ≤ hp.C₀ * D) (hq' : Q ≤ 3*D)
    (hok : GraphPaletteOK G L' φ)
    (hdeg : ∀ e, (1-hp.δ₀)*Q ≤ ((L' e).card : ℝ) ∧ (L' e).card ≤ Q)
    (hsizes : ∀ C ∈ (graphColorHost G L' g φ).conflicts, C.card ≤ hp.ℓ)
    (hcoef : ((Q + (if φ.isSome then 1 else 0) : ℕ) : ℝ) ≤ hp.Γ*D) :
    (graphColorHost G L' g φ).SatisfiesHypotheses hp D Q := by
  let H := graphColorHost G L' g φ
  have hD : 1 ≤ D := by unfold graphHostThreshold at hlarge; omega
  have hpos : 0 < (D : ℝ) := Nat.cast_pos.2 hD
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hl := fun e => (hdeg e).2
  have hpair (x : GraphAssign L') : H.pairNbrs x = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    rintro y _ ⟨hn,h⟩
    have hh : {x,y} ∈ H.conflictsOfSize 2 := Finset.mem_filter.2 ⟨h,Finset.card_pair hn.symm⟩
    rw [show H.conflictsOfSize 2 = ∅ from graphConflictsOfSize_two G L' g φ] at hh
    exact Finset.notMem_empty _ hh
  refine {
    H1_size := fun x => by
      change 1 ≤ (graphAssignRes G L' x).card ∧ (graphAssignRes G L' x).card ≤ hp.s
      rw [graphAssignRes_card,hs]
      decide
    H1_Q_ge := hdq
    H1_Q_le := hq
    H1_target_deg := ?_
    H1_other_deg := ?_
    H2_codeg := ?_
    C1_matching := ?_
    C1_minimal := fun C hC B hB hsub =>
      (Finset.mem_filter.1 hB).2 C (Finset.mem_filter.1 hC).1 hsub
    C2_one_pin := ?_
    C3_multi_pin := ?_
    C4_pair_res := ?_
    C5_pair_common := ?_ }
  · intro r hr
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.1 hr
    rw [graphColorHost_target_deg]; exact hdeg e
  · rintro (e | ⟨u,c⟩) hr
    · exact (hr (Finset.mem_image_of_mem _ (Finset.mem_univ e))).elim
    · exact graphColorHost_other_deg G L' hd g φ u c
  · intro a b hab
    have hc := graphColorHost_codeg_le G L' g φ a b hab
    calc _ ≤ (1 : ℝ) := by exact_mod_cast hc
         _ ≤ _ := by rw [hβ]; exact Real.one_le_rpow h1 (by norm_num)
  · intro C hc
    obtain ⟨hm,T,_⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
    exact ⟨hm,(by have := T.hk; omega),hsizes C hc⟩
  · intro j hj _ x
    have hc := graphColorHost_one_pin G L' hd hl hok x (j := j) (g := g)
    have hu : (if Even j then Q else 0) ≤ Q := by split <;> omega
    have hnat := hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu _))
    calc _ ≤ ((Q + (if φ.isSome then 1 else 0) : ℕ) : ℝ)*(D:ℝ)^(j-2) := by exact_mod_cast hnat
         _ ≤ (hp.Γ*D)*(D:ℝ)^(j-2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
         _ = _ := by rw [mul_assoc,← pow_succ',show j-2+1 = j-1 by omega]
  · intro j _ hj b hb hbj P hP
    have hc := graphColorHost_multi_pin G L' (j := j) hd hD hq' hl hok P (by omega) (by omega) (g := g)
    rw [hP] at hc
    let K := (2*hp.ℓ)^hp.ℓ*4
    have hk : (2*j)^b*4 ≤ K := by
      apply Nat.mul_le_mul_right
      exact (Nat.pow_le_pow_left (by omega : 2*j ≤ 2*hp.ℓ) b).trans
        (Nat.pow_le_pow_right (by have := hp.hℓ; omega) (by omega))
    have hsq : K^2 ≤ D := (le_max_right _ _).trans hlarge
    have hk' : (K : ℝ) ≤ (D : ℝ)^(1/2 : ℝ) := by
      have hsq' : (K : ℝ)^2 ≤ D := by exact_mod_cast hsq
      calc (K : ℝ) = ((K : ℝ)^2)^(1/2 : ℝ) := by
             rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num
           _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) hsq' (by norm_num)
    calc _ ≤ (K : ℝ)*(D : ℝ)^(j-b-1) := by exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hk)
         _ ≤ (D : ℝ)^(1/2 : ℝ)*(D : ℝ)^(j-b-1) :=
           mul_le_mul_of_nonneg_right hk' (by positivity)
         _ = (D : ℝ)^(((j-b : ℕ) : ℝ)-hp.β) := by
           rw [← Real.rpow_natCast (D : ℝ) (j-b-1),← Real.rpow_add hpos,hβ]
           congr 1
           rw [Nat.cast_sub (by omega : 1 ≤ j-b)]; push_cast; ring
  · intro x r
    change (((H.pairNbrs x).filter _).card : ℝ) ≤ _
    rw [hpair,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
    exact Real.rpow_nonneg hpos.le _
  · intro x y _
    change (((H.pairNbrs x) ∩ H.pairNbrs y).card : ℝ) ≤ _
    rw [hpair,Finset.empty_inter,Finset.card_empty,Nat.cast_zero]
    exact Real.rpow_nonneg hpos.le _

lemma graphColorHost_list_satisfiesHypotheses (g : ℕ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ (D Q : ℕ), D₀ ≤ D → D ≤ Q → (Q : ℝ) ≤ 2*D →
      ∀ {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L' : G.edgeSet → Finset (Fin N)),
      G.maxDegree ≤ D → (∀ e, (L' e).card = Q) →
      (graphColorHost G L' g none).SatisfiesHypotheses (graphListHostParams g) D Q := by
  refine ⟨graphHostThreshold (graphListHostParams g).ℓ,le_trans (by decide : 1 ≤ 16) (le_max_left _ _),?_⟩
  intro D Q hlarge hdq hq n N G inst L' hd hl
  apply graphHost_verify G L' _ hd hlarge rfl rfl hdq hq
  · have h : Q ≤ 2*D := by exact_mod_cast hq
    omega
  · intro ψ h; cases h
  · intro e; rw [hl e]
    exact ⟨by change (1-(1/8 : ℝ))*Q ≤ Q; linarith [Nat.cast_nonneg (α := ℝ) Q],le_rfl⟩
  · intro C hc
    obtain ⟨_,_,h⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
    rcases h with ⟨_,hh,_⟩ | ⟨_,_,_,_,_,_,hh,_⟩
    · exact hh.trans (le_max_right _ _)
    · cases hh
  · simpa [graphListHostParams] using hq

lemma graphColorHost_total_satisfiesHypotheses (g : ℕ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ (D N : ℕ), D₀ ≤ D → D ≤ N → (N : ℝ) ≤ 3*D →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L' : G.edgeSet → Finset (Fin N)),
      G.maxDegree ≤ D → ∀ φ : Fin n → Fin N, (∀ u v, G.Adj u v → φ u ≠ φ v) →
        (∀ e, L' e = Finset.univ.filter (fun c => ∀ v ∈ e.val, c ≠ φ v)) →
        (graphColorHost G L' g (some φ)).SatisfiesHypotheses (graphTotalHostParams g) D N := by
  refine ⟨graphHostThreshold (graphTotalHostParams g).ℓ,le_trans (by decide : 1 ≤ 16) (le_max_left _ _),?_⟩
  intro D N hlarge hdq hq n G inst L' hd φ hφ hl
  have h16 : 16 ≤ D := (le_max_left _ _).trans hlarge
  apply graphHost_verify G L' _ hd hlarge rfl rfl hdq hq
  · exact_mod_cast hq
  · intro ψ hh; obtain rfl := Option.some.inj hh
    exact ⟨hφ,fun e c hc => (Finset.mem_filter.1 (hl e ▸ hc)).2⟩
  · intro e
    rw [hl e,graphTotal_list_card G hφ e]
    exact ⟨graphTotal_target_degree_lower (h16.trans hdq),Nat.sub_le _ _⟩
  · intro C hc
    obtain ⟨_,_,h⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
    rcases h with ⟨_,hh,_⟩ | ⟨hh,_⟩ <;> exact le_trans (by omega : C.card ≤ g-1) (le_max_right _ _)
  · change ((N+1 : ℕ) : ℝ) ≤ 4*D
    have h : (16 : ℝ) ≤ D := by exact_mod_cast h16
    push_cast; linarith

/-- Rigid prescriptions containing the pin set. Their induced coloring is defined on exactly
the cycle edges. The cutoff also allows this family to count the longer erasure witnesses. -/
def graphRigidPinSets (φ : Fin n → Fin N) (g j : ℕ) (P : Finset (GraphAssign L')) :
    Finset (Finset (GraphAssign L')) :=
  Finset.univ.filter fun C => P ⊆ C ∧ C.card = j ∧ j < g ∧ 3 ∣ j ∧
    (graphColorHost G L' g (some φ)).IsMatching C ∧
    ∃ T : GraphCycle G j, IsRigidGraphCycle G φ (graphColoringOf L' C) T ∧
      ∀ x ∈ C, x.val.1 ∈ Set.range T.es

private lemma rigidPin_root_geometry {φ : Fin n → Fin N} {g j : ℕ} {P C : Finset (GraphAssign L')}
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v)
    (hh : C ∈ graphRigidPinSets G L' φ g j P) {x : GraphAssign L'} (hx : x ∈ P) :
    ∃ T : GraphCycle G j, T.vs ∈ rootedFrames G j x.val.1 ∧
      x.val.2 = φ (T.vs (T.idx 2)) ∧
      GraphPattern G L' C T (rigidCycleEdgeCol (φ x.val.1.val.out.1) (φ x.val.1.val.out.2) x.val.2) := by
  obtain ⟨hs,_,_,_,hm,A,hr,hE⟩ := (Finset.mem_filter.1 hh).2
  obtain ⟨i,hi⟩ := hE x (hs hx)
  obtain ⟨T,hz,ho,he,her,hvr⟩ := graphCycle_orient G A i x.val.1 hi
  let Φ := graphColoringOf L' C
  have hT : IsRigidGraphCycle G φ Φ T := by
    obtain ⟨hcol,a,b,c,hv,hc⟩ := hr
    have ev (i : Fin j) : T.es i ∈ Set.range A.es := her ▸ (Set.mem_range_self i)
    have vv (i : Fin j) : T.vs i ∈ Set.range A.vs := hvr ▸ (Set.mem_range_self i)
    exact ⟨fun i => by obtain ⟨l,hl⟩ := ev i; exact hl ▸ hcol l, a,b,c,
      fun i => by obtain ⟨l,hl⟩ := vv i; exact hl ▸ hv l,
      fun i => by obtain ⟨l,hl⟩ := ev i; exact hl ▸ hc l⟩
  have compat : GraphCompatible G φ Φ := fun e v c hv hc => hl e c (graphColoringOf_mem L' hc).choose v hv
  have col (y : GraphAssign L') (hy : y ∈ C) : Φ y.val.1 = some y.val.2 :=
    (graphColoringOf_eq_some_iff G L' hm).2 ⟨y.property,hy⟩
  have forced := rigidGraphCycle_forced_cols hφ (graphColoringOf_proper G L' hm) compat T hT
    (he.symm ▸ col x (hs hx))
  let f := rigidCycleEdgeCol (φ x.val.1.val.out.1) (φ x.val.1.val.out.2) x.val.2
  have hc (i : Fin j) : Φ (T.es i) = some (f i.val) := by
    simpa only [f,T.idx_val,hz,ho] using forced i.val
  have hroot : Φ (T.es (T.idx 0)) = some x.val.2 := he.symm ▸ col x (hs hx)
  have hthird := (rigidGraphCycle_edge_uniquely_extends hφ (graphColoringOf_proper G L' hm)
    compat T hT 0).2
  refine ⟨T,Finset.mem_filter.2 ⟨Finset.mem_univ _,T,rfl,hz,ho⟩,
    Option.some.inj (hroot.symm.trans hthird),fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨l,hh⟩ := her.symm ▸ hE y hy
    exact ⟨l,hh,Option.some.inj ((hc l).symm.trans (hh.symm ▸ col y hy))⟩
  · rintro ⟨l,hh,hf⟩
    have hcol := hc l
    change f l.val = y.val.2 at hf
    rw [hh,hf] at hcol
    exact ((graphColoringOf_eq_some_iff G L' hm).1 hcol).choose_spec

lemma rigidGraphCycle_one_pin_le {D g j : ℕ} (hd : G.maxDegree ≤ D)
    {φ : Fin n → Fin N} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v) (x : GraphAssign L') :
    (graphRigidPinSets G L' φ g j {x}).card ≤ D^(j-2) := by
  let S := graphRigidPinSets G L' φ g j {x}
  let f := rigidCycleEdgeCol (φ x.val.1.val.out.1) (φ x.val.1.val.out.2) x.val.2
  let W (C : Finset (GraphAssign L')) (V : Fin j → Fin n) :=
    ∃ T : GraphCycle G j, T.vs = V ∧ GraphPattern G L' C T f
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hh | ⟨C,hC⟩
  · simp [hh]
  · have wit := fun C (hc : C ∈ S) => rigidPin_root_geometry G L' hφ hl hc (Finset.mem_singleton_self x)
    obtain ⟨T,_,_⟩ := wit C hC
    have bound := count_by_frames G L' (K := 1) S (rootedFrames G j x.val.1) W
      (fun C hc => by obtain ⟨T,ht,_,hp⟩ := wit C hc; exact ⟨T.vs,ht,T,rfl,hp⟩)
      (fun V _ => Finset.card_le_one.2 (fun A ha B hb => by
        obtain ⟨T,ht,hp⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨U,hu,hp'⟩ := (Finset.mem_filter.1 hb).2
        exact graphPattern_unique G L' hp hp' (ht.trans hu.symm)))
    rw [one_mul] at bound
    exact bound.trans (card_rootedFrames G hd T.hk _)

lemma rigidGraphCycle_multi_pin_le {D g j : ℕ} (hd : G.maxDegree ≤ D) (hD : 1 ≤ D)
    {φ : Fin n → Fin N} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v) (P : Finset (GraphAssign L'))
    (hb : 2 ≤ P.card) (hj : P.card < j) :
    (graphRigidPinSets G L' φ g j P).card ≤ (2*j)^P.card * D^(j-P.card-1) := by
  let S := graphRigidPinSets G L' φ g j P
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hh | ⟨C₀,h₀⟩
  · simp [hh]
  · obtain ⟨x,hx⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
    let f := rigidCycleEdgeCol (φ x.val.1.val.out.1) (φ x.val.1.val.out.2) x.val.2
    let F (τ : P → Fin j × Bool) := (rootedFrames G j x.val.1).filter (pinsAt G L' P τ)
    let W (C : Finset (GraphAssign L')) (V : Fin j → Fin n) :=
      ∃ T : GraphCycle G j, T.vs = V ∧ GraphPattern G L' C T f
    let B (τ : P → Fin j × Bool) := S.filter fun C => ∃ V ∈ F τ, W C V
    have cover : S ⊆ Finset.univ.biUnion B := by
      intro C hc
      obtain ⟨T,ht,_,hp⟩ := rigidPin_root_geometry G L' hφ hl hc hx
      have hs := (Finset.mem_filter.1 hc).2.1
      obtain ⟨τ,hτ⟩ := choose_positions G L' (P := P) (T := T) (fun y hy =>
        ((hp y).1 (hs hy)).imp (fun _ he => he.1))
      exact Finset.mem_biUnion.2 ⟨τ,Finset.mem_univ _,Finset.mem_filter.2 ⟨hc,T.vs,
        Finset.mem_filter.2 ⟨ht,hτ⟩,T,rfl,hp⟩⟩
    obtain ⟨hs,_,_,_,hm,_⟩ := (Finset.mem_filter.1 h₀).2
    have each (τ) : (B τ).card ≤ D^(j-P.card-1) := by
      have hu := count_by_frames G L' (K := 1) (B τ) (F τ) W
        (fun _ hc => (Finset.mem_filter.1 hc).2) (fun V _ => Finset.card_le_one.2 (fun A ha B hb' => by
          obtain ⟨T,ht,hp⟩ := (Finset.mem_filter.1 ha).2
          obtain ⟨U,hu,hp'⟩ := (Finset.mem_filter.1 hb').2
          exact graphPattern_unique G L' hp hp' (ht.trans hu.symm)))
      rw [one_mul] at hu
      have hc := card_placedFrames G L' hd hD (by omega) P x hx hj
        (fun a ha b hb' => hm a (hs ha) b (hs hb')) τ
      refine hu.trans (hc.trans (Nat.pow_le_pow_right hD ?_))
      split <;> omega
    calc _ ≤ ∑ τ, (B τ).card := (Finset.card_le_card cover).trans Finset.card_biUnion_le
         _ ≤ ∑ _τ : P → Fin j × Bool, D^(j-P.card-1) := Finset.sum_le_sum fun τ _ => each τ
         _ = _ := by simp [Nat.mul_comm]


/-- Rigid prescriptions of size `j` passing through a specified edge, with any root color. -/
def graphRigidSetsAtEdge (φ : Fin n → Fin N) (g j : ℕ) (e : G.edgeSet) :
    Finset (Finset (GraphAssign L')) :=
  (graphRigidPinSets G L' φ g j ∅).filter fun C => ∃ x ∈ C, x.val.1 = e

lemma graphRigidSetsAtEdge_card_le {D g j : ℕ} (hd : G.maxDegree ≤ D)
    {φ : Fin n → Fin N} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v) (e : G.edgeSet) :
    (graphRigidSetsAtEdge G L' φ g j e).card ≤ D^(j-2) := by
  let S := graphRigidSetsAtEdge G L' φ g j e
  let W (C : Finset (GraphAssign L')) (V : Fin j → Fin n) := ∃ T : GraphCycle G j,
    T.vs = V ∧ GraphPattern G L' C T
      (rigidCycleEdgeCol (φ e.val.out.1) (φ e.val.out.2) (φ (V (T.idx 2))))
  have wit (C : Finset (GraphAssign L')) (hc : C ∈ S) :
      ∃ V ∈ rootedFrames G j e, W C V := by
    obtain ⟨hold,x,hx,he⟩ := Finset.mem_filter.1 hc
    have hp : C ∈ graphRigidPinSets G L' φ g j {x} :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _,Finset.singleton_subset_iff.2 hx,
        (Finset.mem_filter.1 hold).2.2⟩
    obtain ⟨T,ht,hcol,hp'⟩ := rigidPin_root_geometry G L' hφ hl hp (Finset.mem_singleton_self x)
    exact ⟨T.vs,he ▸ ht,T,rfl,by simpa only [he,hcol] using hp'⟩
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hh | ⟨C,hC⟩
  · simp [hh]
  · obtain ⟨_,_,T,_,_⟩ := wit C hC
    have bound := count_by_frames G L' (K := 1) S (rootedFrames G j e) W wit
      (fun V _ => Finset.card_le_one.2 (fun A ha B hb => by
        obtain ⟨T,ht,hp⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨U,hu,hp'⟩ := (Finset.mem_filter.1 hb).2
        exact graphPattern_unique G L' hp hp' (ht.trans hu.symm)))
    rw [one_mul] at bound
    exact bound.trans (card_rootedFrames G hd T.hk e)

/-- A prescribed vertex coloring fixes the third color after the geometry is chosen. -/
lemma graphRigidSetsAtVertex_card_le {D g j : ℕ} (hd : G.maxDegree ≤ D) (hj : 3 ≤ j)
    {φ : Fin n → Fin N} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v) (v : Fin n) :
    ((graphEdgesAt G v).biUnion (graphRigidSetsAtEdge G L' φ g j)).card ≤ D^(j-1) := by
  calc _ ≤ ∑ e ∈ graphEdgesAt G v, (graphRigidSetsAtEdge G L' φ g j e).card := Finset.card_biUnion_le
       _ ≤ ∑ _e ∈ graphEdgesAt G v, D^(j-2) := Finset.sum_le_sum fun e _ =>
         graphRigidSetsAtEdge_card_le G L' hd hφ hl e
       _ = (graphEdgesAt G v).card * D^(j-2) := by simp
       _ ≤ D * D^(j-2) := Nat.mul_le_mul_right _ (card_graphEdgesAt_le G hd v)
       _ = D^(j-1) := by rw [← pow_succ',show j-2+1 = j-1 by omega]

lemma rigidGraphCycle_prescription {g j : ℕ} {φ : Fin n → Fin N} {M : Finset (GraphAssign L')}
    (hm : (graphColorHost G L' g (some φ)).IsMatching M)
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hc : GraphCompatible G φ (graphColoringOf L' M))
    (T : GraphCycle G j) (hr : IsRigidGraphCycle G φ (graphColoringOf L' M) T) (hj : j < g) :
    ∃ C ⊆ M, C ∈ graphRigidPinSets G L' φ g j ∅ ∧
      ∀ i, ∃ x ∈ C, x.val.1 = T.es i ∧ graphColoringOf L' M (T.es i) = some x.val.2 := by
  obtain ⟨hd,_,_,_,_,_,force⟩ := rigidGraphCycle_structure hφ (graphColoringOf_proper G L' hm) hc T hr
  let f := rigidCycleEdgeCol (φ (T.vs (T.idx 0))) (φ (T.vs (T.idx 1))) (φ (T.vs (T.idx 2)))
  have he (i : Fin j) : graphColoringOf L' M (T.es i) = some (f i.val) := by
    simpa only [f,T.idx_val] using force i.val
  obtain ⟨C,hs,hcard,hp⟩ := graphPattern_of_colored G L' hm T f he
  have full := graphPattern_full G L' hp hcard
  have hm' : (graphColorHost G L' g (some φ)).IsMatching C :=
    fun x hx y hy => hm x (hs hx) y (hs hy)
  have agree (i : Fin j) : graphColoringOf L' M (T.es i) = graphColoringOf L' C (T.es i) := by
    obtain ⟨x,hx,hE,hc'⟩ := full i
    have h₁ := he i
    have h₂ : graphColoringOf L' C x.val.1 = some x.val.2 :=
      (graphColoringOf_eq_some_iff G L' hm').2 ⟨x.property,hx⟩
    rw [hc'] at h₁
    exact h₁.trans (hE.symm ▸ h₂.symm)
  refine ⟨C,hs,Finset.mem_filter.2 ⟨Finset.mem_univ _,Finset.empty_subset _,hcard,hj,hd,hm',T,
    by simpa only [IsRigidGraphCycle,agree] using hr,fun x hx => ?_⟩,fun i => ?_⟩
  · obtain ⟨i,hi,_⟩ := (hp x).1 hx
    exact ⟨i,hi⟩
  · obtain ⟨x,hx,hE,hc'⟩ := full i
    exact ⟨x,hx,hE.symm,hc' ▸ he i⟩

lemma graphRigidSetsAtVertex_weight_le {D g j : ℕ} (hd : G.maxDegree ≤ D) (hD : 0 < D)
    (hj : 3 ≤ j) {φ : Fin n → Fin N} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v) (v : Fin n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((graphEdgesAt G v).biUnion (graphRigidSetsAtEdge G L' φ g j)).card : ℝ) * (ρ/D)^j ≤ ρ^j/D := by
  have hd' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hb := graphRigidSetsAtVertex_card_le G L' (g := g) hd hj hφ hl v
  calc _ ≤ (D : ℝ)^(j-1) * (ρ/D)^j :=
         mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (pow_nonneg (div_nonneg hρ hd'.le) _)
       _ = ρ^j/D := by
         rw [div_pow,show (D : ℝ)^j = (D : ℝ)^(j-1)*(D : ℝ) by
           rw [← pow_succ,show j-1+1 = j by omega]]
         field_simp [hd'.ne']

end GraphColorHost

end

end CFJM.Erasure
