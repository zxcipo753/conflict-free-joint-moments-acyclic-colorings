import CFJM.Erasure.GraphErasure
import CFJM.Erasure.HyperRegimes

/-! # Rooted moments for simple graphs -/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

section EdgeIndex

variable {n m N : ℕ} {G : SimpleGraph (Fin n)} (d : Fin m ≃ G.edgeSet)

private def indexedGraph : UniformHypergraph (Fin n) (Fin m) 2 where
  verts i := (d i).val.toFinset
  unif i := sym2_toFinset_card_of_edge G (d i)

private lemma indexedMem {i : Fin m} {v : Fin n} :
    v ∈ (indexedGraph d).verts i ↔ v ∈ (d i).val := Sym2.mem_toFinset

private lemma indexedDegree [DecidableRel G.Adj] {D : ℕ} (hd : G.maxDegree ≤ D) :
    (indexedGraph d).MaxDegLe D := by
  intro v
  let S := Finset.univ.filter fun i => v ∈ (indexedGraph d).verts i
  have hs : S.map d.toEmbedding ⊆ graphEdgesAt G v := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,(indexedMem d).1 (Finset.mem_filter.1 hi).2⟩
  change S.card ≤ D
  simpa only [Finset.card_map] using (Finset.card_le_card hs).trans (card_graphEdgesAt_le G hd v)

private lemma indexedCodegree : (indexedGraph d).MaxCodegLe 1 := by
  intro u v huv
  apply Finset.card_le_one.2
  intro i hi j hj
  obtain ⟨hu,hv⟩ := (Finset.mem_filter.1 hi).2
  obtain ⟨hu',hv'⟩ := (Finset.mem_filter.1 hj).2
  exact d.injective (graphEdge_unique_of_mem G huv ((indexedMem d).1 hu) ((indexedMem d).1 hv)
    ((indexedMem d).1 hu') ((indexedMem d).1 hv'))

private def indexPath {j : ℕ} (P : GraphPath G j) : BergePath (indexedGraph d) j where
  vs := P.vs
  es i := d.symm (P.es i)
  vs_inj := P.vs_inj
  es_inj := d.symm.injective.comp (GraphPath.es_inj G P)
  inc_left i := (indexedMem d).2 (by rw [d.apply_symm_apply,P.edge_eq]; simp)
  inc_right i := (indexedMem d).2 (by rw [d.apply_symm_apply,P.edge_eq]; simp)

private def indexCycle {j : ℕ} (T : GraphCycle G j) : BergeCycle (indexedGraph d) j where
  hk := by have := T.hk; omega
  vs := T.vs
  es i := d.symm (T.es i)
  vs_inj := T.vs_inj
  es_inj := d.symm.injective.comp T.es_inj
  inc_left i := (indexedMem d).2 (by rw [d.apply_symm_apply,T.edge_eq]; simp)
  inc_right i := (indexedMem d).2 (by rw [d.apply_symm_apply,T.edge_eq]; exact Sym2.mem_mk_right _ _)

private def unindexCycle {j : ℕ} (hj : 3 ≤ j) (T : BergeCycle (indexedGraph d) j) :
    GraphCycle G j where
  hk := hj
  vs := T.vs
  es i := d (T.es i)
  vs_inj := T.vs_inj
  edge_eq i := by
    have hi : i ≠ graphNext i := by
      intro he
      have h := congrArg Fin.val he
      change i.val = (i.val + 1) % j at h
      by_cases hs : i.val + 1 < j
      · rw [Nat.mod_eq_of_lt hs] at h; omega
      · rw [show i.val + 1 = j by omega,Nat.mod_self] at h; omega
    exact (Sym2.mem_and_mem_iff (T.vs_inj.ne hi)).1
      ⟨(indexedMem d).1 (T.inc_left i),(indexedMem d).1 (T.inc_right i)⟩

variable (L' : G.edgeSet → Finset (Fin N))

private def assignmentIndex : HyperAssign (L' ∘ d) ≃ GraphAssign L' where
  toFun x := ⟨(d x.val.1,x.val.2),x.property⟩
  invFun x := ⟨(d.symm x.val.1,x.val.2),by simpa only [Function.comp_apply,d.apply_symm_apply] using x.property⟩
  left_inv x := Subtype.ext (Prod.ext (d.symm_apply_apply _) rfl)
  right_inv x := Subtype.ext (Prod.ext (d.apply_symm_apply _) rfl)

private def indexSet (M : Finset (GraphAssign L')) : Finset (HyperAssign (L' ∘ d)) :=
  M.map (assignmentIndex d L').symm.toEmbedding

private lemma mem_indexSet {M : Finset (GraphAssign L')} {a : HyperAssign (L' ∘ d)} :
    a ∈ indexSet d L' M ↔ assignmentIndex d L' a ∈ M := Finset.mem_map_equiv

private def resourceIndex : HyperRes n m N ≃ GraphRes G N := d.sumCongr (Equiv.refl _)

private lemma indexRes (a : HyperAssign (L' ∘ d)) (u : HyperRes n m N) :
    u ∈ hyperAssignRes (indexedGraph d) (L' ∘ d) a ↔
      resourceIndex d u ∈ graphAssignRes G L' (assignmentIndex d L' a) := by
  cases u with
  | inl i => simp [resourceIndex,hyperAssignRes,graphAssignRes,assignmentIndex]
  | inr p => rcases p with ⟨v,c⟩; simp [resourceIndex,hyperAssignRes,graphAssignRes,assignmentIndex,indexedGraph]

variable [DecidableRel G.Adj]

private lemma indexMatching {M : Finset (GraphAssign L')} {g φ}
    (hm : (graphColorHost G L' g φ).IsMatching M) :
    (hyperColorHost (indexedGraph d) (L' ∘ d) g).IsMatching (indexSet d L' M) := by
  intro a ha b hb hne
  apply Finset.disjoint_left.2
  intro u hu hu'
  exact Finset.disjoint_left.1
    (hm _ ((mem_indexSet d L').1 ha) _ ((mem_indexSet d L').1 hb) ((assignmentIndex d L').injective.ne hne))
    ((indexRes d L' a u).1 hu) ((indexRes d L' b u).1 hu')

private lemma indexColor {M : Finset (GraphAssign L')} {g φ}
    (hm : (graphColorHost G L' g φ).IsMatching M) (i : Fin m) :
    hyperColoringOf (L' ∘ d) (indexSet d L' M) i = graphColoringOf L' M (d i) := by
  have same (c : Fin N) :
      hyperColoringOf (L' ∘ d) (indexSet d L' M) i = some c ↔
        graphColoringOf L' M (d i) = some c := by
    rw [hyperColoringOf_eq_some_iff _ _ (indexMatching d L' hm),graphColoringOf_eq_some_iff _ _ hm]
    exact exists_congr fun _ => mem_indexSet d L'
  cases ha : hyperColoringOf (L' ∘ d) (indexSet d L' M) i with
  | none =>
    cases hb : graphColoringOf L' M (d i) with
    | none => rfl
    | some c => have h := ha.symm.trans ((same c).2 hb); cases h
  | some c => exact ((same c).1 ha).symm

private lemma indexConflictFree {M : Finset (GraphAssign L')} {g φ}
    (hm : (graphColorHost G L' g φ).IsConflictFree M) :
    (hyperColorHost (indexedGraph d) (L' ∘ d) g).IsConflictFree (indexSet d L' M) := by
  refine ⟨indexMatching d L' hm.1,?_⟩
  intro S hS hs
  obtain ⟨_,h4,hg,hev,T,a,b,hab,ha⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2
  let U := unindexCycle d (by omega : 3 ≤ S.card) T
  let f (i : ℕ) := if Even i then a else b
  have col (i : Fin S.card) : graphColoringOf L' M (U.es i) = some (f i.val) := by
    obtain ⟨hc,hmem⟩ := ha i
    exact (graphColoringOf_eq_some_iff G L' hm.1).2 ⟨hc,(mem_indexSet d L').1 (hs hmem)⟩
  let C := graphListSet L' (List.ofFn U.es) f
  have sub : C ⊆ M := graphListSet_ofFn_subset L' U.es f fun i _ => (graphColoringOf_mem L' (col i)).choose_spec
  have size : C.card = S.card := graphListSet_ofFn_card L' U.es f U.es_inj
    fun i => (graphColoringOf_mem L' (col i)).choose
  have pat : GraphPattern G L' C U f := graphListSet_ofFn_mem L' U.es f
  apply graphColorHost_no_raw G L' hm _ sub
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _,fun x hx y hy => hm.1 x (sub hx) y (sub hy),?_⟩
  rw [size]
  exact ⟨U,Or.inl ⟨h4,hg,hev,a,b,hab,pat⟩⟩

omit [DecidableRel G.Adj] in
private lemma indexJoint {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (M : Ω → Finset (GraphAssign L'))
    {s : ℕ} {p : ℝ}
    (h : ∀ F : Finset (GraphAssign L'), F.card ≤ s → μ.probOf {ω | F ⊆ M ω} ≤ p ^ F.card)
    (F : Finset (HyperAssign (L' ∘ d))) (hF : F.card ≤ s) :
    μ.probOf {ω | F ⊆ indexSet d L' (M ω)} ≤ p ^ F.card := by
  let A := F.map (assignmentIndex d L').toEmbedding
  have size : A.card = F.card := Finset.card_map _
  have sub (ω : Ω) : F ⊆ indexSet d L' (M ω) → A ⊆ M ω := by
    intro hs a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.1 ha
    exact (mem_indexSet d L').1 (hs hx)
  have hb := h A (size.symm ▸ hF)
  rw [size] at hb
  exact (μ.probOf_mono (fun ω hω => sub ω hω)).trans hb

private lemma orderedPair {a b c e : Fin N} (h : a < b) (hne : c ≠ e)
    (hp : ({c,e} : Finset (Fin N)) = {a,b}) : (a,b) = (min c e,max c e) := by
  have hc : c = a ∨ c = b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (hp ▸ Finset.mem_insert_self c {e} : c ∈ ({a,b} : Finset (Fin N)))
  have he : e = a ∨ e = b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e) : e ∈ ({a,b} : Finset (Fin N)))
  rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all [min_def,max_def]
  all_goals omega

variable (G)

set_option maxHeartbeats 800000 in
theorem graphZPairs_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) {D Q g L k : ℕ} {ρ z : ℝ} {φ : Option (Fin n → Fin N)}
    (hD : 1 ≤ D) (hg : 4 ≤ g) (hgL : g ≤ L) (hk : 1 ≤ k)
    (hd : G.maxDegree ≤ D) (hQ : ∀ e, (L' e).card ≤ Q) (hQD : (Q : ℝ) ≤ 2 * D)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hz : 0 < z)
    (hm : ∀ ω, (graphColorHost G L' g φ).IsConflictFree (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), F.card ≤ k * L →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ / D) ^ F.card)
    (hr : 4 * ((k * L : ℕ) : ℝ) * L / D ≤ 1 / 2)
    (hb : 10 * (4 * (k : ℝ)^2 + (18 * ρ^(g-2) / (1-ρ)) * D +
      24 * k * (L : ℝ)^3) ≤ z * D) (v : Fin n) :
    μ.probOf {ω | z * D < ((graphZPairs G g L (graphColoringOf L' (M ω)) v).card : ℝ)}
      ≤ (10 : ℝ)⁻¹ ^ k := by
  let d := (Fintype.equivFin G.edgeSet).symm
  have bound := hyperZPairs_tail_le (indexedGraph d) (L' ∘ d) μ (fun ω => indexSet d L' (M ω))
    (m₀ := 1) hD (by decide) (by decide) hg hgL hk (indexedDegree d hd) (indexedCodegree d)
    (fun i => hQ (d i)) (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) D])
    hρ (by simpa using hρ') hz (fun ω => indexConflictFree d L' (hm ω))
    (indexJoint d L' μ M hj) (by convert hr using 1; norm_num) (by convert hb using 1; norm_num) v
  refine (μ.probOf_mono ?_).trans bound
  intro ω h
  simp only [Set.mem_ofPred_eq] at h ⊢
  apply lt_of_lt_of_le h
  exact_mod_cast Finset.card_le_card (show graphZPairs G g L (graphColoringOf L' (M ω)) v ⊆
    hyperZPairs (indexedGraph d) g L (hyperColoringOf (L' ∘ d) (indexSet d L' (M ω))) v from by
      intro p hp
      obtain ⟨hlt,j,hg',hl,hev,T,hc,i,hi⟩ := (Finset.mem_filter.1 hp).2
      obtain ⟨_,_,a,b,hab,hpair,halt⟩ := graphCycle_bichromatic_even_alt G
        (graphColoringOf_proper G L' (hm ω).1) T hc.1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,hlt,j,hg',hl,hev,indexCycle d T,i,a,b,hab,
        orderedPair hlt hab hpair, (indexedMem d).2 (by simpa only [indexCycle,d.apply_symm_apply] using hi),?_⟩
      intro t
      simpa only [indexCycle,indexColor d L' (hm ω).1,d.apply_symm_apply] using halt t)

set_option maxHeartbeats 800000 in
theorem graphPathPairs_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) {D Q g L k : ℕ} {ρ : ℝ} {φ : Option (Fin n → Fin N)}
    (hD : 1 ≤ D) (hL : 8 ≤ L / 2) (he : Even (L / 2)) (hk : 1 ≤ k)
    (hd : G.maxDegree ≤ D) (hQ : ∀ e, (L' e).card ≤ Q) (hQD : (Q : ℝ) ≤ 2 * D)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hm : ∀ ω, (graphColorHost G L' g φ).IsConflictFree (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), F.card ≤ k * (L/2) →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ / D) ^ F.card)
    (hr : 4 * ((k * (L/2) : ℕ) : ℝ) * ((L/2 : ℕ) : ℝ) / D ≤ 1 / 2)
    (hb : ((3 : ℝ)*D)^2 * ρ^(L/2-1) +
      48 * ((k * (L/2) : ℕ) : ℝ) * ((L/2 : ℕ) : ℝ) * D * ρ^((L/2)/2) ≤ 1)
    (v : Fin n) :
    μ.probOf {ω | 201 * (k : ℝ)^2 <
      ((graphPathPairs G (L/2) (graphColoringOf L' (M ω)) v).card : ℝ)} ≤ (10 : ℝ)⁻¹ ^ k := by
  let d := (Fintype.equivFin G.edgeSet).symm
  have bound := hyperPathPairs_tail_le (indexedGraph d) (L' ∘ d) μ (fun ω => indexSet d L' (M ω))
    (m₀ := 1) hD (by decide) (by decide) hL he hk (indexedDegree d hd) (indexedCodegree d)
    (fun i => hQ (d i)) (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) D])
    hρ (by simpa using hρ') (fun ω => indexConflictFree d L' (hm ω)) (indexJoint d L' μ M hj)
    (by convert hr using 1; norm_num) (by convert hb using 1; norm_num) v
  refine (μ.probOf_mono ?_).trans bound
  intro ω h
  simp only [Set.mem_ofPred_eq] at h ⊢
  apply lt_of_lt_of_le h
  exact_mod_cast Finset.card_le_card (show graphPathPairs G (L/2) (graphColoringOf L' (M ω)) v ⊆
    hyperPathPairs (indexedGraph d) (L/2) (hyperColoringOf (L' ∘ d) (indexSet d L' (M ω))) v from by
      intro p hp
      obtain ⟨hlt,P,hv,hc⟩ := (Finset.mem_filter.1 hp).2
      obtain ⟨a,b,hab,hpair,halt⟩ := graphPath_bichromatic_alt G (by omega)
        (graphColoringOf_proper G L' (hm ω).1) P hlt.ne hc.1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,hlt,indexPath d P,a,b,hab,
        by simpa only [min_eq_left hlt.le,max_eq_right hlt.le,Prod.eta] using hpair.symm,hv,?_⟩
      intro t
      simpa only [indexPath,indexColor d L' (hm ω).1,d.apply_symm_apply] using halt t)

end EdgeIndex
section RigidMoment

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (L' : G.edgeSet → Finset (Fin N))

private def prescribedEdges (C : Finset (GraphAssign L')) : Finset G.edgeSet :=
  C.image fun a => a.val.1

private lemma rigidSupport {φ : Fin n → Fin N} {j g : ℕ} {C M : Finset (GraphAssign L')}
    (hC : C ∈ graphRigidPinSets G L' φ g j ∅) (hm : (graphColorHost G L' g (some φ)).IsMatching M)
    (hs : C ⊆ M) : ∃ T : GraphCycle G j, IsRigidGraphCycle G φ (graphColoringOf L' M) T ∧
      prescribedEdges G L' C = graphCycleEdges G T := by
  obtain ⟨_,_,_,_,_,T,⟨hc,a,b,c,hv,he⟩,hr⟩ := (Finset.mem_filter.1 hC).2
  have inc (i : Fin j) (z : Fin N) (hz : graphColoringOf L' C (T.es i) = some z) :
      graphColoringOf L' M (T.es i) = some z := by
    obtain ⟨ha,hmem⟩ := graphColoringOf_mem L' hz
    exact (graphColoringOf_eq_some_iff G L' hm).2 ⟨ha,hs hmem⟩
  refine ⟨T,⟨fun i => ?_,a,b,c,hv,fun i => (he i).imp (inc i a) (fun h => h.imp (inc i b) (inc i c))⟩,?_⟩
  · obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 (hc i)
    exact Option.isSome_iff_exists.2 ⟨z,inc i z hz⟩
  · ext e
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 h
      obtain ⟨i,hi⟩ := hr x hx
      exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,hi⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 h
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 (hc i)
      obtain ⟨ha,hmem⟩ := graphColoringOf_mem L' hz
      exact Finset.mem_image.2 ⟨⟨(_,z),ha⟩,hmem,rfl⟩

set_option maxHeartbeats 800000 in
theorem graphRigidEdges_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) (φ : Fin n → Fin N) {D g L k : ℕ} {ρ : ℝ}
    (hD : 1 ≤ D) (hg : 3 ≤ g) (hk : 1 ≤ k) (hd : G.maxDegree ≤ D)
    (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hl : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v)
    (hm : ∀ ω, (graphColorHost G L' g (some φ)).IsMatching (M ω))
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hj : ∀ F : Finset (GraphAssign L'), F.card ≤ k*L →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ/D)^F.card)
    (hb : 10 * (ρ^g/(1-ρ)/(D : ℝ)) ≤ k) (v : Fin n) :
    μ.probOf {ω | 21 * (k : ℝ) < ((graphRigidEdges G φ g L (graphColoringOf L' (M ω)) v).card : ℝ)}
      ≤ (10 : ℝ)⁻¹ ^ k := by
  let State := Finset (Finset (GraphAssign L'))
  let pins (s : State) : Finset (GraphAssign L') := s.biUnion id
  let I := (Finset.Icc g L).filter (fun j => 3 ∣ j)
  let cert (j : ℕ) (e : G.edgeSet) := graphRigidSetsAtEdge G L' φ (L+1) j e
  let Inv (i : ℕ) (s : State) := s.card ≤ i ∧
    ∀ C ∈ s, ∃ j ∈ I, C ∈ graphRigidPinSets G L' φ (L+1) j ∅
  let fam (s : State) : Family (State × G.edgeSet) :=
    Family.branch I fun j => Family.branch (graphEdgesAt G v) fun e =>
      Family.branch (cert j e) fun C =>
        Family.guard (Disjoint (pins s) C) (Family.one (insert C s,e))
  let X (ω : Ω) := graphRigidEdges G φ g L (graphColoringOf L' (M ω)) v
  have hsizes {i s} (hi : Inv i s) : (pins s).card ≤ i*L := by
    calc (pins s).card ≤ ∑ C ∈ s, C.card := Finset.card_biUnion_le
         _ ≤ ∑ _C ∈ s, L := Finset.sum_le_sum fun C hC => by
               obtain ⟨j,hj',hr⟩ := hi.2 C hC
               exact (Finset.mem_filter.1 hr).2.2.1.trans_le (Finset.mem_Icc.1 (Finset.mem_filter.1 hj').1).2
         _ = s.card * L := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ hi.1
  have pins_insert (C) (s : State) : pins (insert C s) = C ∪ pins s := by exact Finset.biUnion_insert
  have hdpos : (0 : ℝ) < D := Nat.cast_pos.2 hD
  let p := ρ / (D : ℝ)
  have hp : 0 ≤ p := (div_pos hρ hdpos).le
  have ha : 0 ≤ ρ^g/(1-ρ)/(D : ℝ) :=
    div_nonneg (div_nonneg (pow_nonneg hρ.le _) (sub_pos.2 hρ').le) hdpos.le
  let emptyRes : State → Finset Unit := fun _ => ∅
  let vac : Ω → Finset Unit := fun _ => ∅
  refine moment_tail_of_expansion μ M vac (fun ω => (X ω).card) pins emptyRes Inv
    (fun _ _ hi => ⟨hi.1.trans (Nat.le_succ _),hi.2⟩) ∅ (by exact Finset.biUnion_empty) rfl
    ⟨by simp,fun _ h => (Finset.notMem_empty _ h).elim⟩ k (C_omit := 2*(k : ℝ)) (η := 1) hp zero_le_one (by positivity) ha
    (by have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk; positivity) ?_
    (fun _ s => (fam s).mapVal Prod.fst) ?_ ?_ ?_ (by linarith)
  · intro s hi
    simpa [emptyRes,vac,p] using hj (pins s) (hsizes hi)
  · intro i _ s hi s' h
    obtain ⟨⟨s'',e⟩,hf,rfl⟩ := Family.has_mapVal_iff.1 h
    obtain ⟨j,hj',f,_,C,hC,_,heq⟩ := (show ∃ j ∈ I, ∃ f ∈ graphEdgesAt G v, ∃ C ∈ cert j f,
      Disjoint (pins s) C ∧ (insert C s,f) = (s'',e) from by
        simpa only [fam,Family.has_branch_iff,Family.has_guard_iff,Family.has_one_iff] using hf)
    cases heq
    refine ⟨⟨(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hi.1),?_⟩,?_,Finset.Subset.rfl⟩
    · intro A hA
      rcases Finset.mem_insert.1 hA with rfl | hA
      · exact ⟨j,hj',(Finset.mem_filter.1 hC).1⟩
      · exact hi.2 A hA
    · rw [pins_insert]; exact Finset.subset_union_right
  · intro i hik s hi ω hs _
    have hmatch : (graphColorHost G L' (L+1) (some φ)).IsMatching (M ω) := fun a ha b hb hn => (hm ω) a ha b hb hn
    have hc : GraphCompatible G φ (graphColoringOf L' (M ω)) :=
      fun e u c hu he => hl e c (graphColoringOf_mem L' he).choose u hu
    let B := s.biUnion fun C => (prescribedEdges G L' C).filter fun e => v ∈ e.val
    have repr (C) (hC : C ∈ s) : ∃ j, ∃ T : GraphCycle G j,
        IsRigidGraphCycle G φ (graphColoringOf L' (M ω)) T ∧ prescribedEdges G L' C = graphCycleEdges G T := by
      obtain ⟨j,_,hcert⟩ := hi.2 C hC
      exact ⟨j,rigidSupport G L' hcert hmatch (fun _ h => hs (Finset.mem_biUnion.2 ⟨C,hC,h⟩))⟩
    have count : B.card ≤ 2*k := by
      calc B.card ≤ ∑ C ∈ s, ((prescribedEdges G L' C).filter fun e => v ∈ e.val).card := Finset.card_biUnion_le
           _ ≤ ∑ _C ∈ s, 2 := Finset.sum_le_sum fun C hC => by
             obtain ⟨j,T,_,he⟩ := repr C hC
             rw [he]
             simpa [graphPreviouslyUsedAt] using
               (graphPreviouslyUsedAt_card_le G ({()} : Finset Unit) (m := fun _ => j) (fun _ => T) v)
           _ = 2*s.card := by simp [Nat.mul_comm]
           _ ≤ _ := Nat.mul_le_mul_left _ (hi.1.trans hik.le)
    have cov : ∀ e ∈ X ω \ B, ∃ s', (fam s).Has (s',e) ∧ pins s' ⊆ M ω := by
      intro e he
      obtain ⟨he,hfresh⟩ := Finset.mem_sdiff.1 he
      obtain ⟨hev,j,hlo,hhi,hthree,T,hr,i₀,hroot⟩ := Finset.mem_filter.1 he
      obtain ⟨C,hC,hcert,hall⟩ := rigidGraphCycle_prescription G L' hmatch hφ hc T hr (by omega)
      obtain ⟨x,hx,hxe,_⟩ := hall i₀
      have hce : C ∈ cert j e := Finset.mem_filter.2 ⟨hcert,x,hx,hxe.trans hroot⟩
      obtain ⟨U,hU,hEU⟩ := rigidSupport G L' hcert hmatch hC
      have hrootU : e ∈ graphCycleEdges G U := hEU ▸ Finset.mem_image.2 ⟨x,hx,hxe.trans hroot⟩
      have hdis : Disjoint (pins s) C := by
        apply Finset.disjoint_left.2
        intro a has ha
        obtain ⟨A,hA,haA⟩ := Finset.mem_biUnion.1 has
        obtain ⟨_,V,hV,hEV⟩ := repr A hA
        have same := rigidGraphCycle_same_edges G hφ (graphColoringOf_proper G L' hmatch) hc hU hV
          (e := a.val.1) (hEU ▸ Finset.mem_image_of_mem _ ha) (hEV ▸ Finset.mem_image_of_mem _ haA)
        exact hfresh (Finset.mem_biUnion.2 ⟨A,hA,Finset.mem_filter.2
          ⟨hEV.symm ▸ same ▸ hrootU,(Finset.mem_filter.1 hev).2⟩⟩)
      refine ⟨insert C s,?_,by rw [pins_insert]; exact Finset.union_subset hC hs⟩
      apply Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hlo,hhi⟩,hthree⟩)
      apply Family.has_branch _ _ hev
      apply Family.has_branch _ _ hce
      exact Family.has_guard hdis (Family.has_one _)
    have hcov := Family.card_le_eval_of_cover (fam s) (X ω \ B) (fun s' => pins s' ⊆ M ω) cov
    have hsplit : (X ω).card ≤ B.card + (X ω \ B).card := by
      have hu : X ω ⊆ B ∪ (X ω \ B) := by intro e he; by_cases hb' : e ∈ B <;> simp [hb',he]
      exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hcast : ((X ω).card : ℝ) ≤ B.card + ((X ω \ B).card : ℝ) := by exact_mod_cast hsplit
    have hcount : (B.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast count
    simp only [Family.eval_mapVal,emptyRes,vac,Finset.empty_subset,and_true]
    convert hcast.trans (add_le_add hcount hcov) using 1
    congr 2
    funext a
    split_ifs <;> rfl
  · intro _ _ s _
    simp only [Family.eval_mapVal,fam,Family.eval_branch,Family.eval_guard,Family.eval_one,
      emptyRes,one_pow,mul_one]
    calc _ ≤ ∑ j ∈ I, ∑ e ∈ graphEdgesAt G v, ∑ _C ∈ cert j e, p^j := by
                refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun C hC => ?_
                split
                next h =>
                  have size := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2.2.1
                  rw [pins_insert,Finset.card_union_of_disjoint h.symm,Nat.add_sub_cancel_right,size]
                next => exact pow_nonneg hp _
         _ ≤ ∑ j ∈ I, (ρ^j / (D : ℝ)) := by
              refine Finset.sum_le_sum fun j hj' => ?_
              have h3 : 3 ≤ j := hg.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 hj').1).1
              have hgeom : ∑ e ∈ graphEdgesAt G v, (cert j e).card ≤ D^(j-1) := by
                calc _ ≤ ∑ _e ∈ graphEdgesAt G v, D^(j-2) := Finset.sum_le_sum fun e _ =>
                         graphRigidSetsAtEdge_card_le G L' hd hφ hl e
                     _ = (graphEdgesAt G v).card * D^(j-2) := by simp
                     _ ≤ D * D^(j-2) := Nat.mul_le_mul_right _ (card_graphEdgesAt_le G hd v)
                     _ = _ := by rw [← pow_succ',show j-2+1 = j-1 by omega]
              have hgeom' : ∑ e ∈ graphEdgesAt G v, ((cert j e).card : ℝ) ≤ (D : ℝ)^(j-1) := by
                exact_mod_cast hgeom
              simp only [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
              calc _ ≤ (D : ℝ)^(j-1)*p^j := mul_le_mul_of_nonneg_right hgeom' (pow_nonneg hp _)
                   _ = _ := by
                     dsimp [p]
                     rw [div_pow,show (D : ℝ)^j = (D : ℝ)^(j-1)*D by
                       rw [← pow_succ,show j-1+1 = j by omega]]
                     field_simp [hdpos.ne']
         _ ≤ ∑ j ∈ Finset.Icc g L, ρ^j/(D : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
         _ ≤ _ := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right
                       (sum_Icc_pow_le hρ.le hρ' g L) hdpos.le

end RigidMoment
section EndpointMoment

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  (L' : G.edgeSet → Finset (Fin N))

private def pathList (es : List G.edgeSet) (i : ℕ) : Finset (Fin N) :=
  if hi : i < es.length then L' es[i] else ∅

omit [DecidableRel G.Adj] in
private lemma pathList_card {Q : ℕ} (hl : ∀ e, (L' e).card ≤ Q) (es : List G.edgeSet) (i : ℕ) :
    (pathList L' es i).card ≤ Q := by unfold pathList; split <;> simp_all

omit [DecidableRel G.Adj] in
private lemma pathList_ofFn {j : ℕ} (es : Fin j → G.edgeSet) (i : ℕ) (hi : i < j) :
    pathList L' (List.ofFn es) i = L' (es ⟨i,hi⟩) := by simp [pathList,hi]

private def sharedLabels (C : Finset (Fin N)) (es : List G.edgeSet) : Finset (Fin N × Fin N) :=
  let U := pathList L' es 0 ∪ pathList L' es 1
  (C ×ˢ U) ∪ (U ×ˢ C)

omit [DecidableRel G.Adj] in
private lemma sharedLabels_card {Q : ℕ} (hl : ∀ e, (L' e).card ≤ Q) (C : Finset (Fin N))
    (es : List G.edgeSet) : (sharedLabels L' C es).card ≤ 4*C.card*Q := by
  let U := pathList L' es 0 ∪ pathList L' es 1
  have hU : U.card ≤ Q+Q := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (pathList_card L' hl _ _) (pathList_card L' hl _ _))
  calc _ ≤ (C ×ˢ U).card + (U ×ˢ C).card := Finset.card_union_le _ _
       _ = C.card*U.card+U.card*C.card := by simp only [Finset.card_product]
       _ ≤ C.card*(Q+Q)+(Q+Q)*C.card := Nat.add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_right _ hU)
       _ = _ := by ring

private abbrev PathState := Finset (GraphAssign L') × Finset (Fin N)

private def pathEnds (s : PathState L') (x y : Fin n) :=
  ({x,y} : Finset (Fin n)) ∪ s.1.biUnion fun a => a.val.1.val.toFinset

omit [DecidableRel G.Adj] in
private lemma pathEnds_card (s : PathState L') (x y : Fin n) :
    (pathEnds L' s x y).card ≤ 2+2*s.1.card := by
  calc _ ≤ ({x,y} : Finset _).card + (s.1.biUnion fun a => a.val.1.val.toFinset).card := Finset.card_union_le _ _
       _ ≤ 2 + ∑ a ∈ s.1, a.val.1.val.toFinset.card := Nat.add_le_add Finset.card_le_two Finset.card_biUnion_le
       _ = _ := by simp [sym2_toFinset_card_of_edge G,Nat.mul_comm]

private def addPath (s : PathState L') (j : ℕ) (es : List G.edgeSet) (q : Fin N × Fin N) :
    Family (PathState L' × (Fin N × Fin N)) :=
  let A := graphAltListSet L' es q.1 q.2
  Family.guard (A.card = j ∧ Disjoint s.1 A)
    (Family.one ((s.1 ∪ A,insert q.1 (insert q.2 s.2)),(min q.1 q.2,max q.1 q.2)))

private def pathBranches (s : PathState L') (u v : Fin n) (j : ℕ)
    (labels : List G.edgeSet → Finset (Fin N × Fin N)) :=
  let W := graphGapFam G j u v
  Family.branch W.nodes fun i => Family.branch (labels (W.value i)) (addPath L' s j (W.value i))

private lemma pathBranches_has {s t : PathState L'} {u v : Fin n} {j : ℕ}
    {labels : List G.edgeSet → Finset (Fin N × Fin N)} {p : Fin N × Fin N} :
    (pathBranches L' s u v j labels).Has (t,p) ↔
      ∃ es, (graphGapFam G j u v).Has es ∧ ∃ q ∈ labels es,
        (addPath L' s j es q).Has (t,p) := by
  simp only [pathBranches,Family.has_branch_iff]
  constructor
  · rintro ⟨i,hi,q,hq,h⟩
    exact ⟨_,⟨i,hi,rfl⟩,q,hq,h⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,q,hq,h⟩
    exact ⟨i,hi,q,hq,h⟩

private lemma pathBranches_weight {D : ℕ} (hd : G.maxDegree ≤ D) (s : PathState L') (u v : Fin n)
    {j : ℕ} (hj : 1 ≤ j) (labels : List G.edgeSet → Finset (Fin N × Fin N)) {K : ℝ}
    (hK : 0 ≤ K) (hcard : ∀ es, ((labels es).card : ℝ) ≤ K) {p : ℝ} (hp : 0 ≤ p) :
    (pathBranches L' s u v j labels).eval (fun a => p^(a.1.1.card-s.1.card)) ≤
      (D : ℝ)^(j-1) * (K*p^j) := by
  let W := graphGapFam G j u v
  change (Family.branch W.nodes _).eval _ ≤ _
  rw [Family.eval_branch]
  calc _ ≤ ∑ _i ∈ W.nodes, K*p^j := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Family.eval_branch]
              calc _ ≤ ∑ _q ∈ labels (W.value i), p^j := by
                         refine Finset.sum_le_sum fun q _ => ?_
                         simp only [addPath,Family.eval_guard,Family.eval_one]
                         split
                         next h => rw [card_union_sub_eq_of_disjoint h.2,h.1]
                         next => exact pow_nonneg hp _
                   _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]
                               exact mul_le_mul_of_nonneg_right (hcard _) (pow_nonneg hp _)
       _ ≤ _ := by
         have hc : (W.nodes.card : ℝ) ≤ (D : ℝ)^(j-1) := by
           simpa only [Family.eval,Finset.sum_const,nsmul_eq_mul,mul_one] using graphGapFam_eval_one_le G hd hj u v
         simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (mul_nonneg hK (pow_nonneg hp _))

private lemma addRealPath {M : Finset (GraphAssign L')}
    {s : PathState L'} (hs : s.1 ⊆ M) {j : ℕ} (P : GraphPath G j) (a b : Fin N)
    (hcol : ∀ i : Fin j, graphColoringOf L' M (P.es i) = some (if Even i.val then a else b))
    (hf : ∀ i : Fin j, ∀ z ∈ s.1, z.val.1 ≠ P.es i) :
    ∃ t, (addPath L' s j (List.ofFn P.es) (a,b)).Has (t,(min a b,max a b)) ∧ t.1 ⊆ M := by
  let f (i : ℕ) := if Even i then a else b
  let A := graphAltListSet L' (List.ofFn P.es) a b
  have hA : A ⊆ M := graphListSet_ofFn_subset L' P.es f fun i _ => (graphColoringOf_mem L' (hcol i)).choose_spec
  have hsize : A.card = j := graphListSet_ofFn_card L' P.es f (GraphPath.es_inj G P) fun i => (graphColoringOf_mem L' (hcol i)).choose
  have hdis : Disjoint s.1 A := by
    apply Finset.disjoint_left.2
    intro z hz h
    obtain ⟨i,hi,_⟩ := (graphListSet_ofFn_mem L' P.es f z).1 h
    exact hf i z hz hi.symm
  exact ⟨_,Family.has_guard ⟨hsize,hdis⟩ (Family.has_one _),Finset.union_subset hs hA⟩

/-- The first run of fresh edges after a remembered edge, or before the first such edge.
Both ends of the run belong to the set of named vertices. -/
private lemma sharedPathRun {M : Finset (GraphAssign L')} {g : ℕ} {φ : Option (Fin n → Fin N)}
    (hm : (graphColorHost G L' g φ).IsMatching M) (s : PathState L') (hs : s.1 ⊆ M)
    (hCs : ∀ z ∈ s.1, z.val.2 ∈ s.2) {j : ℕ} (hj : 2 ≤ j) (P : GraphPath G j) (a b : Fin N)
    (ha : ∀ i : Fin j, graphColoringOf L' M (P.es i) = some (if Even i.val then a else b))
    (hfresh : ¬(a ∈ s.2 ∧ b ∈ s.2))
    (hpin : ∃ i : Fin j, ∃ z ∈ s.1, z.val.1 = P.es i) :
    ∃ u ∈ pathEnds L' s (P.vs 0) (P.vs (Fin.last j)), ∃ v ∈ pathEnds L' s (P.vs 0) (P.vs (Fin.last j)),
      ∃ l, 1 ≤ l ∧ l ≤ j ∧ ∃ es, (graphGapFam G l u v).Has es ∧
        ∃ q ∈ sharedLabels L' s.2 es, ∃ t, (addPath L' s l es q).Has (t,(min a b,max a b)) ∧ t.1 ⊆ M := by
  let pin (i : Fin j) := ∃ z ∈ s.1, z.val.1 = P.es i
  let V := pathEnds L' s (P.vs 0) (P.vs (Fin.last j))
  have color (i : Fin j) (h : pin i) : (if Even i.val then a else b) ∈ s.2 := by
    obtain ⟨z,hz,he⟩ := h
    have hcol := (graphColoringOf_eq_some_iff G L' hm).2 (show ∃ h : z.val.2 ∈ L' z.val.1,
      ⟨(z.val.1,z.val.2),h⟩ ∈ M from ⟨z.property,hs hz⟩)
    rw [he,ha] at hcol
    exact (Option.some.inj hcol).symm ▸ hCs z hz
  have end_mem (i : Fin j) (h : pin i) (v : Fin n) (hv : v ∈ (P.es i).val) : v ∈ V := by
    obtain ⟨z,hz,he⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z,hz,Sym2.mem_toFinset.2 (he.symm ▸ hv)⟩)
  let i₀ : Fin j := ⟨0,by omega⟩
  let i₁ : Fin j := ⟨1,by omega⟩
  let start := if pin i₀ then 1 else 0
  have hstart : start ≤ 1 := by dsimp only [start]; split <;> omega
  have hsfree : ¬pin ⟨start,by omega⟩ := by
    by_cases h : pin i₀
    · have hc : a ∈ s.2 := by simpa only [i₀,Even.zero,↓reduceIte] using color i₀ h
      have hd : ¬pin i₁ := fun h' => hfresh ⟨hc,by simpa [i₁] using color i₁ h'⟩
      simpa [start,h,i₁] using hd
    · simp [start,h,i₀] at *
  let stops := insert j ((Finset.Ico start j).filter fun t => ∃ ht : t < j, pin ⟨t,ht⟩)
  have hstops : stops.Nonempty := ⟨j,Finset.mem_insert_self _ _⟩
  let stop := stops.min' hstops
  have hmin := stops.min'_mem hstops
  have hstop : stop ≤ j := stops.min'_le _ (Finset.mem_insert_self _ _)
  have stop_info : stop = j ∨ (start ≤ stop ∧ ∃ ht : stop < j, pin ⟨stop,ht⟩) := by
    rcases Finset.mem_insert.1 hmin with h | h
    · exact Or.inl h
    · have hh := Finset.mem_filter.1 h
      exact Or.inr ⟨(Finset.mem_Ico.1 hh.1).1,hh.2⟩
  have hlt : start < stop := by
    rcases stop_info with h | ⟨h,ht,hp⟩
    · omega
    · exact lt_of_le_of_ne h fun he => hsfree ((Fin.ext he : (⟨start,_⟩ : Fin j) = ⟨stop,ht⟩).symm ▸ hp)
  let l := stop-start
  have hlen : start+l = stop := by dsimp [l]; omega
  let R := GraphPath.segment G P start l (by omega)
  have hfree (i : Fin l) : ¬pin ⟨start+i.val,by omega⟩ := by
    intro h
    have hm' : start+i.val ∈ stops := Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨by omega,by omega⟩,by exact ⟨by omega,h⟩⟩)
    have := stops.min'_le _ hm'
    change stop ≤ start+i.val at this
    omega
  have left : R.vs 0 ∈ V := by
    by_cases h : pin i₀
    · have hv := end_mem i₀ h _ (show P.vs i₀.succ ∈ (P.es i₀).val by rw [P.edge_eq]; simp)
      simpa [R,GraphPath.segment,start,h,i₀] using hv
    · simp [R,GraphPath.segment,start,h,V,pathEnds]
  have right : R.vs (Fin.last l) ∈ V := by
    rcases stop_info with hj' | ⟨_,ht,h⟩
    · have he : R.vs (Fin.last l) = P.vs (Fin.last j) := congrArg P.vs (Fin.ext (hlen.trans hj'))
      exact he.symm ▸ Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · let i : Fin j := ⟨stop,ht⟩
      have hv := end_mem i h _ (show P.vs i.castSucc ∈ (P.es i).val by rw [P.edge_eq]; simp)
      exact (show R.vs (Fin.last l) = P.vs i.castSucc from congrArg P.vs (Fin.ext hlen)).symm ▸ hv
  let c := if Even start then a else b
  let e := if Even start then b else a
  have col (i : Fin l) : graphColoringOf L' M (R.es i) = some (if Even i.val then c else e) := by
    simpa only [R,GraphPath.segment,c,e,alt_color_shift_add] using ha ⟨start+i.val,by omega⟩
  have key : (min c e,max c e) = (min a b,max a b) := by
    by_cases h : Even start <;> simp [c,e,h,min_comm,max_comm]
  let es := List.ofFn R.es
  let U := pathList L' es 0 ∪ pathList L' es 1
  have hcU : c ∈ U := by
    apply Finset.mem_union_left
    rw [pathList_ofFn L' R.es 0 (by omega)]
    exact (graphColoringOf_mem L' (by simpa only [Even.zero,↓reduceIte] using col ⟨0,by omega⟩)).choose
  have heither : c ∈ s.2 ∨ e ∈ s.2 := by
    obtain ⟨i,hi⟩ := hpin
    have h := color i hi
    by_cases h₁ : Even i.val <;> by_cases h₂ : Even start <;> simp only [c,e,h₁,h₂,ite_true,ite_false] at h ⊢ <;> first | exact Or.inl h | exact Or.inr h
  have hel : e ∈ s.2 ∨ e ∈ U := by
    by_cases hh : 2 ≤ l
    · right
      apply Finset.mem_union_right
      rw [pathList_ofFn L' R.es 1 (by omega)]
      exact (graphColoringOf_mem L' (by simpa using col ⟨1,by omega⟩)).choose
    · left
      by_cases hp₀ : pin i₀
      · simpa [e,start,hp₀,i₀] using color i₀ hp₀
      · have hstart' : start = 0 := by simp [start,hp₀]
        have ht : stop = 1 := by omega
        obtain ⟨_,ht',hp⟩ := stop_info.resolve_left (by omega)
        simpa [e,hstart',ht] using color ⟨stop,ht'⟩ hp
  have lab : (c,e) ∈ sharedLabels L' s.2 es := by
    rcases hel with he | he
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨hcU,he⟩)
    · rcases heither with hc | hc
      · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨hc,he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨hcU,hc⟩)
  obtain ⟨t,ht,htm⟩ := addRealPath L' (M := M) hs R c e col
    (fun i z hz he => hfree i ⟨z,hz,he⟩)
  exact ⟨_,left,_,right,l,by omega,by omega,es,graphGapFam_has_of_chain G R.vs R.es R.edge_eq,
    (c,e),lab,t,key ▸ ht,htm⟩

variable (G)

set_option maxHeartbeats 800000 in
/-- A fresh segment with both ends specified has at most one free neighbor choice
per internal vertex. This also covers a single fresh edge between consecutive pins. -/
theorem graphAltPathColorPairsCap_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) {D Q g m L k : ℕ} {ρ w : ℝ} {φ : Option (Fin n → Fin N)}
    (hD : 1 ≤ D) (hm : 2 ≤ m) (hmL : m < L) (hd : G.maxDegree ≤ D)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1) (hw : 0 < w)
    (hM : ∀ ω, (graphColorHost G L' g φ).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), F.card ≤ k*L →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ/D)^F.card)
    (hb : 10 * (4*(k : ℝ)^2 + (4*D*(ρ^m/(1-ρ)) +
      (2+2*((k*L : ℕ) : ℝ))^2 * (16*k/(1-ρ)))) ≤ w*D)
    (x y : Fin n) :
    μ.probOf {ω | w*D < ((graphAltPathColorPairsCap G (graphColoringOf L' (M ω)) x y m L).card : ℝ)}
      ≤ (10 : ℝ)⁻¹ ^ k := by
  let labels (es : List G.edgeSet) := pathList L' es 0 ×ˢ pathList L' es 1
  let dFam (s : PathState L') := Family.branch (Finset.Icc m (L-1)) fun j =>
    pathBranches L' s x y j labels
  let sFam (s : PathState L') := Family.branch (pathEnds L' s x y) fun u =>
    Family.branch (pathEnds L' s x y) fun v => Family.branch (Finset.Icc 1 (L-1)) fun j =>
      pathBranches L' s u v j (sharedLabels L' s.2)
  let fam (s : PathState L') := (dFam s).append (sFam s)
  let Inv (i : ℕ) (s : PathState L') := s.1.card ≤ i*L ∧ s.2.card ≤ 2*i ∧ ∀ a ∈ s.1, a.val.2 ∈ s.2
  let p := ρ/(D : ℝ)
  let A := (2+2*((k*L : ℕ) : ℝ))^2
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hp : 0 ≤ p := (div_pos hρ hDpos).le
  have hden : 0 < 1-ρ := sub_pos.2 hρ'
  let X (ω : Ω) := graphAltPathColorPairsCap G (graphColoringOf L' (M ω)) x y m L
  let H : PathState L' → Finset Unit := fun _ => ∅
  let vac : Ω → Finset Unit := fun _ => ∅
  have calcWeight (j : ℕ) (hj' : 1 ≤ j) (B : ℝ) :
      (D : ℝ)^(j-1)*(B*p^j) = B/(D : ℝ)*ρ^j := by
    dsimp [p]
    rw [div_pow,show (D : ℝ)^j = (D : ℝ)^(j-1)*D by rw [← pow_succ,show j-1+1=j by omega]]
    field_simp [hDpos.ne']
  refine moment_tail_of_expansion μ M vac (fun ω => (X ω).card) Prod.fst H Inv
    (fun i s h => ⟨h.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ i)),
      h.2.1.trans (Nat.mul_le_mul_left 2 (Nat.le_succ i)),h.2.2⟩)
    (∅,∅) rfl rfl (by simp [Inv]) k (pStar := p) (η := 1) (C_omit := 4*(k : ℝ)^2)
    (A₀ := 4*D*(ρ^m/(1-ρ)) + A*(16*k/(1-ρ))) hp zero_le_one (by positivity)
    (by dsimp [A]; positivity) (mul_pos hw hDpos) ?_ (fun _ s => (fam s).mapVal Prod.fst) ?_ ?_ ?_ hb
  · intro s h
    simpa [H,vac,p] using hj s.1 h.1
  · intro i _ s hi s' hs'
    obtain ⟨⟨t,r⟩,ht,rfl⟩ := Family.has_mapVal_iff.1 hs'
    have unpack : ∃ j < L, ∃ es q, (addPath L' s j es q).Has (t,r) := by
      rcases Family.has_append_iff.1 ht with h | h
      · obtain ⟨j,hj',hh⟩ := Family.has_branch_iff.1 h
        obtain ⟨es,_,q,_,h⟩ := (pathBranches_has L').1 hh
        exact ⟨j,(Finset.mem_Icc.1 hj').2.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hmL) Nat.zero_lt_one),es,q,h⟩
      · obtain ⟨_,_,h⟩ := Family.has_branch_iff.1 h
        obtain ⟨_,_,h⟩ := Family.has_branch_iff.1 h
        obtain ⟨j,hj',hh⟩ := Family.has_branch_iff.1 h
        obtain ⟨es,_,q,_,h⟩ := (pathBranches_has L').1 hh
        exact ⟨j,(Finset.mem_Icc.1 hj').2.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hmL) Nat.zero_lt_one),es,q,h⟩
    obtain ⟨j,hL,es,⟨a,b⟩,hh⟩ := unpack
    obtain ⟨⟨hcard,_⟩,heq⟩ := Family.has_guard_iff.1 hh
    have heq' := Family.has_one_iff.1 heq
    cases heq'
    refine ⟨⟨?_,?_,?_⟩,Finset.subset_union_left,Finset.Subset.rfl⟩
    · calc _ ≤ s.1.card + (graphAltListSet L' es a b).card := Finset.card_union_le _ _
           _ ≤ i*L+L := Nat.add_le_add hi.1 (hcard.trans_le hL.le)
           _ = _ := (Nat.succ_mul i L).symm
    · have h₁ := Finset.card_insert_le a (insert b s.2)
      have h₂ := Finset.card_insert_le b s.2
      have := hi.2.1
      dsimp only
      omega
    · intro z hz
      rcases Finset.mem_union.1 hz with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hi.2.2 _ h))
      · obtain ⟨i,_,hc⟩ := (graphListSet_mem L').1 h
        change (if Even i.val then a else b) = z.val.2 at hc
        rw [← hc]; split <;> simp
  · intro i hik s hi ω hs _
    let B := s.2 ×ˢ s.2
    have hB : (B.card : ℝ) ≤ 4*(k : ℝ)^2 := by
      have hc := hi.2.1.trans (Nat.mul_le_mul_left 2 hik.le)
      have := Nat.mul_le_mul hc hc
      rw [show B.card = s.2.card*s.2.card from Finset.card_product _ _]
      exact_mod_cast (show s.2.card*s.2.card ≤ 4*k^2 by nlinarith)
    have cov : ∀ r ∈ X ω \ B, ∃ t, (fam s).Has (t,r) ∧ t.1 ⊆ M ω := by
      intro r hr
      obtain ⟨hr,hn⟩ := Finset.mem_sdiff.1 hr
      obtain ⟨hr',w',hlo,hhi,hpath,_,hc⟩ := (Finset.mem_filter.1 hr).2
      obtain ⟨P,hx,hy,hes,_⟩ := graphWalk_to_graphPath G hpath
      obtain ⟨a,b,hab,hkey,hcol⟩ := graphPath_bichromatic_alt G (by omega)
        (graphColoringOf_proper G L' (hM ω)) P hr'.ne (fun t => hc _ (hes t))
      have hq : (min a b,max a b) = r := by
        simpa only [min_eq_left hr'.le,max_eq_right hr'.le,Prod.eta] using hkey
      have fresh : ¬(a ∈ s.2 ∧ b ∈ s.2) := by
        rintro ⟨ha,hb'⟩
        apply hn
        rw [← hq]
        apply Finset.mem_product.2
        rcases le_total a b with h | h <;> simp [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,ha,hb']
      by_cases hpin : ∃ i, ∃ z ∈ s.1, z.val.1 = P.es i
      · obtain ⟨u,hu,v,hv,l,hl',hlj,es,hgap,q,hlabs,t,ht,htm⟩ := sharedPathRun L' (hM ω) s hs hi.2.2
          (by omega) P a b hcol fresh hpin
        change P.vs (Fin.last w'.length) = y at hy
        rw [hx,hy] at hu hv
        refine ⟨t,Family.has_append_right ?_,htm⟩
        apply Family.has_branch _ _ hu
        apply Family.has_branch _ _ hv
        apply Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hl',(by omega : l ≤ L-1)⟩)
        exact (pathBranches_has L').2 ⟨es,hgap,q,hlabs,hq ▸ ht⟩
      · obtain ⟨t,ht,htm⟩ := addRealPath L' (M := M ω) hs P a b hcol (fun i z hz he => hpin ⟨i,z,hz,he⟩)
        refine ⟨t,Family.has_append_left ?_,htm⟩
        apply Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hlo,(by omega : w'.length ≤ L-1)⟩)
        apply (pathBranches_has L').2
        refine ⟨_,hx ▸ hy ▸ graphGapFam_has_of_chain G P.vs P.es P.edge_eq,(a,b),Finset.mem_product.2 ⟨?_,?_⟩,hq ▸ ht⟩
        · rw [pathList_ofFn L' _ _ (by omega)]
          exact (graphColoringOf_mem L' (by simpa using hcol ⟨0,by omega⟩)).choose
        · rw [pathList_ofFn L' _ _ (by omega)]
          exact (graphColoringOf_mem L' (by simpa using hcol ⟨1,by omega⟩)).choose
    have hc := Family.card_le_eval_of_cover (fam s) (X ω \ B) (fun t => t.1 ⊆ M ω) cov
    have sub : X ω ⊆ B ∪ (X ω \ B) := by intro r hr; by_cases h : r ∈ B <;> simp [h,hr]
    have size : ((X ω).card : ℝ) ≤ B.card+((X ω \ B).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    simp only [H,vac,Finset.empty_subset,and_true,Family.eval_mapVal]
    convert size.trans (add_le_add hB hc) using 1
    congr 2
    funext a
    split_ifs <;> rfl
  · intro i hik s hi
    simp only [H,one_pow,mul_one,Family.eval_mapVal,fam,Family.eval_append]
    apply add_le_add
    · simp only [dFam,Family.eval_branch]
      calc _ ≤ ∑ j ∈ Finset.Icc m (L-1), 4*(D : ℝ)*ρ^j := by
                 refine Finset.sum_le_sum fun j hj' => ?_
                 have h1 := hm.trans (Finset.mem_Icc.1 hj').1
                 have h0 : 1 ≤ j := by omega
                 have hcount (es) : ((labels es).card : ℝ) ≤ (Q : ℝ)^2 := by
                   dsimp [labels]
                   rw [Finset.card_product]
                   exact_mod_cast (show (pathList L' es 0).card*(pathList L' es 1).card ≤ Q^2 by
                     rw [sq]; exact Nat.mul_le_mul (pathList_card L' hl es 0) (pathList_card L' hl es 1))
                 have hb' := pathBranches_weight L' hd s x y h0 labels (sq_nonneg _) hcount hp
                 rw [calcWeight _ h0] at hb'
                 apply hb'.trans (mul_le_mul_of_nonneg_right _ (pow_nonneg hρ.le j))
                 apply (div_le_iff₀ hDpos).2
                 nlinarith [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) Q) hQ]
           _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                         (sum_Icc_pow_le hρ.le hρ' m (L-1)) (by positivity)
    · let V := pathEnds L' s x y
      let B := 16*(k : ℝ)/(1-ρ)
      have ep : V.card ≤ 2+2*(k*L) := (pathEnds_card L' s x y).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (hi.1.trans (Nat.mul_le_mul_right _ hik.le))) _)
      have cols : (s.2.card : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hi.2.1.trans (Nat.mul_le_mul_left _ hik.le)
      have one (u v : Fin n) : ∑ j ∈ Finset.Icc 1 (L-1),
          (pathBranches L' s u v j (sharedLabels L' s.2)).eval (fun a => p^(a.1.1.card-s.1.card)) ≤ B := by
        calc _ ≤ ∑ j ∈ Finset.Icc 1 (L-1), 16*(k : ℝ)*ρ^j := by
                   refine Finset.sum_le_sum fun j hj' => ?_
                   have h1 := (Finset.mem_Icc.1 hj').1
                   have hcount (es) : ((sharedLabels L' s.2 es).card : ℝ) ≤ 4*(s.2.card : ℝ)*Q := by
                     exact_mod_cast sharedLabels_card L' hl s.2 es
                   have h := pathBranches_weight L' hd s u v h1 _ (by positivity) hcount hp
                   rw [calcWeight _ h1] at h
                   apply h.trans (mul_le_mul_of_nonneg_right _ (pow_nonneg hρ.le j))
                   apply (div_le_iff₀ hDpos).2
                   nlinarith [mul_le_mul cols hQ (Nat.cast_nonneg _) (by positivity)]
             _ ≤ B := by
               rw [← Finset.mul_sum]
               have hh := sum_Icc_pow_le hρ.le hρ' 1 (L-1)
               rw [pow_one] at hh
               dsimp [B]
               rw [show 16*(k : ℝ)/(1-ρ) = (16*k)*(1/(1-ρ)) by ring]
               exact mul_le_mul_of_nonneg_left (hh.trans (div_le_div_of_nonneg_right hρ'.le hden.le)) (by positivity)
      simp only [sFam,Family.eval_branch]
      calc _ ≤ ∑ _u ∈ V, ∑ _v ∈ V, B := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => one u v
           _ = (V.card : ℝ)^2*B := by simp [sq,mul_assoc]
           _ ≤ A*B := by
             apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
             exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ep) _

end EndpointMoment

section TwoBlankGeometry

open CFJM.ColoringApps

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private def runColor (a b : Fin N) (len hole i : ℕ) :=
  if Even (if i < hole then i else len-1-i) then b else a

/-- A rooted cycle with its root removed is an oriented return path. The hole
lies strictly inside it. Distances from the nearest end determine the old colors. -/
private structure TwoBlankPath (Ψ : G.edgeSet → Option (Fin N)) (e : G.edgeSet)
    (pc : Fin N × Fin N) (len : ℕ) where
  path : GraphPath G len
  start : path.vs 0 = e.val.out.2
  finish : path.vs (Fin.last len) = e.val.out.1
  hole : Fin len
  left_pos : 0 < hole.val
  right_pos : hole.val+1 < len
  blank : Ψ (path.es hole) = none
  colored : ∀ i : Fin len, i ≠ hole → Ψ (path.es i) = some (runColor pc.1 pc.2 len hole.val i.val)

omit [DecidableRel G.Adj] in
private lemma colorFromStart {l : ℕ} {P : GraphPath G l} {Ψ : G.edgeSet → Option (Fin N)}
    (hp : IsProperPartialGraphColoring G Ψ) {a b : Fin N} (hn : a ≠ b) (hl : 1 ≤ l)
    (h₀ : Ψ (P.es ⟨0,by omega⟩) = some b) (h : ∀ i, Ψ (P.es i) = some a ∨ Ψ (P.es i) = some b)
    (i : Fin l) : Ψ (P.es i) = some (if Even i.val then b else a) := by
  obtain ⟨c,d,hcd,hs,hcol⟩ := graphPath_bichromatic_alt G hl hp P hn h
  have hc : c = b := Option.some.inj ((by simpa using hcol ⟨0,by omega⟩ :
    Ψ (P.es ⟨0,by omega⟩) = some c).symm.trans h₀)
  subst c
  have hd : d = a := by
    have hm := congrArg Prod.fst hs
    have hM := congrArg Prod.snd hs
    dsimp only at hm hM
    rcases le_total b d with h' | h' <;> rcases le_total a b with h'' | h'' <;>
      simp_all
  simpa only [hd] using hcol i

omit [DecidableRel G.Adj] in
private lemma twoBlankPath_of_witness {Ψ : G.edgeSet → Option (Fin N)}
    (hp : IsProperPartialGraphColoring G Ψ) {e f : G.edgeSet} {pc : Fin N × Fin N}
    (hn : pc.1 ≠ pc.2) (hmiss : IsColorMissingAtEnds G Ψ e pc.1)
    {w : Fin n} {p : G.Walk w w} (h6 : 6 ≤ p.length) (hw : GraphTwoBlankWitness G Ψ e f pc p) :
    Nonempty (TwoBlankPath Ψ e pc (p.length-1)) := by
  obtain ⟨hf,hd,hcy,he,hf',hcol,_⟩ := hw
  have rep := Sym2.mk_fst_out_snd_out e.val
  obtain ⟨_,q,hq,heq,hlen,hE⟩ := cycle_extract_path G p hcy (rep.symm ▸ he)
  have hfe : f.val ≠ e.val := fun h => hd _ ⟨Sym2.out_fst_mem _,h.symm ▸ Sym2.out_fst_mem _⟩
  obtain ⟨P,hx,hy,hes,cover⟩ := graphWalk_to_graphPath G hq
  have fq : f.val ∈ q.edges := ((hE _).1 hf').resolve_left (fun h => hfe (h.trans rep))
  obtain ⟨t,ht⟩ := cover f fq
  have ne_root (i : Fin q.length) (h : P.es i = e) : False :=
    heq ((congrArg (fun s => s ∈ q.edges) ((congrArg Subtype.val h).trans rep.symm)).mp (hes i))
  have old (i : Fin q.length) (hi : i ≠ t) := hcol _ ((hE _).2 (Or.inr (hes i))) (ne_root i)
    (fun h => hi (GraphPath.es_inj G P (h.trans ht.symm)))
  let z : Fin q.length := ⟨0,by omega⟩
  let o : Fin q.length := ⟨q.length-1,by omega⟩
  have hleft : e.val.out.2 ∈ (P.es z).val := by
    apply (congrArg (fun v => v ∈ (P.es z).val) hx).mp
    rw [P.edge_eq]; exact Sym2.mem_mk_left _ _
  have hright : e.val.out.1 ∈ (P.es o).val := by
    have hh : o.succ = Fin.last q.length := Fin.ext (by dsimp [o]; omega)
    apply (congrArg (fun v => v ∈ (P.es o).val) hy).mp
    rw [P.edge_eq,hh]; exact Sym2.mem_mk_right _ _
  have hnz : z ≠ t := fun h => hd _ ⟨Sym2.out_snd_mem _,ht ▸ h ▸ hleft⟩
  have hno : o ≠ t := fun h => hd _ ⟨Sym2.out_fst_mem _,ht ▸ h ▸ hright⟩
  have ht0 : 0 < t.val := by by_contra! hh; exact hnz (Fin.ext (by dsimp [z]; omega))
  have ht1 : t.val+1 < q.length := by by_contra! hh; exact hno (Fin.ext (by dsimp [o]; omega))
  have first := (old z hnz).resolve_left (hmiss _ (ne_root z) ⟨_,Sym2.out_snd_mem _,hleft⟩)
  have last := (old o hno).resolve_left (hmiss _ (ne_root o) ⟨_,Sym2.out_fst_mem _,hright⟩)
  rw [show p.length-1 = q.length by omega]
  refine ⟨⟨P,hx,hy,t,ht0,ht1,ht.symm ▸ hf,?_⟩⟩
  intro i hi
  by_cases hlt : i.val < t.val
  · let S := GraphPath.segment G P 0 t.val (by omega)
    have hh (k : Fin t.val) : Ψ (S.es k) = some pc.1 ∨ Ψ (S.es k) = some pc.2 := by
      let l : Fin q.length := ⟨0+k.val,by omega⟩
      exact old l (fun he => by have := congrArg Fin.val he; dsimp [l] at this; omega)
    simpa [S,GraphPath.segment,runColor,hlt] using
      colorFromStart hp hn ht0 (P := S) first hh ⟨i.val,hlt⟩
  · let l := q.length-1-t.val
    let S := GraphPath.segment G (GraphPath.reverse G P) 0 l (by dsimp [l]; omega)
    have hl : 1 ≤ l := by dsimp [l]; omega
    have hh (k : Fin l) : Ψ (S.es k) = some pc.1 ∨ Ψ (S.es k) = some pc.2 := by
      let z' : Fin q.length := ⟨q.length-1-k.val,by omega⟩
      have hne : z' ≠ t := fun he => by
        have h := congrArg Fin.val he
        have := k.isLt
        dsimp [z',l] at *; omega
      simpa only [S,GraphPath.segment,GraphPath.reverse,Fin.rev,zero_add,z',Nat.sub_sub,Nat.add_comm] using old z' hne
    have hlast : Ψ (S.es ⟨0,by omega⟩) = some pc.2 := by
      simpa [S,GraphPath.segment,GraphPath.reverse,Fin.rev,o] using last
    have hi' : t.val < i.val := by have := Fin.val_ne_of_ne hi; omega
    let z' : Fin l := ⟨q.length-1-i.val,by dsimp [l]; omega⟩
    have rev : S.es z' = P.es i := by
      apply congrArg P.es
      apply Fin.ext
      simp only [Fin.val_rev,zero_add,z']
      omega
    rw [← rev]; simpa only [runColor,hlt,↓reduceIte,z'] using colorFromStart hp hn hl hlast hh z'

private def nextPalette (Ψ : G.edgeSet → Option (Fin N)) (v : Fin n) (b : Fin N) : Finset (Fin N) :=
  (oldStep G Ψ v b).elim ∅ (oldIncidentColors G Ψ)

private lemma nextPalette_card {Ψ : G.edgeSet → Option (Fin N)} (v : Fin n) (b : Fin N) :
    (nextPalette Ψ v b).card ≤ G.maxDegree := by
  cases h : oldStep G Ψ v b with
  | none => simp [nextPalette,h]
  | some w => simpa [nextPalette,h] using card_oldIncidentColors_le G Ψ w

private lemma palette_mem {Ψ : G.edgeSet → Option (Fin N)} {u v : Fin n} {e : G.edgeSet} {c : Fin N}
    (he : e.val = s(u,v)) (hc : Ψ e = some c) : c ∈ oldIncidentColors G Ψ u := by
  have ha : G.Adj u v := G.mem_edgeSet.1 (he ▸ e.property)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,v,ha,(show mkEdge G ha = e from Subtype.ext he.symm).symm ▸ hc⟩

private lemma nextPalette_mem {Ψ : G.edgeSet → Option (Fin N)} (hp : IsProperPartialGraphColoring G Ψ)
    {u v w : Fin n} {e f : G.edgeSet} {a b : Fin N} (he : e.val = s(u,v)) (hf : f.val = s(v,w))
    (hc : Ψ e = some b) (hc' : Ψ f = some a) : a ∈ nextPalette Ψ u b := by
  have ha : G.Adj u v := G.mem_edgeSet.1 (he ▸ e.property)
  have hh := oldStep_eq_some_of_proper G Ψ hp ha ((show e = mkEdge G ha from Subtype.ext he) ▸ hc)
  simpa only [nextPalette,hh,Option.elim_some] using palette_mem hf hc'

private lemma twoBlank_labels {Ψ : G.edgeSet → Option (Fin N)} (hp : IsProperPartialGraphColoring G Ψ)
    {e : G.edgeSet} {pc : Fin N × Fin N} {l : ℕ} (hl : 5 ≤ l) (W : TwoBlankPath Ψ e pc l) :
    pc.2 ∈ oldIncidentColors G Ψ e.val.out.2 ∧
      pc.1 ∈ nextPalette Ψ e.val.out.2 pc.2 ∪ nextPalette Ψ e.val.out.1 pc.2 := by
  let P := W.path
  let z : Fin l := ⟨0,by omega⟩
  let o : Fin l := ⟨l-1,by omega⟩
  have ht := W.left_pos
  have ht' := W.right_pos
  have col (i : Fin l) (hi : i.val ≠ W.hole.val) := W.colored i (fun h => hi (congrArg Fin.val h))
  have first : Ψ (P.es z) = some pc.2 := by simpa [z,runColor,ht] using col z (by dsimp [z]; omega)
  have root : (P.es z).val = s(e.val.out.2,P.vs z.succ) := (P.edge_eq z).trans
    (congrArg (fun v => s(v,P.vs z.succ)) W.start)
  refine ⟨palette_mem root first,?_⟩
  by_cases ht₂ : 1 < W.hole.val
  · let i : Fin l := ⟨1,by omega⟩
    have second : Ψ (P.es i) = some pc.1 := by simpa [i,runColor,ht₂] using col i (by dsimp [i]; omega)
    exact Finset.mem_union_left _ (nextPalette_mem hp root (P.edge_eq i) first second)
  · let i : Fin l := ⟨l-2,by omega⟩
    have last : Ψ (P.es o) = some pc.2 := by
      simpa [o,runColor,show ¬l-1 < W.hole.val by omega] using col o (by dsimp [o]; omega)
    have pen : Ψ (P.es i) = some pc.1 := by
      simpa [i,runColor,show ¬l-2 < W.hole.val by omega,show l-1-(l-2)=1 by omega]
        using col i (by dsimp [i]; omega)
    have ho : o.succ = Fin.last l := Fin.ext (by dsimp [o]; omega)
    have hi : i.succ = o.castSucc := Fin.ext (by dsimp [i,o]; omega)
    have h₁ : (P.es o).val = s(e.val.out.1,P.vs o.castSucc) := by
      rw [P.edge_eq,ho,show P.vs (Fin.last l) = e.val.out.1 from W.finish,Sym2.eq_swap]
    have h₂ : (P.es i).val = s(P.vs o.castSucc,P.vs i.castSucc) := by rw [P.edge_eq,hi,Sym2.eq_swap]
    exact Finset.mem_union_right _ (nextPalette_mem hp h₁ h₂ last pen)

private lemma twoBlank_omit {D : ℕ} (hd : G.maxDegree ≤ D) {Ψ : G.edgeSet → Option (Fin N)}
    (hp : IsProperPartialGraphColoring G Ψ) (e : G.edgeSet) (lo hi : ℕ) (C : Finset (Fin N)) :
    ((graphDisjointTwoBlankRange G Ψ e lo hi).filter (fun p => p.1 ∈ C ∨ p.2 ∈ C)).card ≤ 3*C.card*D := by
  let B := oldIncidentColors G Ψ e.val.out.2
  let A (b : Fin N) := nextPalette Ψ e.val.out.2 b ∪ nextPalette Ψ e.val.out.1 b
  have hA (b) : (A b).card ≤ 2*D := (Finset.card_union_le _ _).trans (by
    have := (nextPalette_card (Ψ := Ψ) e.val.out.2 b).trans hd
    have := (nextPalette_card (Ψ := Ψ) e.val.out.1 b).trans hd
    omega)
  have sub : ((graphDisjointTwoBlankRange G Ψ e lo hi).filter (fun p => p.1 ∈ C ∨ p.2 ∈ C)) ⊆
      (C ×ˢ B) ∪ C.biUnion (fun b => A b ×ˢ {b}) := by
    intro p h
    obtain ⟨h,hc⟩ := Finset.mem_filter.1 h
    obtain ⟨hn,hmiss,_,_,q,h6,_,_,hw⟩ := (Finset.mem_filter.1 h).2
    obtain ⟨W⟩ := twoBlankPath_of_witness hp hn hmiss h6 hw
    have labels := twoBlank_labels hp (by omega) W
    rcases hc with hc | hc
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨hc,labels.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p.2,hc,Finset.mem_product.2
        ⟨labels.2,Finset.mem_singleton_self _⟩⟩)
  have hB : B.card ≤ D := (card_oldIncidentColors_le G Ψ _).trans hd
  calc _ ≤ _ := Finset.card_le_card sub
       _ ≤ (C ×ˢ B).card + (C.biUnion fun b => A b ×ˢ {b}).card := Finset.card_union_le _ _
       _ ≤ C.card*D + ∑ b ∈ C, (A b ×ˢ {b}).card := Nat.add_le_add
              (by rw [Finset.card_product]; exact Nat.mul_le_mul_left _ hB) Finset.card_biUnion_le
       _ ≤ C.card*D + ∑ _b ∈ C, 2*D := Nat.add_le_add_left (Finset.sum_le_sum fun b _ => by simpa using hA b) _
       _ = _ := by simp; ring

variable (L' : G.edgeSet → Finset (Fin N))

private def runSet (es : List G.edgeSet) (hole : ℕ) (pc : Fin N × Fin N) : Finset (GraphAssign L') :=
  Finset.univ.filter fun a => ∃ i : Fin es.length, i.val ≠ hole ∧
    es[i.val] = a.val.1 ∧ runColor pc.1 pc.2 es.length hole i.val = a.val.2

private lemma runSet_spec {len : ℕ} (es : Fin len → G.edgeSet) (t : Fin len) (pc : Fin N × Fin N)
    (a : GraphAssign L') :
    a ∈ runSet L' (List.ofFn es) t.val pc ↔
    ∃ i : Fin len, i ≠ t ∧ es i = a.val.1 ∧ runColor pc.1 pc.2 len t.val i.val = a.val.2 := by
  simp only [runSet,Finset.mem_filter,Finset.mem_univ,true_and,List.length_ofFn,List.getElem_ofFn]
  constructor <;> rintro ⟨i,hi,he,hc⟩
  · exact ⟨⟨i.val,by simpa using i.isLt⟩,fun h => hi (congrArg Fin.val h),he,hc⟩
  · exact ⟨⟨i.val,by simp⟩,fun h => hi (Fin.ext h),he,hc⟩

private def runLabels (es : List G.edgeSet) (t : ℕ) :=
  pathList L' es (if t=1 then es.length-2 else 1) ×ˢ pathList L' es 0

omit [DecidableRel G.Adj] in
private lemma runLabels_card {Q : ℕ} (hl : ∀ e, (L' e).card ≤ Q) (es : List G.edgeSet) (t : ℕ) :
    (runLabels L' es t).card ≤ Q^2 := by
  rw [runLabels,Finset.card_product,sq]
  exact Nat.mul_le_mul (pathList_card L' hl _ _) (pathList_card L' hl _ _)

private lemma run_represented {M : Finset (GraphAssign L')} {Ψ : G.edgeSet → Option (Fin N)}
    (keep : ∀ f c, Ψ f = some c → graphColoringOf L' M f = some c) {e : G.edgeSet}
    {j : ℕ} {pc : Fin N × Fin N} (W : TwoBlankPath Ψ e pc j) (hj : 5 ≤ j) :
    let es := List.ofFn W.path.es
    let S := runSet L' es W.hole.val pc
    pc ∈ runLabels L' es W.hole.val ∧ S ⊆ M ∧ S.card = j-1 ∧
    ∀ a ∈ S, Ψ a.val.1 = some a.val.2 ∧ (a.val.2 = pc.1 ∨ a.val.2 = pc.2) := by
  dsimp only
  let t := W.hole
  let col (i : Fin j) := runColor pc.1 pc.2 j t.val i.val
  have C (i : Fin j) (hi : i ≠ t) := graphColoringOf_mem L' (keep _ _ (W.colored i hi))
  have h0 := W.left_pos
  have h1 := W.right_pos
  let z : Fin j := ⟨0,by omega⟩
  let a : Fin j := ⟨if t.val=1 then j-2 else 1,by split <;> omega⟩
  have az : a.val ≠ t.val := by dsimp [a,t]; split <;> omega
  have za : z.val ≠ t.val := by dsimp [t,z]; omega
  have ha : col a = pc.1 := by
    dsimp [a,col,runColor]
    by_cases hh : t.val = 1
    · simp [hh,show ¬j-2<1 by omega,show j-1-(j-2)=1 by omega]
    · simp [hh,show 1<t.val by dsimp [t] at *; omega]
  have hz : col z = pc.2 := by
    change (if Even (if 0 < W.hole.val then 0 else j-1-0) then pc.2 else pc.1) = pc.2
    simp [h0]
  let indices := Finset.univ.erase t
  let f (i : indices) : GraphAssign L' :=
    ⟨(W.path.es i.val,col i.val),(C _ (Finset.mem_erase.1 i.property).1).choose⟩
  have hf : Function.Injective f := fun i i' h => Subtype.ext
    (GraphPath.es_inj G W.path (congrArg (fun x : GraphAssign L' => x.val.1) h))
  have hset : runSet L' (List.ofFn W.path.es) t.val pc = Finset.univ.image f := by
    ext x
    rw [runSet_spec,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,he,hc⟩
      exact ⟨⟨i,Finset.mem_erase.2 ⟨hi,Finset.mem_univ _⟩⟩,Finset.mem_univ _,Subtype.ext (Prod.ext he hc)⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨i.val,(Finset.mem_erase.1 i.property).1,rfl,rfl⟩
  refine ⟨Finset.mem_product.2 ⟨?_,?_⟩,?_,?_,?_⟩
  · simp only [List.length_ofFn]
    change pc.1 ∈ pathList L' (List.ofFn W.path.es) a.val
    rw [pathList_ofFn L' _ a.val a.isLt,← ha]
    exact (C a (fun h => az (congrArg Fin.val h))).choose
  · rw [pathList_ofFn L' _ 0 (by omega),← hz]
    exact (C z (fun h => za (congrArg Fin.val h))).choose
  · rw [hset]; exact Finset.image_subset_iff.2 fun i _ => (C _ (Finset.mem_erase.1 i.property).1).choose_spec
  · rw [hset,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe]
    simp [indices]
  · intro x hx
    obtain ⟨i,hi,he,hc⟩ := (runSet_spec L' W.path.es t pc x).1 hx
    rw [← he,← hc]
    exact ⟨W.colored i hi,by unfold runColor; split_ifs <;> simp⟩

end TwoBlankGeometry

section LongTwoBlank

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N))

set_option maxHeartbeats 800000 in
theorem graphDisjointTwoBlankRange_long_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) {D Q g h L k : ℕ} {ρ b : ℝ}
    (hD : 1 ≤ D) (hh : 6 ≤ h) (hd : G.maxDegree ≤ D)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D)
    (hρ : 0 < ρ) (hb : 0 < b)
    (hm : ∀ ω, (graphColorHost G L' g none).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), F.card ≤ k*(2*L) →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ/D)^F.card)
    (hbound : 10 * (6*(k : ℝ)*D +
      (D : ℝ)^2 * (4 * ∑ j ∈ Finset.Icc h (2*L), (j : ℝ)*ρ^(j-2))) ≤ b*D^2)
    (e : G.edgeSet) :
    μ.probOf {ω | b*(D : ℝ)^2 < ((graphDisjointTwoBlankRange G
      (graphEraseFull G (graphColoringOf L' (M ω)) g L) e h (2*L)).card : ℝ)} ≤ (10 : ℝ)⁻¹ ^ k := by
  let p := ρ/(D : ℝ)
  have hp : 0 ≤ p := div_nonneg hρ.le (Nat.cast_nonneg _)
  let Ψ (ω) := graphEraseFull G (graphColoringOf L' (M ω)) g L
  let X (ω) := graphDisjointTwoBlankRange G (Ψ ω) e h (2*L)
  let Inv (i : ℕ) (s : PathState L') := s.1.card ≤ i*(2*L) ∧ s.2.card ≤ 2*i ∧
    ∀ a ∈ s.1, a.val.2 ∈ s.2
  let W (j : ℕ) := graphGapFam G (j-1) e.val.out.2 e.val.out.1
  let body (s : PathState L') (j t : ℕ) (es : List G.edgeSet) (q : Fin N × Fin N) :
      Family (PathState L' × (Fin N × Fin N)) :=
    let A := runSet L' es t q
    Family.guard (Disjoint s.1 A ∧ A.card = j-2 ∧ ∀ a ∈ A, a.val.2 = q.1 ∨ a.val.2 = q.2)
      (Family.one ((s.1 ∪ A,insert q.1 (insert q.2 s.2)),q))
  let fam (s : PathState L') :=
    Family.branch (Finset.Icc h (2*L)) fun j => Family.branch (Finset.range j) fun t =>
    Family.branch (W j).nodes fun i => Family.branch (runLabels L' ((W j).value i) t)
      (body s j t ((W j).value i))
  let H : PathState L' → Finset Unit := fun _ => ∅
  let vac : Ω → Finset Unit := fun _ => ∅
  have main_pos : 0 ≤ (D : ℝ)^2 * (4*∑ j ∈ Finset.Icc h (2*L), (j : ℝ)*ρ^(j-2)) := by positivity
  refine moment_tail_of_expansion μ M vac (fun ω => (X ω).card) Prod.fst H Inv
    (fun i s hs => ⟨hs.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ i)),
      hs.2.1.trans (Nat.mul_le_mul_left _ (Nat.le_succ i)),hs.2.2⟩)
    (∅,∅) rfl rfl (by simp [Inv]) k (pStar := p) (η := 1) (C_omit := 6*(k : ℝ)*D)
    hp zero_le_one (by positivity) main_pos (by have : (0 : ℝ) < D := Nat.cast_pos.2 hD; positivity)
    ?_ (fun _ s => (fam s).mapVal Prod.fst) ?_ ?_ ?_ hbound
  · intro s hs; simpa [H,vac,p] using hj s.1 hs.1
  · intro i _ s hi s' ht
    obtain ⟨⟨s'',q⟩,h',rfl⟩ := Family.has_mapVal_iff.1 ht
    simp only [fam,body,Family.has_branch_iff,Family.has_guard_iff,Family.has_one_iff] at h'
    obtain ⟨j,hj',t,_,a,_,⟨c,d⟩,_,⟨_,size,colors⟩,heq⟩ := h'
    cases heq
    refine ⟨⟨?_,?_,?_⟩,Finset.subset_union_left,Finset.Subset.rfl⟩
    · apply (Finset.card_union_le _ _).trans
      rw [Nat.succ_mul,size]
      exact Nat.add_le_add hi.1 ((Nat.sub_le _ _).trans (Finset.mem_Icc.1 hj').2)
    · have := Finset.card_insert_le c (insert d s.2)
      have := Finset.card_insert_le d s.2
      have := hi.2.1
      dsimp only; omega
    · intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hi.2.2 _ hz))
      · rcases colors z hz with hz | hz <;> rw [hz] <;> simp
  · intro i hik s hi ω hs _
    let old (q : Fin N × Fin N) := q.1 ∈ s.2 ∨ q.2 ∈ s.2
    have ho : (((X ω).filter old).card : ℝ) ≤ 6*(k : ℝ)*D := by
      have h0 := twoBlank_omit hd (graphEraseFull_proper G (g := g) (L := L) (graphColoringOf_proper G L' (hm ω))) e h (2*L) s.2
      have hC := hi.2.1.trans (Nat.mul_le_mul_left 2 hik.le)
      exact_mod_cast h0.trans (Nat.mul_le_mul_right D (show 3*s.2.card ≤ 6*k by omega))
    have cover : ∀ q ∈ (X ω).filter (fun q => ¬old q), ∃ t, (fam s).Has (t,q) ∧ t.1 ⊆ M ω := by
      intro q hq
      obtain ⟨hX,hn⟩ := Finset.mem_filter.1 hq
      obtain ⟨hc,hmiss,f,_,w,h6,hlo,hhi,hw⟩ := (Finset.mem_filter.1 hX).2
      obtain ⟨U⟩ := twoBlankPath_of_witness (graphEraseFull_proper G (graphColoringOf_proper G L' (hm ω)))
        hc hmiss h6 hw
      let es := List.ofFn U.path.es
      obtain ⟨hlabel,hsub,hsize,hcolor⟩ := run_represented L'
        (fun _ _ hz => graphEraseFull_eq_some_imp G hz) U (by omega)
      let A := runSet L' es U.hole.val q
      have dis : Disjoint s.1 A := Finset.disjoint_left.2 fun a ha ha' =>
        hn ((hcolor a ha').2.elim (fun hc' => Or.inl (hc' ▸ hi.2.2 _ ha))
          (fun hc' => Or.inr (hc' ▸ hi.2.2 _ ha)))
      have hgap : (W w.length).Has es := by
        simpa only [U.start,U.finish] using graphGapFam_has_of_chain G U.path.vs U.path.es U.path.edge_eq
      obtain ⟨idx,hi',he⟩ := hgap
      refine ⟨(s.1 ∪ A,insert q.1 (insert q.2 s.2)),?_,Finset.union_subset hs hsub⟩
      apply Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hlo,hhi⟩)
      apply Family.has_branch _ _ (Finset.mem_range.2 (lt_of_lt_of_le U.hole.isLt (Nat.sub_le _ _)))
      apply Family.has_branch _ _ hi'
      rw [he]
      apply Family.has_branch _ _ hlabel
      exact Family.has_guard ⟨dis,by simpa only [Nat.sub_sub] using hsize,fun a ha => (hcolor a ha).2⟩ (Family.has_one _)
    have hCov := Family.card_le_eval_of_cover (fam s) ((X ω).filter fun q => ¬old q) (fun t => t.1 ⊆ M ω) cover
    have hsplit : ((X ω).card : ℝ) = ((X ω).filter old).card + (((X ω).filter fun q => ¬old q).card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := X ω) old).symm
    simp only [H,vac,Finset.empty_subset,and_true,Family.eval_mapVal,hsplit]
    convert add_le_add ho hCov using 1
    congr 2
    funext a
    split_ifs <;> rfl
  · intro _ _ s _
    simp only [H,one_pow,mul_one,Family.eval_mapVal,fam,Family.eval_branch]
    rw [show (D : ℝ)^2 * (4*∑ j ∈ Finset.Icc h (2*L), (j : ℝ)*ρ^(j-2)) =
      ∑ j ∈ Finset.Icc h (2*L), (D : ℝ)^2*4*((j : ℝ)*ρ^(j-2)) by rw [← Finset.mul_sum]; ring]
    refine Finset.sum_le_sum fun j hj' => ?_
    have h6 := hh.trans (Finset.mem_Icc.1 hj').1
    have hnodes : ((W j).nodes.card : ℝ) ≤ (D : ℝ)^(j-2) := by
      simpa only [W,Family.eval,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.sub_sub] using
        graphGapFam_eval_one_le G hd (by omega : 1 ≤ j-1) e.val.out.2 e.val.out.1
    calc _ ≤ ∑ _t ∈ Finset.range j, ∑ _a ∈ (W j).nodes, (Q : ℝ)^2*p^(j-2) := by
                refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun a _ => ?_
                calc _ ≤ ∑ _q ∈ runLabels L' ((W j).value a) t, p^(j-2) := by
                           refine Finset.sum_le_sum fun q _ => ?_
                           simp only [body,Family.eval_guard,Family.eval_one]
                           split
                           next hc => rw [card_union_sub_eq_of_disjoint hc.1,hc.2.1]
                           next => exact pow_nonneg hp _
                     _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]
                                 exact mul_le_mul_of_nonneg_right (by exact_mod_cast runLabels_card L' hl _ _) (pow_nonneg hp _)
         _ ≤ (j : ℝ)*((D : ℝ)^(j-2)*((Q : ℝ)^2*p^(j-2))) := by
              simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
              gcongr
         _ = (j : ℝ)*(Q:ℝ)^2*ρ^(j-2) := by
              have hpow : (D : ℝ)^(j-2)*p^(j-2) = ρ^(j-2) := by
                rw [← mul_pow]; dsimp [p]; field_simp [(Nat.cast_pos.2 hD : (0 : ℝ)<D).ne']
              linear_combination (j : ℝ)*(Q : ℝ)^2*hpow
         _ ≤ _ := by
              have hq := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) Q) hQ
              have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg j))
                (pow_nonneg hρ.le (j-2))
              nlinarith only [hh']

end LongTwoBlank
section Certificates

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N))

private abbrev Cert := Finset (GraphAssign L') × Finset G.edgeSet

private def prescribedWord (es : List G.edgeSet) (f : ℕ → Fin N) (j : ℕ) : Family (Cert L') :=
  let A := graphListSet L' es f
  Family.guard (A.card = j) (Family.one (A,∅))

private def altWord (es : List G.edgeSet) (j : ℕ) (cs : Finset (Fin N × Fin N)) :=
  Family.branch cs fun ab => prescribedWord L' es (fun i => if Even i then ab.1 else ab.2) j

private lemma word_cost (es : List G.edgeSet) (f : ℕ → Fin N) (j : ℕ) {p η : ℝ} (hp : 0 ≤ p) :
    (prescribedWord L' es f j).eval (fun A => p^A.1.card*η^A.2.card) ≤ p^j := by
  simp only [prescribedWord,Family.eval_guard,Family.eval_one,Finset.card_empty,pow_zero,mul_one]
  split
  next h => rw [h]
  next => exact pow_nonneg hp _

private lemma alt_cost (es : List G.edgeSet) (j : ℕ) (cs : Finset (Fin N × Fin N)) {p η : ℝ} (hp : 0 ≤ p) :
    (altWord L' es j cs).eval (fun A => p^A.1.card*η^A.2.card) ≤ cs.card*p^j := by
  rw [altWord,Family.eval_branch]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
    (s := cs) (fun ab _ => word_cost L' es (fun i => if Even i then ab.1 else ab.2) j (η := η) hp)

private def twoLists (es : List G.edgeSet) := pathList L' es 0 ×ˢ pathList L' es 1

private def rootedWords (f : G.edgeSet) (_u : ℕ) (W : Fin n → Family (List G.edgeSet))
    (B : Fin n → List G.edgeSet → Family (Cert L')) : Family (Cert L') :=
  Family.branch f.val.toFinset fun v => Family.branch (W v).nodes fun i => B v (f :: (W v).value i)

omit [DecidableRel G.Adj] in
private lemma rooted_cost (f : G.edgeSet) (u : ℕ) (W : Fin n → Family (List G.edgeSet))
    (B : Fin n → List G.edgeSet → Family (Cert L')) (wt : Cert L' → ℝ) {K M : ℝ}
    (hm : 0 ≤ M) (hw : ∀ v, (W v).eval (fun _ => 1) ≤ K)
    (hB : ∀ v es, (B v es).eval wt ≤ M) :
    (rootedWords L' f u W B).eval wt ≤ 2*(K*M) := by
  rw [rootedWords,Family.eval_branch]
  calc _ ≤ ∑ _v ∈ f.val.toFinset, K*M := by
         refine Finset.sum_le_sum fun v _ => ?_
         rw [Family.eval_branch]
         have hc : ((W v).nodes.card : ℝ) ≤ K := by simpa [Family.eval] using hw v
         calc _ ≤ ∑ _i ∈ (W v).nodes, M := Finset.sum_le_sum fun i _ => hB _ _
              _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc hm
       _ = _ := by simp [sym2_toFinset_card_of_edge G]

private def deletedBy (φ : Option (Fin n → Fin N)) (Φ : G.edgeSet → Option (Fin N)) (g L : ℕ) :=
  match φ with
  | none => graphEraseFull G Φ g L
  | some ψ => graphEraseCycles G ψ Φ g L

private def stopWord (f : G.edgeSet) (u : ℕ) (pin : GraphAssign L') (φ : Option (Fin n → Fin N))
    (v : Fin n) (es : List G.edgeSet) : Family (Cert L') :=
  let alt := altWord L' es (u+1) (sharedLabels L' {pin.val.2} es)
  match φ with
  | none => alt
  | some ψ => alt.append (Family.branch (L' f) fun c =>
      prescribedWord L' es (rigidCycleEdgeCol (ψ (graphOtherEnd G f v)) (ψ v) c) (u+1))

private def deletionFam (φ : Option (Fin n → Fin N)) (g L : ℕ)
    (F : Finset (GraphAssign L')) (f : G.edgeSet) : Family (Cert L') :=
  let vacant := Family.one (∅,{f})
  let cycles := Family.branch (Finset.Icc g L) fun j =>
    rootedWords L' f (j-1) (fun v => graphGapFam G (j-1) v (graphOtherEnd G f v))
      (fun _ es => altWord L' es j (twoLists L' es))
  let extra := match φ with
    | none => rootedWords L' f (L/2-1) (graphOpenFam G (L/2-1))
        (fun _ es => altWord L' es (L/2) (twoLists L' es))
    | some ψ => Family.branch (Finset.Icc g L) fun j =>
        Family.branch (graphRigidSetsAtEdge G L' ψ (L+1) j f) fun C => Family.one (C,∅)
  let stops := Family.branch (Finset.Icc 1 L) fun u => Family.branch F fun y =>
    Family.branch y.val.1.val.toFinset fun z =>
      rootedWords L' f u (fun v => graphGapFam G u v z) (stopWord L' f u y φ)
  ((vacant.append cycles).append extra).append stops

private def deletionBudget (D s g L : ℕ) (ρ η : ℝ) :=
  η + 8*ρ^g/(1-ρ) + (8*(D : ℝ)*ρ^(L/2) + ρ^g/(1-ρ)/(D : ℝ)^2) +
    40*(s : ℝ)/(D : ℝ)/(1-ρ)

private lemma geom_cancel {D : ℕ} (hD : 0 < D) (ρ : ℝ) {j a : ℕ} (ha : a ≤ j) :
    (D : ℝ)^(j-a)*(ρ/(D : ℝ))^j = ρ^j/(D : ℝ)^a := by
  have hd : (D : ℝ) ≠ 0 := (Nat.cast_pos.2 hD).ne'
  rw [div_pow,show (D : ℝ)^j = (D : ℝ)^(j-a)*(D : ℝ)^a by rw [← pow_add,Nat.sub_add_cancel ha]]
  field_simp [hd]

set_option maxHeartbeats 800000 in
private lemma deletion_cost (φ : Option (Fin n → Fin N)) {D Q g L s : ℕ} {ρ η : ℝ}
    (hD : 0 < D) (hd : G.maxDegree ≤ D) (hg : 3 ≤ g) (hL : 16 ≤ L)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hφ : ∀ ψ, φ = some ψ → (∀ u v, G.Adj u v → ψ u ≠ ψ v) ∧ ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ ψ v)
    (F : Finset (GraphAssign L')) (hs : F.card ≤ s) (f : G.edgeSet) :
    (deletionFam L' φ g L F f).eval (fun A => (ρ/D)^A.1.card * η^A.2.card) ≤ deletionBudget D s g L ρ η := by
  let p := ρ/(D : ℝ)
  let wt (A : Cert L') := p^A.1.card*η^A.2.card
  have hdpos : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hp : 0 ≤ p := div_nonneg hρ.le hdpos.le
  have hden := sub_pos.2 hρ'
  have two (es j) : (altWord L' es j (twoLists L' es)).eval wt ≤ ((2 : ℝ)*D)^2*p^j := by
    have hs' : (twoLists L' es).card ≤ Q^2 := by
      rw [twoLists,Finset.card_product,sq]
      exact Nat.mul_le_mul (pathList_card L' hl _ _) (pathList_card L' hl _ _)
    exact (alt_cost L' es j _ hp).trans (mul_le_mul_of_nonneg_right
      ((by exact_mod_cast hs' : ((twoLists L' es).card : ℝ) ≤ (Q : ℝ)^2).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _)) (pow_nonneg hp _))
  have stop (u pin v es) : (stopWord L' f u pin φ v es).eval wt ≤ (10*(D : ℝ))*p^(u+1) := by
    have hc : ((sharedLabels L' {pin.val.2} es).card : ℝ) ≤ 4*Q := by
      exact_mod_cast (by simpa using sharedLabels_card L' hl {pin.val.2} es)
    have a := (alt_cost L' es (u+1) _ (η := η) hp).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hp _))
    cases φ with
    | none => exact a.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp _))
    | some ψ =>
      rw [stopWord,Family.eval_append,Family.eval_branch]
      have b' : (∑ c ∈ L' f, (prescribedWord L' es
          (rigidCycleEdgeCol (ψ (graphOtherEnd G f v)) (ψ v) c) (u+1)).eval wt) ≤ (Q : ℝ)*p^(u+1) := by
        calc _ ≤ ∑ _c ∈ L' f, p^(u+1) := Finset.sum_le_sum fun c _ => word_cost L' es _ _ hp
             _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hl f : ((L' f).card : ℝ) ≤ Q) (pow_nonneg hp _)
      apply (add_le_add a b').trans
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp _)
  change (deletionFam L' φ g L F f).eval wt ≤ _
  simp only [deletionFam,Family.eval_append,Family.eval_one,wt,Finset.card_empty,Finset.card_singleton,pow_zero,pow_one,one_mul]
  unfold deletionBudget
  apply add_le_add
  · apply add_le_add
    · apply add_le_add le_rfl
      rw [Family.eval_branch]
      calc _ ≤ ∑ j ∈ Finset.Icc g L, 8*ρ^j := by
               refine Finset.sum_le_sum fun j hj => ?_
               have hj' := hg.trans (Finset.mem_Icc.1 hj).1
               apply (rooted_cost L' f (j-1) _ _ wt (by positivity)
                 (fun v => graphGapFam_eval_one_le G hd (by omega : 1 ≤ j-1) v _) (fun _ es => two es j)).trans
               rw [show j-1-1=j-2 by omega]
               have hc := geom_cancel hD ρ (by omega : 2 ≤ j)
               change _ ≤ _
               calc _ = 8*(D : ℝ)^2*((D : ℝ)^(j-2)*p^j) := by ring
                    _ = 8*ρ^j := by rw [show (D : ℝ)^(j-2)*p^j = _ from hc]; field_simp [hdpos.ne']
                    _ ≤ _ := le_rfl
           _ ≤ _ := by rw [← Finset.mul_sum,mul_div_assoc]; gcongr; exact sum_Icc_pow_le hρ.le hρ' _ _
    · cases φ with
      | none =>
        apply le_trans _ (le_add_of_nonneg_right (by positivity))
        apply (rooted_cost L' f (L/2-1) _ _ wt (by positivity)
          (graphOpenFam_eval_one_le G hd _) (fun _ es => two es (L/2))).trans
        have hc := geom_cancel hD ρ (by omega : 1 ≤ L/2)
        calc _ = 8*(D : ℝ)^2*((D : ℝ)^(L/2-1)*p^(L/2)) := by ring
             _ = 8*(D:ℝ)*ρ^(L/2) := by rw [show (D : ℝ)^(L/2-1)*p^(L/2) = _ from hc,pow_one]; field_simp [hdpos.ne']
             _ ≤ _ := le_rfl
      | some ψ =>
        apply le_trans _ (le_add_of_nonneg_left (by positivity))
        simp only [Family.eval_branch,Family.eval_one,Finset.card_empty,pow_zero,mul_one]
        calc _ ≤ ∑ j ∈ Finset.Icc g L, ρ^j/(D : ℝ)^2 := by
                 refine Finset.sum_le_sum fun j hj => ?_
                 let S := graphRigidSetsAtEdge G L' ψ (L+1) j f
                 have ht (C) (hC : C ∈ S) : C.card = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2.2.1
                 change (∑ C ∈ S, p^C.card) ≤ _
                 rw [Finset.sum_congr rfl (fun C hC => congrArg (p^·) (ht C hC)),Finset.sum_const,nsmul_eq_mul]
                 have cc : S.card ≤ D^(j-2) := graphRigidSetsAtEdge_card_le G L' hd
                   (hφ ψ rfl).1 (hφ ψ rfl).2 f
                 exact (mul_le_mul_of_nonneg_right (by exact_mod_cast cc) (pow_nonneg hp _)).trans_eq
                   (geom_cancel hD ρ (by have := (Finset.mem_Icc.1 hj).1; omega))
             _ ≤ _ := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right
                           (sum_Icc_pow_le hρ.le hρ' _ _) (sq_nonneg _)
  · simp only [Family.eval_branch]
    calc _ ≤ ∑ u ∈ Finset.Icc 1 L, (40*(s : ℝ)/D)*ρ^(u+1) := by
             refine Finset.sum_le_sum fun u hu => ?_
             have hu' := (Finset.mem_Icc.1 hu).1
             have hroot y z := rooted_cost L' f u (fun v => graphGapFam G u v z) (stopWord L' f u y φ) wt
               (by positivity : 0 ≤ 10*(D : ℝ)*p^(u+1)) (fun v => graphGapFam_eval_one_le G hd hu' v z)
               (fun v es => stop u y v es)
             calc _ ≤ ∑ y ∈ F, ∑ _z ∈ y.val.1.val.toFinset, 2*((D : ℝ)^(u-1)*(10*D*p^(u+1))) :=
                    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hroot y z
                  _ = (F.card : ℝ)*40*D*((D : ℝ)^(u+1-2)*p^(u+1)) := by
                    simp only [Finset.sum_const,nsmul_eq_mul,sym2_toFinset_card_of_edge G,Nat.cast_ofNat]
                    rw [show u+1-2=u-1 by omega]; ring
                  _ ≤ _ := by
                    rw [show (D : ℝ)^(u+1-2)*p^(u+1) = _ from geom_cancel hD ρ (by omega : 2 ≤ u+1)]
                    have hs' : (F.card : ℝ) ≤ s := by exact_mod_cast hs
                    calc _ = (40*(F.card : ℝ)/D)*ρ^(u+1) := by field_simp [hdpos.ne']
                         _ ≤ _ := by gcongr
         _ ≤ (40*(s : ℝ)/D)*∑ u ∈ Finset.Icc 1 L, ρ^u := by
           rw [Finset.mul_sum]
           exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
             (pow_le_pow_of_le_one hρ.le hρ'.le (Nat.le_succ u)) (by positivity)
         _ ≤ _ := by
           rw [div_eq_mul_inv (40*(s : ℝ)/D)]
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           have hh := (sum_Icc_pow_le hρ.le hρ' 1 L).trans
             (div_le_div_of_nonneg_right (by simpa using hρ'.le : ρ^1 ≤ 1) hden.le)
           simpa [one_div] using hh

private def cycleRemainder {j : ℕ} (T : GraphCycle G j) : GraphPath G (j-1) where
  vs i := T.vs (T.idx (i.val+1))
  es i := T.es (T.idx (i.val+1))
  vs_inj := by
    intro a b h
    have hv := congrArg Fin.val (T.vs_inj h)
    change (a.val+1)%j = (b.val+1)%j at hv
    have hj := T.hk
    apply Fin.ext
    by_cases ha : a.val+1 < j <;> by_cases hb : b.val+1 < j
    · simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.add_right_cancel_iff] using hv
    · rw [Nat.mod_eq_of_lt ha,show b.val+1=j by omega,Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt hb,show a.val+1=j by omega,Nat.mod_self] at hv; omega
    · omega
  edge_eq i := T.edge_at (i.val+1)

omit [DecidableRel G.Adj] in
private lemma remainder_ne {j : ℕ} (T : GraphCycle G j) (i : Fin (j-1)) :
    (cycleRemainder T).es i ≠ T.es (T.idx 0) := by
  intro h
  have hh := congrArg Fin.val (T.es_inj h)
  change (i.val+1)%j = 0%j at hh
  have hj := T.hk
  rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mod] at hh
  omega

omit [DecidableRel G.Adj] in
private lemma remainder_end {j : ℕ} (T : GraphCycle G j) :
    (cycleRemainder T).vs (Fin.last (j-1)) =
      graphOtherEnd G (T.es (T.idx 0)) ((cycleRemainder T).vs 0) := by
  have hj := T.hk
  have he := T.edge_at 0
  have h := graphOtherEnd_s G (T.vs (T.idx 1)) (T.vs (T.idx 0)) (T.adj_at 0).symm
  have hh : (⟨s(T.vs (T.idx 1),T.vs (T.idx 0)),(T.adj_at 0).symm⟩ : G.edgeSet) = T.es (T.idx 0) :=
    Subtype.ext (Sym2.eq_swap.trans he.symm)
  rw [hh] at h
  have hi : T.idx ((j-1)+1) = T.idx 0 := Fin.ext (by simp [GraphCycle.idx,show j-1+1=j by omega])
  exact (congrArg T.vs hi).trans h.symm

private lemma word_real {j : ℕ} (es : Fin j → G.edgeSet) (col : ℕ → Fin N)
    {M F : Finset (GraphAssign L')} (Ψ : G.edgeSet → Option (Fin N))
    (hi : Function.Injective es) (hcol : ∀ i, graphColoringOf L' M (es i) = some (col i.val))
    (he : ∀ i, Ψ (es i) = none) (hf : ∀ i, ∀ a ∈ F, a.val.1 ≠ es i) :
    let A := graphListSet L' (List.ofFn es) col
    (prescribedWord L' (List.ofFn es) col j).Has (A,∅) ∧ A.card = j ∧ A ⊆ M ∧
      Disjoint F A ∧ ∀ a ∈ A, Ψ a.val.1 = none := by
  have hc := graphListSet_ofFn_card L' es col hi fun i => (graphColoringOf_mem L' (hcol i)).choose
  refine ⟨Family.has_guard hc (Family.has_one _),hc,graphListSet_ofFn_subset L' es col
    (fun i _ => (graphColoringOf_mem L' (hcol i)).choose_spec),Finset.disjoint_left.2 ?_,?_⟩
  · intro a ha ha'
    obtain ⟨i,h,_⟩ := (graphListSet_ofFn_mem L' es col a).1 ha'
    exact hf i a ha h.symm
  · intro a ha
    obtain ⟨i,h,_⟩ := (graphListSet_ofFn_mem L' es col a).1 ha
    exact h ▸ he i

private def front {l : ℕ} (f : G.edgeSet) (P : GraphPath G l) : Fin (l+1) → G.edgeSet := Fin.cons f P.es

omit [DecidableRel G.Adj] in
private lemma front_inj {l : ℕ} (f : G.edgeSet) (P : GraphPath G l) (hf : ∀ i, P.es i ≠ f) :
    Function.Injective (front f P) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro _; rfl
  · intro h; exact (hf j h.symm).elim
  · intro h; exact (hf i h).elim
  · intro h; exact congrArg Fin.succ (GraphPath.es_inj G P h)

private def certReal (F M : Finset (GraphAssign L')) (Ψ Φ : G.edgeSet → Option (Fin N))
    (L : ℕ) (f : G.edgeSet) (A : Cert L') :=
  A.1.card ≤ L ∧ A.2.card ≤ 1 ∧ A.1 ⊆ M ∧ Disjoint F A.1 ∧
    (∀ a ∈ A.1, Ψ a.val.1 = none) ∧ ∀ e ∈ A.2, Φ e = none ∧ e = f

omit [DecidableRel G.Adj] in
private lemma firstPin {l : ℕ} (P : GraphPath G l) (F : Finset (GraphAssign L'))
    (hex : ∃ i : Fin l, ∃ y ∈ F, y.val.1 = P.es i) :
    ∃ i : Fin l, (∃ y ∈ F, y.val.1 = P.es i) ∧ ∀ t : Fin l, t.val < i.val → ∀ y ∈ F, y.val.1 ≠ P.es t := by
  let S := Finset.univ.filter fun i => ∃ y ∈ F, y.val.1 = P.es i
  obtain ⟨i,hi⟩ := hex
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩⟩
  exact ⟨S.min' hS,(Finset.mem_filter.1 (S.min'_mem hS)).2,fun t ht y hy he =>
    (Nat.not_le_of_gt ht) (S.min'_le t (Finset.mem_filter.2 ⟨Finset.mem_univ _,y,hy,he⟩))⟩

private def prefixPath {l : ℕ} (P : GraphPath G l) (i : Fin l) : GraphPath G i.val where
  vs t := P.vs ⟨t.val,by omega⟩
  es t := P.es ⟨t.val,by omega⟩
  vs_inj := fun _ _ h => Fin.ext (congrArg (Fin.val (n := l+1)) (P.vs_inj h))
  edge_eq _ := P.edge_eq _

omit [DecidableRel G.Adj] in
private lemma wordLabels {j : ℕ} (es : Fin j → G.edgeSet) {M : Finset (GraphAssign L')}
    {c d : Fin N} (hj : 2 ≤ j)
    (hc : ∀ i, graphColoringOf L' M (es i) = some (if Even i.val then c else d)) :
    (c,d) ∈ twoLists L' (List.ofFn es) := by
  apply Finset.mem_product.2
  constructor
  · rw [pathList_ofFn L' _ 0 (by omega)]
    exact (graphColoringOf_mem L' (by simpa using hc ⟨0,by omega⟩)).choose
  · rw [pathList_ofFn L' _ 1 (by omega)]
    exact (graphColoringOf_mem L' (by simpa using hc ⟨1,by omega⟩)).choose

omit [DecidableRel G.Adj] in
private lemma wordSubpath {l : ℕ} (P : GraphPath G l) (f : G.edgeSet) (i : Fin l)
    (t : Fin (i.val+1)) : front f (prefixPath P i) t =
      front f P ⟨t.val,by omega⟩ := by
  refine Fin.cases rfl (fun z => ?_) t
  rfl

set_option maxHeartbeats 800000 in
private lemma deletion_colored {g L l : ℕ} {φ : Option (Fin n → Fin N)}
    {F M : Finset (GraphAssign L')} {f : G.edgeSet} (hm : (graphColorHost G L' g φ).IsMatching M)
    (P : GraphPath G l) (hL : l+1 ≤ L) (hl : 1 ≤ l)
    (hv : P.vs 0 ∈ f.val) (hne : ∀ i, P.es i ≠ f)
    (hs : ∀ a ∈ F, ∀ v ∈ f.val, v ∉ a.val.1.val)
    (hc : ∀ i : Fin (l+1), deletedBy φ (graphColoringOf L' M) g L (front f P i) = none)
    (hF : F ⊆ M)
    (mode :
      (∃ a b, (∀ i : Fin (l+1), graphColoringOf L' M (front f P i) = some (if Even i.val then a else b)) ∧
        ((g ≤ l+1 ∧ P.vs (Fin.last l) = graphOtherEnd G f (P.vs 0)) ∨ (φ = none ∧ l=L/2-1 ∧ 16 ≤ L))) ∨
      (∃ ψ c, φ = some ψ ∧ (∀ i : Fin (l+1), graphColoringOf L' M (front f P i) =
        some (rigidCycleEdgeCol (ψ (graphOtherEnd G f (P.vs 0))) (ψ (P.vs 0)) c i.val)) ∧
        g ≤ l+1 ∧ ∃ A ∈ graphRigidSetsAtEdge G L' ψ (L+1) (l+1) f, A ⊆ M ∧
          ∀ a ∈ A, ∃ i, front f P i = a.val.1)) :
    ∃ A, (deletionFam L' φ g L F f).Has A ∧
      certReal L' F M (deletedBy φ (graphColoringOf L' M) g L) (graphColoringOf L' M) L f A := by
  let Φ := graphColoringOf L' M
  let Ψ := deletedBy φ Φ g L
  have hroot (a) (ha : a ∈ F) : a.val.1 ≠ f := fun h =>
    hs a ha _ (Sym2.out_fst_mem _) (h.symm ▸ Sym2.out_fst_mem _)
  have hlist (S : GraphPath G l) : List.ofFn (front f S) = f :: List.ofFn S.es := by
    simp [front,List.ofFn_succ]
  by_cases pins : ∃ i : Fin l, ∃ y ∈ F, y.val.1 = P.es i
  · obtain ⟨i,⟨y,hy,he⟩,hmin⟩ := firstPin L' P F pins
    have hi : 1 ≤ i.val := by
      by_contra! h
      have hi' : i.castSucc = 0 := Fin.ext (show i.val = 0 by omega)
      exact hs y hy _ hv (by rw [he,P.edge_eq,hi']; simp)
    let S := prefixPath P i
    let es := front f S
    have hz : S.vs (Fin.last i.val) ∈ y.val.1.val := by rw [he,P.edge_eq]; exact Sym2.mem_mk_left _ _
    have gap := graphGapFam_has_of_chain G S.vs S.es S.edge_eq
    obtain ⟨idx,hidx,hval⟩ := gap
    have build (col : ℕ → Fin N) (hcol : ∀ t : Fin (i.val+1), Φ (es t) = some (col t.val)) :
        let A := graphListSet L' (List.ofFn es) col
        (prescribedWord L' (List.ofFn es) col (i.val+1)).Has (A,∅) ∧
          certReal L' F M Ψ Φ L f (A,∅) := by
      obtain ⟨hw,size,sub,dis,del⟩ := word_real L' es col Ψ (front_inj f S (fun t => hne ⟨t.val,by omega⟩)) hcol
        (fun t => by rw [show es t = _ from wordSubpath P f i t]; apply hc)
        (fun t => Fin.cases hroot (fun z => hmin ⟨z.val,by omega⟩ z.isLt) t)
      exact ⟨hw,size.trans_le (by omega),by simp,sub,dis,del,by simp⟩
    have select (A : Cert L') (hA : (stopWord L' f i.val y φ (P.vs 0) (List.ofFn es)).Has A) :
        (deletionFam L' φ g L F f).Has A := by
      apply Family.has_append_right
      apply Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hi,(by omega : i.val ≤ L)⟩)
      apply Family.has_branch _ _ hy
      apply Family.has_branch _ _ (Sym2.mem_toFinset.2 hz)
      apply Family.has_branch _ _ (Sym2.mem_toFinset.2 hv)
      apply Family.has_branch _ _ hidx
      change (stopWord L' f i.val y φ (P.vs 0) (f :: (graphGapFam G i.val (S.vs 0) (S.vs (Fin.last i.val))).value idx)).Has A
      rw [hval]
      simpa only [es,front,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] using hA
    rcases mode with ⟨a,b,hc',_⟩ | ⟨ψ,c,rfl,hc',_⟩
    · let col (t : ℕ) := if Even t then a else b
      have hcol (t : Fin (i.val+1)) : Φ (es t) = some (col t.val) :=
        (congrArg Φ (wordSubpath P f i t)).trans (hc' ⟨t.val,by omega⟩)
      have lab := wordLabels L' es (by omega) hcol
      have hold : Φ (P.es i) = some y.val.2 := he ▸ (graphColoringOf_eq_some_iff G L' hm).2
        (show ∃ h : y.val.2 ∈ L' y.val.1, ⟨(y.val.1,y.val.2),h⟩ ∈ M from ⟨y.property,hF hy⟩)
      have val := Option.some.inj (hold.symm.trans (hc' i.succ))
      have hold' : y.val.2 = a ∨ y.val.2 = b := by split at val <;> tauto
      obtain ⟨hw,hr⟩ := build col hcol
      have shared : (a,b) ∈ sharedLabels L' {y.val.2} (List.ofFn es) := by
        obtain ⟨ha,hb⟩ := Finset.mem_product.1 lab
        rcases hold' with hh | hh
        · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_singleton.2 hh.symm,Finset.mem_union_right _ hb⟩)
        · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_union_left _ ha,Finset.mem_singleton.2 hh.symm⟩)
      have ha : (altWord L' (List.ofFn es) (i.val+1) (sharedLabels L' {y.val.2} (List.ofFn es))).Has _ := Family.has_branch _ _ shared hw
      refine ⟨_,select _ ?_,hr⟩
      cases φ with
      | none => exact ha
      | some ψ => exact Family.has_append_left ha
    · let col := rigidCycleEdgeCol (ψ (graphOtherEnd G f (P.vs 0))) (ψ (P.vs 0)) c
      have hcol (t : Fin (i.val+1)) : Φ (es t) = some (col t.val) :=
        (congrArg Φ (wordSubpath P f i t)).trans (hc' ⟨t.val,by omega⟩)
      obtain ⟨hw,hr⟩ := build col hcol
      have hf : Φ f = some c := by simpa [front,rigidCycleEdgeCol] using hc' 0
      exact ⟨_,select _ (Family.has_append_right (Family.has_branch _ _ (graphColoringOf_mem L' hf).choose hw)),hr⟩
  · have fresh (i : Fin (l+1)) : ∀ z ∈ F, z.val.1 ≠ front f P i :=
      Fin.cases hroot (fun i z hz he => pins ⟨i,z,hz,he⟩) i
    rcases mode with ⟨a,b,hcol,hmode⟩ | ⟨ψ,c,rfl,_,hg,A,hA,hsub,hall⟩
    · obtain ⟨hw,size,sub,dis,del⟩ := word_real L' (front f P) (fun t => if Even t then a else b) Ψ (front_inj f P hne) hcol hc fresh
      have hlabels := wordLabels L' (front f P) (by omega) hcol
      let A := graphListSet L' (List.ofFn (front f P)) (fun t => if Even t then a else b)
      have ha : (altWord L' (List.ofFn (front f P)) (l+1) (twoLists L' (List.ofFn (front f P)))).Has (A,∅) := Family.has_branch _ _ hlabels hw
      rw [hlist P] at ha
      refine ⟨(A,∅),?_,size.trans_le hL,by simp,sub,dis,del,by simp⟩
      apply Family.has_append_left
      rcases hmode with ⟨hg,hend⟩ | ⟨rfl,hlen,h16⟩
      · apply Family.has_append_left
        apply Family.has_append_right
        apply Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hg,hL⟩)
        simp only [Nat.add_sub_cancel]
        apply Family.has_branch _ _ (Sym2.mem_toFinset.2 hv)
        obtain ⟨i,hi,he⟩ := hend ▸ graphGapFam_has_of_chain G P.vs P.es P.edge_eq
        apply Family.has_branch _ _ hi
        rw [he]; exact ha
      · apply Family.has_append_right
        have heq : L/2=l+1 := by omega
        rw [show L/2-1=l from hlen.symm,heq]
        apply Family.has_branch _ _ (Sym2.mem_toFinset.2 hv)
        obtain ⟨i,hi,he⟩ := graphOpenFam_has_of_chain G P.vs P.es P.edge_eq
        apply Family.has_branch _ _ hi
        rw [he]; exact ha
    · have size : A.card = l+1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).2.2.1
      refine ⟨(A,∅),Family.has_append_left (Family.has_append_right (Family.has_branch _ _
        (Finset.mem_Icc.2 ⟨hg,hL⟩) (Family.has_branch _ _ hA (Family.has_one _)))),
        size.trans_le hL,by simp,hsub,?_,?_,by simp⟩
      · exact Finset.disjoint_left.2 fun x hx ha => (hall x ha).elim fun i he => fresh i x hx he.symm
      · exact fun x hx => (hall x hx).elim fun i he => he ▸ hc i

private lemma deletion_cover {φ : Option (Fin n → Fin N)} {M F : Finset (GraphAssign L')} {g L : ℕ}
    (hL : 16 ≤ L) (hm : (graphColorHost G L' g φ).IsMatching M)
    (hφ : ∀ ψ, φ = some ψ → (∀ u v, G.Adj u v → ψ u ≠ ψ v) ∧
      GraphCompatible G ψ (graphColoringOf L' M))
    (hF : F ⊆ M) (f : G.edgeSet) (hf : deletedBy φ (graphColoringOf L' M) g L f = none)
    (hfar : ∀ a ∈ F, ∀ v ∈ f.val, v ∉ a.val.1.val) :
    ∃ A, (deletionFam L' φ g L F f).Has A ∧
      certReal L' F M (deletedBy φ (graphColoringOf L' M) g L) (graphColoringOf L' M) L f A := by
  let Φ := graphColoringOf L' M
  let Ψ := deletedBy φ Φ g L
  have hp := graphColoringOf_proper G L' hm
  by_cases hvac : Φ f = none
  · refine ⟨(∅,{f}),Family.has_append_left (Family.has_append_left (Family.has_append_left (Family.has_one _))),
      by simp [certReal,hvac,Φ]⟩
  have cases' : GraphOnAltCycle G Φ g L f ∨
      (∃ ψ, φ = some ψ ∧ GraphOnRigidCycle G ψ Φ g L f) ∨
      (φ = none ∧ GraphOnAltPath G Φ L f) := by
    cases φ with
    | none =>
      rcases (graphEraseFull_eq_none_iff G).1 hf with h | h | h
      · exact (hvac h).elim
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl,h⟩)
    | some ψ =>
      change graphEraseCycles G ψ Φ g L f = none at hf
      unfold graphEraseCycles at hf
      split at hf
      next h => exact h.imp_right (fun h' => Or.inl ⟨ψ,rfl,h'⟩)
      next => exact (hvac hf).elim
  have cyc {j : ℕ} (hj : g ≤ j) (hj' : j ≤ L) (T : GraphCycle G j) (i : Fin j) (hi : T.es i = f)
      (wit : (∃ a b, a < b ∧ Even j ∧ GraphPairOn G Φ T.es a b) ∨
        (∃ ψ, φ = some ψ ∧ 3 ∣ j ∧ IsRigidGraphCycle G ψ Φ T)) :
      ∃ A, (deletionFam L' φ g L F f).Has A ∧ certReal L' F M Ψ Φ L f A := by
    let : NeZero j := ⟨by have := T.hk; omega⟩
    let U := graphCycleRotate G T i
    let P := cycleRemainder U
    have hj3 := T.hk
    have hzero : U.es (U.idx 0) = f := by
      change T.es (i+U.idx 0) = f
      rw [show U.idx 0 = 0 from Fin.ext (by simp [GraphCycle.idx]),add_zero,hi]
    have hfront (t : Fin (j-1+1)) : front f P t = U.es (U.idx t.val) := by
      refine Fin.cases hzero.symm (fun _ => rfl) t
    have hstart : P.vs 0 ∈ f.val := by rw [← hzero,U.edge_at]; exact Sym2.mem_mk_right _ _
    have hfinish : P.vs (Fin.last (j-1)) = graphOtherEnd G f (P.vs 0) := hzero ▸ remainder_end U
    have hne : ∀ t, P.es t ≠ f := hzero ▸ remainder_ne U
    have hidx (t : Fin (j-1+1)) : ∃ k, T.es k = front f P t := ⟨_,(hfront t).symm⟩
    have erase (t : Fin (j-1+1)) : Ψ (front f P t) = none := by
      obtain ⟨k,hk⟩ := hidx t
      rcases wit with ⟨a,b,hab,he,hc⟩ | ⟨ψ,rfl,hd',hc⟩
      · have hc' : GraphOnAltCycle G Φ g L (front f P t) := ⟨j,hj,hj',he,T,a,b,hab,hc,k,hk⟩
        cases φ <;> simp [Ψ,deletedBy,graphEraseCycles,graphEraseFull,hc']
      · have hc' : GraphOnRigidCycle G ψ Φ g L (front f P t) := ⟨j,hj,hj',hd',T,hc,k,hk⟩
        simp [Ψ,deletedBy,graphEraseCycles,hc']
    apply deletion_colored L' hm P (by omega) (by omega) hstart hne hfar erase hF
    rcases wit with ⟨a,b,_,_,hc⟩ | ⟨ψ,rfl,_,hc⟩
    · obtain ⟨_,_,c,d,_,_,hcol⟩ := graphCycle_bichromatic_even_alt G hp U
          (fun t => hc.1 (i+t))
      exact Or.inl ⟨c,d,fun t => by
          let z : Fin j := ⟨t.val,by omega⟩
          simpa only [hfront,show U.idx t.val = z from U.idx_val z] using hcol z,
        Or.inl ⟨by omega,hfinish⟩⟩
    · have hr : IsRigidGraphCycle G ψ Φ U :=
        ⟨fun t => hc.1 (i+t),by
          obtain ⟨a,b,c,hv,he⟩ := hc.2
          exact ⟨a,b,c,fun t => hv (i+t),fun t => he (i+t)⟩⟩
      obtain ⟨proper,compat⟩ := hφ ψ rfl
      obtain ⟨c,hc'⟩ := Option.isSome_iff_exists.1 (hr.1 (U.idx 0))
      have hc₀ : graphOtherEnd G f (P.vs 0) = U.vs (U.idx 0) := by
        rw [← hfinish]
        apply congrArg U.vs
        apply Fin.ext
        simp [GraphCycle.idx,show j-1+1=j by omega]
      have hmatch : (graphColorHost G L' (L+1) (some ψ)).IsMatching M := fun a ha b hb hn => hm a ha b hb hn
      obtain ⟨A,hA,hcert,hall⟩ := rigidGraphCycle_prescription G L' hmatch proper compat U hr (by omega)
      obtain ⟨z,hz,he,_⟩ := hall (U.idx 0)
      obtain ⟨V,hV,hE⟩ := rigidSupport G L' hcert hmatch hA
      have hsame := rigidGraphCycle_same_edges G proper hp compat hV hr
        (hE ▸ Finset.mem_image_of_mem _ hz) (he.symm ▸ Finset.mem_image_of_mem U.es (Finset.mem_univ (U.idx 0)))
      have hs : j-1+1=j := by omega
      refine Or.inr ⟨ψ,c,rfl,fun t => ?_,by omega,A,?_,hA,?_⟩
      · rw [hfront,hc₀]
        exact rigidGraphCycle_forced_cols proper hp compat U hr hc' t.val
      · rw [hs]; exact Finset.mem_filter.2 ⟨hcert,z,hz,he.trans hzero⟩
      · intro z hz
        obtain ⟨t,_,ht⟩ := Finset.mem_image.1 (hsame ▸ hE ▸ Finset.mem_image_of_mem _ hz :
          z.val.1 ∈ graphCycleEdges G U)
        exact ⟨⟨t.val,by omega⟩,(hfront _).trans ((congrArg U.es (U.idx_val t)).trans ht)⟩
  rcases cases' with ⟨j,hj,hj',he,T,a,b,hlt,hc,i,hi⟩ | ⟨ψ,hψ,j,hj,hj',hd,T,hr,i,hi⟩ |
      ⟨rfl,P,a,b,hlt,hp',i,hi⟩
  · exact cyc hj hj' T i hi (Or.inl ⟨a,b,hlt,he,hc⟩)
  · exact cyc hj hj' T i hi (Or.inr ⟨ψ,hψ,hd,hr⟩)
  · obtain ⟨c,d,hcd,_,halt⟩ := graphPath_bichromatic_alt G (by omega) hp P hlt.ne hp'.1
    obtain ⟨S,b',a',_,hroot,hstart,hrange,hne,hcol⟩ := graphPath_extract_seg_avoid G hL P hcd halt i
    have del (t : Fin L) : Ψ (P.es t) = none := by
      have h : GraphOnAltPath G Φ L (P.es t) := ⟨P,a,b,hlt,hp',t,rfl⟩
      simp [Ψ,deletedBy,graphEraseFull,h]
    apply deletion_colored L' hm S (by omega) (by omega) (hi ▸ hstart) (hi ▸ hne) hfar
      (fun t => Fin.cases (hi ▸ del i) (fun z => (hrange z).elim fun w hw => (congrArg Ψ hw).trans (del w)) t) hF
    refine Or.inl ⟨b',a',fun t => Fin.cases (by simpa using (hi ▸ hroot)) (fun z => ?_) t,Or.inr ⟨rfl,rfl,hL⟩⟩
    simpa only [front,Fin.cons_succ,Fin.val_succ,Nat.even_add_one,ite_not] using hcol z

end Certificates

section ShellExpansion

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N))

private abbrev Tagged := GraphAssign L' × Bool
private abbrev RecordState := Finset (Tagged L') × Finset G.edgeSet × Finset (Fin N)

private def tagged (b : Bool) (A : Finset (GraphAssign L')) : Finset (Tagged L') :=
  A.map ⟨fun a => (a,b),fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableRel G.Adj] in
private lemma mem_tagged (b : Bool) (A : Finset (GraphAssign L')) (z : Tagged L') :
    z ∈ tagged L' b A ↔ z.1 ∈ A ∧ z.2 = b := by
  obtain ⟨a,t⟩ := z
  constructor
  · intro h; obtain ⟨x,hx,he⟩ := Finset.mem_map.1 h; cases he; exact ⟨hx,rfl⟩
  · rintro ⟨ha,rfl⟩; exact Finset.mem_map.2 ⟨a,ha,rfl⟩

private def namedVertices (s : RecordState L') : Finset (Fin n) :=
  (s.1.biUnion fun z => z.1.val.1.val.toFinset) ∪ (s.2.1.biUnion fun f => f.val.toFinset)

omit [DecidableRel G.Adj] in
private lemma named_card (s : RecordState L') : (namedVertices L' s).card ≤ 2*(s.1.card+s.2.1.card) := by
  calc _ ≤ (s.1.biUnion fun z => z.1.val.1.val.toFinset).card + (s.2.1.biUnion fun f => f.val.toFinset).card :=
           Finset.card_union_le _ _
       _ ≤ (∑ z ∈ s.1, z.1.val.1.val.toFinset.card) + ∑ f ∈ s.2.1, f.val.toFinset.card :=
           Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
       _ = _ := by simp [sym2_toFinset_card_of_edge G]; ring

private def remembered (s : RecordState L') := s.1.image Prod.fst

private def typedSample (M : Finset (GraphAssign L')) (Ψ : G.edgeSet → Option (Fin N)) : Finset (Tagged L') :=
  M.image fun a => (a,(Ψ a.val.1).isSome)

omit [DecidableRel G.Adj] in
private lemma mem_typed {M : Finset (GraphAssign L')} {Ψ : G.edgeSet → Option (Fin N)} (z : Tagged L') :
    z ∈ typedSample L' M Ψ ↔ z.1 ∈ M ∧ z.2 = (Ψ z.1.val.1).isSome := by
  rcases z with ⟨a,b⟩
  constructor
  · intro h; obtain ⟨c,hc,he⟩ := Finset.mem_image.1 h; cases he; exact ⟨hc,rfl⟩
  · rintro ⟨ha,hb⟩; exact Finset.mem_image.2 ⟨a,ha,Prod.ext rfl hb.symm⟩

private structure Shell (β : Type) where
  obj : β
  pins : Finset (GraphAssign L')
  colors : Finset (Fin N)
  hole : G.edgeSet

private def recordInv (L B i : ℕ) (s : RecordState L') :=
  s.1.card ≤ i*(L+B) ∧ s.2.1.card ≤ i ∧ s.2.2.card ≤ 2*i ∧
    ∀ z ∈ s.1, z.2 = true → z.1.val.2 ∈ s.2.2

private def extendRecord {β : Type} (s : RecordState L') (S : Shell L' β) (A : Cert L') : RecordState L' :=
  (s.1 ∪ tagged L' true S.pins ∪ tagged L' false A.1,s.2.1 ∪ A.2,s.2.2 ∪ S.colors)

private def shellOK {β : Type} (B : ℕ) (s : RecordState L') (S : Shell L' β) :=
  S.pins.card ≤ B ∧ S.colors.card ≤ 2 ∧ (∀ a ∈ S.pins, a.val.2 ∈ S.colors) ∧
    Disjoint s.1 (tagged L' true S.pins)

private def certOK (L : ℕ) (s : RecordState L') (A : Cert L') :=
  A.1.card ≤ L ∧ A.2.card ≤ 1 ∧ Disjoint s.1 (tagged L' false A.1) ∧ Disjoint s.2.1 A.2

omit [DecidableRel G.Adj] in
private lemma tag_disjoint (S A : Finset (GraphAssign L')) : Disjoint (tagged L' true S) (tagged L' false A) := by
  apply Finset.disjoint_left.2
  intro z hz hz'
  have h₁ := ((mem_tagged L' true S z).1 hz).2
  have h₂ := ((mem_tagged L' false A z).1 hz').2
  simp_all

omit [DecidableRel G.Adj] in
private lemma extend_sizes {β : Type} {s : RecordState L'} {S : Shell L' β} {A : Cert L'} {L B : ℕ}
    (hS : shellOK L' B s S) (hA : certOK L' L s A) :
    (extendRecord L' s S A).1.card = s.1.card+S.pins.card+A.1.card ∧
      (extendRecord L' s S A).2.1.card = s.2.1.card+A.2.card := by
  have hdis : Disjoint (s.1 ∪ tagged L' true S.pins) (tagged L' false A.1) :=
    Finset.disjoint_union_left.2 ⟨hA.2.2.1,tag_disjoint L' _ _⟩
  dsimp only [extendRecord]
  rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hS.2.2.2,Finset.card_union_of_disjoint hA.2.2.2]
  simp [tagged]

omit [DecidableRel G.Adj] in
private lemma extend_inv {β : Type} {s : RecordState L'} {S : Shell L' β} {A : Cert L'} {L B i : ℕ}
    (hs : recordInv L' L B i s) (hS : shellOK L' B s S) (hA : certOK L' L s A) :
    recordInv L' L B (i+1) (extendRecord L' s S A) := by
  obtain ⟨hf,hh⟩ := extend_sizes L' hS hA
  have c := Finset.card_union_le s.2.2 S.colors
  obtain ⟨hf',hh',hc,hm⟩ := hs
  obtain ⟨hsz,hsc,hcol,_⟩ := hS
  obtain ⟨ha,hv,_⟩ := hA
  refine ⟨by rw [hf,Nat.succ_mul]; omega,by rw [hh]; omega,by change (s.2.2 ∪ S.colors).card ≤ _; omega,?_⟩
  intro z hz htrue
  rcases Finset.mem_union.1 hz with hz | hz
  · rcases Finset.mem_union.1 hz with hz | hz
    · exact Finset.mem_union_left _ (hm z hz htrue)
    · exact Finset.mem_union_right _ (hcol _ ((mem_tagged L' _ _ _).1 hz).1)
  · have := ((mem_tagged L' _ _ _).1 hz).2; simp_all

private lemma eval_const_bound {α β : Type} (F : Family α) (B : α → Family β) (wt : β → ℝ)
    (w : α → ℝ) (h : ∀ a, F.Has a → (B a).eval wt ≤ w a) :
    (Family.branch F.nodes (fun i => B (F.value i))).eval wt ≤ F.eval w := by
  rw [Family.eval_branch]
  exact Finset.sum_le_sum fun i hi => h _ ⟨i,hi,rfl⟩

private def outputShell {β : Type} (L B : ℕ) (s : RecordState L') (S : Shell L' β) (A : Cert L') :=
  Family.guard (shellOK L' B s S ∧ certOK L' L s A) (Family.one (extendRecord L' s S A,S.obj))

omit [DecidableRel G.Adj] in
private lemma output_cost {β : Type} (L B : ℕ) (s : RecordState L') (S : Shell L' β) (A : Cert L')
    {p η : ℝ} (hp : 0 ≤ p) (hη : 0 ≤ η) :
    (outputShell L' L B s S A).eval (fun z => p^(z.1.1.card-s.1.card)*η^(z.1.2.1.card-s.2.1.card)) ≤
      p^S.pins.card*(p^A.1.card*η^A.2.card) := by
  rw [outputShell,Family.eval_guard]
  split
  next h =>
    obtain ⟨hf,hh⟩ := extend_sizes L' h.1 h.2
    simp only [Family.eval_one,hf,hh,Nat.add_assoc,Nat.add_sub_cancel_left,pow_add,mul_assoc,le_refl]
  next => positivity

omit [DecidableRel G.Adj] in
private lemma oneShell {β : Type} (s : RecordState L') {S : Shell L' β}
    {Ψ : G.edgeSet → Option (Fin N)} {L B i : ℕ} (hi : recordInv L' L B i s)
    (size : S.pins.card ≤ B) (cs : S.colors.card ≤ 2) (fresh : Disjoint S.colors s.2.2)
    (old : ∀ a ∈ S.pins, Ψ a.val.1 = some a.val.2 ∧ a.val.2 ∈ S.colors) :
    shellOK L' B s S := by
  refine ⟨size,cs,fun a ha => (old a ha).2,Finset.disjoint_left.2 ?_⟩
  intro z hz h
  obtain ⟨ha,hb⟩ := (mem_tagged L' _ _ z).1 h
  exact Finset.disjoint_left.1 fresh (old z.1 ha).2 (hi.2.2.2 z hz hb)

private lemma deletion_next {β : Type} {φ : Option (Fin n → Fin N)} {g L : ℕ}
    (hL : 16 ≤ L) (s : RecordState L') (S : Shell L' β) {M : Finset (GraphAssign L')}
    (hm : (graphColorHost G L' g φ).IsMatching M)
    (hφ : ∀ ψ, φ = some ψ → (∀ u v, G.Adj u v → ψ u ≠ ψ v) ∧ GraphCompatible G ψ (graphColoringOf L' M))
    (hs : s.1 ⊆ typedSample L' M (deletedBy φ (graphColoringOf L' M) g L))
    (hfar : ∀ v ∈ S.hole.val, v ∉ namedVertices L' s)
    (hblank : deletedBy φ (graphColoringOf L' M) g L S.hole = none) :
    ∃ A, (deletionFam L' φ g L (remembered L' s) S.hole).Has A ∧ certOK L' L s A ∧
      A.1 ⊆ M ∧ (∀ z ∈ A.1, deletedBy φ (graphColoringOf L' M) g L z.val.1 = none) ∧
      ∀ e ∈ A.2, graphColoringOf L' M e = none := by
  have incl : remembered L' s ⊆ M := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 ha
    exact ((mem_typed L' z).1 (hs hz)).1
  obtain ⟨A,hA,ha,hv,hsub,dis,deleted,vac⟩ := deletion_cover L' hL hm hφ incl S.hole hblank
    (fun a ha v hve hv => by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 ha
      exact hfar v hve (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨z,hz,Sym2.mem_toFinset.2 hv⟩)))
  refine ⟨A,hA,⟨ha,hv,Finset.disjoint_left.2 ?_,Finset.disjoint_left.2 ?_⟩,hsub,deleted,fun e he => (vac e he).1⟩
  · intro z hz hz'
    exact Finset.disjoint_left.1 dis (Finset.mem_image_of_mem _ hz) ((mem_tagged L' _ _ _).1 hz').1
  · intro u hu hu'
    have he := (vac u hu').2
    subst u
    exact hfar _ (Sym2.out_fst_mem _) (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨S.hole,hu,Sym2.mem_toFinset.2 (Sym2.out_fst_mem _)⟩))

private def shellExpand {β : Type} (L B : ℕ) (s : RecordState L') (F : Family (Shell L' β))
    (deletions : Shell L' β → Family (Cert L')) :=
  Family.branch F.nodes fun i => let S := F.value i
    Family.branch (deletions S).nodes fun j => outputShell L' L B s S ((deletions S).value j)

omit [DecidableRel G.Adj] in
private lemma shellExpand_has {β : Type} {L B : ℕ} {s : RecordState L'} {F : Family (Shell L' β)}
    {D : Shell L' β → Family (Cert L')} {q : RecordState L' × β} :
    (shellExpand L' L B s F D).Has q ↔ ∃ S, F.Has S ∧ ∃ A, (D S).Has A ∧
      shellOK L' B s S ∧ certOK L' L s A ∧ (extendRecord L' s S A,S.obj) = q := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := Family.has_branch_iff.1 h
    obtain ⟨j,hj,h⟩ := Family.has_branch_iff.1 h
    obtain ⟨⟨hS,hA⟩,hv⟩ := Family.has_guard_iff.1 h
    exact ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,hS,hA,Family.has_one_iff.1 hv⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,hS,hA,rfl⟩
    exact Family.has_branch _ _ hi (Family.has_branch _ _ hj (Family.has_guard ⟨hS,hA⟩ (Family.has_one _)))

omit [DecidableRel G.Adj] in
private lemma shellExpand_cost {β : Type} (L B : ℕ) (s : RecordState L') (F : Family (Shell L' β))
    (D : Shell L' β → Family (Cert L')) {p η c : ℝ} (hp : 0 ≤ p) (hη : 0 ≤ η)
    (hd : ∀ S, (D S).eval (fun A => p^A.1.card*η^A.2.card) ≤ c) :
    (shellExpand L' L B s F D).eval (fun q => p^(q.1.1.card-s.1.card)*η^(q.1.2.1.card-s.2.1.card)) ≤
      c*F.eval (fun S => p^S.pins.card) := by
  rw [← Family.eval_const_mul]
  apply eval_const_bound F (fun S => Family.branch (D S).nodes fun j => outputShell L' L B s S ((D S).value j))
  intro S _
  apply le_trans (eval_const_bound _ _ _ _ (fun A _ => output_cost L' L B s S A hp hη))
  rw [Family.eval_const_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hd S) (pow_nonneg hp _)

omit [DecidableRel G.Adj] in
private lemma projected_joint {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) (Ψ : Ω → G.edgeSet → Option (Fin N)) {K : ℕ} {p η : ℝ}
    (hp : 0 ≤ p) (hη : 0 ≤ η)
    (hj : ∀ F : Finset (GraphAssign L'), ∀ U : Finset G.edgeSet, F.card+U.card ≤ K →
      μ.probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤ p^F.card*η^U.card)
    (s : RecordState L') (hs : s.1.card+s.2.1.card ≤ K) :
    μ.probOf {ω | s.1 ⊆ typedSample L' (M ω) (Ψ ω) ∧ ∀ e ∈ s.2.1, graphColoringOf L' (M ω) e = none} ≤
      p^s.1.card * η^s.2.1.card := by
  by_cases hex : ∃ ω, s.1 ⊆ typedSample L' (M ω) (Ψ ω)
  · obtain ⟨ω,hh⟩ := hex
    have hinj : Set.InjOn Prod.fst (s.1 : Set (Tagged L')) := by
      intro a ha b hb he
      exact Prod.ext he (((mem_typed L' a).1 (hh ha)).2.trans
        ((congrArg (fun x : GraphAssign L' => (Ψ ω x.val.1).isSome) he).trans
          ((mem_typed L' b).1 (hh hb)).2.symm))
    have size : (remembered L' s).card = s.1.card := Finset.card_image_of_injOn hinj
    have bound := hj (remembered L' s) s.2.1 (by rwa [size])
    rw [size] at bound
    refine (μ.probOf_mono ?_).trans bound
    rintro ω ⟨hm,hv⟩
    exact ⟨Finset.image_subset_iff.2 (fun z hz => ((mem_typed L' z).1 (hm hz)).1),hv⟩
  · have he : {ω | s.1 ⊆ typedSample L' (M ω) (Ψ ω) ∧ ∀ e ∈ s.2.1, graphColoringOf L' (M ω) e = none} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω h => hex ⟨ω,h.1⟩
    rw [he,μ.probOf_empty]; positivity

private def shellReal {β : Type} (s : RecordState L') (M : Finset (GraphAssign L'))
    (Ψ : G.edgeSet → Option (Fin N)) (B : ℕ) (S : Shell L' β) :=
  shellOK L' B s S ∧ S.pins ⊆ M ∧ ∀ a ∈ S.pins, Ψ a.val.1 = some a.val.2

set_option maxHeartbeats 800000 in
private theorem shellMoment {Ω : Type*} [Fintype Ω] {β : Type} [DecidableEq β] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) (φ : Option (Fin n → Fin N)) {D Q g L B k : ℕ} {ρ η C X₀ Y₀ T : ℝ}
    (hD : 0 < D) (hd : G.maxDegree ≤ D) (hg : 3 ≤ g) (hL : 16 ≤ L)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 ≤ η)
    (hφ : ∀ ψ, φ = some ψ → (∀ u v, G.Adj u v → ψ u ≠ ψ v) ∧ ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ ψ v)
    (hm : ∀ ω, (graphColorHost G L' g φ).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), ∀ U : Finset G.edgeSet, F.card+U.card ≤ k*(L+B)+k →
      μ.probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤ (ρ/D)^F.card*η^U.card)
    (X : Ω → Finset β) (reg : Family (Shell L' β)) (exc : RecordState L' → Family (Shell L' β))
    (hreg : reg.eval (fun S => (ρ/D)^S.pins.card) ≤ X₀)
    (hexc : ∀ i < k, ∀ s, recordInv L' L B i s → (exc s).eval (fun S => (ρ/D)^S.pins.card) ≤ Y₀)
    (hcov : ∀ i < k, ∀ s, recordInv L' L B i s → ∀ ω,
      let Ψ := deletedBy φ (graphColoringOf L' (M ω)) g L
      s.1 ⊆ typedSample L' (M ω) Ψ → ∃ O : Finset β, (O.card : ℝ) ≤ C ∧ ∀ b ∈ X ω \ O,
        ∃ S, S.obj = b ∧ shellReal L' s (M ω) Ψ B S ∧ ((exc s).Has S ∨
          (reg.Has S ∧ Ψ S.hole = none ∧ ∀ v ∈ S.hole.val, v ∉ namedVertices L' s)))
    (hC : 0 ≤ C) (hX : 0 ≤ X₀) (hY : 0 ≤ Y₀) (hT : 0 < T)
    (hbound : 10*(C+(Y₀+deletionBudget D (k*(L+B)) g L ρ η*X₀)) ≤ T) :
    μ.probOf {ω | T < ((X ω).card : ℝ)} ≤ (10 : ℝ)⁻¹^k := by
  let Ψ (ω) := deletedBy φ (graphColoringOf L' (M ω)) g L
  let TM (ω) := typedSample L' (M ω) (Ψ ω)
  let V (ω) := Finset.univ.filter fun e : G.edgeSet => graphColoringOf L' (M ω) e = none
  let nilD (_ : Shell L' β) := Family.one ((∅,∅) : Cert L')
  let del (s : RecordState L') (S : Shell L' β) := deletionFam L' φ g L (remembered L' s) S.hole
  let fam (s : RecordState L') := (shellExpand L' L B s (exc s) nilD).append (shellExpand L' L B s reg (del s))
  let d := deletionBudget D (k*(L+B)) g L ρ η
  have hp : 0 ≤ ρ/(D : ℝ) := div_nonneg hρ.le (Nat.cast_nonneg _)
  have hden := sub_pos.2 hρ'
  have hdel : 0 ≤ d := by dsimp [d,deletionBudget]; positivity
  refine moment_tail_of_expansion μ TM V (fun ω => (X ω).card) Prod.fst (fun s : RecordState L' => s.2.1)
    (recordInv L' L B) (fun i s hi => ⟨hi.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ i)),
      hi.2.1.trans (Nat.le_succ _),hi.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.le_succ i)),hi.2.2.2⟩)
    (∅,∅,∅) rfl rfl (by simp [recordInv]) k hp hη hC (add_nonneg hY (mul_nonneg hdel hX)) hT ?_
    (fun _ s => (fam s).mapVal Prod.fst) ?_ ?_ ?_ hbound
  · intro s hi
    simpa only [V,TM,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and] using
      projected_joint L' μ M Ψ hp hη hj s (Nat.add_le_add hi.1 hi.2.1)
  · intro i _ s hi t h
    obtain ⟨⟨u,b⟩,hh,rfl⟩ := Family.has_mapVal_iff.1 h
    rcases Family.has_append_iff.1 hh with h | h <;>
      obtain ⟨S,_,A,_,hS,hA,hval⟩ := (shellExpand_has L').1 h <;> cases hval <;>
      exact ⟨extend_inv L' hi hS hA,Finset.subset_union_left.trans Finset.subset_union_left,Finset.subset_union_left⟩
  · intro i hik s hi ω hs hv
    obtain ⟨O,hO,hcov'⟩ := hcov i hik s hi ω hs
    let real (t : RecordState L') := t.1 ⊆ TM ω ∧ t.2.1 ⊆ V ω
    have cover : ∀ b ∈ X ω \ O, ∃ t, (fam s).Has (t,b) ∧ real t := by
      intro b hb
      obtain ⟨S,rfl,⟨ok,hS,hold⟩,ht⟩ := hcov' b hb
      have mk (A : Cert L') (hr : (fam s).Has (extendRecord L' s S A,S.obj))
          (hA : A.1 ⊆ M ω) (he : ∀ a ∈ A.1, Ψ ω a.val.1 = none)
          (hb : ∀ e ∈ A.2, graphColoringOf L' (M ω) e = none) : ∃ t, (fam s).Has (t,S.obj) ∧ real t := by
        refine ⟨_,hr,Finset.union_subset (Finset.union_subset hs ?_) ?_,Finset.union_subset hv ?_⟩
        · intro z hz
          obtain ⟨ha,ht⟩ := (mem_tagged L' _ _ _).1 hz
          exact (mem_typed L' z).2 ⟨hS ha,by dsimp only [Ψ]; rw [hold z.1 ha]; exact ht⟩
        · intro z hz
          obtain ⟨ha,ht⟩ := (mem_tagged L' _ _ _).1 hz
          exact (mem_typed L' z).2 ⟨hA ha,by rw [he z.1 ha]; exact ht⟩
        · intro e he'
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hb _ he'⟩
      rcases ht with ex | ⟨reg',hb,hfar⟩
      · apply mk (∅,∅) _ (Finset.empty_subset _) (by simp) (by simp)
        exact Family.has_append_left ((shellExpand_has L').2 ⟨S,ex,_,Family.has_one _,ok,
          by simp [certOK,tagged],rfl⟩)
      · obtain ⟨A,ha,ok',sub,he,hv'⟩ := deletion_next L' hL s S (hm ω)
          (fun ψ h => ⟨(hφ ψ h).1,fun e v c hv hc => (hφ ψ h).2 e c (graphColoringOf_mem L' hc).choose v hv⟩)
          hs hfar hb
        exact mk A (Family.has_append_right ((shellExpand_has L').2 ⟨S,reg',A,ha,ok,ok',rfl⟩)) sub he hv'
    have hcn := Family.card_le_eval_of_cover (fam s) (X ω \ O) real cover
    have sub : X ω ⊆ O ∪ (X ω \ O) := by intro b hb; by_cases h : b ∈ O <;> simp [h,hb]
    have size : ((X ω).card : ℝ) ≤ O.card+((X ω \ O).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Family.eval_mapVal]
    convert size.trans (add_le_add hO hcn) using 1
    congr 2
    funext a
    dsimp only [real]
    split_ifs <;> rfl
  · intro i hik s hi
    simp only [Family.eval_mapVal,fam,Family.eval_append]
    have hF : (remembered L' s).card ≤ k*(L+B) :=
      Finset.card_image_le.trans (hi.1.trans (Nat.mul_le_mul_right _ hik.le))
    apply add_le_add
    · apply (shellExpand_cost L' L B s (exc s) nilD hp hη (c := 1) (by simp [nilD])).trans
      simpa using hexc i hik s hi
    · exact (shellExpand_cost L' L B s reg (del s) hp hη (fun S => deletion_cost L' φ hD hd hg hL
        hl hQ hρ hρ' hφ _ hF S.hole)).trans (mul_le_mul_of_nonneg_left hreg hdel)

end ShellExpansion

section SquareShells

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N))

private def armShells (u v x y : Fin n) : Family (Shell L' (Fin N)) :=
  if h : G.Adj u x ∧ G.Adj v y ∧ G.Adj x y then
    let A : G.edgeSet := ⟨s(u,x),h.1⟩
    let B : G.edgeSet := ⟨s(v,y),h.2.1⟩
    Family.branch (L' A) fun c =>
      if hc : c ∈ L' A ∧ c ∈ L' B then
        let a : GraphAssign L' := ⟨(A,c),hc.1⟩
        let b : GraphAssign L' := ⟨(B,c),hc.2⟩
        Family.guard (a ≠ b) (Family.one ⟨c,{a,b},{c},⟨s(x,y),h.2.2⟩⟩)
      else Family.empty
  else Family.empty

private def squareShells (e : G.edgeSet) :=
  Family.branch e.val.toFinset fun u => Family.branch e.val.toFinset fun v =>
    Family.branch (G.neighborFinset u) fun x => Family.branch (G.neighborFinset v) fun y =>
      armShells L' u v x y

private lemma square_cost {D Q : ℕ} {ρ : ℝ} (hD : 0 < D) (hd : G.maxDegree ≤ D)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (e : G.edgeSet) : (squareShells L' e).eval (fun S => (ρ/D)^S.pins.card) ≤ 8*D := by
  let p := ρ/(D : ℝ)
  have hg (v : Fin n) : ((G.neighborFinset v).card : ℝ) ≤ D := by
    rw [G.card_neighborFinset_eq_degree]; exact_mod_cast (G.degree_le_maxDegree v).trans hd
  have hA (u v x y) : (armShells L' u v x y).eval (fun S => p^S.pins.card) ≤ Q*p^2 := by
    unfold armShells
    split
    next h =>
      rw [Family.eval_branch]
      let A : G.edgeSet := ⟨s(u,x),h.1⟩
      calc _ ≤ ∑ _c ∈ L' A, p^2 := by
                refine Finset.sum_le_sum fun c _ => ?_
                split
                next hc =>
                  simp only [Family.eval_guard,Family.eval_one]
                  split
                  next hne => simp [hne]
                  next => exact sq_nonneg p
                next => simpa only [Family.eval_empty] using sq_nonneg p
           _ ≤ _ := by
             simp only [Finset.sum_const,nsmul_eq_mul]
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl A) (sq_nonneg p)
    next => simp only [Family.eval_empty]; positivity
  have sumUp {ι : Type} (I : Finset ι) (f : ι → ℝ) {a m : ℝ} (ha : 0 ≤ a)
      (hi : (I.card:ℝ) ≤ m) (hf : ∀ i ∈ I, f i ≤ a) : ∑ i ∈ I, f i ≤ m*a := by
    calc _ ≤ ∑ _i ∈ I, a := Finset.sum_le_sum hf
         _ ≤ _ := by simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hi ha
  have ends : (e.val.toFinset.card : ℝ) ≤ 2 := by rw [sym2_toFinset_card_of_edge G]; norm_num
  have H : (squareShells L' e).eval (fun S => p^S.pins.card) ≤
      4*((D : ℝ)*(D*(Q*p^2))) := by
    simp only [squareShells,Family.eval_branch]
    calc _ ≤ 2*(2*((D : ℝ)*(D*(Q*p^2)))) := by
             apply sumUp _ _ (by positivity) ends
             intro u _
             apply sumUp _ _ (by positivity) ends
             intro v _
             apply sumUp _ _ (by positivity) (hg u)
             intro x _
             exact sumUp _ _ (by positivity) (hg v) (fun y _ => hA u v x y)
         _ = _ := by ring
  have he : (D : ℝ)*p = ρ := by dsimp [p]; field_simp [(Nat.cast_pos.2 hD : (0:ℝ)<D).ne']
  have hh : (D : ℝ)*(D*(Q*p^2)) = Q*ρ^2 := by rw [← he]; ring
  rw [hh] at H
  have hh' := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.le hρ'.le (n := 2)) (Nat.cast_nonneg (α := ℝ) Q)
  exact H.trans (by nlinarith)

private def linkColors (Ψ : G.edgeSet → Option (Fin N)) (u z : Fin n) : Finset (Fin N) :=
  if h : G.Adj u z then (Ψ ⟨s(u,z),h⟩).toFinset else ∅

private lemma linkColors_card (Ψ : G.edgeSet → Option (Fin N)) (u z : Fin n) :
    (linkColors Ψ u z).card ≤ 1 := by
  unfold linkColors
  split
  next h => cases Ψ ⟨s(u,z),h⟩ <;> simp
  next => simp

set_option maxHeartbeats 800000 in
private theorem squareTail {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) (φ : Option (Fin n → Fin N)) {D Q g L k : ℕ} {ρ η w : ℝ}
    (hD : 1 ≤ D) (hd : G.maxDegree ≤ D) (hg : 3 ≤ g) (hL : 16 ≤ L)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hη : 0 ≤ η) (hw : 0 < w) (hpal : ∀ ψ, φ = some ψ → (∀ u v, G.Adj u v → ψ u ≠ ψ v) ∧
      ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ ψ v)
    (hm : ∀ ω, (graphColorHost G L' g φ).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), ∀ U : Finset G.edgeSet, F.card+U.card ≤ k*(L+2)+k →
      μ.probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤ (ρ/D)^F.card*η^U.card)
    (hbound : 10*((2*k+4*(k*(L+2)+k) : ℕ) + (η + 8*ρ^g/(1-ρ) +
      (8*(D : ℝ)*ρ^(L/2) + ρ^g/(1-ρ)/(D : ℝ)^2) +
      40*((k*(L+2) : ℕ) : ℝ)/D/(1-ρ))*(8*D)) ≤ w*D)
    (e : G.edgeSet) :
    μ.probOf {ω | w*D < ((graphMixedSquareColors G
      (deletedBy φ (graphColoringOf L' (M ω)) g L) e).card : ℝ)} ≤ (10 : ℝ)⁻¹^k := by
  have hd' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have keep {ω : Ω} {f : G.edgeSet} {c : Fin N} (he : deletedBy φ (graphColoringOf L' (M ω)) g L f = some c) :
      graphColoringOf L' (M ω) f = some c := by
    cases φ with
    | none => exact graphEraseFull_eq_some_imp G he
    | some ψ => exact graphEraseCycles_eq_some_imp G he
  apply shellMoment L' μ M φ (B := 2) (C := ((2*k+4*(k*(L+2)+k) : ℕ) : ℝ))
    (X₀ := 8*D) (Y₀ := 0) hD hd hg hL hl hQ hρ hρ' hη
    hpal hm hj _
    (squareShells L' e) (fun _ => Family.empty) (square_cost L' hD hd hl hQ hρ hρ' e)
    (by simp) _ (by positivity) (by positivity) le_rfl (mul_pos hw hd') (by simpa [deletionBudget] using hbound)
  intro i hik s hi ω
  dsimp only
  intro _
  let Ψ := deletedBy φ (graphColoringOf L' (M ω)) g L
  let V := namedVertices L' s
  let near := e.val.toFinset.biUnion fun u => V.biUnion (linkColors Ψ u)
  refine ⟨s.2.2 ∪ near,?_,?_⟩
  · have hnear : near.card ≤ 2*V.card := by
      apply Finset.card_biUnion_le.trans
      calc _ ≤ ∑ _u ∈ e.val.toFinset, V.card := Finset.sum_le_sum fun u _ =>
                   Finset.card_biUnion_le.trans (by
                     simpa using Finset.sum_le_sum (s := V) (fun z _ => linkColors_card Ψ u z))
           _ = _ := by simp [sym2_toFinset_card_of_edge G]
    have hV := named_card L' s
    have hs := hi.1.trans (Nat.mul_le_mul_right _ hik.le)
    have hU := hi.2.1.trans hik.le
    have hC := hi.2.2.1.trans (Nat.mul_le_mul_left 2 hik.le)
    have hc : (s.2.2 ∪ near).card ≤ 2*k+4*(k*(L+2)+k) := by
      apply (Finset.card_union_le _ _).trans
      dsimp only [V] at hnear
      omega
    exact_mod_cast hc
  · intro c h
    obtain ⟨hx,ho⟩ := Finset.mem_sdiff.1 h
    obtain ⟨u,v,x,y,huv,hux,hvy,hxy,he,_,hyu,_,hA,hB,hf⟩ := (Finset.mem_filter.1 hx).2
    let A : G.edgeSet := ⟨s(u,x),hux⟩
    let B : G.edgeSet := ⟨s(v,y),hvy⟩
    have hAB : A ≠ B := by
      intro h'
      have hab := congrArg Subtype.val h'
      change s(u,x) = s(v,y) at hab
      rcases Sym2.eq_iff.1 hab with h1 | h1
      · exact huv.ne h1.1
      · exact hyu h1.1.symm
    obtain ⟨ha,ma⟩ := graphColoringOf_mem L' (keep hA)
    obtain ⟨hb,mb⟩ := graphColoringOf_mem L' (keep hB)
    let a : GraphAssign L' := ⟨(A,c),ha⟩
    let b : GraphAssign L' := ⟨(B,c),hb⟩
    have hn : a ≠ b := fun hab => hAB (congrArg (fun t : GraphAssign L' => t.val.1) hab)
    let S : Shell L' (Fin N) := ⟨c,{a,b},{c},⟨s(x,y),hxy⟩⟩
    have cu : u ∈ e.val.toFinset := Sym2.mem_toFinset.2 (he.symm ▸ Sym2.mem_mk_left _ _)
    have cv : v ∈ e.val.toFinset := Sym2.mem_toFinset.2 (he.symm ▸ Sym2.mem_mk_right _ _)
    have hsurv : ∀ z ∈ S.pins, Ψ z.val.1 = some z.val.2 ∧ z.val.2 ∈ S.colors := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hA,Finset.mem_singleton_self _⟩
      · obtain rfl := Finset.mem_singleton.1 hz; exact ⟨hB,Finset.mem_singleton_self _⟩
    refine ⟨S,rfl,⟨oneShell L' s hi (by simp [S,hn]) (by simp [S])
      (Finset.disjoint_left.2 (fun z hz hzc => by
        obtain rfl := Finset.mem_singleton.1 hz; exact ho (Finset.mem_union_left near hzc))) hsurv,
      by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ma
        · obtain rfl := Finset.mem_singleton.1 hz; exact mb,fun z hz => (hsurv z hz).1⟩,Or.inr ⟨?_,hf,?_⟩⟩
    · apply Family.has_branch _ _ cu
      apply Family.has_branch _ _ cv
      apply Family.has_branch _ _ ((G.mem_neighborFinset _ _).2 hux)
      apply Family.has_branch _ _ ((G.mem_neighborFinset _ _).2 hvy)
      simp only [armShells,show G.Adj u x ∧ G.Adj v y ∧ G.Adj x y from ⟨hux,hvy,hxy⟩]
      apply Family.has_branch _ _ ha
      simp only [ha,hb,and_self,↓reduceDIte]
      exact Family.has_guard hn (Family.has_one _)
    · intro z hz hname
      apply ho
      apply Finset.mem_union_right
      rcases Sym2.mem_iff.1 hz with h | h <;> subst z
      · exact Finset.mem_biUnion.2 ⟨u,cu,Finset.mem_biUnion.2 ⟨x,hname,by simp [linkColors,hux,Ψ,hA]⟩⟩
      · exact Finset.mem_biUnion.2 ⟨v,cv,Finset.mem_biUnion.2 ⟨y,hname,by simp [linkColors,hvy,Ψ,hB]⟩⟩

set_option maxHeartbeats 800000 in
theorem graphMixedSquareColors_full_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) {D Q g L k : ℕ} {ρ η w : ℝ}
    (hD : 1 ≤ D) (hd : G.maxDegree ≤ D) (hg : 3 ≤ g) (hL : 16 ≤ L)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hη : 0 ≤ η) (hw : 0 < w)
    (hm : ∀ ω, (graphColorHost G L' g none).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), ∀ U : Finset G.edgeSet, F.card+U.card ≤ k*(L+2)+k →
      μ.probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤ (ρ/D)^F.card*η^U.card)
    (hbound : 10*((2*k+4*(k*(L+2)+k) : ℕ) + (η + 8*ρ^g/(1-ρ) +
      (8*(D : ℝ)*ρ^(L/2) + ρ^g/(1-ρ)/(D : ℝ)^2) +
      40*((k*(L+2) : ℕ) : ℝ)/D/(1-ρ))*(8*D)) ≤ w*D)
    (e : G.edgeSet) :
    μ.probOf {ω | w*D < ((graphMixedSquareColors G
      (graphEraseFull G (graphColoringOf L' (M ω)) g L) e).card : ℝ)} ≤ (10 : ℝ)⁻¹^k :=
  squareTail L' μ M none hD hd hg hL hl hQ hρ hρ' hη hw (by simp) hm hj hbound e

set_option maxHeartbeats 800000 in
theorem graphMixedSquareColors_cycles_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) (φ : Fin n → Fin N) {D Q g L k : ℕ} {ρ η w : ℝ}
    (hD : 1 ≤ D) (hd : G.maxDegree ≤ D) (hg : 3 ≤ g) (hL : 16 ≤ L)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hη : 0 ≤ η) (hw : 0 < w) (hv : ∀ u v, G.Adj u v → φ u ≠ φ v)
    (hc : ∀ e c, c ∈ L' e → ∀ v ∈ e.val, c ≠ φ v)
    (hm : ∀ ω, (graphColorHost G L' g (some φ)).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), ∀ U : Finset G.edgeSet, F.card+U.card ≤ k*(L+2)+k →
      μ.probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤ (ρ/D)^F.card*η^U.card)
    (hbound : 10*((2*k+4*(k*(L+2)+k) : ℕ) + (η + 8*ρ^g/(1-ρ) +
      (8*(D : ℝ)*ρ^(L/2) + ρ^g/(1-ρ)/(D : ℝ)^2) +
      40*((k*(L+2) : ℕ) : ℝ)/D/(1-ρ))*(8*D)) ≤ w*D)
    (e : G.edgeSet) :
    μ.probOf {ω | w*D < ((graphMixedSquareColors G
      (graphEraseCycles G φ (graphColoringOf L' (M ω)) g L) e).card : ℝ)} ≤ (10 : ℝ)⁻¹^k :=
  squareTail L' μ M (some φ) hD hd hg hL hl hQ hρ hρ' hη hw
    (by intro ψ heq; cases heq; exact ⟨hv,hc⟩) hm hj hbound e

end SquareShells

section ShortTwoBlank

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N))

private def shortBody (j t : ℕ) (es : List G.edgeSet) (q : Fin N × Fin N) :
    Family (Shell L' (Fin N × Fin N)) :=
  if ht : t < es.length then
    let A := runSet L' es t q
    Family.guard (A.card = j-2) (Family.one ⟨q,A,{q.1,q.2},es[t]⟩)
  else Family.empty

private def shortShells (h : ℕ) (W : ℕ → Family (List G.edgeSet)) :=
  Family.branch (Finset.Icc 6 (h-1)) fun j => Family.branch (Finset.range j) fun t =>
    Family.branch (W j).nodes fun i => Family.branch (runLabels L' ((W j).value i) t)
      (shortBody L' j t ((W j).value i))

private def splitWords (e : G.edgeSet) (V : Finset (Fin n)) (j : ℕ) :=
  Family.branch (Finset.Icc 1 (j-2)) fun a => Family.branch V fun z =>
    let A := graphGapFam G a e.val.out.2 z
    let B := graphGapFam G (j-1-a) z e.val.out.1
    Family.branch A.nodes fun i => B.mapVal (A.value i ++ ·)

private lemma splitWords_has {e : G.edgeSet} {V : Finset (Fin n)} {j : ℕ}
    (P : GraphPath G (j-1)) (hx : P.vs 0 = e.val.out.2) (hy : P.vs (Fin.last (j-1)) = e.val.out.1)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 (j-2)) (hj : 6 ≤ j)
    (hz : P.vs ⟨a,by have := Finset.mem_Icc.1 ha; omega⟩ ∈ V) :
    (splitWords e V j).Has (List.ofFn P.es) := by
  have hh := Finset.mem_Icc.1 ha
  let A := GraphPath.segment G P 0 a (by omega)
  let B := GraphPath.segment G P a (j-1-a) (by omega)
  let z := P.vs ⟨a,by omega⟩
  have a₀ : A.vs 0 = e.val.out.2 := by
    exact hx
  have a₁ : A.vs (Fin.last a) = z := by
    exact congrArg P.vs (Fin.ext (Nat.zero_add a))
  have b₀ : B.vs 0 = z := by
    rfl
  have b₁ : B.vs (Fin.last (j-1-a)) = e.val.out.1 := by
    rw [← hy]; apply congrArg P.vs; apply Fin.ext; dsimp [B,GraphPath.segment]; omega
  have hA := graphGapFam_has_of_chain G A.vs A.es A.edge_eq
  have hB := graphGapFam_has_of_chain G B.vs B.es B.edge_eq
  rw [a₀,a₁] at hA
  rw [b₀,b₁] at hB
  have hcat : List.ofFn A.es ++ List.ofFn B.es = List.ofFn P.es := by
    apply List.ext_getElem
    · simp only [List.length_append,List.length_ofFn]; omega
    · intro i hi hi'
      by_cases h : i < a
      · rw [List.getElem_append_left (by simpa using h)]
        simp [A,GraphPath.segment]
      · rw [List.getElem_append_right (by simpa using le_of_not_gt h)]
        simp only [List.length_ofFn,List.getElem_ofFn]
        apply congrArg P.es; apply Fin.ext; dsimp [B,GraphPath.segment]; omega
  apply Family.has_branch _ _ ha
  apply Family.has_branch _ _ hz
  obtain ⟨i,hi,he⟩ := hA
  apply Family.has_branch _ _ hi
  rw [he,← hcat]
  exact Family.has_mapVal _ hB

private lemma splitWords_cost {D j : ℕ} (hd : G.maxDegree ≤ D) (hj : 6 ≤ j)
    (e : G.edgeSet) (V : Finset (Fin n)) :
    (splitWords e V j).eval (fun _ => 1) ≤ (j : ℝ)*V.card*(D : ℝ)^(j-3) := by
  simp only [splitWords,Family.eval_branch,Family.eval_mapVal]
  calc _ ≤ ∑ _a ∈ Finset.Icc 1 (j-2), ∑ _z ∈ V, (D : ℝ)^(j-3) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun z _ => ?_
            have hh := Finset.mem_Icc.1 ha
            have hA := graphGapFam_eval_one_le G hd hh.1 e.val.out.2 z
            have hB := graphGapFam_eval_one_le G hd (by omega : 1 ≤ j-1-a) z e.val.out.1
            rw [Finset.sum_const,nsmul_eq_mul]
            simp only [Family.eval,Finset.sum_const,nsmul_eq_mul,mul_one] at hA
            rw [show j-3 = (a-1)+((j-1-a)-1) by omega,pow_add]
            exact mul_le_mul hA hB (Family.eval_nonneg _ fun _ _ => zero_le_one) (by positivity)
       _ ≤ _ := by
         simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
         rw [mul_assoc]
         gcongr
         exact_mod_cast (by omega : j-2+1-1 ≤ j)

private lemma short_cost {D Q h d : ℕ} {ρ K : ℝ} (hD : 0 < D)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hK : 0 ≤ K) (hd : d ≤ 1)
    (W : ℕ → Family (List G.edgeSet))
    (hs : ∀ j ∈ Finset.Icc 6 (h-1), (W j).eval (fun _ => 1) ≤ K*(D : ℝ)^(j-2-d)) :
    (shortShells L' h W).eval (fun S => (ρ/D)^S.pins.card) ≤
      4*(h : ℝ)^2*K*(D : ℝ)^(2-d) := by
  let p := ρ/(D:ℝ)
  have hp : 0 ≤ p := div_nonneg hρ.le (Nat.cast_nonneg _)
  have hd' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hQ2 := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) Q) hQ
  simp only [shortShells,Family.eval_branch]
  calc _ ≤ ∑ _j ∈ Finset.Icc 6 (h-1), (h : ℝ)*(4*K*(D:ℝ)^(2-d)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_Icc.1 hj
          have hterms : ∀ t, ∑ i ∈ (W j).nodes, ∑ q ∈ runLabels L' ((W j).value i) t,
              (shortBody L' j t ((W j).value i) q).eval (fun S => p^S.pins.card) ≤ 4*K*(D:ℝ)^(2-d) := by
            intro t
            calc _ ≤ ∑ _i ∈ (W j).nodes, (Q:ℝ)^2*p^(j-2) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      apply (Finset.sum_le_sum (g := fun _ => p^(j-2)) (fun q _ => ?_)).trans
                      · simp only [Finset.sum_const,nsmul_eq_mul]
                        exact mul_le_mul_of_nonneg_right (by exact_mod_cast runLabels_card L' hl _ t) (pow_nonneg hp _)
                      · unfold shortBody
                        split
                        next => simp only [Family.eval_guard,Family.eval_one]; split
                                next hh => rw [hh]
                                next => exact pow_nonneg hp _
                        next => simpa using pow_nonneg hp (j-2)
                 _ ≤ (K*(D : ℝ)^(j-2-d))*((Q:ℝ)^2*p^(j-2)) := by
                      simp only [Finset.sum_const,nsmul_eq_mul]
                      exact mul_le_mul_of_nonneg_right (by
                        simpa only [Family.eval,Finset.sum_const,nsmul_eq_mul,mul_one] using hs j hj) (by positivity)
                 _ = K*((Q:ℝ)^2/((D:ℝ)^d))*ρ^(j-2) := by
                       have he := geom_cancel hD ρ (show d ≤ j-2 by omega)
                       dsimp only [p]; linear_combination K*(Q:ℝ)^2*he
                 _ ≤ _ := by
                       have hratio : (Q:ℝ)^2/(D:ℝ)^d ≤ 4*(D:ℝ)^(2-d) := by
                         rw [div_le_iff₀ (pow_pos hd' _),mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : d ≤ 2)]
                         nlinarith only [hQ2]
                       have powle : ρ^(j-2) ≤ 1 := pow_le_one₀ hρ.le hρ'.le
                       have hh := mul_le_mul hratio powle (pow_nonneg hρ.le _) (by positivity)
                       nlinarith only [mul_le_mul_of_nonneg_left hh hK]
          apply (Finset.sum_le_sum (fun t _ => hterms t)).trans
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ h)) (by positivity)
       _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
          have hc : ((h-1+1-6 : ℕ) : ℝ) ≤ h := by exact_mod_cast (by omega : h-1+1-6 ≤ h)
          calc _ ≤ (h : ℝ)*(h*(4*K*(D:ℝ)^(2-d))) := mul_le_mul_of_nonneg_right hc (by positivity)
               _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem graphDisjointTwoBlankRange_short_tail_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (GraphAssign L')) {D Q g h L k : ℕ} {ρ η b : ℝ}
    (hD : 1 ≤ D) (hd : G.maxDegree ≤ D) (hg : 3 ≤ g) (hL : 16 ≤ L)
    (hl : ∀ e, (L' e).card ≤ Q) (hQ : (Q : ℝ) ≤ 2*D) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hη : 0 ≤ η) (hb : 0 < b)
    (hm : ∀ ω, (graphColorHost G L' g none).IsMatching (M ω))
    (hj : ∀ F : Finset (GraphAssign L'), ∀ U : Finset G.edgeSet, F.card+U.card ≤ k*(L+h)+k →
      μ.probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤ (ρ/D)^F.card*η^U.card)
    (hbound : 10*(6*(k:ℝ)*D + (4*(h:ℝ)^2*(h*(2*(k*(L+h)+k) : ℕ))*D +
      (η + 8*ρ^g/(1-ρ) + (8*(D : ℝ)*ρ^(L/2) + ρ^g/(1-ρ)/(D : ℝ)^2) +
      40*((k*(L+h) : ℕ) : ℝ)/D/(1-ρ))*(4*(h : ℝ)^2*D^2))) ≤ b*D^2)
    (e : G.edgeSet) :
    μ.probOf {ω | b*(D : ℝ)^2 < ((graphDisjointTwoBlankRange G
      (graphEraseFull G (graphColoringOf L' (M ω)) g L) e 6 (h-1)).card : ℝ)} ≤ (10 : ℝ)⁻¹^k := by
  let W (j : ℕ) := graphGapFam G (j-1) e.val.out.2 e.val.out.1
  let V := 2*(k*(L+h)+k)
  let p := ρ/(D:ℝ)
  have hd' : (0:ℝ)<D := Nat.cast_pos.2 hD
  apply shellMoment L' μ M none (B := h) (C := 6*(k:ℝ)*D)
    (X₀ := 4*(h:ℝ)^2*D^2) (Y₀ := 4*(h:ℝ)^2*((h*V : ℕ) : ℝ)*D)
    hD hd hg hL hl hQ hρ hρ' hη (by simp) hm hj _
    (shortShells L' h W) (fun s => shortShells L' h (splitWords e (namedVertices L' s))) _ _ _
    (by positivity) (by positivity) (by positivity) (by positivity) (by simpa [deletionBudget,V] using hbound)
  · simpa using short_cost L' hD hl hQ hρ hρ' zero_le_one (d := 0) (by decide) W
      (fun j hj => by
        have := Finset.mem_Icc.1 hj
        simpa only [W,one_mul,Nat.sub_zero,Nat.sub_sub] using
          graphGapFam_eval_one_le G hd (by omega : 1 ≤ j-1) e.val.out.2 e.val.out.1)
  · intro i hik s hi
    have hv : (namedVertices L' s).card ≤ V := (named_card L' s).trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (hi.1.trans (Nat.mul_le_mul_right _ hik.le)) (hi.2.1.trans hik.le)))
    apply (short_cost L' hD hl hQ hρ hρ' (K := ((h*V : ℕ) : ℝ)) (by positivity)
      (d := 1) (by decide) _ ?_).trans (by simp)
    intro j hj
    have hh := Finset.mem_Icc.1 hj
    apply (splitWords_cost hd hh.1 e _).trans
    simp only [Nat.cast_mul,Nat.sub_sub]
    gcongr
    · exact_mod_cast (by omega : j ≤ h)
  · intro i hik s hi ω
    dsimp only
    intro _
    let Ψ := graphEraseFull G (graphColoringOf L' (M ω)) g L
    let X := graphDisjointTwoBlankRange G Ψ e 6 (h-1)
    let old (q : Fin N × Fin N) := q.1 ∈ s.2.2 ∨ q.2 ∈ s.2.2
    have hp := graphEraseFull_proper G (g := g) (L := L) (graphColoringOf_proper G L' (hm ω))
    refine ⟨X.filter old,?_,?_⟩
    · have ho := twoBlank_omit hd hp e 6 (h-1) s.2.2
      have hs := hi.2.2.1.trans (Nat.mul_le_mul_left 2 hik.le)
      exact_mod_cast ho.trans (Nat.mul_le_mul_right D (show 3*s.2.2.card ≤ 6*k by omega))
    · intro q hq
      obtain ⟨hX,hn⟩ := Finset.mem_sdiff.1 hq
      have fresh : ¬old q := fun h' => hn (Finset.mem_filter.2 ⟨hX,h'⟩)
      obtain ⟨hc,hmiss,f,_,w,h6,hlo,hhi,hw⟩ := (Finset.mem_filter.1 hX).2
      obtain ⟨P⟩ := twoBlankPath_of_witness hp hc hmiss h6 hw
      let es := List.ofFn P.path.es
      let A := runSet L' es P.hole.val q
      let S : Shell L' (Fin N × Fin N) := ⟨q,A,{q.1,q.2},P.path.es P.hole⟩
      obtain ⟨hcs,ha,size,hcol⟩ := run_represented L' (fun _ _ hz => graphEraseFull_eq_some_imp G hz) P (by omega)
      have old' : ∀ z ∈ S.pins, Ψ z.val.1 = some z.val.2 ∧ z.val.2 ∈ S.colors := fun z hz =>
        ⟨(hcol z hz).1,by simpa [S] using (hcol z hz).2⟩
      have hreal : shellReal L' s (M ω) Ψ h S :=
        ⟨oneShell L' s hi (size.le.trans (by omega)) Finset.card_le_two
          (Finset.disjoint_left.2 fun c hc' hold => fresh (by
            rcases Finset.mem_insert.1 hc' with rfl | hc'
            · exact Or.inl hold
            · obtain rfl := Finset.mem_singleton.1 hc'; exact Or.inr hold)) old',ha,fun z hz => (hcol z hz).1⟩
      have member (B : ℕ → Family (List G.edgeSet)) (hs : (B w.length).Has es) : (shortShells L' h B).Has S := by
        apply Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hlo,hhi⟩)
        apply Family.has_branch _ _ (Finset.mem_range.2 (P.hole.isLt.trans_le (Nat.sub_le _ _)))
        obtain ⟨i,hmem,heq⟩ := hs
        apply Family.has_branch _ _ hmem
        rw [heq]
        apply Family.has_branch _ _ hcs
        have ht : P.hole.val < es.length := by simp [es]
        simp only [shortBody,ht,↓reduceDIte]
        apply Family.has_guard (by simpa only [Nat.sub_sub] using size)
        simpa [S,es,A] using Family.has_one S
      refine ⟨S,rfl,hreal,?_⟩
      by_cases near : ∃ v ∈ S.hole.val, v ∈ namedVertices L' s
      · obtain ⟨v,hv,hname⟩ := near
        change v ∈ (P.path.es P.hole).val at hv
        rw [P.path.edge_eq] at hv
        apply Or.inl; apply member
        have ll := P.left_pos
        have rr := P.right_pos
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact splitWords_has P.path P.start P.finish P.hole.val (Finset.mem_Icc.2 (by constructor <;> omega)) h6 hname
        · exact splitWords_has P.path P.start P.finish (P.hole.val+1) (Finset.mem_Icc.2 (by constructor <;> omega)) h6 hname
      · have hgap : (W w.length).Has es := by
          simpa only [P.start,P.finish] using graphGapFam_has_of_chain G P.path.vs P.path.es P.path.edge_eq
        exact Or.inr ⟨member W hgap,P.blank,fun v hv hname => near ⟨v,hv,hname⟩⟩

end ShortTwoBlank

section Scales

open Filter

private def Slow (f : ℕ → ℝ) : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∀ᶠ D : ℕ in atTop, |f D| ≤ ε*(D:ℝ)^c

private lemma slowConst (x : ℝ) : Slow (fun _ => x) := by
  intro ε c he hc
  simpa using eventually_kL_poly_le (abs_nonneg x) he hc 0 0

private lemma slowK : Slow (fun D => (kParam D : ℝ)) := by
  intro ε c he hc
  simpa using eventually_kL_poly_le zero_le_one he hc 1 0

private lemma slowL : Slow (fun D => (logCutoff D : ℝ)) := by
  intro ε c he hc
  simpa using eventually_kL_poly_le zero_le_one he hc 0 1

private lemma slowAdd {f g} (hf : Slow f) (hg : Slow g) : Slow (fun D => f D+g D) := by
  intro ε c he hc
  filter_upwards [hf (ε/2) c (half_pos he) hc,hg (ε/2) c (half_pos he) hc] with D h₁ h₂
  exact (abs_add_le _ _).trans (by linarith)

private lemma slowMul {f g} (hf : Slow f) (hg : Slow g) : Slow (fun D => f D*g D) := by
  intro ε c he hc
  filter_upwards [hf ε (c/2) he (half_pos hc),hg 1 (c/2) zero_lt_one (half_pos hc)] with D h₁ h₂
  rw [abs_mul]
  calc _ ≤ (ε*(D:ℝ)^(c/2))*(1*(D:ℝ)^(c/2)) := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
       _ = _ := by rw [one_mul,mul_assoc,← Real.rpow_add_of_nonneg (Nat.cast_nonneg D) (by linarith : 0 ≤ c/2)
                         (by linarith : 0 ≤ c/2),add_halves]

private lemma slowPow {f} (a : ℕ) (hf : Slow f) : Slow (fun D => (f D)^a) := by
  induction a with
  | zero => simpa using slowConst 1
  | succ a ih => simpa only [pow_succ] using slowMul ih hf

private lemma slowDiv {f} (x : ℝ) (hf : Slow f) : Slow (fun D => f D/x) := by
  simpa only [div_eq_mul_inv] using slowMul hf (slowConst x⁻¹)

private lemma slowBound {f} {t : ℝ} (ht : 0 < t) (hf : Slow f) :
    ∀ᶠ D : ℕ in atTop, f D ≤ t*D := by
  filter_upwards [hf t 1 ht zero_lt_one] with D h
  exact (le_abs_self _).trans (by simpa using h)

local macro "graph_poly" : tactic => `(tactic|
  repeat' first | exact slowK | exact slowL | exact slowConst _ | apply slowPow
                | apply slowMul | apply slowAdd | apply slowDiv)

private structure GraphScales (D g h : ℕ) (ρ ξ r σ b : ℝ) : Prop where
  hgL : g ≤ logCutoff D
  hD : 16 ≤ D
  zratio : 4*((kParam D*logCutoff D : ℕ):ℝ)*(logCutoff D)/D ≤ 1/2
  zbound : 10*(4*(kParam D:ℝ)^2+18*ρ^(g-2)/(1-ρ)*D+24*kParam D*(logCutoff D:ℝ)^3) ≤ r/8*D
  pratio : 4*((kParam D*(logCutoff D/2) : ℕ):ℝ)*((logCutoff D/2 : ℕ):ℝ)/D ≤ 1/2
  pbound : ((3:ℝ)*D)^2*ρ^(logCutoff D/2-1)+48*((kParam D*(logCutoff D/2) : ℕ):ℝ)*
    ((logCutoff D/2 : ℕ):ℝ)*D*ρ^((logCutoff D/2)/2) ≤ 1
  rigid : 10*(ρ^g/(1-ρ)/(D:ℝ)) ≤ kParam D
  degree : (ξ+ξ/8+ξ)*D+2+2*(r/8*D)+402*(kParam D:ℝ)^2+21*kParam D ≤ r*D
  menu : 10*(4*(kParam D:ℝ)^2+(4*D*(ρ^(g-1)/(1-ρ))+
    (2+2*((kParam D*logCutoff D:ℕ):ℝ))^2*(16*kParam D/(1-ρ)))) ≤ σ/2*D
  pairs : 10*(4*(kParam D:ℝ)^2+(4*D*(ρ^2/(1-ρ))+
    (2+2*((kParam D*logCutoff D:ℕ):ℝ))^2*(16*kParam D/(1-ρ)))) ≤ (100/(1-ρ))*D
  square : let k := kParam D; let L := logCutoff D
    10*(((2*k+4*(k*(L+2)+k):ℕ):ℝ)+deletionBudget D (k*(L+2)) g L ρ (3*ξ)*(8*D)) ≤ σ/64*D
  short : let k := kParam D; let L := logCutoff D
    10*(6*(k:ℝ)*D+(4*(h:ℝ)^2*((h*(2*(k*(L+h)+k)):ℕ):ℝ)*D+
      deletionBudget D (k*(L+h)) g L ρ (3*ξ)*(4*(h:ℝ)^2*D^2))) ≤ b*D^2
  long : 10*(6*(kParam D:ℝ)*D+(D:ℝ)^2*(4*∑ j ∈ Finset.Icc h (2*logCutoff D), (j:ℝ)*ρ^(j-2))) ≤ b*D^2
  vacancy : 2 ≤ (ξ/2)*D

set_option maxHeartbeats 800000 in
private theorem chooseGraphScales {ρ r σ b : ℝ} (hρ : 0 < ρ) (hlt : ρ < 1)
    (hr : 0 < r) (hσ : 0 < σ) (hb : 0 < b) :
    ∃ (ξ : ℝ) (g h : ℕ), 0 < ξ ∧ ξ < 1/8 ∧ 6 ≤ h ∧ Even h ∧ h ≤ g ∧ 6 ∣ g ∧
      ∀ᶠ D : ℕ in atTop, GraphScales D g h ρ ξ r σ b := by
  obtain ⟨h,hh,he,htail⟩ := exists_even_linear_geom_lt hρ hlt (show 0 < b/20 by positivity)
  let A : ℝ := 100000*(1+(h:ℝ)^2)
  let t := min 1 (min r (min σ b))/A
  have hA : 0 < A := by dsimp [A]; positivity
  have ht : 0 < t := div_pos (lt_min zero_lt_one (lt_min hr (lt_min hσ hb))) hA
  have hAt : A*t = min 1 (min r (min σ b)) := by dsimp [t]; field_simp [hA.ne']
  have ht1 : A*t ≤ 1 := by rw [hAt]; exact min_le_left _ _
  have htr : A*t ≤ r := by rw [hAt]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hts : A*t ≤ σ := by rw [hAt]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htb : A*t ≤ b := by rw [hAt]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  dsimp [A] at ht1 htr hts htb
  have hextra := mul_nonneg (sq_nonneg (h:ℝ)) ht.le
  let ξ := t/10
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξ' : ξ < 1/8 := by dsimp [ξ]; nlinarith only [ht1,hextra]
  have den := sub_pos.2 hlt
  obtain ⟨g,hg,hg6,hdiv,hpow⟩ := exists_mul_six_pow_lt hρ.le hlt (mul_pos ht den) h
  have hpow' : ρ^(g-2)/(1-ρ) ≤ t := (div_le_iff₀ den).2 hpow.le
  have hpow₁ : ρ^(g-1)/(1-ρ) ≤ t := (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one hρ.le hlt.le (by omega : g-2 ≤ g-1)) den.le).trans hpow'
  have hpow₂ : ρ^g/(1-ρ) ≤ t := (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one hρ.le hlt.le (Nat.sub_le _ _)) den.le).trans hpow'
  refine ⟨ξ,g,h,hξ,hξ',hh,he,hg,hdiv,?_⟩
  have scale {f : ℕ → ℝ} (hf : Slow f) := slowBound ht hf
  have E₁ := scale (f := fun D => 4*(kParam D:ℝ)*(logCutoff D:ℝ)^2) (by graph_poly)
  have E₂ := scale (f := fun D => 40*(kParam D:ℝ)^2+240*kParam D*(logCutoff D:ℝ)^3) (by graph_poly)
  have E₃ := scale (f := fun D => 2+402*(kParam D:ℝ)^2+21*kParam D) (by graph_poly)
  have E₄ := scale (f := fun D => 40*(kParam D:ℝ)^2+
    10*(2+2*((kParam D:ℝ)*logCutoff D))^2*(16*kParam D/(1-ρ))) (by graph_poly)
  have E₇ := scale (f := fun D => 40*((kParam D:ℝ)*(logCutoff D+(h:ℝ)))/(1-ρ)) (by graph_poly)
  have E₈ := scale (f := fun D => 2*(kParam D:ℝ)+4*(kParam D*(logCutoff D+2:ℝ)+kParam D)) (by graph_poly)
  have E₉ := scale (f := fun D => 6*(kParam D:ℝ)+4*(h:ℝ)^2*((h:ℝ)*(2*(kParam D*(logCutoff D+(h:ℝ))+kParam D)))) (by graph_poly)
  have E₁₀ := scale (f := fun D => (6:ℝ)*kParam D) (by graph_poly)
  have E₁₁ := slowBound (show 0 < ξ/2 by positivity) (slowConst 2)
  have E₁₂ := eventually_poly_mul_lam_logCutoff_le (C := 18) (by norm_num) hρ hlt ht 1 2 2 (by decide)
  have E₁₃ := eventually_poly_mul_lam_logCutoff_le (C := 9) (by norm_num) hρ hlt (by norm_num : (0:ℝ)<1/2) 2 2 1 (by decide)
  have E₁₄ := eventually_poly_mul_lam_logCutoff_le (C := 48) (by norm_num) hρ hlt (by norm_num : (0:ℝ)<1/2) 2 4 0 (by decide)
  filter_upwards [eventually_ge_atTop 16,eventually_log_ge ((g:ℝ)+1),
    E₁,E₂,E₃,E₄,E₇,E₈,E₉,E₁₀,E₁₁,E₁₂,E₁₃,E₁₄] with D hD hlog e₁ e₂ e₃ e₄ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄
  let k := kParam D
  let L := logCutoff D
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hd : (0:ℝ)<D := zero_lt_one.trans_le hD1
  have hk : 1 ≤ k := kParam_pos (by omega)
  have hL : 16 ≤ L := logCutoff_ge_16 (by omega)
  have hgL : g ≤ L := by
    have hl := logCutoff_ge_sq_log D
    have hlog' : (1:ℝ) ≤ Real.log (D:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g]
    exact_mod_cast (show (g:ℝ) ≤ (L:ℝ) by dsimp [L]; nlinarith [mul_nonneg (zero_le_one.trans hlog') (sub_nonneg.2 hlog')])
  have hhalf : ((L/2:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
  have hhalfprod : ((k*(L/2):ℕ):ℝ)*((L/2:ℕ):ℝ) ≤ (k:ℝ)*(L:ℝ)^2 := by
    rw [Nat.cast_mul,sq,mul_assoc]; gcongr
  have htD := mul_le_mul_of_nonneg_right (show t ≤ 1/2 by nlinarith only [ht1,hextra]) hd.le
  have hz := mul_le_mul_of_nonneg_right hpow' hd.le
  have hm := mul_le_mul_of_nonneg_right hpow₁ hd.le
  have H₁ := mul_le_mul_of_nonneg_right htr hd.le
  have H₂ := mul_le_mul_of_nonneg_right hts hd.le
  have H₃ := mul_le_mul_of_nonneg_right htb (sq_nonneg (D:ℝ))
  have H₄ := mul_le_mul_of_nonneg_right hextra hd.le
  have H₅ := mul_le_mul_of_nonneg_right hextra (sq_nonneg (D:ℝ))
  have cuts (a : ℕ) (ha : a ≤ h) :
      deletionBudget D (k*(L+a)) g L ρ (3*ξ) ≤ 12*t := by
    unfold deletionBudget
    have term : 40*((k*(L+a):ℕ):ℝ)/D/(1-ρ) ≤ t := by
      rw [div_right_comm,div_le_iff₀ hd,Nat.cast_mul,Nat.cast_add]
      apply le_trans _ e₇
      gcongr
    have hdec : 8*(D:ℝ)*ρ^(L/2) ≤ t := by
      have pp := pow_le_pow_of_le_one hρ.le hlt.le (Nat.sub_le (L/2) 2)
      have h' := mul_le_mul_of_nonneg_left pp (show 0 ≤ 8*(D:ℝ) by positivity)
      simp only [pow_one] at e₁₂
      have s' : 0 ≤ (D:ℝ)*ρ^(L/2-2) := by positivity
      dsimp [L] at h' s' ⊢; linarith only [h',s',e₁₂]
    have hq := div_le_self (show 0 ≤ ρ^g/(1-ρ) by positivity) (one_le_pow₀ hD1 (n := 2))
    dsimp [ξ]; rw [mul_div_assoc]; linarith only [term,hdec,hpow₂,hq,ht]
  refine ⟨hgL,hD,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,e₁₁⟩
  · rw [div_le_iff₀ hd,Nat.cast_mul]; nlinarith only [e₁,htD]
  · rw [mul_div_assoc 18]; nlinarith only [e₂,hz,H₁,H₄,mul_nonneg ht.le hd.le]
  · rw [div_le_iff₀ hd]; dsimp [k,L] at hhalfprod; nlinarith only [e₁,htD,hhalfprod]
  · have hsize : ((k*(L/2):ℕ):ℝ)*((L/2:ℕ):ℝ) ≤ D := by nlinarith only [hhalfprod,e₁,htD,hd]
    have h' := mul_le_mul_of_nonneg_right hsize (show 0 ≤ (D:ℝ)*ρ^(L/4) by positivity)
    simp only [Nat.sub_zero] at e₁₄
    rw [show (logCutoff D/2)/2 = logCutoff D/4 by omega]
    dsimp [k,L] at h'; nlinarith only [h',e₁₃,e₁₄]
  · have he' := div_le_self (show 0 ≤ ρ^g/(1-ρ) by positivity) hD1
    have hk' : (1:ℝ) ≤ kParam D := by exact_mod_cast hk
    nlinarith only [he',hpow₂,hk',ht1,hextra]
  · dsimp [ξ]; nlinarith only [e₃,H₁,H₄]
  · push_cast; nlinarith only [e₄,hm,H₂,H₄,mul_nonneg ht.le hd.le]
  · have hbase := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (show ρ^2 ≤ 1 from pow_le_one₀ hρ.le hlt.le) den.le) hd.le
    have hunit : 1 ≤ 1/(1-ρ) := (le_div_iff₀ den).2 (by linarith)
    have hu := mul_le_mul_of_nonneg_right hunit hd.le
    push_cast; rw [show (100:ℝ)/(1-ρ) = 100*(1/(1-ρ)) by ring]; nlinarith only [e₄,hbase,hu,htD,hd]
  · dsimp only; push_cast
    have hs' := mul_le_mul_of_nonneg_right (cuts 2 (by omega)) hd.le
    dsimp [k,L] at hs'; nlinarith only [e₈,hs',H₂,H₄]
  · dsimp only; push_cast
    have hs' := mul_le_mul_of_nonneg_right (cuts h le_rfl) (show 0 ≤ (h:ℝ)^2*(D:ℝ)^2 by positivity)
    have he' := mul_le_mul_of_nonneg_right e₉ hd.le
    dsimp [k,L] at hs'; nlinarith only [he',hs',H₃,H₅,mul_nonneg ht.le (sq_nonneg (D:ℝ))]
  · have he' := mul_le_mul_of_nonneg_right e₁₀ hd.le
    have h' := mul_le_mul_of_nonneg_right (htail (2*logCutoff D)).le (sq_nonneg (D:ℝ))
    nlinarith only [he',h',H₃,H₅]

end Scales

section GraphLaw

open Filter

private def safeFraction (α : ℝ) := min (safeDensity α 3 (1/(α-1))/64) (1/2)

private lemma safeFraction_pos {α : ℝ} (ha : 1 < α) : 0 < safeFraction α := by
  have hi : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hpos := sub_pos.2 hi
  unfold safeFraction safeDensity
  exact lt_min (by positivity) (by norm_num)

private def graphParams (total : Bool) (g : ℕ) := if total then graphTotalHostParams g else graphListHostParams g

private def tapeRadius (D g rLoc : ℕ) := 4*logCutoff D+5+(2*g+2)*rLoc

private structure GraphLaw {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L' : G.edgeSet → Finset (Fin N)) (φ : Option (Fin n → Fin N)) (D Q g rLoc : ℕ) (α ξ ρ : ℝ)
    (Tape : GraphAssign L' → Type) [∀ x, Fintype (Tape x)] (dist : ∀ x, FinDist (Tape x))
    (M : (∀ x, Tape x) → Finset (GraphAssign L')) : Prop where
  cf : ∀ ω, (graphColorHost G L' g φ).IsConflictFree (M ω)
  dep : ∀ x, EventDependsOn {ω | x ∈ M ω} ((graphColorHost G L' g φ).assignBall x rLoc)
  joint : ∀ (F : Finset (GraphAssign L')) (U : Finset (GraphRes G N)), U ⊆ (graphColorHost G L' g φ).targets → F.card+U.card ≤ MParam D →
    (prodDist dist).probOf {ω | F ⊆ M ω ∧ U ⊆ (graphColorHost G L' g φ).vac (M ω)} ≤
      (ρ/D)^F.card*(3*ξ)^U.card
  init : ∀ v, (prodDist dist).probOf {ω | (ξ+ξ/8+ξ)*D+2 < (graphBlankDeg G (graphColoringOf L' (M ω)) v : ℝ)} ≤
    (10:ℝ)⁻¹^kParam D
  safe : φ = none → ∀ e : G.edgeSet, (prodDist dist).probOf
    {ω | ((graphRawSafeColors G L' g (M ω) e).card : ℝ) < 4*safeFraction α*Q} ≤ (10:ℝ)⁻¹^kParam D
  lll : 4*(20*(D:ℝ)^2*(10:ℝ)⁻¹^kParam D)*((((D+1)^(2*tapeRadius D g rLoc+1) : ℕ):ℝ)+1) ≤ 1

set_option maxHeartbeats 800000 in
private theorem graphLaw_eventually (m3 : MetaTheoremPkg) (total : Bool) (g : ℕ) {α ξ ρ : ℝ}
    (ha : 1 < α) (hρ : α⁻¹ ≤ ρ) (hξ : 0 < ξ) (hξ' : ξ < 1/8) :
    ∃ rLoc : ℕ, ∀ᶠ D : ℕ in atTop,
      let Q := Nat.ceil (α*(D:ℝ))
      16 ≤ D → (2:ℝ) ≤ ξ/2*D → ∀ {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (L' : G.edgeSet → Finset (Fin N)) (φ : Option (Fin n → Fin N)),
        φ.isSome = total → G.maxDegree ≤ D → (∀ e, Q-2 ≤ (L' e).card ∧ (L' e).card ≤ Q) →
        (graphColorHost G L' g φ).SatisfiesHypotheses (graphParams total g) D Q →
        ∃ (T : GraphAssign L' → Type) (fi : ∀ x, Fintype (T x)), letI := fi
          ∃ (dist : ∀ x, FinDist (T x)) (M : (∀ x, T x) → Finset (GraphAssign L')),
            GraphLaw G L' φ D Q g rLoc α ξ ρ T dist M := by
  let Λ (j : ℕ) : ℝ := if Even j then 1 else 0
  let S := 1/(α-1)
  let σ := safeFraction α
  let hp := graphParams total g
  have hS : 0 ≤ S := (div_pos zero_lt_one (sub_pos.2 ha)).le
  have hσ := safeFraction_pos ha
  have hσ' : σ ≤ safeDensity α hp.s S/64 := by
    have hs : hp.s = 3 := by cases total <;> rfl
    rw [hs]; exact min_le_left _ _
  obtain ⟨R,rLoc,θ,κ,hR,hθ,_,Ddeg,Djoint,κt,Dt,_,_,_,κs,Ds,ht,_,hs,metaThm⟩ :=
    m3.theorem1_meta_type0 hp ξ (ξ/8) hξ hξ' (by positivity) le_rfl
  refine ⟨rLoc,?_⟩
  filter_upwards [eventually_ge_atTop (max Ddeg (max (Djoint ξ) (max (Dt ξ) (Ds α Λ S σ)))),
    eventually_MParam_le_floor_rpow hθ,eventually_exp_neg_rpow_le_ten_inv_k (ht ξ hξ),
    eventually_exp_neg_rpow_le_ten_inv_k (hs α Λ S σ ha hS hσ hσ'),
    eventually_lll_bound (C_deg := 1) le_rfl (C_prob := 20) (by norm_num) 2 8
      (11+2*((2*g+2)*rLoc)) (by decide)] with D hD cap traj safe lll
  intro Q h16 hsmall n N G _ L' φ hmode hd hl hyp
  have hdeg : Ddeg ≤ D := (le_max_left _ _).trans hD
  have hjoint : Djoint ξ ≤ D := by grind
  have htraj : Dt ξ ≤ D := by grind
  have hsafe : Ds α Λ S σ ≤ D := by grind
  have hD' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have ha' : 0 < α := zero_lt_one.trans ha
  have hαQ : α*D ≤ (Q:ℝ) := Nat.le_ceil _
  have hDQ' : (D:ℝ) ≤ Q := (le_mul_of_one_le_left hD'.le ha.le).trans hαQ
  have hDQ : D ≤ Q := by exact_mod_cast hDQ'
  have hQ' := hD'.trans_le hDQ'
  obtain ⟨T,fi,dist,M,_,_,_,cf,dep,_,_,joint,tr,_,sf⟩ := metaThm D Q _ hdeg hyp
  let := fi
  refine ⟨T,fi,dist,M R,fun ω => cf R ω le_rfl,dep R le_rfl,?_,?_,?_,?_⟩
  · have hrate : ((1-ξ)+ξ)/Q ≤ ρ/D := by
      rw [sub_add_cancel]
      calc 1/(Q:ℝ) ≤ 1/(α*D) := one_div_le_one_div_of_le (mul_pos ha' hD') hαQ
           _ = α⁻¹/D := by field_simp [ha'.ne',hD'.ne']
           _ ≤ _ := div_le_div_of_nonneg_right hρ hD'.le
    have htgt {v} (hv : v ∈ (graphColorHost G L' g φ).targets) :
        0 ≤ 1-(1-ξ)*((graphColorHost G L' g φ).resDeg v:ℝ)/Q+ξ/8+ξ ∧
        1-(1-ξ)*((graphColorHost G L' g φ).resDeg v:ℝ)/Q+ξ/8+ξ ≤ 3*ξ := by
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.1 hv
      rw [graphColorHost_target_deg G L']
      have hn := hl e
      have hi : ((L' e).card:ℝ) ≤ Q := by exact_mod_cast hn.2
      have lo : (Q:ℝ)-2 ≤ (L' e).card := by
        have h2 : 2 ≤ Q := by omega
        simpa only [Nat.cast_sub h2,Nat.cast_ofNat] using
          (show ((Q-2:ℕ):ℝ) ≤ (L' e).card by exact_mod_cast hn.1)
      have ha₁ := mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 1-ξ)
      have ha₂ := mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ 1-ξ)
      have hsm := hsmall.trans (mul_le_mul_of_nonneg_left hDQ' (by positivity))
      constructor <;> field_simp [hQ'.ne'] <;> nlinarith only [ha₁,ha₂,hsm,hξ,mul_pos hξ hQ']
    intro F U hU hc
    exact joint_uncond_le_of_meta _ _ _ (fun ω => cf R ω le_rfl)
      (div_nonneg ((inv_pos.2 ha').le.trans hρ) hD'.le) (by positivity) hrate
      (fun _ hv => le_min zero_le_one (htgt hv).1) (fun _ hv => (min_le_right _ _).trans (htgt hv).2)
      (fun F' U' hm hsep hsize => (joint ξ hξ hjoint R le_rfl F' U' hm hsep hsize).2 rfl)
      (by rw [sub_add_cancel]; positivity) F U hU (hc.trans cap)
  · intro v
    exact (graph_init_blankDeg_tail_le G L' (prodDist dist) hR (by omega : 1 ≤ Q) hd hDQ hl M
      (tr ξ hξ htraj) hξ.le (by linarith) v).trans traj
  · intro he e
    subst φ
    have ht' : total = false := hmode.symm
    subst total
    have htgt : Sum.inl e ∈ (graphColorHost G L' g none).targets := Finset.mem_image_of_mem _ (Finset.mem_univ e)
    have hdg : (7/8:ℝ)*(Q:ℝ) ≤ (graphColorHost G L' g none).resDeg (.inl e) := by
      rw [graphColorHost_target_deg]
      have hl' : ((Q-2:ℕ):ℝ) ≤ (L' e).card := by exact_mod_cast (hl e).1
      exact (by linarith only [graphTotal_target_degree_lower (by omega : 16 ≤ Q),hl'])
    have hh := sf α Λ S σ ha hS hσ hσ' hsafe (graphColorHost_list_isOneJob G L' g)
      (graphColorHost_list_satisfiesSafeHypotheses G L' g ha rfl hd (fun e => (hl e).2)) (.inl e) htgt hdg
    simpa only [graphRawSafeColors_card] using hh.trans safe
  · have hs' : 2*tapeRadius D g rLoc+1 = 8*logCutoff D+(11+2*((2*g+2)*rLoc)) := by unfold tapeRadius; ring
    rw [hs']; push_cast; simpa using lll

end GraphLaw

section Packing

variable {n N : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L' : G.edgeSet → Finset (Fin N)} {φ : Option (Fin n → Fin N)}
    {D Q g rLoc : ℕ} {α ξ ρ : ℝ} {T : GraphAssign L' → Type} [∀ x, Fintype (T x)]
    {dist : ∀ x, FinDist (T x)} {M : (∀ x, T x) → Finset (GraphAssign L')}
    (law : GraphLaw G L' φ D Q g rLoc α ξ ρ T dist M)

include law in
private lemma rawJoint (F : Finset (GraphAssign L')) (h : F.card ≤ MParam D) :
    (prodDist dist).probOf {ω | F ⊆ M ω} ≤ (ρ/D)^F.card := by
  simpa using law.joint F ∅ (Finset.empty_subset _) (by simpa using h)

include law in
private lemma edgeJoint (F : Finset (GraphAssign L')) (U : Finset G.edgeSet) (h : F.card+U.card ≤ MParam D) :
    (prodDist dist).probOf {ω | F ⊆ M ω ∧ ∀ e ∈ U, graphColoringOf L' (M ω) e = none} ≤
      (ρ/D)^F.card*(3*ξ)^U.card := by
  let V : Finset (GraphRes G N) := U.image Sum.inl
  have size : V.card = U.card := Finset.card_image_of_injective _ Sum.inl_injective
  have hV : V ⊆ (graphColorHost G L' g φ).targets := by
    intro z hz
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  have hb := law.joint F V hV (by rwa [size]); rw [size] at hb
  refine (FinDist.probOf_mono _ ?_).trans hb
  intro ω hw
  exact ⟨hw.1,Finset.image_subset_iff.2 fun e he =>
    (graphColoringOf_eq_none_iff (G := G) (L' := L') (g := g) (φ := φ)).1 (hw.2 e he)⟩

private lemma supportCap {j : ℕ} (hj : j ≤ logCutoff D) :
    kParam D*(logCutoff D+j)+kParam D ≤ MParam D := by
  have hh := Nat.mul_le_mul_left (kParam D) hj
  unfold MParam; nlinarith only [hh,Nat.zero_le (kParam D),Nat.zero_le (kParam D*logCutoff D)]

private lemma edgeBallShift {v u : Fin n} {a b : ℕ} (hu : u ∈ graphVertexBall G v a) :
    graphEdgeBall G u b ⊆ graphEdgeBall G v (a+b) := by
  intro e he
  obtain ⟨w,hw,hf⟩ := Finset.mem_biUnion.1 he
  exact Finset.mem_biUnion.2 ⟨w,graphVertexBall_trans G hu hw,hf⟩

private def inside (D : ℕ) := 4*logCutoff D+5

include law in
private lemma localColorTest (v : Fin n) (P : (G.edgeSet → Option (Fin N)) → Prop)
    (h : ∀ Φ Ψ, (∀ e ∈ graphEdgeBall G v (inside D), Φ e = Ψ e) → (P Φ ↔ P Ψ)) :
    EventDependsOn {ω | P (graphColoringOf L' (M ω))} (graphAssignBall G L' v (tapeRadius D g rLoc)) :=
  graph_eventDependsOn_of_ball G L' M law.dep P h

private lemma blankAt_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {v : Fin n} {d : ℕ}
    (h : ∀ e ∈ graphEdgeBall G v d, Φ e = Ψ e) : graphBlankDeg G Φ v = graphBlankDeg G Ψ v := by
  unfold graphBlankDeg
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_congr_right fun hv => by
    rw [h e (Finset.mem_biUnion.2 ⟨v,self_mem_graphVertexBall G v _,Finset.mem_filter.2 ⟨Finset.mem_univ _,hv⟩⟩)]

private lemma erasedNear {Φ Ψ : G.edgeSet → Option (Fin N)} {v : Fin n} {a b d : ℕ}
    (h : ∀ e ∈ graphEdgeBall G v d, Φ e = Ψ e) (hr : a+b ≤ d)
    (funct : (G.edgeSet → Option (Fin N)) → G.edgeSet → Option (Fin N))
    (hc : ∀ (f : G.edgeSet) (z : Fin n), z ∈ f.val →
      (∀ e ∈ graphEdgeBall G z b, Φ e = Ψ e) → funct Φ f = funct Ψ f) :
    ∀ f ∈ graphEdgeBall G v a, funct Φ f = funct Ψ f := by
  intro f hf
  obtain ⟨z,hz,hf'⟩ := Finset.mem_biUnion.1 hf
  exact hc _ _ (Finset.mem_filter.1 hf').2 (fun e he => h e (graphEdgeBall_mono G _ hr (edgeBallShift hz he)))

include law in
set_option maxHeartbeats 800000 in
private theorem packedTape (hD : 1 ≤ D) (hd : G.maxDegree ≤ D)
    (V : Fin n → Fin 3 → Set (∀ x,T x)) (E : G.edgeSet → Fin 5 → Set (∀ x,T x))
    (X : Fin n → Fin n → Set (∀ x,T x))
    (dv : ∀ v i, EventDependsOn (V v i) (graphAssignBall G L' v (tapeRadius D g rLoc)))
    (de : ∀ v e, v ∈ e.val → ∀ i, EventDependsOn (E e i) (graphAssignBall G L' v (tapeRadius D g rLoc)))
    (dx : ∀ v u, EventDependsOn (X v u) (graphAssignBall G L' v (tapeRadius D g rLoc)))
    (pv : ∀ v i, (prodDist dist).probOf (V v i) ≤ (10:ℝ)⁻¹^kParam D)
    (pe : ∀ e i, (prodDist dist).probOf (E e i) ≤ (10:ℝ)⁻¹^kParam D)
    (px : ∀ v u, (prodDist dist).probOf (X v u) ≤ (10:ℝ)⁻¹^kParam D) :
    ∃ ω, (∀ v i, ω ∉ V v i) ∧ (∀ e i, ω ∉ E e i) ∧
      ∀ v u, u ∈ (graphVertexBall G v 2).erase v → ω ∉ X v u := by
  let A v := ⋃ i ∈ (Finset.univ : Finset (Fin 3)), V v i
  let C e := ⋃ i ∈ (Finset.univ : Finset (Fin 5)), E e i
  let B v := ⋃ e ∈ graphEdgesAt G v, C e
  let U v := (graphVertexBall G v 2).erase v
  let F v := ⋃ u ∈ U v, X v u
  let Bad v := A v ∪ B v ∪ F v
  let S v := graphAssignBall G L' v (tapeRadius D g rLoc)
  let p : ℝ := (10:ℝ)⁻¹^kParam D
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have sumBound {ι : Type} (I : Finset ι) (Y : ι → Set (∀ x,T x)) (a : ℝ)
      (hy : ∀ i ∈ I, (prodDist dist).probOf (Y i) ≤ a) :
      (prodDist dist).probOf (⋃ i ∈ I, Y i) ≤ I.card*a :=
    (probOf_biUnion_le _ _ _).trans (by simpa using Finset.sum_le_sum hy)
  have loc v : EventDependsOn (Bad v) (S v) :=
    eventDependsOn_union_same (eventDependsOn_union_same (eventDependsOn_biUnion_same _ _ (fun i _ => dv v i))
      (eventDependsOn_biUnion_same _ _ (fun e he => eventDependsOn_biUnion_same _ _
        (fun i _ => de v e (Finset.mem_filter.1 he).2 i))))
      (eventDependsOn_biUnion_same _ _ (fun u _ => dx v u))
  have prob v : (prodDist dist).probOf (Bad v) ≤ 20*(D:ℝ)^2*p := by
    have hA : (prodDist dist).probOf (A v) ≤ 3*p := by simpa [A] using sumBound Finset.univ (V v) p (fun i _ => pv v i)
    have hB : (prodDist dist).probOf (B v) ≤ (D:ℝ)*(5*p) := by
      apply (sumBound _ C (5*p) (fun e _ => by simpa [C] using sumBound Finset.univ (E e) p (fun i _ => pe e i))).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_graphEdgesAt_le G hd v) (by positivity)
    have hF : (prodDist dist).probOf (F v) ≤ ((D:ℝ)+1)^2*p := by
      apply (sumBound _ (X v) p (fun u _ => px v u)).trans
      have hc := (Finset.card_le_card (Finset.erase_subset v (graphVertexBall G v 2))).trans (card_graphVertexBall_le G hd v 2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp
    have hh : 3+(D:ℝ)*5+(D+1:ℝ)^2 ≤ 20*(D:ℝ)^2 := by
      have h' : (1:ℝ) ≤ D := by exact_mod_cast hD
      nlinarith [sq_nonneg ((D:ℝ)-1)]
    have h₁ := probOf_union_le (prodDist dist) (A v ∪ B v) (F v)
    have h₂ := probOf_union_le (prodDist dist) (A v) (B v)
    dsimp only [Bad]; nlinarith only [h₁,h₂,hA,hB,hF,mul_le_mul_of_nonneg_right hh hp]
  obtain ⟨_,ω,hw⟩ := prodDist_symmetric_lll_four_add_one dist Bad S loc prob
    (graphAssignBall_depDeg_le G L' hd _) law.lll
  refine ⟨ω,fun v i hi => hw v (Or.inl (Or.inl ?_)),fun e i hi => hw e.val.out.1 (Or.inl (Or.inr ?_)),
    fun v u hu hxu => hw v (Or.inr ?_)⟩
  · exact Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨Finset.mem_univ _,hi⟩⟩
  · exact Set.mem_iUnion.2 ⟨e,Set.mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,Sym2.out_fst_mem _⟩,
      Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨Finset.mem_univ _,hi⟩⟩⟩⟩
  · exact Set.mem_iUnion.2 ⟨u,Set.mem_iUnion.2 ⟨hu,hxu⟩⟩

private lemma noShort {w : Fin n} {M₀ : Finset (GraphAssign L')} (hg : Even g)
    (hm : (graphColorHost G L' g φ).IsConflictFree M₀) (p : G.Walk w w) (a b : Fin N) (hl : p.length < g) :
    ¬ IsOldBichromaticCycle G (graphColoringOf L' M₀) p a b := by
  intro hc
  obtain ⟨T,_,_,he,_⟩ := graphWalk_to_graphCycle G hc.1
  have hh := (graphCycle_bichromatic_even_alt G (graphColoringOf_proper G L' hm.1) T
    (fun i => hc.2 _ (he i))).2.1
  obtain ⟨j,hj⟩ := hh
  obtain ⟨q,hq⟩ := hg
  exact graphColoringOf_no_short_alt_cycle G L' hm p a b (by omega) hc

private lemma paletteSize {α : ℝ} (ha : 1 < α) (ha' : α ≤ 5/4) (D : ℕ) (hD : 16 ≤ D) :
    D+1 ≤ Nat.ceil (α*(D:ℝ)) ∧ ((Nat.ceil (α*(D:ℝ)):ℕ):ℝ) ≤ 2*D := by
  have hd : (0:ℝ)<D := by exact_mod_cast (by omega : 0 < D)
  have ha0 : 0 ≤ α := zero_le_one.trans ha.le
  have hαD : (D:ℝ) < α*D := lt_mul_of_one_lt_left hd ha
  have hlt := hαD.trans_le (Nat.le_ceil _)
  have hn : D < Nat.ceil (α*(D:ℝ)) := by exact_mod_cast hlt
  refine ⟨hn,?_⟩
  have hh := Nat.ceil_lt_add_one (mul_nonneg ha0 hd.le)
  have h16 : (16:ℝ) ≤ D := by exact_mod_cast hD
  linarith only [hh,h16,mul_le_mul_of_nonneg_right ha' hd.le]

end Packing

section Regimes

open Filter

set_option maxHeartbeats 800000 in
theorem erasure_totalColoring (m3 : MetaTheoremPkg) :
    ∀ E : ℝ, 0 < E →
      let E₀ : ℝ := min E (1 / 2)
      let α : ℝ := 1 + E₀ / 4
      let C₂ : ℝ := 128 * 2 * 3 ^ 4
      let δ : ℝ := (E₀ / (16 * C₂)) ^ 2
      ∃ D₀ : ℕ, 1 ≤ D₀ ∧
        ∀ (D : ℕ), D₀ ≤ D →
          let Q : ℕ := Nat.ceil (α * (D : ℝ))
          D + 1 ≤ Q ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (φ : Fin n → Fin Q),
            G.maxDegree ≤ D →
            (∀ u v : Fin n, G.Adj u v → φ u ≠ φ v) →
            ∃ Φ₁ : G.edgeSet → Option (Fin Q),
              IsProperPartialGraphColoring G Φ₁ ∧
              (∀ (e : G.edgeSet) (v : Fin n) (c : Fin Q),
                v ∈ (e : Sym2 (Fin n)) → Φ₁ e = some c → c ≠ φ v) ∧
              (∀ {w : Fin n} (p : G.Walk w w) (c₁ c₂ : Fin Q),
                p.length ≤ logCutoff D → ¬ IsOldBichromaticCycle G Φ₁ p c₁ c₂) ∧
              (∀ {w : Fin n} (p : G.Walk w w),
                p.length ≤ logCutoff D → ¬ IsOldRigidCycle G φ Φ₁ p) ∧
              (∀ v : Fin n, (graphBlankDeg G Φ₁ v : ℝ) ≤ δ * (D : ℝ)) ∧
              (∀ e : G.edgeSet, Φ₁ e = none →
                ((graphMixedSquareColors G Φ₁ e).card : ℝ) ≤ 4 * δ * (D : ℝ)) := by
  intro E hE E₀ α C₂ δ
  have hE₀ : 0 < E₀ := lt_min hE (by norm_num)
  have hα : 1 < α := by dsimp [α]; linarith
  have hα' : α ≤ 5/4 := by dsimp [α]; linarith only [show E₀ ≤ 1/2 from min_le_right _ _]
  have hδ : 0 < δ := by dsimp [δ,C₂]; positivity
  let ρ := (α⁻¹+1)/2
  have ha₀ : 0 < α := zero_lt_one.trans hα
  have hai := inv_lt_one_of_one_lt₀ hα
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have hρa : α⁻¹ ≤ ρ := by dsimp [ρ]; linarith
  obtain ⟨ξ,g,h,hξ,hξ',hh,_,hhg,h6,hs⟩ := chooseGraphScales hρ hρ' hδ hδ hδ
  have hge : Even g := by obtain ⟨i,hi⟩ := h6; exact ⟨3*i,by omega⟩
  obtain ⟨rLoc,hlaw⟩ := graphLaw_eventually m3 true g hα hρa hξ hξ'
  obtain ⟨Dhost,_,host⟩ := graphColorHost_total_satisfiesHypotheses g
  obtain ⟨D₀,h₀⟩ := Filter.eventually_atTop.1 ((hs.and hlaw).and (eventually_ge_atTop Dhost))
  refine ⟨max 1 D₀,le_max_left _ _,?_⟩
  intro D hD Q
  obtain ⟨⟨sc,model⟩,hdhost⟩ := h₀ D ((le_max_right _ _).trans hD)
  obtain ⟨hDQ,hQ⟩ := paletteSize hα hα' D sc.hD
  refine ⟨hDQ,?_⟩
  intro n G _ φ hd hφ
  let L' (e : G.edgeSet) := Finset.univ.filter (fun c : Fin Q => ∀ v ∈ e.val, c ≠ φ v)
  have hsize (e : G.edgeSet) : (L' e).card = Q-2 := graphTotal_list_card G hφ e
  have hcard (e : G.edgeSet) : (L' e).card ≤ Q := (hsize e).le.trans (Nat.sub_le _ _)
  have hlist (e : G.edgeSet) (c : Fin Q) (hc : c ∈ L' e) := (Finset.mem_filter.1 hc).2
  have hhost := host D Q hdhost (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) D]) G L' hd φ hφ (fun _ => rfl)
  obtain ⟨T,fi,dist,M,law⟩ := model sc.hD sc.vacancy G L' (some φ) rfl hd
    (fun e => ⟨(hsize e).ge,hcard e⟩) hhost
  let := fi
  let μ := prodDist dist
  let Φ (ω) := graphColoringOf L' (M ω)
  let L := logCutoff D
  let k := kParam D
  let Ψ (ω) := graphEraseCycles G φ (Φ ω) g L
  let p := (10:ℝ)⁻¹^k
  let I (v : Fin n) := {ω | (ξ+ξ/8+ξ)*D+2 < (graphBlankDeg G (Φ ω) v : ℝ)}
  let Z (v : Fin n) := {ω | δ/8*D < ((graphZPairs G g L (Φ ω) v).card : ℝ)}
  let R (v : Fin n) := {ω | 21*(k:ℝ) < ((graphRigidEdges G φ g L (Φ ω) v).card : ℝ)}
  let S (e : G.edgeSet) := {ω | (δ/64)*D < ((graphMixedSquareColors G (Ψ ω) e).card : ℝ)}
  let V (v : Fin n) := ![I v,Z v,R v]
  let A (e : G.edgeSet) : Fin 5 → Set (∀ x,T x) := ![S e,∅,∅,∅,∅]
  have h16 := sc.hD
  have hL : 16 ≤ L := logCutoff_ge_16 (by omega)
  have hk : 1 ≤ k := kParam_pos (by omega)
  have hη : 0 ≤ 3*ξ := by positivity
  have emptyDep (v : Fin n) : EventDependsOn (∅ : Set (∀ x,T x)) (graphAssignBall G L' v (tapeRadius D g rLoc)) :=
    fun _ _ _ => Iff.rfl
  have emptyProb : μ.probOf ∅ ≤ p := by rw [μ.probOf_empty]; dsimp [p]; positivity
  have cap : k*L ≤ MParam D := by
    have h := supportCap (D := D) (j := 0) (Nat.zero_le _)
    simpa only [Nat.add_zero] using (Nat.le_add_right _ _).trans h
  obtain ⟨ω,hv,he,_⟩ := packedTape law (by omega) hd V A (fun _ _ => ∅) (by
    intro v i
    fin_cases i
    · apply localColorTest law v (fun Φ => (ξ+ξ/8+ξ)*D+2 < (graphBlankDeg G Φ v:ℝ))
      intro F H eq; rw [blankAt_congr eq]
    · apply localColorTest law v (fun Φ => δ/8*D < ((graphZPairs G g L Φ v).card:ℝ))
      intro F H eq; rw [graphZPairs_congr G (L := L) (fun e he => eq e (graphEdgeBall_mono G v (by dsimp [inside,L]; omega) he))]
    · apply localColorTest law v (fun Φ => 21*(k:ℝ) < ((graphRigidEdges G φ g L Φ v).card:ℝ))
      intro F H eq; rw [graphRigidEdges_congr G φ (L := L) (fun e he => eq e (graphEdgeBall_mono G v (by dsimp [inside,L]; omega) he))])
    (by
      intro v e hve i
      fin_cases i <;> try exact emptyDep _
      apply localColorTest law v (fun F => δ/64*D < ((graphMixedSquareColors G (graphEraseCycles G φ F g L) e).card:ℝ))
      intro F H eq
      rw [graphMixedSquareColors_congr G hve (erasedNear eq (b := L) (by dsimp [inside,L]; omega)
        (fun V => graphEraseCycles G φ V g L) (fun _ _ hz hcol => graphEraseCycles_congr G φ hz hcol))])
    (fun v _ => emptyDep v) (by
      intro v i
      fin_cases i
      · exact law.init v
      · exact graphZPairs_tail_le (G := G) (L' := L') μ M (by omega) (by omega) sc.hgL hk hd hcard hQ hρ hρ'
          (by positivity) law.cf (fun F hs => rawJoint law F (hs.trans cap)) sc.zratio sc.zbound v
      · exact graphRigidEdges_tail_le G L' μ M φ (by omega) (by omega) hk hd hφ hlist
          (fun ω => (law.cf ω).1) hρ hρ' (fun F hs => rawJoint law F (hs.trans cap)) sc.rigid v)
    (by
      intro e i
      fin_cases i <;> try exact emptyProb
      exact graphMixedSquareColors_cycles_tail_le L' μ M φ (by omega) hd (by omega) hL hcard hQ hρ hρ'
        hη (by positivity) hφ hlist (fun ω => (law.cf ω).1)
        (fun F U hs => edgeJoint law F U (hs.trans (supportCap (by omega : 2 ≤ L)))) sc.square e)
    (fun _ _ => emptyProb)
  have hp := graphColoringOf_proper G L' (law.cf ω).1
  have hc : GraphCompatible G φ (Φ ω) := fun e v c hve hcol => hlist e c (graphColoringOf_mem L' hcol).choose v hve
  refine ⟨Ψ ω,graphEraseCycles_proper G hp,graphEraseCycles_compat_φ G hc,
    fun p a b => graphEraseCycles_no_alt_cycle_le G hp (fun q c d => noShort hge (law.cf ω) q c d) p a b,
    fun p => graphEraseCycles_no_rigid_cycle_le G hφ hp hc
      (graphColoringOf_no_short_rigid_cycle G L' (law.cf ω) hφ hlist) p,?_,?_⟩
  · intro v
    have hI : (graphBlankDeg G (Φ ω) v:ℝ) ≤ (ξ+ξ/8+ξ)*D+2 := not_lt.1 (hv v 0)
    have hZ : ((graphZPairs G g L (Φ ω) v).card:ℝ) ≤ δ/8*D := not_lt.1 (hv v 1)
    have hR : ((graphRigidEdges G φ g L (Φ ω) v).card:ℝ) ≤ 21*k := not_lt.1 (hv v 2)
    have hdg : (graphBlankDeg G (Ψ ω) v:ℝ) ≤ (graphBlankDeg G (Φ ω) v:ℝ) +
        2*((graphZPairs G g L (Φ ω) v).card:ℝ)+((graphRigidEdges G φ g L (Φ ω) v).card:ℝ) := by
      exact_mod_cast graphEraseCycles_blankDeg_le G hp v
    have hsc := sc.degree
    change _ ≤ δ*D
    dsimp [k] at hR
    linarith only [hI,hZ,hR,hdg,hsc,sq_nonneg (kParam D:ℝ)]
  · intro e _
    have hs' : ((graphMixedSquareColors G (Ψ ω) e).card:ℝ) ≤ δ/64*D := not_lt.1 (he e 0)
    linarith only [hs',mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) D)]

set_option maxHeartbeats 800000 in
theorem erasure_graphList (m3 : MetaTheoremPkg) :
    ∀ E : ℝ, 0 < E →
      ∃ (α σ C_X r₀ b₀ : ℝ) (g_E D₀ : ℕ),
        1 < α ∧ 0 < σ ∧ σ < 1 ∧ 0 < C_X ∧
        r₀ = σ ^ 2 / (100000 * (1 + C_X)) ∧
        b₀ = σ ^ 2 / 256 ∧
        4 ≤ g_E ∧ 1 ≤ D₀ ∧
        ∀ (D : ℕ), D₀ ≤ D →
          Nat.ceil (α * (D : ℝ)) ≤ Nat.floor ((1 + E) * (D : ℝ)) ∧
          ∀ (n N : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (L : G.edgeSet → Finset (Fin N)),
            G.maxDegree ≤ D →
            (∀ e : G.edgeSet, Nat.ceil (α * (D : ℝ)) ≤ (L e).card) →
            ∃ (Φ₁ : G.edgeSet → Option (Fin N)) (M : G.edgeSet → Finset (Fin N)),
              let q : ℕ := Nat.ceil (σ * (D : ℝ))
              (∀ e c, Φ₁ e = some c → c ∈ L e) ∧
              IsProperPartialGraphColoring G Φ₁ ∧
              (∀ e : G.edgeSet, Φ₁ e = none →
                M e ⊆ L e ∧ (M e).card = q ∧
                (∀ c ∈ M e, IsColorMissingAtEnds G Φ₁ e c ∧ ¬ ClosesOneBlankCycle G Φ₁ e c)) ∧
              (∀ {w : Fin n} (p : G.Walk w w) (c₁ c₂ : Fin N), ¬ IsOldBichromaticCycle G Φ₁ p c₁ c₂) ∧
              (∀ {x y : Fin n} (p : G.Walk x y) (c₁ c₂ : Fin N),
                IsOldAltPath G Φ₁ p c₁ c₂ → p.length < logCutoff D) ∧
              (∀ v : Fin n, (graphBlankDeg G Φ₁ v : ℝ) ≤ r₀ * (D : ℝ)) ∧
              (∀ e : G.edgeSet, Φ₁ e = none →
                ((graphMixedSquareColors G Φ₁ e).card : ℝ) ≤ σ * (D : ℝ) / 64) ∧
              (∀ x y : Fin n, x ≠ y → (∃ u : Fin n, G.Adj u x ∧ G.Adj u y) →
                ((graphAltPathColorPairs G Φ₁ x y 2).card : ℝ) ≤ C_X * (D : ℝ)) ∧
              (∀ e : G.edgeSet, Φ₁ e = none →
                ((graphDisjointTwoBlankPairs G Φ₁ e).card : ℝ) ≤ 2 * b₀ * (D : ℝ) ^ 2) := by
  intro E hE
  let α := 1+min (E/2) (1/4)
  have ha : 1 < α := by dsimp [α]; linarith only [lt_min (half_pos hE) (by norm_num : (0:ℝ)<1/4)]
  have ha' : α ≤ 5/4 := by dsimp [α]; linarith only [min_le_right (E/2) (1/4)]
  have ha0 := zero_lt_one.trans ha
  let σ := safeFraction α
  have hσ := safeFraction_pos ha
  have hσ' : σ < 1 := (min_le_right _ _).trans_lt (by norm_num : (1/2:ℝ)<1)
  let ρ := (α⁻¹+1)/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hi := inv_lt_one_of_one_lt₀ ha
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have hρa : α⁻¹ ≤ ρ := by dsimp [ρ]; linarith
  let C := 100/(1-ρ)
  let r := σ^2/(100000*(1+C))
  let b := σ^2/256
  have hC : 0 < C := div_pos (by norm_num) (sub_pos.2 hρ')
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨ξ,g,h,hξ,hξ',hh,_,hhg,h6,hs⟩ := chooseGraphScales hρ hρ' hr hσ hb
  have hge : Even g := by obtain ⟨i,hi'⟩ := h6; exact ⟨3*i,by omega⟩
  obtain ⟨rLoc,hlaw⟩ := graphLaw_eventually m3 false g ha hρa hξ hξ'
  obtain ⟨Dhost,_,host⟩ := graphColorHost_list_satisfiesHypotheses g
  have hround := slowBound (half_pos hE) (slowConst 2)
  obtain ⟨D₀,h₀⟩ := Filter.eventually_atTop.1 (((hs.and hlaw).and (eventually_ge_atTop Dhost)).and hround)
  refine ⟨α,σ,C,r,b,g,max 1 D₀,ha,hσ,hσ',hC,rfl,rfl,by omega,le_max_left _ _,?_⟩
  intro D hD
  obtain ⟨⟨⟨sc,model⟩,hdhost⟩,hslack⟩ := h₀ D ((le_max_right _ _).trans hD)
  have h16 := sc.hD
  let Q := Nat.ceil (α*(D:ℝ))
  obtain ⟨hDQ,hQ⟩ := paletteSize ha ha' D h16
  refine ⟨Nat.le_floor ?_,?_⟩
  · have hu : α ≤ 1+E/2 := add_le_add le_rfl (min_le_left _ _)
    have hc := Nat.ceil_lt_add_one (mul_nonneg ha0.le (Nat.cast_nonneg (α := ℝ) D))
    linarith only [hc,hslack,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) D)]
  intro n N G _ lists hd hsz
  have trim (e : G.edgeSet) : ∃ s ⊆ lists e, s.card = Q := Finset.exists_subset_card_eq (hsz e)
  let L' (e : G.edgeSet) := (trim e).choose
  have sub (e) : L' e ⊆ lists e := (trim e).choose_spec.1
  have size (e) : (L' e).card = Q := (trim e).choose_spec.2
  have hcard (e) := (size e).le
  have hhost := host D Q hdhost (by omega) hQ G L' hd size
  obtain ⟨T,fi,dist,M,law⟩ := model sc.hD sc.vacancy G L' none rfl hd
    (fun e => ⟨by rw [size]; omega,hcard e⟩) hhost
  let := fi
  let μ := prodDist dist
  let Φ (ω) := graphColoringOf L' (M ω)
  let L := logCutoff D
  let k := kParam D
  let Ψ (ω) := graphEraseFull G (Φ ω) g L
  let I (v : Fin n) := {ω | (ξ+ξ/8+ξ)*D+2 < (graphBlankDeg G (Φ ω) v:ℝ)}
  let Z (v : Fin n) := {ω | r/8*D < ((graphZPairs G g L (Φ ω) v).card:ℝ)}
  let P (v : Fin n) := {ω | 201*(k:ℝ)^2 < ((graphPathPairs G (L/2) (Φ ω) v).card:ℝ)}
  let A₀ (e : G.edgeSet) := {ω | ((graphRawSafeColors G L' g (M ω) e).card:ℝ) < 4*σ*Q}
  let A₁ (e : G.edgeSet) := {ω | σ/2*D < ((graphAltPathColorPairsCap G (Φ ω) e.val.out.1 e.val.out.2 (g-1) L).card:ℝ)}
  let S (e : G.edgeSet) := {ω | σ/64*D < ((graphMixedSquareColors G (Ψ ω) e).card:ℝ)}
  let B (e : G.edgeSet) (lo hi : ℕ) := {ω | b*(D:ℝ)^2 < ((graphDisjointTwoBlankRange G (Ψ ω) e lo hi).card:ℝ)}
  let X (v u : Fin n) := {ω | C*D < ((graphAltPathColorPairsCap G (Φ ω) v u 2 L).card:ℝ)}
  let V (v : Fin n) := ![I v,Z v,P v]
  let A (e : G.edgeSet) := ![A₀ e,A₁ e,S e,B e 6 (h-1),B e h (2*L)]
  have hL : 16 ≤ L := logCutoff_ge_16 (by omega)
  have hk : 1 ≤ k := kParam_pos (by omega)
  have hgL : g ≤ L := sc.hgL
  have hη : 0 ≤ 3*ξ := by positivity
  have cap : k*(2*L)+k ≤ MParam D := by simpa only [two_mul] using supportCap (D := D) (j := L) le_rfl
  have cap₁ : k*L ≤ MParam D := by
    have := Nat.mul_le_mul_left k (show L ≤ 2*L by omega); omega
  have cap₂ := supportCap (D := D) (j := h) (hhg.trans hgL)
  let supp (v : Fin n) := graphAssignBall G L' v (tapeRadius D g rLoc)
  have erased (v : Fin n) {F H : G.edgeSet → Option (Fin N)}
      (eq : ∀ e ∈ graphEdgeBall G v (inside D), F e = H e) {a : ℕ} (ha' : a ≤ 2*L+1) :
      ∀ f ∈ graphEdgeBall G v a, graphEraseFull G F g L f = graphEraseFull G H g L f :=
    erasedNear (a := a) eq (b := 2*L+1) (by dsimp [inside,L] at ha' ⊢; omega) (fun Φ => graphEraseFull G Φ g L) (fun _ _ hz hcol => graphEraseFull_congr G hz hcol)
  have bdep (v : Fin n) (e : G.edgeSet) (hv : v ∈ e.val) (lo hi : ℕ) (hlim : hi ≤ 2*L) :
      EventDependsOn (B e lo hi) (supp v) := by
    apply localColorTest law v (fun F => b*(D:ℝ)^2 < ((graphDisjointTwoBlankRange G (graphEraseFull G F g L) e lo hi).card:ℝ))
    intro F H eq
    rw [graphDisjointTwoBlankRange_congr G (hi := hi) hv (erased v eq (by omega))]
  have altBound (x y : Fin n) (m : ℕ) (hm : 2 ≤ m) (hm' : m < L) (w : ℝ) (hw : 0 < w)
      (bound : 10*(4*(k:ℝ)^2+(4*D*(ρ^m/(1-ρ))+(2+2*((k*L:ℕ):ℝ))^2*(16*k/(1-ρ)))) ≤ w*D) :=
    graphAltPathColorPairsCap_tail_le (G := G) (L' := L') μ M (by omega : 1 ≤ D) hm hm' hd hcard hQ hρ hρ' hw
      (fun ω => (law.cf ω).1) (fun F hf => rawJoint law F (hf.trans cap₁)) bound x y
  obtain ⟨ω,hv,he,hx⟩ := packedTape law (by omega) hd V A X (by
    intro v i; fin_cases i
    · apply localColorTest law v (fun F => (ξ+ξ/8+ξ)*D+2 < (graphBlankDeg G F v:ℝ))
      intro F H eq; rw [blankAt_congr eq]
    · apply localColorTest law v (fun F => r/8*D < ((graphZPairs G g L F v).card:ℝ))
      intro F H eq; rw [graphZPairs_congr G (fun e he => eq e (graphEdgeBall_mono G v (by dsimp [inside,L]; omega) he))]
    · apply localColorTest law v (fun F => 201*(k:ℝ)^2 < ((graphPathPairs G (L/2) F v).card:ℝ))
      intro F H eq; rw [graphPathPairs_congr G (L := L/2) (fun e he => eq e (graphEdgeBall_mono G v (by dsimp [inside,L]; omega) he))])
    (by
      intro v e hv i; fin_cases i
      · intro ω ω' eq
        have hs := graphSafeChoices_congr G L' (by omega : 1 ≤ g) (law.cf ω) (law.cf ω') hv (fun x hx' =>
          law.dep x ω ω' (fun y hy => eq y (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            graphColorHost_assignBall_sub_edgeBall G L' (graphEdgeBall_mono G v (show g ≤ inside D by dsimp [inside]; omega) hx') hy⟩)))
        change ((graphRawSafeColors G L' g (M ω) e).card:ℝ) < _ ↔ ((graphRawSafeColors G L' g (M ω') e).card:ℝ) < _
        rw [graphRawSafeColors_card,graphRawSafeColors_card,hs]
      · apply localColorTest law v (fun F => σ/2*D < ((graphAltPathColorPairsCap G F e.val.out.1 e.val.out.2 (g-1) L).card:ℝ))
        intro F H eq
        have hu := graphVertexBall_step_edge G (self_mem_graphVertexBall G v 0) hv (Sym2.out_fst_mem _)
        rw [graphAltPathColorPairsCap_congr G (L := L)
          (fun f hf => eq f (graphEdgeBall_mono G v (by dsimp [inside,L]; omega) (edgeBallShift hu hf)))]
      · apply localColorTest law v (fun F => σ/64*D < ((graphMixedSquareColors G (graphEraseFull G F g L) e).card:ℝ))
        intro F H eq
        rw [graphMixedSquareColors_congr G hv (erased v eq (by omega : 2 ≤ 2*L+1))]
      · exact bdep v e hv 6 (h-1) (by omega)
      · exact bdep v e hv h (2*L) le_rfl)
    (by
      intro v u
      apply localColorTest law v (fun F => C*D < ((graphAltPathColorPairsCap G F v u 2 L).card:ℝ))
      intro F H eq
      rw [graphAltPathColorPairsCap_congr G (L := L) (fun f hf => eq f (graphEdgeBall_mono G v (by dsimp [inside,L]; omega) hf))])
    (by
      intro v i; fin_cases i
      · exact law.init v
      · exact graphZPairs_tail_le (G := G) (L' := L') μ M (by omega) (by omega) hgL hk hd hcard hQ hρ hρ'
          (by positivity) law.cf (fun F hs' => rawJoint law F (hs'.trans cap₁)) sc.zratio sc.zbound v
      · exact graphPathPairs_tail_le (G := G) (L' := L') μ M (by omega) (by omega) logCutoff_half_even hk hd hcard hQ hρ hρ'
          law.cf (fun F hs' => rawJoint law F ((hs'.trans (Nat.mul_le_mul_left k (Nat.div_le_self L 2))).trans cap₁))
          sc.pratio sc.pbound v)
    (by
      intro e i; fin_cases i
      · exact law.safe rfl e
      · exact altBound _ _ _ (by omega) (by omega) _ (by positivity) sc.menu
      · exact graphMixedSquareColors_full_tail_le L' μ M (by omega) hd (by omega) hL hcard hQ hρ hρ'
          hη (by positivity) (fun ω => (law.cf ω).1)
          (fun F U hs' => edgeJoint law F U (hs'.trans (supportCap (by omega : 2 ≤ L)))) sc.square e
      · exact graphDisjointTwoBlankRange_short_tail_le L' μ M (by omega) hd (by omega) hL hcard hQ hρ hρ'
          hη hb (fun ω => (law.cf ω).1) (fun F U hsize => edgeJoint law F U (hsize.trans cap₂)) (by simpa only [deletionBudget,Nat.cast_mul] using sc.short) e
      · exact graphDisjointTwoBlankRange_long_tail_le G L' μ M (by omega) hh hd hcard hQ hρ hb
          (fun ω => (law.cf ω).1) (fun F hs' => rawJoint law F (hs'.trans ((Nat.le_add_right _ _).trans cap))) sc.long e)
    (fun v u => altBound v u 2 le_rfl (by omega) C hC sc.pairs)
  have proper := graphColoringOf_proper G L' (law.cf ω).1
  have menu (e : G.edgeSet) := graphBlankMenu_exists G L' (q := Nat.ceil (σ*(D:ℝ))) hge (by omega : 1 ≤ L)
    (law.cf ω).1 e (by
      have hraw : 4*σ*Q ≤ ((graphRawSafeColors G L' g (M ω) e).card:ℝ) := not_lt.1 (he e 0)
      have hcap : ((graphAltPathColorPairsCap G (Φ ω) e.val.out.1 e.val.out.2 (g-1) L).card:ℝ) ≤ σ/2*D :=
        not_lt.1 (he e 1)
      have hρD : σ*(D:ℝ) ≤ σ*Q := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : D ≤ Q)) hσ.le
      have hNat : Nat.ceil (σ*(D:ℝ)) ≤ (graphRawSafeColors G L' g (M ω) e).card -
          2*(graphAltPathColorPairsCap G (Φ ω) e.val.out.1 e.val.out.2 (g-1) L).card := by
        apply Nat.ceil_le.2
        by_cases hle : 2*(graphAltPathColorPairsCap G (Φ ω) e.val.out.1 e.val.out.2 (g-1) L).card ≤
            (graphRawSafeColors G L' g (M ω) e).card
        · rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat]
          linarith only [hraw,hcap,hρD,mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) D)]
        · have hr' : ((graphRawSafeColors G L' g (M ω) e).card:ℝ) <
              2*((graphAltPathColorPairsCap G (Φ ω) e.val.out.1 e.val.out.2 (g-1) L).card:ℝ) := by
              exact_mod_cast lt_of_not_ge hle
          linarith only [hr',hraw,hcap,hρD,mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) D)]
      exact hNat)
  refine ⟨Ψ ω,fun e => (menu e).choose,fun e c hc => sub e (graphColoringOf_mem L' (graphEraseFull_eq_some_imp G hc)).choose,
    graphEraseFull_proper G proper,fun e _ => ⟨(menu e).choose_spec.1.trans (sub e),(menu e).choose_spec.2⟩,
    fun q a d => graphEraseFull_no_cycle G (by omega) proper (fun w c f => noShort hge (law.cf ω) w c f) q a d,
    fun q a d => graphEraseFull_altPath_lt G (by omega) proper q a d,?_,?_,?_,?_⟩
  · intro v
    have hI : (graphBlankDeg G (Φ ω) v:ℝ) ≤ (ξ+ξ/8+ξ)*D+2 := not_lt.1 (hv v 0)
    have hZ : ((graphZPairs G g L (Φ ω) v).card:ℝ) ≤ r/8*D := not_lt.1 (hv v 1)
    have hP : ((graphPathPairs G (L/2) (Φ ω) v).card:ℝ) ≤ 201*(k:ℝ)^2 := not_lt.1 (hv v 2)
    have hdg : (graphBlankDeg G (Ψ ω) v:ℝ) ≤ (graphBlankDeg G (Φ ω) v:ℝ)+
        2*((graphZPairs G g L (Φ ω) v).card:ℝ)+2*((graphPathPairs G (L/2) (Φ ω) v).card:ℝ) := by
      exact_mod_cast graphEraseFull_blankDeg_le G proper v
    dsimp [k] at hP
    linarith only [hI,hZ,hP,hdg,sc.degree,Nat.cast_nonneg (α := ℝ) (kParam D)]
  · intro e _
    have h : ((graphMixedSquareColors G (Ψ ω) e).card:ℝ) ≤ σ/64*D := not_lt.1 (he e 2)
    linarith only [h]
  · intro x y hne hvia
    obtain ⟨u,hu,hy⟩ := hvia
    have hball := graphVertexBall_step G (graphVertexBall_step G (self_mem_graphVertexBall G x 0) hu.symm) hy
    have hcap : ((graphAltPathColorPairsCap G (Φ ω) x y 2 L).card:ℝ) ≤ C*D :=
      not_lt.1 (hx x y (Finset.mem_erase.2 ⟨hne.symm,hball⟩))
    exact le_trans (by exact_mod_cast Finset.card_le_card (graphAltPathColorPairs_sub_cap G (g := g)
      (by omega : 1 ≤ L) proper x y 2)) hcap
  · intro e _
    have h₁ : ((graphDisjointTwoBlankRange G (Ψ ω) e 6 (h-1)).card:ℝ) ≤ b*(D:ℝ)^2 := not_lt.1 (he e 3)
    have h₂ : ((graphDisjointTwoBlankRange G (Ψ ω) e h (2*L)).card:ℝ) ≤ b*(D:ℝ)^2 := not_lt.1 (he e 4)
    have hs' := (Finset.card_le_card (graphDisjointTwoBlankPairs_split G (g := g) (by omega : 1 ≤ L) proper e h)).trans
      (Finset.card_union_le _ _)
    have hcast : ((graphDisjointTwoBlankPairs G (Ψ ω) e).card:ℝ) ≤
        ((graphDisjointTwoBlankRange G (Ψ ω) e 6 (h-1)).card:ℝ)+
          ((graphDisjointTwoBlankRange G (Ψ ω) e h (2*L)).card:ℝ) := by exact_mod_cast hs'
    linarith

end Regimes

end

end CFJM.Erasure
