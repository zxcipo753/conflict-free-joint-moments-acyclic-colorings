import CFJM.Erasure.GraphHost
import CFJM.ColoringApps.ListTrace

/-! # Simultaneous erasure in simple graph colorings -/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts

noncomputable section

variable {n N : ℕ} (G : SimpleGraph (Fin n))

/-- All displayed edges have the two indicated colors and adjacent displayed edges differ. -/
def GraphPairOn {k : ℕ} (Φ : G.edgeSet → Option (Fin N)) (es : Fin k → G.edgeSet)
    (a b : Fin N) : Prop :=
  (∀ i, Φ (es i) = some a ∨ Φ (es i) = some b) ∧
  ∀ i j, es i ≠ es j → (∃ v : Fin n, v ∈ (es i : Sym2 (Fin n)) ∧ v ∈ (es j : Sym2 (Fin n))) →
    Φ (es i) ≠ Φ (es j)

private lemma graphPairOn_of_proper {Φ : G.edgeSet → Option (Fin N)} {k : ℕ}
    (hp : IsProperPartialGraphColoring G Φ) {es : Fin k → G.edgeSet} {a b : Fin N}
    (h : ∀ i, Φ (es i) = some a ∨ Φ (es i) = some b) : GraphPairOn G Φ es a b := by
  refine ⟨h,?_⟩
  intro i j hij hv he
  rcases h i with hi | hi <;> exact hp _ _ hij hv _ hi (he.symm.trans hi)

private lemma graphPairOn_congr {k : ℕ} {Φ Ψ : G.edgeSet → Option (Fin N)}
    {es : Fin k → G.edgeSet} {a b : Fin N} (he : ∀ i, Φ (es i) = Ψ (es i)) :
    GraphPairOn G Φ es a b ↔ GraphPairOn G Ψ es a b := by simp only [GraphPairOn, he]

private lemma graphPairOn_reindex {k l : ℕ} {Φ : G.edgeSet → Option (Fin N)}
    {es : Fin k → G.edgeSet} {fs : Fin l → G.edgeSet} {a b : Fin N} (h : GraphPairOn G Φ es a b)
    (hf : ∀ j, ∃ i, fs j = es i) : GraphPairOn G Φ fs a b := by
  constructor
  · intro j; obtain ⟨i,hi⟩ := hf j; rw [hi]; exact h.1 i
  · intro i j; obtain ⟨r,hr⟩ := hf i; obtain ⟨s,hs⟩ := hf j
    rw [hr,hs]; exact h.2 r s

def GraphOnAltCycle (Φ : G.edgeSet → Option (Fin N)) (g L : ℕ) (e : G.edgeSet) : Prop :=
  ∃ j, g ≤ j ∧ j ≤ L ∧ Even j ∧ ∃ (T : GraphCycle G j) (a b : Fin N),
    a < b ∧ GraphPairOn G Φ T.es a b ∧ ∃ i, T.es i = e

def GraphOnRigidCycle (φ : Fin n → Fin N) (Φ : G.edgeSet → Option (Fin N)) (g L : ℕ)
    (e : G.edgeSet) : Prop :=
  ∃ j, g ≤ j ∧ j ≤ L ∧ 3 ∣ j ∧ ∃ T : GraphCycle G j, IsRigidGraphCycle G φ Φ T ∧ ∃ i, T.es i = e

def GraphOnAltPath (Φ : G.edgeSet → Option (Fin N)) (L : ℕ) (e : G.edgeSet) : Prop :=
  ∃ (P : GraphPath G L) (a b : Fin N), a < b ∧ GraphPairOn G Φ P.es a b ∧ ∃ i, P.es i = e

def graphEraseCycles (φ : Fin n → Fin N) (Φ : G.edgeSet → Option (Fin N)) (g L : ℕ)
    (e : G.edgeSet) : Option (Fin N) :=
  if GraphOnAltCycle G Φ g L e ∨ GraphOnRigidCycle G φ Φ g L e then none else Φ e

def graphEraseFull (Φ : G.edgeSet → Option (Fin N)) (g L : ℕ) (e : G.edgeSet) : Option (Fin N) :=
  if GraphOnAltCycle G Φ g L e ∨ GraphOnAltPath G Φ L e then none else Φ e

def graphZPairs (g L : ℕ) (Φ : G.edgeSet → Option (Fin N)) (v : Fin n) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ∃ j, g ≤ j ∧ j ≤ L ∧ Even j ∧
    ∃ T : GraphCycle G j, GraphPairOn G Φ T.es p.1 p.2 ∧ ∃ i, v ∈ (T.es i : Sym2 (Fin n))

def graphPathPairs (len : ℕ) (Φ : G.edgeSet → Option (Fin N)) (v : Fin n) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧
    ∃ P : GraphPath G len, P.vs 0 = v ∧ GraphPairOn G Φ P.es p.1 p.2

lemma graphEraseCycles_eq_some_imp {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)}
    {g L e c} (h : graphEraseCycles G φ Φ g L e = some c) : Φ e = some c := by
  unfold graphEraseCycles at h; split at h <;> simp_all

lemma graphEraseFull_eq_some_imp {Φ : G.edgeSet → Option (Fin N)}
    {g L e c} (h : graphEraseFull G Φ g L e = some c) : Φ e = some c := by
  unfold graphEraseFull at h; split at h <;> simp_all

lemma graphEraseCycles_proper {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hp : IsProperPartialGraphColoring G Φ) :
    IsProperPartialGraphColoring G (graphEraseCycles G φ Φ g L) :=
  fun e f h₁ h₂ c he hf => hp e f h₁ h₂ c (graphEraseCycles_eq_some_imp G he)
    (graphEraseCycles_eq_some_imp G hf)

lemma graphEraseFull_proper {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hp : IsProperPartialGraphColoring G Φ) : IsProperPartialGraphColoring G (graphEraseFull G Φ g L) :=
  fun e f h₁ h₂ c he hf => hp e f h₁ h₂ c (graphEraseFull_eq_some_imp G he)
    (graphEraseFull_eq_some_imp G hf)

lemma graphEraseCycles_compat_φ {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hc : GraphCompatible G φ Φ) : GraphCompatible G φ (graphEraseCycles G φ Φ g L) :=
  fun e v c hv he => hc e v c hv (graphEraseCycles_eq_some_imp G he)

private lemma sorted_pair {k : ℕ} {es : Fin k → G.edgeSet} {a b : Fin N}
    {Φ : G.edgeSet → Option (Fin N)} (hp : IsProperPartialGraphColoring G Φ)
    (hne : a ≠ b) (h : ∀ i, Φ (es i) = some a ∨ Φ (es i) = some b) :
    ∃ c d, c < d ∧ GraphPairOn G Φ es c d := by
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact ⟨a,b,hh,graphPairOn_of_proper G hp h⟩
  · exact ⟨b,a,hh,graphPairOn_of_proper G hp (fun i => (h i).symm)⟩

private lemma surviving_cycle {Φ Ψ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hp : IsProperPartialGraphColoring G Φ) (keep : ∀ e c, Ψ e = some c → Φ e = some c)
    {v : Fin n} {p : G.Walk v v} {a b : Fin N} (h : IsOldBichromaticCycle G Ψ p a b)
    (hg : g ≤ p.length) (hl : p.length ≤ L) :
    ∃ e, GraphOnAltCycle G Φ g L e ∧ (Ψ e = some a ∨ Ψ e = some b) := by
  obtain ⟨T,_,_,he,_⟩ := graphWalk_to_graphCycle G h.1
  have hc i := (h.2 _ (he i)).imp (keep _ _) (keep _ _)
  obtain ⟨_,hev,c,d,hcd,_,ha⟩ := graphCycle_bichromatic_even_alt G hp T hc
  obtain ⟨x,y,hxy,hp'⟩ := sorted_pair G hp hcd (es := T.es)
    (fun i => by rw [ha]; split <;> simp)
  let i := T.idx 0
  exact ⟨T.es i,⟨_,hg,hl,hev,T,x,y,hxy,hp',i,rfl⟩,h.2 _ (he i)⟩

lemma graphEraseCycles_no_alt_cycle_le {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)}
    {g L : ℕ} (hp : IsProperPartialGraphColoring G Φ)
    (hs : ∀ {v} (p : G.Walk v v) a b, p.length < g → ¬ IsOldBichromaticCycle G Φ p a b)
    {v : Fin n} (p : G.Walk v v) (a b : Fin N) (hl : p.length ≤ L) :
    ¬ IsOldBichromaticCycle G (graphEraseCycles G φ Φ g L) p a b := by
  intro h
  have keep (e : G.edgeSet) (c : Fin N) := graphEraseCycles_eq_some_imp G (φ := φ) (Φ := Φ) (g := g) (L := L) (e := e) (c := c)
  by_cases hg : g ≤ p.length
  · obtain ⟨e,he,hc⟩ := surviving_cycle G hp keep h hg hl
    simp [graphEraseCycles,he] at hc
  · exact hs p a b (by omega) ⟨h.1,fun e he => (h.2 e he).imp (keep e a) (keep e b)⟩

lemma graphEraseCycles_no_rigid_cycle_le {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)}
    {g L : ℕ} (hφ : ∀ u v, G.Adj u v → φ u ≠ φ v) (hp : IsProperPartialGraphColoring G Φ)
    (hc : GraphCompatible G φ Φ)
    (hs : ∀ {v} (p : G.Walk v v), p.length < g → ¬ IsOldRigidCycle G φ Φ p)
    {v : Fin n} (p : G.Walk v v) (hl : p.length ≤ L) :
    ¬ IsOldRigidCycle G φ (graphEraseCycles G φ Φ g L) p := by
  rintro ⟨hcy,hall,a,b,c,hv,he⟩
  have agree (e : G.edgeSet) (h : (e : Sym2 (Fin n)) ∈ p.edges) :
      graphEraseCycles G φ Φ g L e = Φ e := by
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.1 (hall e h)
    exact hd.trans (graphEraseCycles_eq_some_imp G hd).symm
  have old : IsOldRigidCycle G φ Φ p := ⟨hcy,fun e h => agree e h ▸ hall e h,
    a,b,c,hv,fun e h => agree e h ▸ he e h⟩
  by_cases hg : g ≤ p.length
  · obtain ⟨T,ht,cover⟩ := isOldRigidCycle_to_graphCycle old
    have hd := (rigidGraphCycle_structure hφ hp hc T ht).1
    let e : G.edgeSet := ⟨s(p.getVert 0,p.getVert 1),p.adj_getVert_succ (by have := hcy.three_le_length; omega)⟩
    have hm : e.val ∈ p.edges :=
      p.mk_mem_edges_iff_exists.2 ⟨0,by have := hcy.three_le_length; omega,rfl⟩
    have hw : GraphOnRigidCycle G φ Φ g L e := ⟨_,hg,hl,hd,T,ht,cover e hm⟩
    have h := hall e hm
    simp [graphEraseCycles,hw] at h
  · exact hs p (by omega) old

/-- Consecutive subpath beginning at vertex index `s`. -/
def GraphPath.segment {k : ℕ} (P : GraphPath G k) (s d : ℕ) (h : s+d ≤ k) : GraphPath G d where
  vs i := P.vs ⟨s+i.val,by omega⟩
  es i := P.es ⟨s+i.val,by omega⟩
  vs_inj := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (P.vs_inj he)))
  edge_eq i := P.edge_eq ⟨s+i.val,by omega⟩

def GraphCycle.prefix {k : ℕ} (T : GraphCycle G k) (d : ℕ) (hd : d < k) : GraphPath G d where
  vs i := T.vs ⟨i.val,by omega⟩
  es i := T.es ⟨i.val,by omega⟩
  vs_inj := fun _ _ h => Fin.ext (congrArg (Fin.val (n := k)) (T.vs_inj h))
  edge_eq i := by
    rw [T.edge_eq]
    simp only [graphNext, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega : i.val+1 < k)]

lemma graphEraseFull_altPath_lt {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ} (hl : 1 ≤ L)
    (hp : IsProperPartialGraphColoring G Φ) {x y : Fin n} (p : G.Walk x y) (a b : Fin N)
    (h : IsOldAltPath G (graphEraseFull G Φ g L) p a b) : p.length < L := by
  by_contra! hle
  obtain ⟨P,_,_,he,_⟩ := graphWalk_to_graphPath G h.1
  let S := GraphPath.segment G P 0 L (by omega)
  have hcol (i : Fin L) := h.2.2 (S.es i) (he ⟨0+i.val,by omega⟩)
  obtain ⟨c,d,hcd,hs⟩ := sorted_pair G hp h.2.1 (es := S.es)
    (fun i => (hcol i).imp (graphEraseFull_eq_some_imp G) (graphEraseFull_eq_some_imp G))
  let i : Fin L := ⟨0,by omega⟩
  have hx : GraphOnAltPath G Φ L (S.es i) := ⟨S,c,d,hcd,hs,i,rfl⟩
  have hbad := hcol i
  simp [graphEraseFull,hx] at hbad

lemma graphEraseFull_no_cycle {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ} (hl : 1 ≤ L)
    (hp : IsProperPartialGraphColoring G Φ)
    (hs : ∀ {v} (p : G.Walk v v) a b, p.length < g → ¬ IsOldBichromaticCycle G Φ p a b)
    {v : Fin n} (p : G.Walk v v) (a b : Fin N) :
    ¬ IsOldBichromaticCycle G (graphEraseFull G Φ g L) p a b := by
  intro h
  have keep (e : G.edgeSet) (c : Fin N) := graphEraseFull_eq_some_imp G (Φ := Φ) (g := g) (L := L) (e := e) (c := c)
  have ha e he := (h.2 e he).imp (keep e a) (keep e b)
  by_cases hg : p.length < g
  · exact hs p a b hg ⟨h.1,ha⟩
  by_cases hL : p.length ≤ L
  · obtain ⟨e,he,hc⟩ := surviving_cycle G hp keep h (Nat.le_of_not_gt hg) hL
    simp [graphEraseFull,he] at hc
  obtain ⟨T,_,_,he,_⟩ := graphWalk_to_graphCycle G h.1
  obtain ⟨_,_,c,d,hcd,_,hT⟩ := graphCycle_bichromatic_even_alt G hp T (fun i => ha _ (he i))
  let P := GraphCycle.prefix G T L (by omega)
  obtain ⟨x,y,hxy,hp'⟩ := sorted_pair G hp hcd (es := P.es) (fun i => by
    let j : Fin p.length := ⟨i.val, by omega⟩
    change Φ (T.es j) = some c ∨ Φ (T.es j) = some d
    rw [hT]; split <;> simp)
  let i : Fin L := ⟨0,by omega⟩
  have hx : GraphOnAltPath G Φ L (P.es i) := ⟨P,x,y,hxy,hp',i,rfl⟩
  have hbad := h.2 (P.es i) (he ⟨i.val,by omega⟩)
  simp [graphEraseFull,hx] at hbad

private def graphBackSegment {k : ℕ} (P : GraphPath G k) (s d : ℕ) (hs : s ≤ k) (hd : d ≤ s) :
    GraphPath G d where
  vs i := P.vs ⟨s-i.val,by omega⟩
  es i := P.es ⟨s-(i.val+1),by omega⟩
  vs_inj := fun i j h => Fin.ext (by
    have hh := congrArg Fin.val (P.vs_inj h)
    change s-i.val = s-j.val at hh
    omega)
  edge_eq i := by
    have he := (P.edge_eq ⟨s-(i.val+1),by omega⟩).trans Sym2.eq_swap
    have hv : s-(i.val+1)+1 = s-i.val := by omega
    change (P.es ⟨s-(i.val+1),_⟩).val = s(P.vs ⟨s-i.val,_⟩, P.vs ⟨s-(i.val+1),_⟩)
    simpa only [Fin.castSucc_mk, Fin.succ_mk, hv] using he

lemma graphPath_extract_half {Φ : G.edgeSet → Option (Fin N)} {L : ℕ}
    (P : GraphPath G L) {a b : Fin N} (hab : a < b) (hp : GraphPairOn G Φ P.es a b)
    (i : Fin L) {v : Fin n} (hv : v ∈ (P.es i : Sym2 (Fin n))) :
    (a,b) ∈ graphPathPairs G (L/2) Φ v := by
  rw [P.edge_eq,Sym2.mem_iff] at hv
  have hex : ∃ t : Fin (L+1), v = P.vs t := hv.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨t,rfl⟩ := hex
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_univ _,hab,?_⟩
  by_cases h : t.val + L/2 ≤ L
  · let S := GraphPath.segment G P t.val (L/2) h
    refine ⟨S,rfl,graphPairOn_reindex G hp (fun j => ⟨⟨t.val+j.val,by omega⟩,rfl⟩)⟩
  · let S := graphBackSegment G P t.val (L/2) (by omega) (by omega)
    exact ⟨S,by change P.vs ⟨t.val-0,_⟩ = P.vs t; rfl,
      graphPairOn_reindex G hp (fun j => ⟨⟨t.val-(j.val+1),by omega⟩,rfl⟩)⟩

lemma graphPath_extract_seg_avoid {Φ : G.edgeSet → Option (Fin N)} {L : ℕ} (hL : 16 ≤ L)
    (P : GraphPath G L) {a b : Fin N} (hne : a ≠ b)
    (hp : ∀ i : Fin L, Φ (P.es i) = some (if Even i.val then a else b)) (i : Fin L) :
    ∃ (S : GraphPath G (L/2-1)) (c d : Fin N), c ≠ d ∧ Φ (P.es i) = some c ∧
      S.vs 0 ∈ (P.es i : Sym2 (Fin n)) ∧ (∀ j, ∃ t, S.es j = P.es t) ∧
      (∀ j, S.es j ≠ P.es i) ∧ (∀ j, Φ (S.es j) = some (if Even j.val then d else c)) := by
  let c := if Even i.val then a else b
  let d := if Even i.val then b else a
  have hcd : c ≠ d := by
    by_cases hi : Even i.val
    · simpa only [c, d, ite_eq_left hi] using hne
    · simpa only [c, d, ite_eq_right hi] using hne.symm
  by_cases h : i.val < L/2
  · let S := GraphPath.segment G P (i.val+1) (L/2-1) (by omega)
    refine ⟨S,c,d,hcd,hp i,?_,fun j => ⟨_,rfl⟩,?_,?_⟩
    · rw [P.edge_eq]; exact Sym2.mem_mk_right _ _
    · intro j he
      have hh := congrArg Fin.val (GraphPath.es_inj G P he)
      change i.val+1+j.val = i.val at hh; omega
    · intro j
      change Φ (P.es ⟨i.val+1+j.val,_⟩) = _
      rw [hp]
      simp only [c,d,Nat.even_iff]
      split_ifs <;> first | rfl | omega
  · let S := graphBackSegment G P i.val (L/2-1) (by omega) (by omega)
    refine ⟨S,c,d,hcd,hp i,?_,fun j => ⟨_,rfl⟩,?_,?_⟩
    · rw [P.edge_eq]; exact Sym2.mem_mk_left _ _
    · intro j he
      have hh := congrArg Fin.val (GraphPath.es_inj G P he)
      change i.val-(j.val+1) = i.val at hh; omega
    · intro j
      change Φ (P.es ⟨i.val-(j.val+1),_⟩) = _
      rw [hp]
      simp only [c,d,Nat.even_iff]
      split_ifs <;> first | rfl | omega

variable [DecidableRel G.Adj]

def graphRigidEdges (φ : Fin n → Fin N) (g L : ℕ) (Φ : G.edgeSet → Option (Fin N)) (v : Fin n) :
    Finset G.edgeSet :=
  (graphEdgesAt G v).filter (GraphOnRigidCycle G φ Φ g L)

private def incidentColor (Φ : G.edgeSet → Option (Fin N)) (v : Fin n) (a : Fin N) :=
  (graphEdgesAt G v).filter fun e => Φ e = some a

private def incidentPairs (Φ : G.edgeSet → Option (Fin N)) (v : Fin n)
    (ps : Finset (Fin N × Fin N)) :=
  ps.biUnion fun p => incidentColor G Φ v p.1 ∪ incidentColor G Φ v p.2

private lemma card_incidentPairs {Φ : G.edgeSet → Option (Fin N)} (v : Fin n)
    (hp : IsProperPartialGraphColoring G Φ) (ps : Finset (Fin N × Fin N)) :
    (incidentPairs G Φ v ps).card ≤ 2*ps.card := by
  have hone (a : Fin N) : (incidentColor G Φ v a).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro e he f hf
    obtain ⟨he,ha⟩ := Finset.mem_filter.1 he
    obtain ⟨hf,hb⟩ := Finset.mem_filter.1 hf
    by_contra h
    exact hp e f h ⟨v,(Finset.mem_filter.1 he).2,(Finset.mem_filter.1 hf).2⟩ a ha hb
  calc _ ≤ ∑ p ∈ ps, (incidentColor G Φ v p.1 ∪ incidentColor G Φ v p.2).card :=
         Finset.card_biUnion_le
       _ ≤ ∑ _p ∈ ps, 2 := Finset.sum_le_sum fun p _ =>
         (Finset.card_union_le _ _).trans (Nat.add_le_add (hone _) (hone _))
       _ = _ := by simp [Nat.mul_comm]

private lemma incidentPairs_mem {Φ : G.edgeSet → Option (Fin N)} {v : Fin n}
    {e : G.edgeSet} (hv : v ∈ (e : Sym2 (Fin n))) {a b : Fin N} {ps : Finset (Fin N × Fin N)}
    (hm : (a,b) ∈ ps) (h : Φ e = some a ∨ Φ e = some b) : e ∈ incidentPairs G Φ v ps := by
  apply Finset.mem_biUnion.2
  have hinc : e ∈ graphEdgesAt G v := Finset.mem_filter.2 ⟨Finset.mem_univ _,hv⟩
  exact ⟨(a,b),hm,Finset.mem_union.2 (h.imp (fun ha => Finset.mem_filter.2 ⟨hinc,ha⟩)
    (fun hb => Finset.mem_filter.2 ⟨hinc,hb⟩))⟩

private lemma cycle_charge {Φ : G.edgeSet → Option (Fin N)} {v : Fin n} {e : G.edgeSet}
    {g L : ℕ} (hv : v ∈ (e : Sym2 (Fin n))) (h : GraphOnAltCycle G Φ g L e) :
    e ∈ incidentPairs G Φ v (graphZPairs G g L Φ v) := by
  obtain ⟨j,hg,hl,hev,T,a,b,hab,hp,i,rfl⟩ := h
  exact incidentPairs_mem G hv (Finset.mem_filter.2 ⟨Finset.mem_univ _,hab,
    j,hg,hl,hev,T,hp,i,hv⟩) (hp.1 i)

private lemma blank_cover {Φ Ψ : G.edgeSet → Option (Fin N)} {v : Fin n} (S T : Finset G.edgeSet)
    (hc : ∀ e : G.edgeSet, v ∈ e.val → Ψ e = none → Φ e = none ∨ e ∈ S ∨ e ∈ T) :
    graphBlankDeg G Ψ v ≤ graphBlankDeg G Φ v + S.card + T.card := by
  let blanks (F : G.edgeSet → Option (Fin N)) :=
    Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)) ∧ F e = none
  have hsub : blanks Ψ ⊆ (blanks Φ ∪ S) ∪ T := by
    intro e he
    obtain ⟨hv,hn⟩ := (Finset.mem_filter.1 he).2
    rcases hc e hv hn with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hv,h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

lemma graphEraseCycles_blankDeg_le {φ : Fin n → Fin N} {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hp : IsProperPartialGraphColoring G Φ) (v : Fin n) :
    graphBlankDeg G (graphEraseCycles G φ Φ g L) v ≤ graphBlankDeg G Φ v +
      2*(graphZPairs G g L Φ v).card + (graphRigidEdges G φ g L Φ v).card := by
  apply le_trans (blank_cover G (incidentPairs G Φ v (graphZPairs G g L Φ v))
    (graphRigidEdges G φ g L Φ v) ?_)
    (Nat.add_le_add_right (Nat.add_le_add_left (card_incidentPairs G v hp _) _) _)
  intro e hv he
  unfold graphEraseCycles at he
  split at he
  next h =>
    rcases h with h | h
    · exact Or.inr (Or.inl (cycle_charge G hv h))
    · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,hv⟩,h⟩))
  next => exact Or.inl he

lemma graphEraseFull_blankDeg_le {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hp : IsProperPartialGraphColoring G Φ) (v : Fin n) :
    graphBlankDeg G (graphEraseFull G Φ g L) v ≤ graphBlankDeg G Φ v +
      2*(graphZPairs G g L Φ v).card + 2*(graphPathPairs G (L/2) Φ v).card := by
  apply le_trans (blank_cover G (incidentPairs G Φ v (graphZPairs G g L Φ v))
    (incidentPairs G Φ v (graphPathPairs G (L/2) Φ v)) ?_)
    (Nat.add_le_add (Nat.add_le_add_left (card_incidentPairs G v hp _) _) (card_incidentPairs G v hp _))
  intro e hv he
  unfold graphEraseFull at he
  split at he
  next h =>
    rcases h with h | ⟨P,a,b,hab,hp',i,rfl⟩
    · exact Or.inr (Or.inl (cycle_charge G hv h))
    · exact Or.inr (Or.inr (incidentPairs_mem G hv (graphPath_extract_half G P hab hp' i hv) (hp'.1 i)))
  next => exact Or.inl he

def graphAltPathColorPairsCap (Φ : G.edgeSet → Option (Fin N)) (x y : Fin n) (m L : ℕ) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ∃ w : G.Walk x y,
    m ≤ w.length ∧ w.length < L ∧ IsOldAltPath G Φ w p.1 p.2

lemma graphAltPathColorPairs_sub_cap {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ} (hl : 1 ≤ L)
    (hp : IsProperPartialGraphColoring G Φ) (x y : Fin n) (m : ℕ) :
    graphAltPathColorPairs G (graphEraseFull G Φ g L) x y m ⊆ graphAltPathColorPairsCap G Φ x y m L := by
  intro p h
  obtain ⟨hlt,w,hw,hm,hc⟩ := (Finset.mem_filter.1 h).2
  have hlen := graphEraseFull_altPath_lt G hl hp w p.1 p.2 ⟨hw,hlt.ne,hc⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hlt,w,hm,hlen,hw,hlt.ne,fun e he =>
    (hc e he).imp (graphEraseFull_eq_some_imp G) (graphEraseFull_eq_some_imp G)⟩


def graphRawSafeColors (L' : G.edgeSet → Finset (Fin N)) (g : ℕ) (M : Finset (GraphAssign L'))
    (e : G.edgeSet) : Finset (Fin N) :=
  ((graphColorHost G L' g none).safeChoices M (.inl e)).image fun x => x.val.2

lemma graphRawSafeColors_card (L' : G.edgeSet → Finset (Fin N)) (g : ℕ)
    (M : Finset (GraphAssign L')) (e : G.edgeSet) :
    (graphRawSafeColors G L' g M e).card = ((graphColorHost G L' g none).safeChoices M (.inl e)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h₁ := (safeChoice_props G L' hx).1
  have h₂ := (safeChoice_props G L' hy).1
  exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) he)

def graphBlankMenu (L' : G.edgeSet → Finset (Fin N)) (g L : ℕ) (M : Finset (GraphAssign L'))
    (e : G.edgeSet) : Finset (Fin N) :=
  graphRawSafeColors G L' g M e \ (graphAltPathColorPairsCap G (graphColoringOf L' M)
    e.val.out.1 e.val.out.2 (g-1) L).biUnion fun p => {p.1,p.2}

omit [DecidableRel G.Adj] in
private lemma patch_proper {Φ : G.edgeSet → Option (Fin N)} (hp : IsProperPartialGraphColoring G Φ)
    {e : G.edgeSet} {c : Fin N} (hc : IsColorMissingAtEnds G Φ e c) :
    IsProperPartialGraphColoring G (fun f => if f = e then some c else Φ f) := by
  intro f₁ f₂ hn hi d h₁ h₂
  by_cases h₁e : f₁ = e <;> by_cases h₂e : f₂ = e
  · exact hn (h₁e.trans h₂e.symm)
  · subst f₁
    simp at h₁
    simp only [h₂e, ↓reduceIte] at h₂
    exact hc _ h₂e hi (h₁.symm ▸ h₂)
  · subst f₂
    simp at h₂
    simp only [h₁e, ↓reduceIte] at h₁
    exact hc _ h₁e (hi.imp fun _ h => h.symm) (h₂.symm ▸ h₁)
  · simp only [h₁e,h₂e,↓reduceIte] at h₁ h₂
    exact hp _ _ hn hi d h₁ h₂

lemma graphBlankMenu_props (L' : G.edgeSet → Finset (Fin N)) {M : Finset (GraphAssign L')}
    {g L : ℕ} (hg : Even g) (hl : 1 ≤ L) (hm : (graphColorHost G L' g none).IsMatching M)
    {e : G.edgeSet} {c : Fin N} (hc : c ∈ graphBlankMenu G L' g L M e) :
    let Ψ := graphEraseFull G (graphColoringOf L' M) g L
    c ∈ L' e ∧ IsColorMissingAtEnds G Ψ e c ∧ ¬ ClosesOneBlankCycle G Ψ e c := by
  let Φ := graphColoringOf L' M
  let Ψ := graphEraseFull G Φ g L
  obtain ⟨hraw,havoid⟩ := Finset.mem_sdiff.1 hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hraw
  obtain ⟨_,hL,oldmiss,hshort⟩ := safeChoice_props G L' hx
  have miss : IsColorMissingAtEnds G Ψ e x.val.2 :=
    fun f hne hv h => oldmiss f hne hv (graphEraseFull_eq_some_imp G h)
  refine ⟨hL,miss,?_⟩
  rintro ⟨w,p,a,hp,he,ha,hcol⟩
  have hprop := graphColoringOf_proper G L' hm
  have oldcol f hf hfe := (hcol f hf hfe).imp (graphEraseFull_eq_some_imp G) (graphEraseFull_eq_some_imp G)
  by_cases hlen : p.length ≤ g-2
  · exact hshort w p a hp hlen he ha oldcol
  let patch := fun f => if f = e then some x.val.2 else Ψ f
  have hall (f : G.edgeSet) (hf : f.val ∈ p.edges) :
      patch f = some a ∨ patch f = some x.val.2 := by
    by_cases h : f = e
    · simp [patch,h]
    · simpa only [patch,h,↓reduceIte] using hcol f hf h
  obtain ⟨T,_,_,hE,_⟩ := graphWalk_to_graphCycle G hp
  have hEven := (graphCycle_bichromatic_even_alt G
    (patch_proper G (graphEraseFull_proper G hprop) miss) T (fun i => hall _ (hE i))).2.1
  have hlower : g ≤ p.length := by obtain ⟨m,hm'⟩ := hg; obtain ⟨t,ht⟩ := hEven; omega
  let u := e.val.out.1
  let v := e.val.out.2
  have hrep : s(v,u) = e.val := Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out _)
  obtain ⟨_,q,hq,hnot,hlenq,hqE⟩ := CFJM.ColoringApps.cycle_extract_path G p hp (hrep.symm ▸ he)
  have hqcol (f : G.edgeSet) (hf : f.val ∈ q.edges) : Ψ f = some a ∨ Ψ f = some x.val.2 := by
    apply hcol f ((hqE _).2 (Or.inr hf))
    intro h; subst f; exact hnot (hrep.symm ▸ hf)
  have hcap := graphEraseFull_altPath_lt G hl hprop q a x.val.2 ⟨hq,ha,hqcol⟩
  have hqold f hf := (hqcol f hf).imp (graphEraseFull_eq_some_imp G) (graphEraseFull_eq_some_imp G)
  apply havoid
  rcases lt_or_gt_of_ne ha with h | h
  · exact Finset.mem_biUnion.2 ⟨(a,x.val.2),Finset.mem_filter.2 ⟨Finset.mem_univ _,h,q,
      by omega,hcap,hq,ha,hqold⟩,by simp⟩
  · exact Finset.mem_biUnion.2 ⟨(x.val.2,a),Finset.mem_filter.2 ⟨Finset.mem_univ _,h,q,
      by omega,hcap,hq,ha.symm,fun f hf => (hqold f hf).symm⟩,by simp⟩

lemma graphBlankMenu_exists_subset (L' : G.edgeSet → Finset (Fin N)) (g L q : ℕ)
    (M : Finset (GraphAssign L')) (e : G.edgeSet)
    (hq : q ≤ (graphRawSafeColors G L' g M e).card -
      2*(graphAltPathColorPairsCap G (graphColoringOf L' M) e.val.out.1 e.val.out.2 (g-1) L).card) :
    ∃ S ⊆ graphBlankMenu G L' g L M e, S.card = q := by
  let P := graphAltPathColorPairsCap G (graphColoringOf L' M) e.val.out.1 e.val.out.2 (g-1) L
  let B := P.biUnion fun p => ({p.1,p.2} : Finset (Fin N))
  have hb : B.card ≤ 2*P.card := calc
    _ ≤ ∑ p ∈ P, ({p.1,p.2} : Finset (Fin N)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by simp [Nat.mul_comm]
  apply Finset.exists_subset_card_eq
  exact hq.trans ((Nat.sub_le_sub_left hb _).trans (Finset.le_card_sdiff _ _))

lemma graphBlankMenu_exists (L' : G.edgeSet → Finset (Fin N)) {g L q : ℕ}
    (hg : Even g) (hl : 1 ≤ L) {M : Finset (GraphAssign L')}
    (hm : (graphColorHost G L' g none).IsMatching M) (e : G.edgeSet)
    (hq : q ≤ (graphRawSafeColors G L' g M e).card -
      2*(graphAltPathColorPairsCap G (graphColoringOf L' M) e.val.out.1 e.val.out.2 (g-1) L).card) :
    let Ψ := graphEraseFull G (graphColoringOf L' M) g L
    ∃ S ⊆ L' e, S.card = q ∧
      ∀ c ∈ S, IsColorMissingAtEnds G Ψ e c ∧ ¬ ClosesOneBlankCycle G Ψ e c := by
  obtain ⟨S,hs,hcard⟩ := graphBlankMenu_exists_subset G L' g L q M e hq
  exact ⟨S,fun _ hc => (graphBlankMenu_props G L' hg hl hm (hs hc)).1,hcard,
    fun _ hc => (graphBlankMenu_props G L' hg hl hm (hs hc)).2⟩

def GraphTwoBlankWitness (Φ : G.edgeSet → Option (Fin N)) (e f : G.edgeSet)
    (pc : Fin N × Fin N) {w : Fin n} (p : G.Walk w w) : Prop :=
  Φ f = none ∧ (∀ v : Fin n, ¬ (v ∈ e.val ∧ v ∈ f.val)) ∧ p.IsCycle ∧
    e.val ∈ p.edges ∧ f.val ∈ p.edges ∧
    (∀ d : G.edgeSet, d.val ∈ p.edges → d ≠ e → d ≠ f → Φ d = some pc.1 ∨ Φ d = some pc.2) ∧
    (IsColorMissingAtEnds G Φ f pc.1 ∨ IsColorMissingAtEnds G Φ f pc.2)

def graphDisjointTwoBlankRange (Φ : G.edgeSet → Option (Fin N)) (e : G.edgeSet) (lo hi : ℕ) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun pc => pc.1 ≠ pc.2 ∧ IsColorMissingAtEnds G Φ e pc.1 ∧
    ∃ (f : G.edgeSet) (w : Fin n) (p : G.Walk w w), 6 ≤ p.length ∧ lo ≤ p.length ∧ p.length ≤ hi ∧
      GraphTwoBlankWitness G Φ e f pc p

omit [DecidableRel G.Adj] in
lemma graphTwoBlank_length_le [DecidableRel G.Adj] {Φ : G.edgeSet → Option (Fin N)} {e f : G.edgeSet}
    {pc : Fin N × Fin N} {w : Fin n} {p : G.Walk w w} {L : ℕ}
    (hn : pc.1 ≠ pc.2) (hw : GraphTwoBlankWitness G Φ e f pc p)
    (hbound : ∀ {x y : Fin n} (q : G.Walk x y), IsOldAltPath G Φ q pc.1 pc.2 → q.length < L) :
    p.length ≤ 2*L := by
  obtain ⟨_,hd,hp,he,hf,hcol,_⟩ := hw
  have rep := Sym2.mk_fst_out_snd_out e.val
  obtain ⟨_,q,hq,hnq,hlen,hE⟩ := CFJM.ColoringApps.cycle_extract_path G p hp (rep.symm ▸ he)
  have hne : f.val ≠ e.val := by
    intro h
    exact hd e.val.out.1 ⟨Sym2.out_fst_mem _,h.symm ▸ Sym2.out_fst_mem _⟩
  have hfq : f.val ∈ q.edges := ((hE _).1 hf).resolve_left (fun h => hne (h.trans rep))
  obtain ⟨s,t,hst⟩ := List.mem_iff_append.1 hfq
  have hnod := hq.isTrail.edges_nodup
  rw [hst,List.nodup_append] at hnod
  have hs : f.val ∉ s := fun h => hnod.2.2 _ h _ List.mem_cons_self rfl
  have ht : f.val ∉ t := (List.nodup_cons.1 hnod.2.1).1
  have takeE : (q.take s.length).edges = s := by simp [SimpleGraph.Walk.edges_take,hst]
  have dropE : (q.drop (s.length+1)).edges = t := by simp [SimpleGraph.Walk.edges_drop,hst]
  have good (d : G.edgeSet) (hm : d.val ∈ q.edges) (hne' : d ≠ f) :=
    hcol d ((hE _).2 (Or.inr hm)) (fun h => hnq (rep.symm ▸ h ▸ hm)) hne'
  have h₁ := hbound (q.take s.length) ⟨hq.take _,hn,fun d h =>
    good d ((q.isSubwalk_take _).edges_subset h) (fun h' => hs (h' ▸ takeE ▸ h))⟩
  have h₂ := hbound (q.drop (s.length+1)) ⟨hq.drop _,hn,fun d h =>
    good d ((q.isSubwalk_drop _).edges_subset h) (fun h' => ht (h' ▸ dropE ▸ h))⟩
  have hn₁ := congrArg List.length takeE
  have hn₂ := congrArg List.length dropE
  have hn₃ := congrArg List.length hst
  simp only [SimpleGraph.Walk.length_edges,List.length_append,List.length_cons] at hn₁ hn₂ hn₃
  omega

lemma graphDisjointTwoBlankPairs_split {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hl : 1 ≤ L) (hp : IsProperPartialGraphColoring G Φ) (e : G.edgeSet) (h : ℕ) :
    let Ψ := graphEraseFull G Φ g L
    graphDisjointTwoBlankPairs G Ψ e ⊆
      graphDisjointTwoBlankRange G Ψ e 6 (h-1) ∪ graphDisjointTwoBlankRange G Ψ e h (2*L) := by
  intro Ψ pc hm
  obtain ⟨hn,hm',f,w,p,hf,hd,hp',h6,he,hf',hc,hmiss⟩ := (Finset.mem_filter.1 hm).2
  have hw : GraphTwoBlankWitness G (graphEraseFull G Φ g L) e f pc p :=
    ⟨hf,hd,hp',he,hf',hc,hmiss⟩
  have hb := graphTwoBlank_length_le G hn hw (fun q => graphEraseFull_altPath_lt G hl hp q _ _)
  by_cases hi : p.length < h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hn,hm',f,w,p,h6,h6,by omega,hw⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hn,hm',f,w,p,h6,by omega,hb,hw⟩)

/-- The second edge is marked, and the colors of the other cycle edges are read before erasure. -/
def graphDisjointTwoBlankLongRange (Φ : G.edgeSet → Option (Fin N)) (e : G.edgeSet) (lo hi : ℕ) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun pc => pc.1 ≠ pc.2 ∧ ∃ (f : G.edgeSet) (w : Fin n) (p : G.Walk w w),
    (∀ v, ¬ (v ∈ e.val ∧ v ∈ f.val)) ∧ p.IsCycle ∧ 6 ≤ p.length ∧ lo ≤ p.length ∧
    p.length ≤ hi ∧ e.val ∈ p.edges ∧ f.val ∈ p.edges ∧
    ∀ d : G.edgeSet, d.val ∈ p.edges → d ≠ e → d ≠ f → Φ d = some pc.1 ∨ Φ d = some pc.2

lemma graphDisjointTwoBlankPairs_split_old {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ}
    (hl : 1 ≤ L) (hp : IsProperPartialGraphColoring G Φ) (e : G.edgeSet) (h : ℕ) :
    let Ψ := graphEraseFull G Φ g L
    graphDisjointTwoBlankPairs G Ψ e ⊆ graphDisjointTwoBlankRange G Ψ e 6 (h-1) ∪
      graphDisjointTwoBlankLongRange G Φ e h (2*L) := by
  intro Ψ pc hc
  rcases Finset.mem_union.1 (graphDisjointTwoBlankPairs_split G hl hp e h hc) with hs | hb
  · exact Finset.mem_union_left _ hs
  · obtain ⟨hn,_,f,w,p,h6,hlo,hhi,_,hd,hp',he,hf,hold,_⟩ := (Finset.mem_filter.1 hb).2
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hn,f,w,p,hd,hp',h6,hlo,hhi,
      he,hf,fun d hm h₁ h₂ => (hold d hm h₁ h₂).imp (graphEraseFull_eq_some_imp G)
        (graphEraseFull_eq_some_imp G)⟩)

omit [DecidableRel G.Adj] in
lemma graphEraseFull_eq_none_iff {Φ : G.edgeSet → Option (Fin N)} {g L : ℕ} {f : G.edgeSet} :
    graphEraseFull G Φ g L f = none ↔ Φ f = none ∨ GraphOnAltCycle G Φ g L f ∨
      GraphOnAltPath G Φ L f := by
  unfold graphEraseFull
  split <;> simp_all

private lemma incident_mem_ball {v : Fin n} {e : G.edgeSet} (h : v ∈ e.val) (r : ℕ) :
    e ∈ graphEdgeBall G v r :=
  Finset.mem_biUnion.2 ⟨v,self_mem_graphVertexBall G v r,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩

private lemma path_edges_near_incidence {k : ℕ} (P : GraphPath G k) {i : Fin k} {v : Fin n}
    (hv : v ∈ (P.es i).val) (j : Fin k) : P.es j ∈ graphEdgeBall G v (2*k+1) := by
  rw [P.edge_eq,Sym2.mem_iff] at hv
  have hex : ∃ t, v = P.vs t := hv.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨t,rfl⟩ := hex
  have h₁ := graphVertexBall_symm G (graphPath_vs_mem_ball G P t)
  have h₂ := graphVertexBall_trans G h₁ (graphPath_vs_mem_ball G P j.castSucc)
  exact Finset.mem_biUnion.2 ⟨_,graphVertexBall_mono G _ (by dsimp; omega) h₂,
    Finset.mem_filter.2 ⟨Finset.mem_univ _,by rw [P.edge_eq]; exact Sym2.mem_mk_left _ _⟩⟩

private lemma graphOnAltCycle_imp {Φ Ψ : G.edgeSet → Option (Fin N)} {e : G.edgeSet}
    {v : Fin n} {g L : ℕ} (hv : v ∈ e.val)
    (h : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f) :
    GraphOnAltCycle G Φ g L e → GraphOnAltCycle G Ψ g L e := by
  rintro ⟨j,hg,hl,hev,T,a,b,hab,hp,i,rfl⟩
  exact ⟨j,hg,hl,hev,T,a,b,hab,(graphPairOn_congr G (fun t =>
    h _ (graphEdgeBall_mono G _ hl (graphCycle_es_mem_ball G T hv t)))).1 hp,i,rfl⟩

private lemma graphOnRigidCycle_imp {Φ Ψ : G.edgeSet → Option (Fin N)} {φ : Fin n → Fin N}
    {e : G.edgeSet} {v : Fin n} {g L : ℕ} (hv : v ∈ e.val)
    (h : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f) :
    GraphOnRigidCycle G φ Φ g L e → GraphOnRigidCycle G φ Ψ g L e := by
  rintro ⟨j,hg,hl,hd,T,hr,i,rfl⟩
  have hh t := h _ (graphEdgeBall_mono G _ hl (graphCycle_es_mem_ball G T hv t))
  exact ⟨j,hg,hl,hd,T,by simpa only [IsRigidGraphCycle,hh] using hr,i,rfl⟩

private lemma graphOnAltPath_imp {Φ Ψ : G.edgeSet → Option (Fin N)} {e : G.edgeSet}
    {v : Fin n} {L : ℕ} (hv : v ∈ e.val)
    (h : ∀ f ∈ graphEdgeBall G v (2*L+1), Φ f = Ψ f) :
    GraphOnAltPath G Φ L e → GraphOnAltPath G Ψ L e := by
  rintro ⟨P,a,b,hab,hp,i,rfl⟩
  exact ⟨P,a,b,hab,(graphPairOn_congr G (fun t => h _ (path_edges_near_incidence G P hv t))).1 hp,i,rfl⟩

lemma graphEraseCycles_congr {Φ Ψ : G.edgeSet → Option (Fin N)} (φ : Fin n → Fin N)
    {e : G.edgeSet} {v : Fin n} {g L : ℕ} (hv : v ∈ e.val)
    (h : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f) :
    graphEraseCycles G φ Φ g L e = graphEraseCycles G φ Ψ g L e := by
  have hs := fun f hf => (h f hf).symm
  have ha := Iff.intro (graphOnAltCycle_imp G (g := g) hv h) (graphOnAltCycle_imp G hv hs)
  have hr := Iff.intro (graphOnRigidCycle_imp G (g := g) (φ := φ) hv h) (graphOnRigidCycle_imp G hv hs)
  simp only [graphEraseCycles,ha,hr,h e (incident_mem_ball G hv L)]

lemma graphEraseFull_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {e : G.edgeSet}
    {v : Fin n} {g L : ℕ} (hv : v ∈ e.val)
    (h : ∀ f ∈ graphEdgeBall G v (2*L+1), Φ f = Ψ f) :
    graphEraseFull G Φ g L e = graphEraseFull G Ψ g L e := by
  have hl : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f :=
    fun f hf => h f (graphEdgeBall_mono G v (by omega) hf)
  have ha := Iff.intro (graphOnAltCycle_imp G (g := g) hv hl)
    (graphOnAltCycle_imp G hv (fun f hf => (hl f hf).symm))
  have hp := Iff.intro (graphOnAltPath_imp G hv h) (graphOnAltPath_imp G hv (fun f hf => (h f hf).symm))
  simp only [graphEraseFull,ha,hp,h e (incident_mem_ball G hv _)]

lemma graphZPairs_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {v : Fin n} {g L : ℕ}
    (h : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f) : graphZPairs G g L Φ v = graphZPairs G g L Ψ v := by
  ext p
  have transfer {A B : G.edgeSet → Option (Fin N)} (hh : ∀ f ∈ graphEdgeBall G v L, A f = B f)
      (hm : p ∈ graphZPairs G g L A v) : p ∈ graphZPairs G g L B v := by
    obtain ⟨hlt,j,hg,hl,hev,T,hp,i,hi⟩ := (Finset.mem_filter.1 hm).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hlt,j,hg,hl,hev,T,(graphPairOn_congr G
      (fun t => hh _ (graphEdgeBall_mono G _ hl (graphCycle_es_mem_ball G T hi t)))).1 hp,i,hi⟩
  exact ⟨transfer h,transfer (fun f hf => (h f hf).symm)⟩

lemma graphRigidEdges_congr {Φ Ψ : G.edgeSet → Option (Fin N)} (φ : Fin n → Fin N)
    {v : Fin n} {g L : ℕ} (h : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f) :
    graphRigidEdges G φ g L Φ v = graphRigidEdges G φ g L Ψ v := by
  ext e
  simp only [graphRigidEdges,Finset.mem_filter]
  apply and_congr_right
  intro he
  have hv := (Finset.mem_filter.1 he).2
  exact ⟨graphOnRigidCycle_imp G hv h,graphOnRigidCycle_imp G hv (fun f hf => (h f hf).symm)⟩

lemma graphPathPairs_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {v : Fin n} {L : ℕ}
    (h : ∀ f ∈ graphEdgeBall G v L, Φ f = Ψ f) : graphPathPairs G L Φ v = graphPathPairs G L Ψ v := by
  ext p
  have transfer {A B : G.edgeSet → Option (Fin N)} (hh : ∀ f ∈ graphEdgeBall G v L, A f = B f)
      (hm : p ∈ graphPathPairs G L A v) : p ∈ graphPathPairs G L B v := by
    obtain ⟨hlt,P,hv,hp⟩ := (Finset.mem_filter.1 hm).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hlt,P,hv,(graphPairOn_congr G
      (fun i => hh _ (hv ▸ graphPath_es_mem_ball G P i))).1 hp⟩
  exact ⟨transfer h,transfer (fun f hf => (h f hf).symm)⟩

lemma graphAltPathColorPairsCap_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {x y : Fin n} {m L : ℕ}
    (h : ∀ f ∈ graphEdgeBall G x L, Φ f = Ψ f) :
    graphAltPathColorPairsCap G Φ x y m L = graphAltPathColorPairsCap G Ψ x y m L := by
  ext pc
  have transfer {A B : G.edgeSet → Option (Fin N)} (hh : ∀ f ∈ graphEdgeBall G x L, A f = B f)
      (hm : pc ∈ graphAltPathColorPairsCap G A x y m L) : pc ∈ graphAltPathColorPairsCap G B x y m L := by
    obtain ⟨hlt,p,hm,hl,hp,hn,hc⟩ := (Finset.mem_filter.1 hm).2
    obtain ⟨P,hx,_,_,cover⟩ := graphWalk_to_graphPath G hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,hlt,p,hm,hl,hp,hn,fun e he => ?_⟩
    obtain ⟨i,hi⟩ := cover e he
    have hball := graphEdgeBall_mono G _ hl.le (graphPath_es_mem_ball G P i)
    rw [hi, hx] at hball
    have ha := hh e hball
    exact ha ▸ hc e he
  exact ⟨transfer h,transfer (fun f hf => (h f hf).symm)⟩

private lemma allEnds_near {r : ℕ} {v : Fin n} {e : G.edgeSet} (he : e ∈ graphEdgeBall G v r)
    {w : Fin n} (hw : w ∈ e.val) : w ∈ graphVertexBall G v (r+1) := by
  obtain ⟨u,hu,he'⟩ := Finset.mem_biUnion.1 he
  exact graphVertexBall_step_edge G hu (Finset.mem_filter.1 he').2 hw

private lemma missing_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {r : ℕ} {v : Fin n}
    {e : G.edgeSet} (he : e ∈ graphEdgeBall G v r) (c : Fin N)
    (h : ∀ f ∈ graphEdgeBall G v (r+1), Φ f = Ψ f) :
    IsColorMissingAtEnds G Φ e c ↔ IsColorMissingAtEnds G Ψ e c := by
  have hh f (hf : ∃ w : Fin n, w ∈ e.val ∧ w ∈ (f : G.edgeSet).val) : Φ f = Ψ f := by
    obtain ⟨w,hw,hw'⟩ := hf
    exact h f (Finset.mem_biUnion.2 ⟨w,allEnds_near G he hw,Finset.mem_filter.2 ⟨Finset.mem_univ _,hw'⟩⟩)
  exact ⟨fun hm f hn hf => hh f hf ▸ hm f hn hf, fun hm f hn hf => (hh f hf).symm ▸ hm f hn hf⟩

lemma graphMixedSquareColors_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {v : Fin n} {e : G.edgeSet}
    (hv : v ∈ e.val) (h : ∀ f ∈ graphEdgeBall G v 2, Φ f = Ψ f) :
    graphMixedSquareColors G Φ e = graphMixedSquareColors G Ψ e := by
  ext c
  have transfer {A B : G.edgeSet → Option (Fin N)} (hh : ∀ f ∈ graphEdgeBall G v 2, A f = B f)
      (hm : c ∈ graphMixedSquareColors G A e) : c ∈ graphMixedSquareColors G B e := by
    obtain ⟨a,b,x,y,hab,hax,hby,hxy,hrep,h₁,h₂,h₃,hl,hr,ho⟩ := (Finset.mem_filter.1 hm).2
    have he := incident_mem_ball G hv 0
    have ha := allEnds_near G he (hrep.symm ▸ Sym2.mem_mk_left a b)
    have hb := allEnds_near G he (hrep.symm ▸ Sym2.mem_mk_right a b)
    have hx := graphVertexBall_step G ha hax
    have atEdge (z : Fin n) (hz : z ∈ graphVertexBall G v 2) (f : G.edgeSet) (hf : z ∈ f.val) :=
      hh f (Finset.mem_biUnion.2 ⟨z,hz,Finset.mem_filter.2 ⟨Finset.mem_univ _,hf⟩⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,a,b,x,y,hab,hax,hby,hxy,hrep,h₁,h₂,h₃,
      atEdge a (graphVertexBall_mono G v (by decide : 1 ≤ 2) ha) ⟨s(a,x),hax⟩ (Sym2.mem_mk_left a x) ▸ hl,
      atEdge b (graphVertexBall_mono G v (by decide : 1 ≤ 2) hb) ⟨s(b,y),hby⟩ (Sym2.mem_mk_left b y) ▸ hr,
      atEdge x hx ⟨s(x,y),hxy⟩ (Sym2.mem_mk_left x y) ▸ ho⟩
  exact ⟨transfer h,transfer (fun f hf => (h f hf).symm)⟩

lemma graphDisjointTwoBlankRange_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {e : G.edgeSet}
    {v : Fin n} {lo hi : ℕ} (hv : v ∈ e.val)
    (h : ∀ f ∈ graphEdgeBall G v (hi+1), Φ f = Ψ f) :
    graphDisjointTwoBlankRange G Φ e lo hi = graphDisjointTwoBlankRange G Ψ e lo hi := by
  ext pc
  have transfer {A B : G.edgeSet → Option (Fin N)} (hh : ∀ f ∈ graphEdgeBall G v (hi+1), A f = B f)
      (hm : pc ∈ graphDisjointTwoBlankRange G A e lo hi) : pc ∈ graphDisjointTwoBlankRange G B e lo hi := by
    obtain ⟨hn,hm',f,w,p,h6,hlo,hhi,hf,hd,hp,he,hf',hc,hmc⟩ := (Finset.mem_filter.1 hm).2
    obtain ⟨T,_,_,_,cover⟩ := graphWalk_to_graphCycle G hp
    obtain ⟨i,hi'⟩ := cover e he
    have inBall (z : G.edgeSet) (hz : z.val ∈ p.edges) : z ∈ graphEdgeBall G v hi := by
      obtain ⟨j,hj⟩ := cover z hz
      exact hj ▸ graphEdgeBall_mono G v hhi (graphCycle_es_mem_ball G T (hi'.symm ▸ hv) j)
    have eqAt z hz := hh z (graphEdgeBall_mono G v (Nat.le_succ hi) (inBall z hz))
    have root := (missing_congr G (inBall e he) pc.1 hh).1 hm'
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hn,root,f,w,p,h6,hlo,hhi,eqAt f hf' ▸ hf,
      hd,hp,he,hf',fun z hz h₁ h₂ => eqAt z hz ▸ hc z hz h₁ h₂,
      hmc.imp ((missing_congr G (inBall f hf') _ hh).1) ((missing_congr G (inBall f hf') _ hh).1)⟩
  exact ⟨transfer h,transfer (fun f hf => (h f hf).symm)⟩

lemma graphDisjointTwoBlankPairs_congr {Φ Ψ : G.edgeSet → Option (Fin N)} {e : G.edgeSet}
    {v : Fin n} {L : ℕ} (hv : v ∈ e.val)
    (hΦ : ∀ {x y} (q : G.Walk x y) a b, IsOldAltPath G Φ q a b → q.length < L)
    (hΨ : ∀ {x y} (q : G.Walk x y) a b, IsOldAltPath G Ψ q a b → q.length < L)
    (h : ∀ f ∈ graphEdgeBall G v (2*L+1), Φ f = Ψ f) :
    graphDisjointTwoBlankPairs G Φ e = graphDisjointTwoBlankPairs G Ψ e := by
  have cap (A : G.edgeSet → Option (Fin N))
      (ha : ∀ {x y} (q : G.Walk x y) a b, IsOldAltPath G A q a b → q.length < L) :
      graphDisjointTwoBlankPairs G A e = graphDisjointTwoBlankRange G A e 6 (2*L) := by
    ext pc
    constructor
    · intro hm
      obtain ⟨hn,hm',f,w,p,hf,hd,hp,h6,he,hf',hc,hmc⟩ := (Finset.mem_filter.1 hm).2
      have hw : GraphTwoBlankWitness G A e f pc p := ⟨hf,hd,hp,he,hf',hc,hmc⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hn,hm',f,w,p,h6,h6,
        graphTwoBlank_length_le G hn hw (fun q => ha q _ _),hw⟩
    · intro hm
      obtain ⟨hn,hm',f,w,p,h6,_,_,hf,hd,hp,he,hf',hc,hmc⟩ := (Finset.mem_filter.1 hm).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hn,hm',f,w,p,hf,hd,hp,h6,he,hf',hc,hmc⟩
  rw [cap Φ hΦ,cap Ψ hΨ,graphDisjointTwoBlankRange_congr G hv h]

private lemma transfer_legal {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    (H : MatchingHostSpec R A) {S T : Finset A} {x : A}
    (ht : H.IsConflictFree T) (hs : H.IsConflictFree (insert x S))
    (hn : ∀ y ∈ T, H.AssignAdj x y → y ∈ S) : H.IsConflictFree (insert x T) := by
  have cross (y : A) (hy : y ∈ T) (hne : x ≠ y) : Disjoint (H.res x) (H.res y) := by
    by_contra h
    exact h (hs.1 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (hn y hy (Or.inl h))) hne)
  constructor
  · intro a ha b hb hne
    rcases Finset.mem_insert.1 ha with rfl | haT
    · exact cross b ((Finset.mem_insert.1 hb).resolve_left hne.symm) hne
    · rcases Finset.mem_insert.1 hb with rfl | hbT
      · exact (cross a haT hne.symm).symm
      · exact ht.1 a haT b hbT hne
  · intro C hC hsub
    by_cases hx : x ∈ C
    · apply hs.2 C hC
      intro y hy
      rcases Finset.mem_insert.1 (hsub hy) with rfl | hy'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hn y hy' (Or.inr ⟨C,hC,hx,hy⟩))
    · apply ht.2 C hC
      intro y hy
      exact (Finset.mem_insert.1 (hsub hy)).resolve_left (fun he => hx (he ▸ hy))

lemma graphSafeChoices_congr (L' : G.edgeSet → Finset (Fin N)) {g : ℕ} (hg : 1 ≤ g)
    {M M' : Finset (GraphAssign L')} (hm : (graphColorHost G L' g none).IsConflictFree M)
    (hm' : (graphColorHost G L' g none).IsConflictFree M') {e : G.edgeSet} {v : Fin n}
    (hv : v ∈ e.val) (h : ∀ x : GraphAssign L', x.val.1 ∈ graphEdgeBall G v g → (x ∈ M ↔ x ∈ M')) :
    (graphColorHost G L' g none).safeChoices M (.inl e) =
      (graphColorHost G L' g none).safeChoices M' (.inl e) := by
  let H := graphColorHost G L' g none
  have transfer {S T : Finset (GraphAssign L')} (ht : H.IsConflictFree T)
      (near : ∀ x : GraphAssign L', x.val.1 ∈ graphEdgeBall G v g → x ∈ T → x ∈ S)
      (x : GraphAssign L') (hx : x ∈ H.safeChoices S (.inl e)) : x ∈ H.safeChoices T (.inl e) := by
    obtain ⟨ha,hl⟩ := Finset.mem_filter.1 hx
    have he := (graphAssignRes_inl G L').1 (Finset.mem_filter.1 ha).2
    have ht' : H.IsConflictFree (H.removeJob T (.inl e)) :=
      ⟨fun a ha b hb => ht.1 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1,
        fun C hC hsub => ht.2 C hC (hsub.trans (Finset.filter_subset _ _))⟩
    apply Finset.mem_filter.2
    refine ⟨ha,transfer_legal H ht' hl ?_⟩
    intro y hy hxy
    have he' := graphAssignAdj_ground G L' (he ▸ incident_mem_ball G hv 0) hxy
    have hb : y.val.1 ∈ graphEdgeBall G v g := by
      simpa only [Nat.zero_add, max_eq_right hg] using he'
    obtain ⟨hT,hn⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨near y hb hT,hn⟩
  ext x
  exact ⟨transfer hm' (fun y hy => (h y hy).2) x, transfer hm (fun y hy => (h y hy).1) x⟩

end

end CFJM.Erasure
