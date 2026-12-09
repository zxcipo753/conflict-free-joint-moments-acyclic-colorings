import CFJM.Legality.Asymptotics

/-!
# Theorem 1(c): Disjoint-Tape Graph Lemmas and Deterministic Safety (Section 3.4)

Deterministic graph-theoretic core of the virtual independent inspection argument in
Theorem 1(c):
- Walk-to-cycle closing helper `isCycle_cons_of_isPath` and subgraph lifting `incGraph_mono`.
- Definitions of surviving virtual roots `survRoots`, counted virtual conflicts `virtConfs`,
  and conditional nibble tape supports (`resGroupSupp`, `childSupp`, `confGroupSupp`, `rootSupp`).
- Disjointness of petals of distinct counted conflicts at a surviving root (`virtConfs_disjoint_petals`).
- All five disjoint-tape cases (Section 3.4, items 1–5):
  1. Distinct non-job resources of one surviving root (`disjoint_resGroupSupp`).
  2. A non-job resource and a virtual conflict child of one root (`disjoint_resGroupSupp_childSupp`).
  3. Two distinct children of one virtual conflict (`disjoint_childSupp_same_conf`).
  4. Distinct virtual conflicts of one surviving root (`disjoint_confGroupSupp_same_root`).
  5. Distinct surviving roots at job `v` (`disjoint_rootSupp`).
- Deterministic safety implication: every surviving root passing its resource and virtual
  conflict tests lies in `H.safeChoices M_R v`.
-/

namespace CFJM.Legality

open scoped BigOperators
open CFJM.SpecGate
open CFJM.Contracts

section CycleHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Closing a simple path `P : G.Walk u v` of length `≥ 2` by an edge `h : G.Adj v u`
yields a simple cycle `Walk.cons h P : G.Walk v v`. -/
lemma isCycle_cons_of_isPath {u v : V} (h : G.Adj v u) {P : G.Walk u v}
    (hP : P.IsPath) (hlen : 2 ≤ P.length) :
    (SimpleGraph.Walk.cons h P).IsCycle := by
  refine ⟨⟨⟨?_⟩, fun hne => by cases hne⟩, ?_⟩
  · -- `edges.Nodup`
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hP.isTrail.edges_nodup⟩
    intro hmem
    cases P with
    | nil => simp at hlen
    | @cons _ w _ h₁ P₁ =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem₁
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvu, _⟩ | ⟨rfl, hwu⟩
        · exact h.ne hvu
        · have hP₁_path : P₁.IsPath := hP.of_cons
          cases P₁ with
          | nil => simp at hlen
          | @cons _ z _ h₂ P₂ =>
            have hnodup := hP₁_path.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 (SimpleGraph.Walk.end_mem_support P₂)
      · have hu_not : u ∉ P₁.support := by
          have hnodup := hP.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1
        exact hu_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges P₁ hmem₁)
  · -- `support.tail.Nodup`
    simpa [SimpleGraph.Walk.support_cons] using hP.support_nodup

/-- Appending a single edge `hbc : G.Adj b c` to a path `q : G.Walk a b` with `c ∉ q.support`
preserves `IsPath`. -/
lemma isPath_concat_of_notMem {a b c : V} {q : G.Walk a b} (hq : q.IsPath)
    (hbc : G.Adj b c) (hc : c ∉ q.support) :
    (q.concat hbc).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
  refine ⟨hq.support_nodup, List.nodup_singleton c, ?_⟩
  intro x hx y hy hxy
  rw [List.mem_singleton.1 hy] at hxy
  exact hc (hxy ▸ hx)

lemma walk_length_pos_of_ne {a b : V} (p : G.Walk a b) (hne : a ≠ b) : 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

/-- Prepending a single edge `hca : G.Adj c a` to a path `q : G.Walk a b` with `c ∉ q.support`
preserves `IsPath`. -/
lemma isPath_cons_of_notMem {a b c : V} {q : G.Walk a b} (hq : q.IsPath)
    (hca : G.Adj c a) (hc : c ∉ q.support) :
    (SimpleGraph.Walk.cons hca q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
  exact ⟨hc, hq.support_nodup⟩

end CycleHelpers

section IncGraphMono

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Graph homomorphism lifting `incGraph H confs S` into `incGraph H confs U` when `S ⊆ U`. -/
def incGraphHom (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {S U : Finset Assign} (hSU : S ⊆ U) :
    incGraph H confs S →g incGraph H confs U where
  toFun := id
  map_rel' := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y => exact hab
      | inr f =>
        rcases hab with ⟨hxS, hmeet⟩
        refine ⟨hSU hxS, ?_⟩
        cases f with
        | inl w => exact hmeet
        | inr C => exact ⟨hmeet.1, hmeet.2.1.trans hSU, hmeet.2.2⟩
    | inr f =>
      cases b with
      | inl x =>
        rcases hab with ⟨hxS, hmeet⟩
        refine ⟨hSU hxS, ?_⟩
        cases f with
        | inl w => exact hmeet
        | inr C => exact ⟨hmeet.1, hmeet.2.1.trans hSU, hmeet.2.2⟩
      | inr g => exact hab

/-- Lift a walk in `incGraph H confs S` to `incGraph H confs U` preserving length and support. -/
def liftIncWalk (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {S U : Finset Assign} (hSU : S ⊆ U) {a b : IncNode Res Assign}
    (p : (incGraph H confs S).Walk a b) : (incGraph H confs U).Walk a b :=
  p.map (incGraphHom H confs hSU)

lemma liftIncWalk_length (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {S U : Finset Assign} (hSU : S ⊆ U) {a b : IncNode Res Assign}
    (p : (incGraph H confs S).Walk a b) :
    (liftIncWalk H confs hSU p).length = p.length :=
  p.length_map _

lemma liftIncWalk_support (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    {S U : Finset Assign} (hSU : S ⊆ U) {a b : IncNode Res Assign}
    (p : (incGraph H confs S).Walk a b) :
    (liftIncWalk H confs hSU p).support = p.support := by
  simp [liftIncWalk, incGraphHom]

/-- Any vertex in the support of a walk in `incGraph H confs S` starting at a node `≠ Sum.inl x`
cannot be `Sum.inl x` when `x ∉ S`. -/
lemma not_mem_incWalk_support_inl {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {S : Finset Assign} {x : Assign} (hx : x ∉ S)
    {a b : IncNode Res Assign} (p : (incGraph H confs S).Walk a b)
    (ha : a ≠ Sum.inl x) :
    Sum.inl x ∉ p.support := by
  induction p with
  | nil =>
    simp [ha.symm]
  | @cons u w _ hadj p' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact ha rfl
    · have hw : w ≠ Sum.inl x := by
        intro hw_eq
        subst hw_eq
        cases u with
        | inl _ => exact hadj
        | inr _ => exact hx hadj.1
      exact ih hw hmem

/-- Any vertex in the support of a walk in `incGraph H confs S` starting at a node
`≠ Sum.inr (Sum.inr C)` cannot be `Sum.inr (Sum.inr C)` when `¬ C ⊆ S`. -/
lemma not_mem_incWalk_support_conf {H : MatchingHostSpec Res Assign}
    {confs : Finset (Finset Assign)} {S : Finset Assign} {C : Finset Assign} (hC : ¬ C ⊆ S)
    {a b : IncNode Res Assign} (p : (incGraph H confs S).Walk a b)
    (ha : a ≠ Sum.inr (Sum.inr C)) :
    Sum.inr (Sum.inr C) ∉ p.support := by
  induction p with
  | nil =>
    simp [ha.symm]
  | @cons u w _ hadj p' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact ha rfl
    · have hw : w ≠ Sum.inr (Sum.inr C) := by
        intro hw_eq
        subst hw_eq
        cases u with
        | inl _ => exact hC hadj.2.2.1
        | inr _ => exact hadj
      exact ih hw hmem

end IncGraphMono

/-- Union Boolean sample `s || r`. -/
def unionSample {Assign : Type} (s r : Assign → Bool) : Assign → Bool :=
  fun x => s x || r x

lemma sampleFinset_subset_union {Assign : Type} [Fintype Assign] [DecidableEq Assign]
    (s r : Assign → Bool) :
    sampleFinset s ⊆ sampleFinset (unionSample s r) := by
  intro y hy
  have hsy : s y = true := (Finset.mem_filter.1 hy).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ y, by simp [unionSample, hsy]⟩

section VirtualInspectionDefs

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Surviving virtual inspection roots at job `v`: inspected (`r x = true`), not in the real
sample (`s x = false`), and outside `virtCircuitBadRoots` of length `≤ cal.T'`. -/
noncomputable def survRoots (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (v : Res)
    (s r : Assign → Bool) : Finset Assign :=
  by
    classical
    exact ((H.assignsAt v).filter (fun x => r x = true ∧ s x = false)) \
      virtCircuitBadRoots H cal.T' v (unionSample s r)

/-- Original conflicts containing virtual root `x` whose petal `C.erase x` lies wholly inside
the real pruned host `S`. -/
noncomputable def virtConfs (H : MatchingHostSpec Res Assign) (S : Finset Assign) (x : Assign) :
    Finset (Finset Assign) :=
  by
    classical
    exact H.conflicts.filter (fun C => x ∈ C ∧ C.erase x ⊆ S)

/-- Tape support for a child `y ∈ S`: radius-`cal.t` incidence ball in `incGraph H H.conflicts S`. -/
noncomputable def childSupp (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (S : Finset Assign) (y : Assign) : Finset Assign :=
  incAssignBall H H.conflicts S y cal.t

/-- Tape support for testing vacancy of resource `w` in `S`. -/
noncomputable def resGroupSupp (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (S : Finset Assign) (w : Res) : Finset Assign :=
  (S.filter (fun y => w ∈ H.res y)).biUnion (fun y => childSupp H cal S y)

/-- Tape support for testing virtual conflict `C` at root `x`. -/
noncomputable def confGroupSupp (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (S : Finset Assign) (x : Assign) (C : Finset Assign) : Finset Assign :=
  (C.erase x).biUnion (fun y => childSupp H cal S y)

/-- Combined tape support for virtual root `x` at job `v`. -/
noncomputable def rootSupp (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (v : Res)
    (S : Finset Assign) (x : Assign) : Finset Assign :=
  ((H.res x).erase v).biUnion (fun w => resGroupSupp H cal S w) ∪
    (virtConfs H S x).biUnion (fun C => confGroupSupp H cal S x C)

/-- Basic membership properties of a surviving root `x ∈ survRoots H cal v s r`. -/
lemma survRoots_spec {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {v : Res}
    {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r) :
    x ∈ H.assignsAt v ∧ r x = true ∧ s x = false ∧ x ∉ S ∧
    x ∈ sampleFinset (unionSample s r) ∧
    ¬ OnShortIncCycle H H.conflicts (sampleFinset (unionSample s r)) cal.T' x ∧
    (∀ C ∈ H.conflicts, C ⊆ sampleFinset (unionSample s r) → x ∈ C →
      ¬ FactorOnShortIncCycle H H.conflicts (sampleFinset (unionSample s r)) cal.T' (Sum.inr C)) := by
  classical
  rcases Finset.mem_sdiff.1 hx with ⟨hfilt, hnotbad⟩
  rcases Finset.mem_filter.1 hfilt with ⟨hxv, hrx, hsx⟩
  have hx_not_S : x ∉ S := fun hxS => by
    have hsm : s x = true := (Finset.mem_filter.1 (hS hxS)).2
    rw [hsx] at hsm
    exact Bool.false_ne_true hsm
  have hu_x : unionSample s r x = true := by simp [unionSample, hrx]
  have hx_U : x ∈ sampleFinset (unionSample s r) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ x, hu_x⟩
  have hnb : ¬ (OnShortIncCycle H H.conflicts (sampleFinset (unionSample s r)) cal.T' x ∨
      ∃ C ∈ H.conflicts, C ⊆ sampleFinset (unionSample s r) ∧ x ∈ C ∧
        FactorOnShortIncCycle H H.conflicts (sampleFinset (unionSample s r)) cal.T' (Sum.inr C)) := by
    intro hbad
    apply hnotbad
    exact Finset.mem_filter.2 ⟨hxv, hu_x, hbad⟩
  push Not at hnb
  exact ⟨hxv, hrx, hsx, hx_not_S, hx_U, hnb.1, hnb.2⟩

lemma virtConf_subset_union {H : MatchingHostSpec Res Assign} {S : Finset Assign}
    {s r : Assign → Bool} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hxU : x ∈ sampleFinset (unionSample s r))
    {C : Finset Assign} (hC : C ∈ virtConfs H S x) :
    C ∈ H.conflicts ∧ x ∈ C ∧ C.erase x ⊆ S ∧ C ⊆ sampleFinset (unionSample s r) := by
  classical
  rcases Finset.mem_filter.1 hC with ⟨hCm, hxC, hsubS⟩
  refine ⟨hCm, hxC, hsubS, ?_⟩
  intro y hyC
  by_cases hyx : y = x
  · exact hyx ▸ hxU
  · exact sampleFinset_subset_union s r (hS (hsubS (Finset.mem_erase.2 ⟨hyx, hyC⟩)))

lemma childSupp_walk {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {S : Finset Assign} {y z : Assign} (hz : z ∈ childSupp H cal S y) :
    z ∈ S ∧ ∃ p : (incGraph H H.conflicts S).Walk (Sum.inl y) (Sum.inl z), p.length ≤ cal.t := by
  classical
  exact Finset.mem_filter.1 hz

lemma resGroupSupp_walk {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {S : Finset Assign} {w : Res} {z : Assign} (hz : z ∈ resGroupSupp H cal S w) :
    z ∈ S ∧ ∃ p : (incGraph H H.conflicts S).Walk (Sum.inr (Sum.inl w)) (Sum.inl z),
      p.length ≤ cal.t + 1 := by
  classical
  rcases Finset.mem_biUnion.1 hz with ⟨y, hy, hzy⟩
  rcases Finset.mem_filter.1 hy with ⟨hyS, hwy⟩
  rcases childSupp_walk hzy with ⟨hzS, p, hp⟩
  have hadj : (incGraph H H.conflicts S).Adj (Sum.inr (Sum.inl w)) (Sum.inl y) := ⟨hyS, hwy⟩
  exact ⟨hzS, SimpleGraph.Walk.cons hadj p, by simp; omega⟩

end VirtualInspectionDefs

section FiveDisjointTapeCases

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Two distinct counted conflicts at a surviving root `x` have disjoint petals (otherwise
a 4-cycle passes through `x` in the union incidence graph). -/
lemma virtConfs_disjoint_petals {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    {C₁ C₂ : Finset Assign} (hC₁ : C₁ ∈ virtConfs H S x) (hC₂ : C₂ ∈ virtConfs H S x)
    (hne : C₁ ≠ C₂) :
    Disjoint (C₁.erase x) (C₂.erase x) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have hspec := survRoots_spec hS hx
  have hC₁s := virtConf_subset_union hS hspec.2.2.2.2.1 hC₁
  have hC₂s := virtConf_subset_union hS hspec.2.2.2.2.1 hC₂
  set U := sampleFinset (unionSample s r)
  have hyU : y ∈ U := sampleFinset_subset_union s r (hS (hC₁s.2.2.1 hy₁))
  have hyC₁ : y ∈ C₁ := (Finset.mem_erase.1 hy₁).2
  have hyC₂ : y ∈ C₂ := (Finset.mem_erase.1 hy₂).2
  have hyx : y ≠ x := (Finset.mem_erase.1 hy₁).1
  have hxU : x ∈ U := hspec.2.2.2.2.1
  let G := incGraph H H.conflicts U
  have h1 : G.Adj (Sum.inl x) (Sum.inr (Sum.inr C₁)) := ⟨hxU, hC₁s.1, hC₁s.2.2.2, hC₁s.2.1⟩
  have h2 : G.Adj (Sum.inr (Sum.inr C₁)) (Sum.inl y) := ⟨hyU, hC₁s.1, hC₁s.2.2.2, hyC₁⟩
  have h3 : G.Adj (Sum.inl y) (Sum.inr (Sum.inr C₂)) := ⟨hyU, hC₂s.1, hC₂s.2.2.2, hyC₂⟩
  have h4 : G.Adj (Sum.inr (Sum.inr C₂)) (Sum.inl x) := ⟨hxU, hC₂s.1, hC₂s.2.2.2, hC₂s.2.1⟩
  let P : G.Walk (Sum.inr (Sum.inr C₁)) (Sum.inl x) :=
    SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 .nil))
  have hP_path : P.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by simp, by simp [hne], by simp⟩, ⟨by simp, by simp [hyx]⟩, by simp⟩
  have hcyc : (SimpleGraph.Walk.cons h1 P).IsCycle :=
    isCycle_cons_of_isPath h1 hP_path (by simp [P])
  have hlen : (SimpleGraph.Walk.cons h1 P).length ≤ cal.T' := by
    simp only [P, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    dsimp [MetaCalendar.T']
    omega
  exact hspec.2.2.2.2.2.1 ⟨hxU, SimpleGraph.Walk.cons h1 P, hcyc, hlen⟩

/-- **Case 1**: Within one surviving root `x`, distinct non-job resources have disjoint tape supports. -/
lemma disjoint_resGroupSupp {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    {w₁ w₂ : Res} (hw₁ : w₁ ∈ (H.res x).erase v) (hw₂ : w₂ ∈ (H.res x).erase v)
    (hne : w₁ ≠ w₂) :
    Disjoint (resGroupSupp H cal S w₁) (resGroupSupp H cal S w₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hspec := survRoots_spec hS hx
  set U := sampleFinset (unionSample s r)
  have hSU : S ⊆ U := hS.trans (sampleFinset_subset_union s r)
  rcases resGroupSupp_walk hz₁ with ⟨_, p₁, hp₁⟩
  rcases resGroupSupp_walk hz₂ with ⟨_, p₂, hp₂⟩
  let q := (p₁.append p₂.reverse).bypass
  have hq_path : q.IsPath := (p₁.append p₂.reverse).bypass_isPath
  have hq_len : q.length ≤ 2 * cal.t + 2 := by
    have h1 := (p₁.append p₂.reverse).length_bypass_le_length
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
    dsimp only [q]
    omega
  have hq_not_x : Sum.inl x ∉ q.support := by
    intro hmem
    have hmem' := (p₁.append p₂.reverse).support_bypass_subset_support hmem
    exact not_mem_incWalk_support_inl hspec.2.2.2.1 (p₁.append p₂.reverse) (by simp) hmem'
  let qU := liftIncWalk H H.conflicts hSU q
  have hqU_path : qU.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, liftIncWalk_support]
    exact hq_path.support_nodup
  have hqU_not_x : Sum.inl x ∉ qU.support := by
    rw [liftIncWalk_support]; exact hq_not_x
  have hqU_ge1 : 1 ≤ qU.length :=
    walk_length_pos_of_ne qU (by intro h; injection h with h1; injection h1 with h2; exact hne h2)
  have hxa : (incGraph H H.conflicts U).Adj (Sum.inl x) (Sum.inr (Sum.inl w₁)) :=
    ⟨hspec.2.2.2.2.1, (Finset.mem_erase.1 hw₁).2⟩
  have hbx : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inl w₂)) (Sum.inl x) :=
    ⟨hspec.2.2.2.2.1, (Finset.mem_erase.1 hw₂).2⟩
  let P := qU.concat hbx
  have hP_path : P.IsPath := isPath_concat_of_notMem hqU_path hbx hqU_not_x
  have hcyc : (SimpleGraph.Walk.cons hxa P).IsCycle :=
    isCycle_cons_of_isPath hxa hP_path (by simp [P]; omega)
  have hlen : (SimpleGraph.Walk.cons hxa P).length ≤ cal.T' := by
    have hqU_len : qU.length = q.length := liftIncWalk_length H H.conflicts hSU q
    simp only [P, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hqU_len]
    dsimp [MetaCalendar.T']
    omega
  exact hspec.2.2.2.2.2.1 ⟨hspec.2.2.2.2.1, SimpleGraph.Walk.cons hxa P, hcyc, hlen⟩

/-- **Case 2**: Within one surviving root `x`, a non-job resource and a child of a virtual conflict
have disjoint tape supports. -/
lemma disjoint_resGroupSupp_childSupp {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    {w : Res} (hw : w ∈ (H.res x).erase v)
    {C : Finset Assign} (hC : C ∈ virtConfs H S x)
    {y : Assign} (hy : y ∈ C.erase x) :
    Disjoint (resGroupSupp H cal S w) (childSupp H cal S y) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hspec := survRoots_spec hS hx
  have hCs := virtConf_subset_union hS hspec.2.2.2.2.1 hC
  set U := sampleFinset (unionSample s r)
  have hSU : S ⊆ U := hS.trans (sampleFinset_subset_union s r)
  have hC_not_S : ¬ C ⊆ S := fun hsub => hspec.2.2.2.1 (hsub hCs.2.1)
  rcases resGroupSupp_walk hz₁ with ⟨_, p₁, hp₁⟩
  rcases childSupp_walk hz₂ with ⟨_, p₂, hp₂⟩
  let q := (p₁.append p₂.reverse).bypass
  have hq_path : q.IsPath := (p₁.append p₂.reverse).bypass_isPath
  have hq_len : q.length ≤ 2 * cal.t + 1 := by
    have h1 := (p₁.append p₂.reverse).length_bypass_le_length
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
    dsimp only [q]
    omega
  have hq_not_x : Sum.inl x ∉ q.support := fun hm =>
    not_mem_incWalk_support_inl hspec.2.2.2.1 (p₁.append p₂.reverse) (by simp)
      ((p₁.append p₂.reverse).support_bypass_subset_support hm)
  have hq_not_C : Sum.inr (Sum.inr C) ∉ q.support := fun hm =>
    not_mem_incWalk_support_conf hC_not_S (p₁.append p₂.reverse) (by simp)
      ((p₁.append p₂.reverse).support_bypass_subset_support hm)
  let qU := liftIncWalk H H.conflicts hSU q
  have hqU_path : qU.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, liftIncWalk_support]; exact hq_path.support_nodup
  have hqU_not_x : Sum.inl x ∉ qU.support := by rw [liftIncWalk_support]; exact hq_not_x
  have hqU_not_C : Sum.inr (Sum.inr C) ∉ qU.support := by rw [liftIncWalk_support]; exact hq_not_C
  have hxU : x ∈ U := hspec.2.2.2.2.1
  have hyU : y ∈ U := hSU (hCs.2.2.1 hy)
  have hxw : (incGraph H H.conflicts U).Adj (Sum.inl x) (Sum.inr (Sum.inl w)) :=
    ⟨hxU, (Finset.mem_erase.1 hw).2⟩
  have hyC : (incGraph H H.conflicts U).Adj (Sum.inl y) (Sum.inr (Sum.inr C)) :=
    ⟨hyU, hCs.1, hCs.2.2.2, (Finset.mem_erase.1 hy).2⟩
  have hCx : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inr C)) (Sum.inl x) :=
    ⟨hxU, hCs.1, hCs.2.2.2, hCs.2.1⟩
  let P₁ := qU.concat hyC
  have hP₁_path : P₁.IsPath := isPath_concat_of_notMem hqU_path hyC hqU_not_C
  have hx_not_P₁ : Sum.inl x ∉ P₁.support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hqU_not_x h
    · simp at h
  let P := P₁.concat hCx
  have hP_path : P.IsPath := isPath_concat_of_notMem hP₁_path hCx hx_not_P₁
  have hcyc : (SimpleGraph.Walk.cons hxw P).IsCycle :=
    isCycle_cons_of_isPath hxw hP_path (by simp [P, P₁])
  have hlen : (SimpleGraph.Walk.cons hxw P).length ≤ cal.T' := by
    have hqU_len : qU.length = q.length := liftIncWalk_length H H.conflicts hSU q
    simp only [P, P₁, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hqU_len]
    dsimp [MetaCalendar.T']
    omega
  exact hspec.2.2.2.2.2.1 ⟨hxU, SimpleGraph.Walk.cons hxw P, hcyc, hlen⟩

/-- **Case 3**: Within one virtual conflict `C ∈ virtConfs H S x`, distinct children
`y₁ ≠ y₂ ∈ C.erase x` have disjoint tape supports (closing at `C` gives a circuit through `C`). -/
lemma disjoint_childSupp_same_conf {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    {C : Finset Assign} (hC : C ∈ virtConfs H S x)
    {y₁ y₂ : Assign} (hy₁ : y₁ ∈ C.erase x) (hy₂ : y₂ ∈ C.erase x) (hne : y₁ ≠ y₂) :
    Disjoint (childSupp H cal S y₁) (childSupp H cal S y₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hspec := survRoots_spec hS hx
  have hCs := virtConf_subset_union hS hspec.2.2.2.2.1 hC
  set U := sampleFinset (unionSample s r)
  have hSU : S ⊆ U := hS.trans (sampleFinset_subset_union s r)
  have hC_not_S : ¬ C ⊆ S := fun hsub => hspec.2.2.2.1 (hsub hCs.2.1)
  rcases childSupp_walk hz₁ with ⟨_, p₁, hp₁⟩
  rcases childSupp_walk hz₂ with ⟨_, p₂, hp₂⟩
  let q := (p₁.append p₂.reverse).bypass
  have hq_path : q.IsPath := (p₁.append p₂.reverse).bypass_isPath
  have hq_len : q.length ≤ 2 * cal.t := by
    have h1 := (p₁.append p₂.reverse).length_bypass_le_length
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
    dsimp only [q]
    omega
  have hq_not_C : Sum.inr (Sum.inr C) ∉ q.support := fun hm =>
    not_mem_incWalk_support_conf hC_not_S (p₁.append p₂.reverse) (by simp)
      ((p₁.append p₂.reverse).support_bypass_subset_support hm)
  let qU := liftIncWalk H H.conflicts hSU q
  have hqU_path : qU.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, liftIncWalk_support]; exact hq_path.support_nodup
  have hqU_not_C : Sum.inr (Sum.inr C) ∉ qU.support := by rw [liftIncWalk_support]; exact hq_not_C
  have hqU_ge1 : 1 ≤ qU.length :=
    walk_length_pos_of_ne qU (by intro h; injection h with h1; exact hne h1)
  have hCy₁ : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inr C)) (Sum.inl y₁) :=
    ⟨hSU (hCs.2.2.1 hy₁), hCs.1, hCs.2.2.2, (Finset.mem_erase.1 hy₁).2⟩
  have hy₂C : (incGraph H H.conflicts U).Adj (Sum.inl y₂) (Sum.inr (Sum.inr C)) :=
    ⟨hSU (hCs.2.2.1 hy₂), hCs.1, hCs.2.2.2, (Finset.mem_erase.1 hy₂).2⟩
  let P := qU.concat hy₂C
  have hP_path : P.IsPath := isPath_concat_of_notMem hqU_path hy₂C hqU_not_C
  have hcyc : (SimpleGraph.Walk.cons hCy₁ P).IsCycle :=
    isCycle_cons_of_isPath hCy₁ hP_path (by simp [P]; omega)
  have hlen : (SimpleGraph.Walk.cons hCy₁ P).length ≤ cal.T' := by
    have hqU_len : qU.length = q.length := liftIncWalk_length H H.conflicts hSU q
    simp only [P, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hqU_len]
    dsimp [MetaCalendar.T']
    omega
  exact hspec.2.2.2.2.2.2 C hCs.1 hCs.2.2.2 hCs.2.1 ⟨SimpleGraph.Walk.cons hCy₁ P, hcyc, hlen⟩

/-- **Case 4**: Within one surviving root `x`, distinct virtual conflicts `C₁ ≠ C₂` have disjoint
tape supports. -/
lemma disjoint_confGroupSupp_same_root {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    {C₁ C₂ : Finset Assign} (hC₁ : C₁ ∈ virtConfs H S x) (hC₂ : C₂ ∈ virtConfs H S x)
    (hne : C₁ ≠ C₂) :
    Disjoint (confGroupSupp H cal S x C₁) (confGroupSupp H cal S x C₂) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_biUnion.1 hz₁ with ⟨y₁, hy₁, hzy₁⟩
  rcases Finset.mem_biUnion.1 hz₂ with ⟨y₂, hy₂, hzy₂⟩
  have hspec := survRoots_spec hS hx
  have hC₁s := virtConf_subset_union hS hspec.2.2.2.2.1 hC₁
  have hC₂s := virtConf_subset_union hS hspec.2.2.2.2.1 hC₂
  set U := sampleFinset (unionSample s r)
  have hSU : S ⊆ U := hS.trans (sampleFinset_subset_union s r)
  have hC₁_not_S : ¬ C₁ ⊆ S := fun hsub => hspec.2.2.2.1 (hsub hC₁s.2.1)
  have hC₂_not_S : ¬ C₂ ⊆ S := fun hsub => hspec.2.2.2.1 (hsub hC₂s.2.1)
  rcases childSupp_walk hzy₁ with ⟨_, p₁, hp₁⟩
  rcases childSupp_walk hzy₂ with ⟨_, p₂, hp₂⟩
  let q := (p₁.append p₂.reverse).bypass
  have hq_path : q.IsPath := (p₁.append p₂.reverse).bypass_isPath
  have hq_len : q.length ≤ 2 * cal.t := by
    have h1 := (p₁.append p₂.reverse).length_bypass_le_length
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
    dsimp only [q]
    omega
  have hq_not_x : Sum.inl x ∉ q.support := fun hm =>
    not_mem_incWalk_support_inl hspec.2.2.2.1 (p₁.append p₂.reverse)
      (by intro h; injection h with h; exact (Finset.mem_erase.1 hy₁).1 h)
      ((p₁.append p₂.reverse).support_bypass_subset_support hm)
  have hq_not_C₁ : Sum.inr (Sum.inr C₁) ∉ q.support := fun hm =>
    not_mem_incWalk_support_conf hC₁_not_S (p₁.append p₂.reverse) (by simp)
      ((p₁.append p₂.reverse).support_bypass_subset_support hm)
  have hq_not_C₂ : Sum.inr (Sum.inr C₂) ∉ q.support := fun hm =>
    not_mem_incWalk_support_conf hC₂_not_S (p₁.append p₂.reverse) (by simp)
      ((p₁.append p₂.reverse).support_bypass_subset_support hm)
  let qU := liftIncWalk H H.conflicts hSU q
  have hqU_path : qU.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, liftIncWalk_support]; exact hq_path.support_nodup
  have hqU_not_x : Sum.inl x ∉ qU.support := by rw [liftIncWalk_support]; exact hq_not_x
  have hqU_not_C₁ : Sum.inr (Sum.inr C₁) ∉ qU.support := by rw [liftIncWalk_support]; exact hq_not_C₁
  have hqU_not_C₂ : Sum.inr (Sum.inr C₂) ∉ qU.support := by rw [liftIncWalk_support]; exact hq_not_C₂
  have hxU : x ∈ U := hspec.2.2.2.2.1
  have hxC₁ : (incGraph H H.conflicts U).Adj (Sum.inl x) (Sum.inr (Sum.inr C₁)) :=
    ⟨hxU, hC₁s.1, hC₁s.2.2.2, hC₁s.2.1⟩
  have hC₁y₁ : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inr C₁)) (Sum.inl y₁) :=
    ⟨hSU (hC₁s.2.2.1 hy₁), hC₁s.1, hC₁s.2.2.2, (Finset.mem_erase.1 hy₁).2⟩
  have hy₂C₂ : (incGraph H H.conflicts U).Adj (Sum.inl y₂) (Sum.inr (Sum.inr C₂)) :=
    ⟨hSU (hC₂s.2.2.1 hy₂), hC₂s.1, hC₂s.2.2.2, (Finset.mem_erase.1 hy₂).2⟩
  have hC₂x : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inr C₂)) (Sum.inl x) :=
    ⟨hxU, hC₂s.1, hC₂s.2.2.2, hC₂s.2.1⟩
  let P₁ := SimpleGraph.Walk.cons hC₁y₁ qU
  have hP₁_path : P₁.IsPath := isPath_cons_of_notMem hqU_path hC₁y₁ hqU_not_C₁
  have hC₂_not_P₁ : Sum.inr (Sum.inr C₂) ∉ P₁.support := by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (h | h)
    · simp [hne.symm] at h
    · exact hqU_not_C₂ h
  let P₂ := P₁.concat hy₂C₂
  have hP₂_path : P₂.IsPath := isPath_concat_of_notMem hP₁_path hy₂C₂ hC₂_not_P₁
  have hx_not_P₂ : Sum.inl x ∉ P₂.support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
      SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro ((h | h) | h)
    · simp at h
    · exact hqU_not_x h
    · simp at h
  let P := P₂.concat hC₂x
  have hP_path : P.IsPath := isPath_concat_of_notMem hP₂_path hC₂x hx_not_P₂
  have hcyc : (SimpleGraph.Walk.cons hxC₁ P).IsCycle :=
    isCycle_cons_of_isPath hxC₁ hP_path (by simp [P, P₂, P₁])
  have hlen : (SimpleGraph.Walk.cons hxC₁ P).length ≤ cal.T' := by
    have hqU_len : qU.length = q.length := liftIncWalk_length H H.conflicts hSU q
    simp only [P, P₂, P₁, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hqU_len]
    dsimp [MetaCalendar.T']
    omega
  exact hspec.2.2.2.2.2.1 ⟨hxU, SimpleGraph.Walk.cons hxC₁ P, hcyc, hlen⟩

/-- Helper extracting the non-job first factor `f ≠ Sum.inr (Sum.inl v)` and walk
`W : f ⟶ Sum.inl z` of length `≤ cal.t + 1` in the union graph whose support misses every
assignment outside `S`. -/
private lemma rootSupp_exit_walk {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    {z : Assign} (hz : z ∈ rootSupp H cal v S x) :
    let U := sampleFinset (unionSample s r)
    ∃ (f : IncNode Res Assign),
      (incGraph H H.conflicts U).Adj (Sum.inl x) f ∧
      ∃ (W : (incGraph H H.conflicts U).Walk f (Sum.inl z)),
        f ≠ Sum.inr (Sum.inl v) ∧
        W.length ≤ cal.t + 1 ∧
        ∀ a : Assign, a ∉ S → Sum.inl a ∉ W.support := by
  classical
  intro U
  have hspec := survRoots_spec hS hx
  have hSU : S ⊆ U := hS.trans (sampleFinset_subset_union s r)
  rcases Finset.mem_union.1 hz with hres | hconf
  · rcases Finset.mem_biUnion.1 hres with ⟨w, hw, hzw⟩
    rcases resGroupSupp_walk hzw with ⟨_, p, hp⟩
    refine ⟨Sum.inr (Sum.inl w), ⟨hspec.2.2.2.2.1, (Finset.mem_erase.1 hw).2⟩,
      liftIncWalk H H.conflicts hSU p, ?_, ?_, ?_⟩
    · intro heq
      injection heq with h1
      injection h1 with h2
      exact (Finset.mem_erase.1 hw).1 h2
    · rw [liftIncWalk_length]; exact hp
    · intro a ha hm
      rw [liftIncWalk_support] at hm
      exact not_mem_incWalk_support_inl ha p (by simp) hm
  · rcases Finset.mem_biUnion.1 hconf with ⟨C, hC, hzC⟩
    rcases Finset.mem_biUnion.1 hzC with ⟨y, hy, hzy⟩
    have hCs := virtConf_subset_union hS hspec.2.2.2.2.1 hC
    rcases childSupp_walk hzy with ⟨_, p, hp⟩
    have hCy : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inr C)) (Sum.inl y) :=
      ⟨hSU (hCs.2.2.1 hy), hCs.1, hCs.2.2.2, (Finset.mem_erase.1 hy).2⟩
    refine ⟨Sum.inr (Sum.inr C), ⟨hspec.2.2.2.2.1, hCs.1, hCs.2.2.2, hCs.2.1⟩,
      SimpleGraph.Walk.cons hCy (liftIncWalk H H.conflicts hSU p), by simp, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.length_cons, liftIncWalk_length]; omega
    · intro a ha hm
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
      rcases hm with h1 | h2
      · simp at h1
      · rw [liftIncWalk_support] at h2
        have hay : (Sum.inl y : IncNode Res Assign) ≠ Sum.inl a := fun h => by
          injection h with h'; exact ha (h' ▸ hCs.2.2.1 hy)
        exact not_mem_incWalk_support_inl ha p hay h2

/-- **Case 5**: Distinct surviving roots `x₁ ≠ x₂ ∈ survRoots H cal v s r` have disjoint
tape supports. -/
lemma disjoint_rootSupp {H : MatchingHostSpec Res Assign} {cal : MetaCalendar}
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x₁ x₂ : Assign} (hx₁ : x₁ ∈ survRoots H cal v s r) (hx₂ : x₂ ∈ survRoots H cal v s r)
    (hne : x₁ ≠ x₂) :
    Disjoint (rootSupp H cal v S x₁) (rootSupp H cal v S x₂) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hspec₁ := survRoots_spec hS hx₁
  have hspec₂ := survRoots_spec hS hx₂
  set U := sampleFinset (unionSample s r)
  obtain ⟨f₁, hxf₁, W₁, hf₁v, hW₁_len, hW₁_miss⟩ := rootSupp_exit_walk hS hx₁ hz₁
  obtain ⟨f₂, hxf₂, W₂, hf₂v, hW₂_len, hW₂_miss⟩ := rootSupp_exit_walk hS hx₂ hz₂
  have hx₁v : (incGraph H H.conflicts U).Adj (Sum.inr (Sum.inl v)) (Sum.inl x₁) :=
    ⟨hspec₁.2.2.2.2.1, (Finset.mem_filter.1 hspec₁.1).2⟩
  have hx₂v : (incGraph H H.conflicts U).Adj (Sum.inl x₂) (Sum.inr (Sum.inl v)) :=
    ⟨hspec₂.2.2.2.2.1, (Finset.mem_filter.1 hspec₂.1).2⟩
  -- Subcase 5a: `W₁` visits `Sum.inr (Sum.inl v)`
  by_cases hv₁ : Sum.inr (Sum.inl v) ∈ W₁.support
  · let q := (W₁.takeUntil (Sum.inr (Sum.inl v)) hv₁).bypass
    have hq_path : q.IsPath := (W₁.takeUntil (Sum.inr (Sum.inl v)) hv₁).bypass_isPath
    have hq_len : q.length ≤ cal.t + 1 :=
      (W₁.takeUntil (Sum.inr (Sum.inl v)) hv₁).length_bypass_le_length.trans
        ((W₁.length_takeUntil_le_length hv₁).trans hW₁_len)
    have hq_not_x₁ : Sum.inl x₁ ∉ q.support := fun hm =>
      hW₁_miss x₁ hspec₁.2.2.2.1
        (W₁.support_takeUntil_subset_support hv₁
          ((W₁.takeUntil (Sum.inr (Sum.inl v)) hv₁).support_bypass_subset_support hm))
    have hq_ge1 : 1 ≤ q.length := walk_length_pos_of_ne q hf₁v
    let P := q.concat hx₁v
    have hP_path : P.IsPath := isPath_concat_of_notMem hq_path hx₁v hq_not_x₁
    have hcyc : (SimpleGraph.Walk.cons hxf₁ P).IsCycle :=
      isCycle_cons_of_isPath hxf₁ hP_path (by simp [P]; omega)
    have hlen : (SimpleGraph.Walk.cons hxf₁ P).length ≤ cal.T' := by
      simp only [P, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
      dsimp [MetaCalendar.T']; omega
    exact hspec₁.2.2.2.2.2.1 ⟨hspec₁.2.2.2.2.1, SimpleGraph.Walk.cons hxf₁ P, hcyc, hlen⟩
  -- Subcase 5a': `W₂` visits `Sum.inr (Sum.inl v)`
  by_cases hv₂ : Sum.inr (Sum.inl v) ∈ W₂.support
  · let q := (W₂.takeUntil (Sum.inr (Sum.inl v)) hv₂).bypass
    have hq_path : q.IsPath := (W₂.takeUntil (Sum.inr (Sum.inl v)) hv₂).bypass_isPath
    have hq_len : q.length ≤ cal.t + 1 :=
      (W₂.takeUntil (Sum.inr (Sum.inl v)) hv₂).length_bypass_le_length.trans
        ((W₂.length_takeUntil_le_length hv₂).trans hW₂_len)
    have hq_not_x₂ : Sum.inl x₂ ∉ q.support := fun hm =>
      hW₂_miss x₂ hspec₂.2.2.2.1
        (W₂.support_takeUntil_subset_support hv₂
          ((W₂.takeUntil (Sum.inr (Sum.inl v)) hv₂).support_bypass_subset_support hm))
    have hq_ge1 : 1 ≤ q.length := walk_length_pos_of_ne q hf₂v
    let P := q.concat hx₂v.symm
    have hP_path : P.IsPath := isPath_concat_of_notMem hq_path hx₂v.symm hq_not_x₂
    have hcyc : (SimpleGraph.Walk.cons hxf₂ P).IsCycle :=
      isCycle_cons_of_isPath hxf₂ hP_path (by simp [P]; omega)
    have hlen : (SimpleGraph.Walk.cons hxf₂ P).length ≤ cal.T' := by
      simp only [P, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
      dsimp [MetaCalendar.T']; omega
    exact hspec₂.2.2.2.2.2.1 ⟨hspec₂.2.2.2.2.1, SimpleGraph.Walk.cons hxf₂ P, hcyc, hlen⟩
  -- Subcase 5b: neither `W₁` nor `W₂` visits `Sum.inr (Sum.inl v)`; close through job `v`
  let q := (W₁.append W₂.reverse).bypass
  have hq_path : q.IsPath := (W₁.append W₂.reverse).bypass_isPath
  have hq_len : q.length ≤ 2 * cal.t + 2 := by
    have h1 := (W₁.append W₂.reverse).length_bypass_le_length
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
    dsimp only [q]
    omega
  have hq_sub : ∀ u ∈ q.support, u ∈ W₁.support ∨ u ∈ W₂.support := by
    intro u hu
    have hmem := (W₁.append W₂.reverse).support_bypass_subset_support hu
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hmem
    exact hmem
  have hq_not_x₁ : Sum.inl x₁ ∉ q.support := fun hm =>
    (hq_sub _ hm).elim (hW₁_miss x₁ hspec₁.2.2.2.1) (hW₂_miss x₁ hspec₁.2.2.2.1)
  have hq_not_x₂ : Sum.inl x₂ ∉ q.support := fun hm =>
    (hq_sub _ hm).elim (hW₁_miss x₂ hspec₂.2.2.2.1) (hW₂_miss x₂ hspec₂.2.2.2.1)
  have hq_not_v : Sum.inr (Sum.inl v) ∉ q.support := fun hm =>
    (hq_sub _ hm).elim hv₁ hv₂
  let P₁ := q.concat hxf₂.symm
  have hP₁_path : P₁.IsPath := isPath_concat_of_notMem hq_path hxf₂.symm hq_not_x₂
  have hv_not_P₁ : Sum.inr (Sum.inl v) ∉ P₁.support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hq_not_v h
    · simp at h
  let P₂ := P₁.concat hx₂v
  have hP₂_path : P₂.IsPath := isPath_concat_of_notMem hP₁_path hx₂v hv_not_P₁
  have hx₁_not_P₂ : Sum.inl x₁ ∉ P₂.support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro ((h | h) | h)
    · exact hq_not_x₁ h
    · simp [hne] at h
    · simp at h
  let P := P₂.concat hx₁v
  have hP_path : P.IsPath := isPath_concat_of_notMem hP₂_path hx₁v hx₁_not_P₂
  have hcyc : (SimpleGraph.Walk.cons hxf₁ P).IsCycle :=
    isCycle_cons_of_isPath hxf₁ hP_path (by simp [P, P₂, P₁])
  have hlen : (SimpleGraph.Walk.cons hxf₁ P).length ≤ cal.T' := by
    simp only [P, P₂, P₁, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
    dsimp [MetaCalendar.T']; omega
  exact hspec₁.2.2.2.2.2.1 ⟨hspec₁.2.2.2.2.1, SimpleGraph.Walk.cons hxf₁ P, hcyc, hlen⟩

end FiveDisjointTapeCases

section DeterministicSafety

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Deterministic safety implication: if `M ⊆ S` is conflict-free, `x ∈ H.assignsAt v`,
every non-job resource `w ∈ (H.res x).erase v` is uncovered by `M`, and every conflict
`C ∈ virtConfs H S x` has some child `y ∈ C.erase x` outside `M`, then `x ∈ H.safeChoices M v`. -/
lemma mem_safeChoices_of_root_tests {H : MatchingHostSpec Res Assign}
    {v : Res} {S M : Finset Assign} (hMS : M ⊆ S) (hCF : H.IsConflictFree M)
    {x : Assign} (hxv : x ∈ H.assignsAt v)
    (hres : ∀ w ∈ (H.res x).erase v, ∀ y ∈ S.filter (fun y => w ∈ H.res y), y ∉ M)
    (hconf : ∀ C ∈ virtConfs H S x, ∃ y ∈ C.erase x, y ∉ M) :
    x ∈ H.safeChoices M v := by
  classical
  refine Finset.mem_filter.2 ⟨hxv, ?_, ?_⟩
  · -- `H.IsMatching (insert x (H.removeJob M v))`
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | haM <;> rcases Finset.mem_insert.1 hb with rfl | hbM
    · exact absurd rfl hab
    · rcases Finset.mem_filter.1 hbM with ⟨hb_in_M, hvb⟩
      rw [Finset.disjoint_left]
      intro w hwa hwb
      have hwv : w ≠ v := fun h => hvb (h ▸ hwb)
      exact hres w (Finset.mem_erase.2 ⟨hwv, hwa⟩) b (Finset.mem_filter.2 ⟨hMS hb_in_M, hwb⟩) hb_in_M
    · rcases Finset.mem_filter.1 haM with ⟨ha_in_M, hva⟩
      rw [Finset.disjoint_left]
      intro w hwa hwb
      have hwv : w ≠ v := fun h => hva (h ▸ hwa)
      exact hres w (Finset.mem_erase.2 ⟨hwv, hwb⟩) a (Finset.mem_filter.2 ⟨hMS ha_in_M, hwa⟩) ha_in_M
    · exact hCF.1 a (Finset.mem_filter.1 haM).1 b (Finset.mem_filter.1 hbM).1 hab
  · -- `∀ C ∈ H.conflicts, ¬ C ⊆ insert x (H.removeJob M v)`
    intro C hC hCsub
    by_cases hxC : x ∈ C
    · have hCer_M : C.erase x ⊆ M := by
        intro y hy
        rcases Finset.mem_erase.1 hy with ⟨hyx, hyC⟩
        rcases Finset.mem_insert.1 (hCsub hyC) with rfl | hyrem
        · exact absurd rfl hyx
        · exact (Finset.mem_filter.1 hyrem).1
      have hCv : C ∈ virtConfs H S x :=
        Finset.mem_filter.2 ⟨hC, hxC, hCer_M.trans hMS⟩
      rcases hconf C hCv with ⟨y, hyC, hyM⟩
      exact hyM (hCer_M hyC)
    · apply hCF.2 C hC
      intro y hyC
      rcases Finset.mem_insert.1 (hCsub hyC) with rfl | hyrem
      · exact absurd hyC hxC
      · exact (Finset.mem_filter.1 hyrem).1

end DeterministicSafety

end CFJM.Legality
