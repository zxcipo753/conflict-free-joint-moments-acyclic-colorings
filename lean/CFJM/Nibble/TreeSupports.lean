import CFJM.Nibble.Basic

/-! # Branch supports and coordinate dependence in the pruned incidence graph -/

namespace CFJM.Nibble

open scoped BigOperators
open CFJM.SpecGate CFJM.ProbTools CFJM.Contracts

noncomputable section

section Walks

variable {W : Type*} {H : SimpleGraph W}
open SimpleGraph.Walk

/-- Vertices reached in at most `r` steps without visiting `bad`, including at either end. -/
def ReachAvoid (H : SimpleGraph W) (u bad : W) (r : ℕ) (z : W) : Prop :=
  ∃ p : H.Walk u z, p.length ≤ r ∧ bad ∉ p.support

theorem reachAvoid_self {u bad : W} {r : ℕ} (hu : u ≠ bad) : ReachAvoid H u bad r u :=
  ⟨.nil, Nat.zero_le _, by simpa using Ne.symm hu⟩

theorem reachAvoid_mono {u bad z : W} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hz : ReachAvoid H u bad r₁ z) : ReachAvoid H u bad r₂ z := by
  obtain ⟨p, hp, hb⟩ := hz
  exact ⟨p, hp.trans hr, hb⟩

theorem reachAvoid_step {u v bad z : W} {r : ℕ} (ha : H.Adj u v) (hu : u ≠ bad)
    (hz : ReachAvoid H v bad r z) : ReachAvoid H u bad (r + 1) z := by
  obtain ⟨p, hp, hb⟩ := hz
  exact ⟨.cons ha p, Nat.succ_le_succ hp, by simp [hu.symm, hb]⟩

theorem reachAvoid_avoid {u bad z : W} {r : ℕ} (hz : ReachAvoid H u bad r z) : z ≠ bad := by
  obtain ⟨p, _, hb⟩ := hz
  rintro rfl
  exact hb p.end_mem_support

/-- Stop at the first vertex of the first path that belongs to the second.
The two prefixes, joined there, still form a path. -/
private theorem intersect_prefixes [DecidableEq W] {a b z : W}
    (p₁ : H.Walk a z) (p₂ : H.Walk b z) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    ∃ (w : W) (h₁ : w ∈ p₁.support) (h₂ : w ∈ p₂.support),
      ((p₁.takeUntil w h₁).append (p₂.takeUntil w h₂).reverse).IsPath := by
  induction p₁ with
  | nil =>
    exact ⟨_, by simp, p₂.end_mem_support, by simpa using (hp₂.takeUntil p₂.end_mem_support).reverse⟩
  | @cons a v z ha t ih =>
    by_cases hab : a ∈ p₂.support
    · exact ⟨a, (t.cons ha).start_mem_support, hab, by simpa using (hp₂.takeUntil hab).reverse⟩
    · obtain ⟨w, hw, hw', hj⟩ := ih p₂ hp₁.of_cons hp₂
      have haw : a ≠ w := fun e => hab (e ▸ hw')
      refine ⟨w, t.support_subset_support_cons ha hw, hw', ?_⟩
      rw [takeUntil_cons hw haw, cons_append]
      apply hj.cons
      rw [mem_support_append_iff]
      rintro (h | h)
      · exact (cons_isPath_iff _ _ |>.mp hp₁).2 (t.support_takeUntil_subset_support hw h)
      · exact hab (p₂.support_takeUntil_subset_support hw' (by simpa using h))

theorem walk_disjoint_intersection_path {a b z : W} (p₁ : H.Walk a z) (p₂ : H.Walk b z) :
    ∃ w, w ∈ p₁.support ∧ w ∈ p₂.support ∧
      ∃ (q₁ : H.Walk a w) (q₂ : H.Walk b w),
        q₁.IsPath ∧ q₂.IsPath ∧ q₁.length ≤ p₁.length ∧ q₂.length ≤ p₂.length ∧
        q₁.support ⊆ p₁.support ∧ q₂.support ⊆ p₂.support ∧
        (∀ y, y ∈ q₁.support → y ∈ q₂.support → y = w) ∧ (q₁.append q₂.reverse).IsPath := by
  classical
  obtain ⟨w, h₁, h₂, hj⟩ := intersect_prefixes p₁.bypass p₂.bypass p₁.bypass_isPath p₂.bypass_isPath
  refine ⟨w, p₁.support_bypass_subset_support h₁, p₂.support_bypass_subset_support h₂,
    _, _, p₁.bypass_isPath.takeUntil h₁, p₂.bypass_isPath.takeUntil h₂,
    (p₁.bypass.length_takeUntil_le_length h₁).trans p₁.length_bypass_le_length,
    (p₂.bypass.length_takeUntil_le_length h₂).trans p₂.length_bypass_le_length,
    fun _ h => p₁.support_bypass_subset_support (p₁.bypass.support_takeUntil_subset_support h₁ h),
    fun _ h => p₂.support_bypass_subset_support (p₂.bypass.support_takeUntil_subset_support h₂ h),
    ?_, hj⟩
  intro y hy₁ hy₂
  by_contra hne
  exact hj.ne_of_mem_support_of_append hne hy₁ (by simpa using hy₂) rfl

private theorem path_unique_of_length_add {L : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v : W} {p₁ p₂ : H.Walk u v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl : p₁.length + p₂.length ≤ L) : p₁ = p₂ := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hlen⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
  exact (hgirth c hc).not_ge (hlen.trans hl)

theorem path_unique_of_girth {L r : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v : W} (p₁ p₂ : H.Walk u v) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl₁ : p₁.length ≤ r) (hl₂ : p₂.length ≤ r) (hr : 2 * r ≤ L) : p₁ = p₂ :=
  path_unique_of_length_add hgirth hp₁ hp₂ (by omega)

/-- Prepending the edges out of the root gives two paths with distinct second vertices. -/
private theorem reachAvoid_disjoint_of_add {L r₁ r₂ : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v₁ v₂ z : W} (h₁ : H.Adj u v₁) (h₂ : H.Adj u v₂) (hne : v₁ ≠ v₂)
    (hr : r₁ + r₂ + 2 ≤ L) : ¬ (ReachAvoid H v₁ u r₁ z ∧ ReachAvoid H v₂ u r₂ z) := by
  classical
  rintro ⟨⟨p₁, hl₁, ha₁⟩, ⟨p₂, hl₂, ha₂⟩⟩
  have hp₁ : (p₁.bypass.cons h₁).IsPath :=
    p₁.bypass_isPath.cons fun h => ha₁ (p₁.support_bypass_subset_support h)
  have hp₂ : (p₂.bypass.cons h₂).IsPath :=
    p₂.bypass_isPath.cons fun h => ha₂ (p₂.support_bypass_subset_support h)
  have eq := path_unique_of_length_add hgirth hp₁ hp₂ (by
    simp only [length_cons]
    have := p₁.length_bypass_le_length
    have := p₂.length_bypass_le_length
    omega)
  exact hne (by simpa only [snd_cons] using congrArg SimpleGraph.Walk.snd eq)

theorem reachAvoid_disjoint_of_girth {L r : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v₁ v₂ : W} (h₁ : H.Adj u v₁) (h₂ : H.Adj u v₂) (hne : v₁ ≠ v₂)
    (hr : 2 * r + 2 ≤ L) (z : W) : ¬ (ReachAvoid H v₁ u r z ∧ ReachAvoid H v₂ u r z) :=
  reachAvoid_disjoint_of_add hgirth h₁ h₂ hne (by omega)

/-- The avoiding walk cannot hit a different neighbor of its parent. An isolated
forbidden vertex is also allowed, for a factor that is incident but inactive. -/
theorem reachAvoid_lift {L r : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v bad z : W} (ha : H.Adj u v) (hub : u ≠ bad) (hvb : v ≠ bad)
    (hb : H.Adj u bad ∨ H.IsIsolated bad) (hr : r + 2 ≤ L)
    (hz : ReachAvoid H v u r z) : ReachAvoid H u bad (r + 1) z := by
  classical
  obtain ⟨t, hl, hu⟩ := hz
  apply reachAvoid_step ha hub
  refine ⟨t, hl, fun hm => ?_⟩
  rcases hb with hadj | hiso
  · apply reachAvoid_disjoint_of_add (r₂ := 0) hgirth ha hadj hvb (by simpa using hr)
    exact ⟨⟨t.takeUntil bad hm, (t.length_takeUntil_le_length hm).trans hl,
      fun h => hu (t.support_takeUntil_subset_support hm h)⟩, reachAvoid_self hub.symm⟩
  · have he := nil_iff_support_eq.mp (nil_of_isIsolated_of_mem_support hiso hm)
    exact hvb.symm (by simpa [he] using hm)

/-- The meeting vertex splits the connecting path into genuine prefixes of the
two given paths, so its order of vertices on either side is determined. -/
theorem tree_branch_decomposition_takeUntil [DecidableEq W] {L r₁ r₂ : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u₁ u₂ z : W} (P : H.Walk u₁ u₂) (p₁ : H.Walk u₁ z) (p₂ : H.Walk u₂ z)
    (hP : P.IsPath) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl : P.length ≤ r₁) (hl₁ : p₁.length ≤ r₂) (hl₂ : p₂.length ≤ r₂)
    (hr : 2 * max r₁ (2 * r₂) ≤ L) :
    ∃ (w : W) (h₁ : w ∈ p₁.support) (h₂ : w ∈ p₂.support),
      P = (p₁.takeUntil w h₁).append (p₂.takeUntil w h₂).reverse := by
  obtain ⟨w, h₁, h₂, hj⟩ := intersect_prefixes p₁ p₂ hp₁ hp₂
  refine ⟨w, h₁, h₂, path_unique_of_girth hgirth _ _ hP hj (hl.trans (le_max_left ..)) ?_ hr⟩
  rw [length_append, length_reverse]
  have := p₁.length_takeUntil_le_length h₁
  have := p₂.length_takeUntil_le_length h₂
  omega

theorem tree_branch_decomposition {L r₁ r₂ : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u₁ u₂ z : W} (P : H.Walk u₁ u₂) (p₁ : H.Walk u₁ z) (p₂ : H.Walk u₂ z)
    (hP : P.IsPath) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl : P.length ≤ r₁) (hl₁ : p₁.length ≤ r₂) (hl₂ : p₂.length ≤ r₂)
    (hr : 2 * max r₁ (2 * r₂) ≤ L) :
    ∃ (w : W) (q₁ : H.Walk u₁ w) (q₂ : H.Walk u₂ w), P = q₁.append q₂.reverse ∧
      q₁.IsPath ∧ q₂.IsPath ∧ q₁.support ⊆ p₁.support ∧ q₂.support ⊆ p₂.support ∧
      q₁.length ≤ p₁.length ∧ q₂.length ≤ p₂.length := by
  classical
  obtain ⟨w, h₁, h₂, he⟩ := tree_branch_decomposition_takeUntil hgirth P p₁ p₂ hP hp₁ hp₂
    hl hl₁ hl₂ hr
  exact ⟨w, _, _, he, hp₁.takeUntil h₁, hp₂.takeUntil h₂, p₁.support_takeUntil_subset_support h₁,
    p₂.support_takeUntil_subset_support h₂, p₁.length_takeUntil_le_length h₁,
    p₂.length_takeUntil_le_length h₂⟩

/-- Under the girth bound, any path to a vertex of `p` agrees with the prefix of `p`. -/
theorem path_eq_takeUntil_of_girth [DecidableEq W] {L : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {a w z : W} (q : H.Walk a w) (p : H.Walk a z) (hq : q.IsPath) (hp : p.IsPath)
    (hw : w ∈ p.support) (hl : q.length + p.length ≤ L) : q = p.takeUntil w hw :=
  path_unique_of_length_add hgirth hq (hp.takeUntil hw)
    ((Nat.add_le_add_left (p.length_takeUntil_le_length hw) _).trans hl)

theorem path_prefix_step {L : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {a v w z : W} (ha : H.Adj a v) (q' : H.Walk v w) (p : H.Walk a z)
    (hq : (q'.cons ha).IsPath) (hp : p.IsPath) (hs : (q'.cons ha).support ⊆ p.support)
    (hl : (q'.cons ha).length + p.length ≤ L) : ∃ p' : H.Walk v z, p = .cons ha p' := by
  classical
  have hw := hs (q'.cons ha).end_mem_support
  have he := path_eq_takeUntil_of_girth hgirth _ p hq hp hw hl
  refine ⟨q'.append (p.dropUntil w hw), ?_⟩
  rw [← cons_append, he, take_spec]

end Walks

section Branches

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Assignment coordinates reachable within a given radius while avoiding the parent node. -/
def branchSupp (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (S : Finset Assign) (u bad : IncNode Res Assign) (r : ℕ) : Finset Assign := by
  classical
  exact Finset.univ.filter fun z => ReachAvoid (incGraph H confs S) u bad r (.inl z)

variable (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign)) {S : Finset Assign}

@[simp] theorem mem_branchSupp {u bad : IncNode Res Assign} {r : ℕ} {z : Assign} :
    z ∈ branchSupp H confs S u bad r ↔ ReachAvoid (incGraph H confs S) u bad r (.inl z) := by
  classical
  simp [branchSupp]

theorem branchSupp_mono {u bad : IncNode Res Assign} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    branchSupp H confs S u bad r₁ ⊆ branchSupp H confs S u bad r₂ :=
  fun _ hz => (mem_branchSupp H confs).2 (reachAvoid_mono hr ((mem_branchSupp H confs).1 hz))

theorem notMem_branchSupp_self {v : IncNode Res Assign} {x : Assign} {r : ℕ} :
    x ∉ branchSupp H confs S v (.inl x) r :=
  fun hx => reachAvoid_avoid ((mem_branchSupp H confs).1 hx) rfl

theorem root_mem_branchSupp (y : Assign) (f : Factor Res Assign) (r : ℕ) :
    y ∈ branchSupp H confs S (.inl y) (.inr f) r :=
  (mem_branchSupp H confs).2 (reachAvoid_self (by simp))

variable {cal : MetaCalendar} {D : ℕ}

theorem branchSupp_disjoint_of_adj (hS : IsPrunedHost H confs cal D S)
    {u v₁ v₂ : IncNode Res Assign} {r : ℕ}
    (h₁ : (incGraph H confs S).Adj u v₁) (h₂ : (incGraph H confs S).Adj u v₂)
    (hne : v₁ ≠ v₂) (hr : 2 * r + 2 ≤ cal.T) :
    Disjoint (branchSupp H confs S v₁ u r) (branchSupp H confs S v₂ u r) := by
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  exact reachAvoid_disjoint_of_girth hS.1 h₁ h₂ hne hr (.inl z)
    ⟨(mem_branchSupp H confs).1 hz₁, (mem_branchSupp H confs).1 hz₂⟩

theorem branchSupp_child_subset_factor (hS : IsPrunedHost H confs cal D S)
    {x y : Assign} {h : Factor Res Assign} {r : ℕ}
    (hx : x ∈ S) (hh : h ∈ activeFactorsAt H confs S x)
    (hy : y ∈ (factorMembers H S h).erase x) (hr : r + 2 ≤ cal.T) :
    branchSupp H confs S (.inl y) (.inr h) r ⊆ branchSupp H confs S (.inr h) (.inl x) (r + 1) := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
  have hhy : (incGraph H confs S).Adj (.inr h) (.inl y) :=
    incMeets_of_mem_factorMembers H confs S hh hm
  have hhx : (incGraph H confs S).Adj (.inr h) (.inl x) :=
    (incMeets_iff_mem_activeFactorsAt H confs S x h).2 ⟨hx, hh⟩
  intro z hz
  exact (mem_branchSupp H confs).2 (reachAvoid_lift hS.1 hhy (by simp) (by simpa using hne)
    (.inl hhx) hr ((mem_branchSupp H confs).1 hz))

/-- An isolated forbidden factor can serve as the parent even when it is inactive. -/
theorem branchSupp_grandchild_subset_of_adj_or_isolated (hS : IsPrunedHost H confs cal D S)
    {y z : Assign} {f h : Factor Res Assign} {r : ℕ}
    (hy : y ∈ S)
    (hf : (incGraph H confs S).Adj (.inl y) (.inr f) ∨ (incGraph H confs S).IsIsolated (.inr f))
    (hh : h ∈ (activeFactorsAt H confs S y).erase f)
    (hz : z ∈ (factorMembers H S h).erase y) (hr : r + 3 ≤ cal.T) :
    branchSupp H confs S (.inl z) (.inr h) r ⊆ branchSupp H confs S (.inl y) (.inr f) (r + 2) := by
  obtain ⟨hne, hact⟩ := Finset.mem_erase.mp hh
  have hyh : (incGraph H confs S).Adj (.inl y) (.inr h) :=
    (incMeets_iff_mem_activeFactorsAt H confs S y h).2 ⟨hy, hact⟩
  have sub := branchSupp_child_subset_factor H confs hS hy hact hz (r := r) (by omega)
  intro a ha
  exact (mem_branchSupp H confs).2 (reachAvoid_lift hS.1 hyh (by simp) (by simpa using hne)
    hf hr ((mem_branchSupp H confs).1 (sub ha)))

theorem branchSupp_grandchild_subset (hS : IsPrunedHost H confs cal D S)
    {y z : Assign} {f h : Factor Res Assign} {r : ℕ}
    (hy : y ∈ S) (hf : f ∈ activeFactorsAt H confs S y)
    (hh : h ∈ (activeFactorsAt H confs S y).erase f)
    (hz : z ∈ (factorMembers H S h).erase y) (hr : r + 3 ≤ cal.T) :
    branchSupp H confs S (.inl z) (.inr h) r ⊆ branchSupp H confs S (.inl y) (.inr f) (r + 2) :=
  branchSupp_grandchild_subset_of_adj_or_isolated H confs hS hy
    (.inl ((incMeets_iff_mem_activeFactorsAt H confs S y f).2 ⟨hy, hf⟩)) hh hz hr

theorem two_mul_R_add_four_le_T (cal : MetaCalendar) : 2 * cal.R + 4 ≤ cal.T := by
  unfold MetaCalendar.T MetaCalendar.t
  omega

theorem four_mul_t_le_T (cal : MetaCalendar) : 4 * cal.t ≤ cal.T ∧ 2 ≤ cal.t := by
  unfold MetaCalendar.T MetaCalendar.t
  omega

/-! ## Dependence on the assignment coordinates -/

private theorem signalsAt_congr_of_earlier {R i : ℕ} {y : Assign} {h : Factor Res Assign}
    (a b : Assign → Option (Fin R) × (Fin R → Bool)) (hy : a y = b y)
    (hw : ∀ s : Fin i,
      willing H confs S (fun z => (a z).1) (fun z => (a z).2) s.val y h =
      willing H confs S (fun z => (b z).1) (fun z => (b z).2) s.val y h) :
    signalsAt H confs S (fun z => (a z).1) (fun z => (a z).2) i y h =
    signalsAt H confs S (fun z => (b z).1) (fun z => (b z).2) i y h := by
  rw [Bool.eq_iff_iff, signalsAt_eq_true_iff, signalsAt_eq_true_iff]
  refine exists_congr fun _ => or_congr ?_ (exists_congr fun s => Bool.eq_iff_iff.mp (hw s))
  simp only [hy]

private theorem factorPassesAt_congr_of_signals {R i : ℕ} {x : Assign} {h : Factor Res Assign}
    (a b : Assign → Option (Fin R) × (Fin R → Bool))
    (hs : ∀ y ∈ (factorMembers H S h).erase x,
      signalsAt H confs S (fun z => (a z).1) (fun z => (a z).2) i y h =
      signalsAt H confs S (fun z => (b z).1) (fun z => (b z).2) i y h) :
    factorPassesAt H confs S (fun z => (a z).1) (fun z => (a z).2) i x h = true ↔
    factorPassesAt H confs S (fun z => (b z).1) (fun z => (b z).2) i x h = true := by
  rw [factorPassesAt_eq_true_iff, factorPassesAt_eq_true_iff]
  cases h with
  | inl v => exact forall₂_congr fun y hy => by rw [hs y hy]
  | inr C => exact exists_congr fun y => and_congr_right fun hy => by rw [hs y hy]

theorem willing_dependsOn_branchSupp (hS : IsPrunedHost H confs cal D S)
    {y : Assign} {f : Factor Res Assign} {i : ℕ}
    (hy : y ∈ S) (hf : f ∈ activeFactorsAt H confs S y) (hi : i < cal.R) :
    CFJM.ProbTools.DependsOn (fun rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) =>
      willing H confs S (fun z => (rk z).1) (fun z => (rk z).2) i y f)
      (branchSupp H confs S (.inl y) (.inr f) (2 * i + 2)) := by
  induction i using Nat.strong_induction_on generalizing y f with
  | h i ih =>
    intro a b agree
    have hey := agree y (root_mem_branchSupp H confs y f _)
    dsimp only
    rw [Bool.eq_iff_iff, willing_eq_true_iff, willing_eq_true_iff]
    apply exists_congr
    intro j
    simp only [hy, true_and, hey]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun h hh => ?_
    apply factorPassesAt_congr_of_signals H confs a b
    intro z hz
    have hrad : 2 * i + 3 ≤ cal.T := by
      have := two_mul_R_add_four_le_T cal
      omega
    have sub := branchSupp_grandchild_subset H confs hS hy hf hh hz hrad
    have hzh := mem_factorMembers_of_active H confs S
      (Finset.mem_of_mem_erase hh) (Finset.mem_of_mem_erase hz)
    apply signalsAt_congr_of_earlier H confs a b (agree z (sub (root_mem_branchSupp H confs z h _)))
    intro s
    have hs := s.isLt
    exact ih s.val hs hzh.1 hzh.2 (s.isLt.trans hi) a b fun w hw =>
      agree w (sub (branchSupp_mono H confs (by omega : 2 * s.val + 2 ≤ 2 * i) hw))

theorem signalsAt_dependsOn_branchSupp (hS : IsPrunedHost H confs cal D S)
    {y : Assign} {h : Factor Res Assign} {i : ℕ}
    (hy : y ∈ S) (hh : h ∈ activeFactorsAt H confs S y) (hi : i < cal.R) :
    EventDependsOn {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
      signalsAt H confs S (fun z => (rk z).1) (fun z => (rk z).2) i y h = true}
      (branchSupp H confs S (.inl y) (.inr h) (2 * i)) := by
  intro a b agree
  apply Bool.eq_iff_iff.mp
  apply signalsAt_congr_of_earlier H confs a b (agree y (root_mem_branchSupp H confs y h _))
  intro s
  have hs := s.isLt
  apply willing_dependsOn_branchSupp H confs hS hy hh (hs.trans hi) a b
  intro z hz
  exact agree z (branchSupp_mono H confs (by omega : 2 * s.val + 2 ≤ 2 * i) hz)

theorem factorPassesAt_dependsOn_branchSupp (hS : IsPrunedHost H confs cal D S)
    {x : Assign} {h : Factor Res Assign} {i : ℕ}
    (hx : x ∈ S) (hh : h ∈ activeFactorsAt H confs S x) (hi : i < cal.R) :
    EventDependsOn {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
      factorPassesAt H confs S (fun z => (rk z).1) (fun z => (rk z).2) i x h = true}
      (branchSupp H confs S (.inr h) (.inl x) (2 * i + 1)) := by
  intro a b agree
  apply factorPassesAt_congr_of_signals H confs a b
  intro y hy
  have hym := mem_factorMembers_of_active H confs S hh (Finset.mem_of_mem_erase hy)
  have hrad : 2 * i + 2 ≤ cal.T := by
    have := two_mul_R_add_four_le_T cal
    omega
  apply Bool.eq_iff_iff.mpr
  exact signalsAt_dependsOn_branchSupp H confs hS hym.1 hym.2 hi a b fun z hz =>
    agree z (branchSupp_child_subset_factor H confs hS hx hh hy hrad hz)

theorem selectedAt_dependsOn_branchSupp (hS : IsPrunedHost H confs cal D S)
    {x : Assign} {i : ℕ} (hx : x ∈ S) (hi : i < cal.R) :
    EventDependsOn {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
      selectedAt H confs S (fun z => (rk z).1) (fun z => (rk z).2) i x = true}
      (insert x ((activeFactorsAt H confs S x).biUnion fun h =>
        branchSupp H confs S (.inr h) (.inl x) (2 * i + 1))) := by
  intro a b agree
  have hex := agree x (Finset.mem_insert_self ..)
  simp only [Set.mem_ofPred_eq, selectedAt_eq_true_iff, hx, true_and, hex]
  refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun h hh => ?_
  exact factorPassesAt_dependsOn_branchSupp H confs hS hx hh hi a b fun z hz =>
    agree z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨h, hh, hz⟩))

theorem branchSupp_factor_subset_incAssignBall {x : Assign} {h : Factor Res Assign} {r R_ball : ℕ}
    (hx : x ∈ S) (hh : h ∈ activeFactorsAt H confs S x) (hr : r + 1 ≤ R_ball) :
    branchSupp H confs S (.inr h) (.inl x) r ⊆ incAssignBall H confs S x R_ball := by
  intro z hz
  obtain ⟨p, hp, _⟩ := (mem_branchSupp H confs).1 hz
  have hxh : (incGraph H confs S).Adj (.inl x) (.inr h) :=
    (incMeets_iff_mem_activeFactorsAt H confs S x h).2 ⟨hx, hh⟩
  have ha := p.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))
  have hzS : z ∈ S := by
    cases e : p.reverse.snd with
    | inl y => rw [e] at ha; exact ha.elim
    | inr f => rw [e] at ha; exact ha.1
  classical
  exact Finset.mem_filter.mpr ⟨hzS, p.cons hxh, (Nat.succ_le_succ hp).trans hr⟩

theorem nibbleMatching_dependsOn_incAssignBall (hS : IsPrunedHost H confs cal D S)
    {k : ℕ} (hk : k ≤ cal.R) {x : Assign} (hx : x ∈ S) :
    EventDependsOn {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
      x ∈ nibbleMatching H confs S (fun y => (rk y).1) (fun y => (rk y).2) k}
      (incAssignBall H confs S x cal.t) := by
  intro a b agree
  simp only [Set.mem_ofPred_eq, mem_nibbleMatching_iff, selectedBy]
  refine exists_congr fun i => and_congr_right fun hik => ?_
  have hi := lt_of_lt_of_le hik hk
  apply selectedAt_dependsOn_branchSupp H confs hS hx hi a b
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · classical
    exact agree _ (Finset.mem_filter.mpr ⟨hx, .nil, Nat.zero_le _⟩)
  · obtain ⟨h, hh, hmem⟩ := Finset.mem_biUnion.mp hz
    have hrad : (2 * i + 1) + 1 ≤ cal.t := by
      unfold MetaCalendar.t
      omega
    exact agree z (branchSupp_factor_subset_incAssignBall H confs hx hh hrad hmem)

end Branches

end

end CFJM.Nibble
