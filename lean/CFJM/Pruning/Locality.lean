import CFJM.Contracts

/-!
# Pruning Invariants, Incidence Locality, and Product Sampling Bounds

Implements the deterministic pruned-host invariants (`prunedSet_isPrunedHost`),
bounded-radius locality in the original assignment-adjacency graph (`prunedSet_dependsOn`),
and product-measure subset probability bounds for both `sampleDist` and inhomogeneous
independent Bernoulli product measures.
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section AssignBallAndPartners

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

lemma assignAdj_symm (H : MatchingHostSpec Res Assign) {x y : Assign}
    (h : H.AssignAdj x y) : H.AssignAdj y x := by
  rcases h with hres | ⟨C, hC, hx, hy⟩
  · exact Or.inl (fun hd => hres hd.symm)
  · exact Or.inr ⟨C, hC, hy, hx⟩

lemma assignBall_self (H : MatchingHostSpec Res Assign) (x : Assign) :
    ∀ r : ℕ, x ∈ H.assignBall x r
  | 0 => by simp [MatchingHostSpec.assignBall]
  | r + 1 => by
      classical
      simpa [MatchingHostSpec.assignBall] using Or.inl (assignBall_self H x r)

lemma assignBall_mono (H : MatchingHostSpec Res Assign) (x : Assign) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : H.assignBall x r₁ ⊆ H.assignBall x r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
      intro y hy
      classical
      exact Finset.mem_union_left _ (ih hy)

lemma assignBall_step (H : MatchingHostSpec Res Assign) {x y z : Assign} {r : ℕ}
    (hy : y ∈ H.assignBall x r) (hadj : H.AssignAdj y z) :
    z ∈ H.assignBall x (r + 1) := by
  classical
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hadj⟩

lemma assignBall_trans (H : MatchingHostSpec Res Assign) {x y z : Assign} {r₁ r₂ : ℕ}
    (hy : y ∈ H.assignBall x r₁) (hz : z ∈ H.assignBall y r₂) :
    z ∈ H.assignBall x (r₁ + r₂) := by
  induction r₂ generalizing z with
  | zero =>
      simp only [MatchingHostSpec.assignBall, Finset.mem_singleton] at hz
      subst hz
      simpa using hy
  | succ r ih =>
      classical
      simp only [MatchingHostSpec.assignBall, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      rcases hz with hz' | ⟨w, hw, hadj⟩
      · exact assignBall_mono H x (Nat.le_succ _) (ih hz')
      · rw [Nat.add_succ]
        exact assignBall_step H (ih hw) hadj

lemma assignBall_symm (H : MatchingHostSpec Res Assign) {x y : Assign} {r : ℕ}
    (hy : y ∈ H.assignBall x r) : x ∈ H.assignBall y r := by
  induction r generalizing y with
  | zero =>
      simp only [MatchingHostSpec.assignBall, Finset.mem_singleton] at hy
      subst hy
      exact assignBall_self H _ 0
  | succ r ih =>
      classical
      simp only [MatchingHostSpec.assignBall, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy
      rcases hy with hy' | ⟨w, hw, hadj⟩
      · exact assignBall_mono H y (Nat.le_succ _) (ih hy')
      · have hw1 : w ∈ H.assignBall y 1 :=
          assignBall_step H (assignBall_self H y 0) (assignAdj_symm H hadj)
        have hx := assignBall_trans H hw1 (ih hw)
        simpa [Nat.add_comm] using hx

lemma arePartners_ne {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {x y : Assign} (h : arePartners H hp D x y) : x ≠ y := h.1

lemma arePartners_symm {H : MatchingHostSpec Res Assign} {hp : HostParams} {D : ℕ}
    {x y : Assign} (h : arePartners H hp D x y) : arePartners H hp D y x := by
  rcases h with ⟨hne, j, hj, hlt⟩
  refine ⟨hne.symm, j, hj, ?_⟩
  rwa [Finset.inter_comm]

lemma mem_partnerPairs_iff (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (C : Finset Assign) :
    C ∈ partnerPairs H hp D ↔ ∃ x y : Assign, arePartners H hp D x y ∧ C = {x, y} := by
  classical
  simp only [partnerPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨x, y, hp', rfl⟩
    exact ⟨x, y, hp', rfl⟩
  · rintro ⟨x, y, hp', rfl⟩
    exact ⟨x, y, hp', rfl⟩

lemma pair_mem_partnerPairs_iff (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    {x y : Assign} :
    ({x, y} : Finset Assign) ∈ partnerPairs H hp D ↔ arePartners H hp D x y := by
  rw [mem_partnerPairs_iff]
  constructor
  · rintro ⟨a, b, hab, hEq⟩
    have hax : a ∈ ({x, y} : Finset Assign) := hEq.symm ▸ Finset.mem_insert_self a {b}
    have hbx : b ∈ ({x, y} : Finset Assign) :=
      hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hax hbx
    rcases hax with rfl | rfl <;> rcases hbx with rfl | rfl
    · exact absurd rfl hab.1
    · exact hab
    · exact arePartners_symm hab
    · exact absurd rfl hab.1
  · intro h
    exact ⟨x, y, h, rfl⟩

/-- Any two partners have distance at most `2` in `H.AssignAdj`, for every `D : ℕ`. -/
lemma partner_assignBall_two (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    {x y : Assign} (h : arePartners H hp D x y) :
    y ∈ H.assignBall x 2 := by
  rcases h with ⟨_, j, hj, hlt⟩
  have hj2 : 2 ≤ j := (Finset.mem_Ico.1 hj).1
  have hnonneg : (0 : ℝ) ≤ (D : ℝ) ^ ((j : ℝ) - hp.β / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg D) _
  have hposR : (0 : ℝ) < ((H.link j x ∩ H.link j y).card : ℝ) := lt_of_le_of_lt hnonneg hlt
  have hpos : 0 < (H.link j x ∩ H.link j y).card := by exact_mod_cast hposR
  obtain ⟨P, hP⟩ := Finset.card_pos.1 hpos
  rcases Finset.mem_inter.1 hP with ⟨hPx, hPy⟩
  rw [MatchingHostSpec.link, Finset.mem_image] at hPx hPy
  rcases hPx with ⟨C₁, hC₁, hP1⟩
  rcases hPy with ⟨C₂, hC₂, hP2⟩
  rcases Finset.mem_filter.1 hC₁ with ⟨hC₁_sz, hxC₁⟩
  rcases Finset.mem_filter.1 hC₁_sz with ⟨hC₁_conf, hC₁_card⟩
  rcases Finset.mem_filter.1 hC₂ with ⟨hC₂_sz, hyC₂⟩
  rcases Finset.mem_filter.1 hC₂_sz with ⟨hC₂_conf, _⟩
  have hPcard : P.card = j := by
    rw [← hP1, Finset.card_erase_of_mem hxC₁, hC₁_card]
    omega
  obtain ⟨w, hwP⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
  have hwC₁ : w ∈ C₁ := Finset.mem_of_mem_erase (hP1.symm ▸ hwP)
  have hwC₂ : w ∈ C₂ := Finset.mem_of_mem_erase (hP2.symm ▸ hwP)
  have hxw : H.AssignAdj x w := Or.inr ⟨C₁, hC₁_conf, hxC₁, hwC₁⟩
  have hwy : H.AssignAdj w y := Or.inr ⟨C₂, hC₂_conf, hwC₂, hyC₂⟩
  exact assignBall_step H (assignBall_step H (assignBall_self H x 0) hxw) hwy

/-- Two assignments belonging to the same augmented conflict are within `assignBall` distance `2`. -/
lemma mem_augConflicts_assignBall_two (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    {C : Finset Assign} (hC : C ∈ augConflicts H hp D) {x y : Assign}
    (hx : x ∈ C) (hy : y ∈ C) :
    y ∈ H.assignBall x 2 := by
  rcases Finset.mem_union.1 hC with horig | hpart
  · have hadj : H.AssignAdj x y := Or.inr ⟨C, horig, hx, hy⟩
    exact assignBall_mono H x (by omega : 1 ≤ 2)
      (assignBall_step H (assignBall_self H x 0) hadj)
  · rw [mem_partnerPairs_iff] at hpart
    rcases hpart with ⟨a, b, hab, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact assignBall_self H _ 2
    · exact partner_assignBall_two H hp D hab
    · exact partner_assignBall_two H hp D (arePartners_symm hab)
    · exact assignBall_self H _ 2

/-- Two assignments incident to the same factor in `incGraph` are within `assignBall` distance `2`. -/
lemma incMeets_assignBall_two (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    {S : Finset Assign} {x y : Assign} {h : Factor Res Assign}
    (hx : IncMeets H (augConflicts H hp D) S x h)
    (hy : IncMeets H (augConflicts H hp D) S y h) :
    y ∈ H.assignBall x 2 := by
  cases h with
  | inl v =>
      have hnd : ¬ Disjoint (H.res x) (H.res y) :=
        Finset.not_disjoint_iff.2 ⟨v, hx.2, hy.2⟩
      exact assignBall_mono H x (by omega : 1 ≤ 2)
        (assignBall_step H (assignBall_self H x 0) (Or.inl hnd))
  | inr C =>
      exact mem_augConflicts_assignBall_two H hp D hx.2.1 hx.2.2.2 hy.2.2.2

end AssignBallAndPartners

section DeterministicInvariants

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

lemma stage1Prune_subset (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (len : ℕ) (S : Finset Assign) :
    stage1Prune H confs len S ⊆ S := by
  classical
  exact Finset.filter_subset _ _

lemma stage2Prune_subset (H : MatchingHostSpec Res Assign) (confs : Finset (Finset Assign))
    (cal : MetaCalendar) (D : ℕ) (S₁ : Finset Assign) :
    stage2Prune H confs cal D S₁ ⊆ S₁ := by
  classical
  exact Finset.filter_subset _ _

lemma prunedSet_subset (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (s : Assign → Bool) :
    prunedSet H cal D s ⊆ sampleFinset s :=
  (stage2Prune_subset H _ cal D _).trans (stage1Prune_subset H _ cal.T _)

lemma resDegIn_mono (H : MatchingHostSpec Res Assign) {S₁ S₂ : Finset Assign}
    (h : S₁ ⊆ S₂) (v : Res) :
    resDegIn H S₁ v ≤ resDegIn H S₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype Res] [DecidableEq Res] [Fintype Assign] in
lemma confDegIn_mono (confs : Finset (Finset Assign)) {S₁ S₂ : Finset Assign}
    (h : S₁ ⊆ S₂) (j : ℕ) (x : Assign) :
    confDegIn confs S₁ j x ≤ confDegIn confs S₂ j x := by
  refine Finset.card_le_card ?_
  intro C hC
  rw [Finset.mem_filter] at hC ⊢
  exact ⟨hC.1, hC.2.1, hC.2.2.1.trans h, hC.2.2.2⟩

lemma incGraph_mono {H : MatchingHostSpec Res Assign} {confs : Finset (Finset Assign)}
    {S₁ S₂ : Finset Assign} (hsub : S₁ ⊆ S₂) {u v : IncNode Res Assign}
    (hadj : (incGraph H confs S₁).Adj u v) :
    (incGraph H confs S₂).Adj u v := by
  cases u with
  | inl x =>
      cases v with
      | inl _ => exact hadj
      | inr f =>
          refine ⟨hsub hadj.1, ?_⟩
          cases f with
          | inl r => exact hadj.2
          | inr C => exact ⟨hadj.2.1, hadj.2.2.1.trans hsub, hadj.2.2.2⟩
  | inr f =>
      cases v with
      | inl x =>
          refine ⟨hsub hadj.1, ?_⟩
          cases f with
          | inl r => exact hadj.2
          | inr C => exact ⟨hadj.2.1, hadj.2.2.1.trans hsub, hadj.2.2.2⟩
      | inr _ => exact hadj

/-- Lift a walk along a graph homomorphism preserving adjacency. -/
lemma lift_walk_of_adj {α : Type*} {G₁ G₂ : SimpleGraph α}
    (hsub : ∀ a b, G₁.Adj a b → G₂.Adj a b) {u v : α} (w : G₁.Walk u v) :
    ∃ w' : G₂.Walk u v, w'.support = w.support ∧ w'.edges = w.edges ∧ w'.length = w.length := by
  induction w with
  | nil => exact ⟨.nil, rfl, rfl, rfl⟩
  | @cons a b c hadj q ih =>
      obtain ⟨q', hsup, hed, hlen⟩ := ih
      exact ⟨.cons (hsub a b hadj) q',
        by simp [SimpleGraph.Walk.support_cons, hsup],
        by simp [SimpleGraph.Walk.edges_cons, hed],
        by simp [hlen]⟩

/-- Lift a simple cycle along an adjacency-preserving subgraph inclusion. -/
lemma lift_cycle_of_adj {α : Type*} {G₁ G₂ : SimpleGraph α}
    (hsub : ∀ a b, G₁.Adj a b → G₂.Adj a b) {u : α} {p : G₁.Walk u u} (hp : p.IsCycle) :
    ∃ p' : G₂.Walk u u, p'.IsCycle ∧ p'.support = p.support ∧ p'.length = p.length := by
  obtain ⟨p', hsup, hed, hlen⟩ := lift_walk_of_adj hsub p
  refine ⟨p', ?_, hsup, hlen⟩
  rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, hed]
    exact hp.1.edges_nodup
  · intro hnil
    have h0 : p.length = 0 := by rw [← hlen, hnil]; rfl
    exact hp.2.1 (SimpleGraph.Walk.length_eq_zero_iff.1 h0).eq_nil
  · rw [hsup]
    exact hp.2.2

/-- **`PruningPkg` Field 1**: `prunedSet` is a subset of `sampleFinset` and satisfies `IsPrunedHost`. -/
theorem prunedSet_isPrunedHost
    (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ) (s : Assign → Bool) :
    prunedSet H cal D s ⊆ sampleFinset s ∧
    IsPrunedHost H (augConflicts H cal.hp D) cal D (prunedSet H cal D s) := by
  classical
  let confs := augConflicts H cal.hp D
  let S₀ := sampleFinset s
  let S₁ := stage1Prune H confs cal.T S₀
  let S₂ := stage2Prune H confs cal D S₁
  have h21 : S₂ ⊆ S₁ := stage2Prune_subset H confs cal D S₁
  have h10 : S₁ ⊆ S₀ := stage1Prune_subset H confs cal.T S₀
  have h20 : S₂ ⊆ S₀ := h21.trans h10
  refine ⟨h20, ?_, ?_, ?_⟩
  · intro w p hp
    by_contra hle
    have hlen : p.length ≤ cal.T := Nat.le_of_not_lt hle
    obtain ⟨p₀, hp₀_cyc, hp₀_sup, hp₀_len⟩ :=
      lift_cycle_of_adj (fun a b hab => incGraph_mono h20 hab) hp
    have hex_assign : ∃ x ∈ S₂, (Sum.inl x : IncNode Res Assign) ∈ p.support := by
      cases p with
      | nil =>
          exfalso
          have h3 := hp.three_le_length
          simp at h3
      | @cons _ b _ hadj q =>
          cases w with
          | inl x =>
              cases b with
              | inl _ => exact False.elim hadj
              | inr f => exact ⟨x, hadj.1, SimpleGraph.Walk.start_mem_support _⟩
          | inr f =>
              cases b with
              | inl x =>
                  exact ⟨x, hadj.1, List.mem_cons_of_mem _ q.start_mem_support⟩
              | inr _ => exact False.elim hadj
    rcases hex_assign with ⟨x, hxS₂, hx_sup⟩
    have hx_sup₀ : (Sum.inl x : IncNode Res Assign) ∈ p₀.support := hp₀_sup.symm ▸ hx_sup
    let p₁ := p₀.rotate (Sum.inl x) hx_sup₀
    have hp₁_cyc : p₁.IsCycle := hp₀_cyc.rotate hx_sup₀
    have hp₁_len : p₁.length ≤ cal.T := by
      have hrot_len : p₁.length = p₀.length := SimpleGraph.Walk.length_rotate p₀ (Sum.inl x) hx_sup₀
      rw [hrot_len, hp₀_len]
      exact hlen
    have hxS₁ : x ∈ S₁ := h21 hxS₂
    have hnot_cyc : ¬ OnShortIncCycle H confs S₀ cal.T x := (Finset.mem_filter.1 hxS₁).2
    exact hnot_cyc ⟨h10 hxS₁, p₁, hp₁_cyc, hp₁_len⟩
  · intro v
    change (resDegIn H S₂ v : ℝ) ≤ (1 + cal.ζ) * (cal.d D : ℝ)
    by_cases hempty : (S₂.filter (fun x => v ∈ H.res x)).Nonempty
    · rcases hempty with ⟨x, hx⟩
      rcases Finset.mem_filter.1 hx with ⟨hxS₂, hvx⟩
      have hnot_mark : ¬ isCapMarked H confs cal D S₁ x := (Finset.mem_filter.1 hxS₂).2
      have hle_S₁ : (resDegIn H S₁ v : ℝ) ≤ (1 + cal.ζ) * (cal.d D : ℝ) := by
        by_contra hgt
        exact hnot_mark (Or.inl ⟨v, hvx, lt_of_not_ge hgt⟩)
      have hmono : (resDegIn H S₂ v : ℝ) ≤ (resDegIn H S₁ v : ℝ) :=
        Nat.cast_le.2 (resDegIn_mono H h21 v)
      exact hmono.trans hle_S₁
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : resDegIn H S₂ v = 0 := by simp [resDegIn, hempty]
      rw [hzero]
      push_cast
      exact mul_nonneg (by linarith [cal.hζ0]) (Nat.cast_nonneg _)
  · intro x hxS₂ j hj
    have hnot_mark : ¬ isCapMarked H confs cal D S₁ x := (Finset.mem_filter.1 hxS₂).2
    have hle_S₁ : (confDegIn confs S₁ j x : ℝ) ≤ 4 * cal.Γ' * (cal.d D : ℝ) ^ (j - 1) := by
      by_contra hgt
      exact hnot_mark (Or.inr ⟨j, hj, lt_of_not_ge hgt⟩)
    have hmono : (confDegIn confs S₂ j x : ℝ) ≤ (confDegIn confs S₁ j x : ℝ) :=
      Nat.cast_le.2 (confDegIn_mono confs h21 j x)
    exact hmono.trans hle_S₁

end DeterministicInvariants

section PruningLocality

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

private lemma suffix_walk_of_mem_support {α : Type*} {G : SimpleGraph α}
    {a b : α} (w : G.Walk a b) {u : α} (hu : u ∈ w.support) :
    ∃ q : G.Walk u b, q.length ≤ w.length := by
  induction w with
  | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
      subst hu
      exact ⟨.nil, le_rfl⟩
  | @cons x y z hadj rest ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ⟨.cons hadj rest, le_rfl⟩
      · obtain ⟨q, hq⟩ := ih hu'
        exact ⟨q, hq.trans (Nat.le_succ _)⟩

private lemma incGraph_walk_assignBall (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (S : Finset Assign) (x : Assign) :
    ∀ {u : IncNode Res Assign} (w : (incGraph H (augConflicts H hp D) S).Walk u (Sum.inl x)),
      (∀ y : Assign, u = Sum.inl y → y ∈ H.assignBall x (2 * w.length)) ∧
      (∀ f : Factor Res Assign, u = Sum.inr f →
        ∃ z : Assign, IncMeets H (augConflicts H hp D) S z f ∧ z ∈ H.assignBall x (2 * w.length))
  | _, .nil => by
      refine ⟨fun y hy => ?_, fun f hf => ?_⟩
      · cases hy
        exact assignBall_self H x 0
      · cases hf
  | _, .cons (u := a) (v := b) hadj q => by
      have ih := incGraph_walk_assignBall H hp D S x q
      refine ⟨fun y hy => ?_, fun f hf => ?_⟩
      · subst hy
        cases b with
        | inl _ => exact False.elim hadj
        | inr f =>
            obtain ⟨z, hzf, hzball⟩ := ih.2 f rfl
            have hstep : y ∈ H.assignBall z 2 := incMeets_assignBall_two H hp D hzf hadj
            have htr := assignBall_trans H hzball hstep
            exact assignBall_mono H x (by simp [SimpleGraph.Walk.length_cons]; omega) htr
      · subst hf
        cases b with
        | inr _ => exact False.elim hadj
        | inl z =>
            have hzball := ih.1 z rfl
            exact ⟨z, hadj, assignBall_mono H x (by simp [SimpleGraph.Walk.length_cons]) hzball⟩

private lemma onShortIncCycle_iff_of_agree_ball
    (H : MatchingHostSpec Res Assign) (hp : HostParams) (D len : ℕ)
    (y : Assign) (s₁ s₂ : Assign → Bool)
    (hagree : ∀ z ∈ H.assignBall y (2 * len + 2), s₁ z = s₂ z) :
    OnShortIncCycle H (augConflicts H hp D) (sampleFinset s₁) len y ↔
    OnShortIncCycle H (augConflicts H hp D) (sampleFinset s₂) len y := by
  suffices hdir : ∀ (a b : Assign → Bool),
      (∀ z ∈ H.assignBall y (2 * len + 2), a z = b z) →
      OnShortIncCycle H (augConflicts H hp D) (sampleFinset a) len y →
      OnShortIncCycle H (augConflicts H hp D) (sampleFinset b) len y by
    exact ⟨hdir s₁ s₂ hagree, hdir s₂ s₁ (fun z hz => (hagree z hz).symm)⟩
  intro a b hab ⟨hy_a, p, hp_cyc, hp_len⟩
  have hy_b : y ∈ sampleFinset b := by
    simp only [sampleFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy_a ⊢
    rw [← hab y (assignBall_self H y (2 * len + 2))]
    exact hy_a
  have hwalk : ∀ {u v : IncNode Res Assign}
      (w : (incGraph H (augConflicts H hp D) (sampleFinset a)).Walk u v),
      (∀ z, Sum.inl z ∈ w.support → z ∈ H.assignBall y (2 * len + 2)) →
      (∀ C, Sum.inr (Sum.inr C) ∈ w.support → ∀ z ∈ C, z ∈ H.assignBall y (2 * len + 2)) →
      ∃ w' : (incGraph H (augConflicts H hp D) (sampleFinset b)).Walk u v,
        w'.support = w.support ∧ w'.edges = w.edges ∧ w'.length = w.length := by
    intro u v w
    induction w with
    | nil => intro _ _; exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons p₁ p₂ p₃ hadj rest ih =>
        intro hz_sup hC_sup
        have hstep_adj : (incGraph H (augConflicts H hp D) (sampleFinset b)).Adj p₁ p₂ := by
          have hp1_mem : p₁ ∈ (SimpleGraph.Walk.cons hadj rest).support :=
            SimpleGraph.Walk.start_mem_support _
          have hp2_mem : p₂ ∈ (SimpleGraph.Walk.cons hadj rest).support :=
            List.mem_cons_of_mem _ rest.start_mem_support
          have hmem_b : ∀ z, z ∈ H.assignBall y (2 * len + 2) →
              z ∈ sampleFinset a → z ∈ sampleFinset b := by
            intro z hz hza
            simp only [sampleFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hza ⊢
            rwa [← hab z hz]
          cases p₁ with
          | inl z =>
              cases p₂ with
              | inl _ => exact hadj
              | inr f =>
                  refine ⟨hmem_b z (hz_sup z hp1_mem) hadj.1, ?_⟩
                  cases f with
                  | inl r => exact hadj.2
                  | inr C =>
                      refine ⟨hadj.2.1, ?_, hadj.2.2.2⟩
                      intro w hwC
                      exact hmem_b w (hC_sup C hp2_mem w hwC) (hadj.2.2.1 hwC)
          | inr f =>
              cases p₂ with
              | inl z =>
                  refine ⟨hmem_b z (hz_sup z hp2_mem) hadj.1, ?_⟩
                  cases f with
                  | inl r => exact hadj.2
                  | inr C =>
                      refine ⟨hadj.2.1, ?_, hadj.2.2.2⟩
                      intro w hwC
                      exact hmem_b w (hC_sup C hp1_mem w hwC) (hadj.2.2.1 hwC)
              | inr _ => exact hadj
        obtain ⟨rest', hsup, hed, hlen⟩ := ih
          (fun z hz => hz_sup z (List.mem_cons_of_mem _ hz))
          (fun C hC => hC_sup C (List.mem_cons_of_mem _ hC))
        exact ⟨.cons hstep_adj rest',
          by simp [SimpleGraph.Walk.support_cons, hsup],
          by simp [SimpleGraph.Walk.edges_cons, hed],
          by simp [hlen]⟩
  have hz_ball : ∀ z, Sum.inl z ∈ p.support → z ∈ H.assignBall y (2 * len + 2) := by
    intro z hz
    obtain ⟨q, hq_len⟩ := suffix_walk_of_mem_support p hz
    have hzb := (incGraph_walk_assignBall H hp D (sampleFinset a) y q).1 z rfl
    exact assignBall_mono H y (by omega) hzb
  have hC_ball : ∀ C, Sum.inr (Sum.inr C) ∈ p.support →
      ∀ z ∈ C, z ∈ H.assignBall y (2 * len + 2) := by
    intro C hC z hzC
    obtain ⟨q, hq_len⟩ := suffix_walk_of_mem_support p hC
    obtain ⟨w, hwf, hwball⟩ := (incGraph_walk_assignBall H hp D (sampleFinset a) y q).2 (.inr C) rfl
    have hstep : z ∈ H.assignBall w 2 :=
      mem_augConflicts_assignBall_two H hp D hwf.2.1 hwf.2.2.2 hzC
    exact assignBall_mono H y (by omega) (assignBall_trans H hwball hstep)
  obtain ⟨p', hsup, hed, hlen⟩ := hwalk p hz_ball hC_ball
  refine ⟨hy_b, p', ?_, by omega⟩
  rw [SimpleGraph.Walk.isCycle_def] at hp_cyc ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, hed]
    exact hp_cyc.1.edges_nodup
  · intro hnil
    have h0 : p.length = 0 := by rw [← hlen, hnil]; rfl
    exact hp_cyc.2.1 (SimpleGraph.Walk.length_eq_zero_iff.1 h0).eq_nil
  · rw [hsup]
    exact hp_cyc.2.2

/-- **`PruningPkg` Field 2**: membership in `prunedSet` depends only on `H.assignBall x cal.rPrune`. -/
theorem prunedSet_dependsOn
    (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ) (x : Assign)
    (s₁ s₂ : Assign → Bool)
    (hagree : ∀ y ∈ H.assignBall x cal.rPrune, s₁ y = s₂ y) :
    x ∈ prunedSet H cal D s₁ ↔ x ∈ prunedSet H cal D s₂ := by
  classical
  have hrPrune_ge : 2 + (2 * cal.T + 2) ≤ cal.rPrune := by
    unfold MetaCalendar.rPrune
    omega
  generalize hrp : cal.rPrune = r_p at hagree hrPrune_ge
  generalize hTv : cal.T = T_v at hrPrune_ge
  let confs := augConflicts H cal.hp D
  let S₁a := stage1Prune H confs T_v (sampleFinset s₁)
  let S₁b := stage1Prune H confs T_v (sampleFinset s₂)
  have hS1_eq : ∀ y ∈ H.assignBall x 2, y ∈ S₁a ↔ y ∈ S₁b := by
    intro y hy
    have hball_sub : H.assignBall y (2 * T_v + 2) ⊆ H.assignBall x r_p := by
      intro z hz
      exact assignBall_mono H x hrPrune_ge (assignBall_trans H hy hz)
    have hagree_y : ∀ z ∈ H.assignBall y (2 * T_v + 2), s₁ z = s₂ z :=
      fun z hz => hagree z (hball_sub hz)
    have hs_y : s₁ y = s₂ y := hagree_y y (assignBall_self H y (2 * T_v + 2))
    have hcyc_iff := onShortIncCycle_iff_of_agree_ball H cal.hp D T_v y s₁ s₂ hagree_y
    have hs_mem : y ∈ sampleFinset s₁ ↔ y ∈ sampleFinset s₂ := by
      simp [sampleFinset, hs_y]
    dsimp only [S₁a, S₁b, stage1Prune]
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr hs_mem (not_congr hcyc_iff)
  have hresDeg_eq : ∀ v ∈ H.res x, resDegIn H S₁a v = resDegIn H S₁b v := by
    intro v hvx
    unfold resDegIn
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy1, hvy⟩
      have hy_ball : y ∈ H.assignBall x 2 := by
        have hadj : H.AssignAdj x y := Or.inl (Finset.not_disjoint_iff.2 ⟨v, hvx, hvy⟩)
        exact assignBall_mono H x (by omega : 1 ≤ 2)
          (assignBall_step H (assignBall_self H x 0) hadj)
      exact ⟨(hS1_eq y hy_ball).1 hy1, hvy⟩
    · rintro ⟨hy2, hvy⟩
      have hy_ball : y ∈ H.assignBall x 2 := by
        have hadj : H.AssignAdj x y := Or.inl (Finset.not_disjoint_iff.2 ⟨v, hvx, hvy⟩)
        exact assignBall_mono H x (by omega : 1 ≤ 2)
          (assignBall_step H (assignBall_self H x 0) hadj)
      exact ⟨(hS1_eq y hy_ball).2 hy2, hvy⟩
  have hconfDeg_eq : ∀ j : ℕ, confDegIn confs S₁a j x = confDegIn confs S₁b j x := by
    intro j
    unfold confDegIn
    congr 1
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hC, hcard, hsub, hxC⟩
      refine ⟨hC, hcard, ?_, hxC⟩
      intro y hyC
      have hy_ball : y ∈ H.assignBall x 2 :=
        mem_augConflicts_assignBall_two H cal.hp D hC hxC hyC
      exact (hS1_eq y hy_ball).1 (hsub hyC)
    · rintro ⟨hC, hcard, hsub, hxC⟩
      refine ⟨hC, hcard, ?_, hxC⟩
      intro y hyC
      have hy_ball : y ∈ H.assignBall x 2 :=
        mem_augConflicts_assignBall_two H cal.hp D hC hxC hyC
      exact (hS1_eq y hy_ball).2 (hsub hyC)
  have hmark_iff : isCapMarked H confs cal D S₁a x ↔ isCapMarked H confs cal D S₁b x := by
    unfold isCapMarked
    constructor
    · rintro (⟨v, hvx, hgt⟩ | ⟨j, hj, hgt⟩)
      · exact Or.inl ⟨v, hvx, by rwa [← hresDeg_eq v hvx]⟩
      · exact Or.inr ⟨j, hj, by rwa [← hconfDeg_eq j]⟩
    · rintro (⟨v, hvx, hgt⟩ | ⟨j, hj, hgt⟩)
      · exact Or.inl ⟨v, hvx, by rwa [hresDeg_eq v hvx]⟩
      · exact Or.inr ⟨j, hj, by rwa [hconfDeg_eq j]⟩
  have hx_S1 : x ∈ S₁a ↔ x ∈ S₁b := hS1_eq x (assignBall_self H x 2)
  change x ∈ stage2Prune H confs cal D (stage1Prune H confs cal.T (sampleFinset s₁)) ↔
    x ∈ stage2Prune H confs cal D (stage1Prune H confs cal.T (sampleFinset s₂))
  rw [hTv]
  change x ∈ stage2Prune H confs cal D S₁a ↔ x ∈ stage2Prune H confs cal D S₁b
  simp only [stage2Prune, Finset.mem_filter]
  rw [hx_S1, hmark_iff]

end PruningLocality

section SamplingSubsetBounds

variable {Assign : Type} [Fintype Assign] [DecidableEq Assign]

/-- Exact product probability of `{u | U ⊆ sampleFinset u}` under an independent Bernoulli product. -/
lemma bernoulliProd_probOf_subset (q : Assign → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (U : Finset Assign) :
    (prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)).probOf
      {u | U ⊆ sampleFinset u} = ∏ x ∈ U, q x := by
  classical
  have hEq :
      ({u : Assign → Bool | U ⊆ sampleFinset u}) =
        ⋂ x ∈ U, {u : Assign → Bool | u x = true} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff,
      sampleFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hEq]
  have hprod :=
    prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
      (d := fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x))
      U
      (fun x => {u : Assign → Bool | u x = true})
      (fun x => {x})
      (fun x _ u₁ u₂ hu => by
        have hux : u₁ x = u₂ x := hu x (Finset.mem_singleton_self x)
        simp [hux])
      (fun x _ y _ hxy => Finset.disjoint_singleton.2 hxy)
  rw [hprod]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hcoord := prodDist_probOf_coord
    (d := fun y => FinDist.bernoulli (q y) (hq0 y) (hq1 y))
    x ({true} : Set Bool)
  simpa using hcoord

/-- Upper bound `π ^ U.card` on `{u | U ⊆ sampleFinset u}` when every coordinate marginal is `≤ π`. -/
lemma bernoulliProd_probOf_subset_le (q : Assign → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {π : ℝ} (hqπ : ∀ x, q x ≤ π) (U : Finset Assign) :
    (prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)).probOf
      {u | U ⊆ sampleFinset u} ≤ π ^ U.card := by
  rw [bernoulliProd_probOf_subset q hq0 hq1 U]
  calc
    ∏ x ∈ U, q x ≤ ∏ _x ∈ U, π := Finset.prod_le_prod₀ (fun x _ => hq0 x) (fun x _ => hqπ x)
    _ = π ^ U.card := Finset.prod_const _

/-- Exact subset probability under `sampleDist`. -/
lemma sampleDist_probOf_subset (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (U : Finset Assign) :
    (sampleDist (Assign := Assign) cal hD hDQ).probOf {s | U ⊆ sampleFinset s} =
      (cal.pEdge D Q) ^ U.card := by
  unfold sampleDist constBernoulliProd
  rw [bernoulliProd_probOf_subset]
  exact Finset.prod_const _

end SamplingSubsetBounds

end CFJM.Pruning
