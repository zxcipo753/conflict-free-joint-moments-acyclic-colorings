import CFJM.Contracts

/-!
# Deterministic Trace and Alternating-Cycle Helpers for Section 5

Provides the canonical edge orientation, blank-neighbor and old-color bounds, forced alternating
old-edge tracing (`traceOld`), the Step-4 deterministic blank-step generator (`traceStepSet`),
cycle-to-path extraction (`cycle_extract_path`), and alternating-walk characterization used by
`CFJM.ColoringApps.ListCompletion`.
-/

namespace CFJM.ColoringApps

open scoped BigOperators
open CFJM.SpecGate
open CFJM.Contracts

section EdgeAndWalkHelpers

variable {n N : ℕ} (G : SimpleGraph (Fin n))

/-- Construct an element of `G.edgeSet` from `G.Adj u v`. -/
def mkEdge {u v : Fin n} (huv : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), G.mem_edgeSet.2 huv⟩

lemma exists_edgeEnds (e : G.edgeSet) :
    ∃ p : Fin n × Fin n, p.1 < p.2 ∧ (e : Sym2 (Fin n)) = s(p.1, p.2) := by
  rcases e with ⟨eVal, heMem⟩
  induction eVal using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := (G.mem_edgeSet.1 heMem).ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), hlt, rfl⟩
    · exact ⟨(b, a), hgt, Sym2.eq_swap⟩

/-- Canonical ordered endpoints `(u, v)` with `u < v` of an edge `e : G.edgeSet`. -/
noncomputable def edgeEnds (e : G.edgeSet) : Fin n × Fin n :=
  Classical.choose (exists_edgeEnds G e)

lemma edgeEnds_lt (e : G.edgeSet) : (edgeEnds G e).1 < (edgeEnds G e).2 :=
  (Classical.choose_spec (exists_edgeEnds G e)).1

lemma edgeEnds_eq (e : G.edgeSet) : (e : Sym2 (Fin n)) = s((edgeEnds G e).1, (edgeEnds G e).2) :=
  (Classical.choose_spec (exists_edgeEnds G e)).2

lemma edgeEnds_adj (e : G.edgeSet) : G.Adj (edgeEnds G e).1 (edgeEnds G e).2 := by
  have h := e.2
  rw [edgeEnds_eq G e] at h
  exact G.mem_edgeSet.1 h

/-- Alternating edge-color predicate along a walk starting with required color `c_need`. -/
def IsAltWalk (col : G.edgeSet → Fin N) :
    Fin N → Fin N → ∀ {x y : Fin n}, G.Walk x y → Prop
  | _, _, _, _, SimpleGraph.Walk.nil => True
  | c_need, c_alt, _, _, SimpleGraph.Walk.cons huv q =>
      col (mkEdge G huv) = c_need ∧ IsAltWalk col c_alt c_need q

lemma isAltWalk_append {col : G.edgeSet → Fin N} {x y z : Fin n}
    (p : G.Walk x y) (q : G.Walk y z) {a b : Fin N} :
    IsAltWalk G col a b (p.append q) ↔
      IsAltWalk G col a b p ∧
      IsAltWalk G col (if p.length % 2 = 0 then a else b)
        (if p.length % 2 = 0 then b else a) q := by
  induction p generalizing a b with
  | nil => simp [IsAltWalk]
  | @cons u v w huv p' ih =>
    simp only [SimpleGraph.Walk.cons_append, IsAltWalk, SimpleGraph.Walk.length_cons, ih]
    by_cases hp : p'.length % 2 = 0
    · have hp1 : ¬ ((p'.length + 1) % 2 = 0) := by omega
      simp [hp, hp1, and_assoc]
    · have hp1 : (p'.length + 1) % 2 = 0 := by omega
      simp [hp, hp1, and_assoc]

private lemma walk_reverse_first_edge {u v : Fin n} :
    ∀ {a : Fin n} (r : G.Walk a u) (huv : G.Adj u v), r.IsPath → s(u, v) ∈ r.edges →
      ∃ (r' : G.Walk v a), r.reverse = SimpleGraph.Walk.cons huv r' := by
  intro a r
  induction r with
  | nil => intro _ _ hmem; simp at hmem
  | @cons x y z hxy r₁ ih =>
    intro huv hr hmem
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem₁
    · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        have hu_in_r₁ : z ∈ r₁.support := SimpleGraph.Walk.end_mem_support r₁
        exact ((SimpleGraph.Walk.cons_isPath_iff hxy r₁).1 hr).2 hu_in_r₁
      · cases r₁ with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons _ b _ hub r₂ =>
          exfalso
          have hu_in_r₂ : z ∈ r₂.support := SimpleGraph.Walk.end_mem_support r₂
          have hr₁_path : (SimpleGraph.Walk.cons hub r₂).IsPath := hr.of_cons
          exact ((SimpleGraph.Walk.cons_isPath_iff hub r₂).1 hr₁_path).2 hu_in_r₂
    · obtain ⟨r', hr'⟩ := ih huv hr.of_cons hmem₁
      rw [SimpleGraph.Walk.reverse_cons, hr', SimpleGraph.Walk.cons_append]
      exact ⟨r'.append (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil), rfl⟩

/-- Extract a simple path `q : G.Walk v u` from a simple cycle `p` containing edge `s(u, v)`,
so that `p`'s edges are `s(u, v) :: q.edges` and `s(u, v) ∉ q.edges`. -/
lemma cycle_extract_path {w u v : Fin n} (p : G.Walk w w) (hp : p.IsCycle)
    (he : s(u, v) ∈ p.edges) :
    ∃ (_ : G.Adj u v) (q : G.Walk v u),
      q.IsPath ∧ s(u, v) ∉ q.edges ∧
      p.length = q.length + 1 ∧
      (∀ s : Sym2 (Fin n), s ∈ p.edges ↔ s = s(u, v) ∨ s ∈ q.edges) := by
  have hu_sup : u ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
  let p₁ : G.Walk u u := p.rotate u hu_sup
  have hp₁ : p₁.IsCycle := hp.rotate hu_sup
  have hp₁_len : p₁.length = p.length := SimpleGraph.Walk.length_rotate p u hu_sup
  have hp₁_edges : ∀ s, s ∈ p₁.edges ↔ s ∈ p.edges := fun s =>
    (SimpleGraph.Walk.rotate_edges p u hu_sup).mem_iff
  have he₁ : s(u, v) ∈ p₁.edges := (hp₁_edges _).2 he
  have _huv : G.Adj u v := G.mem_edgeSet.1 (p.edges_subset_edgeSet he)
  cases hp₁_def : p₁ with
  | nil => exact absurd hp₁_def hp₁.ne_nil
  | @cons _ x _ hux q₁ =>
    have hq₁_path : q₁.IsPath := by
      have hnd := hp₁.support_nodup
      rw [hp₁_def] at hnd
      exact SimpleGraph.Walk.IsPath.mk' hnd
    have hnot_ux : s(u, x) ∉ q₁.edges := by
      have hnd := hp₁.edges_nodup
      rw [hp₁_def] at hnd
      exact (List.nodup_cons.1 hnd).1
    by_cases hxv : x = v
    · subst hxv
      refine ⟨hux, q₁, hq₁_path, hnot_ux, ?_, fun s => ?_⟩
      · rw [← hp₁_len, hp₁_def, SimpleGraph.Walk.length_cons]
      · rw [← hp₁_edges s, hp₁_def, SimpleGraph.Walk.edges_cons, List.mem_cons]
    · have he_q₁ : s(u, v) ∈ q₁.edges := by
        rw [hp₁_def, SimpleGraph.Walk.edges_cons, List.mem_cons] at he₁
        rcases he₁ with heq | hq
        · rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact absurd h.symm hxv
          · exact absurd h1 hux.ne
        · exact hq
      obtain ⟨r', hr'⟩ := walk_reverse_first_edge G q₁ _huv hq₁_path he_q₁
      let p₂ : G.Walk u u := p₁.reverse
      have hp₂ : p₂.IsCycle := hp₁.reverse
      let q₂ : G.Walk v u := r'.append (SimpleGraph.Walk.cons hux.symm SimpleGraph.Walk.nil)
      have hp₂_eq : p₂ = SimpleGraph.Walk.cons _huv q₂ := by
        dsimp [p₂, q₂]
        rw [hp₁_def, SimpleGraph.Walk.reverse_cons, hr', SimpleGraph.Walk.cons_append]
      have hq₂_path : q₂.IsPath := by
        have hnd := hp₂.support_nodup
        rw [hp₂_eq] at hnd
        exact SimpleGraph.Walk.IsPath.mk' hnd
      have hnot_mem : s(u, v) ∉ q₂.edges := by
        have hnd := hp₂.edges_nodup
        rw [hp₂_eq] at hnd
        exact (List.nodup_cons.1 hnd).1
      have hlen₂ : p.length = q₂.length + 1 := by
        have h1 : p₂.length = p.length := by
          rw [← hp₁_len]; exact SimpleGraph.Walk.length_reverse p₁
        rw [← h1, hp₂_eq, SimpleGraph.Walk.length_cons]
      refine ⟨_huv, q₂, hq₂_path, hnot_mem, hlen₂, fun s => ?_⟩
      have he₂ : s ∈ p₂.edges ↔ s ∈ p.edges := by
        rw [← hp₁_edges s]
        dsimp [p₂]
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
      rw [← he₂, hp₂_eq, SimpleGraph.Walk.edges_cons, List.mem_cons]

private lemma isAltWalk_of_path_bichromatic {col : G.edgeSet → Fin N}
    (hprop : IsProperEdgeColoringCol G col) :
    ∀ {x y : Fin n} (r : G.Walk x y), r.IsPath →
      ∀ (prev : Fin n) (hpx : G.Adj prev x) (cA cB : Fin N),
        s(prev, x) ∉ r.edges →
        col (mkEdge G hpx) = cA →
        (∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ r.edges → col e = cA ∨ col e = cB) →
        IsAltWalk G col cB cA r := by
  intro x y r
  induction r with
  | nil => intros; trivial
  | @cons x z w hxz r' ih =>
    intro hr_path prev hpx cA cB hnot_mem hcol_px hr_bi
    have hne_edge : mkEdge G hxz ≠ mkEdge G hpx := by
      intro heq
      have hval : s(x, z) = s(prev, x) := congrArg Subtype.val heq
      exact hnot_mem (by simp [hval])
    have hcol_ne : col (mkEdge G hxz) ≠ cA := by
      rw [← hcol_px]
      exact hprop _ _ hne_edge ⟨x, by simp [mkEdge], by simp [mkEdge]⟩
    have hcol_xz : col (mkEdge G hxz) = cB := by
      rcases hr_bi (mkEdge G hxz) (by simp [mkEdge]) with h | h
      · exact absurd h hcol_ne
      · exact h
    have hnot_r' : s(x, z) ∉ r'.edges := (List.nodup_cons.1 hr_path.edges_nodup).1
    have hr'_bi : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ r'.edges → col e = cB ∨ col e = cA := by
      intro e he
      exact (hr_bi e (by simp [he])).symm
    exact ⟨hcol_xz, ih hr_path.of_cons x hxz cB cA hnot_r' hcol_xz hr'_bi⟩

/-- In a proper edge coloring `col`, any simple path `q : G.Walk v u` completing a bichromatic
cycle with edge `s(u, v)` strictly alternates in both directions and has odd length (`≥ 3`). -/
lemma isAltWalk_of_proper_bichromatic {u v : Fin n} (huv : G.Adj u v) (q : G.Walk v u)
    (hq_path : q.IsPath) (hnot_mem : s(u, v) ∉ q.edges)
    {col : G.edgeSet → Fin N} (hprop : IsProperEdgeColoringCol G col)
    {c₁ c₂ : Fin N}
    (hbi : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ (SimpleGraph.Walk.cons huv q).edges →
      col e = c₁ ∨ col e = c₂) :
    let a₀ := col (mkEdge G huv)
    let b₀ := if a₀ = c₁ then c₂ else c₁
    a₀ ≠ b₀ ∧ IsAltWalk G col b₀ a₀ q ∧ IsAltWalk G col b₀ a₀ q.reverse ∧ q.length % 2 = 1 := by
  intro a₀ b₀
  have ha₀_mem : a₀ = c₁ ∨ a₀ = c₂ := hbi (mkEdge G huv) (by simp [mkEdge])
  have hq_bi : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ q.edges → col e = a₀ ∨ col e = b₀ := by
    intro e he
    rcases hbi e (by simp [he]) with h | h
    · by_cases h1 : a₀ = c₁
      · left; exact h.trans h1.symm
      · right; simp [b₀, h1, h]
    · by_cases h1 : a₀ = c₁
      · right; simp [b₀, h1, h]
      · have ha2 : a₀ = c₂ := ha₀_mem.resolve_left h1
        left; exact h.trans ha2.symm
  have halt_fwd : IsAltWalk G col b₀ a₀ q :=
    isAltWalk_of_path_bichromatic G hprop q hq_path u huv a₀ b₀ hnot_mem rfl hq_bi
  have hrev_not : s(v, u) ∉ q.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    exact hnot_mem
  have hrev_bi : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ q.reverse.edges → col e = a₀ ∨ col e = b₀ := by
    intro e he
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact hq_bi e he
  have hcol_vu : col (mkEdge G huv.symm) = a₀ := by
    have he : mkEdge G huv.symm = mkEdge G huv := Subtype.ext Sym2.eq_swap
    rw [he]
  have halt_rev : IsAltWalk G col b₀ a₀ q.reverse :=
    isAltWalk_of_path_bichromatic G hprop q.reverse hq_path.reverse v huv.symm a₀ b₀ hrev_not hcol_vu hrev_bi
  have hab : a₀ ≠ b₀ := by
    cases q with
    | nil => exact absurd rfl huv.ne
    | @cons _ z _ hvz q' =>
      have hne_e : mkEdge G hvz ≠ mkEdge G huv := by
        intro heq
        have hval : s(v, z) = s(u, v) := congrArg Subtype.val heq
        exact hnot_mem (by rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left; exact hval.symm)
      have hne_col : col (mkEdge G hvz) ≠ a₀ :=
        hprop _ _ hne_e ⟨v, by simp [mkEdge], by simp [mkEdge]⟩
      rw [halt_fwd.1] at hne_col
      exact hne_col.symm
  have hodd : q.length % 2 = 1 := by
    have hlast_col : ∀ {x y : Fin n} (r : G.Walk x y) (cA cB : Fin N),
        IsAltWalk G col cA cB r →
        ∀ (w : Fin n) (hw : G.Adj y w) (r' : G.Walk w x),
          r.reverse = SimpleGraph.Walk.cons hw r' →
          col (mkEdge G hw) = (if r.length % 2 = 0 then cB else cA) := by
      intro x y r
      induction r with
      | nil =>
        intro _ _ _ _ _ _ hrev
        have := congrArg SimpleGraph.Walk.length hrev
        simp at this
      | @cons a b d hab_e r₁ ih =>
        intro cA cB halt_r w hw r' hrev_eq
        cases r₁ with
        | nil =>
          have hcons : (SimpleGraph.Walk.cons hab_e SimpleGraph.Walk.nil).reverse =
              SimpleGraph.Walk.cons hab_e.symm SimpleGraph.Walk.nil := rfl
          rw [hcons] at hrev_eq
          have hw_eq : a = w := by cases hrev_eq; rfl
          subst hw_eq
          have he : mkEdge G hw = mkEdge G hab_e := Subtype.ext Sym2.eq_swap
          rw [he]; simpa using halt_r.1
        | @cons _ e _ hbe r₂ =>
          cases hrev1 : (SimpleGraph.Walk.cons hbe r₂).reverse with
          | nil =>
            exfalso
            have := congrArg SimpleGraph.Walk.length hrev1
            simp at this
          | @cons _ w₁ _ hdw₁ r₁' =>
            have hrev_cons : (SimpleGraph.Walk.cons hab_e (SimpleGraph.Walk.cons hbe r₂)).reverse =
                SimpleGraph.Walk.cons hdw₁ (r₁'.append (SimpleGraph.Walk.cons hab_e.symm SimpleGraph.Walk.nil)) := by
              rw [SimpleGraph.Walk.reverse_cons, hrev1, SimpleGraph.Walk.cons_append]
            rw [hrev_cons] at hrev_eq
            have hw_eq : w₁ = w := by cases hrev_eq; rfl
            subst hw_eq
            have hih := ih cB cA halt_r.2 w₁ hdw₁ r₁' hrev1
            simp only [SimpleGraph.Walk.length_cons] at hih ⊢
            by_cases hpar : (r₂.length + 1) % 2 = 0
            · have hpar1 : ¬ ((r₂.length + 1 + 1) % 2 = 0) := by omega
              simpa [hpar, hpar1] using hih
            · have hpar1 : (r₂.length + 1 + 1) % 2 = 0 := by omega
              simpa [hpar, hpar1] using hih
    cases hqr : q.reverse with
    | nil =>
      exfalso
      have hlen : q.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hqr
        simpa using this
      cases q with
      | nil => exact huv.ne rfl
      | cons _ _ => simp at hlen
    | @cons _ z _ huz q' =>
      have h1 := hlast_col q b₀ a₀ halt_fwd z huz q' hqr
      have h2 : col (mkEdge G huz) = b₀ := by
        rw [hqr] at halt_rev
        exact halt_rev.1
      rw [h2] at h1
      by_cases hev : q.length % 2 = 0
      · simp only [hev, ↓reduceIte] at h1
        exact absurd h1.symm hab
      · omega
  exact ⟨hab, halt_fwd, halt_rev, hodd⟩

lemma walk_cons_of_ne {a b : Fin n} (hab : a ≠ b) (w : G.Walk a b) :
    ∃ (c : Fin n) (hac : G.Adj a c) (w' : G.Walk c b), w = SimpleGraph.Walk.cons hac w' := by
  cases w with
  | nil => exact absurd rfl hab
  | @cons _ c _ hac w' => exact ⟨c, hac, w', rfl⟩

/-- Elementary finite geometric-series bound `∑_{k ∈ Icc 0 M} t^k ≤ 1 / (1 - t)` for `0 ≤ t < 1`. -/
lemma geom_sum_Icc_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 0 M, t ^ k ≤ (1 - t)⁻¹ := by
  have h1t_pos : 0 < 1 - t := sub_pos.2 ht1
  have hrange : ∀ m : ℕ, Finset.Icc 0 m = Finset.range (m + 1) := fun m => by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]; omega
  have hmul : (1 - t) * ∑ k ∈ Finset.Icc 0 M, t ^ k = 1 - t ^ (M + 1) := by
    rw [Finset.mul_sum, hrange M]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hle1 : (1 - t) * ∑ k ∈ Finset.Icc 0 M, t ^ k ≤ 1 := by
    rw [hmul]
    have hpow : 0 ≤ t ^ (M + 1) := pow_nonneg ht0 _
    linarith
  have h2 := (le_inv_mul_iff₀ h1t_pos).2 (by simpa [mul_comm] using hle1)
  simpa using h2

end EdgeAndWalkHelpers

section TraceHelpers

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (Φ : G.edgeSet → Option (Fin N))

/-- The subtype of blank edges under partial coloring `Φ`. -/
abbrev GraphBlank := {e : G.edgeSet // Φ e = none}

/-- Blank neighbors of vertex `u` under `Φ`. -/
noncomputable def blankNbrs (u : Fin n) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun v => ∃ h : G.Adj u v, Φ (mkEdge G h) = none

lemma card_blankNbrs_le (u : Fin n) : (blankNbrs G Φ u).card ≤ graphBlankDeg G Φ u := by
  classical
  have hcard : (blankNbrs G Φ u).attach.card ≤
      (Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n)) ∧ Φ e = none)).card := by
    refine Finset.card_le_card_of_injOn
      (fun v : {x // x ∈ blankNbrs G Φ u} => mkEdge G ((Finset.mem_filter.1 v.2).2).choose) ?_ ?_
    · intro v _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [mkEdge],
        ((Finset.mem_filter.1 v.2).2).choose_spec⟩
    · intro v₁ _ v₂ _ heq
      have hval : s(u, v₁.1) = s(u, v₂.1) := congrArg Subtype.val heq
      apply Subtype.ext
      rcases Sym2.eq_iff.1 hval with ⟨_, h⟩ | ⟨hu1, _⟩
      · exact h
      · exact absurd hu1 (((Finset.mem_filter.1 v₂.2).2).choose).ne
  simpa [graphBlankDeg] using hcard

/-- Old colors appearing on edges incident to vertex `u` under `Φ`. -/
noncomputable def oldIncidentColors (u : Fin n) : Finset (Fin N) :=
  by
    classical
    exact Finset.univ.filter fun a => ∃ (v : Fin n) (h : G.Adj u v), Φ (mkEdge G h) = some a

lemma card_oldIncidentColors_le (u : Fin n) : (oldIncidentColors G Φ u).card ≤ G.maxDegree := by
  classical
  have hdeg : (oldIncidentColors G Φ u).attach.card ≤ (G.neighborFinset u).card := by
    refine Finset.card_le_card_of_injOn
      (fun a : {x // x ∈ oldIncidentColors G Φ u} => ((Finset.mem_filter.1 a.2).2).choose) ?_ ?_
    · intro a _
      have hspec := ((Finset.mem_filter.1 a.2).2).choose_spec
      exact (G.mem_neighborFinset u _).2 hspec.choose
    · intro a₁ _ a₂ _ heq
      set v₁ := ((Finset.mem_filter.1 a₁.2).2).choose
      set v₂ := ((Finset.mem_filter.1 a₂.2).2).choose
      have hs₁ := ((Finset.mem_filter.1 a₁.2).2).choose_spec
      have hs₂ := ((Finset.mem_filter.1 a₂.2).2).choose_spec
      have h1 : Φ (mkEdge G hs₁.choose) = some a₁.1 := hs₁.choose_spec
      have h2 : Φ (mkEdge G hs₂.choose) = some a₂.1 := hs₂.choose_spec
      have he_eq : mkEdge G hs₁.choose = mkEdge G hs₂.choose :=
        Subtype.ext (congrArg (fun v => s(u, v)) heq)
      exact Subtype.ext (Option.some.inj (h1.symm.trans ((congrArg Φ he_eq).trans h2)))
  rw [Finset.card_attach, G.card_neighborFinset_eq_degree] at hdeg
  exact hdeg.trans (G.degree_le_maxDegree u)

/-- Unique old neighbor of `u` along color `c`, if one exists. -/
noncomputable def oldStep (u : Fin n) (c : Fin N) : Option (Fin n) :=
  by
    classical
    exact if h : ∃ v : Fin n, ∃ hadj : G.Adj u v, Φ (mkEdge G hadj) = some c then
      some h.choose
    else none

lemma oldStep_eq_some_of_proper (hprop : IsProperPartialGraphColoring G Φ)
    {u v : Fin n} (huv : G.Adj u v) {c : Fin N} (hcol : Φ (mkEdge G huv) = some c) :
    oldStep G Φ u c = some v := by
  classical
  have hex : ∃ w : Fin n, ∃ hadj : G.Adj u w, Φ (mkEdge G hadj) = some c := ⟨v, huv, hcol⟩
  simp only [oldStep, hex, ↓reduceDIte]
  congr 1
  set w := hex.choose
  have hw := hex.choose_spec
  by_contra hne
  have he_ne : mkEdge G hw.choose ≠ mkEdge G huv := by
    intro heq
    have hval : s(u, w) = s(u, v) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.1 hval with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hne h
    · exact huv.ne h1
  exact hprop _ _ he_ne ⟨u, by simp [mkEdge], by simp [mkEdge]⟩ c hw.choose_spec hcol

lemma oldStep_eq_none_of_missing {u : Fin n} {c : Fin N}
    (hmiss : ∀ (v : Fin n) (huv : G.Adj u v), Φ (mkEdge G huv) ≠ some c) :
    oldStep G Φ u c = none := by
  classical
  have hno : ¬ ∃ w : Fin n, ∃ hadj : G.Adj u w, Φ (mkEdge G hadj) = some c := by
    rintro ⟨w, hw, hcol⟩
    exact hmiss w hw hcol
  simp [oldStep, hno]

/-- Deterministic forced alternating trace along old edges of colors `(c_cur, c_alt)`, stopping at
the first missing required color (or after `fuel` steps). -/
noncomputable def traceOld : ℕ → Fin n → Fin N → Fin N → Fin n × Fin N
  | 0, u, c_cur, _ => (u, c_cur)
  | fuel + 1, u, c_cur, c_alt =>
      match oldStep G Φ u c_cur with
      | some v => traceOld fuel v c_alt c_cur
      | none => (u, c_cur)

lemma traceOld_of_all_old (hprop : IsProperPartialGraphColoring G Φ)
    {col : G.edgeSet → Fin N} (hext : ∀ e c, Φ e = some c → col e = c)
    {x y : Fin n} (p : G.Walk x y) {a b : Fin N}
    (halt : IsAltWalk G col a b p)
    (hall_old : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges → Φ e ≠ none)
    (hstop : ∀ (z : Fin n) (hyz : G.Adj y z),
      Φ (mkEdge G hyz) ≠ some (if p.length % 2 = 0 then a else b)) :
    ∀ fuel : ℕ, p.length ≤ fuel →
      traceOld G Φ fuel x a b = (y, if p.length % 2 = 0 then a else b) := by
  induction p generalizing a b with
  | nil =>
    intro fuel _
    cases fuel with
    | zero => simp [traceOld]
    | succ fuel' =>
      simp only [SimpleGraph.Walk.length_nil, Nat.zero_mod, ↓reduceIte] at hstop ⊢
      simp [traceOld, oldStep_eq_none_of_missing G Φ hstop]
  | @cons u v w huv q ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hfirst_old : Φ (mkEdge G huv) ≠ none :=
        hall_old (mkEdge G huv) (by simp [mkEdge])
      rcases Option.ne_none_iff_exists'.1 hfirst_old with ⟨c₀, hc₀⟩
      have hc₀_eq : c₀ = a := (hext _ _ hc₀).symm.trans halt.1
      subst hc₀_eq
      have hstep : oldStep G Φ u c₀ = some v := oldStep_eq_some_of_proper G Φ hprop huv hc₀
      have hq_old : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ q.edges → Φ e ≠ none :=
        fun e he => hall_old e (by simp [he])
      have hpar_eq : (if (SimpleGraph.Walk.cons huv q).length % 2 = 0 then c₀ else b) =
          (if q.length % 2 = 0 then b else c₀) := by
        simp only [SimpleGraph.Walk.length_cons]
        by_cases hq : q.length % 2 = 0
        · have hq1 : ¬ ((q.length + 1) % 2 = 0) := by omega
          simp [hq, hq1]
        · have hq1 : (q.length + 1) % 2 = 0 := by omega
          simp [hq, hq1]
      rw [hpar_eq] at hstop ⊢
      simp only [traceOld, hstep]
      exact ih halt.2 hq_old hstop fuel' (by simpa using hfuel)

/-- The finset of `(blank edge, assigned color)` pairs occurring along a walk `p`. -/
noncomputable def walkBlankAssign {x y : Fin n} (p : G.Walk x y) (col : G.edgeSet → Fin N) :
    Finset (GraphBlank G Φ × Fin N) :=
  by
    classical
    exact Finset.univ.filter fun ec => (ec.1.1 : Sym2 (Fin n)) ∈ p.edges ∧ col ec.1.1 = ec.2

lemma walkBlankAssign_nil (x : Fin n) (col : G.edgeSet → Fin N) :
    walkBlankAssign G Φ (SimpleGraph.Walk.nil : G.Walk x x) col = ∅ := by
  classical
  ext ec; simp [walkBlankAssign]

lemma walkBlankAssign_cons_old {u v w : Fin n} (huv : G.Adj u v) (q : G.Walk v w)
    (col : G.edgeSet → Fin N) (hold : Φ (mkEdge G huv) ≠ none) :
    walkBlankAssign G Φ (SimpleGraph.Walk.cons huv q) col = walkBlankAssign G Φ q col := by
  classical
  ext ⟨e, c⟩
  simp only [walkBlankAssign, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.Walk.edges_cons, List.mem_cons]
  constructor
  · rintro ⟨hmem | hmem, hcol⟩
    · exfalso
      have he : e.1 = mkEdge G huv := Subtype.ext hmem
      exact hold (he ▸ e.2)
    · exact ⟨hmem, hcol⟩
  · rintro ⟨hmem, hcol⟩
    exact ⟨Or.inr hmem, hcol⟩

lemma walkBlankAssign_cons_blank {u v w : Fin n} (huv : G.Adj u v) (q : G.Walk v w)
    (col : G.edgeSet → Fin N) (hbl : Φ (mkEdge G huv) = none) :
    walkBlankAssign G Φ (SimpleGraph.Walk.cons huv q) col =
      insert (⟨mkEdge G huv, hbl⟩, col (mkEdge G huv)) (walkBlankAssign G Φ q col) := by
  classical
  ext ⟨e, c⟩
  simp only [walkBlankAssign, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    SimpleGraph.Walk.edges_cons, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem | hmem, hcol⟩
    · left
      have he : e.1 = mkEdge G huv := Subtype.ext hmem
      exact ⟨Subtype.ext he, (he ▸ hcol).symm⟩
    · right; exact ⟨hmem, hcol⟩
  · rintro (⟨he, rfl⟩ | ⟨hmem, hcol⟩)
    · have he1 : e.1 = mkEdge G huv := congrArg Subtype.val he
      exact ⟨Or.inl (congrArg Subtype.val he1), by rw [he1]⟩
    · exact ⟨Or.inr hmem, hcol⟩

lemma card_image_fst_walkBlankAssign {x y : Fin n} (p : G.Walk x y) (col : G.edgeSet → Fin N) :
    ((walkBlankAssign G Φ p col).image Prod.fst).card = (walkBlankAssign G Φ p col).card := by
  classical
  refine Finset.card_image_of_injOn fun a ha b hb hfst => ?_
  have ha' := (Finset.mem_filter.1 ha).2.2
  have hb' := (Finset.mem_filter.1 hb).2.2
  exact Prod.ext hfst (by rw [← ha', ← hb', hfst])

lemma split_first_blank {x y : Fin n} (p : G.Walk x y) {col : G.edgeSet → Fin N} {a b : Fin N}
    (halt : IsAltWalk G col a b p)
    (hne : (walkBlankAssign G Φ p col).Nonempty) :
    ∃ (x' y' : Fin n) (hxy : G.Adj x' y') (hbl : Φ (mkEdge G hxy) = none)
      (p_old : G.Walk x x') (p_rest : G.Walk y' y),
      p = p_old.append (SimpleGraph.Walk.cons hxy p_rest) ∧
      (∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p_old.edges → Φ e ≠ none) ∧
      IsAltWalk G col a b p_old ∧
      col (mkEdge G hxy) = (if p_old.length % 2 = 0 then a else b) ∧
      IsAltWalk G col (if p_old.length % 2 = 0 then b else a)
        (if p_old.length % 2 = 0 then a else b) p_rest ∧
      walkBlankAssign G Φ p col =
        insert (⟨mkEdge G hxy, hbl⟩, col (mkEdge G hxy)) (walkBlankAssign G Φ p_rest col) := by
  induction p generalizing a b with
  | nil =>
    rw [walkBlankAssign_nil] at hne
    exact absurd hne Finset.not_nonempty_empty
  | @cons u v w huv q ih =>
    by_cases hbl : Φ (mkEdge G huv) = none
    · refine ⟨u, v, huv, hbl, SimpleGraph.Walk.nil, q, rfl, ?_, trivial, ?_, ?_, ?_⟩
      · intro e he; simp at he
      · simpa using halt.1
      · simpa using halt.2
      · exact walkBlankAssign_cons_blank G Φ huv q col hbl
    · rw [walkBlankAssign_cons_old G Φ huv q col hbl] at hne
      obtain ⟨x', y', hxy, hbl', q_old, q_rest, hq_eq, hq_old, hq_alt, hcol_xy, hrest_alt, hba⟩ :=
        ih halt.2 hne
      have hpar : (if (SimpleGraph.Walk.cons huv q_old).length % 2 = 0 then a else b) =
          (if q_old.length % 2 = 0 then b else a) := by
        simp only [SimpleGraph.Walk.length_cons]
        by_cases h : q_old.length % 2 = 0
        · have h1 : ¬ ((q_old.length + 1) % 2 = 0) := by omega
          simp [h, h1]
        · have h1 : (q_old.length + 1) % 2 = 0 := by omega
          simp [h, h1]
      have hpar2 : (if (SimpleGraph.Walk.cons huv q_old).length % 2 = 0 then b else a) =
          (if q_old.length % 2 = 0 then a else b) := by
        simp only [SimpleGraph.Walk.length_cons]
        by_cases h : q_old.length % 2 = 0
        · have h1 : ¬ ((q_old.length + 1) % 2 = 0) := by omega
          simp [h, h1]
        · have h1 : (q_old.length + 1) % 2 = 0 := by omega
          simp [h, h1]
      refine ⟨x', y', hxy, hbl', SimpleGraph.Walk.cons huv q_old, q_rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_append, hq_eq]
      · intro e he
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with heq | he_q
        · have : e = mkEdge G huv := Subtype.ext heq
          exact this ▸ hbl
        · exact hq_old e he_q
      · exact ⟨halt.1, hq_alt⟩
      · rw [hpar]; exact hcol_xy
      · rw [hpar, hpar2]; exact hrest_alt
      · rw [walkBlankAssign_cons_old G Φ huv q col hbl, hba]

/-- Optional blank edge between `x` and `y`. -/
noncomputable def blankEdgeOpt (x y : Fin n) : Option (GraphBlank G Φ) :=
  by
    classical
    exact if h : ∃ hadj : G.Adj x y, Φ (mkEdge G hadj) = none then
      some ⟨mkEdge G h.choose, h.choose_spec⟩
    else none

lemma blankEdgeOpt_eq_some {x y : Fin n} (hxy : G.Adj x y) (hbl : Φ (mkEdge G hxy) = none) :
    blankEdgeOpt G Φ x y = some ⟨mkEdge G hxy, hbl⟩ := by
  classical
  have hex : ∃ hadj : G.Adj x y, Φ (mkEdge G hadj) = none := ⟨hxy, hbl⟩
  simp only [blankEdgeOpt, hex, ↓reduceDIte]

/-- Step-4 deterministic blank-step generator with bridge test at `k = 0`. -/
noncomputable def traceStepSet (u₀ : Fin n) (a₀ b₀ : Fin N) :
    ℕ → Fin n → Fin N → Fin N → Finset (Finset (GraphBlank G Φ × Fin N))
  | 0, curr, c_need, c_alt =>
      by
        classical
        let pF := traceOld G Φ n curr c_need c_alt
        let pB := traceOld G Φ n u₀ b₀ a₀
        exact match blankEdgeOpt G Φ pF.1 pB.1 with
          | some e => {{(e, pF.2)}}
          | none => ∅
  | k + 1, curr, c_need, c_alt =>
      by
        classical
        let pF := traceOld G Φ n curr c_need c_alt
        let c_next := if pF.2 = c_need then c_alt else c_need
        exact (blankNbrs G Φ pF.1).biUnion fun y =>
          match blankEdgeOpt G Φ pF.1 y with
          | some e => (traceStepSet u₀ a₀ b₀ k y c_next pF.2).image (insert (e, pF.2))
          | none => ∅

lemma card_traceStepSet_le {d_bl : ℕ} (hd : ∀ v : Fin n, graphBlankDeg G Φ v ≤ d_bl)
    (u₀ : Fin n) (a₀ b₀ : Fin N) :
    ∀ (k : ℕ) (curr : Fin n) (c_need c_alt : Fin N),
      (traceStepSet G Φ u₀ a₀ b₀ k curr c_need c_alt).card ≤ d_bl ^ k := by
  intro k
  induction k with
  | zero =>
    intro curr c_need c_alt
    simp only [traceStepSet, pow_zero]
    cases blankEdgeOpt G Φ (traceOld G Φ n curr c_need c_alt).1 (traceOld G Φ n u₀ b₀ a₀).1 <;> simp
  | succ k ih =>
    intro curr c_need c_alt
    dsimp only [traceStepSet]
    calc
      _ ≤ (blankNbrs G Φ (traceOld G Φ n curr c_need c_alt).1).card * d_bl ^ k := by
            refine Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_
            cases blankEdgeOpt G Φ (traceOld G Φ n curr c_need c_alt).1 y with
            | none => simp
            | some e => exact Finset.card_image_le.trans (ih y _ _)
      _ ≤ d_bl * d_bl ^ k :=
            Nat.mul_le_mul_right _ ((card_blankNbrs_le G Φ _).trans (hd _))
      _ = d_bl ^ (k + 1) := (pow_succ' _ _).symm

lemma walkBlankAssign_mem_traceStepSet (hprop : IsProperPartialGraphColoring G Φ)
    {col : G.edgeSet → Fin N} (hext : ∀ e c, Φ e = some c → col e = c)
    (hmiss : ∀ e : GraphBlank G Φ, IsColorMissingAtEnds G Φ e.1 (col e.1))
    {u₀ : Fin n} {a₀ b₀ : Fin N} (hab : a₀ ≠ b₀) :
    ∀ (k : ℕ) (curr : Fin n) (c_need c_alt : Fin N) (q : G.Walk curr u₀),
      q.IsPath →
      ((c_need = a₀ ∧ c_alt = b₀) ∨ (c_need = b₀ ∧ c_alt = a₀)) →
      IsAltWalk G col c_need c_alt q →
      IsAltWalk G col b₀ a₀ q.reverse →
      (walkBlankAssign G Φ q col).card = k + 1 →
      walkBlankAssign G Φ q col ∈ traceStepSet G Φ u₀ a₀ b₀ k curr c_need c_alt := by
  intro k
  induction k with
  | zero =>
    intro curr c_need c_alt q hq_path _ halt hrev hcard
    have hne : (walkBlankAssign G Φ q col).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x', y', hxy, hbl, p_old, p_rest, hq_eq, hp_old, halt_old, hcol_xy, _, hba⟩ :=
      split_first_blank G Φ q halt hne
    have hlen_q : q.length ≤ n := by
      have hsup := hq_path.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hsup
      omega
    have hnot_in_rest : (⟨mkEdge G hxy, hbl⟩, col (mkEdge G hxy)) ∉
        walkBlankAssign G Φ p_rest col := by
      intro hmem
      have he_in : s(x', y') ∈ p_rest.edges := (Finset.mem_filter.1 hmem).2.1
      have hnodup : q.edges.Nodup := hq_path.edges_nodup
      rw [hq_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.nodup_append] at hnodup
      exact (List.nodup_cons.1 hnodup.2.1).1 he_in
    have hrest_empty : walkBlankAssign G Φ p_rest col = ∅ := by
      rw [hba, Finset.card_insert_of_notMem hnot_in_rest] at hcard
      exact Finset.card_eq_zero.1 (by omega)
    have hrest_all_old : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p_rest.edges → Φ e ≠ none := by
      intro e he hnone
      have hmem : (⟨e, hnone⟩, col e) ∈ walkBlankAssign G Φ p_rest col := by
        classical
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he, rfl⟩
      rw [hrest_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hmiss_e : IsColorMissingAtEnds G Φ (mkEdge G hxy) (col (mkEdge G hxy)) :=
      hmiss ⟨mkEdge G hxy, hbl⟩
    have hstop_F : ∀ (z : Fin n) (hxz : G.Adj x' z),
        Φ (mkEdge G hxz) ≠ some (if p_old.length % 2 = 0 then c_need else c_alt) := by
      intro z hxz hcolz
      rw [← hcol_xy] at hcolz
      by_cases hzy : z = y'
      · subst hzy; rw [hbl] at hcolz; simp at hcolz
      · have he_ne : mkEdge G hxz ≠ mkEdge G hxy := by
          intro heq
          have hval : s(x', z) = s(x', y') := congrArg Subtype.val heq
          rcases Sym2.eq_iff.1 hval with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hzy h
          · exact hxy.ne h1
        exact hmiss_e (mkEdge G hxz) he_ne ⟨x', by simp [mkEdge], by simp [mkEdge]⟩ hcolz
    have hp_old_len : p_old.length ≤ n := by
      have : q.length = p_old.length + (p_rest.length + 1) := by
        rw [hq_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      omega
    have htraceF : traceOld G Φ n curr c_need c_alt = (x', col (mkEdge G hxy)) := by
      rw [hcol_xy]
      exact traceOld_of_all_old G Φ hprop hext p_old halt_old hp_old hstop_F n hp_old_len
    have hrev_split : IsAltWalk G col b₀ a₀
        (p_rest.reverse.append (SimpleGraph.Walk.cons hxy.symm p_old.reverse)) := by
      rw [hq_eq, SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_cons] at hrev
      have hwalk_eq :
          (p_rest.reverse.append (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil)).append p_old.reverse =
            p_rest.reverse.append (SimpleGraph.Walk.cons hxy.symm p_old.reverse) := by
        rw [← SimpleGraph.Walk.append_assoc]
        rfl
      rwa [hwalk_eq] at hrev
    have hrev_parts := (isAltWalk_append G p_rest.reverse _).1 hrev_split
    have hcol_xy_rev : col (mkEdge G hxy) =
        (if p_rest.reverse.length % 2 = 0 then b₀ else a₀) := by
      have h1 := hrev_parts.2.1
      have he : mkEdge G hxy.symm = mkEdge G hxy := Subtype.ext Sym2.eq_swap
      rwa [he] at h1
    have hrev_all_old : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p_rest.reverse.edges → Φ e ≠ none := by
      intro e he
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
      exact hrest_all_old e he
    have hstop_B : ∀ (z : Fin n) (hyz : G.Adj y' z),
        Φ (mkEdge G hyz) ≠ some (if p_rest.reverse.length % 2 = 0 then b₀ else a₀) := by
      intro z hyz hcolz
      rw [← hcol_xy_rev] at hcolz
      by_cases hzx : z = x'
      · subst hzx
        have he : mkEdge G hyz = mkEdge G hxy := Subtype.ext Sym2.eq_swap
        rw [he, hbl] at hcolz; simp at hcolz
      · have he_ne : mkEdge G hyz ≠ mkEdge G hxy := by
          intro heq
          have hval : s(y', z) = s(x', y') := congrArg Subtype.val heq
          rcases Sym2.eq_iff.1 hval with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hxy.ne h1.symm
          · exact hzx h2
        exact hmiss_e (mkEdge G hyz) he_ne ⟨y', by simp [mkEdge], by simp [mkEdge]⟩ hcolz
    have hp_rest_len : p_rest.reverse.length ≤ n := by
      rw [SimpleGraph.Walk.length_reverse]
      have : q.length = p_old.length + (p_rest.length + 1) := by
        rw [hq_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      omega
    have htraceB : traceOld G Φ n u₀ b₀ a₀ = (y', col (mkEdge G hxy)) := by
      rw [hcol_xy_rev]
      exact traceOld_of_all_old G Φ hprop hext p_rest.reverse hrev_parts.1 hrev_all_old hstop_B n hp_rest_len
    rw [hba, hrest_empty]
    dsimp only [traceStepSet]
    rw [htraceF, htraceB, blankEdgeOpt_eq_some G Φ hxy hbl]
    simp
  | succ k ih =>
    intro curr c_need c_alt q hq_path hpair halt hrev hcard
    have hne : (walkBlankAssign G Φ q col).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x', y', hxy, hbl, p_old, p_rest, hq_eq, hp_old, halt_old, hcol_xy, halt_rest, hba⟩ :=
      split_first_blank G Φ q halt hne
    have hlen_q : q.length ≤ n := by
      have hsup := hq_path.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hsup
      omega
    have hnot_in_rest : (⟨mkEdge G hxy, hbl⟩, col (mkEdge G hxy)) ∉
        walkBlankAssign G Φ p_rest col := by
      intro hmem
      have he_in : s(x', y') ∈ p_rest.edges := (Finset.mem_filter.1 hmem).2.1
      have hnodup : q.edges.Nodup := hq_path.edges_nodup
      rw [hq_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.nodup_append] at hnodup
      exact (List.nodup_cons.1 hnodup.2.1).1 he_in
    have hrest_card : (walkBlankAssign G Φ p_rest col).card = k + 1 := by
      rw [hba, Finset.card_insert_of_notMem hnot_in_rest] at hcard
      omega
    have hmiss_e : IsColorMissingAtEnds G Φ (mkEdge G hxy) (col (mkEdge G hxy)) :=
      hmiss ⟨mkEdge G hxy, hbl⟩
    have hstop_F : ∀ (z : Fin n) (hxz : G.Adj x' z),
        Φ (mkEdge G hxz) ≠ some (if p_old.length % 2 = 0 then c_need else c_alt) := by
      intro z hxz hcolz
      rw [← hcol_xy] at hcolz
      by_cases hzy : z = y'
      · subst hzy; rw [hbl] at hcolz; simp at hcolz
      · have he_ne : mkEdge G hxz ≠ mkEdge G hxy := by
          intro heq
          have hval : s(x', z) = s(x', y') := congrArg Subtype.val heq
          rcases Sym2.eq_iff.1 hval with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hzy h
          · exact hxy.ne h1
        exact hmiss_e (mkEdge G hxz) he_ne ⟨x', by simp [mkEdge], by simp [mkEdge]⟩ hcolz
    have hp_old_len : p_old.length ≤ n := by
      have : q.length = p_old.length + (p_rest.length + 1) := by
        rw [hq_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      omega
    have htraceF : traceOld G Φ n curr c_need c_alt = (x', col (mkEdge G hxy)) := by
      rw [hcol_xy]
      exact traceOld_of_all_old G Φ hprop hext p_old halt_old hp_old hstop_F n hp_old_len
    have hrest_path : p_rest.IsPath := by
      rw [hq_eq] at hq_path
      have hsup : p_rest.support.Sublist (p_old.append (SimpleGraph.Walk.cons hxy p_rest)).support := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.sublist_append_right _ _
      exact SimpleGraph.Walk.IsPath.mk' (hq_path.support_nodup.sublist hsup)
    have hrev_rest : IsAltWalk G col b₀ a₀ p_rest.reverse := by
      rw [hq_eq, SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_cons] at hrev
      have hwalk_eq :
          (p_rest.reverse.append (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil)).append p_old.reverse =
            p_rest.reverse.append (SimpleGraph.Walk.cons hxy.symm p_old.reverse) := by
        rw [← SimpleGraph.Walk.append_assoc]
        rfl
      rw [hwalk_eq] at hrev
      exact ((isAltWalk_append G p_rest.reverse _).1 hrev).1
    have hne_ca : c_need ≠ c_alt := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    have hc_next_eq :
        (if col (mkEdge G hxy) = c_need then c_alt else c_need) =
          (if p_old.length % 2 = 0 then c_alt else c_need) := by
      rw [hcol_xy]
      by_cases h : p_old.length % 2 = 0 <;> simp [h, hne_ca.symm]
    have hpair_next :
        ((if p_old.length % 2 = 0 then c_alt else c_need) = a₀ ∧ col (mkEdge G hxy) = b₀) ∨
        ((if p_old.length % 2 = 0 then c_alt else c_need) = b₀ ∧ col (mkEdge G hxy) = a₀) := by
      rw [hcol_xy]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        by_cases h : p_old.length % 2 = 0 <;> simp [h]
    have hih_mem := ih y' (if p_old.length % 2 = 0 then c_alt else c_need)
      (col (mkEdge G hxy)) p_rest hrest_path hpair_next
      (by rwa [← hcol_xy] at halt_rest) hrev_rest hrest_card
    have hy'_mem : y' ∈ blankNbrs G Φ x' := by
      classical
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy, hbl⟩
    dsimp only [traceStepSet]
    rw [htraceF]
    simp only [Finset.mem_biUnion]
    refine ⟨y', hy'_mem, ?_⟩
    rw [blankEdgeOpt_eq_some G Φ hxy hbl]
    simp only [Finset.mem_image]
    refine ⟨walkBlankAssign G Φ p_rest col, ?_, hba.symm⟩
    rwa [hc_next_eq]

end TraceHelpers

end CFJM.ColoringApps
