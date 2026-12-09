import CFJM.Contracts

/-!
# Theorem 4(b) (`thm:berge`(b)): Fresh-Palette Berge-Acyclic Hypergraph Edge Coloring

Given the post-erasure partial coloring `Φ₁` from `ErasurePkg.bergeCommon`, completes all
blank hyperedges independently from a disjoint uniform fresh palette of size
`q = ⌈(E₀ / 64) * D⌉` via `variable_lll_completion` (`ω = 2`), verifying all four charges
from Section 6.2 & Section 7.2 (incident pairs, mixed Berge squares, all-fresh `2h`-cycles,
and longer mixed `2h`-cycles).
-/

namespace CFJM.ColoringApps

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

/-- Blank hyperedges under partial coloring `Φ`. -/
private abbrev HyperBlank {n m r Q : ℕ} (_H : UniformHypergraph (Fin n) (Fin m) r)
    (Φ : Fin m → Option (Fin Q)) := {e : Fin m // Φ e = none}

section HyperBlankHelpers

variable {n m r Q : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
variable (Φ : Fin m → Option (Fin Q))

/-- Blank hyperedges incident to vertex `v`. -/
private noncomputable def blankEdgesAt (v : Fin n) : Finset (HyperBlank H Φ) := by
  classical
  exact Finset.univ.filter fun e => v ∈ H.verts e.1

private lemma card_blankEdgesAt_eq (v : Fin n) :
    (blankEdgesAt H Φ v).card =
      (Finset.univ.filter (fun e : Fin m => v ∈ H.verts e ∧ Φ e = none)).card := by
  classical
  refine Finset.card_bij (fun (e : HyperBlank H Φ) _ => e.1) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2, e.2⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    rcases Finset.mem_filter.1 he with ⟨_, hv, hbl⟩
    exact ⟨⟨e, hbl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Blank hyperedges containing both `u` and `v`. -/
private noncomputable def blankCodegEdges (u v : Fin n) : Finset (HyperBlank H Φ) := by
  classical
  exact if u = v then ∅ else Finset.univ.filter fun e => u ∈ H.verts e.1 ∧ v ∈ H.verts e.1

private lemma card_blankCodegEdges_le {m₀ : ℕ} (hcodeg : H.MaxCodegLe m₀) (u v : Fin n) :
    (blankCodegEdges H Φ u v).card ≤ m₀ := by
  classical
  unfold blankCodegEdges
  split_ifs with huv
  · simp
  · calc
      (Finset.univ.filter fun e : HyperBlank H Φ => u ∈ H.verts e.1 ∧ v ∈ H.verts e.1).card
          ≤ H.pairCodeg u v := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
            intro e he
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩
      _ ≤ m₀ := hcodeg u v huv

/-- Old-colored hyperedges containing vertex `v`. -/
private noncomputable def oldEdgesAt (v : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => v ∈ H.verts e ∧ (Φ e).isSome

private lemma card_oldEdgesAt_le {D : ℕ} (hdeg : H.MaxDegLe D) (v : Fin n) :
    (oldEdgesAt H Φ v).card ≤ D := by
  classical
  calc
    (oldEdgesAt H Φ v).card
        ≤ H.deg v := by
          refine Finset.card_le_card fun e he => ?_
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩
    _ ≤ D := hdeg v

/-- Old-colored hyperedges containing vertex `v` with color `a`. -/
private noncomputable def oldEdgesAtColor (v : Fin n) (a : Fin Q) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => v ∈ H.verts e ∧ Φ e = some a

private lemma card_oldEdgesAtColor_le (hprop : IsProperPartialHyperEdgeColoring H Φ)
    (v : Fin n) (a : Fin Q) :
    (oldEdgesAtColor H Φ v a).card ≤ 1 := by
  classical
  refine Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => ?_
  rcases Finset.mem_filter.1 he₁ with ⟨_, hv₁, hc₁⟩
  rcases Finset.mem_filter.1 he₂ with ⟨_, hv₂, hc₂⟩
  by_contra hne
  have hndisj : ¬ Disjoint (H.verts e₁) (H.verts e₂) :=
    Finset.not_disjoint_iff.2 ⟨v, hv₁, hv₂⟩
  exact hprop e₁ e₂ hne hndisj a hc₁ hc₂

private lemma card_verts_erase (e : Fin m) (v : Fin n) (hv : v ∈ H.verts e) :
    ((H.verts e).erase v).card = r - 1 := by
  rw [Finset.card_erase_of_mem hv, H.unif e]

/-- Uniform fresh-palette distribution on `Fin q`. -/
private noncomputable def unifFresh {q : ℕ} (hq : 1 ≤ q) : FinDist (Fin q) :=
  @FinDist.uniform (Fin q) _ ⟨⟨0, by omega⟩⟩

private lemma probOf_unif_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hq : 1 ≤ q) (S : Finset κ) (c : Fin q) :
    (prodDist (fun _ : κ => unifFresh hq)).probOf {z | ∀ e ∈ S, z e = c} =
      ((q : ℝ)⁻¹) ^ S.card := by
  classical
  let w : κ → FinDist (Fin q) := fun _ => unifFresh hq
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty, pow_zero]
      exact (prodDist w).probOf_univ
  | @insert a s ha ih =>
      have hinter :
          ({z : κ → Fin q | ∀ e ∈ insert a s, z e = c} : Set (κ → Fin q)) =
            {z | z a ∈ ({c} : Set (Fin q))} ∩ {z | ∀ e ∈ s, z e = c} := by
        ext z; simp
      have hd1 : EventDependsOn {z : κ → Fin q | z a ∈ ({c} : Set (Fin q))} {a} := by
        intro z₁ z₂ h; simp [h a (Finset.mem_singleton_self a)]
      have hd2 : EventDependsOn {z : κ → Fin q | ∀ e ∈ s, z e = c} s := by
        intro z₁ z₂ h
        simp only [Set.mem_ofPred_eq]
        exact forall₂_congr fun e he => by rw [h e he]
      have hdisj : Disjoint ({a} : Finset κ) s := Finset.disjoint_singleton_left.2 ha
      rw [hinter, prodDist_probOf_inter_eq_mul_of_disjoint w hd1 hd2 hdisj,
        prodDist_probOf_coord, ih, Finset.card_insert_of_notMem ha, pow_succ']
      congr 1
      have hsingle : (unifFresh hq).probOf ({c} : Set (Fin q)) = (q : ℝ)⁻¹ := by
        simp [FinDist.probOf, unifFresh, FinDist.uniform]
      exact hsingle

private lemma probOf_all_equal_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hq : 1 ≤ q) (S : Finset κ) (hS : S.Nonempty) :
    (prodDist (fun _ : κ => unifFresh hq)).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤
      ((q : ℝ)⁻¹) ^ (S.card - 1) := by
  classical
  let w : κ → FinDist (Fin q) := fun _ => unifFresh hq
  obtain ⟨e₀, he₀⟩ := hS
  have hsub : {z : κ → Fin q | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin q)), {z | ∀ e ∈ S, z e = c} := by
    intro z hz
    refine Set.mem_iUnion₂.2 ⟨z e₀, Finset.mem_univ _, fun e he => hz e he e₀ he₀⟩
  have h1 : 1 ≤ S.card := Finset.one_le_card.2 ⟨e₀, he₀⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  calc
    (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂}
        ≤ (prodDist w).probOf (⋃ c ∈ (Finset.univ : Finset (Fin q)), {z | ∀ e ∈ S, z e = c}) :=
          FinDist.probOf_mono _ hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset (Fin q)), (prodDist w).probOf {z | ∀ e ∈ S, z e = c} :=
          FinDist.probOf_biUnion_le _ _ _
    _ = ∑ _c ∈ (Finset.univ : Finset (Fin q)), ((q : ℝ)⁻¹) ^ S.card :=
          Finset.sum_congr rfl fun c _ => probOf_unif_const hq S c
    _ = (q : ℝ) * ((q : ℝ)⁻¹) ^ S.card := by simp
    _ = ((q : ℝ)⁻¹) ^ (S.card - 1) := by
          conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
          field_simp [hq_pos.ne']

private lemma probOf_two_const_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {q : ℕ} (hq : 1 ≤ q) (S₁ S₂ : Finset κ) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂) :
    (prodDist (fun _ : κ => unifFresh hq)).probOf
      {z | (∀ e₁ ∈ S₁, ∀ e₂ ∈ S₁, z e₁ = z e₂) ∧ (∀ e₁ ∈ S₂, ∀ e₂ ∈ S₂, z e₁ = z e₂)} ≤
      ((q : ℝ)⁻¹) ^ (S₁.card - 1) * ((q : ℝ)⁻¹) ^ (S₂.card - 1) := by
  let w : κ → FinDist (Fin q) := fun _ => unifFresh hq
  have hd1 : EventDependsOn {z : κ → Fin q | ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₁, z e₁ = z e₂} S₁ := by
    intro z₁ z₂ h
    simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by rw [h e₁ he₁, h e₂ he₂]
  have hd2 : EventDependsOn {z : κ → Fin q | ∀ e₁ ∈ S₂, ∀ e₂ ∈ S₂, z e₁ = z e₂} S₂ := by
    intro z₁ z₂ h
    simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by rw [h e₁ he₁, h e₂ he₂]
  change (prodDist w).probOf
    ({z | ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₁, z e₁ = z e₂} ∩ {z | ∀ e₁ ∈ S₂, ∀ e₂ ∈ S₂, z e₁ = z e₂}) ≤ _
  rw [prodDist_probOf_inter_eq_mul_of_disjoint w hd1 hd2 hdisj]
  exact mul_le_mul (probOf_all_equal_le hq S₁ hS₁) (probOf_all_equal_le hq S₂ hS₂)
    (FinDist.probOf_nonneg _ _) (by positivity)

private lemma geom_sum_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, α ^ (k - a) ≤ 2 := by
  by_cases hab : a ≤ b
  · have hstep : ∀ M : ℕ, ∑ j ∈ Finset.range M, α ^ j ≤ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Finset.sum_range_succ']
          have hmul : ∑ j ∈ Finset.range M, α ^ (j + 1) = α * ∑ j ∈ Finset.range M, α ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
          rw [hmul, pow_zero]
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M, α ^ j :=
            Finset.sum_nonneg fun j _ => pow_nonneg h0 j
          nlinarith
    have hEq : ∑ k ∈ Finset.Icc a b, α ^ (k - a) = ∑ j ∈ Finset.range (b - a + 1), α ^ j := by
      refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.1 hk with ⟨hka, hkb⟩
        exact Finset.mem_range.2 (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_Icc.1 hk₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.1 hk₂ with ⟨h2, _⟩
        omega
      · intro j hj
        have hjlt := Finset.mem_range.1 hj
        exact ⟨a + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        rfl
    rw [hEq]
    exact hstep (b - a + 1)
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp]
    norm_num

end HyperBlankHelpers

section BergeCycleShift

variable {V E : Type*} {r : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (H : UniformHypergraph V E r)

private lemma mod_add_inj {k s a b : ℕ} (ha : a < k) (hb : b < k)
    (h : (a + s) % k = (b + s) % k) : a = b := by
  have hmod : a ≡ b [MOD k] := Nat.ModEq.add_right_cancel' s h
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

/-- Cyclically shift a Berge `k`-cycle by `s` steps. -/
private def shiftBergeCycle {k : ℕ} (cyc : BergeCycle H k) (s : ℕ) : BergeCycle H k where
  hk := cyc.hk
  vs i := cyc.vs ⟨(i.1 + s) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
  es i := cyc.es ⟨(i.1 + s) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
  vs_inj := by
    intro i j h
    have hinj := cyc.vs_inj h
    have hval : (i.1 + s) % k = (j.1 + s) % k := congrArg Fin.val hinj
    exact Fin.ext (mod_add_inj i.isLt j.isLt hval)
  es_inj := by
    intro i j h
    have hinj := cyc.es_inj h
    have hval : (i.1 + s) % k = (j.1 + s) % k := congrArg Fin.val hinj
    exact Fin.ext (mod_add_inj i.isLt j.isLt hval)
  inc_left i := cyc.inc_left ⟨(i.1 + s) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
  inc_right i := by
    have hr := cyc.inc_right ⟨(i.1 + s) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
    have hmod : ((i.1 + s) % k + 1) % k = ((i.1 + 1) % k + s) % k := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, add_right_comm]
    have hfin : (⟨((i.1 + s) % k + 1) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩ : Fin k) =
        ⟨((i.1 + 1) % k + s) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩ := Fin.ext hmod
    rw [hfin] at hr
    exact hr

/-- In any proper coloring, a bichromatic Berge cycle of length `k ≥ 4` has even length
and alternates strictly between two distinct colors. -/
private lemma bergeCycle_bichromatic_even_alt {Col : Type*} {c : E → Col}
    (hprop : IsProperHyperEdgeColoring H c) {k : ℕ} (hk : 4 ≤ k)
    (cyc : BergeCycle H k) {c₁ c₂ : Col}
    (hbi : ∀ i : Fin k, c (cyc.es i) = c₁ ∨ c (cyc.es i) = c₂) :
    ∃ (h : ℕ) (a b : Col), 2 ≤ h ∧ k = 2 * h ∧ a ≠ b ∧
      (∀ i : Fin k, i.1 % 2 = 0 → c (cyc.es i) = a) ∧
      (∀ i : Fin k, i.1 % 2 = 1 → c (cyc.es i) = b) := by
  have hadj_ne : ∀ i : Fin k,
      c (cyc.es i) ≠ c (cyc.es ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hi_ne : i ≠ ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro heq
      have hv : i.1 = (i.1 + 1) % k := congrArg Fin.val heq
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.1 + 1 = k := by omega
        rw [this, Nat.mod_self] at hv; omega
    have he_ne : cyc.es i ≠ cyc.es ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
      fun h => hi_ne (cyc.es_inj h)
    have hshare : ¬ Disjoint (H.verts (cyc.es i))
        (H.verts (cyc.es ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) :=
      Finset.not_disjoint_iff.2
        ⟨cyc.vs ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, cyc.inc_right i,
          cyc.inc_left ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩⟩
    exact hprop _ _ he_ne hshare
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let a := c (cyc.es i0)
  let b := c (cyc.es i1)
  have hab : a ≠ b := by
    have h0 := hadj_ne i0
    have hfin : (⟨(i0.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 := by
      apply Fin.ext; simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < k)]
    simpa [a, b, hfin] using h0
  have hbi_ab : ∀ i : Fin k, c (cyc.es i) = a ∨ c (cyc.es i) = b := by
    have ha := hbi i0
    have hb := hbi i1
    intro i
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rcases hbi i with hi | hi
      · exact Or.inl (hi.trans ha.symm)
      · exact Or.inr (hi.trans hb.symm)
    · rcases hbi i with hi | hi
      · exact Or.inr (hi.trans hb.symm)
      · exact Or.inl (hi.trans ha.symm)
    · exact absurd (ha.trans hb.symm) hab
  have halt : ∀ j : ℕ, (hj : j < k) →
      (j % 2 = 0 → c (cyc.es ⟨j, hj⟩) = a) ∧ (j % 2 = 1 → c (cyc.es ⟨j, hj⟩) = b) := by
    intro j
    induction j with
    | zero =>
        intro hj
        exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ j ih =>
        intro hj
        have hjlt : j < k := by omega
        obtain ⟨ih0, ih1⟩ := ih hjlt
        have hstep := hadj_ne ⟨j, hjlt⟩
        have hfin : (⟨(j + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j + 1, hj⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hj)
        rw [hfin] at hstep
        constructor
        · intro hev
          have hprev : c (cyc.es ⟨j, hjlt⟩) = b := ih1 (by omega)
          rw [hprev] at hstep
          rcases hbi_ab ⟨j + 1, hj⟩ with h | h
          · exact h
          · exact absurd h.symm hstep
        · intro hodd
          have hprev : c (cyc.es ⟨j, hjlt⟩) = a := ih0 (by omega)
          rw [hprev] at hstep
          rcases hbi_ab ⟨j + 1, hj⟩ with h | h
          · exact absurd h.symm hstep
          · exact h
  have hkeven : k % 2 = 0 := by
    have hlast := hadj_ne ⟨k - 1, by omega⟩
    have hfin : (⟨((k - 1) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 := by
      apply Fin.ext
      have : k - 1 + 1 = k := by omega
      simp [i0, this]
    rw [hfin] at hlast
    by_contra hodd
    have hprev := (halt (k - 1) (by omega)).1 (by omega)
    exact hlast hprev
  refine ⟨k / 2, a, b, by omega, by omega, hab, ?_, ?_⟩
  · intro i hi; exact (halt i.1 i.isLt).1 hi
  · intro i hi; exact (halt i.1 i.isLt).2 hi

end BergeCycleShift

section HyperPools

variable {n m r Q : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
variable (Φ : Fin m → Option (Fin Q))

/-- Pool 1: incident pairs of distinct blank hyperedges sharing a vertex. -/
private noncomputable def hPoolInc : Finset (Finset (HyperBlank H Φ)) := by
  classical
  exact Finset.univ.filter fun S =>
    S.card = 2 ∧ ∃ e₁ e₂ : HyperBlank H Φ, e₁ ≠ e₂ ∧ S = {e₁, e₂} ∧
      ¬ Disjoint (H.verts e₁.1) (H.verts e₂.1)

/-- Pool 2: mixed Berge-square opposite pairs of blank hyperedges. -/
private noncomputable def hPoolSq : Finset (Finset (HyperBlank H Φ)) := by
  classical
  exact Finset.univ.filter fun S =>
    S.card = 2 ∧ ∃ e₁ e₂ : HyperBlank H Φ, e₁ ≠ e₂ ∧ S = {e₁, e₂} ∧
      e₂.1 ∈ hyperMixedSquareOpposites H Φ e₁.1

/-- Pool 3 (size `h ≥ 2`): ordered disjoint `h`-sets `(S₁, S₂)` of blank hyperedges forming
the even and odd edges of an all-fresh Berge `2h`-cycle. -/
private noncomputable def hPoolFresh (h : ℕ) :
    Finset (Finset (HyperBlank H Φ) × Finset (HyperBlank H Φ)) := by
  classical
  exact Finset.univ.filter fun P =>
    P.1.card = h ∧ P.2.card = h ∧ Disjoint P.1 P.2 ∧
    ∃ cyc : BergeCycle H (2 * h),
      (∀ i : Fin (2 * h), Φ (cyc.es i) = none) ∧
      (∀ e : HyperBlank H Φ, e ∈ P.1 ↔ ∃ i : Fin (2 * h), i.1 % 2 = 0 ∧ cyc.es i = e.1) ∧
      (∀ e : HyperBlank H Φ, e ∈ P.2 ↔ ∃ i : Fin (2 * h), i.1 % 2 = 1 ∧ cyc.es i = e.1)

/-- Pool 4 (size `h ≥ 3`): `h`-sets `S` of blank hyperedges forming the even edges of a
mixed Berge `2h`-cycle whose odd edges share a single old color `a`. -/
private noncomputable def hPoolMixed (h : ℕ) : Finset (Finset (HyperBlank H Φ)) := by
  classical
  exact Finset.univ.filter fun S =>
    S.card = h ∧
    ∃ (cyc : BergeCycle H (2 * h)) (a : Fin Q),
      (∀ i : Fin (2 * h), i.1 % 2 = 0 → Φ (cyc.es i) = none) ∧
      (∀ i : Fin (2 * h), i.1 % 2 = 1 → Φ (cyc.es i) = some a) ∧
      (∀ e : HyperBlank H Φ, e ∈ S ↔ ∃ i : Fin (2 * h), i.1 % 2 = 0 ∧ cyc.es i = e.1)

private lemma card_hPoolInc_at_le {d_bl : ℕ}
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) (e₀ : HyperBlank H Φ) :
    ((hPoolInc H Φ).filter (fun S => e₀ ∈ S)).card ≤ r * d_bl := by
  classical
  let cover : Finset (Finset (HyperBlank H Φ)) :=
    (H.verts e₀.1).biUnion fun v => (blankEdgesAt H Φ v).image fun f => ({e₀, f} : Finset _)
  have hsub : (hPoolInc H Φ).filter (fun S => e₀ ∈ S) ⊆ cover := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSinc, he₀S⟩
    rcases (Finset.mem_filter.1 hSinc).2 with ⟨_, e₁, e₂, _, rfl, hndisj⟩
    obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.1 hndisj
    rcases Finset.mem_insert.1 he₀S with rfl | he₀2
    · exact Finset.mem_biUnion.2 ⟨v, hv₁, Finset.mem_image.2
        ⟨e₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₂⟩, rfl⟩⟩
    · rcases Finset.mem_singleton.1 he₀2 with rfl
      exact Finset.mem_biUnion.2 ⟨v, hv₂, Finset.mem_image.2
        ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₁⟩, Finset.pair_comm e₀ e₁⟩⟩
  calc
    ((hPoolInc H Φ).filter (fun S => e₀ ∈ S)).card
        ≤ cover.card := Finset.card_le_card hsub
    _ ≤ (H.verts e₀.1).card * d_bl :=
        Finset.card_biUnion_le_card_mul _ _ _ fun v _ => Finset.card_image_le.trans (hd v)
    _ = r * d_bl := by rw [H.unif e₀.1]

private lemma hyperMixedSquareOpposites_symm {e₁ e₂ : Fin m}
    (h : e₂ ∈ hyperMixedSquareOpposites H Φ e₁) (hbl₁ : Φ e₁ = none) :
    e₁ ∈ hyperMixedSquareOpposites H Φ e₂ := by
  classical
  rcases Finset.mem_filter.1 h with
    ⟨_, hne, _, a, arm₁, arm₂, v₁, v₂, w₁, w₂,
      ha12, ha1e1, ha1e2, ha2e1, ha2e2, hca1, hca2,
      hv1e1, hv2e1, hv12, hw1e2, hw2e2, hw12, h11, h12, h21, h22,
      hv1a1, hw1a1, hv2a2, hw2a2⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.symm, hbl₁,
    a, arm₁, arm₂, w₁, w₂, v₁, v₂,
    ha12, ha1e2, ha1e1, ha2e2, ha2e1, hca1, hca2,
    hw1e2, hw2e2, hw12, hv1e1, hv2e1, hv12,
    h11.symm, h21.symm, h12.symm, h22.symm,
    hw1a1, hv1a1, hw2a2, hv2a2⟩

private lemma card_hPoolSq_at_le (e₀ : HyperBlank H Φ) :
    ((hPoolSq H Φ).filter (fun S => e₀ ∈ S)).card ≤ (hyperMixedSquareOpposites H Φ e₀.1).card := by
  classical
  let cover : Finset (Finset (HyperBlank H Φ)) :=
    (Finset.univ.filter fun f : HyperBlank H Φ => f.1 ∈ hyperMixedSquareOpposites H Φ e₀.1).image
      fun f => ({e₀, f} : Finset _)
  have hsub : (hPoolSq H Φ).filter (fun S => e₀ ∈ S) ⊆ cover := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSsq, he₀S⟩
    rcases (Finset.mem_filter.1 hSsq).2 with ⟨_, e₁, e₂, _, rfl, hopp⟩
    rcases Finset.mem_insert.1 he₀S with rfl | he₀2
    · exact Finset.mem_image.2 ⟨e₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hopp⟩, rfl⟩
    · rcases Finset.mem_singleton.1 he₀2 with rfl
      have hopp' := hyperMixedSquareOpposites_symm H Φ hopp e₁.2
      exact Finset.mem_image.2
        ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hopp'⟩, Finset.pair_comm e₀ e₁⟩
  calc
    ((hPoolSq H Φ).filter (fun S => e₀ ∈ S)).card
        ≤ cover.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun f : HyperBlank H Φ =>
          f.1 ∈ hyperMixedSquareOpposites H Φ e₀.1).card := Finset.card_image_le
    _ ≤ (hyperMixedSquareOpposites H Φ e₀.1).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
          intro f hf
          exact (Finset.mem_filter.1 hf).2

/-- Recursive trace set of `(S_even, S_odd)` pairs for an all-fresh Berge cycle. -/
private noncomputable def freshTraceSet (v₀ : Fin n) :
    ℕ → Bool → Fin n → Finset (Finset (HyperBlank H Φ) × Finset (HyperBlank H Φ))
  | 0, par, w => by
      classical
      exact (blankCodegEdges H Φ w v₀).image fun e =>
        if par then ({e}, ∅) else (∅, {e})
  | t + 1, par, w => by
      classical
      exact (blankEdgesAt H Φ w).biUnion fun e =>
        ((H.verts e.1).erase w).biUnion fun w' =>
          (freshTraceSet v₀ t (!par) w').image fun P =>
            if par then (insert e P.1, P.2) else (P.1, insert e P.2)

private lemma card_freshTraceSet_le {m₀ d_bl : ℕ} (hcodeg : H.MaxCodegLe m₀)
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) (v₀ : Fin n) :
    ∀ (t : ℕ) (par : Bool) (w : Fin n),
      (freshTraceSet H Φ v₀ t par w).card ≤ m₀ * ((r - 1) * d_bl) ^ t := by
  intro t
  induction t with
  | zero =>
      intro par w
      simp only [freshTraceSet, pow_zero, mul_one]
      exact Finset.card_image_le.trans (card_blankCodegEdges_le H Φ hcodeg w v₀)
  | succ t ih =>
      intro par w
      unfold freshTraceSet
      calc
        ((blankEdgesAt H Φ w).biUnion fun e =>
          ((H.verts e.1).erase w).biUnion fun w' =>
            (freshTraceSet H Φ v₀ t (!par) w').image fun P =>
              if par then (insert e P.1, P.2) else (P.1, insert e P.2)).card
            ≤ (blankEdgesAt H Φ w).card * ((r - 1) * (m₀ * ((r - 1) * d_bl) ^ t)) := by
              refine Finset.card_biUnion_le_card_mul _ _ _ fun e he => ?_
              have hw : w ∈ H.verts e.1 := (Finset.mem_filter.1 he).2
              calc
                (((H.verts e.1).erase w).biUnion fun w' =>
                  (freshTraceSet H Φ v₀ t (!par) w').image fun P =>
                    if par then (insert e P.1, P.2) else (P.1, insert e P.2)).card
                    ≤ ((H.verts e.1).erase w).card * (m₀ * ((r - 1) * d_bl) ^ t) :=
                      Finset.card_biUnion_le_card_mul _ _ _ fun w' _ =>
                        Finset.card_image_le.trans (ih (!par) w')
                _ = (r - 1) * (m₀ * ((r - 1) * d_bl) ^ t) := by
                      rw [card_verts_erase H e.1 w hw]
        _ ≤ d_bl * ((r - 1) * (m₀ * ((r - 1) * d_bl) ^ t)) :=
              Nat.mul_le_mul_right _ (hd w)
        _ = m₀ * ((r - 1) * d_bl) ^ (t + 1) := by
              rw [pow_succ]; ring

/-- Rooted trace finset of `(S₁, S₂)` pairs for all-fresh `2h`-cycles with `e₀ ∈ S₁`. -/
private noncomputable def freshRooted (h : ℕ) (e₀ : HyperBlank H Φ) :
    Finset (Finset (HyperBlank H Φ) × Finset (HyperBlank H Φ)) := by
  classical
  exact (H.verts e₀.1).biUnion fun v₀ =>
    ((H.verts e₀.1).erase v₀).biUnion fun v₁ =>
      (freshTraceSet H Φ v₀ (2 * h - 2) false v₁).image fun P => (insert e₀ P.1, P.2)

private lemma card_freshRooted_le {m₀ d_bl : ℕ} (hcodeg : H.MaxCodegLe m₀)
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) (h : ℕ) (e₀ : HyperBlank H Φ) :
    (freshRooted H Φ h e₀).card ≤ r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) := by
  classical
  unfold freshRooted
  calc
    _ ≤ (H.verts e₀.1).card * ((r - 1) * (m₀ * ((r - 1) * d_bl) ^ (2 * h - 2))) := by
          refine Finset.card_biUnion_le_card_mul _ _ _ fun v₀ hv₀ => ?_
          calc
            _ ≤ ((H.verts e₀.1).erase v₀).card * (m₀ * ((r - 1) * d_bl) ^ (2 * h - 2)) :=
                  Finset.card_biUnion_le_card_mul _ _ _ fun v₁ _ =>
                    Finset.card_image_le.trans (card_freshTraceSet_le H Φ hcodeg hd v₀ _ _ _)
            _ = (r - 1) * (m₀ * ((r - 1) * d_bl) ^ (2 * h - 2)) := by
                  rw [card_verts_erase H e₀.1 v₀ hv₀]
    _ = r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) := by
          rw [H.unif e₀.1]; ring

private lemma freshTrace_mem_of_cycle {h : ℕ} (hh : 2 ≤ h)
    (cyc : BergeCycle H (2 * h)) (hbl : ∀ i : Fin (2 * h), Φ (cyc.es i) = none) :
    ∀ t : ℕ, t ≤ 2 * h - 2 →
      let start := 2 * h - 1 - t
      let evenTail : Finset (HyperBlank H Φ) :=
        (Finset.univ.filter fun i : Fin (2 * h) => start ≤ i.1 ∧ i.1 % 2 = 0).image
          fun i => ⟨cyc.es i, hbl i⟩
      let oddTail : Finset (HyperBlank H Φ) :=
        (Finset.univ.filter fun i : Fin (2 * h) => start ≤ i.1 ∧ i.1 % 2 = 1).image
          fun i => ⟨cyc.es i, hbl i⟩
      (evenTail, oddTail) ∈ freshTraceSet H Φ (cyc.vs ⟨0, by omega⟩) t
        (decide (start % 2 = 0)) (cyc.vs ⟨start, by omega⟩) := by
  classical
  intro t
  induction t with
  | zero =>
      intro _
      dsimp only
      have hpar : decide ((2 * h - 1 - 0) % 2 = 0) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hpar]
      simp only [freshTraceSet, Bool.false_eq_true, ↓reduceIte]
      let ilast : Fin (2 * h) := ⟨2 * h - 1, by omega⟩
      let elast : HyperBlank H Φ := ⟨cyc.es ilast, hbl ilast⟩
      have hne_v : cyc.vs ⟨2 * h - 1 - 0, by omega⟩ ≠ cyc.vs ⟨0, by omega⟩ := by
        intro heq
        have hv := congrArg Fin.val (cyc.vs_inj heq)
        simp at hv; omega
      have hmem_cd : elast ∈ blankCodegEdges H Φ (cyc.vs ⟨2 * h - 1 - 0, by omega⟩)
          (cyc.vs ⟨0, by omega⟩) := by
        unfold blankCodegEdges
        simp only [hne_v, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have : (⟨2 * h - 1 - 0, by omega⟩ : Fin (2 * h)) = ilast := Fin.ext (by simp [ilast])
          rw [this]; exact cyc.inc_left ilast
        · have hr := cyc.inc_right ilast
          have hfin : (⟨(ilast.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
              ⟨0, by omega⟩ := by
            apply Fin.ext
            have : ilast.1 + 1 = 2 * h := by simp [ilast]; omega
            simp [this]
          simpa [hfin] using hr
      refine Finset.mem_image.2 ⟨elast, hmem_cd, ?_⟩
      ext e
      · simp only [Finset.notMem_empty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, false_iff, not_exists, not_and]
        intro i hi _; omega
      · simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro rfl
          exact ⟨ilast, ⟨by simp [ilast], by simp [ilast]; omega⟩, rfl⟩
        · rintro ⟨i, ⟨hi1, _⟩, rfl⟩
          have : i = ilast := Fin.ext (by simp [ilast]; omega)
          rw [this]
  | succ t ih =>
      intro ht
      have ht' : t ≤ 2 * h - 2 := by omega
      have hih := ih ht'
      let s := 2 * h - 1 - (t + 1)
      let s1 := 2 * h - 1 - t
      have hs1 : s1 = s + 1 := by omega
      let is : Fin (2 * h) := ⟨s, by omega⟩
      let is1 : Fin (2 * h) := ⟨s1, by omega⟩
      let es_bl : HyperBlank H Φ := ⟨cyc.es is, hbl is⟩
      have hflip : (!decide (s % 2 = 0)) = decide (s1 % 2 = 0) := by
        by_cases hs_ev : s % 2 = 0
        · have hs1_odd : s1 % 2 ≠ 0 := by omega
          simp [hs_ev, hs1_odd]
        · have hs1_ev : s1 % 2 = 0 := by omega
          simp [hs_ev, hs1_ev]
      dsimp only at hih ⊢
      change _ ∈ freshTraceSet H Φ (cyc.vs ⟨0, by omega⟩) (t + 1)
        (decide (s % 2 = 0)) (cyc.vs ⟨s, by omega⟩)
      change _ ∈ freshTraceSet H Φ (cyc.vs ⟨0, by omega⟩) t
        (decide (s1 % 2 = 0)) (cyc.vs ⟨s1, by omega⟩) at hih
      rw [← hflip] at hih
      unfold freshTraceSet
      refine Finset.mem_biUnion.2 ⟨es_bl, ?_, Finset.mem_biUnion.2 ⟨cyc.vs is1, ?_,
        Finset.mem_image.2 ⟨_, hih, ?_⟩⟩⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cyc.inc_left is⟩
      · refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val (cyc.vs_inj heq)
          simp only [is1] at hv; omega
        · have hr := cyc.inc_right is
          have hfin : (⟨(is.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = is1 := by
            apply Fin.ext
            simp only [is, is1, hs1]
            exact Nat.mod_eq_of_lt (by omega)
          simpa [es_bl, hfin] using hr
      · by_cases hs_ev : s % 2 = 0
        · simp only [hs_ev, decide_true, ↓reduceIte]
          apply Prod.ext
          · ext e
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
              · exact ⟨is, ⟨le_rfl, hs_ev⟩, rfl⟩
              · exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
            · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
              by_cases his : i.1 = s
              · left; exact Subtype.ext (congrArg cyc.es (Fin.ext his))
              · right; exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
          · ext e
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
              exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
            · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
              exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
        · simp only [hs_ev, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply Prod.ext
          · ext e
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
              exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
            · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
              exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
          · ext e
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
              · exact ⟨is, ⟨le_rfl, by simp only [is]; omega⟩, rfl⟩
              · exact ⟨i, ⟨by omega, hi2⟩, rfl⟩
            · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
              by_cases his : i.1 = s
              · left; exact Subtype.ext (congrArg cyc.es (Fin.ext his))
              · right; exact ⟨i, ⟨by omega, hi2⟩, rfl⟩

private lemma card_hPoolFresh_at_le {m₀ d_bl : ℕ} (hcodeg : H.MaxCodegLe m₀)
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) {h : ℕ} (hh : 2 ≤ h)
    (e₀ : HyperBlank H Φ) :
    ((hPoolFresh H Φ h).filter (fun P => e₀ ∈ P.1 ∪ P.2)).card ≤
      2 * r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) := by
  classical
  have hmem_left : ∀ P : Finset (HyperBlank H Φ) × Finset (HyperBlank H Φ),
      P ∈ hPoolFresh H Φ h → e₀ ∈ P.1 → P ∈ freshRooted H Φ h e₀ := by
    intro P hP he₀
    rcases (Finset.mem_filter.1 hP).2 with ⟨_, _, _, cyc, hbl, hP1, hP2⟩
    obtain ⟨i₀, hi₀_ev, hi₀_eq⟩ := (hP1 e₀).1 he₀
    let cyc' := shiftBergeCycle H cyc i₀.1
    have hbl' : ∀ i : Fin (2 * h), Φ (cyc'.es i) = none := fun i => hbl _
    have he₀_0 : cyc'.es ⟨0, by omega⟩ = e₀.1 := by
      simp [cyc', shiftBergeCycle, Nat.mod_eq_of_lt i₀.isLt, hi₀_eq]
    have htr := freshTrace_mem_of_cycle H Φ hh cyc' hbl' (2 * h - 2) le_rfl
    dsimp only at htr
    have hpar_f : decide ((2 * h - 1 - (2 * h - 2)) % 2 = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hpar_f] at htr
    have hv0_mem : cyc'.vs ⟨0, by omega⟩ ∈ H.verts e₀.1 := by
      rw [← he₀_0]; exact cyc'.inc_left ⟨0, by omega⟩
    have hv1_mem : cyc'.vs ⟨2 * h - 1 - (2 * h - 2), by omega⟩ ∈ (H.verts e₀.1).erase (cyc'.vs ⟨0, by omega⟩) := by
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val (cyc'.vs_inj heq)
        simp at hv; omega
      · rw [← he₀_0]
        have hr := cyc'.inc_right ⟨0, by omega⟩
        have hfin : (⟨(0 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
            ⟨2 * h - 1 - (2 * h - 2), by omega⟩ := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * h)]; omega
        simpa [hfin] using hr
    unfold freshRooted
    refine Finset.mem_biUnion.2 ⟨cyc'.vs ⟨0, by omega⟩, hv0_mem,
      Finset.mem_biUnion.2 ⟨cyc'.vs ⟨2 * h - 1 - (2 * h - 2), by omega⟩, hv1_mem,
        Finset.mem_image.2 ⟨_, htr, ?_⟩⟩⟩
    have hpar_shift : ∀ i : Fin (2 * h), ((i.1 + i₀.1) % (2 * h)) % 2 = i.1 % 2 := by
      intro i
      have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, hi₀_ev, add_zero, Nat.mod_mod]
    ext e
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hP1 e]
      constructor
      · rintro (rfl | ⟨i, ⟨_, hi_ev⟩, rfl⟩)
        · exact ⟨i₀, hi₀_ev, hi₀_eq⟩
        · exact ⟨⟨(i.1 + i₀.1) % (2 * h), Nat.mod_lt _ (by omega)⟩,
            by simpa using (hpar_shift i).trans hi_ev, rfl⟩
      · rintro ⟨j, hj_ev, hj_eq⟩
        let i_val := (j.1 + 2 * h - i₀.1) % (2 * h)
        let i : Fin (2 * h) := ⟨i_val, Nat.mod_lt _ (by omega)⟩
        have hij : (i.1 + i₀.1) % (2 * h) = j.1 := by
          have : i.1 + i₀.1 ≡ j.1 [MOD 2 * h] := by
            calc
              i_val + i₀.1 ≡ (j.1 + 2 * h - i₀.1) + i₀.1 [MOD 2 * h] :=
                Nat.ModEq.add_right i₀.1 (Nat.mod_modEq _ _)
              _ = j.1 + 2 * h := by omega
              _ ≡ j.1 [MOD 2 * h] := by simp [Nat.ModEq]
          rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] at this
          exact this
        have hce : cyc'.es i = e.1 := by
          have hfin : (⟨(i.1 + i₀.1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = j :=
            Fin.ext hij
          simpa [cyc', shiftBergeCycle, hfin] using hj_eq
        have hi_ev : i.1 % 2 = 0 := by
          have := hpar_shift i; rw [hij] at this; omega
        by_cases hi0 : i.1 = 0
        · left
          have : cyc'.es ⟨0, by omega⟩ = e.1 := by
            have hfin : (⟨0, by omega⟩ : Fin (2 * h)) = i := Fin.ext hi0.symm
            rw [hfin]; exact hce
          exact Subtype.ext (this.symm.trans he₀_0)
        · right
          exact ⟨i, ⟨by omega, hi_ev⟩, Subtype.ext hce⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hP2 e]
      constructor
      · rintro ⟨i, ⟨_, hi_odd⟩, rfl⟩
        exact ⟨⟨(i.1 + i₀.1) % (2 * h), Nat.mod_lt _ (by omega)⟩,
          by simpa using (hpar_shift i).trans hi_odd, rfl⟩
      · rintro ⟨j, hj_odd, hj_eq⟩
        let i_val := (j.1 + 2 * h - i₀.1) % (2 * h)
        let i : Fin (2 * h) := ⟨i_val, Nat.mod_lt _ (by omega)⟩
        have hij : (i.1 + i₀.1) % (2 * h) = j.1 := by
          have : i.1 + i₀.1 ≡ j.1 [MOD 2 * h] := by
            calc
              i_val + i₀.1 ≡ (j.1 + 2 * h - i₀.1) + i₀.1 [MOD 2 * h] :=
                Nat.ModEq.add_right i₀.1 (Nat.mod_modEq _ _)
              _ = j.1 + 2 * h := by omega
              _ ≡ j.1 [MOD 2 * h] := by simp [Nat.ModEq]
          rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] at this
          exact this
        have hce : cyc'.es i = e.1 := by
          have hfin : (⟨(i.1 + i₀.1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = j :=
            Fin.ext hij
          simpa [cyc', shiftBergeCycle, hfin] using hj_eq
        have hi_odd : i.1 % 2 = 1 := by
          have := hpar_shift i; rw [hij] at this; omega
        exact ⟨i, ⟨by omega, hi_odd⟩, Subtype.ext hce⟩
  have hswap : ∀ P : Finset (HyperBlank H Φ) × Finset (HyperBlank H Φ),
      P ∈ hPoolFresh H Φ h → (P.2, P.1) ∈ hPoolFresh H Φ h := by
    intro P hP
    rcases (Finset.mem_filter.1 hP).2 with ⟨hc1, hc2, hdisj, cyc, hbl, hP1, hP2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2, hc1, hdisj.symm,
      shiftBergeCycle H cyc 1, fun i => hbl _, ?_, ?_⟩
    · intro e
      rw [hP2 e]
      constructor
      · rintro ⟨j, hj_odd, hj_eq⟩
        let i : Fin (2 * h) := ⟨(j.1 + 2 * h - 1) % (2 * h), Nat.mod_lt _ (by omega)⟩
        have hij : (i.1 + 1) % (2 * h) = j.1 := by
          have : i.1 + 1 ≡ j.1 [MOD 2 * h] := by
            calc
              i.1 + 1 ≡ (j.1 + 2 * h - 1) + 1 [MOD 2 * h] :=
                Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
              _ = j.1 + 2 * h := by omega
              _ ≡ j.1 [MOD 2 * h] := by simp [Nat.ModEq]
          rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] at this
          exact this
        have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
        have hpar : (i.1 + 1) % 2 = j.1 % 2 := by
          rw [← hij, Nat.mod_mod_of_dvd _ hdiv]
        refine ⟨i, by omega, ?_⟩
        have hfin : (⟨(i.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = j :=
          Fin.ext hij
        simpa [shiftBergeCycle, hfin] using hj_eq
      · rintro ⟨i, hi_ev, hi_eq⟩
        have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
        refine ⟨⟨(i.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩, ?_, hi_eq⟩
        rw [Nat.mod_mod_of_dvd _ hdiv]; omega
    · intro e
      rw [hP1 e]
      constructor
      · rintro ⟨j, hj_ev, hj_eq⟩
        let i : Fin (2 * h) := ⟨(j.1 + 2 * h - 1) % (2 * h), Nat.mod_lt _ (by omega)⟩
        have hij : (i.1 + 1) % (2 * h) = j.1 := by
          have : i.1 + 1 ≡ j.1 [MOD 2 * h] := by
            calc
              i.1 + 1 ≡ (j.1 + 2 * h - 1) + 1 [MOD 2 * h] :=
                Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
              _ = j.1 + 2 * h := by omega
              _ ≡ j.1 [MOD 2 * h] := by simp [Nat.ModEq]
          rw [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] at this
          exact this
        have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
        have hpar : (i.1 + 1) % 2 = j.1 % 2 := by
          rw [← hij, Nat.mod_mod_of_dvd _ hdiv]
        refine ⟨i, by omega, ?_⟩
        have hfin : (⟨(i.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = j :=
          Fin.ext hij
        simpa [shiftBergeCycle, hfin] using hj_eq
      · rintro ⟨i, hi_odd, hi_eq⟩
        have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
        refine ⟨⟨(i.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩, ?_, hi_eq⟩
        rw [Nat.mod_mod_of_dvd _ hdiv]; omega
  have hsub : (hPoolFresh H Φ h).filter (fun P => e₀ ∈ P.1 ∪ P.2) ⊆
      freshRooted H Φ h e₀ ∪ (freshRooted H Φ h e₀).image Prod.swap := by
    intro P hP
    rcases Finset.mem_filter.1 hP with ⟨hPf, he₀⟩
    rcases Finset.mem_union.1 he₀ with h1 | h2
    · exact Finset.mem_union_left _ (hmem_left P hPf h1)
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(P.2, P.1), hmem_left (P.2, P.1) (hswap P hPf) h2, rfl⟩)
  calc
    ((hPoolFresh H Φ h).filter (fun P => e₀ ∈ P.1 ∪ P.2)).card
        ≤ (freshRooted H Φ h e₀ ∪ (freshRooted H Φ h e₀).image Prod.swap).card :=
          Finset.card_le_card hsub
    _ ≤ (freshRooted H Φ h e₀).card + ((freshRooted H Φ h e₀).image Prod.swap).card :=
          Finset.card_union_le _ _
    _ ≤ (freshRooted H Φ h e₀).card + (freshRooted H Φ h e₀).card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ ≤ r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) +
        r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) :=
          Nat.add_le_add (card_freshRooted_le H Φ hcodeg hd h e₀)
            (card_freshRooted_le H Φ hcodeg hd h e₀)
    _ = 2 * r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) := by ring

/-- Recursive trace set of blank edge sets for a mixed Berge `2h`-cycle (`h ≥ 3`). -/
private noncomputable def mixedTraceSet (a : Fin Q) (u_end : Fin n) :
    ℕ → Fin n → Finset (Finset (HyperBlank H Φ))
  | 0, w => by
      classical
      exact (blankCodegEdges H Φ w u_end).image fun e => {e}
  | t + 1, w => by
      classical
      exact (blankEdgesAt H Φ w).biUnion fun e =>
        ((H.verts e.1).erase w).biUnion fun x =>
          (oldEdgesAtColor H Φ x a).biUnion fun arm =>
            ((H.verts arm).erase x).biUnion fun w' =>
              (mixedTraceSet a u_end t w').image fun S => insert e S

private lemma card_mixedTraceSet_le {m₀ d_bl : ℕ}
    (hprop : IsProperPartialHyperEdgeColoring H Φ) (hcodeg : H.MaxCodegLe m₀)
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) (a : Fin Q) (u_end : Fin n) :
    ∀ (t : ℕ) (w : Fin n),
      (mixedTraceSet H Φ a u_end t w).card ≤ m₀ * ((r - 1) ^ 2 * d_bl) ^ t := by
  intro t
  induction t with
  | zero =>
      intro w
      simp only [mixedTraceSet, pow_zero, mul_one]
      exact Finset.card_image_le.trans (card_blankCodegEdges_le H Φ hcodeg w u_end)
  | succ t ih =>
      intro w
      unfold mixedTraceSet
      calc
        _ ≤ (blankEdgesAt H Φ w).card * ((r - 1) * ((r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t))) := by
              refine Finset.card_biUnion_le_card_mul _ _ _ fun e he => ?_
              have hw : w ∈ H.verts e.1 := (Finset.mem_filter.1 he).2
              calc
                _ ≤ ((H.verts e.1).erase w).card *
                      ((r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t)) := by
                      refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
                      calc
                        _ ≤ (oldEdgesAtColor H Φ x a).card *
                              ((r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t)) := by
                              refine Finset.card_biUnion_le_card_mul _ _ _ fun arm harm => ?_
                              have hx : x ∈ H.verts arm := (Finset.mem_filter.1 harm).2.1
                              calc
                                _ ≤ ((H.verts arm).erase x).card *
                                      (m₀ * ((r - 1) ^ 2 * d_bl) ^ t) :=
                                      Finset.card_biUnion_le_card_mul _ _ _ fun w' _ =>
                                        Finset.card_image_le.trans (ih w')
                                _ = (r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t) := by
                                      rw [card_verts_erase H arm x hx]
                        _ ≤ 1 * ((r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t)) :=
                              Nat.mul_le_mul_right _ (card_oldEdgesAtColor_le H Φ hprop x a)
                        _ = (r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t) := one_mul _
                _ = (r - 1) * ((r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t)) := by
                      rw [card_verts_erase H e.1 w hw]
        _ ≤ d_bl * ((r - 1) * ((r - 1) * (m₀ * ((r - 1) ^ 2 * d_bl) ^ t))) :=
              Nat.mul_le_mul_right _ (hd w)
        _ = m₀ * ((r - 1) ^ 2 * d_bl) ^ (t + 1) := by
              rw [pow_succ]; ring

/-- Rooted trace finset for mixed Berge `2h`-cycles (`h ≥ 3`) containing `e₀`. -/
private noncomputable def mixedRooted (h : ℕ) (e₀ : HyperBlank H Φ) :
    Finset (Finset (HyperBlank H Φ)) := by
  classical
  exact (H.verts e₀.1).biUnion fun v₀ =>
    ((H.verts e₀.1).erase v₀).biUnion fun v₁ =>
      (oldEdgesAt H Φ v₁).biUnion fun arm₁ =>
        match Φ arm₁ with
        | none => ∅
        | some a =>
            ((H.verts arm₁).erase v₁).biUnion fun w₁ =>
              (oldEdgesAtColor H Φ v₀ a).biUnion fun armLast =>
                ((H.verts armLast).erase v₀).biUnion fun u_end =>
                  (mixedTraceSet H Φ a u_end (h - 2) w₁).image fun S => insert e₀ S

private lemma card_mixedRooted_le {D m₀ d_bl : ℕ} (hdeg : H.MaxDegLe D)
    (hprop : IsProperPartialHyperEdgeColoring H Φ) (hcodeg : H.MaxCodegLe m₀)
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) (h : ℕ) (e₀ : HyperBlank H Φ) :
    (mixedRooted H Φ h e₀).card ≤
      r * (r - 1) ^ 3 * m₀ * D * ((r - 1) ^ 2 * d_bl) ^ (h - 2) := by
  classical
  let M : ℕ := m₀ * ((r - 1) ^ 2 * d_bl) ^ (h - 2)
  unfold mixedRooted
  calc
    _ ≤ (H.verts e₀.1).card * ((r - 1) * (D * ((r - 1) * ((r - 1) * M)))) := by
          refine Finset.card_biUnion_le_card_mul _ _ _ fun v₀ hv₀ => ?_
          calc
            _ ≤ ((H.verts e₀.1).erase v₀).card * (D * ((r - 1) * ((r - 1) * M))) := by
                  refine Finset.card_biUnion_le_card_mul _ _ _ fun v₁ _ => ?_
                  calc
                    _ ≤ (oldEdgesAt H Φ v₁).card * ((r - 1) * ((r - 1) * M)) := by
                          refine Finset.card_biUnion_le_card_mul _ _ _ fun arm₁ harm₁ => ?_
                          have hv₁ : v₁ ∈ H.verts arm₁ := (Finset.mem_filter.1 harm₁).2.1
                          cases hca : Φ arm₁ with
                          | none => simp
                          | some a =>
                              calc
                                _ ≤ ((H.verts arm₁).erase v₁).card * ((r - 1) * M) := by
                                      refine Finset.card_biUnion_le_card_mul _ _ _ fun w₁ _ => ?_
                                      calc
                                        _ ≤ (oldEdgesAtColor H Φ v₀ a).card * ((r - 1) * M) := by
                                              refine Finset.card_biUnion_le_card_mul _ _ _
                                                fun armL harmL => ?_
                                              have hv₀L : v₀ ∈ H.verts armL :=
                                                (Finset.mem_filter.1 harmL).2.1
                                              calc
                                                _ ≤ ((H.verts armL).erase v₀).card * M :=
                                                      Finset.card_biUnion_le_card_mul _ _ _
                                                        fun u_end _ =>
                                                          Finset.card_image_le.trans
                                                            (card_mixedTraceSet_le H Φ hprop
                                                              hcodeg hd a u_end (h - 2) w₁)
                                                _ = (r - 1) * M := by
                                                      rw [card_verts_erase H armL v₀ hv₀L]
                                        _ ≤ 1 * ((r - 1) * M) :=
                                              Nat.mul_le_mul_right _
                                                (card_oldEdgesAtColor_le H Φ hprop v₀ a)
                                        _ = (r - 1) * M := one_mul _
                                _ = (r - 1) * ((r - 1) * M) := by
                                      rw [card_verts_erase H arm₁ v₁ hv₁]
                    _ ≤ D * ((r - 1) * ((r - 1) * M)) :=
                          Nat.mul_le_mul_right _ (card_oldEdgesAt_le H Φ hdeg v₁)
            _ = (r - 1) * (D * ((r - 1) * ((r - 1) * M))) := by
                  rw [card_verts_erase H e₀.1 v₀ hv₀]
    _ = r * (r - 1) ^ 3 * m₀ * D * ((r - 1) ^ 2 * d_bl) ^ (h - 2) := by
          rw [H.unif e₀.1]; dsimp only [M]; ring

private lemma mixedTrace_mem_of_cycle {h : ℕ} (hh : 3 ≤ h) (a : Fin Q)
    (cyc : BergeCycle H (2 * h))
    (hev : ∀ i : Fin (2 * h), i.1 % 2 = 0 → Φ (cyc.es i) = none)
    (hodd : ∀ i : Fin (2 * h), i.1 % 2 = 1 → Φ (cyc.es i) = some a) :
    ∀ t : ℕ, t ≤ h - 2 →
      let j0 := h - 1 - t
      let tailSet : Finset (HyperBlank H Φ) :=
        (Finset.univ.filter fun j : Fin h => j0 ≤ j.1).image
          fun j => ⟨cyc.es ⟨2 * j.1, by omega⟩, hev ⟨2 * j.1, by omega⟩ (by simp)⟩
      tailSet ∈ mixedTraceSet H Φ a (cyc.vs ⟨2 * h - 1, by omega⟩) t
        (cyc.vs ⟨2 * j0, by omega⟩) := by
  classical
  intro t
  induction t with
  | zero =>
      intro _
      let jlast : Fin h := ⟨h - 1, by omega⟩
      let ilast : Fin (2 * h) := ⟨2 * (h - 1), by omega⟩
      let elast : HyperBlank H Φ := ⟨cyc.es ilast, hev ilast (by simp [ilast])⟩
      have hne_v : cyc.vs ⟨2 * (h - 1 - 0), by omega⟩ ≠ cyc.vs ⟨2 * h - 1, by omega⟩ := by
        intro heq
        have hv := congrArg Fin.val (cyc.vs_inj heq)
        simp at hv; omega
      have hmem_cd : elast ∈ blankCodegEdges H Φ (cyc.vs ⟨2 * (h - 1 - 0), by omega⟩)
          (cyc.vs ⟨2 * h - 1, by omega⟩) := by
        unfold blankCodegEdges
        simp only [hne_v, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have hfin : (⟨2 * (h - 1 - 0), by omega⟩ : Fin (2 * h)) = ilast := Fin.ext (by simp [ilast])
          rw [hfin]; exact cyc.inc_left ilast
        · have hr := cyc.inc_right ilast
          have hfin : (⟨(ilast.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
              ⟨2 * h - 1, by omega⟩ := by
            apply Fin.ext
            simp only [ilast]
            rw [Nat.mod_eq_of_lt (by omega : 2 * (h - 1) + 1 < 2 * h)]
            omega
          simpa [elast, hfin] using hr
      unfold mixedTraceSet
      refine Finset.mem_image.2 ⟨elast, hmem_cd, ?_⟩
      ext e
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        exact ⟨jlast, by simp [jlast], rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj_eq : j = jlast := Fin.ext (by simp [jlast]; omega)
        rw [hj_eq]
  | succ t ih =>
      intro ht
      have hih := ih (by omega)
      let j0 := h - 1 - (t + 1)
      let j1 := h - 1 - t
      have hj1 : j1 = j0 + 1 := by omega
      let i_ev : Fin (2 * h) := ⟨2 * j0, by omega⟩
      let i_od : Fin (2 * h) := ⟨2 * j0 + 1, by omega⟩
      let i_nx : Fin (2 * h) := ⟨2 * j1, by omega⟩
      let e_bl : HyperBlank H Φ := ⟨cyc.es i_ev, hev i_ev (by simp [i_ev])⟩
      let arm : Fin m := cyc.es i_od
      unfold mixedTraceSet
      refine Finset.mem_biUnion.2 ⟨e_bl, ?_,
        Finset.mem_biUnion.2 ⟨cyc.vs i_od, ?_,
          Finset.mem_biUnion.2 ⟨arm, ?_,
            Finset.mem_biUnion.2 ⟨cyc.vs i_nx, ?_,
              Finset.mem_image.2 ⟨_, hih, ?_⟩⟩⟩⟩⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cyc.inc_left i_ev⟩
      · refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val (cyc.vs_inj heq)
          simp only [i_od] at hv; dsimp only [j0] at hv; omega
        · have hr := cyc.inc_right i_ev
          have hfin : (⟨(i_ev.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = i_od := by
            apply Fin.ext; simp [i_ev, i_od, Nat.mod_eq_of_lt (by omega : 2 * j0 + 1 < 2 * h)]
          simpa [e_bl, hfin] using hr
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cyc.inc_left i_od,
          hodd i_od (by simp [i_od])⟩
      · refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val (cyc.vs_inj heq)
          simp [i_nx, i_od] at hv; omega
        · have hr := cyc.inc_right i_od
          have hfin : (⟨(i_od.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = i_nx := by
            apply Fin.ext
            simp only [i_od, i_nx, hj1]
            rw [Nat.mod_eq_of_lt (by omega : 2 * j0 + 1 + 1 < 2 * h)]
            omega
          simpa [arm, hfin] using hr
      · ext e
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨⟨j0, by omega⟩, le_rfl, rfl⟩
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          by_cases hj0 : j.1 = j0
          · left
            refine Subtype.ext (congrArg cyc.es (Fin.ext ?_))
            simp [i_ev, hj0]
          · right
            exact ⟨j, by omega, rfl⟩

private lemma card_hPoolMixed_at_le {D m₀ d_bl : ℕ} (hdeg : H.MaxDegLe D)
    (hprop : IsProperPartialHyperEdgeColoring H Φ) (hcodeg : H.MaxCodegLe m₀)
    (hd : ∀ v : Fin n, (blankEdgesAt H Φ v).card ≤ d_bl) {h : ℕ} (hh : 3 ≤ h)
    (e₀ : HyperBlank H Φ) :
    ((hPoolMixed H Φ h).filter (fun S => e₀ ∈ S)).card ≤
      r * (r - 1) ^ 3 * m₀ * D * ((r - 1) ^ 2 * d_bl) ^ (h - 2) := by
  classical
  have hsub : (hPoolMixed H Φ h).filter (fun S => e₀ ∈ S) ⊆ mixedRooted H Φ h e₀ := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSmix, he₀S⟩
    rcases (Finset.mem_filter.1 hSmix).2 with ⟨_, cyc, a, hev, hodd, hS_iff⟩
    obtain ⟨i₀, hi₀_ev, hi₀_eq⟩ := (hS_iff e₀).1 he₀S
    let cyc' := shiftBergeCycle H cyc i₀.1
    have hpar_shift : ∀ i : Fin (2 * h), ((i.1 + i₀.1) % (2 * h)) % 2 = i.1 % 2 := by
      intro i
      have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, hi₀_ev, add_zero, Nat.mod_mod]
    have hev' : ∀ i : Fin (2 * h), i.1 % 2 = 0 → Φ (cyc'.es i) = none := fun i hi =>
      hev _ (by simpa using (hpar_shift i).trans hi)
    have hodd' : ∀ i : Fin (2 * h), i.1 % 2 = 1 → Φ (cyc'.es i) = some a := fun i hi =>
      hodd _ (by simpa using (hpar_shift i).trans hi)
    have he₀_0 : cyc'.es ⟨0, by omega⟩ = e₀.1 := by
      simp [cyc', shiftBergeCycle, Nat.mod_eq_of_lt i₀.isLt, hi₀_eq]
    have htr := mixedTrace_mem_of_cycle H Φ hh a cyc' hev' hodd' (h - 2) le_rfl
    have hj0_eq : h - 1 - (h - 2) = 1 := by omega
    let v₀ := cyc'.vs ⟨0, by omega⟩
    let v₁ := cyc'.vs ⟨1, by omega⟩
    let arm₁ := cyc'.es ⟨1, by omega⟩
    let w₁ := cyc'.vs ⟨2 * (h - 1 - (h - 2)), by omega⟩
    let armL := cyc'.es ⟨2 * h - 1, by omega⟩
    let u_end := cyc'.vs ⟨2 * h - 1, by omega⟩
    have harm₁_col : Φ arm₁ = some a := hodd' ⟨1, by omega⟩ (by simp)
    have harmL_col : Φ armL = some a := hodd' ⟨2 * h - 1, by omega⟩ (by simp; omega)
    unfold mixedRooted
    refine Finset.mem_biUnion.2 ⟨v₀, ?_,
      Finset.mem_biUnion.2 ⟨v₁, ?_,
        Finset.mem_biUnion.2 ⟨arm₁, ?_, ?_⟩⟩⟩
    · rw [← he₀_0]; exact cyc'.inc_left ⟨0, by omega⟩
    · refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val (cyc'.vs_inj heq); simp at hv
      · rw [← he₀_0]
        have hr := cyc'.inc_right ⟨0, by omega⟩
        have hfin : (⟨(0 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
            ⟨1, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * h)])
        simpa [v₁, hfin] using hr
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cyc'.inc_left ⟨1, by omega⟩, by simp [harm₁_col]⟩
    · rw [harm₁_col]
      refine Finset.mem_biUnion.2 ⟨w₁, ?_,
        Finset.mem_biUnion.2 ⟨armL, ?_,
          Finset.mem_biUnion.2 ⟨u_end, ?_,
            Finset.mem_image.2 ⟨_, htr, ?_⟩⟩⟩⟩
      · refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val (cyc'.vs_inj heq); simp at hv
        · have hr := cyc'.inc_right ⟨1, by omega⟩
          have hfin : (⟨(1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
              ⟨2 * (h - 1 - (h - 2)), by omega⟩ := by
            apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 2 < 2 * h)]; omega
          simpa [arm₁, w₁, hfin] using hr
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, harmL_col⟩
        have hr := cyc'.inc_right ⟨2 * h - 1, by omega⟩
        have hfin : (⟨(2 * h - 1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) =
            ⟨0, by omega⟩ := by
          apply Fin.ext
          have : 2 * h - 1 + 1 = 2 * h := by omega
          simp [this]
        simpa [armL, v₀, hfin] using hr
      · refine Finset.mem_erase.2 ⟨?_, cyc'.inc_left ⟨2 * h - 1, by omega⟩⟩
        intro heq
        have hv := congrArg Fin.val (cyc'.vs_inj heq); simp at hv; omega
      · ext e
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hS_iff e]
        constructor
        · rintro (rfl | ⟨j, _, rfl⟩)
          · exact ⟨i₀, hi₀_ev, hi₀_eq⟩
          · exact ⟨⟨(2 * j.1 + i₀.1) % (2 * h), Nat.mod_lt _ (by omega)⟩,
              by simpa using (hpar_shift ⟨2 * j.1, by omega⟩).trans (by simp), rfl⟩
        · rintro ⟨i, hi_ev, hi_eq⟩
          let i_val := (i.1 + 2 * h - i₀.1) % (2 * h)
          let i' : Fin (2 * h) := ⟨i_val, Nat.mod_lt _ (by omega)⟩
          have hii' : (i'.1 + i₀.1) % (2 * h) = i.1 := by
            have : i'.1 + i₀.1 ≡ i.1 [MOD 2 * h] := by
              calc
                i_val + i₀.1 ≡ (i.1 + 2 * h - i₀.1) + i₀.1 [MOD 2 * h] :=
                  Nat.ModEq.add_right i₀.1 (Nat.mod_modEq _ _)
                _ = i.1 + 2 * h := by omega
                _ ≡ i.1 [MOD 2 * h] := by simp [Nat.ModEq]
            rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] at this
            exact this
          have hce : cyc'.es i' = e.1 := by
            have hfin : (⟨(i'.1 + i₀.1) % (2 * h), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h)) = i :=
              Fin.ext hii'
            simpa [cyc', shiftBergeCycle, hfin] using hi_eq
          have hi'_ev : i'.1 % 2 = 0 := by
            have := hpar_shift i'; rw [hii'] at this; omega
          by_cases hi0 : i'.1 = 0
          · left
            have : cyc'.es ⟨0, by omega⟩ = e.1 := by
              have hfin : (⟨0, by omega⟩ : Fin (2 * h)) = i' := Fin.ext hi0.symm
              rw [hfin]; exact hce
            exact Subtype.ext (this.symm.trans he₀_0)
          · right
            refine ⟨⟨i'.1 / 2, by omega⟩, by dsimp only; omega, ?_⟩
            refine Subtype.ext ?_
            have hfin : (⟨2 * (i'.1 / 2), by omega⟩ : Fin (2 * h)) = i' := Fin.ext (by simp; omega)
            change cyc'.es ⟨2 * (i'.1 / 2), by omega⟩ = e.1
            rw [hfin]; exact hce
  exact (Finset.card_le_card hsub).trans (card_mixedRooted_le H Φ hdeg hprop hcodeg hd h e₀)

end HyperPools

section Completion

variable {n m r Q q : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
variable (Φ : Fin m → Option (Fin Q))

/-- Extend partial coloring `Φ` by assigning fresh palette colors `z : HyperBlank H Φ → Fin q`. -/
private def extendFresh (z : HyperBlank H Φ → Fin q) (e : Fin m) : Fin (Q + q) :=
  match h : Φ e with
  | some c => Fin.castAdd q c
  | none => Fin.natAdd Q (z ⟨e, h⟩)

private lemma extendFresh_old_ne_fresh (c : Fin Q) (b : Fin q) :
    Fin.castAdd q c ≠ Fin.natAdd Q b := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- If `z` avoids all four pools, then `extendFresh H Φ z` is a proper edge coloring and every
bichromatic Berge cycle of length `≥ 4` is already an all-old bichromatic cycle under `Φ`. -/
private theorem fresh_complete_of_avoid_pools
    (hpropΦ : IsProperPartialHyperEdgeColoring H Φ)
    (z : HyperBlank H Φ → Fin q)
    (hInc : ∀ S ∈ hPoolInc H Φ, ¬ (∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂))
    (hSq : ∀ S ∈ hPoolSq H Φ, ¬ (∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂))
    (hFresh : ∀ h ∈ Finset.Icc 2 m, ∀ P ∈ hPoolFresh H Φ h,
      ¬ ((∀ e₁ ∈ P.1, ∀ e₂ ∈ P.1, z e₁ = z e₂) ∧ (∀ e₁ ∈ P.2, ∀ e₂ ∈ P.2, z e₁ = z e₂)))
    (hMixed : ∀ h ∈ Finset.Icc 3 m, ∀ S ∈ hPoolMixed H Φ h,
      ¬ (∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂)) :
    IsProperHyperEdgeColoring H (extendFresh H Φ z) ∧
      ∀ (k : ℕ), 4 ≤ k → ∀ (cyc : BergeCycle H k) (c₁ c₂ : Fin (Q + q)),
        (∀ i : Fin k, extendFresh H Φ z (cyc.es i) = c₁ ∨ extendFresh H Φ z (cyc.es i) = c₂) →
        ∃ a₁ a₂ : Fin Q, ∀ i : Fin k, Φ (cyc.es i) = some a₁ ∨ Φ (cyc.es i) = some a₂ := by
  classical
  have hprop : IsProperHyperEdgeColoring H (extendFresh H Φ z) := by
    intro e₁ e₂ hne hndisj heq
    unfold extendFresh at heq
    split at heq
    · rename_i c₁ h₁
      split at heq
      · rename_i c₂ h₂
        have hc : c₁ = c₂ := Fin.castAdd_injective Q q heq
        exact hpropΦ e₁ e₂ hne hndisj c₁ h₁ (hc ▸ h₂)
      · exact extendFresh_old_ne_fresh c₁ _ heq
    · rename_i h₁
      split at heq
      · rename_i c₂ h₂
        exact extendFresh_old_ne_fresh c₂ _ heq.symm
      · rename_i h₂
        have hz : z ⟨e₁, h₁⟩ = z ⟨e₂, h₂⟩ := Fin.natAdd_injective q Q heq
        let b₁ : HyperBlank H Φ := ⟨e₁, h₁⟩
        let b₂ : HyperBlank H Φ := ⟨e₂, h₂⟩
        have hbne : b₁ ≠ b₂ := fun h => hne (congrArg Subtype.val h)
        have hS_in : ({b₁, b₂} : Finset (HyperBlank H Φ)) ∈ hPoolInc H Φ :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pair hbne,
            b₁, b₂, hbne, rfl, hndisj⟩
        refine hInc {b₁, b₂} hS_in fun x hx y hy => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx2 <;>
          rcases Finset.mem_insert.1 hy with rfl | hy2
        · rfl
        · rw [Finset.mem_singleton.1 hy2]; exact hz
        · rw [Finset.mem_singleton.1 hx2]; exact hz.symm
        · rw [Finset.mem_singleton.1 hx2, Finset.mem_singleton.1 hy2]
  refine ⟨hprop, ?_⟩
  intro k hk cyc c₁ c₂ hbi
  obtain ⟨h, a, b, hh2, rfl, hab, hev_col, hodd_col⟩ :=
    bergeCycle_bichromatic_even_alt H hprop hk cyc hbi
  have h2h_le_m : 2 * h ≤ m := by
    have := Fintype.card_le_of_injective cyc.es cyc.es_inj
    simpa using this
  have hh_le_m : h ≤ m := by omega
  have hcase : ∀ (col : Fin (Q + q)),
      (∃ a₀ : Fin Q, col = Fin.castAdd q a₀) ∨ (∃ b₀ : Fin q, col = Fin.natAdd Q b₀) := by
    intro col
    by_cases hlt : col.1 < Q
    · exact Or.inl ⟨⟨col.1, hlt⟩, Fin.ext (by simp)⟩
    · exact Or.inr ⟨⟨col.1 - Q, by omega⟩, Fin.ext (by simp; omega)⟩
  have hval_old : ∀ (e : Fin m) (a₀ : Fin Q),
      extendFresh H Φ z e = Fin.castAdd q a₀ → Φ e = some a₀ := by
    intro e a₀ heq
    unfold extendFresh at heq
    split at heq
    · rename_i c hc
      rw [hc, Fin.castAdd_injective Q q heq]
    · exact absurd heq.symm (extendFresh_old_ne_fresh a₀ _)
  have hval_fresh : ∀ (e : Fin m) (b₀ : Fin q),
      extendFresh H Φ z e = Fin.natAdd Q b₀ → ∃ hbl : Φ e = none, z ⟨e, hbl⟩ = b₀ := by
    intro e b₀ heq
    unfold extendFresh at heq
    split at heq
    · rename_i c _
      exact absurd heq (extendFresh_old_ne_fresh c b₀)
    · rename_i hbl
      exact ⟨hbl, Fin.natAdd_injective q Q heq⟩
  rcases hcase a with ⟨a₀, ha_eq⟩ | ⟨b₀, ha_eq⟩ <;> rcases hcase b with ⟨a₁, hb_eq⟩ | ⟨b₁, hb_eq⟩
  · -- Both old: return `(a₀, a₁)`
    refine ⟨a₀, a₁, fun i => ?_⟩
    by_cases hpar : i.1 % 2 = 0
    · exact Or.inl (hval_old _ _ ((hev_col i hpar).trans ha_eq))
    · exact Or.inr (hval_old _ _ ((hodd_col i (by omega)).trans hb_eq))
  · -- Even old `a₀`, odd fresh `b₁`: shift by 1 so even is fresh and odd is old
    exfalso
    let cyc' := shiftBergeCycle H cyc 1
    have hdiv : 2 ∣ 2 * h := ⟨h, rfl⟩
    have hev_bl : ∀ i : Fin (2 * h), i.1 % 2 = 0 →
        ∃ hbl : Φ (cyc'.es i) = none, z ⟨cyc'.es i, hbl⟩ = b₁ := by
      intro i hi
      have hodd_i : ((i.1 + 1) % (2 * h)) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ hdiv]; omega
      exact hval_fresh _ _ ((hodd_col ⟨(i.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ hodd_i).trans hb_eq)
    have hodd_old : ∀ i : Fin (2 * h), i.1 % 2 = 1 → Φ (cyc'.es i) = some a₀ := by
      intro i hi
      have hev_i : ((i.1 + 1) % (2 * h)) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ hdiv]; omega
      exact hval_old _ _ ((hev_col ⟨(i.1 + 1) % (2 * h), Nat.mod_lt _ (by omega)⟩ hev_i).trans ha_eq)
    by_cases hh2_eq : h = 2
    · subst hh2_eq
      let e0 : HyperBlank H Φ := ⟨cyc'.es ⟨0, by omega⟩, (hev_bl ⟨0, by omega⟩ (by simp)).1⟩
      let e2 : HyperBlank H Φ := ⟨cyc'.es ⟨2, by omega⟩, (hev_bl ⟨2, by omega⟩ (by simp)).1⟩
      have he02 : e0 ≠ e2 := fun heq => by
        have := congrArg Fin.val (cyc'.es_inj (congrArg Subtype.val heq)); simp at this
      have hopp : e2.1 ∈ hyperMixedSquareOpposites H Φ e0.1 := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => he02 (Subtype.ext h.symm), e2.2,
          a₀, cyc'.es ⟨1, by omega⟩, cyc'.es ⟨3, by omega⟩,
          cyc'.vs ⟨1, by omega⟩, cyc'.vs ⟨0, by omega⟩,
          cyc'.vs ⟨2, by omega⟩, cyc'.vs ⟨3, by omega⟩,
          ?_, ?_, ?_, ?_, ?_, hodd_old ⟨1, by omega⟩ (by simp), hodd_old ⟨3, by omega⟩ (by simp),
          ?_, cyc'.inc_left ⟨0, by omega⟩, ?_,
          cyc'.inc_left ⟨2, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_,
          cyc'.inc_left ⟨1, by omega⟩, ?_, ?_, cyc'.inc_left ⟨3, by omega⟩⟩
        all_goals
          try (intro heq; have := congrArg Fin.val (cyc'.es_inj heq); simp at this)
          try (intro heq; have := congrArg Fin.val (cyc'.vs_inj heq); simp at this)
          try exact cyc'.inc_right ⟨0, by omega⟩
          try exact cyc'.inc_right ⟨1, by omega⟩
          try exact cyc'.inc_right ⟨2, by omega⟩
          try simpa using cyc'.inc_right ⟨3, by omega⟩
      have hS_in : ({e0, e2} : Finset (HyperBlank H Φ)) ∈ hPoolSq H Φ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pair he02, e0, e2, he02, rfl, hopp⟩
      have hz0 : z e0 = b₁ := (hev_bl ⟨0, by omega⟩ (by simp)).2
      have hz2 : z e2 = b₁ := (hev_bl ⟨2, by omega⟩ (by simp)).2
      refine hSq {e0, e2} hS_in fun x hx y hy => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx2 <;>
        rcases Finset.mem_insert.1 hy with rfl | hy2
      · rfl
      · rw [Finset.mem_singleton.1 hy2, hz0, hz2]
      · rw [Finset.mem_singleton.1 hx2, hz0, hz2]
      · rw [Finset.mem_singleton.1 hx2, Finset.mem_singleton.1 hy2]
    · have hh3 : 3 ≤ h := by omega
      let S : Finset (HyperBlank H Φ) :=
        (Finset.univ : Finset (Fin h)).image fun j =>
          ⟨cyc'.es ⟨2 * j.1, by omega⟩, (hev_bl ⟨2 * j.1, by omega⟩ (by simp)).1⟩
      have hS_card : S.card = h := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ heq
          have hv := congrArg Fin.val (cyc'.es_inj (congrArg Subtype.val heq))
          simp at hv
          exact Fin.ext (by omega)
      have hS_iff : ∀ e : HyperBlank H Φ,
          e ∈ S ↔ ∃ i : Fin (2 * h), i.1 % 2 = 0 ∧ cyc'.es i = e.1 := by
        intro e
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨⟨2 * j.1, by omega⟩, by simp, rfl⟩
        · rintro ⟨i, hi_ev, hi_eq⟩
          refine ⟨⟨i.1 / 2, by omega⟩, Subtype.ext ?_⟩
          have hfin : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * h)) = i := Fin.ext (by simp; omega)
          change cyc'.es ⟨2 * (i.1 / 2), by omega⟩ = e.1
          rw [hfin]; exact hi_eq
      have hS_in : S ∈ hPoolMixed H Φ h :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hS_card, cyc', a₀,
          fun i hi => (hev_bl i hi).1, hodd_old, hS_iff⟩
      refine hMixed h (Finset.mem_Icc.2 ⟨hh3, hh_le_m⟩) S hS_in fun x hx y hy => ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.1 hy
      rw [(hev_bl ⟨2 * j₁.1, by omega⟩ (by simp)).2, (hev_bl ⟨2 * j₂.1, by omega⟩ (by simp)).2]
  · -- Even fresh `b₀`, odd old `a₁`
    exfalso
    have hev_bl : ∀ i : Fin (2 * h), i.1 % 2 = 0 →
        ∃ hbl : Φ (cyc.es i) = none, z ⟨cyc.es i, hbl⟩ = b₀ := fun i hi =>
      hval_fresh _ _ ((hev_col i hi).trans ha_eq)
    have hodd_old : ∀ i : Fin (2 * h), i.1 % 2 = 1 → Φ (cyc.es i) = some a₁ := fun i hi =>
      hval_old _ _ ((hodd_col i hi).trans hb_eq)
    by_cases hh2_eq : h = 2
    · subst hh2_eq
      let e0 : HyperBlank H Φ := ⟨cyc.es ⟨0, by omega⟩, (hev_bl ⟨0, by omega⟩ (by simp)).1⟩
      let e2 : HyperBlank H Φ := ⟨cyc.es ⟨2, by omega⟩, (hev_bl ⟨2, by omega⟩ (by simp)).1⟩
      have he02 : e0 ≠ e2 := fun heq => by
        have := congrArg Fin.val (cyc.es_inj (congrArg Subtype.val heq)); simp at this
      have hopp : e2.1 ∈ hyperMixedSquareOpposites H Φ e0.1 := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => he02 (Subtype.ext h.symm), e2.2,
          a₁, cyc.es ⟨1, by omega⟩, cyc.es ⟨3, by omega⟩,
          cyc.vs ⟨1, by omega⟩, cyc.vs ⟨0, by omega⟩,
          cyc.vs ⟨2, by omega⟩, cyc.vs ⟨3, by omega⟩,
          ?_, ?_, ?_, ?_, ?_, hodd_old ⟨1, by omega⟩ (by simp), hodd_old ⟨3, by omega⟩ (by simp),
          ?_, cyc.inc_left ⟨0, by omega⟩, ?_,
          cyc.inc_left ⟨2, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_,
          cyc.inc_left ⟨1, by omega⟩, ?_, ?_, cyc.inc_left ⟨3, by omega⟩⟩
        all_goals
          try (intro heq; have := congrArg Fin.val (cyc.es_inj heq); simp at this)
          try (intro heq; have := congrArg Fin.val (cyc.vs_inj heq); simp at this)
          try exact cyc.inc_right ⟨0, by omega⟩
          try exact cyc.inc_right ⟨1, by omega⟩
          try exact cyc.inc_right ⟨2, by omega⟩
          try simpa using cyc.inc_right ⟨3, by omega⟩
      have hS_in : ({e0, e2} : Finset (HyperBlank H Φ)) ∈ hPoolSq H Φ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pair he02, e0, e2, he02, rfl, hopp⟩
      have hz0 : z e0 = b₀ := (hev_bl ⟨0, by omega⟩ (by simp)).2
      have hz2 : z e2 = b₀ := (hev_bl ⟨2, by omega⟩ (by simp)).2
      refine hSq {e0, e2} hS_in fun x hx y hy => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx2 <;>
        rcases Finset.mem_insert.1 hy with rfl | hy2
      · rfl
      · rw [Finset.mem_singleton.1 hy2, hz0, hz2]
      · rw [Finset.mem_singleton.1 hx2, hz0, hz2]
      · rw [Finset.mem_singleton.1 hx2, Finset.mem_singleton.1 hy2]
    · have hh3 : 3 ≤ h := by omega
      let S : Finset (HyperBlank H Φ) :=
        (Finset.univ : Finset (Fin h)).image fun j =>
          ⟨cyc.es ⟨2 * j.1, by omega⟩, (hev_bl ⟨2 * j.1, by omega⟩ (by simp)).1⟩
      have hS_card : S.card = h := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ heq
          have hv := congrArg Fin.val (cyc.es_inj (congrArg Subtype.val heq))
          simp at hv
          exact Fin.ext (by omega)
      have hS_iff : ∀ e : HyperBlank H Φ,
          e ∈ S ↔ ∃ i : Fin (2 * h), i.1 % 2 = 0 ∧ cyc.es i = e.1 := by
        intro e
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨⟨2 * j.1, by omega⟩, by simp, rfl⟩
        · rintro ⟨i, hi_ev, hi_eq⟩
          refine ⟨⟨i.1 / 2, by omega⟩, Subtype.ext ?_⟩
          have hfin : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * h)) = i := Fin.ext (by simp; omega)
          change cyc.es ⟨2 * (i.1 / 2), by omega⟩ = e.1
          rw [hfin]; exact hi_eq
      have hS_in : S ∈ hPoolMixed H Φ h :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hS_card, cyc, a₁,
          fun i hi => (hev_bl i hi).1, hodd_old, hS_iff⟩
      refine hMixed h (Finset.mem_Icc.2 ⟨hh3, hh_le_m⟩) S hS_in fun x hx y hy => ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.1 hy
      rw [(hev_bl ⟨2 * j₁.1, by omega⟩ (by simp)).2, (hev_bl ⟨2 * j₂.1, by omega⟩ (by simp)).2]
  · -- Both fresh: `b₀` on even, `b₁` on odd
    exfalso
    have hev_bl : ∀ i : Fin (2 * h), i.1 % 2 = 0 →
        ∃ hbl : Φ (cyc.es i) = none, z ⟨cyc.es i, hbl⟩ = b₀ := fun i hi =>
      hval_fresh _ _ ((hev_col i hi).trans ha_eq)
    have hodd_bl : ∀ i : Fin (2 * h), i.1 % 2 = 1 →
        ∃ hbl : Φ (cyc.es i) = none, z ⟨cyc.es i, hbl⟩ = b₁ := fun i hi =>
      hval_fresh _ _ ((hodd_col i hi).trans hb_eq)
    have hall_bl : ∀ i : Fin (2 * h), Φ (cyc.es i) = none := fun i => by
      by_cases hp : i.1 % 2 = 0
      · exact (hev_bl i hp).1
      · exact (hodd_bl i (by omega)).1
    let S₁ : Finset (HyperBlank H Φ) :=
      (Finset.univ : Finset (Fin h)).image fun j =>
        ⟨cyc.es ⟨2 * j.1, by omega⟩, hall_bl ⟨2 * j.1, by omega⟩⟩
    let S₂ : Finset (HyperBlank H Φ) :=
      (Finset.univ : Finset (Fin h)).image fun j =>
        ⟨cyc.es ⟨2 * j.1 + 1, by omega⟩, hall_bl ⟨2 * j.1 + 1, by omega⟩⟩
    have hS₁_card : S₁.card = h := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        have hv := congrArg Fin.val (cyc.es_inj (congrArg Subtype.val heq))
        simp at hv; exact Fin.ext (by omega)
    have hS₂_card : S₂.card = h := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        have hv := congrArg Fin.val (cyc.es_inj (congrArg Subtype.val heq))
        simp at hv; exact Fin.ext (by omega)
    have hdisj : Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.2 fun e he₁ he₂ => ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.1 he₂
      have hv := congrArg Fin.val (cyc.es_inj (congrArg Subtype.val heq))
      simp at hv; omega
    have hS₁_iff : ∀ e : HyperBlank H Φ,
        e ∈ S₁ ↔ ∃ i : Fin (2 * h), i.1 % 2 = 0 ∧ cyc.es i = e.1 := by
      intro e
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨⟨2 * j.1, by omega⟩, by simp, rfl⟩
      · rintro ⟨i, hi_ev, hi_eq⟩
        refine ⟨⟨i.1 / 2, by omega⟩, Subtype.ext ?_⟩
        have hfin : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * h)) = i := Fin.ext (by simp; omega)
        change cyc.es ⟨2 * (i.1 / 2), by omega⟩ = e.1
        rw [hfin]; exact hi_eq
    have hS₂_iff : ∀ e : HyperBlank H Φ,
        e ∈ S₂ ↔ ∃ i : Fin (2 * h), i.1 % 2 = 1 ∧ cyc.es i = e.1 := by
      intro e
      simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨⟨2 * j.1 + 1, by omega⟩, by simp, rfl⟩
      · rintro ⟨i, hi_odd, hi_eq⟩
        refine ⟨⟨i.1 / 2, by omega⟩, Subtype.ext ?_⟩
        have hfin : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * h)) = i := Fin.ext (by simp; omega)
        change cyc.es ⟨2 * (i.1 / 2) + 1, by omega⟩ = e.1
        rw [hfin]; exact hi_eq
    have hP_in : (S₁, S₂) ∈ hPoolFresh H Φ h :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₁_card, hS₂_card, hdisj, cyc, hall_bl, hS₁_iff, hS₂_iff⟩
    refine hFresh h (Finset.mem_Icc.2 ⟨hh2, hh_le_m⟩) (S₁, S₂) hP_in ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.1 hy
      rw [(hev_bl ⟨2 * j₁.1, by omega⟩ (by simp)).2, (hev_bl ⟨2 * j₂.1, by omega⟩ (by simp)).2]
    · intro x hx y hy
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.1 hy
      rw [(hodd_bl ⟨2 * j₁.1 + 1, by omega⟩ (by simp)).2,
        (hodd_bl ⟨2 * j₂.1 + 1, by omega⟩ (by simp)).2]

private lemma sum_subtype_ite_berge {α : Type*}
    (P : Finset α) (Q : α → Prop) {d₁ d₂ : DecidablePred Q} (g : α → ℝ) :
    ∑ x : {a // a ∈ P}, (@ite ℝ (Q x.1) (d₁ x.1) (g x.1) 0) =
      ∑ a ∈ @Finset.filter α Q d₂ P, g a := by
  let : DecidablePred Q := d₂
  rw [Finset.sum_filter (s := P) (p := Q) (f := g)]
  rw [← Finset.sum_coe_sort P (fun a => if Q a then g a else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Q x.1 <;> simp [h]

private lemma sum_sigma_ite_berge {α : Type*}
    (I : Finset ℕ) (P : ℕ → Finset α) (Q : α → Prop)
    {d₁ : ℕ → DecidablePred Q} {d₂ : ℕ → DecidablePred Q} (g : α → ℝ) :
    ∑ x : (h : {h // h ∈ I}) × {a // a ∈ P h.1}, (@ite ℝ (Q x.2.1) (d₁ x.1.1 x.2.1) (g x.2.1) 0) =
      ∑ h ∈ I, ∑ a ∈ @Finset.filter α Q (d₂ h) (P h), g a := by
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort I (fun h => ∑ a ∈ @Finset.filter α Q (d₂ h) (P h), g a)]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact sum_subtype_ite_berge (P h.1) Q (d₁ := d₁ h.1) (d₂ := d₂ h.1) g

private lemma r_pow_le_Cr {r m₀ : ℕ} (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) :
    let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
    let K_sq : ℝ := (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)
    (20000 : ℝ) ≤ C_r ∧
    (r : ℝ) ≤ C_r ∧
    ((r : ℝ) - 1) ^ 2 ≤ C_r ∧
    K_sq ≤ C_r ∧
    (r : ℝ) * ((r : ℝ) - 1) ^ 3 * (m₀ : ℝ) ≤ C_r ∧
    (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) ≤ (1 + (m₀ : ℝ)) ^ 2 * ((r : ℝ) + 1) ^ 8 := by
  intro C_r K_sq
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hm₀_r : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hr1_ge3 : (3 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hpow4_81 : (81 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := by
    calc (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
      _ ≤ ((r : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hr1_ge3 4
  have h1m : (2 : ℝ) ≤ 1 + (m₀ : ℝ) := by linarith
  have hCr_20000 : (20000 : ℝ) ≤ C_r := by dsimp only [C_r]; nlinarith
  have hr_le_r1 : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hrm1_le_r1 : (r : ℝ) - 1 ≤ (r : ℝ) + 1 := by linarith
  have hrm1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hr1_ge1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hpow2_le : ((r : ℝ) - 1) ^ 2 ≤ ((r : ℝ) + 1) ^ 4 := by
    calc ((r : ℝ) - 1) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hrm1_nn hrm1_le_r1 2
      _ = ((r : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hr1_ge1) (by positivity)
      _ = ((r : ℝ) + 1) ^ 4 := by ring
  have hr_le_pow4 : (r : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := by
    calc (r : ℝ) ≤ (r : ℝ) + 1 := hr_le_r1
      _ = ((r : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hr1_ge1) (by positivity)
      _ = ((r : ℝ) + 1) ^ 4 := by ring
  have hK_pow4 : (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 ≤ ((r : ℝ) + 1) ^ 4 := by
    calc (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2
        ≤ ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hr_le_r1 2)
            (pow_le_pow_left₀ hrm1_nn hrm1_le_r1 2) (by positivity) (by positivity)
      _ = ((r : ℝ) + 1) ^ 4 := by ring
  have hA_pow4 : (r : ℝ) * ((r : ℝ) - 1) ^ 3 ≤ ((r : ℝ) + 1) ^ 4 := by
    calc (r : ℝ) * ((r : ℝ) - 1) ^ 3
        ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ 3 :=
          mul_le_mul hr_le_r1 (pow_le_pow_left₀ hrm1_nn hrm1_le_r1 3) (by positivity) (by positivity)
      _ = ((r : ℝ) + 1) ^ 4 := by ring
  have hB_pow8 : (r : ℝ) * ((r : ℝ) - 1) ^ 5 ≤ ((r : ℝ) + 1) ^ 8 := by
    calc (r : ℝ) * ((r : ℝ) - 1) ^ 5
        ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ 5 :=
          mul_le_mul hr_le_r1 (pow_le_pow_left₀ hrm1_nn hrm1_le_r1 5) (by positivity) (by positivity)
      _ = ((r : ℝ) + 1) ^ 6 * 1 := by ring
      _ ≤ ((r : ℝ) + 1) ^ 6 * ((r : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hr1_ge1) (by positivity)
      _ = ((r : ℝ) + 1) ^ 8 := by ring
  refine ⟨hCr_20000, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [C_r]; nlinarith
  · dsimp only [C_r]; nlinarith
  · have hm : (m₀ : ℝ) ≤ 1 + (m₀ : ℝ) := by linarith
    dsimp only [K_sq, C_r]; nlinarith [mul_le_mul hK_pow4 hm (by positivity) (by positivity)]
  · have hm : (m₀ : ℝ) ≤ 1 + (m₀ : ℝ) := by linarith
    dsimp only [C_r]; nlinarith [mul_le_mul hA_pow4 hm (by positivity) (by positivity)]
  · have hm : (m₀ : ℝ) ≤ (1 + (m₀ : ℝ)) ^ 2 := by nlinarith
    have hmul := mul_le_mul hB_pow8 hm (by positivity) (by positivity)
    linarith

private lemma charge_inc_le {n m r Q q d_bl : ℕ} {m₀ : ℕ}
    (H : UniformHypergraph (Fin n) (Fin m) r) (Φ₁ : Fin m → Option (Fin Q))
    (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) (hq_pos_nat : 1 ≤ q)
    (hd_bl_at : ∀ v : Fin n, (blankEdgesAt H Φ₁ v).card ≤ d_bl)
    (hdbl_div_q : (d_bl : ℝ) / (q : ℝ) ≤ 1 / (8 * (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4) ^ 2))
    (e₀ : HyperBlank H Φ₁) :
    ∑ S ∈ (hPoolInc H Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
      (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
        {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤ 1 / 8 := by
  let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
  have hbounds := r_pow_le_Cr hr hm₀
  have hCr_20000 : (20000 : ℝ) ≤ C_r := hbounds.1
  have hr_le_Cr : (r : ℝ) ≤ C_r := hbounds.2.1
  have hCr_pos : 0 < C_r := by linarith
  have hterm : ∀ S ∈ (hPoolInc H Φ₁).filter (fun S => e₀ ∈ S),
      (2 : ℝ) ^ S.card * (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
        {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤ 4 * (q : ℝ)⁻¹ := by
    intro S hS
    have hc2 : S.card = 2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1
    have hprob := probOf_all_equal_le hq_pos_nat S (Finset.card_pos.1 (by omega))
    rw [hc2] at hprob ⊢
    norm_num at hprob ⊢
    linarith
  calc
    _ ≤ ∑ _S ∈ (hPoolInc H Φ₁).filter (fun S => e₀ ∈ S), (4 * (q : ℝ)⁻¹) :=
          Finset.sum_le_sum hterm
    _ = (((hPoolInc H Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ) * (4 * (q : ℝ)⁻¹) := by simp
    _ ≤ ((r * d_bl : ℕ) : ℝ) * (4 * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_hPoolInc_at_le H Φ₁ hd_bl_at e₀) (by positivity)
    _ = 4 * (r : ℝ) * ((d_bl : ℝ) / (q : ℝ)) := by push_cast; ring
    _ ≤ 4 * (r : ℝ) * (1 / (8 * C_r ^ 2)) :=
          mul_le_mul_of_nonneg_left hdbl_div_q (by positivity)
    _ ≤ 1 / 8 := by
          have hnum : 4 * (r : ℝ) ≤ C_r ^ 2 := by nlinarith
          rw [show 4 * (r : ℝ) * (1 / (8 * C_r ^ 2)) = (4 * (r : ℝ)) / (8 * C_r ^ 2) by ring]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith

private lemma charge_sq_le {n m r Q q D m₀ : ℕ} {δ : ℝ}
    (H : UniformHypergraph (Fin n) (Fin m) r) (Φ₁ : Fin m → Option (Fin Q))
    (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) (hq_pos_nat : 1 ≤ q)
    (hMixedSq : ∀ e : Fin m, Φ₁ e = none →
      ((hyperMixedSquareOpposites H Φ₁ e).card : ℝ) ≤
        ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)) * δ * (D : ℝ))
    (hδD_div_q : δ * (D : ℝ) / (q : ℝ) ≤ 1 / (8 * (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4) ^ 2))
    (e₀ : HyperBlank H Φ₁) :
    ∑ S ∈ (hPoolSq H Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
      (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
        {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤ 1 / 8 := by
  let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
  let K_sq : ℝ := (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)
  have hbounds := r_pow_le_Cr hr hm₀
  have hCr_20000 : (20000 : ℝ) ≤ C_r := hbounds.1
  have hKsq_le_Cr : K_sq ≤ C_r := hbounds.2.2.2.1
  have hCr_pos : 0 < C_r := by linarith
  have hterm : ∀ S ∈ (hPoolSq H Φ₁).filter (fun S => e₀ ∈ S),
      (2 : ℝ) ^ S.card * (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
        {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤ 4 * (q : ℝ)⁻¹ := by
    intro S hS
    have hc2 : S.card = 2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1
    have hprob := probOf_all_equal_le hq_pos_nat S (Finset.card_pos.1 (by omega))
    rw [hc2] at hprob ⊢
    norm_num at hprob ⊢
    linarith
  have hsq_le : (((hPoolSq H Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ) ≤ K_sq * δ * (D : ℝ) := by
    calc
      (((hPoolSq H Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ)
          ≤ ((hyperMixedSquareOpposites H Φ₁ e₀.1).card : ℝ) := by
            exact_mod_cast card_hPoolSq_at_le H Φ₁ e₀
      _ ≤ K_sq * δ * (D : ℝ) := hMixedSq e₀.1 e₀.2
  calc
    _ ≤ ∑ _S ∈ (hPoolSq H Φ₁).filter (fun S => e₀ ∈ S), (4 * (q : ℝ)⁻¹) :=
          Finset.sum_le_sum hterm
    _ = (((hPoolSq H Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ) * (4 * (q : ℝ)⁻¹) := by simp
    _ ≤ (K_sq * δ * (D : ℝ)) * (4 * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
    _ = 4 * K_sq * (δ * (D : ℝ) / (q : ℝ)) := by ring
    _ ≤ 4 * K_sq * (1 / (8 * C_r ^ 2)) :=
          mul_le_mul_of_nonneg_left hδD_div_q (by dsimp only [K_sq]; positivity)
    _ ≤ 1 / 8 := by
          have hnum : 4 * K_sq ≤ C_r ^ 2 := by nlinarith
          rw [show 4 * K_sq * (1 / (8 * C_r ^ 2)) = (4 * K_sq) / (8 * C_r ^ 2) by ring]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith

private lemma charge_fresh_le {n m r Q q d_bl m₀ : ℕ}
    (H : UniformHypergraph (Fin n) (Fin m) r) (Φ₁ : Fin m → Option (Fin Q))
    (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) (hq_pos_nat : 1 ≤ q)
    (hcodeg : H.MaxCodegLe m₀)
    (hd_bl_at : ∀ v : Fin n, (blankEdgesAt H Φ₁ v).card ≤ d_bl)
    (hdbl_div_q : (d_bl : ℝ) / (q : ℝ) ≤ 1 / (8 * (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4) ^ 2))
    (e₀ : HyperBlank H Φ₁) :
    ∑ h ∈ Finset.Icc 2 m, ∑ P ∈ (hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2),
      (2 : ℝ) ^ (P.1 ∪ P.2).card *
        (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
          {z | (∀ e₁ ∈ P.1, ∀ e₂ ∈ P.1, z e₁ = z e₂) ∧
            (∀ e₁ ∈ P.2, ∀ e₂ ∈ P.2, z e₁ = z e₂)} ≤ 1 / 4 := by
  classical
  let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
  have hbounds := r_pow_le_Cr hr hm₀
  have hCr_20000 : (20000 : ℝ) ≤ C_r := hbounds.1
  have hr_le_Cr : (r : ℝ) ≤ C_r := hbounds.2.1
  have hpoly : (r : ℝ) * ((r : ℝ) - 1) ^ 3 * (m₀ : ℝ) ≤ C_r := hbounds.2.2.2.2.1
  have hCr_pos : 0 < C_r := by linarith
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  let ρ_A : ℝ := (2 * ((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ 2
  have hρA_nn : 0 ≤ ρ_A := by dsimp only [ρ_A]; positivity
  have hbase_le : 2 * ((r : ℝ) - 1) * ((d_bl : ℝ) / (q : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 * ((r : ℝ) - 1) * ((d_bl : ℝ) / (q : ℝ)) ≤
        2 * ((r : ℝ) - 1) * (1 / (8 * C_r ^ 2)) :=
      mul_le_mul_of_nonneg_left hdbl_div_q (by linarith)
    refine h1.trans ?_
    rw [show 2 * ((r : ℝ) - 1) * (1 / (8 * C_r ^ 2)) = (2 * ((r : ℝ) - 1)) / (8 * C_r ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρA_le : ρ_A ≤ 1 / 2 := by
    have heq : 2 * ((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ) =
        2 * ((r : ℝ) - 1) * ((d_bl : ℝ) / (q : ℝ)) := by ring
    dsimp only [ρ_A]; rw [heq]
    have hnn : 0 ≤ 2 * ((r : ℝ) - 1) * ((d_bl : ℝ) / (q : ℝ)) := by positivity
    nlinarith
  let A2 : ℝ := 32 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
    (((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ 2
  have hA2_le : A2 ≤ 1 / 8 := by
    have hsq : (((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ 2 ≤
        (((r : ℝ) - 1) * (1 / (8 * C_r ^ 2))) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdbl_div_q hrm1_nn
    have hA2_1 : A2 ≤ 32 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
        (((r : ℝ) - 1) * (1 / (8 * C_r ^ 2))) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    refine hA2_1.trans ?_
    have hrew : 32 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
        (((r : ℝ) - 1) * (1 / (8 * C_r ^ 2))) ^ 2 =
        ((r : ℝ) * ((r : ℝ) - 1) ^ 3 * (m₀ : ℝ)) / (2 * C_r ^ 4) := by
      field_simp [hCr_pos.ne']; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4Cr : 8 * C_r ≤ 2 * C_r ^ 4 := by
      have : (4 : ℝ) ≤ C_r ^ 3 := by
        calc (4 : ℝ) ≤ C_r := by linarith
          _ = C_r * 1 := (mul_one _).symm
          _ ≤ C_r * C_r ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hCr_pos.le
          _ = C_r ^ 3 := by ring
      nlinarith [show C_r ^ 4 = C_r * C_r ^ 3 by ring]
    linarith
  have hinner : ∀ h ∈ Finset.Icc 2 m,
      ∑ P ∈ (hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2),
        (2 : ℝ) ^ (P.1 ∪ P.2).card *
          (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
            {z | (∀ e₁ ∈ P.1, ∀ e₂ ∈ P.1, z e₁ = z e₂) ∧
              (∀ e₁ ∈ P.2, ∀ e₂ ∈ P.2, z e₁ = z e₂)} ≤ A2 * ρ_A ^ (h - 2) := by
    intro h hh
    have hh2 : 2 ≤ h := (Finset.mem_Icc.1 hh).1
    have hterm : ∀ P ∈ (hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2),
        (2 : ℝ) ^ (P.1 ∪ P.2).card *
          (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
            {z | (∀ e₁ ∈ P.1, ∀ e₂ ∈ P.1, z e₁ = z e₂) ∧
              (∀ e₁ ∈ P.2, ∀ e₂ ∈ P.2, z e₁ = z e₂)} ≤
          (2 : ℝ) ^ (2 * h) * ((q : ℝ)⁻¹) ^ (2 * h - 2) := by
      intro P hP
      rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hP).1).2 with ⟨hc1, hc2, hdisj, _⟩
      have hcard_un : (P.1 ∪ P.2).card = 2 * h := by
        rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
      have hprob := probOf_two_const_le hq_pos_nat P.1 P.2
        (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) hdisj
      rw [hc1, hc2, ← pow_add, show h - 1 + (h - 1) = 2 * h - 2 by omega] at hprob
      rw [hcard_un]
      exact mul_le_mul_of_nonneg_left hprob (by positivity)
    have hcard_f : (((hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2)).card : ℝ) ≤
        2 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
          (((r : ℝ) - 1) * (d_bl : ℝ)) ^ (2 * h - 2) := by
      have hnat := card_hPoolFresh_at_le H Φ₁ hcodeg hd_bl_at hh2 e₀
      have hcast : (((hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2)).card : ℝ) ≤
          ((2 * r * (r - 1) * m₀ * ((r - 1) * d_bl) ^ (2 * h - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        simpa using (Nat.cast_sub (show 1 ≤ r by omega) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
      simpa [hr1] using hcast
    calc
      _ ≤ ∑ _P ∈ (hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2),
            ((2 : ℝ) ^ (2 * h) * ((q : ℝ)⁻¹) ^ (2 * h - 2)) := Finset.sum_le_sum hterm
      _ = (((hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2)).card : ℝ) *
            ((2 : ℝ) ^ (2 * h) * ((q : ℝ)⁻¹) ^ (2 * h - 2)) := by simp
      _ ≤ (2 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
            (((r : ℝ) - 1) * (d_bl : ℝ)) ^ (2 * h - 2)) *
            ((2 : ℝ) ^ (2 * h) * ((q : ℝ)⁻¹) ^ (2 * h - 2)) :=
            mul_le_mul_of_nonneg_right hcard_f (by positivity)
      _ = A2 * ρ_A ^ (h - 2) := by
            dsimp only [A2, ρ_A]
            obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 2 := ⟨h - 2, by omega⟩
            have h1 : 2 * (k + 2) - 2 = 2 + 2 * k := by omega
            have h2 : 2 * (k + 2) = 4 + 2 * k := by omega
            have h3 : k + 2 - 2 = k := by omega
            rw [h1, h2, h3, pow_add, pow_add, pow_add]
            have hdivpow : ∀ j : ℕ,
                (((r : ℝ) - 1) * (d_bl : ℝ)) ^ j * ((q : ℝ)⁻¹) ^ j =
                  (((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ j := fun j => by
              rw [← mul_pow, div_eq_mul_inv]
            have htwopow : (2 : ℝ) ^ (2 * k) *
                ((((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ (2 * k)) =
                ((2 * ((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ 2) ^ k := by
              rw [← mul_pow, pow_mul]; ring_nf
            calc
              2 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
                  ((((r : ℝ) - 1) * (d_bl : ℝ)) ^ 2 *
                    (((r : ℝ) - 1) * (d_bl : ℝ)) ^ (2 * k)) *
                  ((2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * k) *
                    (((q : ℝ)⁻¹) ^ 2 * ((q : ℝ)⁻¹) ^ (2 * k)))
                  = 32 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
                    ((((r : ℝ) - 1) * (d_bl : ℝ)) ^ 2 * ((q : ℝ)⁻¹) ^ 2) *
                    ((2 : ℝ) ^ (2 * k) *
                      ((((r : ℝ) - 1) * (d_bl : ℝ)) ^ (2 * k) *
                        ((q : ℝ)⁻¹) ^ (2 * k))) := by ring
              _ = 32 * (r : ℝ) * ((r : ℝ) - 1) * (m₀ : ℝ) *
                    (((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ 2 *
                    ((2 * ((r : ℝ) - 1) * (d_bl : ℝ) / (q : ℝ)) ^ 2) ^ k := by
                    rw [hdivpow 2, hdivpow (2 * k), htwopow]
  calc
    _ ≤ ∑ h ∈ Finset.Icc 2 m, A2 * ρ_A ^ (h - 2) := Finset.sum_le_sum hinner
    _ = A2 * ∑ h ∈ Finset.Icc 2 m, ρ_A ^ (h - 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ A2 * 2 := mul_le_mul_of_nonneg_left (geom_sum_le hρA_nn hρA_le 2 m) (by
          dsimp only [A2]; positivity)
    _ ≤ 1 / 4 := by linarith

private lemma charge_mixed_le {n m r Q q D d_bl m₀ : ℕ}
    (H : UniformHypergraph (Fin n) (Fin m) r) (Φ₁ : Fin m → Option (Fin Q))
    (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) (hq_pos_nat : 1 ≤ q)
    (hdeg : H.MaxDegLe D) (hprop : IsProperPartialHyperEdgeColoring H Φ₁)
    (hcodeg : H.MaxCodegLe m₀)
    (hd_bl_at : ∀ v : Fin n, (blankEdgesAt H Φ₁ v).card ≤ d_bl)
    (hdbl_div_q : (d_bl : ℝ) / (q : ℝ) ≤ 1 / (8 * (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4) ^ 2))
    (hD_dbl_div_q2 : (D : ℝ) * (d_bl : ℝ) / (q : ℝ) ^ 2 ≤
      16 / (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4) ^ 2)
    (e₀ : HyperBlank H Φ₁) :
    ∑ h ∈ Finset.Icc 3 m, ∑ S ∈ (hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S),
      (2 : ℝ) ^ S.card *
        (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
          {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤ 1 / 4 := by
  classical
  let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
  have hbounds := r_pow_le_Cr hr hm₀
  have hCr_20000 : (20000 : ℝ) ≤ C_r := hbounds.1
  have hr2_le_Cr : ((r : ℝ) - 1) ^ 2 ≤ C_r := hbounds.2.2.1
  have hpoly : (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) ≤ (1 + (m₀ : ℝ)) ^ 2 * ((r : ℝ) + 1) ^ 8 :=
    hbounds.2.2.2.2.2
  have hCr_pos : 0 < C_r := by linarith
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  let ρ_B : ℝ := 2 * ((r : ℝ) - 1) ^ 2 * (d_bl : ℝ) / (q : ℝ)
  have hρB_nn : 0 ≤ ρ_B := by dsimp only [ρ_B]; positivity
  have hρB_le : ρ_B ≤ 1 / 2 := by
    have heq : ρ_B = 2 * ((r : ℝ) - 1) ^ 2 * ((d_bl : ℝ) / (q : ℝ)) := by dsimp only [ρ_B]; ring
    rw [heq]
    have h1 : 2 * ((r : ℝ) - 1) ^ 2 * ((d_bl : ℝ) / (q : ℝ)) ≤
        2 * ((r : ℝ) - 1) ^ 2 * (1 / (8 * C_r ^ 2)) :=
      mul_le_mul_of_nonneg_left hdbl_div_q (by positivity)
    refine h1.trans ?_
    rw [show 2 * ((r : ℝ) - 1) ^ 2 * (1 / (8 * C_r ^ 2)) =
        (2 * ((r : ℝ) - 1) ^ 2) / (8 * C_r ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let B3 : ℝ := 8 * (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) *
    ((D : ℝ) * (d_bl : ℝ) / (q : ℝ) ^ 2)
  have hB3_le : B3 ≤ 1 / 8 := by
    have hB3_1 : B3 ≤ 8 * (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) * (16 / C_r ^ 2) :=
      mul_le_mul_of_nonneg_left hD_dbl_div_q2 (by positivity)
    refine hB3_1.trans ?_
    have hCr2 : C_r ^ 2 = 128 ^ 2 * (1 + (m₀ : ℝ)) ^ 2 * ((r : ℝ) + 1) ^ 8 := by
      dsimp only [C_r]; ring
    rw [show 8 * (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) * (16 / C_r ^ 2) =
        (128 * ((r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ))) / C_r ^ 2 by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [hCr2]
    nlinarith
  have hinner : ∀ h ∈ Finset.Icc 3 m,
      ∑ S ∈ (hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S),
        (2 : ℝ) ^ S.card *
          (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
            {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤ B3 * ρ_B ^ (h - 3) := by
    intro h hh
    have hh3 : 3 ≤ h := (Finset.mem_Icc.1 hh).1
    have hterm : ∀ S ∈ (hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S),
        (2 : ℝ) ^ S.card *
          (prodDist (fun _ : HyperBlank H Φ₁ => unifFresh hq_pos_nat)).probOf
            {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂} ≤
          (2 : ℝ) ^ h * ((q : ℝ)⁻¹) ^ (h - 1) := by
      intro S hS
      have hch : S.card = h := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1
      have hprob := probOf_all_equal_le hq_pos_nat S (Finset.card_pos.1 (by omega))
      rw [hch] at hprob ⊢
      exact mul_le_mul_of_nonneg_left hprob (by positivity)
    have hcard_m : (((hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S)).card : ℝ) ≤
        (r : ℝ) * ((r : ℝ) - 1) ^ 3 * (m₀ : ℝ) * (D : ℝ) *
          (((r : ℝ) - 1) ^ 2 * (d_bl : ℝ)) ^ (h - 2) := by
      have hnat := card_hPoolMixed_at_le H Φ₁ hdeg hprop hcodeg hd_bl_at hh3 e₀
      have hcast : (((hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S)).card : ℝ) ≤
          ((r * (r - 1) ^ 3 * m₀ * D * ((r - 1) ^ 2 * d_bl) ^ (h - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        simpa using (Nat.cast_sub (show 1 ≤ r by omega) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
      simpa [hr1] using hcast
    calc
      _ ≤ ∑ _S ∈ (hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S),
            ((2 : ℝ) ^ h * ((q : ℝ)⁻¹) ^ (h - 1)) := Finset.sum_le_sum hterm
      _ = (((hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S)).card : ℝ) *
            ((2 : ℝ) ^ h * ((q : ℝ)⁻¹) ^ (h - 1)) := by simp
      _ ≤ ((r : ℝ) * ((r : ℝ) - 1) ^ 3 * (m₀ : ℝ) * (D : ℝ) *
            (((r : ℝ) - 1) ^ 2 * (d_bl : ℝ)) ^ (h - 2)) *
            ((2 : ℝ) ^ h * ((q : ℝ)⁻¹) ^ (h - 1)) :=
            mul_le_mul_of_nonneg_right hcard_m (by positivity)
      _ = B3 * ρ_B ^ (h - 3) := by
            dsimp only [B3, ρ_B]
            obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 3 := ⟨h - 3, by omega⟩
            have h1 : k + 3 - 2 = 1 + k := by omega
            have h2 : k + 3 - 1 = 2 + k := by omega
            have h3 : k + 3 - 3 = k := by omega
            have h4 : k + 3 = 3 + k := by omega
            rw [h1, h2, h3, h4, pow_add, pow_one, pow_add, pow_add]
            have hcomb : (2 : ℝ) ^ k *
                ((((r : ℝ) - 1) ^ 2 * (d_bl : ℝ)) ^ k * ((q : ℝ)⁻¹) ^ k) =
                (2 * ((r : ℝ) - 1) ^ 2 * (d_bl : ℝ) / (q : ℝ)) ^ k := by
              rw [← mul_pow, ← mul_pow, div_eq_mul_inv]; ring_nf
            calc
              (r : ℝ) * ((r : ℝ) - 1) ^ 3 * (m₀ : ℝ) * (D : ℝ) *
                  (((r : ℝ) - 1) ^ 2 * (d_bl : ℝ) *
                    (((r : ℝ) - 1) ^ 2 * (d_bl : ℝ)) ^ k) *
                  ((2 : ℝ) ^ 3 * (2 : ℝ) ^ k *
                    (((q : ℝ)⁻¹) ^ 2 * ((q : ℝ)⁻¹) ^ k))
                  = 8 * (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) *
                    ((D : ℝ) * (d_bl : ℝ) * ((q : ℝ)⁻¹) ^ 2) *
                    ((2 : ℝ) ^ k *
                      ((((r : ℝ) - 1) ^ 2 * (d_bl : ℝ)) ^ k *
                        ((q : ℝ)⁻¹) ^ k)) := by ring
              _ = 8 * (r : ℝ) * ((r : ℝ) - 1) ^ 5 * (m₀ : ℝ) *
                    ((D : ℝ) * (d_bl : ℝ) / (q : ℝ) ^ 2) *
                    (2 * ((r : ℝ) - 1) ^ 2 * (d_bl : ℝ) / (q : ℝ)) ^ k := by
                    rw [hcomb, inv_pow, ← div_eq_mul_inv]
  calc
    _ ≤ ∑ h ∈ Finset.Icc 3 m, B3 * ρ_B ^ (h - 3) := Finset.sum_le_sum hinner
    _ = B3 * ∑ h ∈ Finset.Icc 3 m, ρ_B ^ (h - 3) := (Finset.mul_sum _ _ _).symm
    _ ≤ B3 * 2 := mul_le_mul_of_nonneg_left (geom_sum_le hρB_nn hρB_le 3 m) (by
          dsimp only [B3]; positivity)
    _ ≤ 1 / 4 := by linarith

end Completion

/-- Reusable fresh-palette hypergraph completion (Sections 6.2 & 7.2): completes any proper
partial coloring `Φ₁` satisfying the `δ D` blank-degree and `K_sq δ D` mixed-square bounds using
`q = ⌈(E₀ / 64) * D⌉` disjoint fresh colors so that the completed coloring is proper and introduces
no new bichromatic Berge cycle of length `≥ 4`. -/
theorem fresh_complete_hypergraph {n m r m₀ Q D : ℕ} {E₀ : ℝ}
    (H : UniformHypergraph (Fin n) (Fin m) r) (Φ₁ : Fin m → Option (Fin Q))
    (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) (hD_pos_nat : 1 ≤ D)
    (hE₀_pos : 0 < E₀) (hE₀_le_half : E₀ ≤ 1 / 2)
    (hdeg : H.MaxDegLe D) (hcodeg : H.MaxCodegLe m₀)
    (hpropΦ : IsProperPartialHyperEdgeColoring H Φ₁)
    (hBlankDeg : ∀ v : Fin n,
      ((Finset.univ.filter (fun e : Fin m => v ∈ H.verts e ∧ Φ₁ e = none)).card : ℝ) ≤
        ((E₀ / (16 * (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4))) ^ 2) * (D : ℝ))
    (hMixedSq : ∀ e : Fin m, Φ₁ e = none →
      ((hyperMixedSquareOpposites H Φ₁ e).card : ℝ) ≤
        ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)) *
          ((E₀ / (16 * (128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4))) ^ 2) * (D : ℝ)) :
    let q : ℕ := Nat.ceil ((E₀ / 64) * (D : ℝ))
    ∃ c : Fin m → Fin (Q + q),
      (∀ e a, Φ₁ e = some a → c e = Fin.castAdd q a) ∧
      (∀ e, Φ₁ e = none → ∃ b : Fin q, c e = Fin.natAdd Q b) ∧
      IsProperHyperEdgeColoring H c ∧
      (∀ (k : ℕ), 4 ≤ k → ∀ (cyc : BergeCycle H k) (c₁ c₂ : Fin (Q + q)),
        (∀ i : Fin k, c (cyc.es i) = c₁ ∨ c (cyc.es i) = c₂) →
        ∃ a₁ a₂ : Fin Q, ∀ i : Fin k, Φ₁ (cyc.es i) = some a₁ ∨ Φ₁ (cyc.es i) = some a₂) := by
  classical
  let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
  let δ : ℝ := (E₀ / (16 * C_r)) ^ 2
  let q : ℕ := Nat.ceil ((E₀ / 64) * (D : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hCr_pos : 0 < C_r := by dsimp only [C_r]; positivity
  have hq_ge_real : (E₀ / 64) * (D : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_pos_nat : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  let d_bl : ℕ := Nat.floor (δ * (D : ℝ))
  have hd_bl_real : (d_bl : ℝ) ≤ δ * (D : ℝ) := Nat.floor_le (by positivity)
  have hd_bl_at : ∀ v : Fin n, (blankEdgesAt H Φ₁ v).card ≤ d_bl := fun v => by
    refine Nat.le_floor ?_
    rw [card_blankEdgesAt_eq H Φ₁ v]
    exact hBlankDeg v
  have hδD_div_q : δ * (D : ℝ) / (q : ℝ) ≤ 1 / (8 * C_r ^ 2) := by
    have h1 : δ * (D : ℝ) / (q : ℝ) ≤ δ * (D : ℝ) / ((E₀ / 64) * (D : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq_ge_real
    have h2 : δ * (D : ℝ) / ((E₀ / 64) * (D : ℝ)) = E₀ / (4 * C_r ^ 2) := by
      dsimp only [δ]
      field_simp [hD_pos.ne', hE₀_pos.ne', hCr_pos.ne']
      ring
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : E₀ / (4 * C_r ^ 2) ≤ (1 / 2) / (4 * C_r ^ 2) :=
      div_le_div_of_nonneg_right hE₀_le_half (by positivity)
    have hdiv_eq : (1 / 2 : ℝ) / (4 * C_r ^ 2) = 1 / (8 * C_r ^ 2) := by
      field_simp [hCr_pos.ne']; ring
    linarith
  have hdbl_div_q : (d_bl : ℝ) / (q : ℝ) ≤ 1 / (8 * C_r ^ 2) :=
    (div_le_div_of_nonneg_right hd_bl_real hq_pos.le).trans hδD_div_q
  have hD_dbl_div_q2 : (D : ℝ) * (d_bl : ℝ) / (q : ℝ) ^ 2 ≤ 16 / C_r ^ 2 := by
    have hq2 : ((E₀ / 64) * (D : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq_ge_real 2
    have h1 : (D : ℝ) * (d_bl : ℝ) / (q : ℝ) ^ 2 ≤
        (D : ℝ) * (δ * (D : ℝ)) / ((E₀ / 64) * (D : ℝ)) ^ 2 := by
      calc
        (D : ℝ) * (d_bl : ℝ) / (q : ℝ) ^ 2
            ≤ (D : ℝ) * (δ * (D : ℝ)) / (q : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_bl_real hD_pos.le) (by positivity)
        _ ≤ (D : ℝ) * (δ * (D : ℝ)) / ((E₀ / 64) * (D : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hq2
    have h2 : (D : ℝ) * (δ * (D : ℝ)) / ((E₀ / 64) * (D : ℝ)) ^ 2 = 16 / C_r ^ 2 := by
      dsimp only [δ]
      field_simp [hD_pos.ne', hE₀_pos.ne', hCr_pos.ne']
      ring
    rw [h2] at h1
    exact h1
  let Idx :=
    {S // S ∈ hPoolInc H Φ₁} ⊕
    {S // S ∈ hPoolSq H Φ₁} ⊕
    ((h : {h // h ∈ Finset.Icc 2 m}) × {P // P ∈ hPoolFresh H Φ₁ h.1}) ⊕
    ((h : {h // h ∈ Finset.Icc 3 m}) × {S // S ∈ hPoolMixed H Φ₁ h.1})
  let supp : Idx → Finset (HyperBlank H Φ₁)
    | Sum.inl S => S.1
    | Sum.inr (Sum.inl S) => S.1
    | Sum.inr (Sum.inr (Sum.inl ⟨_, P⟩)) => P.1.1 ∪ P.1.2
    | Sum.inr (Sum.inr (Sum.inr ⟨_, S⟩)) => S.1
  let B : Idx → Set (HyperBlank H Φ₁ → Fin q)
    | Sum.inl S => {z | ∀ e₁ ∈ S.1, ∀ e₂ ∈ S.1, z e₁ = z e₂}
    | Sum.inr (Sum.inl S) => {z | ∀ e₁ ∈ S.1, ∀ e₂ ∈ S.1, z e₁ = z e₂}
    | Sum.inr (Sum.inr (Sum.inl ⟨_, P⟩)) =>
        {z | (∀ e₁ ∈ P.1.1, ∀ e₂ ∈ P.1.1, z e₁ = z e₂) ∧
             (∀ e₁ ∈ P.1.2, ∀ e₂ ∈ P.1.2, z e₁ = z e₂)}
    | Sum.inr (Sum.inr (Sum.inr ⟨_, S⟩)) => {z | ∀ e₁ ∈ S.1, ∀ e₂ ∈ S.1, z e₁ = z e₂}
  have hdep : ∀ b : Idx, EventDependsOn (B b) (supp b) := by
    intro b z₁ z₂ hagree
    rcases b with S | S | ⟨_, P⟩ | ⟨_, S⟩
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      exact forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by
        rw [hagree e₁ he₁, hagree e₂ he₂]
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      exact forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by
        rw [hagree e₁ he₁, hagree e₂ he₂]
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      refine and_congr
        (forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by
          rw [hagree e₁ (Finset.mem_union_left _ he₁), hagree e₂ (Finset.mem_union_left _ he₂)])
        (forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by
          rw [hagree e₁ (Finset.mem_union_right _ he₁), hagree e₂ (Finset.mem_union_right _ he₂)])
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      exact forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => by
        rw [hagree e₁ he₁, hagree e₂ he₂]
  have hsupp_ne : ∀ b : Idx, (supp b).Nonempty := by
    intro b
    rcases b with ⟨S, hS⟩ | ⟨S, hS⟩ | ⟨⟨h, hh⟩, ⟨P, hP⟩⟩ | ⟨⟨h, hh⟩, ⟨S, hS⟩⟩
    · dsimp only [supp]
      exact Finset.card_pos.1 (by have := (Finset.mem_filter.1 hS).2.1; omega)
    · dsimp only [supp]
      exact Finset.card_pos.1 (by have := (Finset.mem_filter.1 hS).2.1; omega)
    · dsimp only [supp]
      have hh2 : 2 ≤ h := (Finset.mem_Icc.1 hh).1
      have hc1 : P.1.card = h := (Finset.mem_filter.1 hP).2.1
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < P.1.card)
      exact ⟨x, Finset.mem_union_left _ hx⟩
    · dsimp only [supp]
      have hh3 : 3 ≤ h := (Finset.mem_Icc.1 hh).1
      have hch : S.card = h := (Finset.mem_filter.1 hS).2.1
      exact Finset.card_pos.1 (by omega)
  let w : HyperBlank H Φ₁ → FinDist (Fin q) := fun _ => unifFresh hq_pos_nat
  have hcharge : ∀ e₀ : HyperBlank H Φ₁,
      ∑ b ∈ Finset.univ.filter (fun b : Idx => e₀ ∈ supp b),
        (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) ≤ 1 := by
    intro e₀
    have hsplit :
        ∑ b ∈ Finset.univ.filter (fun b : Idx => e₀ ∈ supp b),
          (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) =
          (∑ S ∈ (hPoolInc H Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂}) +
          (∑ S ∈ (hPoolSq H Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂}) +
          (∑ h ∈ Finset.Icc 2 m, ∑ P ∈ (hPoolFresh H Φ₁ h).filter (fun P => e₀ ∈ P.1 ∪ P.2),
            (2 : ℝ) ^ (P.1 ∪ P.2).card *
              (prodDist w).probOf {z | (∀ e₁ ∈ P.1, ∀ e₂ ∈ P.1, z e₁ = z e₂) ∧
                (∀ e₁ ∈ P.2, ∀ e₂ ∈ P.2, z e₁ = z e₂)}) +
          (∑ h ∈ Finset.Icc 3 m, ∑ S ∈ (hPoolMixed H Φ₁ h).filter (fun S => e₀ ∈ S),
            (2 : ℝ) ^ S.card *
              (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂}) := by
      rw [Finset.sum_filter]
      change ∑ b : Idx, (if e₀ ∈ supp b then (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) else 0) = _
      dsimp only [Idx]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [supp, B]
      rw [sum_subtype_ite_berge (hPoolInc H Φ₁) (fun S => e₀ ∈ S)
          (fun S => (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂}),
        sum_subtype_ite_berge (hPoolSq H Φ₁) (fun S => e₀ ∈ S)
          (fun S => (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂}),
        sum_sigma_ite_berge (Finset.Icc 2 m) (fun h => hPoolFresh H Φ₁ h) (fun P => e₀ ∈ P.1 ∪ P.2)
          (fun P => (2 : ℝ) ^ (P.1 ∪ P.2).card *
            (prodDist w).probOf {z | (∀ e₁ ∈ P.1, ∀ e₂ ∈ P.1, z e₁ = z e₂) ∧
              (∀ e₁ ∈ P.2, ∀ e₂ ∈ P.2, z e₁ = z e₂)}),
        sum_sigma_ite_berge (Finset.Icc 3 m) (fun h => hPoolMixed H Φ₁ h) (fun S => e₀ ∈ S)
          (fun S => (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, z e₁ = z e₂})]
      ring
    rw [hsplit]
    have hC1 := charge_inc_le H Φ₁ hr hm₀ hq_pos_nat hd_bl_at hdbl_div_q e₀
    have hC2 := charge_sq_le H Φ₁ hr hm₀ hq_pos_nat hMixedSq hδD_div_q e₀
    have hC3 := charge_fresh_le H Φ₁ hr hm₀ hq_pos_nat hcodeg hd_bl_at hdbl_div_q e₀
    have hC4 := charge_mixed_le H Φ₁ hr hm₀ hq_pos_nat hdeg hpropΦ hcodeg hd_bl_at hdbl_div_q
      hD_dbl_div_q2 e₀
    linarith
  obtain ⟨_, _, z, hz⟩ := variable_lll_completion w B supp hdep hsupp_ne hcharge
  obtain ⟨hprop, hno_new⟩ := fresh_complete_of_avoid_pools H Φ₁ hpropΦ z
    (fun S hS => hz (Sum.inl ⟨S, hS⟩))
    (fun S hS => hz (Sum.inr (Sum.inl ⟨S, hS⟩)))
    (fun h hh P hP => hz (Sum.inr (Sum.inr (Sum.inl ⟨⟨h, hh⟩, ⟨P, hP⟩⟩))))
    (fun h hh S hS => hz (Sum.inr (Sum.inr (Sum.inr ⟨⟨h, hh⟩, ⟨S, hS⟩⟩))))
  refine ⟨extendFresh H Φ₁ z, ?_, ?_, hprop, hno_new⟩
  · intro e a ha
    unfold extendFresh
    split
    · rename_i a' ha'
      rw [Option.some.inj (ha'.symm.trans ha)]
    · rename_i hnone
      exact absurd (hnone.symm.trans ha) (by simp)
  · intro e hnone
    refine ⟨z ⟨e, hnone⟩, ?_⟩
    unfold extendFresh
    split
    · rename_i a ha
      exact absurd (hnone.symm.trans ha) (by simp)
    · rfl

/-- **Theorem 4(b) (`thm:berge`(b))**: For fixed `r ≥ 2`, `m₀ ≥ 1`, and `E_surp > 0`,
all sufficiently large `D` yield a proper Berge-acyclic edge coloring with at most
`((r - 1) + E_surp) * D` colors for every `r`-uniform hypergraph of max degree `≤ D`
and pair codegree `≤ m₀`. -/
theorem theorem4b_berge_upper (erasure : ErasurePkg) : Theorem4bBergeUpperFinStmt := by
  intro r m₀ E_surp hr hm₀ hE
  let E₀ : ℝ := min E_surp (1 / 2)
  let α : ℝ := ((r : ℝ) - 1) + E₀ / 4
  have hE₀_pos : 0 < E₀ := lt_min hE (by norm_num)
  have hE₀_le_E : E₀ ≤ E_surp := min_le_left _ _
  have hE₀_le_half : E₀ ≤ 1 / 2 := min_le_right _ _
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  obtain ⟨D₁, hD₁_pos, hEr⟩ := erasure.bergeCommon r m₀ E_surp hr hm₀ hE
  refine ⟨max D₁ (Nat.ceil (4 / E₀)), ?_⟩
  intro D hD n m H hdeg hcodeg
  have hD₁ : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos_nat : 1 ≤ D := hD₁_pos.trans hD₁
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hD_4E : 4 / E₀ ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hD))
  let Q : ℕ := Nat.ceil (α * (D : ℝ))
  let q : ℕ := Nat.ceil ((E₀ / 64) * (D : ℝ))
  obtain ⟨Φ₁, hΦ₁, hBlankDeg, hMixedSq⟩ := hEr D hD₁ n m H hdeg hcodeg
  refine ⟨Q + q, ?_, ?_⟩
  · have hQ_lt : (Q : ℝ) < α * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by
      have : (0 : ℝ) ≤ α := by dsimp only [α]; linarith
      positivity)
    have hq_lt : (q : ℝ) < (E₀ / 64) * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2le : (2 : ℝ) ≤ (1 / 2) * E₀ * (D : ℝ) := by
      have := mul_le_mul_of_nonneg_left hD_4E hE₀_pos.le
      have hsimp : E₀ * (4 / E₀) = 4 := by field_simp [hE₀_pos.ne']
      rw [hsimp] at this
      linarith
    push_cast
    have hlin : (Q : ℝ) + (q : ℝ) ≤ (((r : ℝ) - 1) + E₀) * (D : ℝ) := by
      dsimp only [α] at hQ_lt
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith) hD_pos.le)
  · obtain ⟨c, _, _, hprop, hno_new⟩ :=
      fresh_complete_hypergraph H Φ₁ hr hm₀ hD_pos_nat hE₀_pos hE₀_le_half hdeg hcodeg hΦ₁.1
        hBlankDeg hMixedSq
    refine ⟨c, hprop, fun k hk cyc c₁ c₂ => ?_⟩
    by_contra hall
    push Not at hall
    have hbi : ∀ i : Fin k, c (cyc.es i) = c₁ ∨ c (cyc.es i) = c₂ := fun i => by
      by_cases h1 : c (cyc.es i) = c₁
      · exact Or.inl h1
      · exact Or.inr (hall i h1)
    obtain ⟨a₁, a₂, hold⟩ := hno_new k hk cyc c₁ c₂ hbi
    obtain ⟨i, hi1, hi2⟩ := hΦ₁.2 k hk cyc a₁ a₂
    exact (hold i).elim hi1 hi2

end CFJM.ColoringApps
