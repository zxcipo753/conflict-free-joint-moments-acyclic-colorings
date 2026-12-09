import CFJM.Contracts

/-!
# Theorem 5(b): Partial Latin Arrays / Squares Specialization

Derives `Theorem5bPartialLatinArrayStmt` from `CFJM.Contracts.ErasurePkg.partialList` by
lifting Theorem 5(b) via `CFJM.SpecGate.lift_theorem5b_partial` and specializing to the
complete bipartite graph `K_{D, D}` viewed as a `2`-uniform linear hypergraph.
-/

namespace CFJM.ColoringApps

open scoped BigOperators
open CFJM.SpecGate
open CFJM.Contracts

universe w

private def bipartiteKDD (D : ℕ) :
    UniformHypergraph (Fin D ⊕ Fin D) (Fin D × Fin D) 2 where
  verts p := {Sum.inl p.1, Sum.inr p.2}
  unif p := Finset.card_pair (by simp)

private lemma bipartiteKDD_maxDegLe (D : ℕ) : (bipartiteKDD D).MaxDegLe D := by
  intro x
  cases x with
  | inl r =>
    have hset :
        (Finset.univ.filter (fun e : Fin D × Fin D => Sum.inl r ∈ (bipartiteKDD D).verts e)) =
          Finset.univ.image (fun c : Fin D => (r, c)) := by
      ext ⟨r', c'⟩
      simp [bipartiteKDD, eq_comm]
    unfold UniformHypergraph.deg
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    simp
  | inr c =>
    have hset :
        (Finset.univ.filter (fun e : Fin D × Fin D => Sum.inr c ∈ (bipartiteKDD D).verts e)) =
          Finset.univ.image (fun r : Fin D => (r, c)) := by
      ext ⟨r', c'⟩
      simp [bipartiteKDD, eq_comm]
    unfold UniformHypergraph.deg
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp

private lemma bipartiteKDD_isLinear (D : ℕ) : (bipartiteKDD D).MaxCodegLe 1 := by
  intro x y hxy
  unfold UniformHypergraph.pairCodeg
  cases x with
  | inl r₁ =>
    cases y with
    | inl r₂ =>
      have hne : r₁ ≠ r₂ := fun h => hxy (congrArg Sum.inl h)
      have hfilt :
          (Finset.univ.filter (fun e : Fin D × Fin D =>
            Sum.inl r₁ ∈ (bipartiteKDD D).verts e ∧ Sum.inl r₂ ∈ (bipartiteKDD D).verts e)) = ∅ := by
        ext ⟨r, c⟩
        simp only [bipartiteKDD, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hne (h1.trans h2.symm)
      rw [hfilt]; simp
    | inr c₂ =>
      have hfilt :
          (Finset.univ.filter (fun e : Fin D × Fin D =>
            Sum.inl r₁ ∈ (bipartiteKDD D).verts e ∧ Sum.inr c₂ ∈ (bipartiteKDD D).verts e)) =
            {(r₁, c₂)} := by
        ext ⟨r, c⟩
        simp only [bipartiteKDD, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or, Prod.mk.injEq]
        tauto
      rw [hfilt]; simp
  | inr c₁ =>
    cases y with
    | inl r₂ =>
      have hfilt :
          (Finset.univ.filter (fun e : Fin D × Fin D =>
            Sum.inr c₁ ∈ (bipartiteKDD D).verts e ∧ Sum.inl r₂ ∈ (bipartiteKDD D).verts e)) =
            {(r₂, c₁)} := by
        ext ⟨r, c⟩
        simp only [bipartiteKDD, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, or_false, false_or, Prod.mk.injEq]
        tauto
      rw [hfilt]; simp
    | inr c₂ =>
      have hne : c₁ ≠ c₂ := fun h => hxy (congrArg Sum.inr h)
      have hfilt :
          (Finset.univ.filter (fun e : Fin D × Fin D =>
            Sum.inr c₁ ∈ (bipartiteKDD D).verts e ∧ Sum.inr c₂ ∈ (bipartiteKDD D).verts e)) = ∅ := by
        ext ⟨r, c⟩
        simp only [bipartiteKDD, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hne (h1.trans h2.symm)
      rw [hfilt]; simp

private def arrayAltCycleToBerge {D m : ℕ} {Col : Type w}
    {φ : Fin D × Fin D → Option Col} (cyc : ArrayAltCycle D φ m) :
    BergeCycle (bipartiteKDD D) (2 * m) where
  hk := by have := cyc.hm; omega
  vs i :=
    if h : i.1 % 2 = 0 then
      Sum.inr (cyc.cols ⟨i.1 / 2, by omega⟩)
    else
      Sum.inl (cyc.rows ⟨i.1 / 2, by omega⟩)
  es i :=
    if h : i.1 % 2 = 0 then
      (cyc.rows ⟨i.1 / 2, by omega⟩, cyc.cols ⟨i.1 / 2, by omega⟩)
    else
      (cyc.rows ⟨i.1 / 2, by omega⟩,
        cyc.cols ⟨(i.1 / 2 + 1) % m, Nat.mod_lt _ (by have := cyc.hm; omega)⟩)
  vs_inj := by
    intro i j hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> simp [hi, hj] at hij
    · have hcol := cyc.cols_inj hij
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hcol
      exact Fin.ext (by omega)
    · have hrow := cyc.rows_inj hij
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hrow
      exact Fin.ext (by omega)
  es_inj := by
    intro i j hij
    dsimp only at hij
    have hm := cyc.hm
    split_ifs at hij with hi hj hj
    · have hrow := cyc.rows_inj (Prod.mk.inj hij).1
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hrow
      exact Fin.ext (by omega)
    · exfalso
      have hrow := cyc.rows_inj (Prod.mk.inj hij).1
      have hcol := cyc.cols_inj (Prod.mk.inj hij).2
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hrow
      have hmod : i.1 / 2 = (j.1 / 2 + 1) % m := congrArg Fin.val hcol
      have hlt : j.1 / 2 < m := by omega
      by_cases hlast : j.1 / 2 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
      · have hjeq : j.1 / 2 + 1 = m := by omega
        rw [hjeq, Nat.mod_self] at hmod; omega
    · exfalso
      have hrow := cyc.rows_inj (Prod.mk.inj hij).1
      have hcol := cyc.cols_inj (Prod.mk.inj hij).2
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hrow
      have hmod : (i.1 / 2 + 1) % m = j.1 / 2 := congrArg Fin.val hcol
      have hlt : i.1 / 2 < m := by omega
      by_cases hlast : i.1 / 2 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
      · have hieq : i.1 / 2 + 1 = m := by omega
        rw [hieq, Nat.mod_self] at hmod; omega
    · have hrow := cyc.rows_inj (Prod.mk.inj hij).1
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hrow
      exact Fin.ext (by omega)
  inc_left := by
    intro i
    by_cases hi : i.1 % 2 = 0 <;> simp [hi, bipartiteKDD]
  inc_right := by
    intro i
    have hm := cyc.hm
    by_cases hi : i.1 % 2 = 0
    · have hlt : i.1 + 1 < 2 * m := by omega
      have hmod1 : (i.1 + 1) % (2 * m) = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have hodd : ¬ ((i.1 + 1) % 2 = 0) := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      simp [hi, hmod1, hodd, bipartiteKDD, hdiv]
    · have heven : (i.1 + 1) % (2 * m) % 2 = 0 := by
        by_cases hlast : i.1 + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have heq : i.1 + 1 = 2 * m := by omega
          rw [heq, Nat.mod_self]
      have hdiv : (i.1 + 1) % (2 * m) / 2 = (i.1 / 2 + 1) % m := by
        by_cases hlast : i.1 + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlast]
          have hltm : i.1 / 2 + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hltm]; omega
        · have heq : i.1 + 1 = 2 * m := by omega
          rw [heq, Nat.mod_self]
          have hmeq : i.1 / 2 + 1 = m := by omega
          rw [hmeq, Nat.mod_self]
      simp [hi, heven, bipartiteKDD, hdiv]

/-- **Theorem 5(b) Partial Latin Array / Square Specialization**. -/
theorem theorem5b_partial_latin (erasure : ErasurePkg) :
    Theorem5bPartialLatinArrayStmt.{w} := by
  intro ε hε
  obtain ⟨D₀, hD₀⟩ := lift_theorem5b_partial.{0, 0, w} erasure.partialList 2 1 ε
    (by decide) (by decide) hε
  refine ⟨D₀, fun D hD {Col} _ L hL => ?_⟩
  have hL' : ∀ e : Fin D × Fin D, (2 - 1) * D ≤ (L e).card := by
    intro e; simpa using hL e
  obtain ⟨φ, hφL, hφac, _, hφbl⟩ :=
    hD₀ D hD (bipartiteKDD D) L (bipartiteKDD_maxDegLe D) (bipartiteKDD_isLinear D) hL'
  refine ⟨φ, hφL, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c₁ c₂ a h1 h2
    by_contra hne
    have he_ne : (r, c₁) ≠ (r, c₂) := fun h => hne (Prod.mk.inj h).2
    apply hφac.1 (r, c₁) (r, c₂) he_ne _ a h1 h2
    rw [Finset.not_disjoint_iff]
    exact ⟨Sum.inl r, by simp [bipartiteKDD], by simp [bipartiteKDD]⟩
  · intro r₁ r₂ c a h1 h2
    by_contra hne
    have he_ne : (r₁, c) ≠ (r₂, c) := fun h => hne (Prod.mk.inj h).1
    apply hφac.1 (r₁, c) (r₂, c) he_ne _ a h1 h2
    rw [Finset.not_disjoint_iff]
    exact ⟨Sum.inr c, by simp [bipartiteKDD], by simp [bipartiteKDD]⟩
  · intro r
    have hbl := hφbl (Sum.inl r)
    have hcard_bl :
        (Finset.univ.filter (fun c : Fin D => φ (r, c) = none)).card =
        (Finset.univ.filter (fun e : Fin D × Fin D =>
          Sum.inl r ∈ (bipartiteKDD D).verts e ∧ φ e = none)).card := by
      refine Finset.card_bij (fun c _ => (r, c)) ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [bipartiteKDD],
          (Finset.mem_filter.1 hc).2⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).2
      · intro ⟨r', c'⟩ he
        rcases (Finset.mem_filter.1 he).2 with ⟨hr', hnone⟩
        have hreq : r' = r := by simpa [bipartiteKDD, eq_comm] using hr'
        subst hreq
        exact ⟨c', Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩, rfl⟩
    have hpart :
        (Finset.univ.filter (fun c : Fin D => (φ (r, c)).isSome)).card +
        (Finset.univ.filter (fun c : Fin D => φ (r, c) = none)).card = D := by
      have hcompl :
          Finset.univ.filter (fun c : Fin D => φ (r, c) = none) =
          Finset.univ.filter (fun c : Fin D => ¬ (φ (r, c)).isSome) := by
        ext c; simp [Option.isSome_iff_ne_none]
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hbl_r : ((Finset.univ.filter (fun c : Fin D => φ (r, c) = none)).card : ℝ) ≤ ε * (D : ℝ) := by
      rw [hcard_bl]; exact hbl
    have hpart_r :
        ((Finset.univ.filter (fun c : Fin D => (φ (r, c)).isSome)).card : ℝ) +
        ((Finset.univ.filter (fun c : Fin D => φ (r, c) = none)).card : ℝ) = (D : ℝ) := by
      exact_mod_cast hpart
    linarith
  · intro c
    have hbl := hφbl (Sum.inr c)
    have hcard_bl :
        (Finset.univ.filter (fun r : Fin D => φ (r, c) = none)).card =
        (Finset.univ.filter (fun e : Fin D × Fin D =>
          Sum.inr c ∈ (bipartiteKDD D).verts e ∧ φ e = none)).card := by
      refine Finset.card_bij (fun r _ => (r, c)) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [bipartiteKDD],
          (Finset.mem_filter.1 hr).2⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · intro ⟨r', c'⟩ he
        rcases (Finset.mem_filter.1 he).2 with ⟨hc', hnone⟩
        have hceq : c' = c := by simpa [bipartiteKDD, eq_comm] using hc'
        subst hceq
        exact ⟨r', Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩, rfl⟩
    have hpart :
        (Finset.univ.filter (fun r : Fin D => (φ (r, c)).isSome)).card +
        (Finset.univ.filter (fun r : Fin D => φ (r, c) = none)).card = D := by
      have hcompl :
          Finset.univ.filter (fun r : Fin D => φ (r, c) = none) =
          Finset.univ.filter (fun r : Fin D => ¬ (φ (r, c)).isSome) := by
        ext r; simp [Option.isSome_iff_ne_none]
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hbl_c : ((Finset.univ.filter (fun r : Fin D => φ (r, c) = none)).card : ℝ) ≤ ε * (D : ℝ) := by
      rw [hcard_bl]; exact hbl
    have hpart_c :
        ((Finset.univ.filter (fun r : Fin D => (φ (r, c)).isSome)).card : ℝ) +
        ((Finset.univ.filter (fun r : Fin D => φ (r, c) = none)).card : ℝ) = (D : ℝ) := by
      exact_mod_cast hpart
    linarith
  · intro m
    refine ⟨fun cyc => ?_⟩
    have h2m : 4 ≤ 2 * m := by have := cyc.hm; omega
    obtain ⟨i, hi_a, hi_b⟩ := hφac.2 (2 * m) h2m (arrayAltCycleToBerge cyc) cyc.a cyc.b
    dsimp [arrayAltCycleToBerge] at hi_a hi_b
    split_ifs at hi_a hi_b with hi
    · exact hi_a (cyc.even_cell ⟨i.1 / 2, by omega⟩)
    · exact hi_b (cyc.odd_cell ⟨i.1 / 2, by omega⟩)

end CFJM.ColoringApps
