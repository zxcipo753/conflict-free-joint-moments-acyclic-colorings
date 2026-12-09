import CFJM.Contracts
import CFJM.ColoringApps.ListTrace
import CFJM.ColoringApps.CycleCanon
import CFJM.ColoringApps.TotalCycleElim
import CFJM.ColoringApps.BergeUpper

/-!
# Theorem 3 (`thm:total`): Asymptotic Acyclic Total Coloring

Combines:
1. Greedy `(D + 1)`-vertex coloring (`exists_greedy_vertex_coloring`) embedded into `Fin Q`.
2. Post-erasure partial edge coloring `Φ₁` from `ErasurePkg.totalColoring`.
3. Disjoint uniform fresh-palette completion (`q = ⌈(E₀ / 64) * D⌉`) via the 2-uniform linear
   hypergraph reduction to `fresh_complete_hypergraph`, yielding a proper total coloring `(cv₁, ψ₁)`
   with no bichromatic or rigid (3-total-color) simple cycle of length `≤ logCutoff D`.
4. Long-cycle elimination (`eliminate_long_total_cycles_logCutoff`) with `K = ⌈(E₀ / 16) * D⌉`
   fresh edge colors to obtain a full acyclic total coloring using at most `(1 + E) * D` colors.
-/

namespace CFJM.ColoringApps

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section GreedyVertexColoring

/-- Any simple graph on `Fin n` with `G.maxDegree ≤ D` and `D + 1 ≤ Q` has a proper
vertex coloring `φ : Fin n → Fin Q`. -/
private lemma exists_greedy_vertex_coloring {n D Q : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ D) (hQ : D + 1 ≤ Q) :
    ∃ φ : Fin n → Fin Q, ∀ u v : Fin n, G.Adj u v → φ u ≠ φ v := by
  have hprefix : ∀ k : ℕ, k ≤ n →
      ∃ φ : {v : Fin n // v.1 < k} → Fin Q,
        ∀ u v : {v : Fin n // v.1 < k}, G.Adj u.1 v.1 → φ u ≠ φ v := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨fun v => False.elim (Nat.not_lt_zero v.1 v.2),
          fun u _ _ => False.elim (Nat.not_lt_zero u.1 u.2)⟩
    | succ k ih =>
        intro hk
        obtain ⟨φ, hφ⟩ := ih (by omega)
        let v₀ : Fin n := ⟨k, hk⟩
        let nbrs : Finset {v : Fin n // v.1 < k} :=
          Finset.univ.filter fun u => G.Adj v₀ u.1
        let forb : Finset (Fin Q) := nbrs.image φ
        have hnbrs_le : nbrs.card ≤ (G.neighborFinset v₀).card := by
          refine Finset.card_le_card_of_injOn (fun u => u.1) ?_ ?_
          · intro u hu
            exact (G.mem_neighborFinset v₀ u.1).2 (Finset.mem_filter.1 hu).2
          · intro u₁ _ u₂ _ heq
            exact Subtype.ext heq
        have hforb_lt : forb.card < Q := by
          have h1 : forb.card ≤ nbrs.card := Finset.card_image_le
          have h2 : (G.neighborFinset v₀).card = G.degree v₀ :=
            G.card_neighborFinset_eq_degree v₀
          have h3 : G.degree v₀ ≤ D := (G.degree_le_maxDegree v₀).trans hdeg
          omega
        have hex_col : ∃ c : Fin Q, c ∉ forb := by
          by_contra hno
          push Not at hno
          have hsub : (Finset.univ : Finset (Fin Q)) ⊆ forb := fun c _ => hno c
          have hcard := Finset.card_le_card hsub
          simp only [Finset.card_univ, Fintype.card_fin] at hcard
          omega
        obtain ⟨c₀, hc₀⟩ := hex_col
        let φ' : {v : Fin n // v.1 < k + 1} → Fin Q := fun v =>
          if hv : v.1 < k then φ ⟨v.1, hv⟩ else c₀
        refine ⟨φ', fun u v huv => ?_⟩
        by_cases hu : u.1 < k <;> by_cases hv : v.1 < k
        · simp only [φ', hu, hv, ↓reduceDIte]
          exact hφ ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
        · simp only [φ', hu, hv, ↓reduceDIte]
          have hv_eq : v.1 = v₀ := Fin.ext (by have := v.2; dsimp only [v₀]; omega)
          have hmem_nbr : (⟨u.1, hu⟩ : {x : Fin n // x.1 < k}) ∈ nbrs :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_eq ▸ huv.symm⟩
          have hmem_forb : φ ⟨u.1, hu⟩ ∈ forb := Finset.mem_image_of_mem φ hmem_nbr
          exact fun heq => hc₀ (heq ▸ hmem_forb)
        · simp only [φ', hu, hv, ↓reduceDIte]
          have hu_eq : u.1 = v₀ := Fin.ext (by have := u.2; dsimp only [v₀]; omega)
          have hmem_nbr : (⟨v.1, hv⟩ : {x : Fin n // x.1 < k}) ∈ nbrs :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hu_eq ▸ huv⟩
          have hmem_forb : φ ⟨v.1, hv⟩ ∈ forb := Finset.mem_image_of_mem φ hmem_nbr
          exact fun heq => hc₀ (heq.symm ▸ hmem_forb)
        · exfalso
          have heq : u.1 = v.1 := Fin.ext (by have := u.2; have := v.2; omega)
          exact huv.ne heq
  obtain ⟨φ, hφ⟩ := hprefix n le_rfl
  exact ⟨fun v => φ ⟨v, v.isLt⟩, fun u v huv => hφ ⟨u, u.isLt⟩ ⟨v, v.isLt⟩ huv⟩

end GreedyVertexColoring

section GraphToHyper

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma sym2_eq_of_mem_mem_ne {α : Type*} {s : Sym2 α} {u v : α}
    (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) : s = s(u, v) := by
  induction s using Sym2.ind with
  | _ a b =>
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne

/-- The 2-element vertex finset of an edge `e : G.edgeSet`. -/
private noncomputable def edgeVerts (e : G.edgeSet) : Finset (Fin n) :=
  {(edgeEnds G e).1, (edgeEnds G e).2}

omit [DecidableRel G.Adj] in
private lemma mem_edgeVerts_iff (e : G.edgeSet) (v : Fin n) :
    v ∈ edgeVerts G e ↔ v ∈ (e : Sym2 (Fin n)) := by
  rw [edgeEnds_eq G e]
  simp [edgeVerts]

omit [DecidableRel G.Adj] in
private lemma card_edgeVerts (e : G.edgeSet) : (edgeVerts G e).card = 2 :=
  Finset.card_pair (edgeEnds_lt G e).ne

/-- View a simple graph `G` as a 2-uniform linear hypergraph via an edge indexing `eEquiv`. -/
private noncomputable def graphToHyper {m : ℕ} (eEquiv : G.edgeSet ≃ Fin m) :
    UniformHypergraph (Fin n) (Fin m) 2 where
  verts i := edgeVerts G (eEquiv.symm i)
  unif i := card_edgeVerts G (eEquiv.symm i)

private lemma graphToHyper_maxDegLe {m D : ℕ} (eEquiv : G.edgeSet ≃ Fin m)
    (hdeg : G.maxDegree ≤ D) : (graphToHyper G eEquiv).MaxDegLe D := by
  intro v
  unfold UniformHypergraph.deg
  let other : Fin m → Fin n := fun i =>
    let p := edgeEnds G (eEquiv.symm i)
    if p.1 = v then p.2 else p.1
  have hcard : (Finset.univ.filter (fun i : Fin m => v ∈ (graphToHyper G eEquiv).verts i)).card ≤
      (G.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn other ?_ ?_
    · intro i hi
      have hv : v ∈ (eEquiv.symm i : Sym2 (Fin n)) :=
        (mem_edgeVerts_iff G (eEquiv.symm i) v).1 (Finset.mem_filter.1 hi).2
      rw [edgeEnds_eq G (eEquiv.symm i), Sym2.mem_iff] at hv
      have hadj : G.Adj (edgeEnds G (eEquiv.symm i)).1 (edgeEnds G (eEquiv.symm i)).2 :=
        edgeEnds_adj G (eEquiv.symm i)
      refine (G.mem_neighborFinset v _).2 ?_
      dsimp only [other]
      split_ifs with h1
      · exact h1 ▸ hadj
      · have h2 : v = (edgeEnds G (eEquiv.symm i)).2 :=
          hv.resolve_left (fun h => h1 h.symm)
        exact h2 ▸ hadj.symm
    · intro i₁ hi₁ i₂ hi₂ heq
      have hsym : ∀ i, v ∈ (graphToHyper G eEquiv).verts i →
          (eEquiv.symm i : Sym2 (Fin n)) = s(v, other i) := by
        intro i hi
        have hv : v ∈ (eEquiv.symm i : Sym2 (Fin n)) :=
          (mem_edgeVerts_iff G (eEquiv.symm i) v).1 hi
        rw [edgeEnds_eq G (eEquiv.symm i)] at hv ⊢
        simp only [Sym2.mem_iff] at hv
        dsimp only [other]
        split_ifs with h1
        · rw [h1]
        · have h2 : v = (edgeEnds G (eEquiv.symm i)).2 :=
            hv.resolve_left (fun h => h1 h.symm)
          rw [h2, Sym2.eq_swap]
      have hs1 := hsym i₁ (Finset.mem_filter.1 hi₁).2
      have hs2 := hsym i₂ (Finset.mem_filter.1 hi₂).2
      have hval : (eEquiv.symm i₁ : Sym2 (Fin n)) = (eEquiv.symm i₂ : Sym2 (Fin n)) := by
        rw [hs1, hs2, heq]
      exact eEquiv.symm.injective (Subtype.ext hval)
  rw [G.card_neighborFinset_eq_degree v] at hcard
  exact hcard.trans ((G.degree_le_maxDegree v).trans hdeg)

omit [DecidableRel G.Adj] in
private lemma graphToHyper_maxCodegLe {m : ℕ} (eEquiv : G.edgeSet ≃ Fin m) :
    (graphToHyper G eEquiv).MaxCodegLe 1 := by
  intro u v huv
  unfold UniformHypergraph.pairCodeg
  refine Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ => ?_
  rcases (Finset.mem_filter.1 hi₁).2 with ⟨hu₁, hv₁⟩
  rcases (Finset.mem_filter.1 hi₂).2 with ⟨hu₂, hv₂⟩
  have hs₁ : (eEquiv.symm i₁ : Sym2 (Fin n)) = s(u, v) :=
    sym2_eq_of_mem_mem_ne ((mem_edgeVerts_iff G _ u).1 hu₁)
      ((mem_edgeVerts_iff G _ v).1 hv₁) huv
  have hs₂ : (eEquiv.symm i₂ : Sym2 (Fin n)) = s(u, v) :=
    sym2_eq_of_mem_mem_ne ((mem_edgeVerts_iff G _ u).1 hu₂)
      ((mem_edgeVerts_iff G _ v).1 hv₂) huv
  exact eEquiv.symm.injective (Subtype.ext (hs₁.trans hs₂.symm))

private lemma graphToHyper_blankDeg_eq {m Q : ℕ} (eEquiv : G.edgeSet ≃ Fin m)
    (Φ₁ : G.edgeSet → Option (Fin Q)) (v : Fin n) :
    (Finset.univ.filter fun i : Fin m =>
      v ∈ (graphToHyper G eEquiv).verts i ∧ Φ₁ (eEquiv.symm i) = none).card =
      graphBlankDeg G Φ₁ v := by
  classical
  unfold graphBlankDeg
  refine Finset.card_bij (fun i _ => eEquiv.symm i) ?_ ?_ ?_
  · intro i hi
    rcases (Finset.mem_filter.1 hi).2 with ⟨hv, hbl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_edgeVerts_iff G _ v).1 hv, hbl⟩
  · intro i₁ _ i₂ _ heq
    exact eEquiv.symm.injective heq
  · intro e he
    rcases (Finset.mem_filter.1 he).2 with ⟨hv, hbl⟩
    refine ⟨eEquiv e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, eEquiv.symm_apply_apply e⟩
    · simpa [graphToHyper, mem_edgeVerts_iff] using hv
    · simpa using hbl

private lemma graphToHyper_mixedSq_card_le {m Q : ℕ} (eEquiv : G.edgeSet ≃ Fin m)
    (Φ₁ : G.edgeSet → Option (Fin Q)) (hprop : IsProperPartialGraphColoring G Φ₁)
    (i : Fin m) :
    (hyperMixedSquareOpposites (graphToHyper G eEquiv) (fun j => Φ₁ (eEquiv.symm j)) i).card ≤
      (graphMixedSquareColors G Φ₁ (eEquiv.symm i)).card := by
  classical
  let H := graphToHyper G eEquiv
  let Φ_H : Fin m → Option (Fin Q) := fun j => Φ₁ (eEquiv.symm j)
  let e : G.edgeSet := eEquiv.symm i
  have hex_color : ∀ j ∈ hyperMixedSquareOpposites H Φ_H i,
      ∃ a : Fin Q, a ∈ graphMixedSquareColors G Φ₁ e ∧
        ∃ x y : Fin n,
          oldStep G Φ₁ (edgeEnds G e).1 a = some x ∧
          oldStep G Φ₁ (edgeEnds G e).2 a = some y ∧
          (eEquiv.symm j : Sym2 (Fin n)) = s(x, y) := by
    intro j hj
    rcases (Finset.mem_filter.1 hj).2 with
      ⟨_, hbl_j, a, arm₁, arm₂, v₁, v₂, w₁, w₂,
       _, _, _, _, _, harm₁_col, harm₂_col,
       hv₁e, hv₂e, hv₁₂, hw₁f, hw₂f, hw₁₂,
       hv₁w₁, hv₁w₂, hv₂w₁, hv₂w₂,
       hv₁a₁, hw₁a₁, hv₂a₂, hw₂a₂⟩
    have he_val : (e : Sym2 (Fin n)) = s(v₁, v₂) :=
      sym2_eq_of_mem_mem_ne ((mem_edgeVerts_iff G e v₁).1 hv₁e)
        ((mem_edgeVerts_iff G e v₂).1 hv₂e) hv₁₂
    have harm₁_val : (eEquiv.symm arm₁ : Sym2 (Fin n)) = s(v₁, w₁) :=
      sym2_eq_of_mem_mem_ne ((mem_edgeVerts_iff G _ v₁).1 hv₁a₁)
        ((mem_edgeVerts_iff G _ w₁).1 hw₁a₁) hv₁w₁
    have harm₂_val : (eEquiv.symm arm₂ : Sym2 (Fin n)) = s(v₂, w₂) :=
      sym2_eq_of_mem_mem_ne ((mem_edgeVerts_iff G _ v₂).1 hv₂a₂)
        ((mem_edgeVerts_iff G _ w₂).1 hw₂a₂) hv₂w₂
    have hf_val : (eEquiv.symm j : Sym2 (Fin n)) = s(w₁, w₂) :=
      sym2_eq_of_mem_mem_ne ((mem_edgeVerts_iff G _ w₁).1 hw₁f)
        ((mem_edgeVerts_iff G _ w₂).1 hw₂f) hw₁₂
    have huv : G.Adj v₁ v₂ := by have := e.2; rw [he_val] at this; exact G.mem_edgeSet.1 this
    have hux : G.Adj v₁ w₁ := by
      have := (eEquiv.symm arm₁).2; rw [harm₁_val] at this; exact G.mem_edgeSet.1 this
    have hvy : G.Adj v₂ w₂ := by
      have := (eEquiv.symm arm₂).2; rw [harm₂_val] at this; exact G.mem_edgeSet.1 this
    have hxy : G.Adj w₁ w₂ := by
      have := (eEquiv.symm j).2; rw [hf_val] at this; exact G.mem_edgeSet.1 this
    have hcol₁ : Φ₁ ⟨s(v₁, w₁), hux⟩ = some a := by
      have hsub : (⟨s(v₁, w₁), hux⟩ : G.edgeSet) = eEquiv.symm arm₁ := Subtype.ext harm₁_val.symm
      rw [hsub]; exact harm₁_col
    have hcol₂ : Φ₁ ⟨s(v₂, w₂), hvy⟩ = some a := by
      have hsub : (⟨s(v₂, w₂), hvy⟩ : G.edgeSet) = eEquiv.symm arm₂ := Subtype.ext harm₂_val.symm
      rw [hsub]; exact harm₂_col
    have hcolf : Φ₁ ⟨s(w₁, w₂), hxy⟩ = none := by
      have hsub : (⟨s(w₁, w₂), hxy⟩ : G.edgeSet) = eEquiv.symm j := Subtype.ext hf_val.symm
      rw [hsub]; exact hbl_j
    have ha_mem : a ∈ graphMixedSquareColors G Φ₁ e := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, v₁, v₂, w₁, w₂, huv, hux, hvy, hxy,
        he_val, hv₂w₁.symm, hv₁w₂.symm, hw₁₂, hcol₁, hcol₂, hcolf⟩
    have hstep₁ : oldStep G Φ₁ v₁ a = some w₁ :=
      oldStep_eq_some_of_proper G Φ₁ hprop hux (by simpa [mkEdge] using hcol₁)
    have hstep₂ : oldStep G Φ₁ v₂ a = some w₂ :=
      oldStep_eq_some_of_proper G Φ₁ hprop hvy (by simpa [mkEdge] using hcol₂)
    have hends : s((edgeEnds G e).1, (edgeEnds G e).2) = s(v₁, v₂) :=
      (edgeEnds_eq G e).symm.trans he_val
    refine ⟨a, ha_mem, ?_⟩
    rcases Sym2.eq_iff.1 hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨w₁, w₂, h1 ▸ hstep₁, h2 ▸ hstep₂, hf_val⟩
    · exact ⟨w₂, w₁, h1 ▸ hstep₂, h2 ▸ hstep₁, hf_val.trans Sym2.eq_swap⟩
  have hcard : (hyperMixedSquareOpposites H Φ_H i).attach.card ≤
      (graphMixedSquareColors G Φ₁ e).card := by
    refine Finset.card_le_card_of_injOn
      (fun j : {x // x ∈ hyperMixedSquareOpposites H Φ_H i} => (hex_color j.1 j.2).choose)
      (fun j _ => (hex_color j.1 j.2).choose_spec.1) ?_
    intro j₁ _ j₂ _ heq_a
    dsimp only at heq_a
    obtain ⟨_, x₁, y₁, hx₁, hy₁, hf₁⟩ := (hex_color j₁.1 j₁.2).choose_spec
    obtain ⟨_, x₂, y₂, hx₂, hy₂, hf₂⟩ := (hex_color j₂.1 j₂.2).choose_spec
    rw [heq_a] at hx₁ hy₁
    have hx : x₁ = x₂ := Option.some.inj (hx₁.symm.trans hx₂)
    have hy : y₁ = y₂ := Option.some.inj (hy₁.symm.trans hy₂)
    have hval : (eEquiv.symm j₁.1 : Sym2 (Fin n)) = (eEquiv.symm j₂.1 : Sym2 (Fin n)) := by
      rw [hf₁, hf₂, hx, hy]
    exact Subtype.ext (eEquiv.symm.injective (Subtype.ext hval))
  simpa using hcard

/-- Convert a canonical simple cycle `hl : IsCanonCycle G e l` into a `BergeCycle` of
`graphToHyper G eEquiv`. -/
private noncomputable def canonCycleToBerge {m : ℕ} (eEquiv : G.edgeSet ≃ Fin m)
    {e : G.edgeSet} {l : List (Fin n)} (hl : IsCanonCycle G e l) :
    BergeCycle (graphToHyper G eEquiv) l.length where
  hk := by have := hl.2.1; omega
  vs i := l[i.1]'i.isLt
  es i := eEquiv ((canonCycleEdges G hl)[i.1]'(by rw [length_canonCycleEdges]; exact i.isLt))
  vs_inj := fun i j heq => List.nodup_iff_injective_getElem.1 hl.1 heq
  es_inj := fun i j heq => by
    have h1 := eEquiv.injective heq
    have hi_es : i.1 < (canonCycleEdges G hl).length := by
      rw [length_canonCycleEdges]; exact i.isLt
    have hj_es : j.1 < (canonCycleEdges G hl).length := by
      rw [length_canonCycleEdges]; exact j.isLt
    have h2 : (⟨i.1, hi_es⟩ : Fin (canonCycleEdges G hl).length) = ⟨j.1, hj_es⟩ :=
      List.nodup_iff_injective_getElem.1 (nodup_canonCycleEdges G hl) h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  inc_left := fun i => by
    have hi_es : i.1 < (canonCycleEdges G hl).length := by
      rw [length_canonCycleEdges]; exact i.isLt
    change l[i.1]'i.isLt ∈ edgeVerts G (eEquiv.symm (eEquiv ((canonCycleEdges G hl)[i.1]'hi_es)))
    rw [Equiv.symm_apply_apply, mem_edgeVerts_iff, getElem_canonCycleEdges_val G hl i.isLt hi_es]
    simp
  inc_right := fun i => by
    have hi_es : i.1 < (canonCycleEdges G hl).length := by
      rw [length_canonCycleEdges]; exact i.isLt
    change l[(i.1 + 1) % l.length]'(Nat.mod_lt _ (by have := hl.2.1; omega)) ∈
      edgeVerts G (eEquiv.symm (eEquiv ((canonCycleEdges G hl)[i.1]'hi_es)))
    rw [Equiv.symm_apply_apply, mem_edgeVerts_iff, getElem_canonCycleEdges_val G hl i.isLt hi_es]
    have hnext : l[(i.1 + 1) % l.length]'(Nat.mod_lt _ (by have := hl.2.1; omega)) =
        (l ++ [(dirEdge G e).1])[i.1 + 1]'(by simp) := by
      by_cases hlt : i.1 + 1 < l.length
      · have hmod : (i.1 + 1) % l.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        exact (List.getElem_append_left hlt).symm
      · have hlen_eq : i.1 + 1 = l.length := by omega
        have hmod : (i.1 + 1) % l.length = 0 := by rw [hlen_eq, Nat.mod_self]
        rcases hl.2.2.2.1 with ⟨rest, hrest⟩
        have hl0 : l[0]'(by have := hl.2.1; omega) = (dirEdge G e).1 := by simp [hrest]
        have hr : (l ++ [(dirEdge G e).1])[i.1 + 1]'(by simp) = (dirEdge G e).1 := by
          simp [hlen_eq]
        simpa only [hmod] using hl0.trans hr.symm
    rw [hnext]
    simp

end GraphToHyper

private lemma mem_canonCycleEdgeFinset_edges {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) (x : G.edgeSet) :
    x ∈ canonCycleEdgeFinset G hl ↔ x ∈ canonCycleEdges G hl := by
  classical
  unfold canonCycleEdgeFinset
  exact List.mem_toFinset

/-- **Theorem 3 (`thm:total`)**: For every `E > 0` and all sufficiently large `D`, every finite
simple graph `G` on `Fin n` with `G.maxDegree ≤ D` has an acyclic proper total coloring using
at most `(1 + E) * D` colors. -/
theorem theorem3_total (erasure : ErasurePkg) : Theorem3TotalAcyclicFinStmt := by
  intro E hE
  let E₀ : ℝ := min E (1 / 2)
  let α : ℝ := 1 + E₀ / 4
  let C₂ : ℝ := 128 * 2 * 3 ^ 4
  let δ : ℝ := (E₀ / (16 * C₂)) ^ 2
  have hE₀_pos : 0 < E₀ := lt_min hE (by norm_num)
  have hE₀_le_E : E₀ ≤ E := min_le_left _ _
  have hE₀_le_half : E₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨D₁, hD₁_pos, hEr⟩ := erasure.totalColoring E hE
  obtain ⟨D₂, hElim⟩ := eliminate_long_total_cycles_logCutoff (E₀ / 16) (by positivity)
  refine ⟨max (max D₁ D₂) (Nat.ceil (6 / E₀)), ?_⟩
  intro D hD n G _ hdeg
  classical
  have hD₁ : D₁ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have hD₂ : D₂ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have hD_pos_nat : 1 ≤ D := hD₁_pos.trans hD₁
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hD_6E : 6 / E₀ ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hD))
  let Q : ℕ := Nat.ceil (α * (D : ℝ))
  let q : ℕ := Nat.ceil ((E₀ / 64) * (D : ℝ))
  let K : ℕ := Nat.ceil ((E₀ / 16) * (D : ℝ))
  obtain ⟨hDQ, hTotal⟩ := hEr D hD₁
  -- Step 1: Greedy `(D + 1)`-vertex coloring embedded in `Fin Q`
  obtain ⟨φ, hφ_prop⟩ := exists_greedy_vertex_coloring G hdeg hDQ
  -- Step 2: Post-erasure partial edge coloring `Φ₁`
  obtain ⟨Φ₁, hΦ₁_prop, hΦ₁_ve, hNoOldBich, hNoOldRigid, hBlankDeg, hMixedSq⟩ :=
    hTotal n G φ hdeg hφ_prop
  -- Step 3: Complete blanks via the 2-uniform linear hypergraph reduction
  let m : ℕ := Fintype.card G.edgeSet
  let eEquiv : G.edgeSet ≃ Fin m := Fintype.equivFin G.edgeSet
  let H : UniformHypergraph (Fin n) (Fin m) 2 := graphToHyper G eEquiv
  let Φ_H : Fin m → Option (Fin Q) := fun i => Φ₁ (eEquiv.symm i)
  have hH_prop : IsProperPartialHyperEdgeColoring H Φ_H := by
    intro i₁ i₂ hne hndisj c hc₁ hc₂
    obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.1 hndisj
    exact hΦ₁_prop (eEquiv.symm i₁) (eEquiv.symm i₂) (eEquiv.symm.injective.ne hne)
      ⟨v, (mem_edgeVerts_iff G _ v).1 hv₁, (mem_edgeVerts_iff G _ v).1 hv₂⟩ c hc₁ hc₂
  have hH_blank : ∀ v : Fin n,
      ((Finset.univ.filter (fun i : Fin m => v ∈ H.verts i ∧ Φ_H i = none)).card : ℝ) ≤
        ((E₀ / (16 * (128 * (1 + ((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) + 1) ^ 4))) ^ 2) * (D : ℝ) := by
    intro v
    have hEq := graphToHyper_blankDeg_eq G eEquiv Φ₁ v
    have hle : ((graphBlankDeg G Φ₁ v : ℕ) : ℝ) ≤ δ * (D : ℝ) := hBlankDeg v
    have hconst : δ = (E₀ / (16 * (128 * (1 + ((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) + 1) ^ 4))) ^ 2 := by
      dsimp only [δ, C₂]; norm_num
    rw [hconst] at hle
    simpa [H, Φ_H, hEq] using hle
  have hH_sq : ∀ i : Fin m, Φ_H i = none →
      ((hyperMixedSquareOpposites H Φ_H i).card : ℝ) ≤
        ((((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) - 1) ^ 2 * ((1 : ℕ) : ℝ))) *
          ((E₀ / (16 * (128 * (1 + ((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) + 1) ^ 4))) ^ 2) * (D : ℝ) := by
    intro i hi
    have hcard : ((hyperMixedSquareOpposites H Φ_H i).card : ℝ) ≤
        ((graphMixedSquareColors G Φ₁ (eEquiv.symm i)).card : ℝ) := by
      exact_mod_cast graphToHyper_mixedSq_card_le G eEquiv Φ₁ hΦ₁_prop i
    have hle := hMixedSq (eEquiv.symm i) hi
    have hconst : 4 * δ * (D : ℝ) =
        ((((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) - 1) ^ 2 * ((1 : ℕ) : ℝ))) *
          ((E₀ / (16 * (128 * (1 + ((1 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) + 1) ^ 4))) ^ 2) * (D : ℝ) := by
      dsimp only [δ, C₂]; norm_num
    exact hcard.trans (hconst ▸ hle)
  obtain ⟨cH, hcH_old, hcH_fresh, hcH_prop, hcH_no_new⟩ :=
    fresh_complete_hypergraph H Φ_H le_rfl le_rfl hD_pos_nat hE₀_pos hE₀_le_half
      (graphToHyper_maxDegLe G eEquiv hdeg) (graphToHyper_maxCodegLe G eEquiv)
      hH_prop hH_blank hH_sq
  let cv₁ : Fin n → Fin (Q + q) := fun v => Fin.castAdd q (φ v)
  let ψ₁ : G.edgeSet → Fin (Q + q) := fun e => cH (eEquiv e)
  have hψ₁_old : ∀ e a, Φ₁ e = some a → ψ₁ e = Fin.castAdd q a := fun e a ha =>
    hcH_old (eEquiv e) a (by simpa [Φ_H] using ha)
  have hψ₁_fresh : ∀ e, Φ₁ e = none → ∃ b : Fin q, ψ₁ e = Fin.natAdd Q b := fun e hnone =>
    hcH_fresh (eEquiv e) (by simpa [Φ_H] using hnone)
  have hcast_ne_nat : ∀ (a : Fin Q) (b : Fin q), Fin.castAdd q a ≠ Fin.natAdd Q b := by
    intro a b heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have htot₁ : IsProperTotalColoring G (Q + q) cv₁ ψ₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv heq
      exact hφ_prop u v huv (Fin.castAdd_injective Q q heq)
    · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
      exact hcH_prop (eEquiv e₁) (eEquiv e₂) (eEquiv.injective.ne hne)
        (Finset.not_disjoint_iff.2 ⟨v,
          by simpa [H, graphToHyper, mem_edgeVerts_iff] using hv₁,
          by simpa [H, graphToHyper, mem_edgeVerts_iff] using hv₂⟩)
    · intro e v hv
      cases hΦe : Φ₁ e with
      | some a =>
          rw [hψ₁_old e a hΦe]
          intro heq
          exact hΦ₁_ve e v a hv hΦe (Fin.castAdd_injective Q q heq)
      | none =>
          obtain ⟨b, hb⟩ := hψ₁_fresh e hΦe
          rw [hb]
          exact (hcast_ne_nat (φ v) b).symm
  have hno_short_bich : ∀ {w : Fin n} (p : G.Walk w w), p.IsCycle →
      ∀ c₁ c₂ : Fin (Q + q),
        (∃ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges ∧ ψ₁ e ≠ c₁ ∧ ψ₁ e ≠ c₂) ∨
        logCutoff D < p.length := by
    intro w p hp c₁ c₂
    by_cases hlen : logCutoff D < p.length
    · exact Or.inr hlen
    · left
      by_contra hall
      push Not at hall
      have hbi : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges → ψ₁ e = c₁ ∨ ψ₁ e = c₂ := by
        intro e he
        by_cases h1 : ψ₁ e = c₁
        · exact Or.inl h1
        · exact Or.inr (hall e he h1)
      have hp_ne_nil : p.edges ≠ [] := by
        intro hnil
        have hlen0 := p.length_edges
        rw [hnil, List.length_nil] at hlen0
        have := hp.three_le_length
        omega
      rcases List.exists_mem_of_ne_nil p.edges hp_ne_nil with ⟨s₀, hs₀⟩
      let e₀ : G.edgeSet := ⟨s₀, p.edges_subset_edgeSet hs₀⟩
      obtain ⟨l, hl, hlen_l, hedge⟩ := exists_canonCycle_of_isCycle G p hp e₀ hs₀
      obtain ⟨h, hh2, hl_2h, _⟩ := canonCycle_bichromatic_even_alternating G hl ψ₁
        (fun a _ b _ => htot₁.2.1 a b) c₁ c₂ (fun e' he' => hbi e' ((hedge e').1 he'))
      have hl_ge4 : 4 ≤ l.length := by omega
      let cyc := canonCycleToBerge G eEquiv hl
      have hcyc_bi : ∀ i : Fin l.length, cH (cyc.es i) = c₁ ∨ cH (cyc.es i) = c₂ := by
        intro i
        have hi_es : i.1 < (canonCycleEdges G hl).length := by
          rw [length_canonCycleEdges]; exact i.isLt
        have hmem_fin : (canonCycleEdges G hl)[i.1]'hi_es ∈ canonCycleEdgeFinset G hl :=
          (mem_canonCycleEdgeFinset_edges G hl _).2 (List.getElem_mem hi_es)
        exact hbi _ ((hedge _).1 hmem_fin)
      obtain ⟨a₁, a₂, hold⟩ := hcH_no_new l.length hl_ge4 cyc c₁ c₂ hcyc_bi
      have hold_p : IsOldBichromaticCycle G Φ₁ p a₁ a₂ := by
        refine ⟨hp, fun e' he' => ?_⟩
        have he'_fin : e' ∈ canonCycleEdgeFinset G hl := (hedge e').2 he'
        have he'_list : e' ∈ canonCycleEdges G hl :=
          (mem_canonCycleEdgeFinset_edges G hl e').1 he'_fin
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he'_list
        have hk_l : k < l.length := by rw [← length_canonCycleEdges G hl]; exact hk
        have hspec := hold ⟨k, hk_l⟩
        simpa [cyc, canonCycleToBerge, Φ_H] using hspec
      exact hNoOldBich p a₁ a₂ (by omega) hold_p
  have hno_short_rigid : ∀ {w : Fin n} (p : G.Walk w w), p.IsCycle →
      ∀ c₁ c₂ c₃ : Fin (Q + q),
        (∃ x ∈ p.support, cv₁ x ≠ c₁ ∧ cv₁ x ≠ c₂ ∧ cv₁ x ≠ c₃) ∨
        (∃ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges ∧ ψ₁ e ≠ c₁ ∧ ψ₁ e ≠ c₂ ∧ ψ₁ e ≠ c₃) ∨
        logCutoff D < p.length := by
    intro w p hp c₁ c₂ c₃
    by_cases hlen : logCutoff D < p.length
    · exact Or.inr (Or.inr hlen)
    · by_contra hbad
      push Not at hbad
      rcases hbad with ⟨hv_b, he_b, _⟩
      have hv3 : ∀ x ∈ p.support, cv₁ x = c₁ ∨ cv₁ x = c₂ ∨ cv₁ x = c₃ := fun x hx => by
        by_cases h1 : cv₁ x = c₁
        · exact Or.inl h1
        · by_cases h2 : cv₁ x = c₂
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hv_b x hx h1 h2))
      have he3 : ∀ e' : G.edgeSet, (e' : Sym2 (Fin n)) ∈ p.edges →
          ψ₁ e' = c₁ ∨ ψ₁ e' = c₂ ∨ ψ₁ e' = c₃ := fun e' he' => by
        by_cases h1 : ψ₁ e' = c₁
        · exact Or.inl h1
        · by_cases h2 : ψ₁ e' = c₂
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (he_b e' he' h1 h2))
      have hall_old : ∀ e' : G.edgeSet, (e' : Sym2 (Fin n)) ∈ p.edges →
          ∃ a : Fin Q, Φ₁ e' = some a ∧ ψ₁ e' = Fin.castAdd q a := by
        intro e' he'
        obtain ⟨x, _, hcol_eq⟩ := rigid_cycle_edge_eq_vertex_color G cv₁ ψ₁
          htot₁.1 htot₁.2.2 p hp (fun a b _ _ => htot₁.2.1 a b) hv3 he3 e' he'
        cases hΦe' : Φ₁ e' with
        | some a => exact ⟨a, rfl, hψ₁_old e' a hΦe'⟩
        | none =>
            obtain ⟨b, hb⟩ := hψ₁_fresh e' hΦe'
            exact absurd (hb.symm.trans hcol_eq) (hcast_ne_nat (φ x) b).symm
      let proj : Fin (Q + q) → Fin Q := fun c =>
        if hc : c.val < Q then ⟨c.val, hc⟩ else φ w
      have hproj_eq : ∀ (a : Fin Q) (c : Fin (Q + q)), Fin.castAdd q a = c → a = proj c := by
        intro a c heq
        have hv : a.val = c.val := by simpa [Fin.val_castAdd] using congrArg Fin.val heq
        have hc : c.val < Q := hv ▸ a.isLt
        exact Fin.ext (by simp [proj, hc, hv])
      have hrig : IsOldRigidCycle G φ Φ₁ p := by
        refine ⟨hp, fun e' he' => ?_, proj c₁, proj c₂, proj c₃, fun v hv => ?_, fun e' he' => ?_⟩
        · obtain ⟨a, ha, _⟩ := hall_old e' he'
          simp [ha]
        · rcases hv3 v hv with h | h | h
          · exact Or.inl (hproj_eq _ _ h)
          · exact Or.inr (Or.inl (hproj_eq _ _ h))
          · exact Or.inr (Or.inr (hproj_eq _ _ h))
        · obtain ⟨a, ha, hψe'⟩ := hall_old e' he'
          rw [ha]
          rcases he3 e' he' with h | h | h
          · exact Or.inl (congrArg some (hproj_eq a c₁ (hψe'.symm.trans h)))
          · exact Or.inr (Or.inl (congrArg some (hproj_eq a c₂ (hψe'.symm.trans h))))
          · exact Or.inr (Or.inr (congrArg some (hproj_eq a c₃ (hψe'.symm.trans h))))
      exact hNoOldRigid p (by omega) hrig
  -- Step 4: Eliminate long bichromatic & rigid cycles via `eliminate_long_total_cycles_logCutoff`
  obtain ⟨ψ₂, hψ₂⟩ := hElim G hD₂ hdeg cv₁ ψ₁ htot₁ hno_short_bich hno_short_rigid
  refine ⟨(Q + q) + K, ?_, fun v => Fin.castAdd K (cv₁ v), ψ₂, hψ₂⟩
  have hQ_lt : (Q : ℝ) < α * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by
    have : (0 : ℝ) ≤ α := by dsimp only [α]; linarith
    positivity)
  have hq_lt : (q : ℝ) < (E₀ / 64) * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_lt : (K : ℝ) < (E₀ / 16) * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6le : (6 : ℝ) ≤ E₀ * (D : ℝ) := by
    have := mul_le_mul_of_nonneg_left hD_6E hE₀_pos.le
    have hsimp : E₀ * (6 / E₀) = 6 := by field_simp [hE₀_pos.ne']
    rwa [hsimp] at this
  push_cast
  have hlin : (Q : ℝ) + (q : ℝ) + (K : ℝ) ≤ (1 + E₀) * (D : ℝ) := by
    dsimp only [α] at hQ_lt
    linarith
  exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith) hD_pos.le)

end CFJM.ColoringApps
