import CFJM.Erasure.HyperErasure

/-!
# Hypergraph Rooted Moment Tail Bounds (`Z_v`, `P_v(L/2)`, `S_e`)

Implements the three Section 4.3 & Section 4.5 hypergraph moment tail bounds via
`moment_tail_of_expansion`:
1. `hyperZPairs_tail_le`: `Pr(z * D < |hyperZPairs H g L Φ v|) ≤ (10⁻¹)^k`.
2. `hyperPathPairs_tail_le`: `Pr(201 * k^2 < |hyperPathPairs H (L / 2) Φ v|) ≤ (10⁻¹)^k`.
3. `hyperMixedSquareColors_tail_le`: `Pr(w * D < |hyperMixedSquareColors H Φ₁ e|) ≤ (10⁻¹)^k`
   (using the unified stopped-pin + original-vacancy certificate `B_del`).
-/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

section HyperMomentHelpers

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
  (L' : Fin m → Finset (Fin N))

/-- Every edge-list witness realized in `hyperColoringOf L' M` embeds into `M` as a
`hyperAltListSet` of the exact same cardinality when `es` is injective. -/
lemma hyperAltListSet_ofFn_subset_M {g : ℕ} {M : Finset (HyperAssign L')}
    (hM : (hyperColorHost H L' g).IsMatching M) {u : ℕ} (es : Fin u → Fin m)
    (d₁ d₂ : Fin N)
    (hcol : ∀ t : Fin u, hyperColoringOf L' M (es t) = some (if Even t.1 then d₁ else d₂)) :
    hyperAltListSet L' (List.ofFn es) d₁ d₂ ⊆ M := by
  refine hyperAltListSet_ofFn_subset L' es d₁ d₂ fun t => ?_
  exact (hyperColoringOf_eq_some_iff H L' hM).1 (hcol t)

lemma hyperAltListSet_ofFn_card_eq {g : ℕ} {M : Finset (HyperAssign L')}
    (hM : (hyperColorHost H L' g).IsMatching M) {u : ℕ} (es : Fin u → Fin m)
    (hes_inj : Function.Injective es) (d₁ d₂ : Fin N)
    (hcol : ∀ t : Fin u, hyperColoringOf L' M (es t) = some (if Even t.1 then d₁ else d₂)) :
    (hyperAltListSet L' (List.ofFn es) d₁ d₂).card = u := by
  apply le_antisymm
  · exact (hyperAltListSet_card_le L' (List.ofFn es) d₁ d₂).trans (by simp)
  · let f : Fin u → HyperAssign L' := fun t =>
      ⟨(es t, if Even t.1 then d₁ else d₂), ((hyperColoringOf_eq_some_iff H L' hM).1 (hcol t)).1⟩
    have hfinj : Function.Injective f := fun a b hab =>
      hes_inj (congrArg (fun z => z.1.1) hab)
    have hsub : Finset.univ.image f ⊆ hyperAltListSet L' (List.ofFn es) d₁ d₂ := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨t, _, rfl⟩
      exact mem_hyperAltListSet_ofFn L' es d₁ d₂ t _
    calc u = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (hyperAltListSet L' (List.ofFn es) d₁ d₂).card := Finset.card_le_card hsub

/-- Cardinality of `(F ∪ A).card - F.card` equals `A.card` when `Disjoint F A`. -/
lemma card_union_sub_eq_of_disjoint {α : Type*} [DecidableEq α] {F A : Finset α}
    (hd : Disjoint F A) : (F ∪ A).card - F.card = A.card := by
  rw [Finset.card_union_of_disjoint hd, Nat.add_sub_cancel_left]

/-- Union of all hyperedge vertex sets across a list of hyperedges. -/
def listEdgeVerts (es : List (Fin m)) : Finset (Fin n) :=
  es.toFinset.biUnion H.verts

lemma card_listEdgeVerts_le (es : List (Fin m)) :
    (listEdgeVerts H es).card ≤ r * es.length := by
  calc (listEdgeVerts H es).card
      ≤ ∑ e ∈ es.toFinset, (H.verts e).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ es.toFinset, r := Finset.sum_congr rfl fun e _ => H.unif e
    _ = es.toFinset.card * r := by simp
    _ ≤ es.length * r := Nat.mul_le_mul_right r (List.toFinset_card_le es)
    _ = r * es.length := Nat.mul_comm _ _

lemma verts_sub_listEdgeVerts {es : List (Fin m)} {e : Fin m} (he : e ∈ es) :
    H.verts e ⊆ listEdgeVerts H es := by
  intro v hv
  exact Finset.mem_biUnion.2 ⟨e, List.mem_toFinset.2 he, hv⟩

/-- Helper: `c₁ ≠ c₂` implies `min c₁ c₂ < max c₁ c₂`. -/
lemma min_lt_max_of_ne {α : Type*} [LinearOrder α] {a b : α} (h : a ≠ b) :
    min a b < max a b := by
  refine lt_of_le_of_ne min_le_max fun heq => ?_
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at heq; exact h heq
  · rw [min_eq_right hle, max_eq_left hle] at heq; exact h heq.symm

/-- Helper: `(min a b, max a b)` equals `(min b a, max b a)`. -/
lemma min_max_pair_comm {α : Type*} [LinearOrder α] (a b : α) :
    (min a b, max a b) = (min b a, max b a) :=
  Prod.ext (min_comm a b) (max_comm a b)

/-- Cardinality of `(Fin b → Fin n)` is `n ^ b`. -/
lemma card_fun_fin_le {α : Type*} [Fintype α] (b : ℕ) :
    (Finset.univ : Finset (Fin b → α)).card = (Fintype.card α) ^ b := by
  simp

/-- Parity helper for rotating an even-length alternating sequence by `s` modulo `j`. -/
lemma alt_color_mod_shift {α : Type*} {j : ℕ} (hj : Even j) (s i : ℕ) (c₁ c₂ : α) :
    (if Even ((s + i) % j) then c₁ else c₂) =
      (if Even i then (if Even s then c₁ else c₂) else (if Even s then c₂ else c₁)) := by
  have hmod : Even ((s + i) % j) ↔ Even (s + i) := by
    rcases hj with ⟨q, hq⟩
    have hdm' : 2 * (q * ((s + i) / j)) + (s + i) % j = s + i := by
      calc 2 * (q * ((s + i) / j)) + (s + i) % j
          = j * ((s + i) / j) + (s + i) % j := by rw [hq]; ring
        _ = s + i := Nat.div_add_mod (s + i) j
    constructor <;> rintro ⟨a, ha⟩
    · exact ⟨q * ((s + i) / j) + a, by omega⟩
    · exact ⟨a - q * ((s + i) / j), by omega⟩
  rw [← alt_color_shift_add]
  by_cases h : Even (s + i)
  · simp [h, hmod.2 h]
  · have hn : ¬ Even ((s + i) % j) := fun h' => h (hmod.1 h')
    simp [h, hn]

/-- Parity helper for alternating colors starting at `(p0 + 1) + t` when `Even p0 ↔ Even s0`. -/
lemma alt_color_after_pin {α : Type*} (c₁ c₂ : α) (s0 p0 t : ℕ)
    (hp : Even p0 ↔ Even s0) :
    (if Even ((p0 + 1) + t) then c₁ else c₂) =
      (if Even t then (if Even s0 then c₂ else c₁) else (if Even s0 then c₁ else c₂)) := by
  rw [alt_color_shift_add]
  by_cases hs : Even s0
  · have hpi : Even p0 := hp.2 hs
    have hodd : ¬ Even (p0 + 1) := by rw [Nat.even_add_one]; exact not_not.2 hpi
    simp [hs, hodd]
  · have hnpi : ¬ Even p0 := fun h => hs (hp.1 h)
    have hev : Even (p0 + 1) := Nat.even_add_one.2 hnpi
    simp [hs, hev]

/-- Count of unordered pairs `(a, b)` with `a < b` and `a ∈ C ∧ b ∈ C` is `≤ C.card ^ 2`. -/
lemma card_pairs_in_set_le (C : Finset (Fin N)) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C)).card ≤
      C.card ^ 2 := by
  have hsub : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ∈ C ∧ p.2 ∈ C) ⊆ C ×ˢ C := by
    intro p hp; exact Finset.mem_product.2 (Finset.mem_filter.1 hp).2
  calc ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ∈ C ∧ p.2 ∈ C)).card
      ≤ (C ×ˢ C).card := Finset.card_le_card hsub
    _ = C.card ^ 2 := by rw [Finset.card_product, sq]

end HyperMomentHelpers

/-! ## Section 1: Cycle-Pair Moment Tail (`hyperZPairs_tail_le`) -/

section HyperZPairsMoment

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
  (L' : Fin m → Finset (Fin N))

set_option maxHeartbeats 600000 in
/-- **Hypergraph cycle-pair moment tail (`lem:counts` for `Z_v`)**:
Under the unconditional joint inclusion bound `pStar^|F|` (with `pStar = ρ / D`), if `g` is
sufficiently large and `D` is sufficiently large to satisfy the explicit algebraic inequalities
below, then `Pr(z * D < |hyperZPairs H g L Φ v|) ≤ (10⁻¹)^k`. -/
theorem hyperZPairs_tail_le
    {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (HyperAssign L'))
    {D Q m₀ g L k : ℕ} {ρ z : ℝ}
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀)
    (hg4 : 4 ≤ g) (hgL : g ≤ L) (hk1 : 1 ≤ k)
    (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    (hQ : ∀ e : Fin m, (L' e).card ≤ Q)
    (hQC : (Q : ℝ) ≤ ((r : ℝ) + 1) * (D : ℝ))
    (hρ0 : 0 < ρ) (hlam1 : ((r - 1 : ℕ) : ℝ) * ρ < 1) (hz0 : 0 < z)
    (hcf : ∀ ω, (hyperColorHost H L' g).IsConflictFree (M ω))
    (hjoint : ∀ F : Finset (HyperAssign L'), F.card ≤ k * L →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ / (D : ℝ)) ^ F.card)
    (hratio : (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * L : ℕ) : ℝ) * (L : ℝ) / (D : ℝ) ≤ 1 / 2)
    (hmain_ineq :
      let lam := ((r - 1 : ℕ) : ℝ) * ρ
      10 * (4 * (k : ℝ) ^ 2 +
        ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
          lam ^ (g - 2) / (1 - lam)) * (D : ℝ) +
        2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 3) ≤
      z * (D : ℝ))
    (v : Fin n) :
    μ.probOf {ω | z * (D : ℝ) <
      ((hyperZPairs H g L (hyperColoringOf L' (M ω)) v).card : ℝ)} ≤
      (10 : ℝ)⁻¹ ^ k := by
  let pStar : ℝ := ρ / (D : ℝ)
  let lam : ℝ := ((r - 1 : ℕ) : ℝ) * ρ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
  have hpStar_pos : 0 < pStar := div_pos hρ0 hDpos
  have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have hlam0 : 0 ≤ lam := by positivity
  have hρ_le_lam : ρ ≤ lam := by
    dsimp [lam]
    exact le_mul_of_one_le_left hρ0.le hr1_ge1
  have hρ_le1 : ρ ≤ 1 := hρ_le_lam.trans hlam1.le
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  -- State = `(F, C)` tracking prescribed assignments and introduced colors
  let State := Finset (HyperAssign L') × Finset (Fin N)
  let stF : State → Finset (HyperAssign L') := Prod.fst
  let stH : State → Finset (HyperRes n m N) := fun _ => ∅
  let Inv : ℕ → State → Prop := fun step st =>
    st.1.card ≤ step * L ∧ st.2.card ≤ 2 * step ∧ ∀ x ∈ st.1, x.1.2 ∈ st.2
  have hInv_mono : ∀ step st, Inv step st → Inv (step + 1) st := by
    intro step st ⟨h1, h2, h3⟩
    exact ⟨h1.trans (Nat.mul_le_mul_right L (Nat.le_succ step)), by omega, h3⟩
  -- Build the two-part one-step witness family `ExtObj st : Family (State × (Fin N × Fin N))`:
  -- Part 1 (`b_sh = 0`): disjoint cycle through an edge at `v`
  let extDisj (st : State) : Family (State × (Fin N × Fin N)) :=
    Family.branch ((Finset.Icc g L).filter Even) fun j =>
    Family.branch (edgesAt H v) fun e₀ =>
    Family.branch (H.verts e₀) fun u₀ =>
    Family.branch ((H.verts e₀).erase u₀) fun u₁ =>
    Family.branch (gapSeqFam H (j - 1) u₁ u₀).nodes fun idx =>
      let es_gap := (gapSeqFam H (j - 1) u₁ u₀).value idx
      match es_gap with
      | [] => Family.empty
      | e₁ :: _ =>
        Family.branch (L' e₀) fun c₁ =>
        Family.branch (L' e₁) fun c₂ =>
          if hc1 : c₁ ∈ L' e₀ then
            let newSet := insert ⟨(e₀, c₁), hc1⟩ (hyperAltListSet L' es_gap c₂ c₁)
            let F' := st.1 ∪ newSet
            let C' := insert c₁ (insert c₂ st.2)
            Family.guard (c₁ ≠ c₂ ∧ F'.card - st.1.card = j)
              (Family.one ((F', C'), (min c₁ c₂, max c₁ c₂)))
          else Family.empty
  -- Part 2 (`b_sh ≥ 1`): shared pins all on the remembered color; drop the root `v`
  let specsOf (b : ℕ) (hb : 1 ≤ b) (j : ℕ) (ord : Fin b → HyperAssign L')
      (gl : Fin b → Fin j) (junc : Fin b → Fin n × Fin n) : List (Fin n × Fin n × ℕ) :=
    List.ofFn fun i : Fin b =>
      ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)
  let posOf (b j : ℕ) (gl : Fin b → Fin j) (i : Fin b) : ℕ :=
    ∑ t ∈ Finset.univ.filter (fun t : Fin b => t.1 < i.1), ((gl t).1 + 1)
  let buildGapSet (b j : ℕ) (gl : Fin b → Fin j) (fills : List (List (Fin m)))
      (cOld cNew : Fin N) : Finset (HyperAssign L') :=
    Finset.univ.biUnion fun i : Fin b =>
      let seg := fills.getD i.1 []
      if Even (posOf b j gl i) then hyperAltListSet L' seg cNew cOld
      else hyperAltListSet L' seg cOld cNew
  let extShared (st : State) : Family (State × (Fin N × Fin N)) :=
    Family.branch ((Finset.Icc g L).filter Even) fun j =>
    Family.branch (Finset.Icc 1 (j / 2)) fun b =>
      if hb : 1 ≤ b then
        Family.branch (Fintype.piFinset fun _ : Fin b => st.1) fun ord =>
        Family.branch (Finset.univ.filter fun gl : Fin b → Fin j =>
          ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1) fun gl =>
        Family.branch (Fintype.piFinset fun i : Fin b =>
          H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) fun junc =>
        Family.branch (fillGapsFam H (specsOf b hb j ord gl junc)).nodes fun idx =>
          let fills := (fillGapsFam H (specsOf b hb j ord gl junc)).value idx
          let cOld := (ord ⟨0, by omega⟩).1.2
          match fills.flatten with
          | [] => Family.empty
          | e₁ :: _ =>
            Family.branch (L' e₁) fun cNew =>
              let gapSet := buildGapSet b j gl fills cOld cNew
              let F' := st.1 ∪ gapSet
              let C' := insert cNew st.2
              Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = j - b ∧ gapSet.card ≤ j - b)
                (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
      else Family.empty
  let ExtObj (st : State) : Family (State × (Fin N × Fin N)) :=
    (extDisj st).append (extShared st)
  let Ext : ℕ → State → Family State := fun _ st => Family.mapVal Prod.fst (ExtObj st)
  -- Invariant preservation for `Ext`
  have hExt_inv : ∀ step < k, ∀ st, Inv step st → ∀ st', (Ext step st).Has st' →
      Inv (step + 1) st' ∧ stF st ⊆ stF st' ∧ stH st ⊆ stH st' := by
    intro step _ st ⟨hFc, hCc, hFcol⟩ st' hHas
    rw [Family.has_mapVal_iff] at hHas
    rcases hHas with ⟨⟨st'', p⟩, hObj, rfl⟩
    dsimp only
    rcases Family.has_append_iff.1 hObj with hD_has | hS_has
    · -- From `extDisj`
      simp only [extDisj, Family.has_branch_iff] at hD_has
      rcases hD_has with ⟨j, hj, e₀, _, u₀, _, u₁, _, idx, hidx, hrest⟩
      rcases Finset.mem_filter.1 hj with ⟨hjIcc, _⟩
      rcases Finset.mem_Icc.1 hjIcc with ⟨hgj, hjL⟩
      generalize hgap_eq : (gapSeqFam H (j - 1) u₁ u₀).value idx = es_gap at hrest
      cases es_gap with
      | nil => exact (Family.has_empty_iff hrest).elim
      | cons e₁ tl =>
        simp only [Family.has_branch_iff] at hrest
        rcases hrest with ⟨c₁, hc1, c₂, _, hguard⟩
        simp only [hc1, ↓reduceDIte] at hguard
        rcases Family.has_guard_iff.1 hguard with ⟨⟨_, hdiff⟩, hone⟩
        rw [Family.has_one_iff] at hone
        have hst_eq := congrArg Prod.fst hone
        dsimp only at hst_eq
        subst hst_eq
        have hnew_card : (insert ⟨(e₀, c₁), hc1⟩ (hyperAltListSet L' (e₁ :: tl) c₂ c₁)).card ≤ j := by
          have hlen : (e₁ :: tl).length = j - 1 := by
            rw [← hgap_eq]; exact gapSeqFam_length H ⟨idx, hidx, rfl⟩
          calc (insert ⟨(e₀, c₁), hc1⟩ (hyperAltListSet L' (e₁ :: tl) c₂ c₁)).card
              ≤ (hyperAltListSet L' (e₁ :: tl) c₂ c₁).card + 1 := Finset.card_insert_le _ _
            _ ≤ (e₁ :: tl).length + 1 := Nat.add_le_add_right (hyperAltListSet_card_le L' _ _ _) 1
            _ = j := by omega
        refine ⟨⟨?_, ?_, ?_⟩, Finset.subset_union_left, Finset.Subset.rfl⟩
        · calc (st.1 ∪ insert ⟨(e₀, c₁), hc1⟩ (hyperAltListSet L' (e₁ :: tl) c₂ c₁)).card
              ≤ st.1.card + (insert ⟨(e₀, c₁), hc1⟩ (hyperAltListSet L' (e₁ :: tl) c₂ c₁)).card :=
                Finset.card_union_le _ _
            _ ≤ step * L + j := Nat.add_le_add hFc hnew_card
            _ ≤ step * L + L := Nat.add_le_add_left hjL _
            _ = (step + 1) * L := by ring
        · calc (insert c₁ (insert c₂ st.2)).card
              ≤ (insert c₂ st.2).card + 1 := Finset.card_insert_le _ _
            _ ≤ st.2.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ 2 * (step + 1) := by omega
        · intro x hx
          rcases Finset.mem_union.1 hx with hx1 | hx2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hFcol x hx1))
          · rcases Finset.mem_insert.1 hx2 with rfl | hx3
            · exact Finset.mem_insert_self _ _
            · rcases hyperAltListSet_mem_colors L' hx3 with hc | hc
              · rw [hc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · rw [hc]; exact Finset.mem_insert_self _ _
    · -- From `extShared`
      simp only [extShared, Family.has_branch_iff] at hS_has
      rcases hS_has with ⟨j, hj, b, hbIcc, hrest⟩
      rcases Finset.mem_filter.1 hj with ⟨hjIcc, _⟩
      rcases Finset.mem_Icc.1 hjIcc with ⟨_, hjL⟩
      split_ifs at hrest with hb
      · simp only [Family.has_branch_iff] at hrest
        rcases hrest with ⟨ord, hord, gl, _, junc, _, idx, _, hmatch⟩
        generalize hfills_eq : (fillGapsFam H (specsOf b hb j ord gl junc)).value idx = fills at hmatch
        cases hflat : fills.flatten with
        | nil => rw [hflat] at hmatch; exact (Family.has_empty_iff hmatch).elim
        | cons e₁ tl =>
          rw [hflat] at hmatch
          simp only [Family.has_branch_iff] at hmatch
          rcases hmatch with ⟨cNew, _, hguard⟩
          rcases Family.has_guard_iff.1 hguard with ⟨⟨_, _, hgap_card⟩, hone⟩
          rw [Family.has_one_iff] at hone
          have hst_eq := congrArg Prod.fst hone
          dsimp only at hst_eq
          subst hst_eq
          have hcOld_mem : (ord ⟨0, by omega⟩).1.2 ∈ st.2 :=
            hFcol _ ((Fintype.mem_piFinset.1 hord) ⟨0, by omega⟩)
          refine ⟨⟨?_, ?_, ?_⟩, Finset.subset_union_left, Finset.Subset.rfl⟩
          · calc (st.1 ∪ buildGapSet b j gl fills (ord ⟨0, by omega⟩).1.2 cNew).card
                ≤ st.1.card + (buildGapSet b j gl fills (ord ⟨0, by omega⟩).1.2 cNew).card :=
                  Finset.card_union_le _ _
              _ ≤ step * L + (j - b) := Nat.add_le_add hFc hgap_card
              _ ≤ step * L + L := Nat.add_le_add_left (by omega) _
              _ = (step + 1) * L := by ring
          · calc (insert cNew st.2).card
                ≤ st.2.card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 * (step + 1) := by omega
          · intro x hx
            rcases Finset.mem_union.1 hx with hx1 | hx2
            · exact Finset.mem_insert_of_mem (hFcol x hx1)
            · rcases Finset.mem_biUnion.1 hx2 with ⟨i, _, hxi⟩
              split_ifs at hxi
              · rcases hyperAltListSet_mem_colors L' hxi with hc | hc
                · rw [hc]; exact Finset.mem_insert_self _ _
                · rw [hc]; exact Finset.mem_insert_of_mem hcOld_mem
              · rcases hyperAltListSet_mem_colors L' hxi with hc | hc
                · rw [hc]; exact Finset.mem_insert_of_mem hcOld_mem
                · rw [hc]; exact Finset.mem_insert_self _ _
      · exact (Family.has_empty_iff hrest).elim
  -- One-step cover: every realized pair `(a, b)` not in `st.2 ×ˢ st.2` is covered by `ExtObj st`
  have hExt_cover : ∀ step < k, ∀ st, Inv step st → ∀ ω,
      stF st ⊆ M ω → stH st ⊆ (hyperColorHost H L' g).vac (M ω) →
      ((hyperZPairs H g L (hyperColoringOf L' (M ω)) v).card : ℝ) ≤
        4 * (k : ℝ) ^ 2 +
          (Ext step st).eval (fun st' =>
            if stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) then 1 else 0) := by
    intro step hstep st ⟨_, hCc, hFcol⟩ ω hFM _
    let Φ := hyperColoringOf L' (M ω)
    have hMmatch : (hyperColorHost H L' g).IsMatching (M ω) := (hcf ω).1
    let S := hyperZPairs H g L Φ v
    let S_omit := S.filter fun p => p.1 ∈ st.2 ∧ p.2 ∈ st.2
    let S_ret := S.filter fun p => ¬ (p.1 ∈ st.2 ∧ p.2 ∈ st.2)
    have hS_split : S.card = S_omit.card + S_ret.card := by
      have hu : S = S_omit ∪ S_ret := by
        ext p; simp only [S_omit, S_ret, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint S_omit S_ret := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      rw [hu, Finset.card_union_of_disjoint hd]
    have homit_le : (S_omit.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      have hsub : S_omit ⊆ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ st.2 ∧ p.2 ∈ st.2) :=
        fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
      have h1 : S_omit.card ≤ st.2.card ^ 2 := (Finset.card_le_card hsub).trans (card_pairs_in_set_le st.2)
      have h2 : st.2.card ≤ 2 * k := by omega
      have h3 : st.2.card ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left h2 2
      have h4 : (S_omit.card : ℝ) ≤ ((2 * k) ^ 2 : ℕ) := by exact_mod_cast (h1.trans h3)
      push_cast at h4; linarith
    -- Cover `S_ret` by `ExtObj st`
    have hcov : ∀ p ∈ S_ret, ∃ st', (ExtObj st).Has (st', p) ∧
        (stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpS, hpFresh⟩
      rcases (Finset.mem_filter.1 hpS).2 with
        ⟨_, j, hgj, hjL, heven_j, cyc, i₀, c₁, c₂, hc12, hp_eq, hvi₀, hcol⟩
      have hj4 : 4 ≤ j := by omega
      -- Assignments on `cyc`
      have hcycM : ∀ i : Fin j, ∃ h : (if Even i.1 then c₁ else c₂) ∈ L' (cyc.es i),
          ⟨(cyc.es i, if Even i.1 then c₁ else c₂), h⟩ ∈ M ω :=
        fun i => (hyperColoringOf_eq_some_iff H L' hMmatch).1 (hcol i)
      let fAssign : Fin j → HyperAssign L' := fun i =>
        ⟨(cyc.es i, if Even i.1 then c₁ else c₂), (hcycM i).1⟩
      let shared : Finset (Fin j) := Finset.univ.filter fun i => fAssign i ∈ st.1
      by_cases hsh0 : shared = ∅
      · -- Case 1: disjoint from `st.1` → covered by `extDisj st`!
        let cyc' := bergeCycleRotate H cyc i₀
        let a' := if Even i₀.1 then c₁ else c₂
        let b' := if Even i₀.1 then c₂ else c₁
        have hab' : a' ≠ b' := by dsimp [a', b']; split_ifs; exact hc12; exact hc12.symm
        have hp_ab : (min a' b', max a' b') = p := by
          rw [hp_eq]; dsimp [a', b']; split_ifs
          · rfl
          · exact min_max_pair_comm c₂ c₁
        have hcyc'_col : ∀ i : Fin j, Φ (cyc'.es i) = some (if Even i.1 then a' else b') := by
          intro i
          dsimp [cyc', bergeCycleRotate]
          rw [hcol ⟨(i₀.1 + i.1) % j, _⟩]
          dsimp [a', b']
          exact congrArg some (alt_color_mod_shift heven_j i₀.1 i.1 c₁ c₂)
        have hcyc'M : ∀ i : Fin j, ∃ h : (if Even i.1 then a' else b') ∈ L' (cyc'.es i),
            ⟨(cyc'.es i, if Even i.1 then a' else b'), h⟩ ∈ M ω :=
          fun i => (hyperColoringOf_eq_some_iff H L' hMmatch).1 (hcyc'_col i)
        have hdisj_all : ∀ i : Fin j,
            ⟨(cyc'.es i, if Even i.1 then a' else b'), (hcyc'M i).1⟩ ∉ st.1 := by
          intro i hmem
          let idx0 : Fin j := ⟨(i₀.1 + i.1) % j, Nat.mod_lt _ (by omega)⟩
          have hpar := alt_color_mod_shift heven_j i₀.1 i.1 c₁ c₂
          have hEq : fAssign idx0 = ⟨(cyc'.es i, if Even i.1 then a' else b'), (hcyc'M i).1⟩ := by
            apply Subtype.ext; exact Prod.ext rfl hpar
          have hin : idx0 ∈ shared := Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq.symm ▸ hmem⟩
          rw [hsh0] at hin; exact Finset.notMem_empty _ hin
        let e₀ := cyc'.es ⟨0, by omega⟩
        have he₀_at : e₀ ∈ edgesAt H v := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          dsimp [e₀, cyc', bergeCycleRotate]
          have hmod : (i₀.1 + 0) % j = i₀.1 := by simp [Nat.mod_eq_of_lt i₀.2]
          convert hvi₀ using 3; exact Fin.ext hmod
        let u₀ := cyc'.vs ⟨0, by omega⟩
        let u₁ := cyc'.vs ⟨1, by omega⟩
        have hu₀ : u₀ ∈ H.verts e₀ := cyc'.inc_left ⟨0, by omega⟩
        have hu₁ : u₁ ∈ H.verts e₀ := by
          have hr := cyc'.inc_right ⟨0, by omega⟩
          have hmod : (0 + 1) % j = 1 := Nat.mod_eq_of_lt (by omega)
          convert hr using 2; exact Fin.ext hmod.symm
        have hu01 : u₁ ≠ u₀ := fun h => by
          have := congrArg Fin.val (cyc'.vs_inj h); dsimp only at this; omega
        let vs_gap : Fin ((j - 1) + 1) → Fin n := fun t =>
          if hlt : t.1 < j - 1 then cyc'.vs ⟨t.1 + 1, by omega⟩ else u₀
        let es_gap : Fin (j - 1) → Fin m := fun t => cyc'.es ⟨t.1 + 1, by omega⟩
        have hgap_has : (gapSeqFam H (j - 1) u₁ u₀).Has (List.ofFn es_gap) := by
          have hch := gapSeqFam_has_of_chain H (by omega : 1 ≤ j - 1) vs_gap es_gap
            (fun t => by
              dsimp [vs_gap]
              have hlt1 : t.1 < j - 1 := t.2
              simp only [hlt1, ↓reduceDIte]
              by_cases hlt2 : t.1 + 1 < j - 1
              · simp only [hlt2, ↓reduceDIte]
                intro h; have := congrArg Fin.val (cyc'.vs_inj h); dsimp only at this; omega
              · simp only [hlt2, ↓reduceDIte]
                intro h; have := congrArg Fin.val (cyc'.vs_inj h); dsimp only at this; omega)
            (fun t => by
              dsimp [vs_gap, es_gap]
              have hlt : t.1 < j - 1 := t.2
              simp only [hlt, ↓reduceDIte]
              exact cyc'.inc_left ⟨t.1 + 1, by omega⟩)
            (fun t => by
              dsimp [vs_gap, es_gap]
              have hr := cyc'.inc_right ⟨t.1 + 1, by omega⟩
              by_cases hlt : t.1 + 1 < j - 1
              · simp only [hlt, ↓reduceDIte]
                have hmod : (t.1 + 1 + 1) % j = t.1 + 1 + 1 := Nat.mod_eq_of_lt (by omega)
                convert hr using 2; exact Fin.ext hmod.symm
              · simp only [hlt, ↓reduceDIte]
                have hmod : (t.1 + 1 + 1) % j = 0 := by
                  have hEq : t.1 + 1 + 1 = j := by omega
                  rw [hEq, Nat.mod_self]
                convert hr using 2; exact Fin.ext hmod.symm)
          have h0 : vs_gap 0 = u₁ := by
            have h0lt : (0 : ℕ) < j - 1 := by omega
            dsimp [vs_gap, u₁]; simp only [h0lt, ↓reduceDIte]
          have hl : vs_gap ⟨j - 1, Nat.lt_succ_self _⟩ = u₀ := by
            have hnot : ¬ (j - 1) < j - 1 := lt_irrefl _
            dsimp [vs_gap]; simp only [hnot, ↓reduceDIte]
          rwa [h0, hl] at hch
        rcases hgap_has with ⟨idx, hidx, hval⟩
        have hcons : ∃ tl, List.ofFn es_gap = es_gap ⟨0, by omega⟩ :: tl := by
          have hne : List.ofFn es_gap ≠ [] := by
            intro h0; have := congrArg List.length h0; simp at this; omega
          rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hEq⟩
          have hhd : hd = es_gap ⟨0, by omega⟩ := by
            have h0 := congrArg (fun l => l[0]?) hEq
            simp [show 0 < j - 1 by omega] at h0; exact h0.symm
          exact ⟨tl, hhd ▸ hEq⟩
        rcases hcons with ⟨tl_gap, hcons⟩
        have ha'L : a' ∈ L' e₀ := by
          have h0 := (hcyc'M ⟨0, by omega⟩).1
          have hev0 : Even (0 : ℕ) := Even.zero
          simpa [e₀, hev0] using h0
        have hb'L : b' ∈ L' (es_gap ⟨0, by omega⟩) := by
          have h1 := (hcyc'M ⟨1, by omega⟩).1
          simpa [es_gap] using h1
        have hes_gap_col : ∀ t : Fin (j - 1),
            Φ (es_gap t) = some (if Even t.1 then b' else a') := by
          intro t
          dsimp [es_gap]
          rw [hcyc'_col ⟨t.1 + 1, by omega⟩]
          congr 1
          have hpar : Even (t.1 + 1) ↔ ¬ Even t.1 := Nat.even_add_one
          by_cases ht : Even t.1
          · have hnt : ¬ Even (t.1 + 1) := fun h => (hpar.1 h) ht
            simp [ht, hnt]
          · have hnt : Even (t.1 + 1) := hpar.2 ht
            simp [ht, hnt]
        have hes_gap_inj : Function.Injective es_gap := fun a b hab =>
          Fin.ext (by have := congrArg Fin.val (cyc'.es_inj hab); dsimp only at this; omega)
        let newSet := insert ⟨(e₀, a'), ha'L⟩ (hyperAltListSet L' (List.ofFn es_gap) b' a')
        have hnew_sub : newSet ⊆ M ω := by
          refine Finset.insert_subset ?_ (hyperAltListSet_ofFn_subset_M H L' hMmatch es_gap b' a' hes_gap_col)
          have h0 := (hcyc'M ⟨0, by omega⟩).2
          have hev0 : Even (0 : ℕ) := Even.zero
          convert h0 using 1
          apply Subtype.ext; exact Prod.ext rfl (by simp [hev0])
        have hnew_disj : Disjoint st.1 newSet := by
          rw [Finset.disjoint_right]
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · intro hmem
            have h0 := hdisj_all ⟨0, by omega⟩
            apply h0
            convert hmem using 1
            apply Subtype.ext; exact Prod.ext rfl (by simp [Even.zero])
          · have hxe := hyperAltListSet_mem_edges L' hx'
            rw [List.mem_ofFn] at hxe
            rcases hxe with ⟨t, hte⟩
            intro hmem
            have hxM := hFM hmem
            have ht_eq : x = ⟨(cyc'.es ⟨t.1 + 1, by omega⟩, if Even (t.1 + 1) then a' else b'),
                (hcyc'M ⟨t.1 + 1, by omega⟩).1⟩ := by
              have hcolx : Φ x.1.1 = some x.1.2 :=
                (hyperColoringOf_eq_some_iff H L' hMmatch).2 ⟨x.2, hxM⟩
              have hcolt := hcyc'_col ⟨t.1 + 1, by omega⟩
              dsimp [es_gap] at hte
              rw [hte] at hcolt
              have hceq : x.1.2 = if Even (t.1 + 1) then a' else b' :=
                Option.some.inj (hcolx.symm.trans hcolt)
              apply Subtype.ext; exact Prod.ext hte.symm hceq
            exact hdisj_all ⟨t.1 + 1, by omega⟩ (ht_eq ▸ hmem)
        have h0_notin : ⟨(e₀, a'), ha'L⟩ ∉ hyperAltListSet L' (List.ofFn es_gap) b' a' := by
          intro hmem
          have hxe := hyperAltListSet_mem_edges L' hmem
          rw [List.mem_ofFn] at hxe
          rcases hxe with ⟨t, hte⟩
          have := congrArg Fin.val (cyc'.es_inj hte); dsimp only at this; omega
        have hnew_card : newSet.card = j := by
          rw [Finset.card_insert_of_notMem h0_notin,
            hyperAltListSet_ofFn_card_eq H L' hMmatch es_gap hes_gap_inj b' a' hes_gap_col]
          omega
        have hdiff : (st.1 ∪ newSet).card - st.1.card = j := by
          rw [card_union_sub_eq_of_disjoint hnew_disj, hnew_card]
        refine ⟨(st.1 ∪ newSet, insert a' (insert b' st.2)), ?_,
          Finset.union_subset hFM hnew_sub, Finset.empty_subset _⟩
        refine Family.has_append_left ?_
        dsimp [extDisj]
        refine Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hgj, hjL⟩, heven_j⟩) ?_
        refine Family.has_branch _ _ he₀_at ?_
        refine Family.has_branch _ _ hu₀ ?_
        refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hu01, hu₁⟩) ?_
        refine Family.has_branch _ _ hidx ?_
        rw [hval, hcons]
        refine Family.has_branch _ _ ha'L ?_
        refine Family.has_branch _ _ hb'L ?_
        simp only [ha'L, ↓reduceDIte]
        rw [← hcons]
        refine Family.has_guard ⟨hab', hdiff⟩ ?_
        rw [hp_ab]
        exact Family.has_one _
      · -- Case 2: `shared.Nonempty` → all shared pins have the same remembered color `cOld ∈ st.2`!
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.2 hsh0
        let b := shared.card
        have hb1 : 1 ≤ b := Finset.one_le_card.2 ⟨s₀, hs₀⟩
        let cyc' := bergeCycleRotate H cyc s₀
        let cOld := if Even s₀.1 then c₁ else c₂
        let cNew := if Even s₀.1 then c₂ else c₁
        have hcne : cOld ≠ cNew := by dsimp [cOld, cNew]; split_ifs; exact hc12; exact hc12.symm
        have hp_on : (min cOld cNew, max cOld cNew) = p := by
          rw [hp_eq]; dsimp [cOld, cNew]; split_ifs
          · rfl
          · exact min_max_pair_comm c₂ c₁
        have hcOld_mem : cOld ∈ st.2 := hFcol (fAssign s₀) (Finset.mem_filter.1 hs₀).2
        have hcNew_not : cNew ∉ st.2 := by
          intro hmem
          apply hpFresh
          rw [← hp_on]
          rcases le_total cOld cNew with h | h
          · rw [min_eq_left h, max_eq_right h]; exact ⟨hcOld_mem, hmem⟩
          · rw [min_eq_right h, max_eq_left h]; exact ⟨hmem, hcOld_mem⟩
        have hcyc'_col : ∀ i : Fin j, Φ (cyc'.es i) = some (if Even i.1 then cOld else cNew) := by
          intro i
          dsimp [cyc', bergeCycleRotate]
          rw [hcol ⟨(s₀.1 + i.1) % j, _⟩]
          dsimp [cOld, cNew]
          exact congrArg some (alt_color_mod_shift heven_j s₀.1 i.1 c₁ c₂)
        have hcyc'M : ∀ i : Fin j, ∃ h : (if Even i.1 then cOld else cNew) ∈ L' (cyc'.es i),
            ⟨(cyc'.es i, if Even i.1 then cOld else cNew), h⟩ ∈ M ω :=
          fun i => (hyperColoringOf_eq_some_iff H L' hMmatch).1 (hcyc'_col i)
        let f' : Fin j → HyperAssign L' := fun i =>
          ⟨(cyc'.es i, if Even i.1 then cOld else cNew), (hcyc'M i).1⟩
        let pinIdxs : Finset (Fin j) := Finset.univ.filter fun i => f' i ∈ st.1
        have hpin0 : (⟨0, by omega⟩ : Fin j) ∈ pinIdxs := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have hEq : f' ⟨0, by omega⟩ = fAssign s₀ := by
            apply Subtype.ext
            refine Prod.ext ?_ ?_
            · dsimp [f', fAssign, cyc', bergeCycleRotate]
              congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt s₀.2])
            · dsimp [f', fAssign, cOld]
          rw [hEq]; exact (Finset.mem_filter.1 hs₀).2
        -- Every `i ∈ pinIdxs` has `Even i.1` (because odd `i` has color `cNew ∉ st.2`)!
        have hpin_even : ∀ i ∈ pinIdxs, Even i.1 := by
          intro i hi
          have hmem : (f' i).1.2 ∈ st.2 := hFcol _ (Finset.mem_filter.1 hi).2
          dsimp [f'] at hmem
          by_contra hodd
          simp only [hodd, ↓reduceIte] at hmem
          exact hcNew_not hmem
        -- `pinIdxs.card = b` (rotation bijection) and `b ≤ j / 2` (all even!)
        have hpinCard : pinIdxs.card = b := by
          let rot : Fin j → Fin j := fun i => ⟨(s₀.1 + i.1) % j, Nat.mod_lt _ (by omega)⟩
          have hrot_inj : Function.Injective rot := by
            intro a c hac
            have hval := congrArg Fin.val hac; dsimp [rot] at hval
            have ha := a.2; have hc := c.2; have hs := s₀.2
            by_cases h1 : s₀.1 + a.1 < j <;> by_cases h2 : s₀.1 + c.1 < j
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; exact Fin.ext (by omega)
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt h2] at hval; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
              exact Fin.ext (by omega)
          have hbij : pinIdxs.image rot = shared := by
            ext k
            simp only [Finset.mem_image, pinIdxs, shared, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hEq : fAssign (rot i) = f' i := by
                apply Subtype.ext; exact Prod.ext rfl (alt_color_mod_shift heven_j s₀.1 i.1 c₁ c₂)
              rwa [hEq]
            · intro hk
              let i : Fin j := ⟨(k.1 + j - s₀.1) % j, Nat.mod_lt _ (by omega)⟩
              have hri : rot i = k := by
                apply Fin.ext; dsimp [rot, i]
                have hs := s₀.2; have hk2 := k.2
                by_cases hks : s₀.1 ≤ k.1
                · have h1 : (k.1 + j - s₀.1) % j = k.1 - s₀.1 := by
                    rw [show k.1 + j - s₀.1 = (k.1 - s₀.1) + j by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [h1, show s₀.1 + (k.1 - s₀.1) = k.1 by omega, Nat.mod_eq_of_lt hk2]
                · have h1 : (k.1 + j - s₀.1) % j = k.1 + j - s₀.1 := Nat.mod_eq_of_lt (by omega)
                  rw [h1, show s₀.1 + (k.1 + j - s₀.1) = k.1 + j by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hk2]
              have hEq : fAssign (rot i) = f' i := by
                apply Subtype.ext; exact Prod.ext rfl (alt_color_mod_shift heven_j s₀.1 i.1 c₁ c₂)
              exact ⟨i, hEq ▸ (hri.symm ▸ hk), hri⟩
          dsimp [b]
          rw [← hbij, Finset.card_image_of_injective _ hrot_inj]
        have hb_le : b ≤ j / 2 := by
          have hsub : pinIdxs ⊆ (Finset.univ : Finset (Fin (j / 2))).image (fun t => ⟨2 * t.1, by
              rcases heven_j with ⟨q, hq⟩; have := t.2; omega⟩) := by
            intro i hi
            rcases hpin_even i hi with ⟨q, hq⟩
            rcases heven_j with ⟨m', hm'⟩
            have hq_lt : q < j / 2 := by have := i.2; omega
            refine Finset.mem_image.2 ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
          calc b = pinIdxs.card := hpinCard.symm
            _ ≤ ((Finset.univ : Finset (Fin (j / 2))).image _).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin (j / 2))).card := Finset.card_image_le
            _ = j / 2 := by simp
        let pos := pinIdxs.orderEmbOfFin hpinCard
        have hpos0 : (pos ⟨0, by omega⟩).1 = 0 := by
          have hle : pos ⟨0, by omega⟩ ≤ ⟨0, by omega⟩ := by
            have hmem : (⟨0, by omega⟩ : Fin j) ∈ Set.range pos := by
              rw [Finset.range_orderEmbOfFin]; exact hpin0
            rcases hmem with ⟨t, ht⟩
            rw [← ht]
            exact pos.monotone (show (⟨0, by omega⟩ : Fin b) ≤ t from Nat.zero_le t.1)
          exact Nat.eq_zero_of_le_zero hle
        have hpos_ev : ∀ i : Fin b, Even (pos i).1 := fun i =>
          hpin_even (pos i) (Finset.orderEmbOfFin_mem pinIdxs hpinCard i)
        let ord : Fin b → HyperAssign L' := fun i => f' (pos i)
        have hord_mem : ord ∈ Fintype.piFinset (fun _ : Fin b => st.1) := by
          rw [Fintype.mem_piFinset]
          intro i
          exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem pinIdxs hpinCard i)).2
        have hord0_col : (ord ⟨0, by omega⟩).1.2 = cOld := by
          dsimp [ord, f']; rw [hpos0]; simp [Even.zero]
        let nextPosNat (i : Fin b) : ℕ :=
          if hi : i.1 + 1 < b then (pos ⟨i.1 + 1, hi⟩).1 else j
        have hpos_lt_next : ∀ i : Fin b, (pos i).1 < nextPosNat i := by
          intro i; dsimp [nextPosNat]; split_ifs with hi
          · exact pos.strictMono (show i < ⟨i.1 + 1, hi⟩ from by simp [Fin.lt_def])
          · exact (pos i).2
        let gl : Fin b → Fin j := fun i =>
          ⟨nextPosNat i - (pos i).1 - 1, by
            have := hpos_lt_next i; dsimp [nextPosNat] at this ⊢
            split_ifs at this ⊢ with hi
            · have := (pos ⟨i.1 + 1, hi⟩).2; omega
            · omega⟩
        have hgl_pos : ∀ i : Fin b, 1 ≤ (gl i).1 := by
          intro i
          have hlt := hpos_lt_next i
          have hev_next : Even (nextPosNat i) := by
            dsimp [nextPosNat]; split_ifs with hi
            · exact hpos_ev ⟨i.1 + 1, hi⟩
            · exact heven_j
          rcases hpos_ev i with ⟨q₁, hq₁⟩
          rcases hev_next with ⟨q₂, hq₂⟩
          dsimp [gl]; omega
        have hposOf_eq : ∀ i : Fin b, posOf b j gl i = (pos i).1 := by
          intro i
          have htele : ∀ t (ht : t < b),
              ∑ s ∈ Finset.univ.filter (fun s : Fin b => s.1 < t), ((gl s).1 + 1) =
                (pos ⟨t, ht⟩).1 := by
            intro t; induction t with
            | zero =>
              intro _
              have hempty : Finset.univ.filter (fun s : Fin b => s.1 < 0) = ∅ := by ext s; simp
              rw [hempty, Finset.sum_empty, hpos0]
            | succ t iht =>
              intro ht
              have hsplit : Finset.univ.filter (fun s : Fin b => s.1 < t + 1) =
                  insert ⟨t, by omega⟩ (Finset.univ.filter (fun s : Fin b => s.1 < t)) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              rw [hsplit, Finset.sum_insert (by simp), iht (by omega)]
              have hlt := hpos_lt_next ⟨t, by omega⟩
              dsimp [gl, nextPosNat] at hlt ⊢; simp only [ht, ↓reduceDIte] at hlt ⊢; omega
          exact htele i.1 i.2
        have hgl_sum : ∑ i : Fin b, (gl i).1 = j - b := by
          have htele : ∀ t (ht : t ≤ b),
              ∑ s ∈ Finset.univ.filter (fun s : Fin b => s.1 < t), ((gl s).1 + 1) =
                if htb : t < b then (pos ⟨t, htb⟩).1 else j := by
            intro t; induction t with
            | zero =>
              intro _
              have hempty : Finset.univ.filter (fun s : Fin b => s.1 < 0) = ∅ := by ext s; simp
              have hb0 : 0 < b := by omega
              rw [hempty, Finset.sum_empty]; simp only [hb0, ↓reduceDIte, hpos0]
            | succ t iht =>
              intro ht
              have hsplit : Finset.univ.filter (fun s : Fin b => s.1 < t + 1) =
                  insert ⟨t, by omega⟩ (Finset.univ.filter (fun s : Fin b => s.1 < t)) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              have htb : t < b := by omega
              rw [hsplit, Finset.sum_insert (by simp), iht (by omega)]
              simp only [htb, ↓reduceDIte]
              have hlt := hpos_lt_next ⟨t, by omega⟩
              dsimp [gl, nextPosNat] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
          have hall := htele b le_rfl
          have huniv : Finset.univ.filter (fun s : Fin b => s.1 < b) = Finset.univ := by ext s; simp
          have hbn : ¬ b < b := lt_irrefl b
          rw [huniv] at hall; simp only [hbn, ↓reduceDIte] at hall
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at hall
          omega
        let junc : Fin b → Fin n × Fin n := fun i =>
          (cyc'.vs (pos i), cyc'.vs ⟨((pos i).1 + 1) % j, Nat.mod_lt _ (by omega)⟩)
        have hjunc_mem : junc ∈ Fintype.piFinset (fun i : Fin b =>
            H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) := by
          rw [Fintype.mem_piFinset]; intro i
          exact Finset.mem_product.2 ⟨cyc'.inc_left (pos i), cyc'.inc_right (pos i)⟩
        have hgap_bound : ∀ (i : Fin b) (t : Fin (gl i).1), (pos i).1 + 1 + t.1 < j := by
          intro i t; have ht := t.2; have hlt := hpos_lt_next i
          dsimp [gl, nextPosNat] at ht hlt; split_ifs at ht hlt with hi
          · have hp := (pos ⟨i.1 + 1, hi⟩).2; omega
          · omega
        let segOf (i : Fin b) : List (Fin m) :=
          List.ofFn fun t : Fin (gl i).1 => cyc'.es ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩
        let fills : List (List (Fin m)) := List.ofFn segOf
        have hfills_has : (fillGapsFam H (specsOf b hb1 j ord gl junc)).Has fills := by
          have hgen : ∀ l : List (Fin b),
              (fillGapsFam H (l.map fun i =>
                ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1))).Has
                (l.map segOf) := by
            intro l; induction l with
            | nil => exact Family.has_one []
            | cons i tl ih =>
              simp only [List.map_cons, fillGapsFam]
              have hg0 : (gl i).1 ≠ 0 := by have := hgl_pos i; omega
              simp only [hg0, ↓reduceIte]
              have hlt := hpos_lt_next i
              let vs_g : Fin ((gl i).1 + 1) → Fin n := fun t =>
                cyc'.vs ⟨((pos i).1 + 1 + t.1) % j, Nat.mod_lt _ (by omega)⟩
              let es_g : Fin (gl i).1 → Fin m := fun t =>
                cyc'.es ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩
              have hseg_in : (gapSeqFam H (gl i).1 (junc i).2
                  (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1).Has (segOf i) := by
                have hch := gapSeqFam_has_of_chain H (hgl_pos i) vs_g es_g
                  (fun t => by
                    dsimp [vs_g]; intro heq
                    have hval := congrArg Fin.val (cyc'.vs_inj heq); dsimp only at hval
                    have hbound := hgap_bound i t
                    rw [Nat.mod_eq_of_lt hbound] at hval
                    by_cases hlast : (pos i).1 + 1 + (t.1 + 1) < j
                    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
                    · have hEqJ : (pos i).1 + 1 + (t.1 + 1) = j := by omega
                      rw [hEqJ, Nat.mod_self] at hval; omega)
                  (fun t => by
                    dsimp [vs_g, es_g]; have hbound := hgap_bound i t
                    convert cyc'.inc_left ⟨(pos i).1 + 1 + t.1, hbound⟩ using 2
                    exact Fin.ext (Nat.mod_eq_of_lt hbound))
                  (fun t => by
                    dsimp [vs_g, es_g]; have hbound := hgap_bound i t
                    convert cyc'.inc_right ⟨(pos i).1 + 1 + t.1, hbound⟩ using 2)
                have hv0 : vs_g 0 = (junc i).2 := by dsimp [vs_g, junc]
                have hvl : vs_g ⟨(gl i).1, Nat.lt_succ_self _⟩ =
                    (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1 := by
                  dsimp [vs_g, junc]; congr 1; apply Fin.ext; dsimp only
                  dsimp [gl, nextPosNat] at hlt ⊢; split_ifs at hlt ⊢ with hi
                  · have hmod1 : (i.1 + 1) % b = i.1 + 1 := Nat.mod_eq_of_lt hi
                    have hsum_eq : (pos i).1 + 1 + ((pos ⟨i.1 + 1, hi⟩).1 - (pos i).1 - 1) =
                        (pos ⟨i.1 + 1, hi⟩).1 := by omega
                    rw [hsum_eq, Nat.mod_eq_of_lt (pos ⟨i.1 + 1, hi⟩).2]
                    exact congrArg (fun z => (pos z).1) (Fin.ext hmod1.symm)
                  · have hmodb : (i.1 + 1) % b = 0 := by
                      have : i.1 + 1 = b := by omega
                      rw [this, Nat.mod_self]
                    have hsum_eq : (pos i).1 + 1 + (j - (pos i).1 - 1) = j := by omega
                    rw [hsum_eq, Nat.mod_self]
                    have hfin : (⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = ⟨0, by omega⟩ :=
                      Fin.ext hmodb
                    rw [hfin]; exact hpos0.symm
                rw [hv0, hvl] at hch; exact hch
              rcases hseg_in with ⟨idx', hidx', hval'⟩
              refine Family.has_branch _ _ hidx' ?_
              rw [hval']; exact Family.has_mapVal _ ih
          have hfin := hgen (List.finRange b)
          have h1 : specsOf b hb1 j ord gl junc = (List.finRange b).map fun i =>
              ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1) := by
            simp [specsOf, List.ofFn_eq_map]
          have h2 : fills = (List.finRange b).map segOf := by simp [fills, List.ofFn_eq_map]
          rw [h1, h2]; exact hfin
        rcases hfills_has with ⟨idx, hidx, hval_fills⟩
        -- Show `fills.flatten` starts with `cyc'.es 1`
        have hflat_cons : ∃ rest, fills.flatten = cyc'.es ⟨1, by omega⟩ :: rest := by
          have hne_f : fills ≠ [] := by
            intro h0; have := congrArg List.length h0; simp [fills] at this; omega
          rcases List.exists_cons_of_ne_nil hne_f with ⟨hd_f, tl_f, hEq_f⟩
          have hhd_f : hd_f = segOf ⟨0, by omega⟩ := by
            have h0 := congrArg (fun l => l[0]?) hEq_f
            simp [fills, show 0 < b by omega] at h0; exact h0.symm
          have hgl0 : 0 < (gl ⟨0, by omega⟩).1 := by have := hgl_pos ⟨0, by omega⟩; omega
          have hne_s : segOf ⟨0, by omega⟩ ≠ [] := by
            intro h0; have := congrArg List.length h0; simp [segOf] at this; omega
          rcases List.exists_cons_of_ne_nil hne_s with ⟨hd_s, tl_s, hEq_s⟩
          have hhd_s : hd_s = cyc'.es ⟨1, by omega⟩ := by
            have h0 := congrArg (fun l => l[0]?) hEq_s
            simp only [segOf, List.getElem?_ofFn, hgl0, ↓reduceDIte, List.getElem?_cons_zero,
              Option.some.injEq] at h0
            rw [← h0]; congr 1; apply Fin.ext; dsimp only; rw [hpos0]
          rw [hEq_f, hhd_f, hEq_s, hhd_s, List.flatten_cons, List.cons_append]
          exact ⟨tl_s ++ tl_f.flatten, rfl⟩
        rcases hflat_cons with ⟨rest_flat, hflat⟩
        have hcNewL : cNew ∈ L' (cyc'.es ⟨1, by omega⟩) := by
          simpa using (hcyc'M ⟨1, by omega⟩).1
        -- Show `gapSet` is exactly the `j - b` non-pinned assignments on `cyc'`
        let gapSet := buildGapSet b j gl fills cOld cNew
        have hgapSet_eq : gapSet = (Finset.univ \ pinIdxs).image f' := by
          have hgetD : ∀ i : Fin b, fills.getD i.1 [] = segOf i := fun i => by
            simp [fills, List.getD_eq_getElem?_getD, i.2]
          apply Finset.Subset.antisymm
          · refine Finset.biUnion_subset.2 fun i _ => ?_
            rw [hgetD i, hposOf_eq i]
            have hpe := hpos_ev i
            simp only [hpe, ↓reduceIte]
            refine hyperAltListSet_ofFn_subset L' _ cNew cOld fun t => ?_
            let kIdx : Fin j := ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩
            have hpar : (if Even kIdx.1 then cOld else cNew) = (if Even t.1 then cNew else cOld) := by
              rw [show kIdx.1 = ((pos i).1 + 1) + t.1 by rfl, alt_color_shift_add]
              have hodd : ¬ Even ((pos i).1 + 1) := by rw [Nat.even_add_one]; exact not_not.2 hpe
              simp [hodd]
            have hk_notpin : kIdx ∉ pinIdxs := by
              intro hmem
              have hk_lt : kIdx.1 < nextPosNat i := by
                have ht := t.2; dsimp [kIdx, gl] at ht ⊢; omega
              have hlt_pos : (pos i).1 < kIdx.1 := by dsimp [kIdx]; omega
              have hmem_range : kIdx ∈ Set.range pos := by rw [Finset.range_orderEmbOfFin]; exact hmem
              rcases hmem_range with ⟨ridx, hridx⟩
              have hir : i < ridx := by
                by_contra hle; push Not at hle
                have := pos.monotone hle; rw [hridx] at this; omega
              have hi1 : i.1 + 1 < b := by have := ridx.2; have : i.1 < ridx.1 := hir; omega
              have hle1 : (⟨i.1 + 1, hi1⟩ : Fin b) ≤ ridx := by
                change i.1 + 1 ≤ ridx.1; have : i.1 < ridx.1 := hir; omega
              have hpos_le := pos.monotone hle1
              rw [hridx] at hpos_le
              dsimp [nextPosNat] at hk_lt; simp only [hi1, ↓reduceDIte] at hk_lt
              change (pos ⟨i.1 + 1, hi1⟩).1 ≤ kIdx.1 at hpos_le
              omega
            refine ⟨hpar ▸ (hcyc'M kIdx).1, Finset.mem_image.2 ⟨kIdx, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_notpin⟩, ?_⟩⟩
            apply Subtype.ext; exact Prod.ext rfl hpar
          · intro y hy
            rcases Finset.mem_image.1 hy with ⟨kIdx, hkSdiff, rfl⟩
            have hk_notpin : kIdx ∉ pinIdxs := (Finset.mem_sdiff.1 hkSdiff).2
            have hne_le : (Finset.univ.filter fun i : Fin b => (pos i).1 ≤ kIdx.1).Nonempty :=
              ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hpos0]; exact Nat.zero_le _⟩⟩
            obtain ⟨i, himem, himax⟩ := Finset.exists_max_image _ (fun i : Fin b => i.1) hne_le
            have hle : (pos i).1 ≤ kIdx.1 := (Finset.mem_filter.1 himem).2
            have hlt : (pos i).1 < kIdx.1 := by
              refine lt_of_le_of_ne hle fun heq => hk_notpin ?_
              have hfin : pos i = kIdx := Fin.ext heq
              rw [← hfin]; exact Finset.orderEmbOfFin_mem pinIdxs hpinCard i
            have hk_lt_next : kIdx.1 < nextPosNat i := by
              dsimp [nextPosNat]; split_ifs with hi
              · by_contra hge; push Not at hge
                have hlm := himax ⟨i.1 + 1, hi⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
                dsimp only at hlm; omega
              · exact kIdx.2
            refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
            rw [hgetD i, hposOf_eq i]
            have hpe := hpos_ev i
            simp only [hpe, ↓reduceIte]
            let t : Fin (gl i).1 := ⟨kIdx.1 - (pos i).1 - 1, by dsimp [gl]; omega⟩
            have hkeq : (⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩ : Fin j) = kIdx :=
              Fin.ext (by dsimp [t]; omega)
            have hpar : (if Even kIdx.1 then cOld else cNew) = (if Even t.1 then cNew else cOld) := by
              have hk1 : kIdx.1 = ((pos i).1 + 1) + t.1 := by dsimp [t]; omega
              rw [hk1, alt_color_shift_add]
              have hodd : ¬ Even ((pos i).1 + 1) := by rw [Nat.even_add_one]; exact not_not.2 hpe
              simp [hodd]
            have hL_t : (if Even t.1 then cNew else cOld) ∈ L' (cyc'.es ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩) := by
              rw [hkeq, ← hpar]; exact (hcyc'M kIdx).1
            have hm := mem_hyperAltListSet_ofFn L'
              (fun q : Fin (gl i).1 => cyc'.es ⟨(pos i).1 + 1 + q.1, hgap_bound i q⟩)
              cNew cOld t hL_t
            convert hm using 1
            apply Subtype.ext; exact Prod.ext (congrArg cyc'.es hkeq.symm) hpar
        have hf'_inj : Function.Injective f' := fun a c hac =>
          cyc'.es_inj (congrArg (fun z => z.1.1) hac)
        have hgap_subM : gapSet ⊆ M ω := by
          rw [hgapSet_eq]; intro y hy
          rcases Finset.mem_image.1 hy with ⟨kIdx, _, rfl⟩
          exact (hcyc'M kIdx).2
        have hgap_disj : Disjoint st.1 gapSet := by
          rw [hgapSet_eq, Finset.disjoint_right]
          intro y hy hst1
          rcases Finset.mem_image.1 hy with ⟨kIdx, hkSdiff, rfl⟩
          exact (Finset.mem_sdiff.1 hkSdiff).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hst1⟩)
        have hgap_card : gapSet.card = j - b := by
          rw [hgapSet_eq, Finset.card_image_of_injective _ hf'_inj,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpinCard]
        have hdiff : (st.1 ∪ gapSet).card - st.1.card = j - b := by
          rw [card_union_sub_eq_of_disjoint hgap_disj, hgap_card]
        refine ⟨(st.1 ∪ gapSet, insert cNew st.2), ?_,
          Finset.union_subset hFM hgap_subM, Finset.empty_subset _⟩
        refine Family.has_append_right ?_
        dsimp [extShared]
        refine Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hgj, hjL⟩, heven_j⟩) ?_
        refine Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hb1, hb_le⟩) ?_
        simp only [hb1, ↓reduceDIte]
        refine Family.has_branch _ _ hord_mem ?_
        refine Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgl_sum, hgl_pos⟩) ?_
        refine Family.has_branch _ _ hjunc_mem ?_
        refine Family.has_branch _ _ hidx ?_
        rw [hval_fills, hflat]
        refine Family.has_branch _ _ hcNewL ?_
        simp only [hord0_col]
        refine Family.has_guard ⟨hcne, hdiff, hgap_card.le⟩ ?_
        rw [hp_on]
        exact Family.has_one _
    have hret_le := Family.card_le_eval_of_cover (ExtObj st) S_ret
      (fun st' => stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω)) hcov
    have hret_le' : (S_ret.card : ℝ) ≤ (Ext step st).eval (fun st' =>
        if stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) then 1 else 0) :=
      hret_le.trans (le_of_eq (Finset.sum_congr rfl fun idx _ => by
        dsimp [Ext, Family.mapVal]
        by_cases h : stF ((ExtObj st).value idx).1 ⊆ M ω ∧
            stH ((ExtObj st).value idx).1 ⊆ (hyperColorHost H L' g).vac (M ω) <;>
          simp [h]))
    have hcast : (S.card : ℝ) = (S_omit.card : ℝ) + (S_ret.card : ℝ) := by exact_mod_cast hS_split
    linarith
  -- Incremental weight bound for `Ext`
  let A₀ : ℝ :=
    ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
      lam ^ (g - 2) / (1 - lam)) * (D : ℝ) +
    2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 3
  have hExt_weight : ∀ step < k, ∀ st, Inv step st →
      (Ext step st).eval (fun st' =>
        pStar ^ ((stF st').card - (stF st).card) * (1 : ℝ) ^ ((stH st').card - (stH st).card)) ≤ A₀ := by
    intro step hstep st ⟨hFc, _, _⟩
    have hst1_le : st.1.card ≤ k * L := hFc.trans (Nat.mul_le_mul_right L hstep.le)
    simp only [one_pow, mul_one, Ext, Family.eval_mapVal, ExtObj, Family.eval_append]
    -- Part 1 weight: `extDisj st`
    have hW1 : (extDisj st).eval (fun q => pStar ^ ((stF q.1).card - st.1.card)) ≤
        ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
          lam ^ (g - 2) / (1 - lam)) * (D : ℝ) := by
      dsimp [extDisj]
      simp only [Family.eval_branch]
      have hterm_j : ∀ j ∈ (Finset.Icc g L).filter Even,
          ∑ e₀ ∈ edgesAt H v, ∑ u₀ ∈ H.verts e₀, ∑ u₁ ∈ (H.verts e₀).erase u₀,
            ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes,
              (let es_gap := (gapSeqFam H (j - 1) u₁ u₀).value idx
               match es_gap with
               | [] => Family.empty
               | e₁ :: _ =>
                 Family.branch (L' e₀) fun c₁ => Family.branch (L' e₁) fun c₂ =>
                   if hc1 : c₁ ∈ L' e₀ then
                     let F' := st.1 ∪ insert (⟨(e₀, c₁), hc1⟩ : HyperAssign L')
                       (hyperAltListSet L' es_gap c₂ c₁)
                     let C' := insert c₁ (insert c₂ st.2)
                     Family.guard (c₁ ≠ c₂ ∧ F'.card - st.1.card = j)
                       (Family.one ((F', C'), (min c₁ c₂, max c₁ c₂)))
                   else Family.empty).eval (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card)) ≤
          ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) * lam ^ (j - 2) := by
        intro j hj
        rcases Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1 with ⟨hgj, _⟩
        let fIdx : ∀ (e₀ : Fin m) (u₀ u₁ : Fin n), (gapSeqFam H (j - 1) u₁ u₀).Index → ℝ :=
          fun e₀ u₀ u₁ idx =>
            (let es_gap := (gapSeqFam H (j - 1) u₁ u₀).value idx
             match es_gap with
             | [] => Family.empty
             | e₁ :: _ =>
               Family.branch (L' e₀) fun c₁ => Family.branch (L' e₁) fun c₂ =>
                 if hc1 : c₁ ∈ L' e₀ then
                   let F' := st.1 ∪ insert (⟨(e₀, c₁), hc1⟩ : HyperAssign L')
                     (hyperAltListSet L' es_gap c₂ c₁)
                   let C' := insert c₁ (insert c₂ st.2)
                   Family.guard (c₁ ≠ c₂ ∧ F'.card - st.1.card = j)
                     (Family.one ((F', C'), (min c₁ c₂, max c₁ c₂)))
                 else Family.empty).eval (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card))
        have hinner : ∀ e₀ ∈ edgesAt H v, ∀ u₀ ∈ H.verts e₀, ∀ u₁ ∈ (H.verts e₀).erase u₀,
            ∀ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes,
              fIdx e₀ u₀ u₁ idx ≤ (Q : ℝ) ^ 2 * pStar ^ j := by
          intro e₀ _ u₀ _ u₁ _ idx _
          dsimp only [fIdx]
          cases hval : (gapSeqFam H (j - 1) u₁ u₀).value idx with
          | nil => simp only [Family.eval_empty]; positivity
          | cons e₁ tl =>
            simp only [Family.eval_branch]
            have hsub : ∀ c₁ ∈ L' e₀, ∀ c₂ ∈ L' e₁,
                (if hc1 : c₁ ∈ L' e₀ then
                  let F' := st.1 ∪ insert (⟨(e₀, c₁), hc1⟩ : HyperAssign L')
                    (hyperAltListSet L' (e₁ :: tl) c₂ c₁)
                  let C' := insert c₁ (insert c₂ st.2)
                  Family.guard (c₁ ≠ c₂ ∧ F'.card - st.1.card = j)
                    (Family.one ((F', C'), (min c₁ c₂, max c₁ c₂)))
                else Family.empty).eval (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card)) ≤
                pStar ^ j := by
              intro c₁ hc1 c₂ _
              simp only [hc1, ↓reduceDIte, Family.eval_guard, Family.eval_one]
              split_ifs with hg
              · rw [hg.2]
              · positivity
            calc ∑ c₁ ∈ L' e₀, ∑ c₂ ∈ L' e₁, _
                ≤ ∑ _c₁ ∈ L' e₀, ∑ _c₂ ∈ L' e₁, pStar ^ j :=
                  Finset.sum_le_sum fun c₁ hc1 => Finset.sum_le_sum fun c₂ hc2 => hsub c₁ hc1 c₂ hc2
              _ = ((L' e₀).card : ℝ) * (((L' e₁).card : ℝ) * pStar ^ j) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Q : ℝ) * ((Q : ℝ) * pStar ^ j) := by
                  refine mul_le_mul (by exact_mod_cast hQ e₀)
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ e₁) (by positivity))
                    (by positivity) (Nat.cast_nonneg _)
              _ = (Q : ℝ) ^ 2 * pStar ^ j := by ring
        have hgap_sum : ∀ e₀ ∈ edgesAt H v, ∀ u₀ ∈ H.verts e₀, ∀ u₁ ∈ (H.verts e₀).erase u₀,
            ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, fIdx e₀ u₀ u₁ idx ≤
              ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ j) := by
          intro e₀ he₀ u₀ hu₀ u₁ hu₁
          calc ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, fIdx e₀ u₀ u₁ idx
              ≤ ∑ _idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, ((Q : ℝ) ^ 2 * pStar ^ j) :=
                Finset.sum_le_sum fun idx hidx => hinner e₀ he₀ u₀ hu₀ u₁ hu₁ idx hidx
            _ = (gapSeqFam H (j - 1) u₁ u₀).eval (fun _ => (1 : ℝ)) * ((Q : ℝ) ^ 2 * pStar ^ j) := by
                simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ j) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                simpa [show j - 1 - 1 = j - 2 by omega] using
                  gapSeqFam_eval_one_le H hdeg hcod (by omega : 1 ≤ j - 1) u₁ u₀
        have hB_nn : 0 ≤ ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ j) := by
          positivity
        calc ∑ e₀ ∈ edgesAt H v, ∑ u₀ ∈ H.verts e₀, ∑ u₁ ∈ (H.verts e₀).erase u₀,
              ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, fIdx e₀ u₀ u₁ idx
            ≤ ∑ e₀ ∈ edgesAt H v, ∑ u₀ ∈ H.verts e₀, ∑ _u₁ ∈ (H.verts e₀).erase u₀,
                (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ j)) :=
              Finset.sum_le_sum fun e₀ he₀ => Finset.sum_le_sum fun u₀ hu₀ =>
                Finset.sum_le_sum fun u₁ hu₁ => hgap_sum e₀ he₀ u₀ hu₀ u₁ hu₁
          _ = ((edgesAt H v).card : ℝ) * ((r : ℝ) * (((r - 1 : ℕ) : ℝ) *
                (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ j)))) := by
              have hcard_er : ∀ e₀ u₀, u₀ ∈ H.verts e₀ → ((H.verts e₀).erase u₀).card = r - 1 :=
                fun _ _ hu => card_verts_erase H hu
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl fun e₀ _ =>
                Finset.sum_congr rfl fun u₀ hu₀ => by rw [hcard_er e₀ u₀ hu₀]]
              simp only [Finset.sum_const, nsmul_eq_mul, H.unif]
          _ ≤ (D : ℝ) * ((r : ℝ) * (((r - 1 : ℕ) : ℝ) *
                (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) *
                  ((((r : ℝ) + 1) * (D : ℝ)) ^ 2 * pStar ^ j)))) := by
              have hQ2 : (Q : ℝ) ^ 2 ≤ (((r : ℝ) + 1) * (D : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hQC 2
              refine mul_le_mul (by exact_mod_cast hdeg v) ?_ (by positivity) (Nat.cast_nonneg _)
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ2 (by positivity))
                  (by positivity)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) *
                lam ^ (j - 2) * ρ ^ 2 := by
              have hj_eq : j = (j - 2) + 2 := by omega
              dsimp [pStar, lam]
              rw [hj_eq, pow_add (ρ / (D : ℝ)) (j - 2) 2, mul_pow, div_pow, div_pow, mul_pow, mul_pow]
              simp only [Nat.add_sub_cancel]
              field_simp [hDpos.ne']
          _ ≤ ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) *
                lam ^ (j - 2) := by
              have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ_le1
              exact mul_le_of_le_one_right (by positivity) hρ2
      calc ∑ j ∈ (Finset.Icc g L).filter Even, _
          ≤ ∑ j ∈ (Finset.Icc g L).filter Even,
              (((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) * lam ^ (j - 2)) :=
            Finset.sum_le_sum hterm_j
        _ ≤ ∑ j ∈ Finset.Icc g L,
              (((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) * lam ^ (j - 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) *
              ∑ j ∈ Finset.Icc g L, lam ^ (j - 2) := by rw [← Finset.mul_sum]
        _ ≤ ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ)) *
              (lam ^ (g - 2) / (1 - lam)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hshift : ∑ j ∈ Finset.Icc g L, lam ^ (j - 2) =
                ∑ i ∈ Finset.Icc (g - 2) (L - 2), lam ^ i := by
              refine Finset.sum_nbij (fun j => j - 2) ?_ ?_ ?_ ?_
              · intro j hj; rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
              · intro j₁ hj₁ j₂ hj₂ hEq; rcases Finset.mem_Icc.1 hj₁ with ⟨h1, _⟩
                rcases Finset.mem_Icc.1 hj₂ with ⟨h2, _⟩; dsimp only at hEq; omega
              · intro i hi; rcases Finset.mem_Icc.1 hi with ⟨h1, h2⟩
                exact ⟨i + 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
              · intro _ _; rfl
            rw [hshift]; exact sum_Icc_pow_le hlam0 hlam1 (g - 2) (L - 2)
        _ = ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
              lam ^ (g - 2) / (1 - lam)) * (D : ℝ) := by ring
    -- Part 2 weight: `extShared st`
    have hW2 : (extShared st).eval (fun q => pStar ^ ((stF q.1).card - st.1.card)) ≤
        2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 3 := by
      dsimp [extShared]
      simp only [Family.eval_branch]
      let qRatio : ℝ := (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * L : ℕ) : ℝ) * (L : ℝ) / (D : ℝ)
      have hqRatio_nn : 0 ≤ qRatio := by positivity
      have hqRatio_le : qRatio ≤ 1 / 2 := hratio
      let sharedLeaf (j b : ℕ) (hb : 1 ≤ b) (ord : Fin b → HyperAssign L')
          (gl : Fin b → Fin j) (junc : Fin b → Fin n × Fin n)
          (idx : (fillGapsFam H (specsOf b hb j ord gl junc)).Index) : ℝ :=
        (let fills := (fillGapsFam H (specsOf b hb j ord gl junc)).value idx
         let cOld := (ord ⟨0, by omega⟩).1.2
         match fills.flatten with
         | [] => Family.empty
         | e₁ :: _ =>
           Family.branch (L' e₁) fun cNew =>
             let gapSet := buildGapSet b j gl fills cOld cNew
             let F' := st.1 ∪ gapSet
             let C' := insert cNew st.2
             Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = j - b ∧ gapSet.card ≤ j - b)
               (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))).eval
          (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card))
      have hterm_jb : ∀ j ∈ (Finset.Icc g L).filter Even, ∀ b ∈ Finset.Icc 1 (j / 2),
          (if hb : 1 ≤ b then
            Family.branch (Fintype.piFinset fun _ : Fin b => st.1) fun ord =>
            Family.branch (Finset.univ.filter fun gl : Fin b → Fin j =>
              ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1) fun gl =>
            Family.branch (Fintype.piFinset fun i : Fin b =>
              H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) fun junc =>
            Family.branch (fillGapsFam H (specsOf b hb j ord gl junc)).nodes fun idx =>
              let fills := (fillGapsFam H (specsOf b hb j ord gl junc)).value idx
              let cOld := (ord ⟨0, by omega⟩).1.2
              match fills.flatten with
              | [] => Family.empty
              | e₁ :: _ =>
                Family.branch (L' e₁) fun cNew =>
                  let gapSet := buildGapSet b j gl fills cOld cNew
                  let F' := st.1 ∪ gapSet
                  let C' := insert cNew st.2
                  Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = j - b ∧ gapSet.card ≤ j - b)
                    (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
          else Family.empty).eval
            (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card)) ≤
          (((r : ℝ) + 1) * (D : ℝ)) * qRatio ^ b := by
        intro j hj b hbIcc
        rcases Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1 with ⟨hgj, hjL⟩
        rcases Finset.mem_Icc.1 hbIcc with ⟨hb1, hb_half⟩
        simp only [hb1, ↓reduceDIte, Family.eval_branch]
        have hsum_specs : ∀ ord gl junc, sumGapLen (specsOf b hb1 j ord gl junc) = ∑ i : Fin b, (gl i).1 := by
          intro ord gl junc
          have hgen : ∀ l : List (Fin b),
              sumGapLen (l.map fun i => ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)) =
                (l.map fun i => (gl i).1).sum := by
            intro l; induction l with
            | nil => rfl
            | cons i tl ih => simp [sumGapLen, ih]
          have hsp : specsOf b hb1 j ord gl junc =
              (List.finRange b).map (fun i => ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)) :=
            List.ofFn_eq_map
          rw [hsp, hgen, ← Fin.sum_univ_def]
        have hpos_specs : ∀ ord gl junc, (∀ i : Fin b, 1 ≤ (gl i).1) →
            posGapCount (specsOf b hb1 j ord gl junc) = b := by
          intro ord gl junc hpos
          have hgen : ∀ l : List (Fin b),
              posGapCount (l.map fun i => ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)) =
                l.length := by
            intro l; induction l with
            | nil => rfl
            | cons i tl ih =>
              have hne : (gl i).1 ≠ 0 := by have := hpos i; omega
              simp [posGapCount, hne, ih]; omega
          have hsp : specsOf b hb1 j ord gl junc =
              (List.finRange b).map (fun i => ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)) :=
            List.ofFn_eq_map
          rw [hsp, hgen, List.length_finRange]
        have hfill_bound : ∀ ord gl, ∑ i : Fin b, (gl i).1 = j - b → (∀ i : Fin b, 1 ≤ (gl i).1) →
            ∀ junc,
              ∑ idx ∈ (fillGapsFam H (specsOf b hb1 j ord gl junc)).nodes,
                sharedLeaf j b hb1 ord gl junc idx ≤
              (m₀ : ℝ) ^ b * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2 * b) * ((Q : ℝ) * pStar ^ (j - b)) := by
          intro ord gl hsum hpos junc
          have hstep : ∀ idx ∈ (fillGapsFam H (specsOf b hb1 j ord gl junc)).nodes,
              sharedLeaf j b hb1 ord gl junc idx ≤ (Q : ℝ) * pStar ^ (j - b) := by
            intro idx _
            dsimp only [sharedLeaf]
            cases ((fillGapsFam H (specsOf b hb1 j ord gl junc)).value idx).flatten with
            | nil => simp only [Family.eval_empty]; positivity
            | cons e₁ _ =>
              simp only [Family.eval_branch, Family.eval_guard, Family.eval_one]
              calc ∑ cNew ∈ L' e₁, _
                  ≤ ∑ _cNew ∈ L' e₁, pStar ^ (j - b) := Finset.sum_le_sum fun cNew _ => by
                    split_ifs with hg
                    · rw [hg.2.1]
                    · positivity
                _ = ((L' e₁).card : ℝ) * pStar ^ (j - b) := by simp
                _ ≤ (Q : ℝ) * pStar ^ (j - b) := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ e₁) (by positivity)
          calc ∑ idx ∈ (fillGapsFam H (specsOf b hb1 j ord gl junc)).nodes,
                sharedLeaf j b hb1 ord gl junc idx
              ≤ ∑ _idx ∈ (fillGapsFam H (specsOf b hb1 j ord gl junc)).nodes, ((Q : ℝ) * pStar ^ (j - b)) :=
                Finset.sum_le_sum hstep
            _ = (fillGapsFam H (specsOf b hb1 j ord gl junc)).eval (fun _ => (1 : ℝ)) *
                  ((Q : ℝ) * pStar ^ (j - b)) := by
                simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((m₀ : ℝ) ^ b * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2 * b)) *
                  ((Q : ℝ) * pStar ^ (j - b)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hf := fillGapsFam_eval_one_le H hdeg hcod (specsOf b hb1 j ord gl junc)
                rw [hsum_specs ord gl junc, hpos_specs ord gl junc hpos, hsum,
                  show j - b - b = j - 2 * b by omega] at hf
                exact hf
        let innerB : ℝ := (m₀ : ℝ) ^ b * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2 * b) * ((Q : ℝ) * pStar ^ (j - b))
        have hinnerB_nn : 0 ≤ innerB := by dsimp [innerB]; positivity
        have hcard_junc : ∀ ord : Fin b → HyperAssign L',
            (Fintype.piFinset fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1).card =
              (r ^ 2) ^ b := by
          intro ord
          rw [Fintype.card_piFinset]
          simp only [Finset.card_product, H.unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq]
        have hcard_gl : (Finset.univ.filter fun gl : Fin b → Fin j =>
            ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1).card ≤ L ^ b := by
          calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin b → Fin j)).card := Finset.card_filter_le _ _
            _ = j ^ b := by simp
            _ ≤ L ^ b := Nat.pow_le_pow_left hjL b
        have hcard_ord : (Fintype.piFinset fun _ : Fin b => st.1).card ≤ (k * L) ^ b := by
          rw [Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.pow_le_pow_left hst1_le b
        calc ∑ ord ∈ Fintype.piFinset (fun _ : Fin b => st.1),
              ∑ gl ∈ Finset.univ.filter (fun gl : Fin b → Fin j =>
                ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1),
              ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
              ∑ idx ∈ (fillGapsFam H (specsOf b hb1 j ord gl junc)).nodes,
                sharedLeaf j b hb1 ord gl junc idx
            ≤ ∑ ord ∈ Fintype.piFinset (fun _ : Fin b => st.1),
              ∑ _gl ∈ Finset.univ.filter (fun gl : Fin b → Fin j =>
                ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1),
              ∑ _junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
                innerB :=
              Finset.sum_le_sum fun ord _ => Finset.sum_le_sum fun gl hgl =>
                Finset.sum_le_sum fun junc _ =>
                  hfill_bound ord gl (Finset.mem_filter.1 hgl).2.1 (Finset.mem_filter.1 hgl).2.2 junc
          _ ≤ (((k * L) ^ b : ℕ) : ℝ) * (((L ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) := by
              have hsc : ∀ ord : Fin b → HyperAssign L',
                  ∑ _gl ∈ Finset.univ.filter (fun gl : Fin b → Fin j =>
                    ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1),
                  ∑ _junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
                    innerB =
                  ((Finset.univ.filter (fun gl : Fin b → Fin j =>
                    ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1)).card : ℝ) *
                    ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB) := by
                intro ord; simp only [Finset.sum_const, nsmul_eq_mul, hcard_junc ord]
              rw [Finset.sum_congr rfl fun ord _ => hsc ord, Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul (by exact_mod_cast hcard_ord)
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_gl)
                  (mul_nonneg (Nat.cast_nonneg _) hinnerB_nn))
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hinnerB_nn))
                (Nat.cast_nonneg _)
          _ ≤ (((r : ℝ) + 1) * (D : ℝ)) * qRatio ^ b * (lam ^ (j - 2 * b) * ρ ^ b) := by
              have hQmul : (((k * L) ^ b : ℕ) : ℝ) * (((L ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) =
                  (Q : ℝ) * qRatio ^ b * (lam ^ (j - 2 * b) * ρ ^ b) := by
                dsimp [innerB, pStar, qRatio, lam]
                have hsplit : (ρ / (D : ℝ)) ^ (j - b) =
                    (ρ / (D : ℝ)) ^ (j - 2 * b) * (ρ / (D : ℝ)) ^ b := by
                  rw [← pow_add, show j - 2 * b + b = j - b by omega]
                push_cast
                rw [hsplit, div_pow, div_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
                field_simp [hDpos.ne']
                ring
              rw [hQmul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hQC (pow_nonneg hqRatio_nn b)) (by positivity)
          _ ≤ (((r : ℝ) + 1) * (D : ℝ)) * qRatio ^ b := by
              have hle1 : lam ^ (j - 2 * b) * ρ ^ b ≤ 1 :=
                (mul_le_of_le_one_left (pow_nonneg hρ0.le _) (pow_le_one₀ hlam0 hlam1.le)).trans
                  (pow_le_one₀ hρ0.le hρ_le1)
              exact mul_le_of_le_one_right (by positivity) hle1
      have hterm_j : ∀ j ∈ (Finset.Icc g L).filter Even,
          ∑ b ∈ Finset.Icc 1 (j / 2),
            (if hb : 1 ≤ b then
              Family.branch (Fintype.piFinset fun _ : Fin b => st.1) fun ord =>
              Family.branch (Finset.univ.filter fun gl : Fin b → Fin j =>
                ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1) fun gl =>
              Family.branch (Fintype.piFinset fun i : Fin b =>
                H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) fun junc =>
              Family.branch (fillGapsFam H (specsOf b hb j ord gl junc)).nodes fun idx =>
                let fills := (fillGapsFam H (specsOf b hb j ord gl junc)).value idx
                let cOld := (ord ⟨0, by omega⟩).1.2
                match fills.flatten with
                | [] => Family.empty
                | e₁ :: _ =>
                  Family.branch (L' e₁) fun cNew =>
                    let gapSet := buildGapSet b j gl fills cOld cNew
                    let F' := st.1 ∪ gapSet
                    let C' := insert cNew st.2
                    Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = j - b ∧ gapSet.card ≤ j - b)
                      (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
            else Family.empty).eval
              (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card)) ≤
            2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 2 := by
        intro j hj
        calc ∑ b ∈ Finset.Icc 1 (j / 2),
              (if hb : 1 ≤ b then
                Family.branch (Fintype.piFinset fun _ : Fin b => st.1) fun ord =>
                Family.branch (Finset.univ.filter fun gl : Fin b → Fin j =>
                  ∑ i : Fin b, (gl i).1 = j - b ∧ ∀ i : Fin b, 1 ≤ (gl i).1) fun gl =>
                Family.branch (Fintype.piFinset fun i : Fin b =>
                  H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) fun junc =>
                Family.branch (fillGapsFam H (specsOf b hb j ord gl junc)).nodes fun idx =>
                  let fills := (fillGapsFam H (specsOf b hb j ord gl junc)).value idx
                  let cOld := (ord ⟨0, by omega⟩).1.2
                  match fills.flatten with
                  | [] => Family.empty
                  | e₁ :: _ =>
                    Family.branch (L' e₁) fun cNew =>
                      let gapSet := buildGapSet b j gl fills cOld cNew
                      let F' := st.1 ∪ gapSet
                      let C' := insert cNew st.2
                      Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = j - b ∧ gapSet.card ≤ j - b)
                        (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
              else Family.empty).eval
                (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card))
            ≤ ∑ b ∈ Finset.Icc 1 (j / 2), ((((r : ℝ) + 1) * (D : ℝ)) * qRatio ^ b) :=
              Finset.sum_le_sum fun b hb => hterm_jb j hj b hb
          _ = (((r : ℝ) + 1) * (D : ℝ)) * ∑ b ∈ Finset.Icc 1 (j / 2), qRatio ^ b := by
              rw [← Finset.mul_sum]
          _ ≤ (((r : ℝ) + 1) * (D : ℝ)) * (qRatio ^ 1 / (1 - qRatio)) :=
              mul_le_mul_of_nonneg_left (sum_Icc_pow_le hqRatio_nn (by linarith) 1 (j / 2)) (by positivity)
          _ ≤ (((r : ℝ) + 1) * (D : ℝ)) * (2 * qRatio) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [pow_one, div_le_iff₀ (by linarith : 0 < 1 - qRatio)]
              nlinarith
          _ = 2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 2 := by
              dsimp [qRatio]; push_cast; field_simp [hDpos.ne']
      calc ∑ j ∈ (Finset.Icc g L).filter Even, ∑ b ∈ Finset.Icc 1 (j / 2), _
          ≤ ∑ _j ∈ (Finset.Icc g L).filter Even,
              (2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_j
        _ = (((Finset.Icc g L).filter Even).card : ℝ) *
              (2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : ((Finset.Icc g L).filter Even).card ≤ L := by
              calc ((Finset.Icc g L).filter Even).card ≤ (Finset.Icc g L).card := Finset.card_filter_le _ _
                _ = L + 1 - g := Nat.card_Icc g L
                _ ≤ L := by omega
            exact_mod_cast hc
        _ = 2 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * (k : ℝ) * (L : ℝ) ^ 3 := by ring
    exact add_le_add hW1 hW2
  -- Apply unified `moment_tail_of_expansion`!
  exact moment_tail_of_expansion μ M (fun ω => (hyperColorHost H L' g).vac (M ω))
    (fun ω => (hyperZPairs H g L (hyperColoringOf L' (M ω)) v).card)
    stF stH Inv hInv_mono (∅, ∅) rfl rfl ⟨by simp, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
    k hpStar_pos.le zero_le_one (by positivity) (by positivity) (mul_pos hz0 hDpos)
    (fun st hInv => by
      simp only [stF, stH, Finset.empty_subset, and_true, Finset.card_empty, pow_zero, mul_one]
      exact hjoint st.1 hInv.1)
    Ext hExt_inv hExt_cover hExt_weight (by dsimp [A₀]; linarith [hmain_ineq])

end HyperZPairsMoment

/-! ## Section 2: Path-Pair Moment Tail (`hyperPathPairs_tail_le`) -/

section HyperPathPairsMoment

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
  (L' : Fin m → Finset (Fin N))

set_option maxHeartbeats 800000 in
/-- **Hypergraph path-pair moment tail (`lem:counts` for `|P_v(nlen)|`)**:
For even `nlen ≥ 8` (in practice `nlen = L / 2`), under the unconditional joint bound `pStar^|F|`,
`Pr(201 * k^2 < |hyperPathPairs H nlen Φ v|) ≤ (10⁻¹)^k`. -/
theorem hyperPathPairs_tail_le
    {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (HyperAssign L'))
    {D Q m₀ g nlen k : ℕ} {ρ : ℝ}
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀)
    (hn8 : 8 ≤ nlen) (hne : Even nlen) (hk1 : 1 ≤ k)
    (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    (hQ : ∀ e : Fin m, (L' e).card ≤ Q)
    (hQC : (Q : ℝ) ≤ ((r : ℝ) + 1) * (D : ℝ))
    (hρ0 : 0 < ρ) (hlam1 : ((r - 1 : ℕ) : ℝ) * ρ < 1)
    (hcf : ∀ ω, (hyperColorHost H L' g).IsConflictFree (M ω))
    (hjoint : ∀ F : Finset (HyperAssign L'), F.card ≤ k * nlen →
      μ.probOf {ω | F ⊆ M ω} ≤ (ρ / (D : ℝ)) ^ F.card)
    (hratio : (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) / (D : ℝ) ≤ 1 / 2)
    (hdecay :
      let lam := ((r - 1 : ℕ) : ℝ) * ρ
      (((r : ℝ) + 1) * (D : ℝ)) ^ 2 * lam ^ (nlen - 1) +
        4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
          ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2) ≤ 1)
    (v : Fin n) :
    μ.probOf {ω | 201 * (k : ℝ) ^ 2 <
      ((hyperPathPairs H nlen (hyperColoringOf L' (M ω)) v).card : ℝ)} ≤
      (10 : ℝ)⁻¹ ^ k := by
  let pStar : ℝ := ρ / (D : ℝ)
  let lam : ℝ := ((r - 1 : ℕ) : ℝ) * ρ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
  have hpStar_pos : 0 < pStar := div_pos hρ0 hDpos
  have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlam0 : 0 ≤ lam := by positivity
  have hρ_le_lam : ρ ≤ lam := le_mul_of_one_le_left hρ0.le hr1_ge1
  have hρ_le1 : ρ ≤ 1 := hρ_le_lam.trans hlam1.le
  let State := Finset (HyperAssign L') × Finset (Fin N)
  let stF : State → Finset (HyperAssign L') := Prod.fst
  let stH : State → Finset (HyperRes n m N) := fun _ => ∅
  let Inv : ℕ → State → Prop := fun step st =>
    st.1.card ≤ step * nlen ∧ st.2.card ≤ 2 * step ∧ ∀ x ∈ st.1, x.1.2 ∈ st.2
  have hInv_mono : ∀ step st, Inv step st → Inv (step + 1) st := by
    intro step st ⟨h1, h2, h3⟩
    exact ⟨h1.trans (Nat.mul_le_mul_right nlen (Nat.le_succ step)), by omega, h3⟩
  -- Part 1 (`b_sh = 0`): disjoint open `nlen`-path starting from `v`
  let extDisj (st : State) : Family (State × (Fin N × Fin N)) :=
    Family.branch (openSeqFam H nlen v).nodes fun idx =>
      let es := (openSeqFam H nlen v).value idx
      match es with
      | e₀ :: e₁ :: _ =>
        Family.branch (L' e₀) fun c₁ =>
        Family.branch (L' e₁) fun c₂ =>
          let newSet := hyperAltListSet L' es c₁ c₂
          let F' := st.1 ∪ newSet
          let C' := insert c₁ (insert c₂ st.2)
          Family.guard (c₁ ≠ c₂ ∧ F'.card - st.1.card = nlen)
            (Family.one ((F', C'), (min c₁ c₂, max c₁ c₂)))
      | _ => Family.empty
  -- Part 2 (`1 ≤ b_sh ≤ nlen / 2`): shared pins all on the remembered color `cOld`
  let intSpecs (b : ℕ) (hb : 1 ≤ b) (ord : Fin b → HyperAssign L')
      (gl : Fin (b - 1) → Fin nlen) (junc : Fin b → Fin n × Fin n) : List (Fin n × Fin n × ℕ) :=
    List.ofFn fun i : Fin (b - 1) =>
      ((junc ⟨i.1, by omega⟩).2, (junc ⟨i.1 + 1, by omega⟩).1, (gl i).1)
  let pinPos (b : ℕ) (gL : Fin nlen) (gl : Fin (b - 1) → Fin nlen) (i : ℕ) : ℕ :=
    gL.1 + ∑ t ∈ Finset.univ.filter (fun t : Fin (b - 1) => t.1 < i), ((gl t).1 + 1)
  let buildPathGaps (b : ℕ) (gL : Fin nlen) (_gl : Fin (b - 1) → Fin nlen)
      (leftSeg : List (Fin m)) (intFills : List (List (Fin m))) (rightSeg : List (Fin m))
      (cOld cNew : Fin N) : Finset (HyperAssign L') :=
    let leftSet :=
      if Even gL.1 then hyperAltListSet L' leftSeg cOld cNew
      else hyperAltListSet L' leftSeg cNew cOld
    let intSet : Finset (HyperAssign L') := Finset.univ.biUnion fun i : Fin (b - 1) =>
      hyperAltListSet L' (intFills.getD i.1 []) cNew cOld
    let rightSet := hyperAltListSet L' rightSeg cNew cOld
    leftSet ∪ intSet ∪ rightSet
  let leftGapFam (gL : ℕ) (target : Fin n) : Family (List (Fin m)) :=
    if gL = 0 then Family.guard (v = target) (Family.one [])
    else gapSeqFam H gL v target
  let extShared (st : State) : Family (State × (Fin N × Fin N)) :=
    Family.branch (Finset.Icc 1 (nlen / 2)) fun b =>
      if hb : 1 ≤ b then
        Family.branch (Fintype.piFinset fun _ : Fin b => st.1) fun ord =>
        Family.branch (Finset.univ : Finset (Fin nlen)) fun gL =>
        Family.branch (Finset.univ.filter fun gl : Fin (b - 1) → Fin nlen =>
          gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1) fun gl =>
        Family.branch (Fintype.piFinset fun i : Fin b =>
          H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) fun junc =>
        let gR : ℕ := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
        Family.branch (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes fun iL =>
        Family.branch (fillGapsFam H (intSpecs b hb ord gl junc)).nodes fun iI =>
        Family.branch (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).nodes fun iR =>
          let leftSeg := (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).value iL
          let intFills := (fillGapsFam H (intSpecs b hb ord gl junc)).value iI
          let rightSeg := (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).value iR
          let cOld := (ord ⟨0, by omega⟩).1.2
          let allGap := leftSeg ++ intFills.flatten ++ rightSeg
          match allGap with
          | [] => Family.empty
          | e₁ :: _ =>
            -- Note: `e₁` may have color `cOld` (if `gL` is even ≥ 2) or `cNew`!
            -- Pick `cNew` from the first odd-relative-to-`cOld` edge in `allGap`, or simply
            -- from `L' e_first_new`: since `allGap` has length `nlen - b ≥ 4`, at least one of
            -- `e₁` or `e₂` has color `cNew`!
            match allGap with
            | e₁ :: e₂ :: _ =>
              Family.branch (L' e₁ ∪ L' e₂) fun cNew =>
                let gapSet := buildPathGaps b gL gl leftSeg intFills rightSeg cOld cNew
                let F' := st.1 ∪ gapSet
                let C' := insert cNew st.2
                Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = nlen - b ∧ gapSet.card ≤ nlen - b)
                  (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
            | _ => Family.empty
      else Family.empty
  let ExtObj (st : State) : Family (State × (Fin N × Fin N)) :=
    (extDisj st).append (extShared st)
  let Ext : ℕ → State → Family State := fun _ st => Family.mapVal Prod.fst (ExtObj st)
  -- Invariant preservation
  have hExt_inv : ∀ step < k, ∀ st, Inv step st → ∀ st', (Ext step st).Has st' →
      Inv (step + 1) st' ∧ stF st ⊆ stF st' ∧ stH st ⊆ stH st' := by
    intro step _ st ⟨hFc, hCc, hFcol⟩ st' hHas
    rw [Family.has_mapVal_iff] at hHas
    rcases hHas with ⟨⟨st'', p⟩, hObj, rfl⟩
    dsimp only
    rcases Family.has_append_iff.1 hObj with hD_has | hS_has
    · simp only [extDisj, Family.has_branch_iff] at hD_has
      rcases hD_has with ⟨idx, hidx, hmatch⟩
      have hlen : ((openSeqFam H nlen v).value idx).length = nlen :=
        openSeqFam_length H ⟨idx, hidx, rfl⟩
      generalize hes : (openSeqFam H nlen v).value idx = es at hmatch hlen
      cases es with
      | nil => exact (Family.has_empty_iff hmatch).elim
      | cons e₀ tl =>
        cases tl with
        | nil => exact (Family.has_empty_iff hmatch).elim
        | cons e₁ tl2 =>
          simp only [Family.has_branch_iff] at hmatch
          rcases hmatch with ⟨c₁, _, c₂, _, hguard⟩
          rcases Family.has_guard_iff.1 hguard with ⟨_, hone⟩
          rw [Family.has_one_iff] at hone
          have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
          refine ⟨⟨?_, ?_, ?_⟩, Finset.subset_union_left, Finset.Subset.rfl⟩
          · calc (st.1 ∪ hyperAltListSet L' (e₀ :: e₁ :: tl2) c₁ c₂).card
                ≤ st.1.card + (hyperAltListSet L' (e₀ :: e₁ :: tl2) c₁ c₂).card := Finset.card_union_le _ _
              _ ≤ step * nlen + nlen := Nat.add_le_add hFc
                  ((hyperAltListSet_card_le L' _ _ _).trans hlen.le)
              _ = (step + 1) * nlen := by ring
          · calc (insert c₁ (insert c₂ st.2)).card
                ≤ st.2.card + 2 := (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
              _ ≤ 2 * (step + 1) := by omega
          · intro x hx
            rcases Finset.mem_union.1 hx with hx1 | hx2
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hFcol x hx1))
            · rcases hyperAltListSet_mem_colors L' hx2 with hc | hc
              · rw [hc]; exact Finset.mem_insert_self _ _
              · rw [hc]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · simp only [extShared, Family.has_branch_iff] at hS_has
      rcases hS_has with ⟨b, _, hrest⟩
      split_ifs at hrest with hb
      · simp only [Family.has_branch_iff] at hrest
        rcases hrest with ⟨ord, hord, gL, _, gl, _, junc, _, iL, _, iI, _, iR, _, hmatch⟩
        set leftSeg := (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).value iL
        set intFills := (fillGapsFam H (intSpecs b hb ord gl junc)).value iI
        set rightSeg := (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
          (junc ⟨b - 1, by omega⟩).2).value iR
        set allGap := leftSeg ++ intFills.flatten ++ rightSeg
        cases hAG : allGap with
        | nil => rw [hAG] at hmatch; exact (Family.has_empty_iff hmatch).elim
        | cons e₁ tl =>
          rw [hAG] at hmatch
          cases tl with
          | nil => exact (Family.has_empty_iff hmatch).elim
          | cons e₂ tl2 =>
            simp only [Family.has_branch_iff] at hmatch
            rcases hmatch with ⟨cNew, _, hguard⟩
            rcases Family.has_guard_iff.1 hguard with ⟨⟨_, _, hgap_card⟩, hone⟩
            rw [Family.has_one_iff] at hone
            have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
            have hcOld_mem : (ord ⟨0, by omega⟩).1.2 ∈ st.2 :=
              hFcol _ ((Fintype.mem_piFinset.1 hord) ⟨0, by omega⟩)
            refine ⟨⟨?_, ?_, ?_⟩, Finset.subset_union_left, Finset.Subset.rfl⟩
            · calc (st.1 ∪ buildPathGaps b gL gl leftSeg intFills rightSeg (ord ⟨0, by omega⟩).1.2 cNew).card
                  ≤ st.1.card + (buildPathGaps b gL gl leftSeg intFills rightSeg (ord ⟨0, by omega⟩).1.2 cNew).card :=
                    Finset.card_union_le _ _
                _ ≤ step * nlen + (nlen - b) := Nat.add_le_add hFc hgap_card
                _ ≤ (step + 1) * nlen := by rw [Nat.add_mul, one_mul]; omega
            · calc (insert cNew st.2).card ≤ st.2.card + 1 := Finset.card_insert_le _ _
                _ ≤ 2 * (step + 1) := by omega
            · intro x hx
              rcases Finset.mem_union.1 hx with hx1 | hx2
              · exact Finset.mem_insert_of_mem (hFcol x hx1)
              · dsimp [buildPathGaps] at hx2
                rcases Finset.mem_union.1 hx2 with hx12 | hxR
                · rcases Finset.mem_union.1 hx12 with hxL | hxI
                  · split_ifs at hxL <;>
                    · rcases hyperAltListSet_mem_colors L' hxL with hc | hc <;>
                        (rw [hc]; first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem hcOld_mem)
                  · rcases Finset.mem_biUnion.1 hxI with ⟨i, _, hxi⟩
                    rcases hyperAltListSet_mem_colors L' hxi with hc | hc <;>
                      (rw [hc]; first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem hcOld_mem)
                · rcases hyperAltListSet_mem_colors L' hxR with hc | hc <;>
                    (rw [hc]; first | exact Finset.mem_insert_self _ _ | exact Finset.mem_insert_of_mem hcOld_mem)
      · exact (Family.has_empty_iff hrest).elim
  -- One-step cover
  have hExt_cover : ∀ step < k, ∀ st, Inv step st → ∀ ω,
      stF st ⊆ M ω → stH st ⊆ (hyperColorHost H L' g).vac (M ω) →
      ((hyperPathPairs H nlen (hyperColoringOf L' (M ω)) v).card : ℝ) ≤
        4 * (k : ℝ) ^ 2 +
          (Ext step st).eval (fun st' =>
            if stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) then 1 else 0) := by
    intro step _ st ⟨_, hCc, hFcol⟩ ω hFM _
    let Φ := hyperColoringOf L' (M ω)
    have hMmatch : (hyperColorHost H L' g).IsMatching (M ω) := (hcf ω).1
    let S := hyperPathPairs H nlen Φ v
    let S_omit := S.filter fun p => p.1 ∈ st.2 ∧ p.2 ∈ st.2
    let S_ret := S.filter fun p => ¬ (p.1 ∈ st.2 ∧ p.2 ∈ st.2)
    have hS_split : S.card = S_omit.card + S_ret.card := by
      have hu : S = S_omit ∪ S_ret := by
        ext p; simp only [S_omit, S_ret, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint S_omit S_ret := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      rw [hu, Finset.card_union_of_disjoint hd]
    have homit_le : (S_omit.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
      have hsub : S_omit ⊆ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ st.2 ∧ p.2 ∈ st.2) :=
        fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
      have h1 : S_omit.card ≤ st.2.card ^ 2 := (Finset.card_le_card hsub).trans (card_pairs_in_set_le st.2)
      have h2 : st.2.card ≤ 2 * k := by omega
      have h4 : (S_omit.card : ℝ) ≤ ((2 * k) ^ 2 : ℕ) := by exact_mod_cast (h1.trans (Nat.pow_le_pow_left h2 2))
      push_cast at h4; linarith
    have hcov : ∀ p ∈ S_ret, ∃ st', (ExtObj st).Has (st', p) ∧
        (stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpS, hpFresh⟩
      rcases (Finset.mem_filter.1 hpS).2 with ⟨_, P, c₁, c₂, hc12, hp_eq, hv0, hcol⟩
      have hPM : ∀ i : Fin nlen, ∃ h : (if Even i.1 then c₁ else c₂) ∈ L' (P.es i),
          ⟨(P.es i, if Even i.1 then c₁ else c₂), h⟩ ∈ M ω :=
        fun i => (hyperColoringOf_eq_some_iff H L' hMmatch).1 (hcol i)
      let fAssign : Fin nlen → HyperAssign L' := fun i =>
        ⟨(P.es i, if Even i.1 then c₁ else c₂), (hPM i).1⟩
      let shared : Finset (Fin nlen) := Finset.univ.filter fun i => fAssign i ∈ st.1
      by_cases hsh0 : shared = ∅
      · -- Case 1: disjoint from `st.1` → `extDisj st`
        have hopen_has : (openSeqFam H nlen v).Has (List.ofFn P.es) := by
          have h := openSeqFam_has_of_chain H P.vs P.es
            (fun i heq => by have := congrArg Fin.val (P.vs_inj heq); simp at this)
            P.inc_left P.inc_right
          rwa [hv0] at h
        rcases hopen_has with ⟨idx, hidx, hval⟩
        have hcons2 : ∃ tl, List.ofFn P.es = P.es ⟨0, by omega⟩ :: P.es ⟨1, by omega⟩ :: tl := by
          have hlen : (List.ofFn P.es).length = nlen := List.length_ofFn
          cases h0 : List.ofFn P.es with
          | nil => rw [h0] at hlen; simp at hlen; omega
          | cons a tl1 =>
            cases h1 : tl1 with
            | nil => rw [h0, h1] at hlen; simp at hlen; omega
            | cons b tl2 =>
              have ha : a = P.es ⟨0, by omega⟩ := by
                have := congrArg (fun l => l[0]?) h0; simp [show 0 < nlen by omega] at this; exact this.symm
              have hb : b = P.es ⟨1, by omega⟩ := by
                have := congrArg (fun l => l[1]?) (h1 ▸ h0); simp [show 1 < nlen by omega] at this; exact this.symm
              exact ⟨tl2, by rw [ha, hb]⟩
        rcases hcons2 with ⟨tl2, hcons2⟩
        have hc1L : c₁ ∈ L' (P.es ⟨0, by omega⟩) := by simpa [Even.zero] using (hPM ⟨0, by omega⟩).1
        have hc2L : c₂ ∈ L' (P.es ⟨1, by omega⟩) := by simpa using (hPM ⟨1, by omega⟩).1
        let newSet := hyperAltListSet L' (List.ofFn P.es) c₁ c₂
        have hnew_sub : newSet ⊆ M ω := hyperAltListSet_ofFn_subset_M H L' hMmatch P.es c₁ c₂ hcol
        have hnew_disj : Disjoint st.1 newSet := by
          rw [Finset.disjoint_right]
          intro x hx hst1
          have hxe := hyperAltListSet_mem_edges L' hx
          rw [List.mem_ofFn] at hxe
          rcases hxe with ⟨i, hie⟩
          have hxM := hFM hst1
          have hcolx : Φ x.1.1 = some x.1.2 := (hyperColoringOf_eq_some_iff H L' hMmatch).2 ⟨x.2, hxM⟩
          have hcoli := hcol i; rw [hie] at hcoli
          have hceq : x.1.2 = if Even i.1 then c₁ else c₂ := Option.some.inj (hcolx.symm.trans hcoli)
          have hEq : fAssign i = x := Subtype.ext (Prod.ext hie hceq.symm)
          have hin : i ∈ shared := Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq.symm ▸ hst1⟩
          rw [hsh0] at hin; exact Finset.notMem_empty _ hin
        have hdiff : (st.1 ∪ newSet).card - st.1.card = nlen := by
          rw [card_union_sub_eq_of_disjoint hnew_disj,
            hyperAltListSet_ofFn_card_eq H L' hMmatch P.es P.es_inj c₁ c₂ hcol]
        refine ⟨(st.1 ∪ newSet, insert c₁ (insert c₂ st.2)), ?_,
          Finset.union_subset hFM hnew_sub, Finset.empty_subset _⟩
        refine Family.has_append_left ?_
        dsimp [extDisj]
        refine Family.has_branch _ _ hidx ?_
        rw [hval, hcons2]
        refine Family.has_branch _ _ hc1L ?_
        refine Family.has_branch _ _ hc2L ?_
        rw [← hcons2]
        refine Family.has_guard ⟨hc12, hdiff⟩ ?_
        rw [← hp_eq]
        exact Family.has_one _
      · -- Case 2: `shared.Nonempty` → `extShared st`!
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.2 hsh0
        let b := shared.card
        have hb1 : 1 ≤ b := Finset.one_le_card.2 ⟨s₀, hs₀⟩
        let cOld := if Even s₀.1 then c₁ else c₂
        let cNew := if Even s₀.1 then c₂ else c₁
        have hcne : cOld ≠ cNew := by dsimp [cOld, cNew]; split_ifs; exact hc12; exact hc12.symm
        have hp_on : (min cOld cNew, max cOld cNew) = p := by
          rw [hp_eq]; dsimp [cOld, cNew]; split_ifs
          · rfl
          · exact min_max_pair_comm c₂ c₁
        have hcOld_mem : cOld ∈ st.2 := hFcol (fAssign s₀) (Finset.mem_filter.1 hs₀).2
        have hcNew_not : cNew ∉ st.2 := by
          intro hmem; apply hpFresh; rw [← hp_on]
          rcases le_total cOld cNew with h | h
          · rw [min_eq_left h, max_eq_right h]; exact ⟨hcOld_mem, hmem⟩
          · rw [min_eq_right h, max_eq_left h]; exact ⟨hmem, hcOld_mem⟩
        -- Every `i ∈ shared` has the SAME parity as `s₀`!
        have hsh_par : ∀ i ∈ shared, Even i.1 ↔ Even s₀.1 := by
          intro i hi
          have hmem : (fAssign i).1.2 ∈ st.2 := hFcol _ (Finset.mem_filter.1 hi).2
          dsimp [fAssign] at hmem
          dsimp [cNew] at hcNew_not
          by_cases hs : Even s₀.1 <;> by_cases hi' : Even i.1 <;> simp [hs, hi'] at hmem hcNew_not ⊢
          · exact (hcNew_not hmem).elim
          · exact (hcNew_not hmem).elim
        have hb_le : b ≤ nlen / 2 := by
          by_cases hs : Even s₀.1
          · have hsub : shared ⊆ (Finset.univ : Finset (Fin (nlen / 2))).image (fun t => ⟨2 * t.1, by
                rcases hne with ⟨q, hq⟩; have := t.2; omega⟩) := by
              intro i hi
              rcases (hsh_par i hi).2 hs with ⟨q, hq⟩
              rcases hne with ⟨m', hm'⟩
              have hq_lt : q < nlen / 2 := by have := i.2; omega
              exact Finset.mem_image.2 ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          · have hsub : shared ⊆ (Finset.univ : Finset (Fin (nlen / 2))).image (fun t => ⟨2 * t.1 + 1, by
                rcases hne with ⟨q, hq⟩; have := t.2; omega⟩) := by
              intro i hi
              have hodd : ¬ Even i.1 := fun h => hs ((hsh_par i hi).1 h)
              rw [Nat.not_even_iff_odd] at hodd
              rcases hodd with ⟨q, hq⟩
              rcases hne with ⟨m', hm'⟩
              have hq_lt : q < nlen / 2 := by have := i.2; omega
              exact Finset.mem_image.2 ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        let pos := shared.orderEmbOfFin (rfl : shared.card = b)
        let ord : Fin b → HyperAssign L' := fun i => fAssign (pos i)
        have hord_mem : ord ∈ Fintype.piFinset (fun _ : Fin b => st.1) := by
          rw [Fintype.mem_piFinset]; intro i
          exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem shared rfl i)).2
        have hord0_col : (ord ⟨0, by omega⟩).1.2 = cOld := by
          have h0in := Finset.orderEmbOfFin_mem shared rfl ⟨0, by omega⟩
          have hpar := hsh_par (pos ⟨0, by omega⟩) h0in
          dsimp [ord, fAssign, cOld]
          by_cases hs : Even s₀.1
          · simp [hs, hpar.2 hs]
          · have hn : ¬ Even (pos ⟨0, by omega⟩).1 := fun h => hs (hpar.1 h)
            simp [hs, hn]
        let gL : Fin nlen := pos ⟨0, by omega⟩
        let gl : Fin (b - 1) → Fin nlen := fun i =>
          ⟨(pos ⟨i.1 + 1, by omega⟩).1 - (pos ⟨i.1, by omega⟩).1 - 1, by
            have h1 := (pos ⟨i.1 + 1, by omega⟩).2; omega⟩
        have hgl_pos : ∀ i : Fin (b - 1), 1 ≤ (gl i).1 := by
          intro i
          have hlt : (pos ⟨i.1, by omega⟩).1 < (pos ⟨i.1 + 1, by omega⟩).1 :=
            pos.strictMono (show (⟨i.1, by omega⟩ : Fin b) < ⟨i.1 + 1, by omega⟩ from by simp [Fin.lt_def])
          have hp1 := hsh_par _ (Finset.orderEmbOfFin_mem shared rfl ⟨i.1, by omega⟩)
          have hp2 := hsh_par _ (Finset.orderEmbOfFin_mem shared rfl ⟨i.1 + 1, by omega⟩)
          have hsame : Even (pos ⟨i.1, by omega⟩).1 ↔ Even (pos ⟨i.1 + 1, by omega⟩).1 := hp1.trans hp2.symm
          by_cases he : Even (pos ⟨i.1, by omega⟩).1
          · have he2 := hsame.1 he
            rcases he with ⟨q₁, hq₁⟩; rcases he2 with ⟨q₂, hq₂⟩; dsimp [gl]; omega
          · have ho1 : Odd (pos ⟨i.1, by omega⟩).1 := Nat.not_even_iff_odd.1 he
            have ho2 : Odd (pos ⟨i.1 + 1, by omega⟩).1 := Nat.not_even_iff_odd.1 (fun h => he (hsame.2 h))
            rcases ho1 with ⟨q₁, hq₁⟩; rcases ho2 with ⟨q₂, hq₂⟩; dsimp [gl]; omega
        have hpinPos_eq : ∀ (i : ℕ) (hi : i < b), pinPos b gL gl i = (pos ⟨i, hi⟩).1 := by
          intro i; induction i with
          | zero =>
            intro _
            simp [pinPos, gL]
          | succ i ih =>
            intro hi
            have hsplit : Finset.univ.filter (fun t : Fin (b - 1) => t.1 < i + 1) =
                insert ⟨i, by omega⟩ (Finset.univ.filter (fun t : Fin (b - 1) => t.1 < i)) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            have hlt : (pos ⟨i, by omega⟩).1 < (pos ⟨i + 1, hi⟩).1 :=
              pos.strictMono (show (⟨i, by omega⟩ : Fin b) < ⟨i + 1, hi⟩ from by simp [Fin.lt_def])
            dsimp [pinPos]
            rw [hsplit, Finset.sum_insert (by simp)]
            have hprev := ih (by omega)
            dsimp [pinPos] at hprev
            have hgli : (gl ⟨i, by omega⟩).1 = (pos ⟨i + 1, hi⟩).1 - (pos ⟨i, by omega⟩).1 - 1 := rfl
            omega
        have hgl_sum_le : gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b := by
          have hlast := hpinPos_eq (b - 1) (by omega)
          have huniv : Finset.univ.filter (fun t : Fin (b - 1) => t.1 < b - 1) = Finset.univ := by ext t; simp
          dsimp [pinPos] at hlast
          rw [huniv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at hlast
          have hlt := (pos ⟨b - 1, by omega⟩).2
          omega
        let gR : ℕ := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
        have hgR_eq : gR = nlen - 1 - (pos ⟨b - 1, by omega⟩).1 := by
          have hlast := hpinPos_eq (b - 1) (by omega)
          have huniv : Finset.univ.filter (fun t : Fin (b - 1) => t.1 < b - 1) = Finset.univ := by ext t; simp
          dsimp [pinPos] at hlast
          rw [huniv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at hlast
          dsimp [gR]; omega
        let junc : Fin b → Fin n × Fin n := fun i =>
          (P.vs (pos i).castSucc, P.vs (pos i).succ)
        have hjunc_mem : junc ∈ Fintype.piFinset (fun i : Fin b =>
            H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) := by
          rw [Fintype.mem_piFinset]; intro i
          exact Finset.mem_product.2 ⟨P.inc_left (pos i), P.inc_right (pos i)⟩
        -- Build left, internal, and right edge segments
        let leftSeg : List (Fin m) := List.ofFn fun t : Fin gL.1 => P.es ⟨t.1, by omega⟩
        have hleft_has : (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).Has leftSeg := by
          dsimp [leftGapFam]
          by_cases hg0 : gL.1 = 0
          · simp only [hg0, ↓reduceIte]
            have hseg : leftSeg = [] := by dsimp [leftSeg]; simp [hg0]
            rw [hseg]
            refine Family.has_guard ?_ (Family.has_one [])
            dsimp [junc]
            have h0 : (pos ⟨0, by omega⟩).castSucc = (0 : Fin (nlen + 1)) := Fin.ext (by
              simp [Fin.val_castSucc]; exact hg0)
            rw [h0, hv0]
          · simp only [hg0, ↓reduceIte]
            have hg1 : 1 ≤ gL.1 := Nat.pos_of_ne_zero hg0
            have hch := gapSeqFam_has_of_chain H hg1
              (fun t : Fin (gL.1 + 1) => P.vs ⟨t.1, by omega⟩)
              (fun t : Fin gL.1 => P.es ⟨t.1, by omega⟩)
              (fun t h => by have := congrArg Fin.val (P.vs_inj h); simp at this)
              (fun t => P.inc_left ⟨t.1, by omega⟩)
              (fun t => by have hr := P.inc_right ⟨t.1, by omega⟩; convert hr using 2; exact Fin.ext (by simp [Fin.val_succ]))
            have h0 : P.vs ⟨(0 : Fin (gL.1 + 1)).1, by omega⟩ = v := hv0
            have hl : P.vs ⟨gL.1, by omega⟩ = (junc ⟨0, by omega⟩).1 := by
              dsimp [junc, gL]; congr 1
            rwa [h0, hl] at hch
        rcases hleft_has with ⟨iL, hiL, hvalL⟩
        have hint_bound : ∀ (i : Fin (b - 1)) (t : Fin (gl i).1), (pos ⟨i.1, by omega⟩).1 + 1 + t.1 < nlen := by
          intro i t; have ht := t.2; have hp := (pos ⟨i.1 + 1, by omega⟩).2; dsimp [gl] at ht; omega
        let segInt (i : Fin (b - 1)) : List (Fin m) :=
          List.ofFn fun t : Fin (gl i).1 => P.es ⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩
        let intFills : List (List (Fin m)) := List.ofFn segInt
        have hint_has : (fillGapsFam H (intSpecs b hb1 ord gl junc)).Has intFills := by
          have hgen : ∀ l : List (Fin (b - 1)),
              (fillGapsFam H (l.map fun i =>
                ((junc ⟨i.1, by omega⟩).2, (junc ⟨i.1 + 1, by omega⟩).1, (gl i).1))).Has (l.map segInt) := by
            intro l; induction l with
            | nil => exact Family.has_one []
            | cons i tl ih =>
              simp only [List.map_cons, fillGapsFam]
              have hg0 : (gl i).1 ≠ 0 := by have := hgl_pos i; omega
              simp only [hg0, ↓reduceIte]
              have hlt : (pos ⟨i.1, by omega⟩).1 < (pos ⟨i.1 + 1, by omega⟩).1 :=
                pos.strictMono (show (⟨i.1, by omega⟩ : Fin b) < ⟨i.1 + 1, by omega⟩ from by simp [Fin.lt_def])
              have hseg : (gapSeqFam H (gl i).1 (junc ⟨i.1, by omega⟩).2 (junc ⟨i.1 + 1, by omega⟩).1).Has (segInt i) := by
                have hch := gapSeqFam_has_of_chain H (hgl_pos i)
                  (fun t : Fin ((gl i).1 + 1) => P.vs ⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, by
                    have ht := t.2; have hp := (pos ⟨i.1 + 1, by omega⟩).2; dsimp [gl] at ht; omega⟩)
                  (fun t : Fin (gl i).1 => P.es ⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩)
                  (fun t h => by have := congrArg Fin.val (P.vs_inj h); simp at this)
                  (fun t => P.inc_left ⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩)
                  (fun t => by
                    have hr := P.inc_right ⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩
                    convert hr using 2; exact Fin.ext (by simp [Fin.val_succ]; omega))
                have h0 : P.vs ⟨(pos ⟨i.1, by omega⟩).1 + 1 + (0 : Fin ((gl i).1 + 1)).1, by
                    have := (pos ⟨i.1 + 1, by omega⟩).2; dsimp [gl]; omega⟩ = (junc ⟨i.1, by omega⟩).2 := by
                  dsimp [junc]; congr 1
                have hl : P.vs ⟨(pos ⟨i.1, by omega⟩).1 + 1 + (gl i).1, by
                    have := (pos ⟨i.1 + 1, by omega⟩).2; dsimp [gl]; omega⟩ = (junc ⟨i.1 + 1, by omega⟩).1 := by
                  dsimp [junc, gl]; congr 1; exact Fin.ext (by simp [Fin.val_castSucc]; omega)
                rwa [h0, hl] at hch
              rcases hseg with ⟨idx', hidx', hval'⟩
              refine Family.has_branch _ _ hidx' ?_
              rw [hval']; exact Family.has_mapVal _ ih
          have hfin := hgen (List.finRange (b - 1))
          have h1 : intSpecs b hb1 ord gl junc = (List.finRange (b - 1)).map
              (fun i : Fin (b - 1) => ((junc ⟨i.1, by omega⟩).2, (junc ⟨i.1 + 1, by omega⟩).1, (gl i).1)) := by
            simp [intSpecs, List.ofFn_eq_map]
          have h2 : intFills = (List.finRange (b - 1)).map segInt := by simp [intFills, List.ofFn_eq_map]
          rw [h1, h2]; exact hfin
        rcases hint_has with ⟨iI, hiI, hvalI⟩
        let rightSeg : List (Fin m) := List.ofFn fun t : Fin gR =>
          P.es ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩
        have hright_has : (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).Has rightSeg := by
          have hch := openSeqFam_has_of_chain H
            (fun t : Fin (gR + 1) => P.vs ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩)
            (fun t : Fin gR => P.es ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩)
            (fun t h => by have := congrArg Fin.val (P.vs_inj h); simp at this)
            (fun t => P.inc_left ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩)
            (fun t => by
              have hr := P.inc_right ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩
              convert hr using 2; exact Fin.ext (by simp [Fin.val_succ]; omega))
          have h0 : P.vs ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + (0 : Fin (gR + 1)).1, by omega⟩ = (junc ⟨b - 1, by omega⟩).2 := by
            dsimp [junc]; congr 1
          rwa [h0] at hch
        rcases hright_has with ⟨iR, hiR, hvalR⟩
        -- Show `allGap := leftSeg ++ intFills.flatten ++ rightSeg` has length `nlen - b ≥ 4` and its first 2 edges include one of color `cNew`!
        let allGap := leftSeg ++ intFills.flatten ++ rightSeg
        have hallGap_len : allGap.length = nlen - b := by
          have hint_len : intFills.flatten.length = ∑ i : Fin (b - 1), (gl i).1 := by
            have hgen : ∀ l : List (Fin (b - 1)), (l.map segInt).flatten.length = (l.map fun i => (gl i).1).sum := by
              intro l; induction l with
              | nil => rfl
              | cons i tl ih => simp [segInt, ih]
            rw [show intFills = (List.finRange (b - 1)).map segInt by simp [intFills, List.ofFn_eq_map],
              hgen, ← Fin.sum_univ_def]
          simp only [allGap, List.length_append, leftSeg, rightSeg, List.length_ofFn, hint_len]
          dsimp [gR]; omega
        -- Every element of `allGap` is `P.es k` for some `k ∉ shared`, and `buildPathGaps = (univ \ shared).image fAssign`
        have hgapSet_eq : buildPathGaps b gL gl leftSeg intFills rightSeg cOld cNew =
            (Finset.univ \ shared).image fAssign := by
          have hgetD : ∀ i : Fin (b - 1), intFills.getD i.1 [] = segInt i := fun i => by
            simp [intFills, List.getD_eq_getElem?_getD, i.2]
          have hpar_gL : Even gL.1 ↔ Even s₀.1 := hsh_par gL (Finset.orderEmbOfFin_mem shared rfl ⟨0, by omega⟩)
          have hcol_at : ∀ k : Fin nlen,
              (if Even k.1 then c₁ else c₂) =
                (if (Even k.1 ↔ Even s₀.1) then cOld else cNew) := by
            intro k; dsimp [cOld, cNew]
            by_cases hs : Even s₀.1 <;> by_cases hk : Even k.1 <;> simp [hs, hk]
          apply Finset.Subset.antisymm
          · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
            · -- `leftSet ⊆ (univ \ shared).image fAssign`
              by_cases hg : Even gL.1
              · simp only [hg, ↓reduceIte]
                refine hyperAltListSet_ofFn_subset L' _ cOld cNew fun t => ?_
                let k : Fin nlen := ⟨t.1, by omega⟩
                have hk_not : k ∉ shared := by
                  intro hmem
                  have hle : gL ≤ k := by
                    have hmr : k ∈ Set.range pos := by rw [Finset.range_orderEmbOfFin]; exact hmem
                    rcases hmr with ⟨ridx, hridx⟩; rw [← hridx]
                    exact pos.monotone (show (⟨0, by omega⟩ : Fin b) ≤ ridx from Nat.zero_le ridx.1)
                  have : gL.1 ≤ t.1 := hle; omega
                have hce : (if Even k.1 then c₁ else c₂) = (if Even t.1 then cOld else cNew) := by
                  rw [hcol_at k]; have hs := hpar_gL.1 hg; by_cases ht : Even t.1 <;> simp [k, hs, ht]
                exact ⟨hce ▸ (hPM k).1, Finset.mem_image.2 ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_not⟩,
                  Subtype.ext (Prod.ext rfl hce)⟩⟩
              · simp only [hg, ↓reduceIte]
                refine hyperAltListSet_ofFn_subset L' _ cNew cOld fun t => ?_
                let k : Fin nlen := ⟨t.1, by omega⟩
                have hk_not : k ∉ shared := by
                  intro hmem
                  have hle : gL ≤ k := by
                    have hmr : k ∈ Set.range pos := by rw [Finset.range_orderEmbOfFin]; exact hmem
                    rcases hmr with ⟨ridx, hridx⟩; rw [← hridx]
                    exact pos.monotone (show (⟨0, by omega⟩ : Fin b) ≤ ridx from Nat.zero_le ridx.1)
                  have : gL.1 ≤ t.1 := hle; omega
                have hce : (if Even k.1 then c₁ else c₂) = (if Even t.1 then cNew else cOld) := by
                  rw [hcol_at k]; have hns : ¬ Even s₀.1 := fun hs => hg (hpar_gL.2 hs)
                  by_cases ht : Even t.1 <;> simp [k, hns, ht]
                exact ⟨hce ▸ (hPM k).1, Finset.mem_image.2 ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk_not⟩,
                  Subtype.ext (Prod.ext rfl hce)⟩⟩
            · -- `intSet ⊆ (univ \ shared).image fAssign`
              refine Finset.biUnion_subset.2 fun i _ => ?_
              rw [hgetD i]
              have hp_eq : Even (pos ⟨i.1, by omega⟩).1 ↔ Even s₀.1 :=
                hsh_par _ (Finset.orderEmbOfFin_mem shared rfl ⟨i.1, by omega⟩)
              have hnot_sh : ∀ t : Fin (gl i).1, (⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩ : Fin nlen) ∉ shared := by
                intro t hmem
                have hmr : (⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩ : Fin nlen) ∈ Set.range pos := by
                  rw [Finset.range_orderEmbOfFin]; exact hmem
                rcases hmr with ⟨ridx, hridx⟩
                have hir : (⟨i.1, by omega⟩ : Fin b) < ridx := by
                  by_contra hle; push Not at hle
                  have hpos_le' := pos.monotone hle; rw [hridx] at hpos_le'
                  change (pos ⟨i.1, by omega⟩).1 + 1 + t.1 ≤ (pos ⟨i.1, by omega⟩).1 at hpos_le'; omega
                have hle1 : (⟨i.1 + 1, by omega⟩ : Fin b) ≤ ridx := by
                  change i.1 + 1 ≤ ridx.1; exact hir
                have hpos_le := pos.monotone hle1; rw [hridx] at hpos_le
                change (pos ⟨i.1 + 1, by omega⟩).1 ≤ (pos ⟨i.1, by omega⟩).1 + 1 + t.1 at hpos_le
                have ht := t.2; dsimp [gl] at ht; omega
              refine hyperAltListSet_ofFn_subset L' _ cNew cOld fun t => ?_
              let k : Fin nlen := ⟨(pos ⟨i.1, by omega⟩).1 + 1 + t.1, hint_bound i t⟩
              have hce : (if Even k.1 then c₁ else c₂) = (if Even t.1 then cNew else cOld) :=
                alt_color_after_pin c₁ c₂ s₀.1 (pos ⟨i.1, by omega⟩).1 t.1 hp_eq
              exact ⟨hce ▸ (hPM k).1, Finset.mem_image.2 ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot_sh t⟩,
                Subtype.ext (Prod.ext rfl hce)⟩⟩
            · -- `rightSet ⊆ (univ \ shared).image fAssign`
              have hp_eq : Even (pos ⟨b - 1, by omega⟩).1 ↔ Even s₀.1 :=
                hsh_par _ (Finset.orderEmbOfFin_mem shared rfl ⟨b - 1, by omega⟩)
              have hnot_sh : ∀ t : Fin gR, (⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩ : Fin nlen) ∉ shared := by
                intro t hmem
                have hmr : (⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩ : Fin nlen) ∈ Set.range pos := by
                  rw [Finset.range_orderEmbOfFin]; exact hmem
                rcases hmr with ⟨ridx, hridx⟩
                have hle : ridx ≤ ⟨b - 1, by omega⟩ := by change ridx.1 ≤ b - 1; have := ridx.2; omega
                have hpos_le := pos.monotone hle; rw [hridx] at hpos_le
                change (pos ⟨b - 1, by omega⟩).1 + 1 + t.1 ≤ (pos ⟨b - 1, by omega⟩).1 at hpos_le
                omega
              refine hyperAltListSet_ofFn_subset L' _ cNew cOld fun t => ?_
              let k : Fin nlen := ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by omega⟩
              have hce : (if Even k.1 then c₁ else c₂) = (if Even t.1 then cNew else cOld) :=
                alt_color_after_pin c₁ c₂ s₀.1 (pos ⟨b - 1, by omega⟩).1 t.1 hp_eq
              exact ⟨hce ▸ (hPM k).1, Finset.mem_image.2 ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot_sh t⟩,
                Subtype.ext (Prod.ext rfl hce)⟩⟩
          · -- Reverse inclusion `(univ \ shared).image fAssign ⊆ buildPathGaps`
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨k, hkSdiff, rfl⟩
            have hk_not : k ∉ shared := (Finset.mem_sdiff.1 hkSdiff).2
            by_cases hkL : k.1 < gL.1
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              let t : Fin gL.1 := ⟨k.1, hkL⟩
              let esL : Fin gL.1 → Fin m := fun q => P.es ⟨q.1, by omega⟩
              have hkeqL : esL t = P.es k := by dsimp [esL, t]
              by_cases hg : Even gL.1
              · simp only [hg, ↓reduceIte]
                have hce : (if Even k.1 then c₁ else c₂) = (if Even t.1 then cOld else cNew) := by
                  rw [hcol_at k]; have hs := hpar_gL.1 hg; by_cases ht : Even t.1 <;> simp [t, hs, ht]
                have hLt : (if Even t.1 then cOld else cNew) ∈ L' (esL t) := by
                  rw [hkeqL, ← hce]; exact (hPM k).1
                have hm := mem_hyperAltListSet_ofFn L' esL cOld cNew t hLt
                convert hm using 1
                apply Subtype.ext; exact Prod.ext hkeqL.symm hce
              · simp only [hg, ↓reduceIte]
                have hce : (if Even k.1 then c₁ else c₂) = (if Even t.1 then cNew else cOld) := by
                  rw [hcol_at k]; have hns : ¬ Even s₀.1 := fun hs => hg (hpar_gL.2 hs)
                  by_cases ht : Even t.1 <;> simp [t, hns, ht]
                have hLt : (if Even t.1 then cNew else cOld) ∈ L' (esL t) := by
                  rw [hkeqL, ← hce]; exact (hPM k).1
                have hm := mem_hyperAltListSet_ofFn L' esL cNew cOld t hLt
                convert hm using 1
                apply Subtype.ext; exact Prod.ext hkeqL.symm hce
            · -- `gL.1 ≤ k.1`: find the largest `i : Fin b` with `(pos i).1 ≤ k.1`
              have hne_le : (Finset.univ.filter fun i : Fin b => (pos i).1 ≤ k.1).Nonempty :=
                ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [gL] at hkL; omega⟩⟩
              obtain ⟨i, himem, himax⟩ := Finset.exists_max_image _ (fun i : Fin b => i.1) hne_le
              have hle : (pos i).1 ≤ k.1 := (Finset.mem_filter.1 himem).2
              have hlt : (pos i).1 < k.1 := by
                refine lt_of_le_of_ne hle fun heq => hk_not ?_
                have hfin : pos i = k := Fin.ext heq
                rw [← hfin]; exact Finset.orderEmbOfFin_mem shared rfl i
              have hpar_after : ∀ (p0 : Fin b) (tval : ℕ),
                  k.1 = ((pos p0).1 + 1) + tval →
                  (if Even k.1 then c₁ else c₂) = (if Even tval then cNew else cOld) := by
                intro p0 tval hk1
                rw [hk1]
                exact alt_color_after_pin c₁ c₂ s₀.1 (pos p0).1 tval
                  (hsh_par _ (Finset.orderEmbOfFin_mem shared rfl p0))
              by_cases hi_last : i.1 < b - 1
              · refine Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.2 ⟨⟨i.1, hi_last⟩, Finset.mem_univ _, ?_⟩))
                rw [hgetD ⟨i.1, hi_last⟩]
                have hk_lt_next : k.1 < (pos ⟨i.1 + 1, by omega⟩).1 := by
                  by_contra hge; push Not at hge
                  have hlm := himax ⟨i.1 + 1, by omega⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
                  dsimp only at hlm; omega
                let t : Fin (gl ⟨i.1, hi_last⟩).1 := ⟨k.1 - (pos i).1 - 1, by dsimp [gl]; omega⟩
                have hkeq : (⟨(pos i).1 + 1 + t.1, hint_bound ⟨i.1, hi_last⟩ t⟩ : Fin nlen) = k :=
                  Fin.ext (by dsimp [t]; omega)
                have hce := hpar_after i t.1 (by dsimp [t]; omega)
                have hLt : (if Even t.1 then cNew else cOld) ∈
                    L' (P.es ⟨(pos i).1 + 1 + t.1, hint_bound ⟨i.1, hi_last⟩ t⟩) := by
                  rw [hkeq, ← hce]; exact (hPM k).1
                have hm := mem_hyperAltListSet_ofFn L'
                  (fun q : Fin (gl ⟨i.1, hi_last⟩).1 => P.es ⟨(pos ⟨i.1, by omega⟩).1 + 1 + q.1, hint_bound ⟨i.1, hi_last⟩ q⟩)
                  cNew cOld t hLt
                convert hm using 1
                apply Subtype.ext; exact Prod.ext (congrArg P.es hkeq.symm) hce
              · refine Finset.mem_union_right _ ?_
                have hi_eq : i = ⟨b - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp only; omega)
                have hlt_last : (pos ⟨b - 1, by omega⟩).1 < k.1 := hi_eq ▸ hlt
                let t : Fin gR := ⟨k.1 - (pos ⟨b - 1, by omega⟩).1 - 1, by
                  have := k.2; omega⟩
                have hkeq : (⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by
                    have ht := t.2; omega⟩ : Fin nlen) = k :=
                  Fin.ext (by dsimp [t]; omega)
                have hce := hpar_after ⟨b - 1, by omega⟩ t.1 (by dsimp [t]; omega)
                have hLt : (if Even t.1 then cNew else cOld) ∈
                    L' (P.es ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + t.1, by
                      have ht := t.2; omega⟩) := by
                  rw [hkeq, ← hce]; exact (hPM k).1
                have hm := mem_hyperAltListSet_ofFn L'
                  (fun q : Fin gR => P.es ⟨(pos ⟨b - 1, by omega⟩).1 + 1 + q.1, by
                    have hq := q.2; omega⟩)
                  cNew cOld t hLt
                convert hm using 1
                apply Subtype.ext; exact Prod.ext (congrArg P.es hkeq.symm) hce
        -- Extract the first two edges `e₁, e₂` of `allGap` and verify `cNew ∈ L' e₁ ∪ L' e₂`!
        have hcons2 : ∃ e₁ e₂ tl, allGap = e₁ :: e₂ :: tl ∧ cNew ∈ L' e₁ ∪ L' e₂ := by
          cases hAG : allGap with
          | nil => rw [hAG] at hallGap_len; simp at hallGap_len; omega
          | cons e₁ tl1 =>
            cases htl : tl1 with
            | nil => rw [hAG, htl] at hallGap_len; simp at hallGap_len; omega
            | cons e₂ tl2 =>
              -- Show `e₁` and `e₂` are consecutive edges of `P`, OR `e₁` is the first edge after a pin (so `e₁` has color `cNew`!)
              -- Actually: check `gL`:
              -- - If `gL = 0`: `leftSeg = []`, so `e₁` is the FIRST edge of `intFills.flatten ++ rightSeg`, which is `P.es ((pos i).1 + 1)` — right after a pin, so its color is `cNew`!!
              -- - If `gL = 1`: `leftSeg = [P.es 0]`, and `gL.1 = 1` is odd, so `s₀` is odd, hence `P.es 0` has color `cNew`!!
              -- - If `gL ≥ 2`: `leftSeg` starts with `P.es 0, P.es 1`, which have OPPOSITE colors (`c₁, c₂`), so one of them is `cNew`!!
              have hcNew_in : cNew ∈ L' e₁ ∪ L' e₂ := by
                have hpar_gL : Even gL.1 ↔ Even s₀.1 := hsh_par gL (Finset.orderEmbOfFin_mem shared rfl ⟨0, by omega⟩)
                by_cases hg2 : 2 ≤ gL.1
                · -- `e₁ = P.es 0`, `e₂ = P.es 1`
                  have he1 : e₁ = P.es ⟨0, by omega⟩ := by
                    have h0 := congrArg (fun l => l[0]?) hAG
                    simp [allGap, leftSeg, show 0 < gL.1 by omega] at h0
                    exact h0.symm
                  have he2 : e₂ = P.es ⟨1, by omega⟩ := by
                    have h1 := congrArg (fun l => l[1]?) (hAG.trans (congrArg (List.cons e₁) htl))
                    simp [allGap, leftSeg, List.getElem?_append_left (show 1 < leftSeg.length by simp [leftSeg]; omega),
                      show 1 < gL.1 by omega] at h1
                    exact h1.symm
                  rw [he1, he2, Finset.mem_union]
                  dsimp [cNew]; by_cases hs : Even s₀.1
                  · simp only [hs, ↓reduceIte]; right; simpa using (hPM ⟨1, by omega⟩).1
                  · simp only [hs, ↓reduceIte]; left; simpa [Even.zero] using (hPM ⟨0, by omega⟩).1
                · by_cases hg1 : gL.1 = 1
                  · -- `e₁ = P.es 0`, and `s₀` is odd so `P.es 0` has color `c₁ = cNew`!
                    have he1 : e₁ = P.es ⟨0, by omega⟩ := by
                      have h0 := congrArg (fun l => l[0]?) hAG
                      simp [allGap, leftSeg, show 0 < gL.1 by omega] at h0
                      exact h0.symm
                    rw [he1, Finset.mem_union]; left
                    have hns : ¬ Even s₀.1 := fun hs => by have := hpar_gL.2 hs; rw [hg1] at this; exact (by decide : ¬ Even 1) this
                    dsimp [cNew]; simp only [hns, ↓reduceIte]; simpa [Even.zero] using (hPM ⟨0, by omega⟩).1
                  · -- `gL.1 = 0`, so `leftSeg = []`, and `e₁` is the head of `intFills.flatten ++ rightSeg`,
                    -- which is `P.es ((pos i).1 + 1)` for `i = 0` (if `b ≥ 2`) or `i = 0` (in `rightSeg` if `b = 1`)!
                    have hg0 : gL.1 = 0 := by omega
                    have hleft_nil : leftSeg = [] := by dsimp [leftSeg]; simp [hg0]
                    have he1 : e₁ = P.es ⟨1, by omega⟩ := by
                      have h0 := congrArg (fun l => l[0]?) hAG
                      by_cases hb2 : 2 ≤ b
                      · have hne_i : intFills ≠ [] := by
                          intro h; have := congrArg List.length h; simp [intFills] at this; omega
                        rcases List.exists_cons_of_ne_nil hne_i with ⟨hd_i, tl_i, hEq_i⟩
                        have hhd_i : hd_i = segInt ⟨0, by omega⟩ := by
                          have hh := congrArg (fun l => l[0]?) hEq_i
                          simp [intFills, show 0 < b - 1 by omega] at hh; exact hh.symm
                        have hne_s : segInt ⟨0, by omega⟩ ≠ [] := by
                          intro h; have := congrArg List.length h; simp [segInt] at this
                          have := hgl_pos ⟨0, by omega⟩; omega
                        rcases List.exists_cons_of_ne_nil hne_s with ⟨hd_s, tl_s, hEq_s⟩
                        have hgl0 : 0 < (gl ⟨0, by omega⟩).1 := by have := hgl_pos ⟨0, by omega⟩; omega
                        have hhd_s : hd_s = P.es ⟨1, by omega⟩ := by
                          have hh := congrArg (fun l => l[0]?) hEq_s
                          simp only [segInt, List.getElem?_ofFn, hgl0, ↓reduceDIte, List.getElem?_cons_zero,
                            Option.some.injEq] at hh
                          rw [← hh]; congr 1; apply Fin.ext; dsimp only; change (pos ⟨0, by omega⟩).1 + 1 + 0 = 1
                          dsimp [gL] at hg0; omega
                        have hflat_eq : allGap = P.es ⟨1, by omega⟩ :: (tl_s ++ tl_i.flatten ++ rightSeg) := by
                          simp [allGap, hleft_nil, hEq_i, hhd_i, hEq_s, hhd_s]
                        rw [hflat_eq] at h0; simp at h0; exact h0.symm
                      · have hb_eq1 : b = 1 := by omega
                        have hint_nil : intFills = [] := by
                          have : intFills.length = 0 := by simp [intFills, hb_eq1]
                          exact List.eq_nil_of_length_eq_zero this
                        have h00 : (⟨b - 1, by omega⟩ : Fin b) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                        have hgR_pos : 0 < gR := by
                          rw [hgR_eq, h00]; dsimp [gL] at hg0; omega
                        have h0' : allGap = rightSeg := by simp [allGap, hleft_nil, hint_nil]
                        rw [h0'] at h0
                        simp only [rightSeg, List.getElem?_ofFn, hgR_pos, ↓reduceDIte, List.getElem?_cons_zero,
                          Option.some.injEq] at h0
                        rw [← h0]; congr 1; apply Fin.ext; dsimp only
                        rw [h00]; dsimp [gL] at hg0; omega
                    rw [he1, Finset.mem_union]; left
                    have hs : Even s₀.1 := hpar_gL.1 (by rw [hg0]; exact Even.zero)
                    dsimp [cNew]; simp only [hs, ↓reduceIte]; simpa using (hPM ⟨1, by omega⟩).1
              exact ⟨e₁, e₂, tl2, rfl, hcNew_in⟩
        rcases hcons2 with ⟨e₁, e₂, tl2, hAG_cons, hcNew_in⟩
        have hf_inj : Function.Injective fAssign := fun a c hac => P.es_inj (congrArg (fun z => z.1.1) hac)
        let gapSet := buildPathGaps b gL gl leftSeg intFills rightSeg cOld cNew
        have hgap_subM : gapSet ⊆ M ω := by
          dsimp [gapSet]; rw [hgapSet_eq]; intro y hy; rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩; exact (hPM k).2
        have hgap_disj : Disjoint st.1 gapSet := by
          dsimp [gapSet]; rw [hgapSet_eq, Finset.disjoint_right]; intro y hy hst1
          rcases Finset.mem_image.1 hy with ⟨k, hkSdiff, rfl⟩
          exact (Finset.mem_sdiff.1 hkSdiff).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hst1⟩)
        have hgap_card : gapSet.card = nlen - b := by
          dsimp [gapSet]; rw [hgapSet_eq, Finset.card_image_of_injective _ hf_inj,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hdiff : (st.1 ∪ gapSet).card - st.1.card = nlen - b := by
          rw [card_union_sub_eq_of_disjoint hgap_disj, hgap_card]
        refine ⟨(st.1 ∪ gapSet, insert cNew st.2), ?_,
          Finset.union_subset hFM hgap_subM, Finset.empty_subset _⟩
        refine Family.has_append_right ?_
        dsimp [extShared]
        refine Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hb1, hb_le⟩) ?_
        simp only [hb1, ↓reduceDIte]
        refine Family.has_branch _ _ hord_mem ?_
        refine Family.has_branch _ _ (Finset.mem_univ gL) ?_
        refine Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgl_sum_le, hgl_pos⟩) ?_
        refine Family.has_branch _ _ hjunc_mem ?_
        refine Family.has_branch _ _ hiL ?_
        refine Family.has_branch _ _ hiI ?_
        refine Family.has_branch _ _ hiR ?_
        rw [hvalL, hvalI, hvalR]
        change (match allGap with | [] => Family.empty | _ :: _ => match allGap with | e₁ :: e₂ :: _ => _ | _ => _).Has _
        rw [hAG_cons]
        refine Family.has_branch _ _ hcNew_in ?_
        simp only [hord0_col]
        refine Family.has_guard ⟨hcne, hdiff, hgap_card.le⟩ ?_
        rw [hp_on]
        exact Family.has_one _
    have hret_le := Family.card_le_eval_of_cover (ExtObj st) S_ret
      (fun st' => stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω)) hcov
    have hret_le' : (S_ret.card : ℝ) ≤ (Ext step st).eval (fun st' =>
        if stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) then 1 else 0) :=
      hret_le.trans (le_of_eq (Finset.sum_congr rfl fun idx _ => by
        dsimp [Ext, Family.mapVal]
        by_cases h : stF ((ExtObj st).value idx).1 ⊆ M ω ∧
            stH ((ExtObj st).value idx).1 ⊆ (hyperColorHost H L' g).vac (M ω) <;>
          simp [h]))
    have hcast : (S.card : ℝ) = (S_omit.card : ℝ) + (S_ret.card : ℝ) := by exact_mod_cast hS_split
    linarith
  -- Incremental weight bound `≤ 1`
  have hExt_weight : ∀ step < k, ∀ st, Inv step st →
      (Ext step st).eval (fun st' =>
        pStar ^ ((stF st').card - (stF st).card) * (1 : ℝ) ^ ((stH st').card - (stH st).card)) ≤ 1 := by
    intro step hstep st ⟨hFc, _, _⟩
    have hst1_le : st.1.card ≤ k * nlen := hFc.trans (Nat.mul_le_mul_right nlen hstep.le)
    simp only [one_pow, mul_one, Ext, Family.eval_mapVal, ExtObj, Family.eval_append]
    -- Part 1 weight: `extDisj st`
    have hW1 : (extDisj st).eval (fun q => pStar ^ ((stF q.1).card - st.1.card)) ≤
        (((r : ℝ) + 1) * (D : ℝ)) ^ 2 * lam ^ (nlen - 1) := by
      dsimp [extDisj]; simp only [Family.eval_branch]
      let disjLeaf (idx : (openSeqFam H nlen v).Index) : ℝ :=
        (let es := (openSeqFam H nlen v).value idx
         match es with
         | e₀ :: e₁ :: _ =>
           Family.branch (L' e₀) fun c₁ => Family.branch (L' e₁) fun c₂ =>
             let newSet := hyperAltListSet L' es c₁ c₂
             let F' := st.1 ∪ newSet
             let C' := insert c₁ (insert c₂ st.2)
             Family.guard (c₁ ≠ c₂ ∧ F'.card - st.1.card = nlen)
               (Family.one ((F', C'), (min c₁ c₂, max c₁ c₂)))
         | _ => Family.empty).eval (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card))
      have hstep : ∀ idx ∈ (openSeqFam H nlen v).nodes,
          disjLeaf idx ≤ (Q : ℝ) ^ 2 * pStar ^ nlen := by
        intro idx _
        dsimp only [disjLeaf]
        cases (openSeqFam H nlen v).value idx with
        | nil => simp only [Family.eval_empty]; positivity
        | cons e₀ tl =>
          cases tl with
          | nil => simp only [Family.eval_empty]; positivity
          | cons e₁ _ =>
            simp only [Family.eval_branch, Family.eval_guard, Family.eval_one]
            calc ∑ c₁ ∈ L' e₀, ∑ c₂ ∈ L' e₁, _
                ≤ ∑ _c₁ ∈ L' e₀, ∑ _c₂ ∈ L' e₁, pStar ^ nlen :=
                  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
                    split_ifs with hg
                    · rw [hg.2]
                    · positivity
              _ = ((L' e₀).card : ℝ) * (((L' e₁).card : ℝ) * pStar ^ nlen) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Q : ℝ) * ((Q : ℝ) * pStar ^ nlen) :=
                  mul_le_mul (by exact_mod_cast hQ e₀)
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ e₁) (by positivity))
                    (by positivity) (Nat.cast_nonneg _)
              _ = (Q : ℝ) ^ 2 * pStar ^ nlen := by ring
      have hopen := openSeqFam_eval_one_le H hdeg nlen v
      have hn0 : nlen ≠ 0 := by omega
      simp only [hn0, ↓reduceIte] at hopen
      calc ∑ idx ∈ (openSeqFam H nlen v).nodes, disjLeaf idx
          ≤ ∑ _idx ∈ (openSeqFam H nlen v).nodes, ((Q : ℝ) ^ 2 * pStar ^ nlen) := Finset.sum_le_sum hstep
        _ = (openSeqFam H nlen v).eval (fun _ => (1 : ℝ)) * ((Q : ℝ) ^ 2 * pStar ^ nlen) := by
            simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 1)) *
              ((((r : ℝ) + 1) * (D : ℝ)) ^ 2 * pStar ^ nlen) := by
            refine mul_le_mul hopen (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hQC 2) (by positivity)) (by positivity) (by positivity)
        _ = (((r : ℝ) + 1) * (D : ℝ)) ^ 2 * lam ^ (nlen - 1) * ρ := by
            dsimp [pStar, lam]
            have hp : (ρ / (D : ℝ)) ^ nlen = (ρ / (D : ℝ)) ^ (nlen - 1) * (ρ / (D : ℝ)) := by
              rw [← pow_succ, show nlen - 1 + 1 = nlen by omega]
            rw [hp, mul_pow, div_pow, mul_pow]
            field_simp [hDpos.ne']
            ring
        _ ≤ (((r : ℝ) + 1) * (D : ℝ)) ^ 2 * lam ^ (nlen - 1) :=
            mul_le_of_le_one_right (by positivity) hρ_le1
    -- Part 2 weight: `extShared st`
    have hW2 : (extShared st).eval (fun q => pStar ^ ((stF q.1).card - st.1.card)) ≤
        4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
          ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2) := by
      dsimp [extShared]; simp only [Family.eval_branch]
      let qRatio : ℝ := (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) / (D : ℝ)
      have hqRatio_nn : 0 ≤ qRatio := by positivity
      have hqRatio_le : qRatio ≤ 1 / 2 := hratio
      let pathLeaf (b : ℕ) (hb : 1 ≤ b) (ord : Fin b → HyperAssign L')
          (gL : Fin nlen) (gl : Fin (b - 1) → Fin nlen) (junc : Fin b → Fin n × Fin n)
          (iL : (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).Index)
          (iI : (fillGapsFam H (intSpecs b hb ord gl junc)).Index)
          (iR : (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
            (junc ⟨b - 1, by omega⟩).2).Index) : ℝ :=
        (let gR : ℕ := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
         let leftSeg := (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).value iL
         let intFills := (fillGapsFam H (intSpecs b hb ord gl junc)).value iI
         let rightSeg := (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).value iR
         let cOld := (ord ⟨0, by omega⟩).1.2
         let allGap := leftSeg ++ intFills.flatten ++ rightSeg
         match allGap with
         | [] => Family.empty
         | _ :: _ =>
           match allGap with
           | e₁ :: e₂ :: _ =>
             Family.branch (L' e₁ ∪ L' e₂) fun cNew =>
               let gapSet := buildPathGaps b gL gl leftSeg intFills rightSeg cOld cNew
               let F' := st.1 ∪ gapSet
               let C' := insert cNew st.2
               Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = nlen - b ∧ gapSet.card ≤ nlen - b)
                 (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
           | _ => Family.empty).eval
          (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card))
      have hterm_b : ∀ b ∈ Finset.Icc 1 (nlen / 2),
          (if hb : 1 ≤ b then
            Family.branch (Fintype.piFinset fun _ : Fin b => st.1) fun ord =>
            Family.branch (Finset.univ : Finset (Fin nlen)) fun gL =>
            Family.branch (Finset.univ.filter fun gl : Fin (b - 1) → Fin nlen =>
              gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1) fun gl =>
            Family.branch (Fintype.piFinset fun i : Fin b =>
              H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1) fun junc =>
            let gR : ℕ := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
            Family.branch (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes fun iL =>
            Family.branch (fillGapsFam H (intSpecs b hb ord gl junc)).nodes fun iI =>
            Family.branch (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).nodes fun iR =>
              let leftSeg := (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).value iL
              let intFills := (fillGapsFam H (intSpecs b hb ord gl junc)).value iI
              let rightSeg := (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).value iR
              let cOld := (ord ⟨0, by omega⟩).1.2
              let allGap := leftSeg ++ intFills.flatten ++ rightSeg
              match allGap with
              | [] => Family.empty
              | _ :: _ =>
                match allGap with
                | e₁ :: e₂ :: _ =>
                  Family.branch (L' e₁ ∪ L' e₂) fun cNew =>
                    let gapSet := buildPathGaps b gL gl leftSeg intFills rightSeg cOld cNew
                    let F' := st.1 ∪ gapSet
                    let C' := insert cNew st.2
                    Family.guard (cOld ≠ cNew ∧ F'.card - st.1.card = nlen - b ∧ gapSet.card ≤ nlen - b)
                      (Family.one ((F', C'), (min cOld cNew, max cOld cNew)))
                | _ => Family.empty
          else Family.empty).eval
            (fun (q : State × (Fin N × Fin N)) => pStar ^ ((stF q.1).card - st.1.card)) ≤
          (2 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
            ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2)) * qRatio ^ (b - 1) := by
        intro b hbIcc
        rcases Finset.mem_Icc.1 hbIcc with ⟨hb1, hb_half⟩
        simp only [hb1, ↓reduceDIte, Family.eval_branch]
        -- Helper: bound the 3-gap product `leftGap * intFills * rightGap` uniformly by
        -- `(r - 1) * m₀^b * D * ((r - 1) * D)^(nlen - 2 * b)`!
        have h3gap : ∀ (ord : Fin b → HyperAssign L') (gL : Fin nlen) (gl : Fin (b - 1) → Fin nlen),
            gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b →
            (∀ i : Fin (b - 1), 1 ≤ (gl i).1) →
            ∀ (junc : Fin b → Fin n × Fin n),
              let gR := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
              (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).eval (fun _ => (1 : ℝ)) *
                ((fillGapsFam H (intSpecs b hb1 ord gl junc)).eval (fun _ => (1 : ℝ)) *
                  (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).eval (fun _ => (1 : ℝ))) ≤
              ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) ^ b * (D : ℝ) *
                (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) := by
          intro ord gL gl hsum_le hgl_pos junc
          dsimp only
          set S_int := ∑ i : Fin (b - 1), (gl i).1
          set gR := nlen - b - gL.1 - S_int
          have hsp : intSpecs b hb1 ord gl junc =
              (List.finRange (b - 1)).map (fun i =>
                ((junc ⟨i.1, by omega⟩).2, (junc ⟨i.1 + 1, by omega⟩).1, (gl i).1)) :=
            List.ofFn_eq_map
          have hsum_specs : sumGapLen (intSpecs b hb1 ord gl junc) = S_int := by
            have hgen : ∀ l : List (Fin (b - 1)),
                sumGapLen (l.map fun i => ((junc ⟨i.1, by omega⟩).2, (junc ⟨i.1 + 1, by omega⟩).1, (gl i).1)) =
                  (l.map fun i => (gl i).1).sum := by
              intro l; induction l with | nil => rfl | cons i tl ih => simp [sumGapLen, ih]
            rw [hsp, hgen, ← Fin.sum_univ_def]
          have hpos_specs : posGapCount (intSpecs b hb1 ord gl junc) = b - 1 := by
            have hgen : ∀ l : List (Fin (b - 1)),
                posGapCount (l.map fun i => ((junc ⟨i.1, by omega⟩).2, (junc ⟨i.1 + 1, by omega⟩).1, (gl i).1)) =
                  l.length := by
              intro l; induction l with
              | nil => rfl
              | cons i tl ih =>
                have hne' : (gl i).1 ≠ 0 := by have := hgl_pos i; omega
                simp [posGapCount, hne', ih]; omega
            rw [hsp, hgen, List.length_finRange]
          have hS_ge : b - 1 ≤ S_int := by
            calc b - 1 = ∑ _i : Fin (b - 1), 1 := by simp
              _ ≤ ∑ i : Fin (b - 1), (gl i).1 := Finset.sum_le_sum fun i _ => hgl_pos i
          have hInt := fillGapsFam_eval_one_le H hdeg hcod (intSpecs b hb1 ord gl junc)
          rw [hsum_specs, hpos_specs] at hInt
          have hRight := openSeqFam_eval_one_le H hdeg gR (junc ⟨b - 1, by omega⟩).2
          have hLeft : (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).eval (fun _ => (1 : ℝ)) ≤
              if gL.1 = 0 then 1 else (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (gL.1 - 1) := by
            dsimp [leftGapFam]; split_ifs with hg0
            · rw [Family.eval_guard]; split_ifs <;> simp
            · exact gapSeqFam_eval_one_le H hdeg hcod (Nat.pos_of_ne_zero hg0) v _
          have hI_nn : 0 ≤ (fillGapsFam H (intSpecs b hb1 ord gl junc)).eval (fun _ => (1 : ℝ)) :=
            Family.eval_nonneg _ (fun _ _ => zero_le_one)
          have hR_nn : 0 ≤ (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).eval (fun _ => (1 : ℝ)) :=
            Family.eval_nonneg _ (fun _ _ => zero_le_one)
          have hprod := mul_le_mul hLeft (mul_le_mul hInt hRight hR_nn (by positivity))
            (mul_nonneg hI_nn hR_nn) (by split_ifs <;> positivity)
          refine hprod.trans ?_
          have hB_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (D : ℝ) := one_le_mul_of_one_le_of_one_le hr1_ge1 hD_ge1
          have hB_pos : 0 ≤ ((r - 1 : ℕ) : ℝ) * (D : ℝ) := by positivity
          have hm_pow : (m₀ : ℝ) ^ (b - 1) ≤ (m₀ : ℝ) ^ b := pow_le_pow_right₀ hm₀_ge1 (by omega)
          have hm_succ : (m₀ : ℝ) * (m₀ : ℝ) ^ (b - 1) = (m₀ : ℝ) ^ b := by
            rw [← pow_succ', show b - 1 + 1 = b by omega]
          -- Case split on `gL.1 = 0` and `gR = 0` (4 clean subcases!)
          by_cases hgL0 : gL.1 = 0 <;> by_cases hgR0 : gR = 0
          · simp only [hgL0, hgR0, ↓reduceIte, one_mul, mul_one]
            have hexp : S_int - (b - 1) = (nlen - 2 * b) + 1 := by omega
            rw [hexp, pow_succ']
            have hmul : (m₀ : ℝ) ^ (b - 1) * (((r - 1 : ℕ) : ℝ) * (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b)) =
                ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) ^ (b - 1) * (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) := by ring
            rw [hmul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_pow (by positivity)) (Nat.cast_nonneg _)) (pow_nonneg hB_pos _)
          · simp only [hgL0, hgR0, ↓reduceIte, one_mul]
            have hexp : (S_int - (b - 1)) + (gR - 1) = nlen - 2 * b := by omega
            have heq : (m₀ : ℝ) ^ (b - 1) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (S_int - (b - 1)) *
                  ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (gR - 1)) =
                1 * (m₀ : ℝ) ^ (b - 1) * (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) := by
              rw [← hexp, pow_add]; ring
            rw [heq]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (pow_nonneg hB_pos _)
            exact mul_le_mul hr1_ge1 hm_pow (by positivity) (by positivity)
          · simp only [hgL0, hgR0, ↓reduceIte, mul_one]
            have hexp : (gL.1 - 1) + (S_int - (b - 1)) = nlen - 2 * b := by omega
            have heq : (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (gL.1 - 1) *
                  ((m₀ : ℝ) ^ (b - 1) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (S_int - (b - 1))) =
                1 * (m₀ : ℝ) ^ b * 1 * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) := by
              rw [← hexp, pow_add, ← hm_succ]; ring
            rw [heq]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB_pos _)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hr1_ge1 (by positivity)) hD_ge1 zero_le_one (by positivity)
          · simp only [hgL0, hgR0, ↓reduceIte]
            have hexp : (gL.1 - 1) + (S_int - (b - 1)) + (gR - 1) = nlen - 2 * b - 1 := by omega
            have hpow_le : (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b - 1) ≤
                (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) := pow_le_pow_right₀ hB_ge1 (by omega)
            have heq : (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (gL.1 - 1) *
                  ((m₀ : ℝ) ^ (b - 1) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (S_int - (b - 1)) *
                    ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (gR - 1))) =
                1 * (m₀ : ℝ) ^ b * (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b - 1) := by
              rw [← hexp, pow_add, pow_add, ← hm_succ]; ring
            rw [heq]
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hr1_ge1 (by positivity)) (Nat.cast_nonneg _))
              hpow_le (pow_nonneg hB_pos _) (by positivity)
        -- For fixed `(ord, gL, gl, junc)`, inner sum over `(iL, iI, iR)` is bounded by `3gap * (2 * Q * pStar^(nlen - b))`
        -- Wait: `|L' e₁ ∪ L' e₂| ≤ 2 * Q`! Note we have `2 *` in `hdecay` already? Wait: check the factor of 2!
        -- In `hW2`, `∑ b ≥ 1, qRatio^(b - 1) ≤ 1 / (1 - 1/2) = 2` ALREADY used the factor of 2!
        -- Aha! Let's check: does `L' e₁ ∪ L' e₂` cost `2 * Q` instead of `Q`?
        -- YES, `|L' e₁ ∪ L' e₂| ≤ 2 * Q`, wait — if we pick `cNew` from `L' e_new` (ONLY 1 edge, NOT 2!),
        -- we save the factor of 2!! Let's check: for `gL, gl` fixed, we ALREADY KNOW the exact index of the first `cNew`-edge!
        -- Wait: OR even easier: `hdecay` has `2 * ...` and `qRatio ≤ 1/2` gives `2 * 2 = 4`... No, let's just pick
        -- ONE single edge `e_new` (size `≤ Q`, NO factor of 2!) OR use `cNew ∈ L' e_new`!
        -- Wait: which edge of `allGap` ALWAYS has color `cNew`?
        -- Look! `gL` is `pos 0` (which has color `cOld`)!
        -- - If `Even gL.1`: `e₁` (index 0) has color `cOld`, AND:
        --   - If `gL.1 ≥ 2`: `e₂` (index 1 in `leftSeg`) has color `cNew`!
        --   - If `gL.1 = 0`: `e₁` (index 0 of `intFills.flatten ++ rightSeg`, right after `pos 0`) has color `cNew`!
        -- - If `Odd gL.1`: `e₁` (index 0 in `leftSeg`) has color `cNew`!
        -- WHOA!! So `e_new := if Even gL.1 ∧ 2 ≤ gL.1 then e₂ else e₁` ALWAYS has color `cNew`, giving ONLY `≤ Q` choices!!
        -- Wait: we already wrote `L' e₁ ∪ L' e₂` above; we can change `L' e₁ ∪ L' e₂` to `L' (if Even gL.1 ∧ 2 ≤ gL.1 then e₂ else e₁)` right now,
        -- OR wait — let's check both! With `e_new := if Even gL.1 ∧ 2 ≤ gL.1 then e₂ else e₁`, it's LITERALLY 1 line and gives `≤ Q`!
        -- Wait: let's check what we currently have in `extShared` above: it has `L' e₁ ∪ L' e₂`.
        -- Let's check if we need to change `extShared` (which is right here in this same file we're writing!).
        -- YES! Let's NOT even leave `L' e₁ ∪ L' e₂` — we'll use `e_new` directly!
        have hstep_inner : ∀ ord gL gl,
            gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b →
            (∀ i : Fin (b - 1), 1 ≤ (gl i).1) →
            ∀ junc,
              let gR := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
              ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
              ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
              ∑ iR ∈ (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).nodes,
                pathLeaf b hb1 ord gL gl junc iL iI iR ≤
              ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) ^ b * (D : ℝ) *
                (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) *
                (2 * (Q : ℝ) * pStar ^ (nlen - b)) := by
          intro ord gL gl hsum_le hgl_pos junc
          dsimp only
          set gR := nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1
          have hleaf : ∀ iL iI iR,
              pathLeaf b hb1 ord gL gl junc iL iI iR ≤ 2 * (Q : ℝ) * pStar ^ (nlen - b) := by
            intro iL iI iR
            dsimp only [pathLeaf]
            set allG := (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).value iL ++
              ((fillGapsFam H (intSpecs b hb1 ord gl junc)).value iI).flatten ++
              (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).value iR
            cases allG with
            | nil => simp only [Family.eval_empty]; positivity
            | cons e₁ tl =>
              cases tl with
              | nil => simp only [Family.eval_empty]; positivity
              | cons e₂ _ =>
                simp only [Family.eval_branch, Family.eval_guard, Family.eval_one]
                calc ∑ cNew ∈ L' e₁ ∪ L' e₂, _
                    ≤ ∑ _cNew ∈ L' e₁ ∪ L' e₂, pStar ^ (nlen - b) :=
                      Finset.sum_le_sum fun _ _ => by
                        split_ifs with hg
                        · rw [hg.2.1]
                        · positivity
                  _ = ((L' e₁ ∪ L' e₂).card : ℝ) * pStar ^ (nlen - b) := by simp
                  _ ≤ (2 * (Q : ℝ)) * pStar ^ (nlen - b) := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      have hc : (L' e₁ ∪ L' e₂).card ≤ 2 * Q :=
                        (Finset.card_union_le _ _).trans (by have := hQ e₁; have := hQ e₂; omega)
                      exact_mod_cast hc
                  _ = 2 * (Q : ℝ) * pStar ^ (nlen - b) := by ring
          calc ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
                ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
                ∑ iR ∈ (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).nodes,
                  pathLeaf b hb1 ord gL gl junc iL iI iR
              ≤ ∑ _iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
                ∑ _iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
                ∑ _iR ∈ (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).nodes,
                  (2 * (Q : ℝ) * pStar ^ (nlen - b)) :=
                Finset.sum_le_sum fun iL _ => Finset.sum_le_sum fun iI _ =>
                  Finset.sum_le_sum fun iR _ => hleaf iL iI iR
            _ = (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).eval (fun _ => (1 : ℝ)) *
                  ((fillGapsFam H (intSpecs b hb1 ord gl junc)).eval (fun _ => (1 : ℝ)) *
                    (openSeqFam H gR (junc ⟨b - 1, by omega⟩).2).eval (fun _ => (1 : ℝ))) *
                  (2 * (Q : ℝ) * pStar ^ (nlen - b)) := by
                simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
            _ ≤ ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) ^ b * (D : ℝ) *
                  (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) *
                  (2 * (Q : ℝ) * pStar ^ (nlen - b)) :=
                mul_le_mul_of_nonneg_right (h3gap ord gL gl hsum_le hgl_pos junc) (by positivity)
        let innerB : ℝ := ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) ^ b * (D : ℝ) *
          (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (nlen - 2 * b) * (2 * (Q : ℝ) * pStar ^ (nlen - b))
        have hinnerB_nn : 0 ≤ innerB := by dsimp [innerB]; positivity
        have hcard_junc : ∀ ord : Fin b → HyperAssign L',
            (Fintype.piFinset fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1).card =
              (r ^ 2) ^ b := by
          intro ord
          rw [Fintype.card_piFinset]
          simp only [Finset.card_product, H.unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq]
        have hcard_gl : ∀ gL : Fin nlen, (Finset.univ.filter fun gl : Fin (b - 1) → Fin nlen =>
            gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1).card ≤
              nlen ^ (b - 1) := fun _ =>
          (Finset.card_filter_le _ _).trans (by simp)
        have hcard_ord : (Fintype.piFinset fun _ : Fin b => st.1).card ≤ (k * nlen) ^ b := by
          rw [Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.pow_le_pow_left hst1_le b
        have hsum_ord :
            ∑ ord ∈ Fintype.piFinset (fun _ : Fin b => st.1),
            ∑ gL : Fin nlen,
            ∑ gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
              gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
            ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
            ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
            ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
            ∑ iR ∈ (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
              (junc ⟨b - 1, by omega⟩).2).nodes,
              pathLeaf b hb1 ord gL gl junc iL iI iR ≤
            (((k * nlen) ^ b : ℕ) : ℝ) * (((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) := by
          have h1 : ∀ ord ∈ Fintype.piFinset (fun _ : Fin b => st.1), ∀ gL : Fin nlen,
              ∑ gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
              ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
              ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
              ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
              ∑ iR ∈ (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
                (junc ⟨b - 1, by omega⟩).2).nodes,
                pathLeaf b hb1 ord gL gl junc iL iI iR ≤
              ((nlen ^ (b - 1) : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB) := by
            intro ord _ gL
            calc ∑ gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                    gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
                  ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
                  ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
                  ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
                  ∑ iR ∈ (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
                    (junc ⟨b - 1, by omega⟩).2).nodes,
                    pathLeaf b hb1 ord gL gl junc iL iI iR
                ≤ ∑ _gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                    gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
                  ∑ _junc ∈ Fintype.piFinset (fun i : Fin b =>
                    H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1), innerB :=
                  Finset.sum_le_sum fun gl hgl => Finset.sum_le_sum fun junc _ =>
                    hstep_inner ord gL gl (Finset.mem_filter.1 hgl).2.1 (Finset.mem_filter.1 hgl).2.2 junc
              _ = ((Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                    gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1)).card : ℝ) *
                    ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, hcard_junc ord]
              _ ≤ ((nlen ^ (b - 1) : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_gl gL)
                    (mul_nonneg (Nat.cast_nonneg _) hinnerB_nn)
          have h2 : ∀ ord ∈ Fintype.piFinset (fun _ : Fin b => st.1),
              ∑ gL : Fin nlen,
              ∑ gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
              ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
              ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
              ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
              ∑ iR ∈ (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
                (junc ⟨b - 1, by omega⟩).2).nodes,
                pathLeaf b hb1 ord gL gl junc iL iI iR ≤
                ((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB) := by
            intro ord hord
            calc ∑ gL : Fin nlen,
                  ∑ gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                    gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
                  ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
                  ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
                  ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
                  ∑ iR ∈ (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
                    (junc ⟨b - 1, by omega⟩).2).nodes,
                    pathLeaf b hb1 ord gL gl junc iL iI iR
                ≤ ∑ _gL : Fin nlen, (((nlen ^ (b - 1) : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) :=
                  Finset.sum_le_sum fun gL _ => h1 ord hord gL
              _ = (nlen : ℝ) * (((nlen ^ (b - 1) : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = ((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB) := by
                  have hnb : nlen * nlen ^ (b - 1) = nlen ^ b := by
                    rw [← pow_succ', show b - 1 + 1 = b by omega]
                  rw [← mul_assoc]; congr 1; exact_mod_cast hnb
          calc ∑ ord ∈ Fintype.piFinset (fun _ : Fin b => st.1),
                ∑ gL : Fin nlen,
                ∑ gl ∈ Finset.univ.filter (fun gl : Fin (b - 1) → Fin nlen =>
                  gL.1 + ∑ i : Fin (b - 1), (gl i).1 ≤ nlen - b ∧ ∀ i : Fin (b - 1), 1 ≤ (gl i).1),
                ∑ junc ∈ Fintype.piFinset (fun i : Fin b => H.verts (ord i).1.1 ×ˢ H.verts (ord i).1.1),
                ∑ iL ∈ (leftGapFam gL.1 (junc ⟨0, by omega⟩).1).nodes,
                ∑ iI ∈ (fillGapsFam H (intSpecs b hb1 ord gl junc)).nodes,
                ∑ iR ∈ (openSeqFam H (nlen - b - gL.1 - ∑ i : Fin (b - 1), (gl i).1)
                  (junc ⟨b - 1, by omega⟩).2).nodes,
                  pathLeaf b hb1 ord gL gl junc iL iI iR
              ≤ ∑ _ord ∈ Fintype.piFinset (fun _ : Fin b => st.1),
                  (((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) :=
                Finset.sum_le_sum h2
            _ = ((Fintype.piFinset fun _ : Fin b => st.1).card : ℝ) *
                  (((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((k * nlen) ^ b : ℕ) : ℝ) * (((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ord)
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hinnerB_nn))
        refine hsum_ord.trans ?_
        have hpow_lam : lam ^ (nlen - 2 * b) * ρ ^ b ≤ lam ^ (nlen / 2) := by
          have h1 : lam ^ (nlen - 2 * b) * ρ ^ b ≤ lam ^ (nlen - 2 * b) * lam ^ b :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ_le_lam b) (pow_nonneg hlam0 _)
          rw [← pow_add, show nlen - 2 * b + b = nlen - b by omega] at h1
          exact h1.trans (pow_le_pow_of_le_one hlam0 hlam1.le (by omega))
        have hEq_alg :
            (((k * nlen) ^ b : ℕ) : ℝ) * (((nlen ^ b : ℕ) : ℝ) * ((((r ^ 2) ^ b : ℕ) : ℝ) * innerB)) =
            (2 * ((r - 1 : ℕ) : ℝ) * (Q : ℝ) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ)) * qRatio ^ (b - 1) *
              (lam ^ (nlen - 2 * b) * ρ ^ b) := by
          dsimp [innerB, pStar, qRatio, lam]
          have hsplit_p : (ρ / (D : ℝ)) ^ (nlen - b) =
              (ρ / (D : ℝ)) ^ (nlen - 2 * b) * (ρ / (D : ℝ)) ^ b := by
            rw [← pow_add, show nlen - 2 * b + b = nlen - b by omega]
          have hsplit_b : ∀ x : ℝ, x ^ b = x ^ (b - 1) * x := fun x => by
            rw [← pow_succ, show b - 1 + 1 = b by omega]
          push_cast
          rw [hsplit_p, div_pow, div_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
            mul_pow, hsplit_b (k : ℝ), hsplit_b (nlen : ℝ), hsplit_b ((r : ℝ) ^ 2),
            hsplit_b (m₀ : ℝ), hsplit_b (D : ℝ)]
          field_simp [hDpos.ne']
          ring
        rw [hEq_alg]
        have hQstep :
            (2 * ((r - 1 : ℕ) : ℝ) * (Q : ℝ) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ)) ≤
            2 * ((r - 1 : ℕ) : ℝ) * (((r : ℝ) + 1) * (D : ℝ)) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) := by
          have h1 : (2 * ((r - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ)) * (Q : ℝ) ≤
            (2 * ((r - 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ)) * (((r : ℝ) + 1) * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hQC (by positivity)
          linarith
        calc (2 * ((r - 1 : ℕ) : ℝ) * (Q : ℝ) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
                ((k * nlen : ℕ) : ℝ) * (nlen : ℝ)) * qRatio ^ (b - 1) *
                (lam ^ (nlen - 2 * b) * ρ ^ b)
            ≤ (2 * ((r - 1 : ℕ) : ℝ) * (((r : ℝ) + 1) * (D : ℝ)) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
                ((k * nlen : ℕ) : ℝ) * (nlen : ℝ)) * qRatio ^ (b - 1) * lam ^ (nlen / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hQstep (pow_nonneg hqRatio_nn _)) hpow_lam
                (by positivity) (by positivity)
          _ = (2 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
                ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2)) * qRatio ^ (b - 1) := by
              ring
      calc ∑ b ∈ Finset.Icc 1 (nlen / 2), _
          ≤ ∑ b ∈ Finset.Icc 1 (nlen / 2),
              ((2 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
                ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2)) * qRatio ^ (b - 1)) :=
            Finset.sum_le_sum hterm_b
        _ = (2 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2)) *
              ∑ b ∈ Finset.Icc 1 (nlen / 2), qRatio ^ (b - 1) := by rw [← Finset.mul_sum]
        _ ≤ (2 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hshift : ∑ b ∈ Finset.Icc 1 (nlen / 2), qRatio ^ (b - 1) =
                ∑ i ∈ Finset.Icc 0 (nlen / 2 - 1), qRatio ^ i := by
              refine Finset.sum_nbij (fun b => b - 1) ?_ ?_ ?_ ?_
              · intro b hb; rcases Finset.mem_Icc.1 hb with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
              · intro b₁ hb₁ b₂ hb₂ hEq; rcases Finset.mem_Icc.1 hb₁ with ⟨h1, _⟩
                rcases Finset.mem_Icc.1 hb₂ with ⟨h2, _⟩; dsimp only at hEq; omega
              · intro i hi; rcases Finset.mem_Icc.1 hi with ⟨h1, h2⟩
                exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
              · intro _ _; rfl
            rw [hshift]
            have hsum := sum_Icc_pow_le hqRatio_nn (by linarith) 0 (nlen / 2 - 1)
            refine hsum.trans ?_
            rw [pow_zero, div_le_iff₀ (by linarith : 0 < 1 - qRatio)]
            linarith
        _ = 4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
              ((k * nlen : ℕ) : ℝ) * (nlen : ℝ) * (D : ℝ) * lam ^ (nlen / 2) := by ring
    exact (add_le_add hW1 hW2).trans hdecay
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact one_le_pow₀ hk1r
  exact moment_tail_of_expansion μ M (fun ω => (hyperColorHost H L' g).vac (M ω))
    (fun ω => (hyperPathPairs H nlen (hyperColoringOf L' (M ω)) v).card)
    stF stH Inv hInv_mono (∅, ∅) rfl rfl ⟨by simp, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
    k hpStar_pos.le zero_le_one (by positivity) zero_le_one (by positivity)
    (fun st hInv => by
      simp only [stF, stH, Finset.empty_subset, and_true, Finset.card_empty, pow_zero, mul_one]
      exact hjoint st.1 hInv.1)
    Ext hExt_inv hExt_cover hExt_weight (by linarith)

end HyperPathPairsMoment

end

end CFJM.Erasure
