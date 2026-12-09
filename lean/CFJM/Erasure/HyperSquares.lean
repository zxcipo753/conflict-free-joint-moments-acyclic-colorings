import CFJM.Erasure.HyperMoments

/-!
# Hypergraph Mixed-Square Moment Tail (`hyperMixedSquareColors_tail_le`)

Implements Section 4.5 (`eq:del` + `lem:squares`) for `r`-uniform hypergraphs (`bergeCommon`):
bounds `Pr(w * D < |hyperMixedSquareColors H (hyperErase H g L Φ) e|) ≤ (10⁻¹)^k` using
`moment_tail_of_expansion` with:
- State `(F, Hset, Vset)` tracking prescribed assignments, prescribed vacant jobs, and all named
  vertices (initialized with `Vset₀ = H.verts e`),
- Omitted arms touching `Vset \ {v_i}` (`≤ r^2 * m₀ * (1 + k * (L + 4))`),
- Exceptional opposites meeting `Vset` (`O(k * L) = o(D)` without certificate),
- Fresh opposites certified by original vacancy (`η`), disjoint cycle (`[g, L]`), disjoint
  `(L / 2 - 1)`-segment, or unified stopped-at-first-shared-pin path (`1 ≤ u ≤ L`).
-/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

section HyperSquaresMoment

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
  (L' : Fin m → Finset (Fin N))

set_option maxHeartbeats 2400000 in
/-- **Hypergraph mixed-square moment tail (`lem:squares` + `eq:del`)**:
Under the unconditional joint inclusion/vacancy bound `pStar^|F| * η^|Hset|` (with `pStar = ρ / D`),
`Pr(w * D < |hyperMixedSquareColors H (hyperErase H g L Φ) e|) ≤ (10⁻¹)^k`. -/
theorem hyperMixedSquareColors_tail_le
    {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (M : Ω → Finset (HyperAssign L'))
    {D Q m₀ g L k : ℕ} {ρ η w : ℝ}
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀)
    (hg4 : 4 ≤ g) (hgL : g ≤ L) (hL16 : 16 ≤ L) (hLe : Even L) (hk1 : 1 ≤ k)
    (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    (hQ : ∀ e : Fin m, (L' e).card ≤ Q)
    (hQC : (Q : ℝ) ≤ ((r : ℝ) + 1) * (D : ℝ))
    (hρ0 : 0 < ρ) (hlam1 : ((r - 1 : ℕ) : ℝ) * ρ < 1)
    (hη0 : 0 ≤ η) (hw0 : 0 < w)
    (hcf : ∀ ω, (hyperColorHost H L' g).IsConflictFree (M ω))
    (hjoint : ∀ (F : Finset (HyperAssign L')) (Hset : Finset (HyperRes n m N)),
      Hset ⊆ (hyperColorHost H L' g).targets →
      F.card + Hset.card ≤ k * (L + 4) + k →
      μ.probOf {ω | F ⊆ M ω ∧ Hset ⊆ (hyperColorHost H L' g).vac (M ω)} ≤
        (ρ / (D : ℝ)) ^ F.card * η ^ Hset.card)
    (hmain_ineq :
      let lam := ((r - 1 : ℕ) : ℝ) * ρ
      let C_omit : ℝ := (r : ℝ) ^ 2 * (m₀ : ℝ) * ((1 + k * (L + 4) : ℕ) : ℝ)
      let W_exc : ℝ := (r : ℝ) ^ 2 * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) ^ 2 * ((r : ℝ) + 1) *
        ((1 + k * (L + 4) : ℕ) : ℝ)
      let K_arm : ℝ := (r : ℝ) * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) * ((r : ℝ) + 1)
      let B_del : ℝ :=
        η +
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * lam ^ (g - 2) / (1 - lam) +
        (r : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ) * lam ^ (L / 2 - 2) +
        (r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) * (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ)) / (1 - lam)
      10 * (C_omit + (W_exc + K_arm * (D : ℝ) * B_del)) ≤ w * (D : ℝ))
    (e : Fin m) :
    μ.probOf {ω | w * (D : ℝ) <
      ((hyperMixedSquareColors H (hyperErase H g L (hyperColoringOf L' (M ω))) e).card : ℝ)} ≤
      (10 : ℝ)⁻¹ ^ k := by
  let pStar : ℝ := ρ / (D : ℝ)
  let lam : ℝ := ((r - 1 : ℕ) : ℝ) * ρ
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
  have hpStar_pos : 0 < pStar := div_pos hρ0 hDpos
  have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have hlam0 : 0 ≤ lam := by positivity
  have hρ_le_lam : ρ ≤ lam := le_mul_of_one_le_left hρ0.le hr1_ge1
  have hρ_le1 : ρ ≤ 1 := hρ_le_lam.trans hlam1.le
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  -- State = `(F, Hset, Vset)`
  let State := Finset (HyperAssign L') × Finset (HyperRes n m N) × Finset (Fin n)
  let stF : State → Finset (HyperAssign L') := fun st => st.1
  let stH : State → Finset (HyperRes n m N) := fun st => st.2.1
  let Inv : ℕ → State → Prop := fun step st =>
    st.1.card ≤ step * (L + 4) ∧
    st.2.1.card ≤ step ∧
    st.2.1 ⊆ (hyperColorHost H L' g).targets ∧
    st.2.2.card ≤ r * (1 + step * (L + 4)) ∧
    H.verts e ⊆ st.2.2 ∧
    (∀ x ∈ st.1, H.verts x.1.1 ⊆ st.2.2) ∧
    (∀ f : Fin m, Sum.inl f ∈ st.2.1 → H.verts f ⊆ st.2.2)
  have hInv_mono : ∀ step st, Inv step st → Inv (step + 1) st := by
    intro step st ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1.trans (Nat.mul_le_mul_right (L + 4) (Nat.le_succ step)), by omega, h3, ?_, h5, h6, h7⟩
    calc st.2.2.card ≤ r * (1 + step * (L + 4)) := h4
      _ ≤ r * (1 + (step + 1) * (L + 4)) :=
          Nat.mul_le_mul_left r (Nat.add_le_add_left (Nat.mul_le_mul_right (L + 4) (Nat.le_succ step)) 1)
  -- Helper: build arm pair `{⟨(arm₁, a), ha1⟩, ⟨(arm₂, a), ha2⟩}`
  let armPair (arm₁ arm₂ : Fin m) (a : Fin N) (ha1 : a ∈ L' arm₁) (ha2 : a ∈ L' arm₂) :
      Finset (HyperAssign L') :=
    {⟨(arm₁, a), ha1⟩, ⟨(arm₂, a), ha2⟩}
  -- Branch A: exceptional opposite meeting `st.2.2`
  let extExc (st : State) : Family (State × Fin N) :=
    Family.branch st.2.2 fun z =>
    Family.branch (H.verts e) fun v₁ =>
    Family.branch ((H.verts e).erase v₁) fun v₂ =>
    Family.branch (edgesAt H v₁) fun arm₁ =>
    Family.branch ((H.verts arm₁).erase v₁) fun w₁ =>
    Family.guard (w₁ ≠ z)
      (Family.branch (edgesThrough H w₁ z) fun f =>
       Family.branch ((H.verts f).erase w₁) fun w₂ =>
       Family.guard (w₂ ≠ v₂)
         (Family.branch (edgesThrough H v₂ w₂) fun arm₂ =>
          Family.branch (L' arm₁) fun a =>
            if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
              let F' := st.1 ∪ armPair arm₁ arm₂ a h.1 h.2
              let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f
              Family.guard (F'.card - st.1.card = 2)
                (Family.one ((F', st.2.1, V'), a))
            else Family.empty))
  -- Common square prefix for Case B (`Disjoint (H.verts f) st.2.2`)
  let squarePrefix (body : Fin m → Fin m → Fin m → Fin N → Family (State × Fin N)) :
      Family (State × Fin N) :=
    Family.branch (H.verts e) fun v₁ =>
    Family.branch ((H.verts e).erase v₁) fun v₂ =>
    Family.branch (edgesAt H v₁) fun arm₁ =>
    Family.branch ((H.verts arm₁).erase v₁) fun w₁ =>
    Family.branch (edgesAt H v₂) fun arm₂ =>
    Family.branch ((H.verts arm₂).erase v₂) fun w₂ =>
    Family.guard (w₁ ≠ w₂)
      (Family.branch (edgesThrough H w₁ w₂) fun f =>
       Family.branch (L' arm₁) fun a =>
         body arm₁ arm₂ f a)
  -- Sub-body B1: original vacancy `Φ f = none`
  let bodyVac (st : State) (arm₁ arm₂ f : Fin m) (a : Fin N) : Family (State × Fin N) :=
    if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
      let F' := st.1 ∪ armPair arm₁ arm₂ a h.1 h.2
      let H' := insert (Sum.inl f) st.2.1
      let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f
      Family.guard (F'.card - st.1.card = 2 ∧ H'.card - st.2.1.card = 1)
        (Family.one ((F', H', V'), a))
    else Family.empty
  -- Sub-body B2a: disjoint alternating cycle of length `j ∈ [g, L]` through `f`
  let bodyCyc (st : State) (arm₁ arm₂ f : Fin m) (a : Fin N) : Family (State × Fin N) :=
    if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
      Family.branch ((Finset.Icc g L).filter Even) fun j =>
      Family.branch (H.verts f) fun u₀ =>
      Family.branch ((H.verts f).erase u₀) fun u₁ =>
      Family.branch (gapSeqFam H (j - 1) u₁ u₀).nodes fun idx =>
        let es_gap := (gapSeqFam H (j - 1) u₁ u₀).value idx
        match es_gap with
        | [] => Family.empty
        | e₁ :: _ =>
          Family.branch (L' f) fun c_f =>
          Family.branch (L' e₁) fun c_other =>
            if hcf' : c_f ∈ L' f then
              let F' := st.1 ∪ armPair arm₁ arm₂ a h.1 h.2 ∪
                insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_gap c_other c_f)
              let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_gap
              Family.guard (F'.card - st.1.card = j + 2)
                (Family.one ((F', st.2.1, V'), a))
            else Family.empty
    else Family.empty
  -- Sub-body B3a: disjoint alternating `(L / 2 - 1)`-segment from `f`
  let bodySeg (st : State) (arm₁ arm₂ f : Fin m) (a : Fin N) : Family (State × Fin N) :=
    if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
      Family.branch (H.verts f) fun u₀ =>
      Family.branch (openSeqFam H (L / 2 - 1) u₀).nodes fun idx =>
        let es_seg := (openSeqFam H (L / 2 - 1) u₀).value idx
        match es_seg with
        | [] => Family.empty
        | e₁ :: _ =>
          Family.branch (L' f) fun c_f =>
          Family.branch (L' e₁) fun c_other =>
            if hcf' : c_f ∈ L' f then
              let F' := st.1 ∪ armPair arm₁ arm₂ a h.1 h.2 ∪
                insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_seg c_other c_f)
              let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_seg
              Family.guard (F'.card - st.1.card = L / 2 + 2)
                (Family.one ((F', st.2.1, V'), a))
            else Family.empty
    else Family.empty
  -- Sub-body B2b/B3b (unified): stopped at first shared pin `y ∈ st.1` after `u ∈ [1, L]` fresh edges
  let bodyStop (st : State) (arm₁ arm₂ f : Fin m) (a : Fin N) : Family (State × Fin N) :=
    if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
      Family.branch (Finset.Icc 1 L) fun u =>
      Family.branch st.1 fun y =>
      Family.branch (H.verts f) fun u₀ =>
      Family.branch (H.verts y.1.1) fun u₁ =>
      Family.branch (gapSeqFam H u u₀ u₁).nodes fun idx =>
        let es_gap := (gapSeqFam H u u₀ u₁).value idx
        match es_gap with
        | [] => Family.empty
        | e₁ :: _ =>
          if Even u then
            Family.branch (L' f) fun c_f =>
              if hcf' : c_f ∈ L' f then
                let F' := st.1 ∪ armPair arm₁ arm₂ a h.1 h.2 ∪
                  insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_gap y.1.2 c_f)
                let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_gap
                Family.guard (F'.card - st.1.card = u + 3)
                  (Family.one ((F', st.2.1, V'), a))
              else Family.empty
          else
            if hcf' : y.1.2 ∈ L' f then
              Family.branch (L' e₁) fun c_other =>
                let F' := st.1 ∪ armPair arm₁ arm₂ a h.1 h.2 ∪
                  insert (⟨(f, y.1.2), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_gap c_other y.1.2)
                let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_gap
                Family.guard (F'.card - st.1.card = u + 3)
                  (Family.one ((F', st.2.1, V'), a))
            else Family.empty
    else Family.empty
  let bodyAll (st : State) (arm₁ arm₂ f : Fin m) (a : Fin N) : Family (State × Fin N) :=
    ((bodyVac st arm₁ arm₂ f a).append (bodyCyc st arm₁ arm₂ f a)).append
      ((bodySeg st arm₁ arm₂ f a).append (bodyStop st arm₁ arm₂ f a))
  let ExtObj (st : State) : Family (State × Fin N) :=
    (extExc st).append (squarePrefix (bodyAll st))
  let Ext : ℕ → State → Family State := fun _ st => Family.mapVal Prod.fst (ExtObj st)
  -- Helper: check `Inv (step + 1)` when adding `arm₁, arm₂, f` plus a list `es_extra` of length `≤ L`
  have hInv_add : ∀ {step : ℕ} {st : State} (_hInv : Inv step st)
      {arm₁ arm₂ f : Fin m} {a : Fin N} (ha1 : a ∈ L' arm₁) (ha2 : a ∈ L' arm₂)
      (extraF : Finset (HyperAssign L')) (es_extra : List (Fin m)) (H' : Finset (HyperRes n m N)),
      extraF.card ≤ L + 2 →
      es_extra.length ≤ L + 1 →
      (∀ x ∈ extraF, x.1.1 = f ∨ x.1.1 ∈ es_extra) →
      (H' = st.2.1 ∨ H' = insert (Sum.inl f) st.2.1) →
      Inv (step + 1) (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraF, H',
        st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_extra) ∧
      st.1 ⊆ st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraF ∧
      st.2.1 ⊆ H' := by
    intro step st ⟨hFc, hHc, hHtgt, hVc, hVe, hFV, hHV⟩ arm₁ arm₂ f a ha1 ha2 extraF es_extra H'
      hEF_card hes_len hEF_edge hH_cases
    have harm_card : (armPair arm₁ arm₂ a ha1 ha2).card ≤ 2 := Finset.card_le_two
    have hV_sub : st.2.2 ⊆ st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_extra :=
      Finset.subset_union_left.trans (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Finset.subset_union_left.trans Finset.subset_union_left, ?_⟩
    · calc (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraF).card
          ≤ (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2).card + extraF.card := Finset.card_union_le _ _
        _ ≤ st.1.card + (armPair arm₁ arm₂ a ha1 ha2).card + extraF.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ step * (L + 4) + 2 + (L + 2) := by omega
        _ = (step + 1) * (L + 4) := by ring
    · rcases hH_cases with rfl | rfl
      · exact hHc.trans (Nat.le_succ step)
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hHc)
    · rcases hH_cases with rfl | rfl
      · exact hHtgt
      · exact Finset.insert_subset (Finset.mem_image.2 ⟨f, Finset.mem_univ _, rfl⟩) hHtgt
    · calc (st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_extra).card
          ≤ st.2.2.card + (H.verts arm₁).card + (H.verts arm₂).card + (H.verts f).card +
              (listEdgeVerts H es_extra).card := by
            have h1 := Finset.card_union_le (st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f) (listEdgeVerts H es_extra)
            have h2 := Finset.card_union_le (st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂) (H.verts f)
            have h3 := Finset.card_union_le (st.2.2 ∪ H.verts arm₁) (H.verts arm₂)
            have h4 := Finset.card_union_le st.2.2 (H.verts arm₁)
            omega
        _ ≤ r * (1 + step * (L + 4)) + r + r + r + r * es_extra.length := by
            rw [H.unif arm₁, H.unif arm₂, H.unif f]
            have := card_listEdgeVerts_le H es_extra; omega
        _ ≤ r * (1 + step * (L + 4)) + r + r + r + r * (L + 1) := by
            have := Nat.mul_le_mul_left r hes_len; omega
        _ = r * (1 + (step + 1) * (L + 4)) := by ring
    · exact hVe.trans hV_sub
    · intro x hx
      rcases Finset.mem_union.1 hx with hx12 | hx3
      · rcases Finset.mem_union.1 hx12 with hx1 | hx2
        · exact (hFV x hx1).trans hV_sub
        · rcases Finset.mem_insert.1 hx2 with rfl | hx2'
          · exact Finset.subset_union_right.trans (Finset.subset_union_left.trans
              (Finset.subset_union_left.trans Finset.subset_union_left))
          · rw [Finset.mem_singleton.1 hx2']
            exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · rcases hEF_edge x hx3 with hxf | hxes
        · rw [hxf]; exact Finset.subset_union_right.trans Finset.subset_union_left
        · exact (verts_sub_listEdgeVerts H hxes).trans Finset.subset_union_right
    · intro f' hf'
      rcases hH_cases with rfl | rfl
      · exact (hHV f' hf').trans hV_sub
      · rcases Finset.mem_insert.1 hf' with heq | hf''
        · injection heq with heq'; rw [heq']
          exact Finset.subset_union_right.trans Finset.subset_union_left
        · exact (hHV f' hf'').trans hV_sub
    · rcases hH_cases with rfl | rfl
      · exact Finset.Subset.rfl
      · exact Finset.subset_insert _ _
  -- Invariant preservation for `Ext`
  have hExt_inv : ∀ step < k, ∀ st, Inv step st → ∀ st', (Ext step st).Has st' →
      Inv (step + 1) st' ∧ stF st ⊆ stF st' ∧ stH st ⊆ stH st' := by
    intro step _ st hInv st' hHas
    rw [Family.has_mapVal_iff] at hHas
    rcases hHas with ⟨⟨st'', a⟩, hObj, rfl⟩
    dsimp only
    rcases Family.has_append_iff.1 hObj with hExc | hSq
    · simp only [extExc, Family.has_branch_iff, Family.has_guard_iff] at hExc
      rcases hExc with ⟨_, _, _, _, _, _, arm₁, _, _, _, _, f, _, _, _, _, arm₂, _, a', _, hif⟩
      split_ifs at hif with ha
      · rcases Family.has_guard_iff.1 hif with ⟨_, hone⟩
        rw [Family.has_one_iff] at hone
        have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
        have h := hInv_add (f := f) hInv ha.1 ha.2 ∅ [] st.2.1 (by simp) (by simp)
          (fun _ hx => (Finset.notMem_empty _ hx).elim) (Or.inl rfl)
        refine ⟨?_, Finset.subset_union_left, Finset.Subset.rfl⟩
        simpa [listEdgeVerts] using h.1
      · exact (Family.has_empty_iff hif).elim
    · simp only [squarePrefix, Family.has_branch_iff, Family.has_guard_iff] at hSq
      rcases hSq with ⟨_, _, _, _, arm₁, _, _, _, arm₂, _, _, _, _, f, _, a', _, hBody⟩
      rcases Family.has_append_iff.1 hBody with hB12 | hB34
      · rcases Family.has_append_iff.1 hB12 with hB1 | hB2
        · -- `bodyVac`
          dsimp [bodyVac] at hB1
          split_ifs at hB1 with ha
          · rcases Family.has_guard_iff.1 hB1 with ⟨_, hone⟩
            rw [Family.has_one_iff] at hone
            have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
            have h := hInv_add (f := f) hInv ha.1 ha.2 ∅ [] (insert (Sum.inl f) st.2.1) (by simp) (by simp)
              (fun _ hx => (Finset.notMem_empty _ hx).elim) (Or.inr rfl)
            refine ⟨?_, Finset.subset_union_left, Finset.subset_insert _ _⟩
            simpa [listEdgeVerts] using h.1
          · exact (Family.has_empty_iff hB1).elim
        · -- `bodyCyc`
          dsimp [bodyCyc] at hB2
          split_ifs at hB2 with ha
          · simp only [Family.has_branch_iff] at hB2
            rcases hB2 with ⟨j, hj, u₀, _, u₁, _, idx, hidx, hmatch⟩
            rcases Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1 with ⟨hgj, hjL⟩
            have hlen : ((gapSeqFam H (j - 1) u₁ u₀).value idx).length = j - 1 :=
              gapSeqFam_length H ⟨idx, hidx, rfl⟩
            generalize hes : (gapSeqFam H (j - 1) u₁ u₀).value idx = es_gap at hmatch hlen
            cases es_gap with
            | nil => exact (Family.has_empty_iff hmatch).elim
            | cons e₁ tl =>
              simp only [Family.has_branch_iff] at hmatch
              rcases hmatch with ⟨c_f, hcf', c_other, _, hif⟩
              simp only [hcf', ↓reduceDIte] at hif
              rcases Family.has_guard_iff.1 hif with ⟨_, hone⟩
              rw [Family.has_one_iff] at hone
              have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
              refine hInv_add hInv ha.1 ha.2 _ (e₁ :: tl) st.2.1 ?_ (by omega) ?_ (Or.inl rfl)
              · calc (insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' (e₁ :: tl) c_other c_f)).card
                    ≤ (hyperAltListSet L' (e₁ :: tl) c_other c_f).card + 1 := Finset.card_insert_le _ _
                  _ ≤ (e₁ :: tl).length + 1 := Nat.add_le_add_right (hyperAltListSet_card_le L' _ _ _) 1
                  _ ≤ L + 2 := by omega
              · intro x hx
                rcases Finset.mem_insert.1 hx with rfl | hx'
                · exact Or.inl rfl
                · exact Or.inr (hyperAltListSet_mem_edges L' hx')
          · exact (Family.has_empty_iff hB2).elim
      · rcases Family.has_append_iff.1 hB34 with hB3 | hB4
        · -- `bodySeg`
          dsimp [bodySeg] at hB3
          split_ifs at hB3 with ha
          · simp only [Family.has_branch_iff] at hB3
            rcases hB3 with ⟨u₀, _, idx, hidx, hmatch⟩
            have hlen : ((openSeqFam H (L / 2 - 1) u₀).value idx).length = L / 2 - 1 :=
              openSeqFam_length H ⟨idx, hidx, rfl⟩
            generalize hes : (openSeqFam H (L / 2 - 1) u₀).value idx = es_seg at hmatch hlen
            cases es_seg with
            | nil => exact (Family.has_empty_iff hmatch).elim
            | cons e₁ tl =>
              simp only [Family.has_branch_iff] at hmatch
              rcases hmatch with ⟨c_f, hcf', c_other, _, hif⟩
              simp only [hcf', ↓reduceDIte] at hif
              rcases Family.has_guard_iff.1 hif with ⟨_, hone⟩
              rw [Family.has_one_iff] at hone
              have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
              refine hInv_add hInv ha.1 ha.2 _ (e₁ :: tl) st.2.1 ?_ (by omega) ?_ (Or.inl rfl)
              · calc (insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' (e₁ :: tl) c_other c_f)).card
                    ≤ (hyperAltListSet L' (e₁ :: tl) c_other c_f).card + 1 := Finset.card_insert_le _ _
                  _ ≤ (e₁ :: tl).length + 1 := Nat.add_le_add_right (hyperAltListSet_card_le L' _ _ _) 1
                  _ ≤ L + 2 := by omega
              · intro x hx
                rcases Finset.mem_insert.1 hx with rfl | hx'
                · exact Or.inl rfl
                · exact Or.inr (hyperAltListSet_mem_edges L' hx')
          · exact (Family.has_empty_iff hB3).elim
        · -- `bodyStop`
          dsimp [bodyStop] at hB4
          split_ifs at hB4 with ha
          · simp only [Family.has_branch_iff] at hB4
            rcases hB4 with ⟨u, huIcc, y, _, u₀, _, u₁, _, idx, hidx, hmatch⟩
            rcases Finset.mem_Icc.1 huIcc with ⟨hu1, huL⟩
            have hlen : ((gapSeqFam H u u₀ u₁).value idx).length = u :=
              gapSeqFam_length H ⟨idx, hidx, rfl⟩
            generalize hes : (gapSeqFam H u u₀ u₁).value idx = es_gap at hmatch hlen
            cases es_gap with
            | nil => exact (Family.has_empty_iff hmatch).elim
            | cons e₁ tl =>
              by_cases hevu : Even u
              · simp only [hevu, ↓reduceIte, Family.has_branch_iff] at hmatch
                rcases hmatch with ⟨c_f, hcf', hif⟩
                simp only [hcf', ↓reduceDIte] at hif
                rcases Family.has_guard_iff.1 hif with ⟨_, hone⟩
                rw [Family.has_one_iff] at hone
                have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
                refine hInv_add hInv ha.1 ha.2 _ (e₁ :: tl) st.2.1 ?_ (by omega) ?_ (Or.inl rfl)
                · calc (insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' (e₁ :: tl) y.1.2 c_f)).card
                      ≤ (hyperAltListSet L' (e₁ :: tl) y.1.2 c_f).card + 1 := Finset.card_insert_le _ _
                    _ ≤ (e₁ :: tl).length + 1 := Nat.add_le_add_right (hyperAltListSet_card_le L' _ _ _) 1
                    _ ≤ L + 2 := by omega
                · intro x hx
                  rcases Finset.mem_insert.1 hx with rfl | hx'
                  · exact Or.inl rfl
                  · exact Or.inr (hyperAltListSet_mem_edges L' hx')
              · simp only [hevu, ↓reduceIte] at hmatch
                by_cases hcf' : y.1.2 ∈ L' f
                · simp only [hcf', ↓reduceDIte, Family.has_branch_iff] at hmatch
                  rcases hmatch with ⟨c_other, _, hguard⟩
                  rcases Family.has_guard_iff.1 hguard with ⟨_, hone⟩
                  rw [Family.has_one_iff] at hone
                  have hst_eq := congrArg Prod.fst hone; dsimp only at hst_eq; subst hst_eq
                  refine hInv_add hInv ha.1 ha.2 _ (e₁ :: tl) st.2.1 ?_ (by omega) ?_ (Or.inl rfl)
                  · calc (insert (⟨(f, y.1.2), hcf'⟩ : HyperAssign L') (hyperAltListSet L' (e₁ :: tl) c_other y.1.2)).card
                        ≤ (hyperAltListSet L' (e₁ :: tl) c_other y.1.2).card + 1 := Finset.card_insert_le _ _
                      _ ≤ (e₁ :: tl).length + 1 := Nat.add_le_add_right (hyperAltListSet_card_le L' _ _ _) 1
                      _ ≤ L + 2 := by omega
                  · intro x hx
                    rcases Finset.mem_insert.1 hx with rfl | hx'
                    · exact Or.inl rfl
                    · exact Or.inr (hyperAltListSet_mem_edges L' hx')
                · simp only [hcf', ↓reduceDIte] at hmatch
                  exact (Family.has_empty_iff hmatch).elim
          · exact (Family.has_empty_iff hB4).elim
  -- One-step cover
  let C_omit : ℝ := (r : ℝ) ^ 2 * (m₀ : ℝ) * ((1 + k * (L + 4) : ℕ) : ℝ)
  have hCpos : 0 < C_omit := by
    have hLpos : 0 < L := (lt_of_lt_of_le (by decide : 0 < 4) hg4).trans_le hgL
    have hslots : 0 < k * (L + 4) := Nat.mul_pos hk1 (Nat.add_pos_left hLpos 4)
    exact mul_pos (mul_pos (pow_pos (Nat.cast_pos.2 (by omega : 0 < r)) 2) (Nat.cast_pos.2 hm₀))
      (Nat.cast_pos.2 (hslots.trans_le (Nat.le_add_left _ 1)))
  have hExt_cover : ∀ step < k, ∀ st, Inv step st → ∀ ω,
      stF st ⊆ M ω → stH st ⊆ (hyperColorHost H L' g).vac (M ω) →
      ((hyperMixedSquareColors H (hyperErase H g L (hyperColoringOf L' (M ω))) e).card : ℝ) ≤
        C_omit +
          (Ext step st).eval (fun st' =>
            if stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) then 1 else 0) := by
    intro step hstep st ⟨_, _, _, hVc, _, hFV, hHV⟩ ω hFM hHv
    let Φ := hyperColoringOf L' (M ω)
    let Φ₁ := hyperErase H g L Φ
    have hMmatch : (hyperColorHost H L' g).IsMatching (M ω) := (hcf ω).1
    have hprop : IsProperPartialHyperEdgeColoring H Φ := hyperColoringOf_proper H L' hMmatch
    let S := hyperMixedSquareColors H Φ₁ e
    let isOmit (a : Fin N) : Prop :=
      ∃ v ∈ H.verts e, ∃ z ∈ st.2.2, z ≠ v ∧ ∃ arm ∈ edgesThrough H v z, Φ arm = some a
    let S_omit := S.filter isOmit
    let S_ret := S.filter fun a => ¬ isOmit a
    have hS_split : S.card = S_omit.card + S_ret.card :=
      (Finset.card_filter_add_card_filter_not (s := S) isOmit).symm
    have homit_le : (S_omit.card : ℝ) ≤ C_omit := by
      -- Map each `a ∈ S_omit` into the triples `(v, z, arm)` with `v ∈ H.verts e`, `z ∈ st.2.2`, `z ≠ v`, `arm ∈ edgesThrough H v z`
      let omitFam : Family (Fin N) :=
        Family.branch (H.verts e) fun v =>
        Family.branch st.2.2 fun z =>
        Family.guard (z ≠ v)
          (Family.branch (edgesThrough H v z) fun arm =>
            match Φ arm with
            | none => Family.empty
            | some c => Family.one c)
      have hcov_omit : ∀ a ∈ S_omit, omitFam.Has a := by
        intro a ha
        rcases (Finset.mem_filter.1 ha).2 with ⟨v, hv, z, hz, hzv, arm, harm, hΦa⟩
        refine Family.has_branch _ _ hv ?_
        refine Family.has_branch _ _ hz ?_
        refine Family.has_guard hzv ?_
        refine Family.has_branch _ _ harm ?_
        rw [hΦa]; exact Family.has_one a
      have hcard_le : (S_omit.card : ℝ) ≤ omitFam.eval (fun _ => (1 : ℝ)) := by
        have hsub : S_omit ⊆ omitFam.nodes.image omitFam.value := by
          intro a ha; rcases hcov_omit a ha with ⟨i, hi, rfl⟩; exact Finset.mem_image.2 ⟨i, hi, rfl⟩
        calc (S_omit.card : ℝ) ≤ ((omitFam.nodes.image omitFam.value).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ (omitFam.nodes.card : ℝ) := by exact_mod_cast Finset.card_image_le
          _ = omitFam.eval (fun _ => (1 : ℝ)) := by simp [Family.eval]
      refine hcard_le.trans ?_
      dsimp [omitFam]; simp only [Family.eval_branch, Family.eval_guard]
      have hstep_z : ∀ v ∈ H.verts e, ∀ z ∈ st.2.2,
          (if z ≠ v then ∑ arm ∈ edgesThrough H v z,
            (match Φ arm with | none => Family.empty | some c => Family.one c).eval (fun _ => (1 : ℝ)) else 0) ≤
          (m₀ : ℝ) := by
        intro v _ z _
        split_ifs with hzv
        · calc ∑ arm ∈ edgesThrough H v z, _
              ≤ ∑ _arm ∈ edgesThrough H v z, (1 : ℝ) := Finset.sum_le_sum fun arm _ => by
                cases Φ arm <;> simp
            _ = ((edgesThrough H v z).card : ℝ) := by simp
            _ ≤ (m₀ : ℝ) := by exact_mod_cast hcod v z hzv.symm
        · exact Nat.cast_nonneg _
      have hVc_k : st.2.2.card ≤ r * (1 + k * (L + 4)) :=
        hVc.trans (Nat.mul_le_mul_left r (Nat.add_le_add_left (Nat.mul_le_mul_right (L + 4) hstep.le) 1))
      calc ∑ v ∈ H.verts e, ∑ z ∈ st.2.2, _
          ≤ ∑ _v ∈ H.verts e, ∑ _z ∈ st.2.2, (m₀ : ℝ) :=
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => hstep_z v hv z hz
        _ = (r : ℝ) * ((st.2.2.card : ℝ) * (m₀ : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, H.unif]
        _ ≤ (r : ℝ) * (((r * (1 + k * (L + 4)) : ℕ) : ℝ) * (m₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hVc_k) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ = C_omit := by dsimp [C_omit]; push_cast; ring
    -- Unified stopped-pin helper for Case B2b & Case B3b!
    have hstop_has : ∀ {arm₁ arm₂ f : Fin m} {a : Fin N}
        (ha1 : a ∈ L' arm₁) (ha2 : a ∈ L' arm₂)
        (harm1M : (⟨(arm₁, a), ha1⟩ : HyperAssign L') ∈ M ω)
        (harm2M : (⟨(arm₂, a), ha2⟩ : HyperAssign L') ∈ M ω)
        (harm_disj : Disjoint st.1 (armPair arm₁ arm₂ a ha1 ha2))
        (harm12 : arm₁ ≠ arm₂) (hfa1 : f ≠ arm₁) (hfa2 : f ≠ arm₂)
        (hf_disjV : Disjoint (H.verts f) st.2.2)
        (c_f c_other : Fin N) (hcf_col : Φ f = some c_f)
        {ulen : ℕ} (huL : ulen ≤ L)
        (vs : Fin (ulen + 1) → Fin n) (es : Fin ulen → Fin m)
        (hv0f : vs 0 ∈ H.verts f)
        (hv_ne : ∀ t : Fin ulen, vs t.castSucc ≠ vs t.succ)
        (hv_l : ∀ t : Fin ulen, vs t.castSucc ∈ H.verts (es t))
        (hv_r : ∀ t : Fin ulen, vs t.succ ∈ H.verts (es t))
        (hes_inj : Function.Injective es)
        (hes_nef : ∀ t : Fin ulen, es t ≠ f)
        (hes_nea1 : ∀ t : Fin ulen, es t ≠ arm₁)
        (hes_nea2 : ∀ t : Fin ulen, es t ≠ arm₂)
        (hes_col : ∀ t : Fin ulen, Φ (es t) = some (if Even t.1 then c_other else c_f))
        (hsh : ∃ t : Fin ulen, ∃ h : (if Even t.1 then c_other else c_f) ∈ L' (es t),
          (⟨(es t, if Even t.1 then c_other else c_f), h⟩ : HyperAssign L') ∈ st.1),
        ∃ st', (bodyStop st arm₁ arm₂ f a).Has (st', a) ∧
          stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) := by
      intro arm₁ arm₂ f a ha1 ha2 harm1M harm2M harm_disj harm12 hfa1 hfa2 hf_disjV
        c_f c_other hcf_col ulen huL vs es hv0f hv_ne hv_l hv_r hes_inj hes_nef hes_nea1 hes_nea2 hes_col hsh
      have hcfM := (hyperColoringOf_eq_some_iff H L' hMmatch).1 hcf_col
      have hesM : ∀ t : Fin ulen, ∃ h : (if Even t.1 then c_other else c_f) ∈ L' (es t),
          ⟨(es t, if Even t.1 then c_other else c_f), h⟩ ∈ M ω :=
        fun t => (hyperColoringOf_eq_some_iff H L' hMmatch).1 (hes_col t)
      let fEs : Fin ulen → HyperAssign L' := fun t =>
        ⟨(es t, if Even t.1 then c_other else c_f), (hesM t).1⟩
      let shSet : Finset (Fin ulen) := Finset.univ.filter fun t => fEs t ∈ st.1
      have hsh_ne : shSet.Nonempty := by
        rcases hsh with ⟨t, _, hmem⟩
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩⟩
      obtain ⟨tmin, htmin_mem, htmin_le⟩ := Finset.exists_min_image shSet (fun t => t.1) hsh_ne
      let u := tmin.1
      let y := fEs tmin
      have hy_st1 : y ∈ st.1 := (Finset.mem_filter.1 htmin_mem).2
      have hu1 : 1 ≤ u := by
        by_contra h0
        have hu0 : u = 0 := by omega
        have hzero : tmin.castSucc = 0 := Fin.ext hu0
        have hin := hv_l tmin
        rw [hzero] at hin
        exact Finset.disjoint_left.1 hf_disjV hv0f (hFV y hy_st1 hin)
      have hu_le_L : u ≤ L := le_trans (by have := tmin.2; omega) huL
      let es_pref : Fin u → Fin m := fun t => es ⟨t.1, by have := tmin.2; omega⟩
      let vs_pref : Fin (u + 1) → Fin n := fun t => vs ⟨t.1, by have := tmin.2; omega⟩
      have hgap_has : (gapSeqFam H u (vs 0) (vs tmin.castSucc)).Has (List.ofFn es_pref) :=
        gapSeqFam_has_of_chain H hu1 vs_pref es_pref
          (fun t => hv_ne ⟨t.1, t.isLt.trans tmin.isLt⟩)
          (fun t => hv_l ⟨t.1, t.isLt.trans tmin.isLt⟩)
          (fun t => hv_r ⟨t.1, t.isLt.trans tmin.isLt⟩)
      rcases hgap_has with ⟨idx, hidx, hval⟩
      have hcons : ∃ tl, List.ofFn es_pref = es_pref ⟨0, by omega⟩ :: tl := by
        have hne : List.ofFn es_pref ≠ [] := by
          intro h0; have := congrArg List.length h0; simp at this; omega
        rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hEq⟩
        have hhd : hd = es_pref ⟨0, by omega⟩ := by
          have h0 := congrArg (fun l => l[0]?) hEq
          simp [show 0 < u by omega] at h0; exact h0.symm
        exact ⟨tl, hhd ▸ hEq⟩
      rcases hcons with ⟨tl, hcons⟩
      have hpref_col : ∀ t : Fin u, Φ (es_pref t) = some (if Even t.1 then c_other else c_f) :=
        fun t => hes_col ⟨t.1, by have := tmin.2; omega⟩
      have hpref_inj : Function.Injective es_pref := fun a' b' hab =>
        Fin.ext (by have := congrArg Fin.val (hes_inj hab); dsimp only at this; omega)
      -- Disjointness & cardinality of the `u + 3` new assignments
      let extraSet := insert (⟨(f, c_f), hcfM.1⟩ : HyperAssign L')
        (hyperAltListSet L' (List.ofFn es_pref) c_other c_f)
      have hextra_subM : extraSet ⊆ M ω :=
        Finset.insert_subset hcfM.2 (hyperAltListSet_ofFn_subset_M H L' hMmatch es_pref c_other c_f hpref_col)
      have harm_subM : armPair arm₁ arm₂ a ha1 ha2 ⊆ M ω :=
        Finset.insert_subset harm1M (Finset.singleton_subset_iff.2 harm2M)
      have hf_not_st1 : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉ st.1 := by
        intro hmem
        have hvne : (H.verts f).Nonempty := Finset.card_pos.1 (by rw [H.unif f]; omega)
        rcases hvne with ⟨v', hv'⟩
        exact Finset.disjoint_left.1 hf_disjV hv' (hFV _ hmem hv')
      have hf_not_arm : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉ armPair arm₁ arm₂ a ha1 ha2 := by
        intro hmem
        rcases Finset.mem_insert.1 hmem with heq | hmem'
        · exact hfa1 (congrArg (fun z => z.1.1) heq)
        · exact hfa2 (congrArg (fun z => z.1.1) (Finset.mem_singleton.1 hmem'))
      have hf_not_pref : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉
          hyperAltListSet L' (List.ofFn es_pref) c_other c_f := by
        intro hmem
        have hxe := hyperAltListSet_mem_edges L' hmem
        rw [List.mem_ofFn] at hxe
        rcases hxe with ⟨t, hte⟩
        exact hes_nef ⟨t.1, by have := tmin.2; omega⟩ hte
      have hpref_disj : Disjoint (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2)
          (hyperAltListSet L' (List.ofFn es_pref) c_other c_f) := by
        rw [Finset.disjoint_right]
        intro x hx hmem
        have hxe := hyperAltListSet_mem_edges L' hx
        rw [List.mem_ofFn] at hxe
        rcases hxe with ⟨t, hte⟩
        rcases Finset.mem_union.1 hmem with hst1 | harm
        · have hxM := hFM hst1
          have hcolx : Φ x.1.1 = some x.1.2 := (hyperColoringOf_eq_some_iff H L' hMmatch).2 ⟨x.2, hxM⟩
          have hcolt := hpref_col t; rw [hte] at hcolt
          have hceq : x.1.2 = if Even t.1 then c_other else c_f := Option.some.inj (hcolx.symm.trans hcolt)
          have hEq : fEs ⟨t.1, by have := tmin.2; omega⟩ = x := Subtype.ext (Prod.ext hte hceq.symm)
          have hin : (⟨t.1, by have := tmin.2; omega⟩ : Fin ulen) ∈ shSet :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq.symm ▸ hst1⟩
          have hle := htmin_le _ hin
          dsimp only at hle; have := t.2; omega
        · rcases Finset.mem_insert.1 harm with rfl | harm'
          · exact hes_nea1 ⟨t.1, by have := tmin.2; omega⟩ hte
          · have heq := congrArg (fun z => z.1.1) (Finset.mem_singleton.1 harm')
            exact hes_nea2 ⟨t.1, by have := tmin.2; omega⟩ (hte.trans heq)
      have hextra_disj : Disjoint (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2) extraSet := by
        rw [Finset.disjoint_insert_right]
        exact ⟨fun h => (Finset.mem_union.1 h).elim hf_not_st1 hf_not_arm, hpref_disj⟩
      have harm_card : (armPair arm₁ arm₂ a ha1 ha2).card = 2 :=
        Finset.card_pair (fun heq => harm12 (congrArg (fun z => z.1.1) heq))
      have hextra_card : extraSet.card = u + 1 := by
        rw [Finset.card_insert_of_notMem hf_not_pref,
          hyperAltListSet_ofFn_card_eq H L' hMmatch es_pref hpref_inj c_other c_f hpref_col]
      have hdiff : (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet).card - st.1.card = u + 3 := by
        rw [Finset.card_union_of_disjoint hextra_disj, Finset.card_union_of_disjoint harm_disj,
          harm_card, hextra_card]
        omega
      have hu1_in_y : vs tmin.castSucc ∈ H.verts y.1.1 := hv_l tmin
      have hF'_subM : st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet ⊆ M ω :=
        Finset.union_subset (Finset.union_subset hFM harm_subM) hextra_subM
      refine ⟨(st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet, st.2.1,
        st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H (List.ofFn es_pref)),
        ?_, hF'_subM, hHv⟩
      dsimp [bodyStop]
      have ha12 : a ∈ L' arm₁ ∧ a ∈ L' arm₂ := ⟨ha1, ha2⟩
      rw [dite_eq_left ha12]
      refine Family.has_branch _ _ (Finset.mem_Icc.2 ⟨hu1, hu_le_L⟩) ?_
      refine Family.has_branch _ _ hy_st1 ?_
      refine Family.has_branch _ _ hv0f ?_
      refine Family.has_branch _ _ hu1_in_y ?_
      refine Family.has_branch _ _ hidx ?_
      rw [hval, hcons]
      by_cases hevu : Even u
      · simp only [hevu, ↓reduceIte]
        have hycol : y.1.2 = c_other :=
          ite_eq_left (c := Even u) hevu
        refine Family.has_branch _ _ hcfM.1 ?_
        simp only [hcfM.1, ↓reduceDIte]
        rw [← hcons, hycol]
        refine Family.has_guard hdiff ?_
        exact Family.has_one _
      · simp only [hevu, ↓reduceIte]
        have hycol : y.1.2 = c_f :=
          ite_eq_right (c := Even u) hevu
        have hyfL : y.1.2 ∈ L' f := hycol ▸ hcfM.1
        simp only [hyfL, ↓reduceDIte]
        have hc_otherL : c_other ∈ L' (es_pref ⟨0, by omega⟩) := by
          simpa only [ite_eq_left (Even.zero : Even (0 : ℕ))] using (hesM ⟨0, by have := tmin.2; omega⟩).1
        refine Family.has_branch _ _ hc_otherL ?_
        rw [← hcons]
        have hEq_set : insert (⟨(f, y.1.2), hyfL⟩ : HyperAssign L')
            (hyperAltListSet L' (List.ofFn es_pref) c_other y.1.2) = extraSet := by
          congr 1
          · apply Subtype.ext; exact Prod.ext rfl hycol
          · rw [hycol]
        rw [hEq_set]
        refine Family.has_guard hdiff ?_
        exact Family.has_one _
    -- Now cover every `a ∈ S_ret` by `ExtObj st`!
    have hcov : ∀ a ∈ S_ret, ∃ st', (ExtObj st).Has (st', a) ∧
        stF st' ⊆ M ω ∧ stH st' ⊆ (hyperColorHost H L' g).vac (M ω) := by
      intro a ha
      rcases Finset.mem_filter.1 ha with ⟨haS, haNotOmit⟩
      rcases (Finset.mem_filter.1 haS).2 with
        ⟨_, f, arm₁, arm₂, v₁, v₂, w₁, w₂,
          hfe, hff1, ha12, ha1e, ha1f, ha2e, ha2f, hca1_1, hca2_1, hv1e, hv2e, hv12,
          hw1f, hw2f, hw12, hv1w1, hv1w2, hv2w1, hv2w2, hv1a1, hw1a1, hv2a2, hw2a2⟩
      have ⟨hca1, hna1_cyc, hna1_path⟩ := hyperErase_eq_some_imp H hca1_1
      have ⟨hca2, hna2_cyc, hna2_path⟩ := hyperErase_eq_some_imp H hca2_1
      have ⟨ha1, harm1M⟩ := (hyperColoringOf_eq_some_iff H L' hMmatch).1 hca1
      have ⟨ha2, harm2M⟩ := (hyperColoringOf_eq_some_iff H L' hMmatch).1 hca2
      -- Since `a` is not omitted, `w₁ ∉ st.2.2` and `w₂ ∉ st.2.2`, hence `arm₁, arm₂` are fresh!
      have hw1_notV : w₁ ∉ st.2.2 := fun hw1V =>
        haNotOmit ⟨v₁, hv1e, w₁, hw1V, hv1w1.symm, arm₁,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1a1, hw1a1⟩, hca1⟩
      have hw2_notV : w₂ ∉ st.2.2 := fun hw2V =>
        haNotOmit ⟨v₂, hv2e, w₂, hw2V, hv2w2.symm, arm₂,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2a2, hw2a2⟩, hca2⟩
      have harm_disj : Disjoint st.1 (armPair arm₁ arm₂ a ha1 ha2) := by
        rw [Finset.disjoint_right]
        intro x hx hst1
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hw1_notV (hFV _ hst1 hw1a1)
        · rw [Finset.mem_singleton.1 hx'] at hst1
          exact hw2_notV (hFV _ hst1 hw2a2)
      have harm_subM : armPair arm₁ arm₂ a ha1 ha2 ⊆ M ω :=
        Finset.insert_subset harm1M (Finset.singleton_subset_iff.2 harm2M)
      have harm_card : (armPair arm₁ arm₂ a ha1 ha2).card = 2 :=
        Finset.card_pair (fun heq => ha12 (congrArg (fun z => z.1.1) heq))
      have harm_diff : (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2).card - st.1.card = 2 := by
        rw [card_union_sub_eq_of_disjoint harm_disj, harm_card]
      by_cases hfV : Disjoint (H.verts f) st.2.2
      · -- Case B: `f` is disjoint from `st.2.2`; enter `squarePrefix (bodyAll st)`!
        have hsq_enter : ∀ {st' : State},
            (bodyAll st arm₁ arm₂ f a).Has (st', a) →
            (ExtObj st).Has (st', a) := by
          intro st' hB
          refine Family.has_append_right ?_
          dsimp [squarePrefix]
          refine Family.has_branch _ _ hv1e ?_
          refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv12.symm, hv2e⟩) ?_
          refine Family.has_branch _ _ (show arm₁ ∈ edgesAt H v₁ from
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1a1⟩) ?_
          refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv1w1.symm, hw1a1⟩) ?_
          refine Family.has_branch _ _ (show arm₂ ∈ edgesAt H v₂ from
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2a2⟩) ?_
          refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv2w2.symm, hw2a2⟩) ?_
          refine Family.has_guard hw12 ?_
          refine Family.has_branch _ _ (show f ∈ edgesThrough H w₁ w₂ from
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hw1f, hw2f⟩) ?_
          refine Family.has_branch _ _ ha1 ?_
          exact hB
        cases hΦf : Φ f with
        | none =>
          -- Subcase B1: original vacancy `Φ f = none`!
          have hf_vac : Sum.inl f ∈ (hyperColorHost H L' g).vac (M ω) :=
            (hyperColoringOf_eq_none_iff H L' (g := g)).1 hΦf
          have hf_notH : Sum.inl f ∉ st.2.1 := fun hmem => by
            have hvne : (H.verts f).Nonempty := Finset.card_pos.1 (by rw [H.unif f]; omega)
            rcases hvne with ⟨v', hv'⟩
            exact Finset.disjoint_left.1 hfV hv' (hHV f hmem hv')
          have hHdiff : (insert (Sum.inl f) st.2.1).card - st.2.1.card = 1 := by
            rw [Finset.card_insert_of_notMem hf_notH]; omega
          refine ⟨(st.1 ∪ armPair arm₁ arm₂ a ha1 ha2, insert (Sum.inl f) st.2.1,
            st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f),
            hsq_enter (Family.has_append_left (Family.has_append_left ?_)),
            Finset.union_subset hFM harm_subM, Finset.insert_subset hf_vac hHv⟩
          dsimp [bodyVac]
          have ha12L : a ∈ L' arm₁ ∧ a ∈ L' arm₂ := ⟨ha1, ha2⟩
          rw [dite_eq_left ha12L]
          refine Family.has_guard ⟨harm_diff, hHdiff⟩ ?_
          exact Family.has_one _
        | some c_f0 =>
          -- `Φ f = some c_f0`, while `Φ₁ f = none`, so `HyperOnAltCycle` or `HyperOnAltPath` holds!
          have her_f : HyperOnAltCycle H Φ g L f ∨ HyperOnAltPath H Φ L f := by
            dsimp [Φ₁, hyperErase] at hff1
            by_contra hnot
            simp only [hnot, ↓reduceIte, hΦf] at hff1
            exact Option.some_ne_none _ hff1
          rcases her_f with hcyc_f | hpath_f
          · -- Subcase B2: `f` lies on an alternating Berge cycle `cyc` of length `j ∈ [g, L]`
            rcases hcyc_f with ⟨j, hgj, hjL, cyc, c₁, c₂, hc12, ⟨i₀, hi₀⟩, hcol_cyc⟩
            have heven_j : Even j := by
              have hcol2 : ∀ i : Fin j, Φ (cyc.es i) = some c₁ ∨ Φ (cyc.es i) = some c₂ := fun i => by
                rw [hcol_cyc i]; split_ifs <;> simp
              exact (bergeCycle_bichromatic_even_alt H hprop cyc hcol2).1
            -- Every edge of `cyc` is erased, hence `≠ arm₁` and `≠ arm₂`!
            have hcyc_nea1 : ∀ i : Fin j, cyc.es i ≠ arm₁ := fun i heq =>
              hna1_cyc ⟨j, hgj, hjL, cyc, c₁, c₂, hc12, ⟨i, heq⟩, hcol_cyc⟩
            have hcyc_nea2 : ∀ i : Fin j, cyc.es i ≠ arm₂ := fun i heq =>
              hna2_cyc ⟨j, hgj, hjL, cyc, c₁, c₂, hc12, ⟨i, heq⟩, hcol_cyc⟩
            let cyc' := bergeCycleRotate H cyc i₀
            let c_f := if Even i₀.1 then c₁ else c₂
            let c_other := if Even i₀.1 then c₂ else c₁
            have hcyc'0 : cyc'.es ⟨0, by omega⟩ = f := by
              have hidx : (⟨i₀.val % j, Nat.mod_lt _ i₀.pos⟩ : Fin j) = i₀ :=
                Fin.ext (Nat.mod_eq_of_lt i₀.isLt)
              exact (congrArg cyc.es hidx).trans hi₀
            have hcyc'_col : ∀ i : Fin j, Φ (cyc'.es i) = some (if Even i.1 then c_f else c_other) := by
              intro i; dsimp [cyc', bergeCycleRotate]
              rw [hcol_cyc ⟨(i₀.1 + i.1) % j, _⟩]
              exact congrArg some (alt_color_mod_shift heven_j i₀.1 i.1 c₁ c₂)
            have hcf_col : Φ f = some c_f := by
              have h0 := hcyc'_col ⟨0, by omega⟩; rw [hcyc'0] at h0; simpa only [ite_eq_left (Even.zero : Even (0 : ℕ))] using h0
            have hcfM := (hyperColoringOf_eq_some_iff H L' hMmatch).1 hcf_col
            let u₀ := cyc'.vs ⟨0, by omega⟩
            let u₁ := cyc'.vs ⟨1, by omega⟩
            have hu₀ : u₀ ∈ H.verts f := hcyc'0 ▸ cyc'.inc_left ⟨0, by omega⟩
            have hu₁ : u₁ ∈ H.verts f := by
              have hr := cyc'.inc_right ⟨0, by omega⟩
              have hmod : (0 + 1) % j = 1 := Nat.mod_eq_of_lt (by omega)
              rw [hcyc'0] at hr
              convert hr using 2; exact Fin.ext hmod.symm
            have hu01 : u₁ ≠ u₀ := fun h => by
              have := congrArg Fin.val (cyc'.vs_inj h); dsimp only at this; omega
            let vs_gap : Fin ((j - 1) + 1) → Fin n := fun t =>
              if hlt : t.1 < j - 1 then cyc'.vs ⟨t.1 + 1, by omega⟩ else u₀
            let es_gap : Fin (j - 1) → Fin m := fun t => cyc'.es ⟨t.1 + 1, by omega⟩
            have hes_gap_col : ∀ t : Fin (j - 1),
                Φ (es_gap t) = some (if Even t.1 then c_other else c_f) := by
              intro t; dsimp [es_gap]; rw [hcyc'_col ⟨t.1 + 1, by omega⟩]
              exact congrArg some (by
                change (if Even (t.1 + 1) then c_f else c_other) = _
                rw [alt_color_shift_add c_f c_other t.1 1, ite_eq_right (by decide : ¬ Even (1 : ℕ))])
            have hes_gap_inj : Function.Injective es_gap := fun a' b' hab =>
              Fin.ext (by have := congrArg Fin.val (cyc'.es_inj hab); dsimp only at this; omega)
            have hes_gap_nef : ∀ t : Fin (j - 1), es_gap t ≠ f := fun t heq => by
              have := congrArg Fin.val (cyc'.es_inj (heq.trans hcyc'0.symm)); dsimp only at this; omega
            have hes_gap_nea1 : ∀ t : Fin (j - 1), es_gap t ≠ arm₁ := fun t => hcyc_nea1 _
            have hes_gap_nea2 : ∀ t : Fin (j - 1), es_gap t ≠ arm₂ := fun t => hcyc_nea2 _
            have hv_ne : ∀ t : Fin (j - 1), vs_gap t.castSucc ≠ vs_gap t.succ := by
              intro t; dsimp [vs_gap]
              have hlt1 : t.1 < j - 1 := t.2
              simp only [hlt1, ↓reduceDIte]
              by_cases hlt2 : t.1 + 1 < j - 1
              · simp only [hlt2, ↓reduceDIte]
                intro h; have := congrArg Fin.val (cyc'.vs_inj h); dsimp only at this; omega
              · simp only [hlt2, ↓reduceDIte]
                intro h; have := congrArg Fin.val (cyc'.vs_inj h); dsimp only at this; omega
            have hv_l : ∀ t : Fin (j - 1), vs_gap t.castSucc ∈ H.verts (es_gap t) := by
              intro t; dsimp [vs_gap, es_gap]
              have hlt1 : t.1 < j - 1 := t.2
              simp only [hlt1, ↓reduceDIte]
              exact cyc'.inc_left ⟨t.1 + 1, by omega⟩
            have hv_r : ∀ t : Fin (j - 1), vs_gap t.succ ∈ H.verts (es_gap t) := by
              intro t; dsimp [vs_gap, es_gap]
              have hr := cyc'.inc_right ⟨t.1 + 1, by omega⟩
              by_cases hlt2 : t.1 + 1 < j - 1
              · simp only [hlt2, ↓reduceDIte]
                have hmod : (t.1 + 1 + 1) % j = t.1 + 1 + 1 := Nat.mod_eq_of_lt (by omega)
                convert hr using 2; exact Fin.ext hmod.symm
              · simp only [hlt2, ↓reduceDIte]
                have hmod : (t.1 + 1 + 1) % j = 0 := by
                  have hEq : t.1 + 1 + 1 = j := by omega
                  rw [hEq, Nat.mod_self]
                convert hr using 2; exact Fin.ext hmod.symm
            by_cases hsh : ∃ t : Fin (j - 1), ∃ h : (if Even t.1 then c_other else c_f) ∈ L' (es_gap t),
                (⟨(es_gap t, if Even t.1 then c_other else c_f), h⟩ : HyperAssign L') ∈ st.1
            · -- Subcase B2b: stopped at first shared pin!
              have hv0f : vs_gap 0 ∈ H.verts f := by
                have h0lt : (0 : ℕ) < j - 1 := by omega
                dsimp [vs_gap]; simp only [h0lt, ↓reduceDIte]; exact hu₁
              obtain ⟨st', hStop, hF', hH'⟩ := hstop_has ha1 ha2 harm1M harm2M harm_disj ha12
                ha1f.symm ha2f.symm hfV c_f c_other hcf_col (by omega : j - 1 ≤ L)
                vs_gap es_gap hv0f hv_ne hv_l hv_r hes_gap_inj hes_gap_nef hes_gap_nea1 hes_gap_nea2
                hes_gap_col hsh
              exact ⟨st', hsq_enter (Family.has_append_right (Family.has_append_right hStop)), hF', hH'⟩
            · -- Subcase B2a: completely disjoint cycle through `f`!
              push Not at hsh
              have hgap_has : (gapSeqFam H (j - 1) u₁ u₀).Has (List.ofFn es_gap) := by
                have hch := gapSeqFam_has_of_chain H (by omega : 1 ≤ j - 1) vs_gap es_gap hv_ne hv_l hv_r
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
              rcases hcons with ⟨tl, hcons⟩
              have hc_otherL : c_other ∈ L' (es_gap ⟨0, by omega⟩) := by
                simpa only [ite_eq_left (Even.zero : Even (0 : ℕ))] using ((hyperColoringOf_eq_some_iff H L' hMmatch).1 (hes_gap_col ⟨0, by omega⟩)).1
              let extraSet := insert (⟨(f, c_f), hcfM.1⟩ : HyperAssign L')
                (hyperAltListSet L' (List.ofFn es_gap) c_other c_f)
              have hextra_subM : extraSet ⊆ M ω :=
                Finset.insert_subset hcfM.2 (hyperAltListSet_ofFn_subset_M H L' hMmatch es_gap c_other c_f hes_gap_col)
              have hf_not_st1 : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉ st.1 := by
                intro hmem; have hvne : (H.verts f).Nonempty := Finset.card_pos.1 (by rw [H.unif f]; omega)
                rcases hvne with ⟨v', hv'⟩; exact Finset.disjoint_left.1 hfV hv' (hFV _ hmem hv')
              have hf_not_arm : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉ armPair arm₁ arm₂ a ha1 ha2 := by
                intro hmem; rcases Finset.mem_insert.1 hmem with heq | hmem'
                · exact ha1f.symm (congrArg (fun z => z.1.1) heq)
                · exact ha2f.symm (congrArg (fun z => z.1.1) (Finset.mem_singleton.1 hmem'))
              have hf_not_gap : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉
                  hyperAltListSet L' (List.ofFn es_gap) c_other c_f := by
                intro hmem; have hxe := hyperAltListSet_mem_edges L' hmem
                rw [List.mem_ofFn] at hxe; rcases hxe with ⟨t, hte⟩; exact hes_gap_nef t hte
              have hgap_disj : Disjoint (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2)
                  (hyperAltListSet L' (List.ofFn es_gap) c_other c_f) := by
                rw [Finset.disjoint_right]; intro x hx hmem
                have hxe := hyperAltListSet_mem_edges L' hx; rw [List.mem_ofFn] at hxe
                rcases hxe with ⟨t, hte⟩
                rcases Finset.mem_union.1 hmem with hst1 | harm
                · have hxM := hFM hst1
                  have hcolx : Φ x.1.1 = some x.1.2 := (hyperColoringOf_eq_some_iff H L' hMmatch).2 ⟨x.2, hxM⟩
                  have hcolt := hes_gap_col t; rw [hte] at hcolt
                  have hceq : x.1.2 = if Even t.1 then c_other else c_f := Option.some.inj (hcolx.symm.trans hcolt)
                  have hEq : (⟨(es_gap t, if Even t.1 then c_other else c_f), hte ▸ hceq ▸ x.2⟩ : HyperAssign L') = x :=
                    Subtype.ext (Prod.ext hte hceq.symm)
                  exact hsh t _ (hEq.symm ▸ hst1)
                · rcases Finset.mem_insert.1 harm with rfl | harm'
                  · exact hes_gap_nea1 t hte
                  · exact hes_gap_nea2 t (hte.trans (congrArg (fun z => z.1.1) (Finset.mem_singleton.1 harm')))
              have hextra_disj : Disjoint (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2) extraSet :=
                Finset.disjoint_insert_right.2 ⟨fun h => (Finset.mem_union.1 h).elim hf_not_st1 hf_not_arm, hgap_disj⟩
              have hextra_card : extraSet.card = j := by
                rw [Finset.card_insert_of_notMem hf_not_gap,
                  hyperAltListSet_ofFn_card_eq H L' hMmatch es_gap hes_gap_inj c_other c_f hes_gap_col]
                omega
              have hdiff : (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet).card - st.1.card = j + 2 := by
                rw [Finset.card_union_of_disjoint hextra_disj, Finset.card_union_of_disjoint harm_disj,
                  harm_card, hextra_card]; omega
              refine ⟨(st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet, st.2.1,
                st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H (List.ofFn es_gap)),
                hsq_enter (Family.has_append_left (Family.has_append_right ?_)),
                Finset.union_subset (Finset.union_subset hFM harm_subM) hextra_subM, hHv⟩
              dsimp [bodyCyc]
              have ha12L : a ∈ L' arm₁ ∧ a ∈ L' arm₂ := ⟨ha1, ha2⟩
              rw [dite_eq_left ha12L]
              refine Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hgj, hjL⟩, heven_j⟩) ?_
              refine Family.has_branch _ _ hu₀ ?_
              refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hu01, hu₁⟩) ?_
              refine Family.has_branch _ _ hidx ?_
              rw [hval, hcons]
              refine Family.has_branch _ _ hcfM.1 ?_
              refine Family.has_branch _ _ hc_otherL ?_
              simp only [hcfM.1, ↓reduceDIte]
              rw [← hcons]
              refine Family.has_guard hdiff ?_
              exact Family.has_one _
          · -- Subcase B3: `f` lies on an alternating `L`-path `P`
            rcases hpath_f with ⟨P, c₁, c₂, hc12, ⟨i₀, hi₀⟩, hcol_P⟩
            obtain ⟨Qseg, c_f, c_other, _, hcf_col0, hv0f0, hQ_on_P, hQ_nef0, hQ_col⟩ :=
              hyperPath_extract_seg_avoid H hL16 P hc12 hcol_P i₀
            rw [hi₀] at hcf_col0 hv0f0 hQ_nef0
            have hcfM := (hyperColoringOf_eq_some_iff H L' hMmatch).1 hcf_col0
            have hQ_nea1 : ∀ t : Fin (L / 2 - 1), Qseg.es t ≠ arm₁ := fun t heq => by
              rcases hQ_on_P t with ⟨i, hi⟩
              exact hna1_path ⟨P, c₁, c₂, hc12, ⟨i, hi.symm.trans heq⟩, hcol_P⟩
            have hQ_nea2 : ∀ t : Fin (L / 2 - 1), Qseg.es t ≠ arm₂ := fun t heq => by
              rcases hQ_on_P t with ⟨i, hi⟩
              exact hna2_path ⟨P, c₁, c₂, hc12, ⟨i, hi.symm.trans heq⟩, hcol_P⟩
            have hv_ne : ∀ t : Fin (L / 2 - 1), Qseg.vs t.castSucc ≠ Qseg.vs t.succ := fun t h => by
              have := congrArg Fin.val (Qseg.vs_inj h); simp at this
            by_cases hsh : ∃ t : Fin (L / 2 - 1),
                ∃ h : (if Even t.1 then c_other else c_f) ∈ L' (Qseg.es t),
                  (⟨(Qseg.es t, if Even t.1 then c_other else c_f), h⟩ : HyperAssign L') ∈ st.1
            · -- Subcase B3b: stopped at first shared pin!
              obtain ⟨st', hStop, hF', hH'⟩ := hstop_has ha1 ha2 harm1M harm2M harm_disj ha12
                ha1f.symm ha2f.symm hfV c_f c_other hcf_col0 (by omega : L / 2 - 1 ≤ L)
                Qseg.vs Qseg.es hv0f0 hv_ne Qseg.inc_left Qseg.inc_right Qseg.es_inj hQ_nef0
                hQ_nea1 hQ_nea2 hQ_col hsh
              exact ⟨st', hsq_enter (Family.has_append_right (Family.has_append_right hStop)), hF', hH'⟩
            · -- Subcase B3a: completely disjoint `(L / 2 - 1)`-segment!
              push Not at hsh
              have hopen_has : (openSeqFam H (L / 2 - 1) (Qseg.vs 0)).Has (List.ofFn Qseg.es) :=
                openSeqFam_has_of_chain H Qseg.vs Qseg.es hv_ne Qseg.inc_left Qseg.inc_right
              rcases hopen_has with ⟨idx, hidx, hval⟩
              have hcons : ∃ tl, List.ofFn Qseg.es = Qseg.es ⟨0, by omega⟩ :: tl := by
                have hne : List.ofFn Qseg.es ≠ [] := by
                  intro h0; have := congrArg List.length h0; simp at this; omega
                rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hEq⟩
                have hhd : hd = Qseg.es ⟨0, by omega⟩ := by
                  have h0 := congrArg (fun l => l[0]?) hEq
                  simp [show 0 < L / 2 - 1 by omega] at h0; exact h0.symm
                exact ⟨tl, hhd ▸ hEq⟩
              rcases hcons with ⟨tl, hcons⟩
              have hc_otherL : c_other ∈ L' (Qseg.es ⟨0, by omega⟩) := by
                simpa only [ite_eq_left (Even.zero : Even (0 : ℕ))] using ((hyperColoringOf_eq_some_iff H L' hMmatch).1 (hQ_col ⟨0, by omega⟩)).1
              let extraSet := insert (⟨(f, c_f), hcfM.1⟩ : HyperAssign L')
                (hyperAltListSet L' (List.ofFn Qseg.es) c_other c_f)
              have hextra_subM : extraSet ⊆ M ω :=
                Finset.insert_subset hcfM.2 (hyperAltListSet_ofFn_subset_M H L' hMmatch Qseg.es c_other c_f hQ_col)
              have hf_not_st1 : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉ st.1 := by
                intro hmem; have hvne : (H.verts f).Nonempty := Finset.card_pos.1 (by rw [H.unif f]; omega)
                rcases hvne with ⟨v', hv'⟩; exact Finset.disjoint_left.1 hfV hv' (hFV _ hmem hv')
              have hf_not_arm : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉ armPair arm₁ arm₂ a ha1 ha2 := by
                intro hmem; rcases Finset.mem_insert.1 hmem with heq | hmem'
                · exact ha1f.symm (congrArg (fun z => z.1.1) heq)
                · exact ha2f.symm (congrArg (fun z => z.1.1) (Finset.mem_singleton.1 hmem'))
              have hf_not_seg : (⟨(f, c_f), hcfM.1⟩ : HyperAssign L') ∉
                  hyperAltListSet L' (List.ofFn Qseg.es) c_other c_f := by
                intro hmem; have hxe := hyperAltListSet_mem_edges L' hmem
                rw [List.mem_ofFn] at hxe; rcases hxe with ⟨t, hte⟩; exact hQ_nef0 t hte
              have hseg_disj : Disjoint (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2)
                  (hyperAltListSet L' (List.ofFn Qseg.es) c_other c_f) := by
                rw [Finset.disjoint_right]; intro x hx hmem
                have hxe := hyperAltListSet_mem_edges L' hx; rw [List.mem_ofFn] at hxe
                rcases hxe with ⟨t, hte⟩
                rcases Finset.mem_union.1 hmem with hst1 | harm
                · have hxM := hFM hst1
                  have hcolx : Φ x.1.1 = some x.1.2 := (hyperColoringOf_eq_some_iff H L' hMmatch).2 ⟨x.2, hxM⟩
                  have hcolt := hQ_col t; rw [hte] at hcolt
                  have hceq : x.1.2 = if Even t.1 then c_other else c_f := Option.some.inj (hcolx.symm.trans hcolt)
                  have hEq : (⟨(Qseg.es t, if Even t.1 then c_other else c_f), hte ▸ hceq ▸ x.2⟩ : HyperAssign L') = x :=
                    Subtype.ext (Prod.ext hte hceq.symm)
                  exact hsh t _ (hEq.symm ▸ hst1)
                · rcases Finset.mem_insert.1 harm with rfl | harm'
                  · exact hQ_nea1 t hte
                  · exact hQ_nea2 t (hte.trans (congrArg (fun z => z.1.1) (Finset.mem_singleton.1 harm')))
              have hextra_disj : Disjoint (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2) extraSet :=
                Finset.disjoint_insert_right.2 ⟨fun h => (Finset.mem_union.1 h).elim hf_not_st1 hf_not_arm, hseg_disj⟩
              have hextra_card : extraSet.card = L / 2 := by
                rw [Finset.card_insert_of_notMem hf_not_seg,
                  hyperAltListSet_ofFn_card_eq H L' hMmatch Qseg.es Qseg.es_inj c_other c_f hQ_col]
                omega
              have hdiff : (st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet).card - st.1.card = L / 2 + 2 := by
                rw [Finset.card_union_of_disjoint hextra_disj, Finset.card_union_of_disjoint harm_disj,
                  harm_card, hextra_card]; omega
              refine ⟨(st.1 ∪ armPair arm₁ arm₂ a ha1 ha2 ∪ extraSet, st.2.1,
                st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H (List.ofFn Qseg.es)),
                hsq_enter (Family.has_append_right (Family.has_append_left ?_)),
                Finset.union_subset (Finset.union_subset hFM harm_subM) hextra_subM, hHv⟩
              dsimp [bodySeg]
              have ha12L : a ∈ L' arm₁ ∧ a ∈ L' arm₂ := ⟨ha1, ha2⟩
              rw [dite_eq_left ha12L]
              refine Family.has_branch _ _ hv0f0 ?_
              refine Family.has_branch _ _ hidx ?_
              rw [hval, hcons]
              refine Family.has_branch _ _ hcfM.1 ?_
              refine Family.has_branch _ _ hc_otherL ?_
              simp only [hcfM.1, ↓reduceDIte]
              rw [← hcons]
              refine Family.has_guard hdiff ?_
              exact Family.has_one _
      · -- Case A: exceptional opposite `f` meeting `st.2.2` at some vertex `z`!
        rw [Finset.not_disjoint_iff] at hfV
        rcases hfV with ⟨z, hzf, hzV⟩
        have hw1z : w₁ ≠ z := fun heq => hw1_notV (heq ▸ hzV)
        refine ⟨(st.1 ∪ armPair arm₁ arm₂ a ha1 ha2, st.2.1,
          st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f),
          Family.has_append_left ?_, Finset.union_subset hFM harm_subM, hHv⟩
        dsimp [extExc]
        refine Family.has_branch _ _ hzV ?_
        refine Family.has_branch _ _ hv1e ?_
        refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv12.symm, hv2e⟩) ?_
        refine Family.has_branch _ _ (show arm₁ ∈ edgesAt H v₁ from
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1a1⟩) ?_
        refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv1w1.symm, hw1a1⟩) ?_
        refine Family.has_guard hw1z ?_
        refine Family.has_branch _ _ (show f ∈ edgesThrough H w₁ z from
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hw1f, hzf⟩) ?_
        refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hw12.symm, hw2f⟩) ?_
        refine Family.has_guard hv2w2.symm ?_
        refine Family.has_branch _ _ (show arm₂ ∈ edgesThrough H v₂ w₂ from
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2a2, hw2a2⟩) ?_
        refine Family.has_branch _ _ ha1 ?_
        have ha12L : a ∈ L' arm₁ ∧ a ∈ L' arm₂ := ⟨ha1, ha2⟩
        rw [dite_eq_left ha12L]
        refine Family.has_guard harm_diff ?_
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
    exact hcast.le.trans (add_le_add homit_le hret_le')
  -- Incremental weight bound for `Ext`
  let W_exc : ℝ := (r : ℝ) ^ 2 * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) ^ 2 * ((r : ℝ) + 1) *
    ((1 + k * (L + 4) : ℕ) : ℝ)
  let K_arm : ℝ := (r : ℝ) * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) * ((r : ℝ) + 1)
  let B_del : ℝ :=
    η +
    (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * lam ^ (g - 2) / (1 - lam) +
    (r : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ) * lam ^ (L / 2 - 2) +
    (r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) * (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ)) / (1 - lam)
  let A₀ : ℝ := W_exc + K_arm * (D : ℝ) * B_del
  have hExt_weight : ∀ step < k, ∀ st, Inv step st →
      (Ext step st).eval (fun st' =>
        pStar ^ ((stF st').card - (stF st).card) * η ^ ((stH st').card - (stH st).card)) ≤ A₀ := by
    intro step hstep st ⟨hFc, _, _, hVc, _, _, _⟩
    have hFc_k : st.1.card ≤ k * (L + 4) := hFc.trans (Nat.mul_le_mul_right (L + 4) hstep.le)
    have hVc_k : st.2.2.card ≤ r * (1 + k * (L + 4)) :=
      hVc.trans (Nat.mul_le_mul_left r (Nat.add_le_add_left (Nat.mul_le_mul_right (L + 4) hstep.le) 1))
    let wt : State × Fin N → ℝ := fun q =>
      pStar ^ ((stF q.1).card - st.1.card) * η ^ ((stH q.1).card - st.2.1.card)
    have hguardWeight (F : Finset (HyperAssign L')) (V : Finset (Fin n)) (a : Fin N) (b : ℕ) :
        (Family.guard (F.card - st.1.card = b) (Family.one ((F, st.2.1, V), a))).eval wt ≤
          pStar ^ b := by
      rw [Family.eval_guard, Family.eval_one]
      split
      · rename_i hcard
        change pStar ^ (F.card - st.1.card) * η ^ (st.2.1.card - st.2.1.card) ≤ pStar ^ b
        rw [hcard, Nat.sub_self, pow_zero, mul_one]
      · exact pow_nonneg hpStar_pos.le _
    have hDp : (D : ℝ) * pStar = ρ := mul_div_cancel₀ ρ hDpos.ne'
    have hDsq : (D : ℝ) ^ 2 * pStar ^ 2 = ρ ^ 2 := by rw [← mul_pow, hDp]
    have hscale (t : ℕ) :
        (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ t * pStar ^ t = lam ^ t := by
      rw [← mul_pow, mul_assoc, hDp]
    have hsplit (s t : ℕ) (hs : s = 2 + t + 2) :
        pStar ^ s = pStar ^ 2 * pStar ^ t * pStar ^ 2 := by
      rw [hs, pow_add, pow_add]
    simp only [Ext, Family.eval_mapVal, ExtObj, Family.eval_append]
    change (extExc st).eval wt + (squarePrefix (bodyAll st)).eval wt ≤ W_exc + K_arm * (D : ℝ) * B_del
    -- Weight 1: `extExc st` ≤ `W_exc`
    have hW_exc : (extExc st).eval wt ≤ W_exc := by
      dsimp [extExc]; simp only [Family.eval_branch, Family.eval_guard]
      have hleaf : ∀ arm₁ arm₂ f,
          ∑ a ∈ L' arm₁, (if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
            Family.guard ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2).card - st.1.card = 2)
              (Family.one ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2, st.2.1,
                st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f), a))
          else Family.empty).eval wt ≤ (Q : ℝ) * pStar ^ 2 := by
        intro arm₁ arm₂ f
        calc ∑ a ∈ L' arm₁, _
            ≤ ∑ _a ∈ L' arm₁, pStar ^ 2 := Finset.sum_le_sum fun a _ => by
              by_cases h : a ∈ L' arm₁ ∧ a ∈ L' arm₂
              · rw [dite_eq_left h]
                exact hguardWeight _ _ _ _
              · rw [dite_eq_right h, Family.eval_empty]
                exact pow_nonneg hpStar_pos.le _
          _ = ((L' arm₁).card : ℝ) * pStar ^ 2 := by simp
          _ ≤ (Q : ℝ) * pStar ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ arm₁) (by positivity)
      have hstep_f : ∀ (arm₁ : Fin m) (v₂ w₁ z : Fin n), w₁ ≠ z →
          ∑ f ∈ edgesThrough H w₁ z, ∑ w₂ ∈ (H.verts f).erase w₁,
            (if w₂ ≠ v₂ then ∑ arm₂ ∈ edgesThrough H v₂ w₂,
              ∑ a ∈ L' arm₁, (if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
                Family.guard ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2).card - st.1.card = 2)
                  (Family.one ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2, st.2.1,
                    st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f), a))
              else Family.empty).eval wt else 0) ≤
          (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * ((m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2))) := by
        intro arm₁ v₂ w₁ z hw1z
        have hstep_w2 : ∀ f ∈ edgesThrough H w₁ z, ∀ w₂ ∈ (H.verts f).erase w₁,
            (if w₂ ≠ v₂ then ∑ arm₂ ∈ edgesThrough H v₂ w₂,
              ∑ a ∈ L' arm₁, (if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
                Family.guard ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2).card - st.1.card = 2)
                  (Family.one ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2, st.2.1,
                    st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f), a))
              else Family.empty).eval wt else 0) ≤
            (m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2) := by
          intro f _ w₂ _
          split_ifs with hwv
          · calc ∑ arm₂ ∈ edgesThrough H v₂ w₂, _
                ≤ ∑ _arm₂ ∈ edgesThrough H v₂ w₂, ((Q : ℝ) * pStar ^ 2) :=
                  Finset.sum_le_sum fun arm₂ _ => hleaf arm₁ arm₂ f
              _ = ((edgesThrough H v₂ w₂).card : ℝ) * ((Q : ℝ) * pStar ^ 2) := by simp
              _ ≤ (m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcod v₂ w₂ hwv.symm) (by positivity)
          · positivity
        calc ∑ f ∈ edgesThrough H w₁ z, ∑ w₂ ∈ (H.verts f).erase w₁, _
            ≤ ∑ f ∈ edgesThrough H w₁ z, ∑ _w₂ ∈ (H.verts f).erase w₁, ((m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2)) :=
              Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun w₂ hw₂ => hstep_w2 f hf w₂ hw₂
          _ = ((edgesThrough H w₁ z).card : ℝ) * (((r - 1 : ℕ) : ℝ) * ((m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2))) := by
              have hc : ∀ f ∈ edgesThrough H w₁ z, ((H.verts f).erase w₁).card = r - 1 :=
                fun f hf => card_verts_erase H (Finset.mem_filter.1 hf).2.1
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl fun f hf => by rw [hc f hf], Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * ((m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcod w₁ z hw1z) (by positivity)
      let B_exc_in : ℝ := (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * ((m₀ : ℝ) * ((Q : ℝ) * pStar ^ 2)))
      have hB_exc_nn : 0 ≤ B_exc_in := by dsimp [B_exc_in]; positivity
      have hstep_a1 : ∀ z v₁ v₂, v₁ ∈ H.verts e →
          ∑ arm₁ ∈ edgesAt H v₁, ∑ w₁ ∈ (H.verts arm₁).erase v₁,
            (if w₁ ≠ z then ∑ f ∈ edgesThrough H w₁ z, ∑ w₂ ∈ (H.verts f).erase w₁,
              (if w₂ ≠ v₂ then ∑ arm₂ ∈ edgesThrough H v₂ w₂,
                ∑ a ∈ L' arm₁, (if h : a ∈ L' arm₁ ∧ a ∈ L' arm₂ then
                  Family.guard ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2).card - st.1.card = 2)
                    (Family.one ((st.1 ∪ armPair arm₁ arm₂ a h.1 h.2, st.2.1,
                      st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f), a))
                else Family.empty).eval wt else 0) else 0) ≤
          (D : ℝ) * (((r - 1 : ℕ) : ℝ) * B_exc_in) := by
        intro z v₁ v₂ _
        calc ∑ arm₁ ∈ edgesAt H v₁, ∑ w₁ ∈ (H.verts arm₁).erase v₁, _
            ≤ ∑ arm₁ ∈ edgesAt H v₁, ∑ _w₁ ∈ (H.verts arm₁).erase v₁, B_exc_in :=
              Finset.sum_le_sum fun arm₁ _ => Finset.sum_le_sum fun w₁ _ => by
                split_ifs with hw1z
                · exact hstep_f arm₁ v₂ w₁ z hw1z
                · exact hB_exc_nn
          _ = ((edgesAt H v₁).card : ℝ) * (((r - 1 : ℕ) : ℝ) * B_exc_in) := by
              have hc : ∀ arm₁ ∈ edgesAt H v₁, ((H.verts arm₁).erase v₁).card = r - 1 :=
                fun arm₁ ha1 => card_verts_erase H (Finset.mem_filter.1 ha1).2
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl fun arm₁ ha1 => by rw [hc arm₁ ha1], Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (((r - 1 : ℕ) : ℝ) * B_exc_in) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v₁) (mul_nonneg (Nat.cast_nonneg _) hB_exc_nn)
      calc ∑ z ∈ st.2.2, ∑ v₁ ∈ H.verts e, ∑ v₂ ∈ (H.verts e).erase v₁, _
          ≤ ∑ _z ∈ st.2.2, ∑ v₁ ∈ H.verts e, ∑ _v₂ ∈ (H.verts e).erase v₁,
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * B_exc_in)) :=
            Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun v₁ hv₁ =>
              Finset.sum_le_sum fun v₂ _ => hstep_a1 z v₁ v₂ hv₁
        _ = (st.2.2.card : ℝ) * ((r : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * B_exc_in)))) := by
            have hc : ∀ v₁ ∈ H.verts e, ((H.verts e).erase v₁).card = r - 1 := fun v₁ hv₁ => card_verts_erase H hv₁
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl fun v₁ hv₁ => by rw [hc v₁ hv₁]]
            simp only [Finset.sum_const, nsmul_eq_mul, H.unif]
        _ ≤ (((r * (1 + k * (L + 4)) : ℕ) : ℝ)) * ((r : ℝ) * (((r - 1 : ℕ) : ℝ) *
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) *
                ((m₀ : ℝ) * ((((r : ℝ) + 1) * (D : ℝ)) * pStar ^ 2)))))))) := by
            dsimp [B_exc_in]
            refine mul_le_mul (by exact_mod_cast hVc_k) ?_ (by positivity) (Nat.cast_nonneg _)
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQC (by positivity))
                  (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = W_exc * ρ ^ 2 := by
            rw [← hDsq, Nat.cast_mul]
            dsimp only [W_exc]
            ring
        _ ≤ W_exc := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ0.le hρ_le1)
    -- Weight 2: `squarePrefix (bodyAll st)` ≤ `K_arm * D * B_del`
    -- First bound `(bodyAll st arm₁ arm₂ f a).eval wt ≤ pStar ^ 2 * B_del` uniformly!
    have hBody_le : ∀ arm₁ arm₂ f a, (bodyAll st arm₁ arm₂ f a).eval wt ≤ pStar ^ 2 * B_del := by
      intro arm₁ arm₂ f a
      dsimp [bodyAll]; simp only [Family.eval_append]
      -- B1: `bodyVac` ≤ `pStar^2 * η`
      have hB1 : (bodyVac st arm₁ arm₂ f a).eval wt ≤ pStar ^ 2 * η := by
        dsimp [bodyVac]
        by_cases ha : a ∈ L' arm₁ ∧ a ∈ L' arm₂
        · rw [dite_eq_left ha, Family.eval_guard, Family.eval_one]
          split
          · rename_i hcard
            dsimp only [wt, stF, stH]
            rw [hcard.1, hcard.2, pow_one]
          · positivity
        · rw [dite_eq_right ha, Family.eval_empty]
          positivity
      -- B2a: `bodyCyc` ≤ `pStar^2 * (r * (r-1) * m₀ * (r+1)^2 * lam^(g-2) / (1 - lam))`
      have hB2 : (bodyCyc st arm₁ arm₂ f a).eval wt ≤
          pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * lam ^ (g - 2) / (1 - lam)) := by
        dsimp [bodyCyc]
        by_cases ha : a ∈ L' arm₁ ∧ a ∈ L' arm₂
        · simp only [dite_eq_left ha, Family.eval_branch]
          let cycLeaf (j : ℕ) (u₀ u₁ : Fin n) (idx : (gapSeqFam H (j - 1) u₁ u₀).Index) : ℝ :=
            (let es_gap := (gapSeqFam H (j - 1) u₁ u₀).value idx
             match es_gap with
             | [] => Family.empty
             | e₁ :: _ =>
               Family.branch (L' f) fun c_f => Family.branch (L' e₁) fun c_other =>
                 if hcf' : c_f ∈ L' f then
                   let F' := st.1 ∪ armPair arm₁ arm₂ a ha.1 ha.2 ∪
                     insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_gap c_other c_f)
                   let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_gap
                   Family.guard (F'.card - st.1.card = j + 2)
                     (Family.one ((F', st.2.1, V'), a))
                 else Family.empty).eval wt
          have hj_le : ∀ j ∈ (Finset.Icc g L).filter Even,
              ∑ u₀ ∈ H.verts f, ∑ u₁ ∈ (H.verts f).erase u₀,
                ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, cycLeaf j u₀ u₁ idx ≤
              pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2) * lam ^ (j - 2) := by
            intro j hj
            rcases Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1 with ⟨hgj, _⟩
            have hidx_le : ∀ u₀ u₁ idx, cycLeaf j u₀ u₁ idx ≤ (Q : ℝ) ^ 2 * pStar ^ (j + 2) := by
              intro u₀ u₁ idx
              dsimp only [cycLeaf]
              cases (gapSeqFam H (j - 1) u₁ u₀).value idx with
              | nil => simp only [Family.eval_empty]; positivity
              | cons e₁ _ =>
                simp only [Family.eval_branch]
                calc ∑ c_f ∈ L' f, ∑ c_other ∈ L' e₁, _
                    ≤ ∑ _c_f ∈ L' f, ∑ _c_other ∈ L' e₁, pStar ^ (j + 2) :=
                      Finset.sum_le_sum fun c_f hcf' => Finset.sum_le_sum fun _ _ => by
                        rw [dite_eq_left hcf']
                        exact hguardWeight _ _ _ _
                  _ = ((L' f).card : ℝ) * (((L' e₁).card : ℝ) * pStar ^ (j + 2)) := by
                      simp only [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (Q : ℝ) * ((Q : ℝ) * pStar ^ (j + 2)) :=
                      mul_le_mul (by exact_mod_cast hQ f)
                        (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ e₁) (by positivity))
                        (by positivity) (Nat.cast_nonneg _)
                  _ = (Q : ℝ) ^ 2 * pStar ^ (j + 2) := by ring
            have hgap_s : ∀ u₀ u₁,
                ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, cycLeaf j u₀ u₁ idx ≤
                ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ (j + 2)) := by
              intro u₀ u₁
              calc ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, cycLeaf j u₀ u₁ idx
                  ≤ ∑ _idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, ((Q : ℝ) ^ 2 * pStar ^ (j + 2)) :=
                    Finset.sum_le_sum fun idx _ => hidx_le u₀ u₁ idx
                _ = (gapSeqFam H (j - 1) u₁ u₀).eval (fun _ => (1 : ℝ)) * ((Q : ℝ) ^ 2 * pStar ^ (j + 2)) := by
                    simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ (j + 2)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    have hgap := gapSeqFam_eval_one_le H hdeg hcod (by omega : 1 ≤ j - 1) u₁ u₀
                    rwa [show j - 1 - 1 = j - 2 by omega] at hgap
            calc ∑ u₀ ∈ H.verts f, ∑ u₁ ∈ (H.verts f).erase u₀,
                  ∑ idx ∈ (gapSeqFam H (j - 1) u₁ u₀).nodes, cycLeaf j u₀ u₁ idx
                ≤ ∑ u₀ ∈ H.verts f, ∑ _u₁ ∈ (H.verts f).erase u₀,
                    (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) * ((Q : ℝ) ^ 2 * pStar ^ (j + 2))) :=
                  Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun u₁ _ => hgap_s u₀ u₁
              _ = (r : ℝ) * (((r - 1 : ℕ) : ℝ) * (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) *
                    ((Q : ℝ) ^ 2 * pStar ^ (j + 2)))) := by
                  have hc : ∀ u₀ ∈ H.verts f, ((H.verts f).erase u₀).card = r - 1 := fun u₀ hu₀ => card_verts_erase H hu₀
                  simp only [Finset.sum_const, nsmul_eq_mul]
                  rw [Finset.sum_congr rfl fun u₀ hu₀ => by rw [hc u₀ hu₀], Finset.sum_const, nsmul_eq_mul, H.unif]
              _ ≤ (r : ℝ) * (((r - 1 : ℕ) : ℝ) * (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) *
                    ((((r : ℝ) + 1) * (D : ℝ)) ^ 2 * pStar ^ (j + 2)))) := by
                  have hQ2 : (Q : ℝ) ^ 2 ≤ (((r : ℝ) + 1) * (D : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hQC 2
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hQ2 (by positivity)) (by positivity)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
              _ = pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2) * lam ^ (j - 2) * ρ ^ 2 := by
                  rw [hsplit (j + 2) (j - 2) (by omega), ← hscale (j - 2), ← hDsq]
                  ring
              _ ≤ pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2) * lam ^ (j - 2) :=
                  mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ0.le hρ_le1)
          calc ∑ j ∈ (Finset.Icc g L).filter Even, _
              ≤ ∑ j ∈ Finset.Icc g L,
                  (pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2) * lam ^ (j - 2)) :=
                (Finset.sum_le_sum hj_le).trans (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            _ = pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2) *
                  ∑ j ∈ Finset.Icc g L, lam ^ (j - 2) := by rw [← Finset.mul_sum]
            _ ≤ pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2) *
                  (lam ^ (g - 2) / (1 - lam)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hshift : ∑ j ∈ Finset.Icc g L, lam ^ (j - 2) = ∑ i ∈ Finset.Icc (g - 2) (L - 2), lam ^ i := by
                  refine Finset.sum_nbij (fun j => j - 2) ?_ ?_ ?_ ?_
                  · intro j hj; rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
                  · intro j₁ hj₁ j₂ hj₂ hEq; rcases Finset.mem_Icc.1 hj₁ with ⟨h1, _⟩
                    rcases Finset.mem_Icc.1 hj₂ with ⟨h2, _⟩; dsimp only at hEq; omega
                  · intro i hi; rcases Finset.mem_Icc.1 hi with ⟨h1, h2⟩
                    exact ⟨i + 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Nat.add_sub_cancel i 2⟩
                  · intro _ _; rfl
                rw [hshift]; exact sum_Icc_pow_le hlam0 hlam1 (g - 2) (L - 2)
            _ = pStar ^ 2 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * lam ^ (g - 2) / (1 - lam)) := by ring
        · rw [dite_eq_right ha, Family.eval_empty]
          positivity
      -- B3a: `bodySeg` ≤ `pStar^2 * (r * (r+1)^2 * D * lam^(L/2 - 2))`
      have hB3 : (bodySeg st arm₁ arm₂ f a).eval wt ≤
          pStar ^ 2 * ((r : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ) * lam ^ (L / 2 - 2)) := by
        dsimp [bodySeg]
        by_cases ha : a ∈ L' arm₁ ∧ a ∈ L' arm₂
        · simp only [dite_eq_left ha, Family.eval_branch]
          let segLeaf (u₀ : Fin n) (idx : (openSeqFam H (L / 2 - 1) u₀).Index) : ℝ :=
            (let es_seg := (openSeqFam H (L / 2 - 1) u₀).value idx
             match es_seg with
             | [] => Family.empty
             | e₁ :: _ =>
               Family.branch (L' f) fun c_f => Family.branch (L' e₁) fun c_other =>
                 if hcf' : c_f ∈ L' f then
                   let F' := st.1 ∪ armPair arm₁ arm₂ a ha.1 ha.2 ∪
                     insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_seg c_other c_f)
                   let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_seg
                   Family.guard (F'.card - st.1.card = L / 2 + 2)
                     (Family.one ((F', st.2.1, V'), a))
                 else Family.empty).eval wt
          have hidx_le : ∀ u₀ idx, segLeaf u₀ idx ≤ (Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2) := by
            intro u₀ idx
            dsimp only [segLeaf]
            cases (openSeqFam H (L / 2 - 1) u₀).value idx with
            | nil => simp only [Family.eval_empty]; positivity
            | cons e₁ _ =>
              simp only [Family.eval_branch]
              calc ∑ c_f ∈ L' f, ∑ c_other ∈ L' e₁, _
                  ≤ ∑ _c_f ∈ L' f, ∑ _c_other ∈ L' e₁, pStar ^ (L / 2 + 2) :=
                    Finset.sum_le_sum fun c_f hcf' => Finset.sum_le_sum fun _ _ => by
                      rw [dite_eq_left hcf']
                      exact hguardWeight _ _ _ _
                _ = ((L' f).card : ℝ) * (((L' e₁).card : ℝ) * pStar ^ (L / 2 + 2)) := by
                    simp only [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (Q : ℝ) * ((Q : ℝ) * pStar ^ (L / 2 + 2)) :=
                    mul_le_mul (by exact_mod_cast hQ f)
                      (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ e₁) (by positivity))
                      (by positivity) (Nat.cast_nonneg _)
                _ = (Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2) := by ring
          have hopen_s : ∀ u₀, ∑ idx ∈ (openSeqFam H (L / 2 - 1) u₀).nodes, segLeaf u₀ idx ≤
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (L / 2 - 2)) * ((Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2)) := by
            intro u₀
            have hop := openSeqFam_eval_one_le H hdeg (L / 2 - 1) u₀
            have hne0 : L / 2 - 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, show L / 2 - 1 - 1 = L / 2 - 2 by omega] at hop
            calc ∑ idx ∈ (openSeqFam H (L / 2 - 1) u₀).nodes, segLeaf u₀ idx
                ≤ ∑ _idx ∈ (openSeqFam H (L / 2 - 1) u₀).nodes, ((Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2)) :=
                  Finset.sum_le_sum fun idx _ => hidx_le u₀ idx
              _ = (openSeqFam H (L / 2 - 1) u₀).eval (fun _ => (1 : ℝ)) * ((Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2)) := by
                  simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (L / 2 - 2)) * ((Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2)) :=
                  mul_le_mul_of_nonneg_right hop (by positivity)
          calc ∑ u₀ ∈ H.verts f, ∑ idx ∈ (openSeqFam H (L / 2 - 1) u₀).nodes, segLeaf u₀ idx
              ≤ ∑ _u₀ ∈ H.verts f,
                  (((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (L / 2 - 2)) * ((Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2))) :=
                Finset.sum_le_sum fun u₀ _ => hopen_s u₀
            _ = (r : ℝ) * (((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (L / 2 - 2)) *
                  ((Q : ℝ) ^ 2 * pStar ^ (L / 2 + 2))) := by
                simp only [Finset.sum_const, nsmul_eq_mul, H.unif]
            _ ≤ (r : ℝ) * (((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (L / 2 - 2)) *
                  ((((r : ℝ) + 1) * (D : ℝ)) ^ 2 * pStar ^ (L / 2 + 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hQC 2) (by positivity))
                  (by positivity)) (Nat.cast_nonneg _)
            _ = pStar ^ 2 * ((r : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ) * lam ^ (L / 2 - 2)) * ρ ^ 2 := by
                have hlength : L / 2 + 2 = 2 + (L / 2 - 2) + 2 := by
                  obtain ⟨half, hdouble⟩ := hLe
                  omega
                rw [hsplit _ _ hlength, ← hscale (L / 2 - 2), ← hDsq]
                ring
            _ ≤ pStar ^ 2 * ((r : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ) * lam ^ (L / 2 - 2)) :=
                mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ0.le hρ_le1)
        · rw [dite_eq_right ha, Family.eval_empty]
          positivity
      -- B2b/B3b: `bodyStop` ≤ `pStar^2 * (r^2 * m₀ * (r+1) * ((k*(L+4)) / D) / (1 - lam))`
      have hB4 : (bodyStop st arm₁ arm₂ f a).eval wt ≤
          pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
            (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ)) / (1 - lam)) := by
        dsimp [bodyStop]
        by_cases ha : a ∈ L' arm₁ ∧ a ∈ L' arm₂
        · simp only [dite_eq_left ha, Family.eval_branch]
          let stopLeaf (u : ℕ) (y : HyperAssign L') (u₀ u₁ : Fin n)
              (idx : (gapSeqFam H u u₀ u₁).Index) : ℝ :=
            (let es_gap := (gapSeqFam H u u₀ u₁).value idx
             match es_gap with
             | [] => Family.empty
             | e₁ :: _ =>
               if Even u then
                 Family.branch (L' f) fun c_f =>
                   if hcf' : c_f ∈ L' f then
                     let F' := st.1 ∪ armPair arm₁ arm₂ a ha.1 ha.2 ∪
                       insert (⟨(f, c_f), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_gap y.1.2 c_f)
                     let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_gap
                     Family.guard (F'.card - st.1.card = u + 3)
                       (Family.one ((F', st.2.1, V'), a))
                   else Family.empty
               else
                 if hcf' : y.1.2 ∈ L' f then
                   Family.branch (L' e₁) fun c_other =>
                     let F' := st.1 ∪ armPair arm₁ arm₂ a ha.1 ha.2 ∪
                       insert (⟨(f, y.1.2), hcf'⟩ : HyperAssign L') (hyperAltListSet L' es_gap c_other y.1.2)
                     let V' := st.2.2 ∪ H.verts arm₁ ∪ H.verts arm₂ ∪ H.verts f ∪ listEdgeVerts H es_gap
                     Family.guard (F'.card - st.1.card = u + 3)
                       (Family.one ((F', st.2.1, V'), a))
                 else Family.empty).eval wt
          have hu_le : ∀ u ∈ Finset.Icc 1 L,
              ∑ y ∈ st.1, ∑ u₀ ∈ H.verts f, ∑ u₁ ∈ H.verts y.1.1,
                ∑ idx ∈ (gapSeqFam H u u₀ u₁).nodes, stopLeaf u y u₀ u₁ idx ≤
              pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ))) * lam ^ (u - 1) := by
            intro u huIcc
            rcases Finset.mem_Icc.1 huIcc with ⟨hu1, _⟩
            have hidx_le : ∀ (y : HyperAssign L') (u₀ u₁ : Fin n) idx,
                stopLeaf u y u₀ u₁ idx ≤ (Q : ℝ) * pStar ^ (u + 3) := by
              intro y u₀ u₁ idx
              dsimp only [stopLeaf]
              cases (gapSeqFam H u u₀ u₁).value idx with
              | nil => simp only [Family.eval_empty]; positivity
              | cons e₁ _ =>
                by_cases hevu : Even u
                · simp only [hevu, ↓reduceIte, Family.eval_branch]
                  calc ∑ c_f ∈ L' f, _
                      ≤ ∑ _c_f ∈ L' f, pStar ^ (u + 3) := Finset.sum_le_sum fun c_f hcf' => by
                        rw [dite_eq_left hcf']
                        exact hguardWeight _ _ _ _
                    _ = ((L' f).card : ℝ) * pStar ^ (u + 3) := by simp
                    _ ≤ (Q : ℝ) * pStar ^ (u + 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ f) (by positivity)
                · simp only [hevu, ↓reduceIte]
                  by_cases hcf' : y.1.2 ∈ L' f
                  · simp only [dite_eq_left hcf', Family.eval_branch]
                    calc ∑ c_other ∈ L' e₁, _
                        ≤ ∑ _c_other ∈ L' e₁, pStar ^ (u + 3) :=
                          Finset.sum_le_sum fun _ _ => hguardWeight _ _ _ _
                      _ = ((L' e₁).card : ℝ) * pStar ^ (u + 3) := by simp
                      _ ≤ (Q : ℝ) * pStar ^ (u + 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ e₁) (by positivity)
                  · simp only [hcf', ↓reduceDIte, Family.eval_empty]; positivity
            have hgap_s : ∀ y u₀ u₁, ∑ idx ∈ (gapSeqFam H u u₀ u₁).nodes, stopLeaf u y u₀ u₁ idx ≤
                ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1)) * ((Q : ℝ) * pStar ^ (u + 3)) := by
              intro y u₀ u₁
              calc ∑ idx ∈ (gapSeqFam H u u₀ u₁).nodes, stopLeaf u y u₀ u₁ idx
                  ≤ ∑ _idx ∈ (gapSeqFam H u u₀ u₁).nodes, ((Q : ℝ) * pStar ^ (u + 3)) :=
                    Finset.sum_le_sum fun idx _ => hidx_le y u₀ u₁ idx
                _ = (gapSeqFam H u u₀ u₁).eval (fun _ => (1 : ℝ)) * ((Q : ℝ) * pStar ^ (u + 3)) := by
                    simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1)) * ((Q : ℝ) * pStar ^ (u + 3)) :=
                    mul_le_mul_of_nonneg_right (gapSeqFam_eval_one_le H hdeg hcod hu1 u₀ u₁) (by positivity)
            calc ∑ y ∈ st.1, ∑ u₀ ∈ H.verts f, ∑ u₁ ∈ H.verts y.1.1,
                  ∑ idx ∈ (gapSeqFam H u u₀ u₁).nodes, stopLeaf u y u₀ u₁ idx
                ≤ ∑ y ∈ st.1, ∑ _u₀ ∈ H.verts f, ∑ _u₁ ∈ H.verts y.1.1,
                    (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1)) * ((Q : ℝ) * pStar ^ (u + 3))) :=
                  Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun u₀ _ =>
                    Finset.sum_le_sum fun u₁ _ => hgap_s y u₀ u₁
              _ = (st.1.card : ℝ) * ((r : ℝ) * ((r : ℝ) *
                    (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1)) * ((Q : ℝ) * pStar ^ (u + 3))))) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, H.unif]
              _ ≤ ((k * (L + 4) : ℕ) : ℝ) * ((r : ℝ) * ((r : ℝ) *
                    (((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1)) *
                      ((((r : ℝ) + 1) * (D : ℝ)) * pStar ^ (u + 3))))) := by
                  refine mul_le_mul (by exact_mod_cast hFc_k) ?_ (by positivity) (Nat.cast_nonneg _)
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hQC (by positivity)) (by positivity)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
              _ = pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                    (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ))) * lam ^ (u - 1) * ρ ^ 2 := by
                  rw [hsplit (u + 3) (u - 1) (by omega), ← hscale (u - 1), ← hDsq]
                  field_simp [hDpos.ne']
              _ ≤ pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                    (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ))) * lam ^ (u - 1) :=
                  mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ0.le hρ_le1)
          calc ∑ u ∈ Finset.Icc 1 L, _
              ≤ ∑ u ∈ Finset.Icc 1 L, (pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                  (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ))) * lam ^ (u - 1)) := Finset.sum_le_sum hu_le
            _ = pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                  (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ))) * ∑ u ∈ Finset.Icc 1 L, lam ^ (u - 1) := by
                rw [← Finset.mul_sum]
            _ ≤ pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                  (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ))) * (1 / (1 - lam)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hshift : ∑ u ∈ Finset.Icc 1 L, lam ^ (u - 1) = ∑ i ∈ Finset.Icc 0 (L - 1), lam ^ i := by
                  refine Finset.sum_nbij (fun u => u - 1) ?_ ?_ ?_ ?_
                  · intro u hu; rcases Finset.mem_Icc.1 hu with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
                  · intro u₁ hu₁ u₂ hu₂ hEq; rcases Finset.mem_Icc.1 hu₁ with ⟨h1, _⟩
                    rcases Finset.mem_Icc.1 hu₂ with ⟨h2, _⟩; dsimp only at hEq; omega
                  · intro i hi; rcases Finset.mem_Icc.1 hi with ⟨h1, h2⟩
                    exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Nat.add_sub_cancel i 1⟩
                  · intro _ _; rfl
                rw [hshift]; simpa using sum_Icc_pow_le hlam0 hlam1 0 (L - 1)
            _ = pStar ^ 2 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
                  (((k * (L + 4) : ℕ) : ℝ) / (D : ℝ)) / (1 - lam)) := by ring
        · rw [dite_eq_right ha, Family.eval_empty]
          positivity
      refine (add_le_add (add_le_add hB1 hB2) (add_le_add hB3 hB4)).trans (le_of_eq ?_)
      dsimp only [B_del]
      ring
    have hW_sq : (squarePrefix (bodyAll st)).eval wt ≤ K_arm * (D : ℝ) * B_del := by
      dsimp [squarePrefix]; simp only [Family.eval_branch, Family.eval_guard]
      have hB_del_nn : 0 ≤ B_del := by dsimp [B_del]; positivity
      have hstep_f : ∀ arm₁ arm₂ w₁ w₂,
          (if w₁ ≠ w₂ then ∑ f ∈ edgesThrough H w₁ w₂, ∑ a ∈ L' arm₁,
            (bodyAll st arm₁ arm₂ f a).eval wt else 0) ≤
          (m₀ : ℝ) * ((Q : ℝ) * (pStar ^ 2 * B_del)) := by
        intro arm₁ arm₂ w₁ w₂
        split_ifs with hw12
        · calc ∑ f ∈ edgesThrough H w₁ w₂, ∑ a ∈ L' arm₁, (bodyAll st arm₁ arm₂ f a).eval wt
              ≤ ∑ _f ∈ edgesThrough H w₁ w₂, ∑ _a ∈ L' arm₁, (pStar ^ 2 * B_del) :=
                Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun a _ => hBody_le arm₁ arm₂ f a
            _ = ((edgesThrough H w₁ w₂).card : ℝ) * (((L' arm₁).card : ℝ) * (pStar ^ 2 * B_del)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m₀ : ℝ) * ((Q : ℝ) * (pStar ^ 2 * B_del)) :=
                mul_le_mul (by exact_mod_cast hcod w₁ w₂ hw12)
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ arm₁) (mul_nonneg (sq_nonneg _) hB_del_nn))
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hB_del_nn)) (Nat.cast_nonneg _)
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hB_del_nn))
      let M_f : ℝ := (m₀ : ℝ) * ((Q : ℝ) * (pStar ^ 2 * B_del))
      have hMf_nn : 0 ≤ M_f := by dsimp [M_f]; positivity
      have hstep_a2 : ∀ v₂ arm₁ w₁,
          ∑ arm₂ ∈ edgesAt H v₂, ∑ w₂ ∈ (H.verts arm₂).erase v₂,
            (if w₁ ≠ w₂ then ∑ f ∈ edgesThrough H w₁ w₂, ∑ a ∈ L' arm₁,
              (bodyAll st arm₁ arm₂ f a).eval wt else 0) ≤
          (D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f) := by
        intro v₂ arm₁ w₁
        calc ∑ arm₂ ∈ edgesAt H v₂, ∑ w₂ ∈ (H.verts arm₂).erase v₂, _
            ≤ ∑ arm₂ ∈ edgesAt H v₂, ∑ _w₂ ∈ (H.verts arm₂).erase v₂, M_f :=
              Finset.sum_le_sum fun arm₂ _ => Finset.sum_le_sum fun w₂ _ => hstep_f arm₁ arm₂ w₁ w₂
          _ = ((edgesAt H v₂).card : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f) := by
              have hc : ∀ arm₂ ∈ edgesAt H v₂, ((H.verts arm₂).erase v₂).card = r - 1 :=
                fun arm₂ ha2 => card_verts_erase H (Finset.mem_filter.1 ha2).2
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl fun arm₂ ha2 => by rw [hc arm₂ ha2], Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v₂) (mul_nonneg (Nat.cast_nonneg _) hMf_nn)
      have hstep_a1 : ∀ v₁ v₂,
          ∑ arm₁ ∈ edgesAt H v₁, ∑ w₁ ∈ (H.verts arm₁).erase v₁,
            ∑ arm₂ ∈ edgesAt H v₂, ∑ w₂ ∈ (H.verts arm₂).erase v₂,
              (if w₁ ≠ w₂ then ∑ f ∈ edgesThrough H w₁ w₂, ∑ a ∈ L' arm₁,
                (bodyAll st arm₁ arm₂ f a).eval wt else 0) ≤
          (D : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f))) := by
        intro v₁ v₂
        calc ∑ arm₁ ∈ edgesAt H v₁, ∑ w₁ ∈ (H.verts arm₁).erase v₁, _
            ≤ ∑ arm₁ ∈ edgesAt H v₁, ∑ _w₁ ∈ (H.verts arm₁).erase v₁, ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f)) :=
              Finset.sum_le_sum fun arm₁ _ => Finset.sum_le_sum fun w₁ _ => hstep_a2 v₂ arm₁ w₁
          _ = ((edgesAt H v₁).card : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f))) := by
              have hc : ∀ arm₁ ∈ edgesAt H v₁, ((H.verts arm₁).erase v₁).card = r - 1 :=
                fun arm₁ ha1 => card_verts_erase H (Finset.mem_filter.1 ha1).2
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl fun arm₁ ha1 => by rw [hc arm₁ ha1], Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v₁)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMf_nn)))
      calc ∑ v₁ ∈ H.verts e, ∑ v₂ ∈ (H.verts e).erase v₁, _
          ≤ ∑ v₁ ∈ H.verts e, ∑ _v₂ ∈ (H.verts e).erase v₁,
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f)))) :=
            Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hstep_a1 v₁ v₂
        _ = (r : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * M_f))))) := by
            have hc : ∀ v₁ ∈ H.verts e, ((H.verts e).erase v₁).card = r - 1 := fun v₁ hv₁ => card_verts_erase H hv₁
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl fun v₁ hv₁ => by rw [hc v₁ hv₁], Finset.sum_const, nsmul_eq_mul, H.unif]
        _ ≤ (r : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * ((D : ℝ) * (((r - 1 : ℕ) : ℝ) *
              ((m₀ : ℝ) * ((((r : ℝ) + 1) * (D : ℝ)) * (pStar ^ 2 * B_del)))))))) := by
            dsimp [M_f]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQC
                  (mul_nonneg (sq_nonneg _) hB_del_nn)) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = K_arm * (D : ℝ) * B_del * ρ ^ 2 := by
            rw [← hDsq]
            dsimp only [K_arm]
            ring
        _ ≤ K_arm * (D : ℝ) * B_del :=
            mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ0.le hρ_le1)
    exact add_le_add hW_exc hW_sq
  exact moment_tail_of_expansion (pStar := pStar) (η := η) (C_omit := C_omit) (A₀ := A₀)
    (T := w * (D : ℝ)) μ M (fun ω => (hyperColorHost H L' g).vac (M ω))
    (fun ω => (hyperMixedSquareColors H (hyperErase H g L (hyperColoringOf L' (M ω))) e).card)
    stF stH Inv hInv_mono (∅, ∅, H.verts e) rfl rfl
    ⟨by simp, by simp, Finset.empty_subset _, by
      change (H.verts e).card ≤ r * (1 + 0 * (L + 4))
      simp [H.unif], Finset.Subset.rfl,
      fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    k hpStar_pos.le hη0 hCpos.le (by dsimp [A₀, W_exc, K_arm, B_del]; positivity) (mul_pos hw0 hDpos)
    (fun st hInv => hjoint st.1 st.2.1 hInv.2.2.1 (Nat.add_le_add hInv.1 hInv.2.1))
    Ext hExt_inv hExt_cover hExt_weight hmain_ineq

end HyperSquaresMoment

end

end CFJM.Erasure
