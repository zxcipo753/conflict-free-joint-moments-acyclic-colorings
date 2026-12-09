import CFJM.Contracts
import CFJM.ColoringApps.ListTrace

/-!
# Theorem 2 (`thm:list`) & Corollary 1.1 (`cor:cutoff`): Completing Arbitrary Acyclic Edge Lists

Applies `variable_lll_completion` (`ω = 2`) with the 4 charges of Section 5.2 (incident pairs,
mixed squares, adjacent/disjoint 2-blank nonsquare obstructions, and Step-4 injective tracing
for `m ≥ 3` blanks) to complete the post-erasure partial coloring `Φ₁` from `ErasurePkg.graphList`.
-/

namespace CFJM.ColoringApps

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

universe u v

section ListPools

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (Φ : G.edgeSet → Option (Fin N)) (M : G.edgeSet → Finset (Fin N))

private abbrev MenuChoice (e : GraphBlank G Φ) := {c : Fin N // c ∈ M e.1}

private noncomputable def menuDist {q : ℕ} (hq : 1 ≤ q)
    (hM_card : ∀ e : GraphBlank G Φ, (M e.1).card = q)
    (e : GraphBlank G Φ) : FinDist (MenuChoice G Φ M e) :=
  @FinDist.uniform (MenuChoice G Φ M e) _ (by
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by rw [hM_card e]; omega : 0 < (M e.1).card)
    exact ⟨⟨c, hc⟩⟩)

private lemma probOf_coord_eq_val_le {q : ℕ} (hq : 1 ≤ q)
    (hM_card : ∀ e : GraphBlank G Φ, (M e.1).card = q)
    (e : GraphBlank G Φ) (c : Fin N) :
    (prodDist (menuDist G Φ M hq hM_card)).probOf {z | (z e).1 = c} ≤ (q : ℝ)⁻¹ := by
  classical
  let w := menuDist G Φ M hq hM_card
  by_cases hc : c ∈ M e.1
  · have heq : {z : ∀ b, MenuChoice G Φ M b | (z e).1 = c} =
        {z : ∀ b, MenuChoice G Φ M b | z e = ⟨c, hc⟩} := by
      ext z; simp [Subtype.ext_iff]
    rw [heq]
    have hcard : Fintype.card (MenuChoice G Φ M e) = q := by
      simpa [MenuChoice] using hM_card e
    have hprob : (prodDist w).probOf {z | z e = ⟨c, hc⟩} = (w e).prob ⟨c, hc⟩ := by
      have h1 := prodDist_expect_split_one w e
        (FinDist.ind {z : ∀ b, MenuChoice G Φ M b | z e = ⟨c, hc⟩})
      rw [FinDist.expect_ind] at h1
      rw [h1]
      have hinner : ∀ a : MenuChoice G Φ M e,
          (prodDist fun i : {i : GraphBlank G Φ // i ≠ e} => w i.1).expect
            (fun y => FinDist.ind {z | z e = ⟨c, hc⟩} (insertCoord e a y)) =
          if a = ⟨c, hc⟩ then 1 else 0 := by
        intro a
        by_cases ha : a = ⟨c, hc⟩
        · subst ha
          have hconst : ∀ y, FinDist.ind {z : ∀ b, MenuChoice G Φ M b | z e = ⟨c, hc⟩}
              (insertCoord e ⟨c, hc⟩ y) = 1 := fun y =>
            FinDist.ind_apply_mem (by simp [insertCoord])
          simp [hconst, FinDist.expect_const]
        · have hconst : ∀ y, FinDist.ind {z : ∀ b, MenuChoice G Φ M b | z e = ⟨c, hc⟩}
              (insertCoord e a y) = 0 := fun y =>
            FinDist.ind_apply_notMem (by simp [insertCoord, ha])
          simp [hconst, FinDist.expect_const, ha]
      simp_rw [hinner]
      simp
    rw [hprob]
    dsimp [w, menuDist, FinDist.uniform]
    rw [hcard]
  · have hemp : {z : ∀ b, MenuChoice G Φ M b | (z e).1 = c} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hc (h ▸ (z e).2)
    rw [hemp, FinDist.probOf_empty]
    positivity

private lemma probOf_pair_eq_le {q : ℕ} (hq : 1 ≤ q)
    (hM_card : ∀ e : GraphBlank G Φ, (M e.1).card = q)
    {e₁ e₂ : GraphBlank G Φ} (hne : e₁ ≠ e₂) :
    (prodDist (menuDist G Φ M hq hM_card)).probOf {z | (z e₁).1 = (z e₂).1} ≤ (q : ℝ)⁻¹ := by
  classical
  let w := menuDist G Φ M hq hM_card
  have hsub : {z : ∀ b, MenuChoice G Φ M b | (z e₁).1 = (z e₂).1} ⊆
      ⋃ c ∈ (Finset.univ : Finset (MenuChoice G Φ M e₁)),
        ({z | (z e₁).1 = c.1} ∩ {z | (z e₂).1 = c.1}) := by
    intro z hz
    refine Set.mem_biUnion (Finset.mem_univ (z e₁)) ⟨rfl, hz.symm⟩
  calc
    (prodDist w).probOf {z | (z e₁).1 = (z e₂).1}
        ≤ (prodDist w).probOf (⋃ c ∈ (Finset.univ : Finset (MenuChoice G Φ M e₁)),
            ({z | (z e₁).1 = c.1} ∩ {z | (z e₂).1 = c.1})) := FinDist.probOf_mono _ hsub
    _ ≤ ∑ c : MenuChoice G Φ M e₁,
          (prodDist w).probOf ({z | (z e₁).1 = c.1} ∩ {z | (z e₂).1 = c.1}) :=
        FinDist.probOf_biUnion_le _ _ _
    _ = ∑ c : MenuChoice G Φ M e₁,
          (prodDist w).probOf {z | (z e₁).1 = c.1} * (prodDist w).probOf {z | (z e₂).1 = c.1} := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hd1 : EventDependsOn {z : ∀ b, MenuChoice G Φ M b | (z e₁).1 = c.1} {e₁} := by
          intro z₁ z₂ h; simp [h e₁ (Finset.mem_singleton_self _)]
        have hd2 : EventDependsOn {z : ∀ b, MenuChoice G Φ M b | (z e₂).1 = c.1} {e₂} := by
          intro z₁ z₂ h; simp [h e₂ (Finset.mem_singleton_self _)]
        exact prodDist_probOf_inter_eq_mul_of_disjoint w hd1 hd2
          (Finset.disjoint_singleton.2 hne)
    _ ≤ ∑ _ : MenuChoice G Φ M e₁, ((q : ℝ)⁻¹ * (q : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun c _ => ?_
        exact mul_le_mul (probOf_coord_eq_val_le G Φ M hq hM_card e₁ c.1)
          (probOf_coord_eq_val_le G Φ M hq hM_card e₂ c.1)
          (FinDist.probOf_nonneg _ _) (by positivity)
    _ = (q : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : Fintype.card (MenuChoice G Φ M e₁) = q := by
          simpa [MenuChoice] using hM_card e₁
        rw [hcard]
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        field_simp [hq_pos.ne']

private lemma probOf_prescribed_le {q : ℕ} (hq : 1 ≤ q)
    (hM_card : ∀ e : GraphBlank G Φ, (M e.1).card = q)
    (A : Finset (GraphBlank G Φ × Fin N)) (hfun : (A.image Prod.fst).card = A.card) :
    (prodDist (menuDist G Φ M hq hM_card)).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
      ((q : ℝ)⁻¹) ^ (A.image Prod.fst).card := by
  classical
  let w := menuDist G Φ M hq hM_card
  induction A using Finset.induction_on with
  | empty => simp
  | @insert ec A' hnot ih =>
    have hnot_fst : ec.1 ∉ A'.image Prod.fst := by
      intro hmem
      have hle : ((insert ec A').image Prod.fst).card ≤ A'.card := by
        rw [Finset.image_insert, Finset.insert_eq_of_mem hmem]
        exact Finset.card_image_le
      rw [hfun, Finset.card_insert_of_notMem hnot] at hle
      omega
    have hfun' : (A'.image Prod.fst).card = A'.card := by
      rw [Finset.image_insert, Finset.card_insert_of_notMem hnot_fst,
        Finset.card_insert_of_notMem hnot] at hfun
      omega
    have hev : {z : ∀ b, MenuChoice G Φ M b | ∀ p ∈ insert ec A', (z p.1).1 = p.2} =
        {z | (z ec.1).1 = ec.2} ∩ {z | ∀ p ∈ A', (z p.1).1 = p.2} := by
      ext z; simp
    have hd1 : EventDependsOn {z : ∀ b, MenuChoice G Φ M b | (z ec.1).1 = ec.2} {ec.1} := by
      intro z₁ z₂ h; simp [h ec.1 (Finset.mem_singleton_self _)]
    have hd2 : EventDependsOn {z : ∀ b, MenuChoice G Φ M b | ∀ p ∈ A', (z p.1).1 = p.2}
        (A'.image Prod.fst) := by
      intro z₁ z₂ h
      simp only [Set.mem_ofPred_eq]
      refine forall₂_congr fun p hp => ?_
      rw [h p.1 (Finset.mem_image.2 ⟨p, hp, rfl⟩)]
    have hdisj : Disjoint ({ec.1} : Finset (GraphBlank G Φ)) (A'.image Prod.fst) :=
      Finset.disjoint_singleton_left.2 hnot_fst
    rw [hev, prodDist_probOf_inter_eq_mul_of_disjoint w hd1 hd2 hdisj,
      Finset.image_insert, Finset.card_insert_of_notMem hnot_fst, pow_succ']
    exact mul_le_mul (probOf_coord_eq_val_le G Φ M hq hM_card ec.1 ec.2) (ih hfun')
      (FinDist.probOf_nonneg _ _) (by positivity)

private noncomputable def poolInc : Finset (Finset (GraphBlank G Φ)) := by
  classical
  exact Finset.univ.filter fun S =>
    S.card = 2 ∧ ∃ e₁ e₂ : GraphBlank G Φ, e₁ ≠ e₂ ∧ S = {e₁, e₂} ∧
      ∃ v : Fin n, v ∈ (e₁.1 : Sym2 (Fin n)) ∧ v ∈ (e₂.1 : Sym2 (Fin n))

private noncomputable def poolSq : Finset (Finset (GraphBlank G Φ)) := by
  classical
  exact Finset.univ.filter fun S =>
    S.card = 2 ∧ ∃ (e₁ e₂ : GraphBlank G Φ) (a : Fin N) (u v x y : Fin n)
      (_huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) (_hxy : G.Adj x y),
      e₁ ≠ e₂ ∧ S = {e₁, e₂} ∧
      (e₁.1 : Sym2 (Fin n)) = s(u, v) ∧ (e₂.1 : Sym2 (Fin n)) = s(x, y) ∧
      x ≠ v ∧ y ≠ u ∧ x ≠ y ∧
      Φ (mkEdge G hux) = some a ∧ Φ (mkEdge G hvy) = some a

private noncomputable def poolAdj2 : Finset (Finset (GraphBlank G Φ × Fin N)) := by
  classical
  exact Finset.univ.filter fun A =>
    A.card = 2 ∧ (A.image Prod.fst).card = 2 ∧
    ∃ (e₁ e₂ : GraphBlank G Φ) (c₁ c₂ : Fin N) (u v x : Fin n),
      A = {(e₁, c₁), (e₂, c₂)} ∧ e₁ ≠ e₂ ∧ c₁ ≠ c₂ ∧
      (e₁.1 : Sym2 (Fin n)) = s(u, v) ∧ (e₂.1 : Sym2 (Fin n)) = s(v, x) ∧ u ≠ x ∧
      (min c₁ c₂, max c₁ c₂) ∈ graphAltPathColorPairs G Φ u x 2

private noncomputable def poolDisj2 : Finset (Finset (GraphBlank G Φ × Fin N)) := by
  classical
  exact Finset.univ.filter fun A =>
    A.card = 2 ∧ (A.image Prod.fst).card = 2 ∧
    ∃ (col : G.edgeSet → Fin N) (c₁ c₂ : Fin N) (w₀ : Fin n) (p : G.Walk w₀ w₀)
      (e₁ e₂ : GraphBlank G Φ),
      IsProperEdgeColoringCol G col ∧
      (∀ e c, Φ e = some c → col e = c) ∧
      (∀ e : GraphBlank G Φ, col e.1 ∈ M e.1) ∧
      p.IsCycle ∧ 6 ≤ p.length ∧
      e₁ ≠ e₂ ∧ (∀ v : Fin n, ¬ (v ∈ (e₁.1 : Sym2 (Fin n)) ∧ v ∈ (e₂.1 : Sym2 (Fin n)))) ∧
      (∀ e' : G.edgeSet, (e' : Sym2 (Fin n)) ∈ p.edges → col e' = c₁ ∨ col e' = c₂) ∧
      A = walkBlankAssign G Φ p col ∧
      A.image Prod.fst = {e₁, e₂}

private noncomputable def poolMulti : Finset (Finset (GraphBlank G Φ × Fin N)) := by
  classical
  exact Finset.univ.filter fun A =>
    3 ≤ A.card ∧ (A.image Prod.fst).card = A.card ∧
    ∃ (col : G.edgeSet → Fin N) (c₁ c₂ : Fin N) (w₀ : Fin n) (p : G.Walk w₀ w₀),
      IsProperEdgeColoringCol G col ∧
      (∀ e c, Φ e = some c → col e = c) ∧
      (∀ e : GraphBlank G Φ, col e.1 ∈ M e.1) ∧
      p.IsCycle ∧
      (∀ e' : G.edgeSet, (e' : Sym2 (Fin n)) ∈ p.edges → col e' = c₁ ∨ col e' = c₂) ∧
      A = walkBlankAssign G Φ p col

private lemma card_poolInc_at_le {d_bl : ℕ} (hd : ∀ v : Fin n, graphBlankDeg G Φ v ≤ d_bl)
    (e₀ : GraphBlank G Φ) :
    ((poolInc G Φ).filter (fun S => e₀ ∈ S)).card ≤ 2 * d_bl := by
  classical
  let u₀ := (edgeEnds G e₀.1).1
  let v₀ := (edgeEnds G e₀.1).2
  have hu₀v₀_eq : (e₀.1 : Sym2 (Fin n)) = s(u₀, v₀) := edgeEnds_eq G e₀.1
  let side (w : Fin n) : Finset (Finset (GraphBlank G Φ)) :=
    (blankNbrs G Φ w).biUnion fun x =>
      match blankEdgeOpt G Φ w x with
      | some f => {{e₀, f}}
      | none => ∅
  have hsub : (poolInc G Φ).filter (fun S => e₀ ∈ S) ⊆ side u₀ ∪ side v₀ := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSinc, he₀S⟩
    rcases (Finset.mem_filter.1 hSinc).2 with ⟨_, e₁, e₂, _, rfl, v, hv1, hv2⟩
    have hpair : ∃ f : GraphBlank G Φ, ({e₁, e₂} : Finset _) = {e₀, f} ∧
        v ∈ (e₀.1 : Sym2 (Fin n)) ∧ v ∈ (f.1 : Sym2 (Fin n)) := by
      rcases Finset.mem_insert.1 he₀S with rfl | he02
      · exact ⟨e₂, rfl, hv1, hv2⟩
      · rw [Finset.mem_singleton.1 he02]
        exact ⟨e₁, Finset.pair_comm e₁ e₂, hv2, hv1⟩
    rcases hpair with ⟨f, hSeq, hv0, hvf⟩
    rw [hSeq]
    have hmem_side : ∀ w : Fin n, w ∈ (f.1 : Sym2 (Fin n)) → ({e₀, f} : Finset _) ∈ side w := by
      intro w hwf
      obtain ⟨x, hx⟩ : ∃ x : Fin n, (f.1 : Sym2 (Fin n)) = s(w, x) := by
        rcases f with ⟨⟨fv, _⟩, _⟩
        induction fv using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hwf
          rcases hwf with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      have hwx : G.Adj w x := by have := f.1.2; rw [hx] at this; exact G.mem_edgeSet.1 this
      have hblx : Φ (mkEdge G hwx) = none := by
        have : mkEdge G hwx = f.1 := Subtype.ext hx.symm
        rw [this]; exact f.2
      have hf_eq : (⟨mkEdge G hwx, hblx⟩ : GraphBlank G Φ) = f :=
        Subtype.ext (Subtype.ext hx.symm)
      refine Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hwx, hblx⟩, ?_⟩
      rw [blankEdgeOpt_eq_some G Φ hwx hblx, hf_eq]
      simp
    rw [hu₀v₀_eq, Sym2.mem_iff] at hv0
    rcases hv0 with rfl | rfl
    · exact Finset.mem_union_left _ (hmem_side u₀ hvf)
    · exact Finset.mem_union_right _ (hmem_side v₀ hvf)
  have hside_le : ∀ w : Fin n, (side w).card ≤ d_bl := fun w => by
    calc
      (side w).card ≤ (blankNbrs G Φ w).card * 1 := by
            refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
            cases blankEdgeOpt G Φ w x <;> simp
      _ = (blankNbrs G Φ w).card := mul_one _
      _ ≤ d_bl := (card_blankNbrs_le G Φ w).trans (hd w)
  calc
    ((poolInc G Φ).filter (fun S => e₀ ∈ S)).card ≤ (side u₀ ∪ side v₀).card :=
      Finset.card_le_card hsub
    _ ≤ (side u₀).card + (side v₀).card := Finset.card_union_le _ _
    _ ≤ d_bl + d_bl := Nat.add_le_add (hside_le u₀) (hside_le v₀)
    _ = 2 * d_bl := by omega

private lemma card_poolSq_at_le (hprop : IsProperPartialGraphColoring G Φ) (e₀ : GraphBlank G Φ) :
    ((poolSq G Φ).filter (fun S => e₀ ∈ S)).card ≤ (graphMixedSquareColors G Φ e₀.1).card := by
  classical
  let u₀ := (edgeEnds G e₀.1).1
  let v₀ := (edgeEnds G e₀.1).2
  have hu₀v₀_eq : (e₀.1 : Sym2 (Fin n)) = s(u₀, v₀) := edgeEnds_eq G e₀.1
  let sqMap : Fin N → Finset (GraphBlank G Φ) := fun a =>
    match oldStep G Φ u₀ a, oldStep G Φ v₀ a with
    | some x, some y =>
        match blankEdgeOpt G Φ x y with
        | some f => {e₀, f}
        | none => ∅
    | _, _ => ∅
  have hsub : (poolSq G Φ).filter (fun S => e₀ ∈ S) ⊆
      (graphMixedSquareColors G Φ e₀.1).image sqMap := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSsq, he₀S⟩
    rcases (Finset.mem_filter.1 hSsq).2 with
      ⟨_, e₁, e₂, a, u, v, x, y, huv, hux, hvy, hxy, _, rfl, he1, he2, hxv, hyu, hxy_ne, hcol1, hcol2⟩
    have hsym : ∃ (f : GraphBlank G Φ) (u' v' x' y' : Fin n)
        (huv' : G.Adj u' v') (hux' : G.Adj u' x') (hvy' : G.Adj v' y') (hxy' : G.Adj x' y'),
        ({e₁, e₂} : Finset _) = {e₀, f} ∧
        (e₀.1 : Sym2 (Fin n)) = s(u', v') ∧ (f.1 : Sym2 (Fin n)) = s(x', y') ∧
        x' ≠ v' ∧ y' ≠ u' ∧ x' ≠ y' ∧
        Φ (mkEdge G hux') = some a ∧ Φ (mkEdge G hvy') = some a := by
      rcases Finset.mem_insert.1 he₀S with rfl | he02
      · exact ⟨e₂, u, v, x, y, huv, hux, hvy, hxy, rfl, he1, he2, hxv, hyu, hxy_ne, hcol1, hcol2⟩
      · rw [Finset.mem_singleton.1 he02]
        have hcol1' : Φ (mkEdge G hux.symm) = some a := by
          have he : mkEdge G hux.symm = mkEdge G hux := Subtype.ext Sym2.eq_swap
          rw [he]; exact hcol1
        have hcol2' : Φ (mkEdge G hvy.symm) = some a := by
          have he : mkEdge G hvy.symm = mkEdge G hvy := Subtype.ext Sym2.eq_swap
          rw [he]; exact hcol2
        exact ⟨e₁, x, y, u, v, hxy, hux.symm, hvy.symm, huv, Finset.pair_comm e₁ e₂,
          he2, he1, hyu.symm, hxv.symm, huv.ne, hcol1', hcol2'⟩
    rcases hsym with ⟨f, u', v', x', y', huv', hux', hvy', hxy', hSeq, he0', hf', hxv', hyu', hxy'_ne, hc1', hc2'⟩
    have ha_mem : a ∈ graphMixedSquareColors G Φ e₀.1 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, u', v', x', y', huv', hux', hvy', hxy',
        he0', hxv', hyu', hxy'_ne, hc1', hc2', ?_⟩
      have he : (⟨s(x', y'), hxy'⟩ : G.edgeSet) = f.1 := Subtype.ext hf'.symm
      rw [he]; exact f.2
    refine Finset.mem_image.2 ⟨a, ha_mem, ?_⟩
    rw [hSeq]
    have hpair_eq : s(u₀, v₀) = s(u', v') := hu₀v₀_eq.symm.trans he0'
    rcases Sym2.eq_iff.1 hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs1 : oldStep G Φ u₀ a = some x' := oldStep_eq_some_of_proper G Φ hprop hux' hc1'
      have hs2 : oldStep G Φ v₀ a = some y' := oldStep_eq_some_of_proper G Φ hprop hvy' hc2'
      have hblf : Φ (mkEdge G hxy') = none := by
        have : mkEdge G hxy' = f.1 := Subtype.ext hf'.symm
        rw [this]; exact f.2
      have hf_eq : (⟨mkEdge G hxy', hblf⟩ : GraphBlank G Φ) = f :=
        Subtype.ext (Subtype.ext hf'.symm)
      simp only [sqMap, hs1, hs2, blankEdgeOpt_eq_some G Φ hxy' hblf, hf_eq]
    · have hs1 : oldStep G Φ u₀ a = some y' := oldStep_eq_some_of_proper G Φ hprop hvy' hc2'
      have hs2 : oldStep G Φ v₀ a = some x' := oldStep_eq_some_of_proper G Φ hprop hux' hc1'
      have hblf : Φ (mkEdge G hxy'.symm) = none := by
        have : mkEdge G hxy'.symm = f.1 := Subtype.ext (Sym2.eq_swap.trans hf'.symm)
        rw [this]; exact f.2
      have hf_eq : (⟨mkEdge G hxy'.symm, hblf⟩ : GraphBlank G Φ) = f :=
        Subtype.ext (Subtype.ext (Sym2.eq_swap.trans hf'.symm))
      simp only [sqMap, hs1, hs2, blankEdgeOpt_eq_some G Φ hxy'.symm hblf, hf_eq]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_poolAdj2_at_le {D d_bl : ℕ} {C_X : ℝ} (hCX : 0 < C_X)
    (hd : ∀ v : Fin n, graphBlankDeg G Φ v ≤ d_bl)
    (hAdj2 : ∀ x y : Fin n, x ≠ y → (∃ u : Fin n, G.Adj u x ∧ G.Adj u y) →
      ((graphAltPathColorPairs G Φ x y 2).card : ℝ) ≤ C_X * (D : ℝ))
    (e₀ : GraphBlank G Φ) :
    (((poolAdj2 G Φ).filter (fun A => e₀ ∈ A.image Prod.fst)).card : ℝ) ≤
      4 * (d_bl : ℝ) * (C_X * (D : ℝ)) := by
  classical
  let u₀ := (edgeEnds G e₀.1).1
  let v₀ := (edgeEnds G e₀.1).2
  have hu₀v₀_eq : (e₀.1 : Sym2 (Fin n)) = s(u₀, v₀) := edgeEnds_eq G e₀.1
  have hu₀v₀_adj : G.Adj u₀ v₀ := edgeEnds_adj G e₀.1
  let sideSet (piv other : Fin n) : Finset (Finset (GraphBlank G Φ × Fin N)) :=
    ((blankNbrs G Φ piv).filter (fun x => x ≠ other)).biUnion fun x =>
      match blankEdgeOpt G Φ piv x with
      | some f =>
          ((graphAltPathColorPairs G Φ other x 2).image (fun pc => {(e₀, pc.1), (f, pc.2)})) ∪
          ((graphAltPathColorPairs G Φ other x 2).image (fun pc => {(e₀, pc.2), (f, pc.1)}))
      | none => ∅
  have hsub : (poolAdj2 G Φ).filter (fun A => e₀ ∈ A.image Prod.fst) ⊆
      sideSet u₀ v₀ ∪ sideSet v₀ u₀ := by
    intro A hA
    rcases Finset.mem_filter.1 hA with ⟨hAadj, he₀A⟩
    rcases (Finset.mem_filter.1 hAadj).2 with
      ⟨_, _, e₁, e₂, c₁, c₂, u, v, x, rfl, _, _, he1, he2, hux, hpair⟩
    have hsym : ∃ (f : GraphBlank G Φ) (c₀ c_f : Fin N) (u' v' x' : Fin n),
        ({(e₁, c₁), (e₂, c₂)} : Finset _) = {(e₀, c₀), (f, c_f)} ∧
        (e₀.1 : Sym2 (Fin n)) = s(u', v') ∧ (f.1 : Sym2 (Fin n)) = s(v', x') ∧ u' ≠ x' ∧
        (min c₀ c_f, max c₀ c_f) ∈ graphAltPathColorPairs G Φ u' x' 2 := by
      have hmem0 : e₀ = e₁ ∨ e₀ = e₂ := by simpa using he₀A
      rcases hmem0 with rfl | rfl
      · exact ⟨e₂, c₁, c₂, u, v, x, rfl, he1, he2, hux, hpair⟩
      · have hpair_rev : (min c₂ c₁, max c₂ c₁) ∈ graphAltPathColorPairs G Φ x u 2 := by
          rcases Finset.mem_filter.1 hpair with ⟨_, hlt, p, hp, hlen, hcol⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [min_comm, max_comm],
            p.reverse, hp.reverse, by simpa using hlen, fun e he => ?_⟩
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
          simpa [min_comm, max_comm] using hcol e he
        exact ⟨e₁, c₂, c₁, x, v, u, Finset.pair_comm _ _,
          he2.trans Sym2.eq_swap, he1.trans Sym2.eq_swap, hux.symm, hpair_rev⟩
    rcases hsym with ⟨f, c₀, c_f, u', v', x', hAeq, he0', hf', hux', hpair'⟩
    rw [hAeq]
    have hmem_side : ∀ (piv other : Fin n), u' = other → v' = piv →
        ({(e₀, c₀), (f, c_f)} : Finset _) ∈ sideSet piv other := by
      intro piv other hu_eq hv_eq
      rcases hu_eq with rfl; rcases hv_eq with rfl
      have hpx : G.Adj v' x' := by
        have := f.1.2; rw [hf'] at this; exact G.mem_edgeSet.1 this
      have hblx : Φ (mkEdge G hpx) = none := by
        have : mkEdge G hpx = f.1 := Subtype.ext hf'.symm
        rw [this]; exact f.2
      have hf_eq : (⟨mkEdge G hpx, hblx⟩ : GraphBlank G Φ) = f :=
        Subtype.ext (Subtype.ext hf'.symm)
      refine Finset.mem_biUnion.2 ⟨x', Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, hpx, hblx⟩, hux'.symm⟩, ?_⟩
      simp only [blankEdgeOpt_eq_some G Φ hpx hblx, hf_eq]
      rcases le_total c₀ c_f with hle | hle
      · apply Finset.mem_union_left
        refine Finset.mem_image.2 ⟨(min c₀ c_f, max c₀ c_f), hpair', ?_⟩
        simp [min_eq_left hle, max_eq_right hle]
      · apply Finset.mem_union_right
        refine Finset.mem_image.2 ⟨(min c₀ c_f, max c₀ c_f), hpair', ?_⟩
        simp [min_eq_right hle, max_eq_left hle]
    have hends : s(u₀, v₀) = s(u', v') := hu₀v₀_eq.symm.trans he0'
    rcases Sym2.eq_iff.1 hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union_right _ (hmem_side v₀ u₀ rfl rfl)
    · exact Finset.mem_union_left _ (hmem_side u₀ v₀ rfl rfl)
  have hside_card : ∀ piv other : Fin n, G.Adj piv other →
      ((sideSet piv other).card : ℝ) ≤ 2 * (d_bl : ℝ) * (C_X * (D : ℝ)) := by
    intro piv other hpiv
    have hnat := Finset.card_biUnion_le
      (s := (blankNbrs G Φ piv).filter (fun x => x ≠ other))
      (t := fun x =>
        match blankEdgeOpt G Φ piv x with
        | some f =>
            ((graphAltPathColorPairs G Φ other x 2).image
              (fun pc : Fin N × Fin N => ({(e₀, pc.1), (f, pc.2)} : Finset _))) ∪
            ((graphAltPathColorPairs G Φ other x 2).image
              (fun pc : Fin N × Fin N => ({(e₀, pc.2), (f, pc.1)} : Finset _)))
        | none => ∅)
    have hcast : ((sideSet piv other).card : ℝ) ≤
        ∑ x ∈ (blankNbrs G Φ piv).filter (fun x => x ≠ other),
          (2 * (C_X * (D : ℝ))) := by
      have hcast0 : ((sideSet piv other).card : ℝ) ≤
          ∑ x ∈ (blankNbrs G Φ piv).filter (fun x => x ≠ other),
            (((match blankEdgeOpt G Φ piv x with
              | some f =>
                  ((graphAltPathColorPairs G Φ other x 2).image
                    (fun pc : Fin N × Fin N => ({(e₀, pc.1), (f, pc.2)} : Finset _))) ∪
                  ((graphAltPathColorPairs G Φ other x 2).image
                    (fun pc : Fin N × Fin N => ({(e₀, pc.2), (f, pc.1)} : Finset _)))
              | none => ∅).card : ℕ) : ℝ) := by exact_mod_cast hnat
      refine hcast0.trans (Finset.sum_le_sum fun x hx => ?_)
      rcases Finset.mem_filter.1 hx with ⟨hxbl, hxne⟩
      rcases (Finset.mem_filter.1 hxbl).2 with ⟨hpx, hblx⟩
      rw [blankEdgeOpt_eq_some G Φ hpx hblx]
      let f₀ : GraphBlank G Φ := ⟨mkEdge G hpx, hblx⟩
      have hun :
          ((((graphAltPathColorPairs G Φ other x 2).image
              (fun pc : Fin N × Fin N => ({(e₀, pc.1), (f₀, pc.2)} : Finset _))) ∪
            ((graphAltPathColorPairs G Φ other x 2).image
              (fun pc : Fin N × Fin N => ({(e₀, pc.2), (f₀, pc.1)} : Finset _)))).card : ℕ) ≤
          2 * (graphAltPathColorPairs G Φ other x 2).card := by
        calc
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ (graphAltPathColorPairs G Φ other x 2).card +
              (graphAltPathColorPairs G Φ other x 2).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (graphAltPathColorPairs G Φ other x 2).card := by omega
      have hun_r :
          ((((graphAltPathColorPairs G Φ other x 2).image
              (fun pc : Fin N × Fin N => ({(e₀, pc.1), (f₀, pc.2)} : Finset _))) ∪
            ((graphAltPathColorPairs G Φ other x 2).image
              (fun pc : Fin N × Fin N => ({(e₀, pc.2), (f₀, pc.1)} : Finset _)))).card : ℝ) ≤
          2 * ((graphAltPathColorPairs G Φ other x 2).card : ℝ) := by exact_mod_cast hun
      have hcx_le := hAdj2 other x hxne.symm ⟨piv, hpiv, hpx⟩
      linarith
    have hcard_flt : (((blankNbrs G Φ piv).filter (fun x => x ≠ other)).card : ℝ) ≤ (d_bl : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans ((card_blankNbrs_le G Φ piv).trans (hd piv))
    calc
      ((sideSet piv other).card : ℝ)
          ≤ (((blankNbrs G Φ piv).filter (fun x => x ≠ other)).card : ℝ) * (2 * (C_X * (D : ℝ))) := by
            simpa using hcast
      _ ≤ (d_bl : ℝ) * (2 * (C_X * (D : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_flt (by positivity)
      _ = 2 * (d_bl : ℝ) * (C_X * (D : ℝ)) := by ring
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu_r : (((poolAdj2 G Φ).filter (fun A => e₀ ∈ A.image Prod.fst)).card : ℝ) ≤
      ((sideSet u₀ v₀).card : ℝ) + ((sideSet v₀ u₀).card : ℝ) := by exact_mod_cast hu
  linarith [hside_card u₀ v₀ hu₀v₀_adj, hside_card v₀ u₀ hu₀v₀_adj.symm]

private lemma card_poolDisj2_at_le {d_bl : ℕ}
    (hprop : IsProperPartialGraphColoring G Φ)
    (hM_miss : ∀ (e : GraphBlank G Φ) (c : Fin N), c ∈ M e.1 → IsColorMissingAtEnds G Φ e.1 c)
    (hd : ∀ v : Fin n, graphBlankDeg G Φ v ≤ d_bl)
    (e₀ : GraphBlank G Φ) :
    ((poolDisj2 G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).card ≤
      (graphDisjointTwoBlankPairs G Φ e₀.1).card := by
  classical
  let u₀ := (edgeEnds G e₀.1).1
  let v₀ := (edgeEnds G e₀.1).2
  have hu₀v₀_eq : (e₀.1 : Sym2 (Fin n)) = s(u₀, v₀) := edgeEnds_eq G e₀.1
  let genDisj : Finset (Finset (GraphBlank G Φ × Fin N)) :=
    (graphDisjointTwoBlankPairs G Φ e₀.1).biUnion fun pc =>
      (traceStepSet G Φ u₀ pc.1 pc.2 0 v₀ pc.2 pc.1).image (insert (e₀, pc.1))
  have hsub : (poolDisj2 G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst) ⊆ genDisj := by
    intro A hA
    rcases Finset.mem_filter.1 hA with ⟨hAdisj, he₀A⟩
    rcases (Finset.mem_filter.1 hAdisj).2 with
      ⟨hcard2, _, col, c₁, c₂, w₀, p, e₁, e₂, hcol_prop, hcol_ext, hcol_M, hp_cyc, hp_len6,
        he12_ne, hdisj_ends, hbi, hA_eq, hfst_eq⟩
    have hmem0 : e₀ = e₁ ∨ e₀ = e₂ := by rw [hfst_eq] at he₀A; simpa using he₀A
    obtain ⟨f, hpair_fst, hdisj0f⟩ : ∃ f : GraphBlank G Φ,
        A.image Prod.fst = {e₀, f} ∧ f ≠ e₀ ∧
        ∀ v : Fin n, ¬ (v ∈ (e₀.1 : Sym2 (Fin n)) ∧ v ∈ (f.1 : Sym2 (Fin n))) := by
      rcases hmem0 with rfl | rfl
      · exact ⟨e₂, hfst_eq, he12_ne.symm, hdisj_ends⟩
      · exact ⟨e₁, hfst_eq.trans (Finset.pair_comm e₁ e₀), he12_ne, fun v ⟨h1, h2⟩ => hdisj_ends v ⟨h2, h1⟩⟩
    have he₀_on_p : (e₀.1 : Sym2 (Fin n)) ∈ p.edges := by
      rcases Finset.mem_image.1 he₀A with ⟨⟨e', c'⟩, hmem', rfl⟩
      rw [hA_eq] at hmem'
      exact (Finset.mem_filter.1 hmem').2.1
    have hf_on_p : (f.1 : Sym2 (Fin n)) ∈ p.edges := by
      have hf_fst : f ∈ A.image Prod.fst := by rw [hpair_fst]; simp
      rcases Finset.mem_image.1 hf_fst with ⟨⟨e', c'⟩, hmem', rfl⟩
      rw [hA_eq] at hmem'
      exact (Finset.mem_filter.1 hmem').2.1
    rw [hu₀v₀_eq] at he₀_on_p
    obtain ⟨huv', q₀, hq₀_path, hnot_mem, _, hpedges⟩ := cycle_extract_path G p hp_cyc he₀_on_p
    have hbi_cons : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ (SimpleGraph.Walk.cons huv' q₀).edges →
        col e = c₁ ∨ col e = c₂ := fun e he => hbi e ((hpedges e.1).2 (by simpa using he))
    obtain ⟨hab, halt_fwd, halt_rev, _⟩ :=
      isAltWalk_of_proper_bichromatic G huv' q₀ hq₀_path hnot_mem hcol_prop hbi_cons
    set a₀ := col (mkEdge G huv')
    set b₀ := if a₀ = c₁ then c₂ else c₁
    have he₀_eq : mkEdge G huv' = e₀.1 := Subtype.ext hu₀v₀_eq.symm
    have ha₀_M : a₀ ∈ M e₀.1 := by dsimp [a₀]; rw [he₀_eq]; exact hcol_M e₀
    have hf_M : col f.1 ∈ M f.1 := hcol_M f
    have ha₀_bi : a₀ = c₁ ∨ a₀ = c₂ := hbi_cons (mkEdge G huv') (by simp [mkEdge])
    have hcol_ab : ∀ d : Fin N, (d = c₁ ∨ d = c₂) → d = a₀ ∨ d = b₀ := by
      intro d hd_c
      rcases hd_c with hd1 | hd2
      · by_cases h1 : a₀ = c₁
        · left; exact hd1.trans h1.symm
        · right; simp [b₀, h1, hd1]
      · by_cases h1 : a₀ = c₁
        · right; simp [b₀, h1, hd2]
        · left; exact hd2.trans (ha₀_bi.resolve_left h1).symm
    have hpc_mem : (a₀, b₀) ∈ graphDisjointTwoBlankPairs G Φ e₀.1 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hM_miss e₀ a₀ ha₀_M,
        f.1, w₀, p, f.2, hdisj0f.2, hp_cyc, hp_len6, hu₀v₀_eq ▸ he₀_on_p, hf_on_p, ?_, ?_⟩
      · intro e' he' hne0 hnef
        have hnot_none : Φ e' ≠ none := by
          intro hnone
          have hmem_A : (⟨e', hnone⟩, col e') ∈ A := by
            rw [hA_eq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he', rfl⟩
          have hmem_fst : (⟨e', hnone⟩ : GraphBlank G Φ) ∈ A.image Prod.fst :=
            Finset.mem_image.2 ⟨_, hmem_A, rfl⟩
          rw [hpair_fst] at hmem_fst
          rcases Finset.mem_insert.1 hmem_fst with h1 | h2
          · exact hne0 (congrArg Subtype.val h1)
          · exact hnef (congrArg Subtype.val (Finset.mem_singleton.1 h2))
        rcases Option.ne_none_iff_exists'.1 hnot_none with ⟨col', hcol'⟩
        have heq_c : col e' = col' := hcol_ext e' col' hcol'
        rcases hcol_ab col' (heq_c ▸ hbi e' he') with rfl | rfl <;> simp [hcol']
      · have hmiss_f := hM_miss f (col f.1) hf_M
        rcases hcol_ab (col f.1) (hbi f.1 hf_on_p) with h | h <;> [left; right] <;> rwa [← h]
    have hA_split : A = insert (e₀, a₀) (walkBlankAssign G Φ q₀ col) := by
      rw [hA_eq]
      ext ⟨e, c⟩
      simp only [walkBlankAssign, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, hpedges, Prod.mk.injEq]
      constructor
      · rintro ⟨h1 | h2, hc⟩
        · left
          have he_eq : e = e₀ := Subtype.ext (Subtype.ext (h1.trans hu₀v₀_eq.symm))
          subst he_eq
          exact ⟨rfl, by rw [← hc, ← he₀_eq]⟩
        · right; exact ⟨h2, hc⟩
      · rintro (⟨rfl, rfl⟩ | ⟨h2, hc⟩)
        · exact ⟨Or.inl hu₀v₀_eq, by rw [← he₀_eq]⟩
        · exact ⟨Or.inr h2, hc⟩
    have he₀_not_q₀ : (e₀, a₀) ∉ walkBlankAssign G Φ q₀ col := by
      intro hmem
      have : (e₀.1 : Sym2 (Fin n)) ∈ q₀.edges := (Finset.mem_filter.1 hmem).2.1
      rw [hu₀v₀_eq] at this
      exact hnot_mem this
    have hq₀_card : (walkBlankAssign G Φ q₀ col).card = 1 := by
      rw [hA_split, Finset.card_insert_of_notMem he₀_not_q₀] at hcard2
      omega
    have hmiss_all : ∀ e : GraphBlank G Φ, IsColorMissingAtEnds G Φ e.1 (col e.1) :=
      fun e => hM_miss e (col e.1) (hcol_M e)
    have hmem_tr := walkBlankAssign_mem_traceStepSet G Φ hprop hcol_ext hmiss_all hab
      0 v₀ b₀ a₀ q₀ hq₀_path (Or.inr ⟨rfl, rfl⟩) halt_fwd halt_rev hq₀_card
    refine Finset.mem_biUnion.2 ⟨(a₀, b₀), hpc_mem, ?_⟩
    exact Finset.mem_image.2 ⟨walkBlankAssign G Φ q₀ col, hmem_tr, hA_split.symm⟩
  calc
    ((poolDisj2 G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).card ≤ genDisj.card :=
      Finset.card_le_card hsub
    _ ≤ (graphDisjointTwoBlankPairs G Φ e₀.1).card * 1 := by
          refine Finset.card_biUnion_le_card_mul _ _ _ fun pc _ => ?_
          exact Finset.card_image_le.trans (by
            simpa using card_traceStepSet_le G Φ hd u₀ pc.1 pc.2 0 v₀ pc.2 pc.1)
    _ = (graphDisjointTwoBlankPairs G Φ e₀.1).card := mul_one _

private lemma card_poolMulti_fiber_le {D q d_bl : ℕ}
    (hdeg : G.maxDegree ≤ D)
    (hprop : IsProperPartialGraphColoring G Φ)
    (hM_card : ∀ e : GraphBlank G Φ, (M e.1).card = q)
    (hM_miss : ∀ (e : GraphBlank G Φ) (c : Fin N), c ∈ M e.1 → IsColorMissingAtEnds G Φ e.1 c)
    (hd : ∀ v : Fin n, graphBlankDeg G Φ v ≤ d_bl)
    (e₀ : GraphBlank G Φ) {m : ℕ} (hm3 : 3 ≤ m) :
    (((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m)).card ≤
      (q * D + q ^ 2) * d_bl ^ (m - 2) := by
  classical
  let u₀ := (edgeEnds G e₀.1).1
  let v₀ := (edgeEnds G e₀.1).2
  have hu₀v₀_eq : (e₀.1 : Sym2 (Fin n)) = s(u₀, v₀) := edgeEnds_eq G e₀.1
  let branchA : Finset (Finset (GraphBlank G Φ × Fin N)) :=
    (M e₀.1).biUnion fun a₀ =>
      (oldIncidentColors G Φ v₀).biUnion fun b₀ =>
        (traceStepSet G Φ u₀ a₀ b₀ (m - 2) v₀ b₀ a₀).image (insert (e₀, a₀))
  let branchB : Finset (Finset (GraphBlank G Φ × Fin N)) :=
    (M e₀.1).biUnion fun a₀ =>
      (blankNbrs G Φ v₀).biUnion fun y₁ =>
        match blankEdgeOpt G Φ v₀ y₁ with
        | some e₁ =>
            (M e₁.1).biUnion fun b₀ =>
              (traceStepSet G Φ u₀ a₀ b₀ (m - 3) y₁ a₀ b₀).image
                (fun S => insert (e₀, a₀) (insert (e₁, b₀) S))
        | none => ∅
  have hsub :
      ((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m) ⊆
        branchA ∪ branchB := by
    intro A hA
    rcases Finset.mem_filter.1 hA with ⟨hA1, hAm⟩
    rcases Finset.mem_filter.1 hA1 with ⟨hAmul, he₀A⟩
    rcases (Finset.mem_filter.1 hAmul).2 with
      ⟨_, _, col, c₁, c₂, w₀, p, hcol_prop, hcol_ext, hcol_M, hp_cyc, hbi, hA_eq⟩
    have he₀_on_p : (e₀.1 : Sym2 (Fin n)) ∈ p.edges := by
      rcases Finset.mem_image.1 he₀A with ⟨⟨e', c'⟩, hmem', rfl⟩
      rw [hA_eq] at hmem'
      exact (Finset.mem_filter.1 hmem').2.1
    rw [hu₀v₀_eq] at he₀_on_p
    obtain ⟨huv', q₀, hq₀_path, hnot_mem, _, hpedges⟩ := cycle_extract_path G p hp_cyc he₀_on_p
    have hbi_cons : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ (SimpleGraph.Walk.cons huv' q₀).edges →
        col e = c₁ ∨ col e = c₂ := fun e he => hbi e ((hpedges e.1).2 (by simpa using he))
    obtain ⟨hab, halt_fwd, halt_rev, _⟩ :=
      isAltWalk_of_proper_bichromatic G huv' q₀ hq₀_path hnot_mem hcol_prop hbi_cons
    set a₀ := col (mkEdge G huv')
    set b₀ := if a₀ = c₁ then c₂ else c₁
    have he₀_eq : mkEdge G huv' = e₀.1 := Subtype.ext hu₀v₀_eq.symm
    have ha₀_M : a₀ ∈ M e₀.1 := by dsimp [a₀]; rw [he₀_eq]; exact hcol_M e₀
    have hA_split : A = insert (e₀, a₀) (walkBlankAssign G Φ q₀ col) := by
      rw [hA_eq]
      ext ⟨e, c⟩
      simp only [walkBlankAssign, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, hpedges, Prod.mk.injEq]
      constructor
      · rintro ⟨h1 | h2, hc⟩
        · left
          have he_eq : e = e₀ := Subtype.ext (Subtype.ext (h1.trans hu₀v₀_eq.symm))
          subst he_eq
          exact ⟨rfl, by rw [← hc, ← he₀_eq]⟩
        · right; exact ⟨h2, hc⟩
      · rintro (⟨rfl, rfl⟩ | ⟨h2, hc⟩)
        · exact ⟨Or.inl hu₀v₀_eq, by rw [← he₀_eq]⟩
        · exact ⟨Or.inr h2, hc⟩
    have he₀_not_q₀ : (e₀, a₀) ∉ walkBlankAssign G Φ q₀ col := by
      intro hmem
      have : (e₀.1 : Sym2 (Fin n)) ∈ q₀.edges := (Finset.mem_filter.1 hmem).2.1
      rw [hu₀v₀_eq] at this
      exact hnot_mem this
    have hq₀_card : (walkBlankAssign G Φ q₀ col).card = (m - 2) + 1 := by
      rw [hA_split, Finset.card_insert_of_notMem he₀_not_q₀] at hAm
      omega
    have hmiss_all : ∀ e : GraphBlank G Φ, IsColorMissingAtEnds G Φ e.1 (col e.1) :=
      fun e => hM_miss e (col e.1) (hcol_M e)
    obtain ⟨y₁, hv₀y₁, q₁, hq₀_def⟩ := walk_cons_of_ne G huv'.ne.symm q₀
    rw [hq₀_def] at hq₀_path halt_fwd halt_rev hq₀_card hA_split
    by_cases hbl1 : Φ (mkEdge G hv₀y₁) = none
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨a₀, ha₀_M, Finset.mem_biUnion.2 ⟨y₁,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₀y₁, hbl1⟩, ?_⟩⟩
      rw [blankEdgeOpt_eq_some G Φ hv₀y₁ hbl1]
      let e₁ : GraphBlank G Φ := ⟨mkEdge G hv₀y₁, hbl1⟩
      have hb₀_eq : col e₁.1 = b₀ := halt_fwd.1
      have hb₀_M : b₀ ∈ M e₁.1 := hb₀_eq ▸ hcol_M e₁
      have hq₀_bl : walkBlankAssign G Φ (SimpleGraph.Walk.cons hv₀y₁ q₁) col =
          insert (e₁, b₀) (walkBlankAssign G Φ q₁ col) := by
        simpa [e₁, hb₀_eq] using walkBlankAssign_cons_blank G Φ hv₀y₁ q₁ col hbl1
      have he₁_not_q₁ : (e₁, b₀) ∉ walkBlankAssign G Φ q₁ col := by
        intro hmem
        have h1 : s(v₀, y₁) ∈ q₁.edges := (Finset.mem_filter.1 hmem).2.1
        exact (List.nodup_cons.1 hq₀_path.edges_nodup).1 h1
      have hq₁_card : (walkBlankAssign G Φ q₁ col).card = (m - 3) + 1 := by
        rw [hq₀_bl, Finset.card_insert_of_notMem he₁_not_q₁] at hq₀_card
        omega
      have hrev_q₁ : IsAltWalk G col b₀ a₀ q₁.reverse := by
        rw [SimpleGraph.Walk.reverse_cons] at halt_rev
        exact ((isAltWalk_append G q₁.reverse _).1 halt_rev).1
      have hmem_tr := walkBlankAssign_mem_traceStepSet G Φ hprop hcol_ext hmiss_all hab
        (m - 3) y₁ a₀ b₀ q₁ hq₀_path.of_cons (Or.inl ⟨rfl, rfl⟩) halt_fwd.2 hrev_q₁ hq₁_card
      refine Finset.mem_biUnion.2 ⟨b₀, hb₀_M, Finset.mem_image.2
        ⟨walkBlankAssign G Φ q₁ col, hmem_tr, ?_⟩⟩
      rw [← hq₀_bl, ← hA_split]
    · apply Finset.mem_union_left
      rcases Option.ne_none_iff_exists'.1 hbl1 with ⟨c_old, hc_old⟩
      have hc_old_eq : c_old = b₀ := (hcol_ext _ _ hc_old).symm.trans halt_fwd.1
      rw [hc_old_eq] at hc_old
      have hb₀_old : b₀ ∈ oldIncidentColors G Φ v₀ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, y₁, hv₀y₁, hc_old⟩
      have hmem_tr := walkBlankAssign_mem_traceStepSet G Φ hprop hcol_ext hmiss_all hab
        (m - 2) v₀ b₀ a₀ (SimpleGraph.Walk.cons hv₀y₁ q₁) hq₀_path (Or.inr ⟨rfl, rfl⟩)
        halt_fwd halt_rev hq₀_card
      refine Finset.mem_biUnion.2 ⟨a₀, ha₀_M, Finset.mem_biUnion.2 ⟨b₀, hb₀_old, ?_⟩⟩
      exact Finset.mem_image.2 ⟨walkBlankAssign G Φ (SimpleGraph.Walk.cons hv₀y₁ q₁) col,
        hmem_tr, hA_split.symm⟩
  have hcardA : branchA.card ≤ q * D * d_bl ^ (m - 2) := by
    calc
      branchA.card ≤ (M e₀.1).card * (D * d_bl ^ (m - 2)) := by
        refine Finset.card_biUnion_le_card_mul _ _ _ fun a₀ _ => ?_
        calc
          _ ≤ (oldIncidentColors G Φ v₀).card * d_bl ^ (m - 2) :=
                Finset.card_biUnion_le_card_mul _ _ _ fun b₀ _ =>
                  Finset.card_image_le.trans
                    (card_traceStepSet_le G Φ hd u₀ a₀ b₀ (m - 2) v₀ b₀ a₀)
          _ ≤ D * d_bl ^ (m - 2) :=
                Nat.mul_le_mul_right _ ((card_oldIncidentColors_le G Φ v₀).trans hdeg)
      _ = q * D * d_bl ^ (m - 2) := by rw [hM_card e₀, mul_assoc]
  have hcardB : branchB.card ≤ q ^ 2 * d_bl ^ (m - 2) := by
    have hm_pow : d_bl * (q * d_bl ^ (m - 3)) = q * d_bl ^ (m - 2) := by
      have hsub1 : m - 2 = (m - 3) + 1 := by omega
      rw [hsub1, pow_succ']; ring
    calc
      branchB.card ≤ (M e₀.1).card * (d_bl * (q * d_bl ^ (m - 3))) := by
        refine Finset.card_biUnion_le_card_mul _ _ _ fun a₀ _ => ?_
        calc
          _ ≤ (blankNbrs G Φ v₀).card * (q * d_bl ^ (m - 3)) := by
                refine Finset.card_biUnion_le_card_mul _ _ _ fun y₁ _ => ?_
                cases blankEdgeOpt G Φ v₀ y₁ with
                | none => simp
                | some e₁ =>
                  calc
                    _ ≤ (M e₁.1).card * d_bl ^ (m - 3) :=
                          Finset.card_biUnion_le_card_mul _ _ _ fun b₀ _ =>
                            Finset.card_image_le.trans
                              (card_traceStepSet_le G Φ hd u₀ a₀ b₀ (m - 3) y₁ a₀ b₀)
                    _ = q * d_bl ^ (m - 3) := by rw [hM_card e₁]
          _ ≤ d_bl * (q * d_bl ^ (m - 3)) :=
                Nat.mul_le_mul_right _ ((card_blankNbrs_le G Φ v₀).trans (hd v₀))
      _ = q ^ 2 * d_bl ^ (m - 2) := by rw [hM_card e₀, hm_pow]; ring
  calc
    (((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m)).card
        ≤ (branchA ∪ branchB).card := Finset.card_le_card hsub
    _ ≤ branchA.card + branchB.card := Finset.card_union_le _ _
    _ ≤ q * D * d_bl ^ (m - 2) + q ^ 2 * d_bl ^ (m - 2) := Nat.add_le_add hcardA hcardB
    _ = (q * D + q ^ 2) * d_bl ^ (m - 2) := by ring

private lemma charge_multi_le {D q d_bl : ℕ} {σ C_X r₀ : ℝ}
    (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hCX : 0 < C_X)
    (hr₀ : r₀ = σ ^ 2 / (100000 * (1 + C_X)))
    (hσD_le_q : σ * (D : ℝ) ≤ (q : ℝ))
    (hd_real : (d_bl : ℝ) ≤ r₀ * (D : ℝ))
    (hdeg : G.maxDegree ≤ D)
    (hprop : IsProperPartialGraphColoring G Φ)
    (hM_card : ∀ e : GraphBlank G Φ, (M e.1).card = q)
    (hM_miss : ∀ (e : GraphBlank G Φ) (c : Fin N), c ∈ M e.1 → IsColorMissingAtEnds G Φ e.1 c)
    (hd : ∀ v : Fin n, graphBlankDeg G Φ v ≤ d_bl)
    (e₀ : GraphBlank G Φ) :
    ∑ A ∈ (poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst),
      (2 : ℝ) ^ (A.image Prod.fst).card *
        (prodDist (menuDist G Φ M hq hM_card)).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
      32 / 100000 := by
  classical
  let w := menuDist G Φ M hq hM_card
  let M_max : ℕ := Fintype.card (GraphBlank G Φ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hσD_pos : 0 < σ * (D : ℝ) := mul_pos hσ0 hD_pos
  have hr₀_pos : 0 < r₀ := by rw [hr₀]; positivity
  have hcard_le_M : ∀ A ∈ (poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst),
      A.card ∈ Finset.Icc 3 M_max := by
    intro A hA
    have hA' := (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).2
    have h3 : 3 ≤ A.card := hA'.1
    have hle : A.card ≤ M_max := by rw [← hA'.2.1]; exact Finset.card_le_univ _
    exact Finset.mem_Icc.2 ⟨h3, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hcard_le_M]
  let t : ℝ := 2 * r₀ / σ
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 2 / 100000 := by
    dsimp [t]; rw [hr₀]
    have hden : (0 : ℝ) < 1 + C_X := by linarith
    have h1 : σ / (1 + C_X) ≤ 1 := by rw [div_le_one hden]; linarith
    have hsimp : 2 * (σ ^ 2 / (100000 * (1 + C_X))) / σ = (2 / 100000) * (σ / (1 + C_X)) := by
      field_simp [hσ0.ne', hden.ne']
    rw [hsimp]; nlinarith
  have ht1 : t < 1 := by linarith
  have hterm_m : ∀ m ∈ Finset.Icc 3 M_max,
      ∑ A ∈ ((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m),
        (2 : ℝ) ^ (A.image Prod.fst).card *
          (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
        4 * (1 / σ + 1) * t ^ (m - 2) := by
    intro m hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.1 hm).1
    have hinner :
        ∀ A ∈ ((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m),
          (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
          (2 : ℝ) ^ m * ((q : ℝ)⁻¹) ^ m := by
      intro A hA
      rcases Finset.mem_filter.1 hA with ⟨hA1, hAm⟩
      have hfun : (A.image Prod.fst).card = A.card :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hA1).1).2.2.1
      have hfst_m : (A.image Prod.fst).card = m := hfun.trans hAm
      have hp := probOf_prescribed_le G Φ M hq hM_card A hfun
      rw [hfst_m] at hp ⊢
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    have hfc_r :
        ((((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m)).card : ℝ) ≤
          ((q : ℝ) * (D : ℝ) + (q : ℝ) ^ 2) * (d_bl : ℝ) ^ (m - 2) := by
      exact_mod_cast card_poolMulti_fiber_le G Φ M hdeg hprop hM_card hM_miss hd e₀ hm3
    have hratio : 2 * (d_bl : ℝ) / (q : ℝ) ≤ t := by
      dsimp [t]
      calc
        2 * (d_bl : ℝ) / (q : ℝ) ≤ 2 * (r₀ * (D : ℝ)) / (σ * (D : ℝ)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul (by linarith) (inv_anti₀ hσD_pos hσD_le_q) (by positivity) (by positivity)
        _ = 2 * r₀ / σ := by field_simp [hσ0.ne', hD_pos.ne']
    have hDq : (D : ℝ) / (q : ℝ) ≤ 1 / σ := by
      rw [div_le_div_iff₀ hq_real_pos hσ0]; linarith
    have hm_eq : m = (m - 2) + 2 := by omega
    calc
      ∑ A ∈ ((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m),
          (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}
          ≤ ((((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m)).card : ℝ) *
              ((2 : ℝ) ^ m * ((q : ℝ)⁻¹) ^ m) := by simpa using Finset.sum_le_sum hinner
      _ ≤ (((q : ℝ) * (D : ℝ) + (q : ℝ) ^ 2) * (d_bl : ℝ) ^ (m - 2)) *
            ((2 : ℝ) ^ m * ((q : ℝ)⁻¹) ^ m) :=
            mul_le_mul_of_nonneg_right hfc_r (by positivity)
      _ = 4 * ((D : ℝ) / (q : ℝ) + 1) * (2 * (d_bl : ℝ) / (q : ℝ)) ^ (m - 2) := by
            have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 2) * 4 := by
              conv_lhs => rw [hm_eq]
              rw [pow_add]; norm_num
            have hqm : ((q : ℝ)⁻¹) ^ m = ((q : ℝ)⁻¹) ^ (m - 2) * ((q : ℝ)⁻¹) ^ 2 := by
              conv_lhs => rw [hm_eq]
              rw [pow_add]
            rw [h2m, hqm, div_pow, mul_pow]
            have hqne : (q : ℝ) ≠ 0 := hq_real_pos.ne'
            field_simp [hqne]
            rw [one_div, mul_assoc, ← mul_pow, inv_mul_cancel₀ hqne, one_pow, mul_one]
      _ ≤ 4 * (1 / σ + 1) * t ^ (m - 2) :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hratio (m - 2))
              (by positivity) (by positivity)
  calc
    ∑ m ∈ Finset.Icc 3 M_max,
        ∑ A ∈ ((poolMulti G Φ M).filter (fun A => e₀ ∈ A.image Prod.fst)).filter (fun A => A.card = m),
          (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}
        ≤ ∑ m ∈ Finset.Icc 3 M_max, (4 * (1 / σ + 1) * t ^ (m - 2)) :=
          Finset.sum_le_sum hterm_m
    _ = 4 * (1 / σ + 1) * ∑ m ∈ Finset.Icc 3 M_max, t ^ (m - 2) := by rw [Finset.mul_sum]
    _ ≤ 4 * (1 / σ + 1) * (t * (1 - t)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hshift : ∑ m ∈ Finset.Icc 3 M_max, t ^ (m - 2) ≤
              t * ∑ k ∈ Finset.Icc 0 M_max, t ^ k := by
            rw [Finset.mul_sum]
            by_cases hM3 : 3 ≤ M_max
            · refine (Finset.sum_le_sum_of_subset_of_nonneg
                (s := Finset.Icc 0 (M_max - 3)) (t := Finset.Icc 0 M_max)
                (fun k hk => Finset.mem_Icc.2 ⟨Nat.zero_le _, by have := (Finset.mem_Icc.1 hk).2; omega⟩)
                (fun _ _ _ => mul_nonneg ht0 (pow_nonneg ht0 _))).trans' (le_of_eq ?_)
              refine Finset.sum_bij (fun m _ => m - 3) ?_ ?_ ?_ ?_
              · intro m hm; rcases Finset.mem_Icc.1 hm with ⟨_, h2⟩
                exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
              · intro m₁ hm₁ m₂ hm₂ h
                have h1 := (Finset.mem_Icc.1 hm₁).1; have h2 := (Finset.mem_Icc.1 hm₂).1; omega
              · intro k hk; have hk' := (Finset.mem_Icc.1 hk).2
                exact ⟨k + 3, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
              · intro m hm; have hm3 := (Finset.mem_Icc.1 hm).1
                have heq : m - 2 = (m - 3) + 1 := by omega
                rw [heq, pow_succ']
            · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
              exact Finset.sum_nonneg fun k _ => mul_nonneg ht0 (pow_nonneg ht0 _)
          exact hshift.trans (mul_le_mul_of_nonneg_left (geom_sum_Icc_le ht0 ht1 M_max) ht0)
    _ ≤ 32 / 100000 := by
          have hprod : (1 / σ + 1) * t ≤ 4 / 100000 := by
            dsimp [t]; rw [hr₀]
            have hden : (0 : ℝ) < 1 + C_X := by linarith
            have h1 : (1 + σ) / (1 + C_X) ≤ 2 := by rw [div_le_iff₀ hden]; linarith
            have hsimp : (1 / σ + 1) * (2 * (σ ^ 2 / (100000 * (1 + C_X))) / σ) =
                (2 / 100000) * ((1 + σ) / (1 + C_X)) := by
              field_simp [hσ0.ne', hden.ne']
            rw [hsimp]; nlinarith
          have hinv : (1 - t)⁻¹ ≤ 2 := by
            rw [inv_le_iff_one_le_mul₀ (sub_pos.2 ht1)]; linarith
          have hle1 : 4 * (1 / σ + 1) * (t * (1 - t)⁻¹) =
              4 * ((1 / σ + 1) * t) * (1 - t)⁻¹ := by ring
          rw [hle1]
          have h4 : 4 * ((1 / σ + 1) * t) ≤ 16 / 100000 := by linarith
          have hnonneg : 0 ≤ 4 * ((1 / σ + 1) * t) := by positivity
          nlinarith

end ListPools

section ListCompletionMain

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma sum_subtype_ite_eq {α : Type*}
    (P : Finset α) (Q : α → Prop) {d₁ : DecidablePred Q} {d₂ : DecidablePred Q} (g : α → ℝ) :
    ∑ x : {a // a ∈ P}, (@ite ℝ (Q x.1) (d₁ x.1) (g x.1) 0) =
      ∑ a ∈ @Finset.filter α Q d₂ P, g a := by
  let : DecidablePred Q := d₂
  rw [Finset.sum_filter (s := P) (p := Q) (f := g)]
  rw [← Finset.sum_coe_sort P (fun a => if Q a then g a else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Q x.1 <;> simp [h]

private theorem acyclic_of_avoid_pools
    {Φ₁ : G.edgeSet → Option (Fin N)} {M : G.edgeSet → Finset (Fin N)}
    (L : G.edgeSet → Finset (Fin N))
    (hΦL : ∀ e c, Φ₁ e = some c → c ∈ L e)
    (hΦprop : IsProperPartialGraphColoring G Φ₁)
    (hM : ∀ e : G.edgeSet, Φ₁ e = none →
      M e ⊆ L e ∧
      (∀ c ∈ M e, IsColorMissingAtEnds G Φ₁ e c ∧ ¬ ClosesOneBlankCycle G Φ₁ e c))
    (hNoOld : ∀ {w : Fin n} (p : G.Walk w w) (c₁ c₂ : Fin N), ¬ IsOldBichromaticCycle G Φ₁ p c₁ c₂)
    (z : ∀ e : GraphBlank G Φ₁, MenuChoice G Φ₁ M e)
    (hAvoidInc : ∀ S ∈ poolInc G Φ₁, ¬ ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1)
    (hAvoidSq : ∀ S ∈ poolSq G Φ₁, ¬ ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1)
    (hAvoidAdj2 : ∀ A ∈ poolAdj2 G Φ₁, ¬ ∀ p ∈ A, (z p.1).1 = p.2)
    (hAvoidDisj2 : ∀ A ∈ poolDisj2 G Φ₁ M, ¬ ∀ p ∈ A, (z p.1).1 = p.2)
    (hAvoidMulti : ∀ A ∈ poolMulti G Φ₁ M, ¬ ∀ p ∈ A, (z p.1).1 = p.2) :
    ∃ c : G.edgeSet → Fin N, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c := by
  classical
  let col : G.edgeSet → Fin N := fun e =>
    if h : Φ₁ e = none then (z ⟨e, h⟩).1
    else (Φ₁ e).get (Option.isSome_iff_ne_none.2 h)
  have hcol_ext : ∀ e c, Φ₁ e = some c → col e = c := by
    intro e c hc; simp [col, hc]
  have hcol_bl : ∀ e : GraphBlank G Φ₁, col e.1 = (z e).1 := by
    intro e; simp [col, e.2]
  have hcol_M : ∀ e : GraphBlank G Φ₁, col e.1 ∈ M e.1 := by intro e; rw [hcol_bl e]; exact (z e).2
  have hcol_L : ∀ e : G.edgeSet, col e ∈ L e := by
    intro e
    cases h : Φ₁ e with
    | some c => rw [hcol_ext e c h]; exact hΦL e c h
    | none => exact (hM e h).1 (hcol_M ⟨e, h⟩)
  have hcol_prop : IsProperEdgeColoringCol G col := by
    intro e₁ e₂ hne hshare heq
    cases h1 : Φ₁ e₁ with
    | some c₁ =>
      cases h2 : Φ₁ e₂ with
      | some c₂ =>
        rw [hcol_ext e₁ c₁ h1, hcol_ext e₂ c₂ h2] at heq
        subst heq; exact hΦprop e₁ e₂ hne hshare c₁ h1 h2
      | none =>
        rw [hcol_ext e₁ c₁ h1] at heq
        have hmiss := (hM e₂ h2).2 (col e₂) (hcol_M ⟨e₂, h2⟩) |>.1
        rcases hshare with ⟨v, hv1, hv2⟩
        exact hmiss e₁ hne ⟨v, hv2, hv1⟩ (heq ▸ h1)
    | none =>
      cases h2 : Φ₁ e₂ with
      | some c₂ =>
        rw [hcol_ext e₂ c₂ h2] at heq
        have hmiss := (hM e₁ h1).2 (col e₁) (hcol_M ⟨e₁, h1⟩) |>.1
        exact hmiss e₂ hne.symm hshare (heq.symm ▸ h2)
      | none =>
        let b₁ : GraphBlank G Φ₁ := ⟨e₁, h1⟩
        let b₂ : GraphBlank G Φ₁ := ⟨e₂, h2⟩
        have hbne : b₁ ≠ b₂ := fun h => hne (congrArg Subtype.val h)
        have hS_in : ({b₁, b₂} : Finset (GraphBlank G Φ₁)) ∈ poolInc G Φ₁ :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pair hbne, b₁, b₂, hbne, rfl, hshare⟩
        apply hAvoidInc {b₁, b₂} hS_in
        intro a ha b hb
        have heq_z : (z b₁).1 = (z b₂).1 := by rw [← hcol_bl b₁, ← hcol_bl b₂]; exact heq
        rcases Finset.mem_insert.1 ha with rfl | ha2 <;>
        rcases Finset.mem_insert.1 hb with rfl | hb2
        · rfl
        · rw [Finset.mem_singleton.1 hb2]; exact heq_z
        · rw [Finset.mem_singleton.1 ha2]; exact heq_z.symm
        · rw [Finset.mem_singleton.1 ha2, Finset.mem_singleton.1 hb2]
  refine ⟨col, hcol_L, hcol_prop, ?_⟩
  intro w₀ p hp c₁ c₂
  by_contra hall
  push Not at hall
  have hbi : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges → col e = c₁ ∨ col e = c₂ := by
    intro e he; have := hall e he; tauto
  let A : Finset (GraphBlank G Φ₁ × Fin N) := walkBlankAssign G Φ₁ p col
  have hfun_A : (A.image Prod.fst).card = A.card := card_image_fst_walkBlankAssign G Φ₁ p col
  have hA_holds : ∀ ec ∈ A, (z ec.1).1 = ec.2 := fun ec hec => by
    rw [← hcol_bl ec.1]; exact (Finset.mem_filter.1 hec).2.2
  by_cases hA0 : A.card = 0
  · have hA_empty : A = ∅ := Finset.card_eq_zero.1 hA0
    apply hNoOld p c₁ c₂
    refine ⟨hp, fun e he => ?_⟩
    cases h : Φ₁ e with
    | none =>
      exfalso
      have hmem : (⟨e, h⟩, col e) ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, he, rfl⟩
      rw [hA_empty] at hmem; exact Finset.notMem_empty _ hmem
    | some c =>
      have hc := hcol_ext e c h
      rcases hbi e he with h1 | h2
      · left; rw [← hc, h1]
      · right; rw [← hc, h2]
  · by_cases hA1 : A.card = 1
    · obtain ⟨⟨e₁, col₁⟩, hA_eq⟩ := Finset.card_eq_one.1 hA1
      have he₁_mem : (e₁, col₁) ∈ A := hA_eq ▸ Finset.mem_singleton_self _
      have he₁_on_p : (e₁.1 : Sym2 (Fin n)) ∈ p.edges := (Finset.mem_filter.1 he₁_mem).2.1
      have hcol₁_eq : col e₁.1 = col₁ := (Finset.mem_filter.1 he₁_mem).2.2
      let u₁ := (edgeEnds G e₁.1).1
      let v₁ := (edgeEnds G e₁.1).2
      have he₁_ends : (e₁.1 : Sym2 (Fin n)) = s(u₁, v₁) := edgeEnds_eq G e₁.1
      obtain ⟨huv₁, q₁, hq₁_path, hnot_mem, _, hpedges⟩ :=
        cycle_extract_path G p hp (he₁_ends ▸ he₁_on_p)
      have hbi_cons : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ (SimpleGraph.Walk.cons huv₁ q₁).edges →
          col e = c₁ ∨ col e = c₂ := fun e he => hbi e ((hpedges e.1).2 (by simpa using he))
      obtain ⟨hab, _, _, _⟩ :=
        isAltWalk_of_proper_bichromatic G huv₁ q₁ hq₁_path hnot_mem hcol_prop hbi_cons
      set a₀ := col (mkEdge G huv₁)
      set b₀ := if a₀ = c₁ then c₂ else c₁
      have he₁_sub : mkEdge G huv₁ = e₁.1 := Subtype.ext he₁_ends.symm
      have ha₀_eq : a₀ = col₁ := (congrArg col he₁_sub).trans hcol₁_eq
      have hno_close := (hM e₁.1 e₁.2).2 col₁ (hcol₁_eq ▸ hcol_M e₁) |>.2
      apply hno_close
      refine ⟨w₀, p, b₀, hp, he₁_on_p, by rw [← ha₀_eq]; exact hab.symm, fun e' he' hne' => ?_⟩
      cases h : Φ₁ e' with
      | none =>
        exfalso
        have hmem : (⟨e', h⟩, col e') ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, he', rfl⟩
        rw [hA_eq, Finset.mem_singleton] at hmem
        exact hne' (congrArg Subtype.val (Prod.mk.inj hmem).1)
      | some c =>
        have hc : col e' = c := hcol_ext e' c h
        have ha₀_bi : a₀ = c₁ ∨ a₀ = c₂ := hbi_cons (mkEdge G huv₁) (by simp [mkEdge])
        rcases hbi e' he' with h1 | h2
        · by_cases h1c : a₀ = c₁
          · right; rw [← ha₀_eq, h1c, ← h1, hc]
          · left; simp only [b₀, h1c, ↓reduceIte]; rw [← h1, hc]
        · by_cases h1c : a₀ = c₁
          · left; simp only [b₀, h1c, ↓reduceIte]; rw [← h2, hc]
          · right; rw [← ha₀_eq, ha₀_bi.resolve_left h1c, ← h2, hc]
    · by_cases hA2 : A.card = 2
      · obtain ⟨⟨e₁, col₁⟩, ⟨e₂, col₂⟩, hne_p, hA_eq⟩ := Finset.card_eq_two.1 hA2
        have he₁_mem : (e₁, col₁) ∈ A := hA_eq ▸ Finset.mem_insert_self _ _
        have he₂_mem : (e₂, col₂) ∈ A := hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have he₁_on_p : (e₁.1 : Sym2 (Fin n)) ∈ p.edges := (Finset.mem_filter.1 he₁_mem).2.1
        have he₂_on_p : (e₂.1 : Sym2 (Fin n)) ∈ p.edges := (Finset.mem_filter.1 he₂_mem).2.1
        have hcol₁_eq : col e₁.1 = col₁ := (Finset.mem_filter.1 he₁_mem).2.2
        have hcol₂_eq : col e₂.1 = col₂ := (Finset.mem_filter.1 he₂_mem).2.2
        have he12_ne : e₁ ≠ e₂ := fun heq => hne_p (Prod.ext heq (by rw [← hcol₁_eq, ← hcol₂_eq, heq]))
        have hfst_eq : A.image Prod.fst = {e₁, e₂} := by rw [hA_eq]; simp
        let u₁ := (edgeEnds G e₁.1).1
        let v₁ := (edgeEnds G e₁.1).2
        have he₁_ends : (e₁.1 : Sym2 (Fin n)) = s(u₁, v₁) := edgeEnds_eq G e₁.1
        obtain ⟨huv₁, q₁, hq₁_path, hnot_mem, hp_len_eq, hpedges⟩ :=
          cycle_extract_path G p hp (he₁_ends ▸ he₁_on_p)
        have hbi_cons : ∀ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ (SimpleGraph.Walk.cons huv₁ q₁).edges →
            col e = c₁ ∨ col e = c₂ := fun e he => hbi e ((hpedges e.1).2 (by simpa using he))
        obtain ⟨_, halt_fwd, _, hq₁_odd⟩ :=
          isAltWalk_of_proper_bichromatic G huv₁ q₁ hq₁_path hnot_mem hcol_prop hbi_cons
        have hp_len3 : 3 ≤ p.length := hp.three_le_length
        have hp_even : p.length % 2 = 0 := by omega
        have hp_len4 : 4 ≤ p.length := by omega
        by_cases hshare : ∃ v : Fin n, v ∈ (e₁.1 : Sym2 (Fin n)) ∧ v ∈ (e₂.1 : Sym2 (Fin n))
        · rcases hshare with ⟨v, hv1, hv2⟩
          obtain ⟨u, hu_eq⟩ : ∃ u : Fin n, (e₁.1 : Sym2 (Fin n)) = s(u, v) := by
            rcases e₁ with ⟨⟨fv, _⟩, _⟩
            induction fv using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hv1
              rcases hv1 with rfl | rfl
              · exact ⟨b, Sym2.eq_swap⟩
              · exact ⟨a, rfl⟩
          obtain ⟨x, hx_eq⟩ : ∃ x : Fin n, (e₂.1 : Sym2 (Fin n)) = s(v, x) := by
            rcases e₂ with ⟨⟨fv, _⟩, _⟩
            induction fv using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hv2
              rcases hv2 with rfl | rfl
              · exact ⟨b, rfl⟩
              · exact ⟨a, Sym2.eq_swap⟩
          have hux_ne : u ≠ x := fun hux =>
            he12_ne (Subtype.ext (Subtype.ext (hu_eq.trans (by rw [hux, Sym2.eq_swap]; exact hx_eq.symm))))
          have hc12_ne : col₁ ≠ col₂ := by
            rw [← hcol₁_eq, ← hcol₂_eq]
            exact hcol_prop e₁.1 e₂.1 (fun h => he12_ne (Subtype.ext h)) ⟨v, hv1, hv2⟩
          obtain ⟨huv', q', hq'_path, hnot_uv, hplen', hpedges'⟩ :=
            cycle_extract_path G p hp (hu_eq ▸ he₁_on_p)
          have he₂_in_q' : s(v, x) ∈ q'.edges := by
            have := (hpedges' (e₂.1 : Sym2 (Fin n))).1 he₂_on_p
            rw [hx_eq] at this
            rcases this with hbad | hmem
            · exact absurd (hu_eq.trans hbad.symm |>.trans hx_eq.symm)
                (fun h => he12_ne (Subtype.ext (Subtype.ext h)))
            · exact hmem
          cases q' with
          | nil => exact absurd rfl huv'.ne
          | @cons _ x' _ hvx' q_old =>
            have hx'_eq : x' = x := by
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₂_in_q'
              rcases he₂_in_q' with heq | hmem_tail
              · rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h1, _⟩
                · exact h.symm
                · exact absurd h1 hvx'.ne
              · exfalso
                have hv_in : v ∈ q_old.support :=
                  SimpleGraph.Walk.fst_mem_support_of_mem_edges q_old hmem_tail
                exact ((SimpleGraph.Walk.cons_isPath_iff hvx' q_old).1 hq'_path).2 hv_in
            rcases hx'_eq with rfl
            have hq_old_path : q_old.IsPath := hq'_path.of_cons
            have hq_old_len : 2 ≤ q_old.length := by simp at hplen'; omega
            have hq_old_mem : (min col₁ col₂, max col₁ col₂) ∈ graphAltPathColorPairs G Φ₁ u x' 2 := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, min_lt_max.2 hc12_ne,
                q_old.reverse, hq_old_path.reverse, by simpa using hq_old_len, fun e' he' => ?_⟩
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'
              have he'_in_p : (e' : Sym2 (Fin n)) ∈ p.edges :=
                (hpedges' e'.1).2 (Or.inr (by simp [he']))
              have he'_ne1 : e' ≠ e₁.1 := fun heq => by
                rw [heq, hu_eq] at he'
                exact hnot_uv (List.mem_cons_of_mem _ he')
              have he'_ne2 : e' ≠ e₂.1 := fun heq => by
                rw [heq, hx_eq] at he'
                exact (List.nodup_cons.1 hq'_path.edges_nodup).1 he'
              cases h : Φ₁ e' with
              | none =>
                exfalso
                have hmem : (⟨e', h⟩, col e') ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, he'_in_p, rfl⟩
                rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact he'_ne1 (congrArg Subtype.val (Prod.mk.inj h1).1)
                · exact he'_ne2 (congrArg Subtype.val (Prod.mk.inj h2).1)
              | some c =>
                have hc : col e' = c := hcol_ext e' c h
                have hbi1 : col₁ = c₁ ∨ col₁ = c₂ := hcol₁_eq ▸ hbi e₁.1 he₁_on_p
                have hbi2 : col₂ = c₁ ∨ col₂ = c₂ := hcol₂_eq ▸ hbi e₂.1 he₂_on_p
                have hpair_set : ∀ d : Fin N, (d = c₁ ∨ d = c₂) → d = min col₁ col₂ ∨ d = max col₁ col₂ := by
                  intro d hd
                  have hd12 : d = col₁ ∨ d = col₂ := by
                    rcases hbi1 with h1 | h1 <;> rcases hbi2 with h2 | h2
                    · exact absurd (h1.trans h2.symm) hc12_ne
                    · rwa [h1, h2]
                    · rw [h1, h2]; exact hd.symm
                    · exact absurd (h1.trans h2.symm) hc12_ne
                  rcases le_total col₁ col₂ with hle | hle
                  · rwa [min_eq_left hle, max_eq_right hle]
                  · rw [min_eq_right hle, max_eq_left hle]; exact hd12.symm
                rcases hpair_set c (hc ▸ hbi e' he'_in_p) with rfl | rfl
                · left; rfl
                · right; rfl
            have hA_in : A ∈ poolAdj2 G Φ₁ :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hA2, hfun_A.trans hA2,
                e₁, e₂, col₁, col₂, u, v, x', hA_eq, he12_ne, hc12_ne, hu_eq, hx_eq, hux_ne, hq_old_mem⟩
            exact hAvoidAdj2 A hA_in hA_holds
        · push Not at hshare
          by_cases hlen4 : p.length = 4
          · have hq₁_len3 : q₁.length = 3 := by omega
            obtain ⟨y, hv₁y, r₁, hq1_def⟩ := walk_cons_of_ne G huv₁.ne.symm q₁
            rw [hq1_def] at hq₁_len3 hnot_mem hpedges halt_fwd
            cases r₁ with
            | nil => simp at hq₁_len3
            | @cons _ x _ hyx r₂ =>
              cases r₂ with
              | nil => simp at hq₁_len3
              | @cons _ u' _ hxu' r₃ =>
                cases r₃ with
                | cons _ _ => simp at hq₁_len3
                | nil =>
                  have hvy_ne2 : mkEdge G hv₁y ≠ e₂.1 := fun heq =>
                    hshare v₁ (by rw [he₁_ends]; simp) (by rw [← heq]; simp [mkEdge])
                  have hxu_ne2 : mkEdge G hxu' ≠ e₂.1 := fun heq =>
                    hshare u₁ (by rw [he₁_ends]; simp) (by rw [← heq]; simp [mkEdge])
                  have he₂_eq : (e₂.1 : Sym2 (Fin n)) = s(x, y) := by
                    have hmem := (hpedges e₂.1).1 he₂_on_p
                    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                      List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h0 | h1 | h2 | h3
                    · exact absurd (Subtype.ext (Subtype.ext (h0.trans he₁_ends.symm))) he12_ne.symm
                    · exact absurd (Subtype.ext h1.symm) hvy_ne2
                    · exact h2.trans Sym2.eq_swap
                    · exact absurd (Subtype.ext h3.symm) hxu_ne2
                  set a₀ := col (mkEdge G huv₁)
                  set b₀ := if a₀ = c₁ then c₂ else c₁
                  have hvy_old : Φ₁ (mkEdge G hv₁y) ≠ none := by
                    intro hnone
                    have hmem : (⟨mkEdge G hv₁y, hnone⟩, col (mkEdge G hv₁y)) ∈ A :=
                      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpedges _).2 (Or.inr (by simp [mkEdge])), rfl⟩
                    rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                    rcases hmem with h1 | h2
                    · have : s(v₁, y) = s(u₁, v₁) :=
                        (congrArg (fun p : GraphBlank G Φ₁ × Fin N => (p.1.1 : Sym2 (Fin n))) h1).trans he₁_ends
                      exact hnot_mem (by simp [this])
                    · exact hvy_ne2 (congrArg (fun p : GraphBlank G Φ₁ × Fin N => p.1.1) h2)
                  have hux_old : Φ₁ (mkEdge G hxu'.symm) ≠ none := by
                    intro hnone
                    have hmem : (⟨mkEdge G hxu'.symm, hnone⟩, col (mkEdge G hxu'.symm)) ∈ A :=
                      Finset.mem_filter.2 ⟨Finset.mem_univ _,
                        (hpedges _).2 (Or.inr (by simp [mkEdge, Sym2.eq_swap])), rfl⟩
                    rw [hA_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
                    rcases hmem with h1 | h2
                    · have : s(u₁, x) = s(u₁, v₁) :=
                        (congrArg (fun p : GraphBlank G Φ₁ × Fin N => (p.1.1 : Sym2 (Fin n))) h1).trans he₁_ends
                      exact hnot_mem (by rw [← this, Sym2.eq_swap]; simp)
                    · have heq' : mkEdge G hxu'.symm = e₂.1 :=
                        congrArg (fun p : GraphBlank G Φ₁ × Fin N => p.1.1) h2
                      exact hxu_ne2 ((Subtype.ext Sym2.eq_swap).trans heq')
                  rcases Option.ne_none_iff_exists'.1 hvy_old with ⟨c_vy, hc_vy⟩
                  rcases Option.ne_none_iff_exists'.1 hux_old with ⟨c_ux, hc_ux⟩
                  have hc_vy_eq : c_vy = b₀ := (hcol_ext _ _ hc_vy).symm.trans halt_fwd.1
                  have hc_ux_eq : c_ux = b₀ := by
                    have h3 : col (mkEdge G hxu') = b₀ := halt_fwd.2.2.1
                    have he : mkEdge G hxu'.symm = mkEdge G hxu' := Subtype.ext Sym2.eq_swap
                    rw [← hcol_ext _ _ hc_ux, he, h3]
                  subst hc_vy_eq
                  rw [hc_ux_eq] at hc_ux
                  have hcol2_eq_a0 : col e₂.1 = a₀ := by
                    have he : e₂.1 = mkEdge G hyx := Subtype.ext (he₂_eq.trans Sym2.eq_swap)
                    rw [he]; exact halt_fwd.2.1
                  have hcol1_eq_a0 : col e₁.1 = a₀ := by
                    have he : e₁.1 = mkEdge G huv₁ := Subtype.ext he₁_ends
                    rw [he]
                  have hxv_ne : x ≠ v₁ := fun h => hshare v₁ (by rw [he₁_ends]; simp) (by rw [he₂_eq, h]; simp)
                  have hyu_ne : y ≠ u₁ := fun h => hshare u₁ (by rw [he₁_ends]; simp) (by rw [he₂_eq, h]; simp)
                  have hS_in : ({e₁, e₂} : Finset (GraphBlank G Φ₁)) ∈ poolSq G Φ₁ :=
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_pair he12_ne,
                      e₁, e₂, b₀, u₁, v₁, x, y, huv₁, hxu'.symm, hv₁y, hyx.symm,
                      he12_ne, rfl, he₁_ends, he₂_eq, hxv_ne, hyu_ne, hyx.ne.symm, hc_ux, hc_vy⟩
                  apply hAvoidSq {e₁, e₂} hS_in
                  intro a ha b hb
                  have heq_z : (z e₁).1 = (z e₂).1 := by
                    rw [← hcol_bl e₁, ← hcol_bl e₂, hcol1_eq_a0, hcol2_eq_a0]
                  rcases Finset.mem_insert.1 ha with rfl | ha2 <;>
                  rcases Finset.mem_insert.1 hb with rfl | hb2
                  · rfl
                  · rw [Finset.mem_singleton.1 hb2]; exact heq_z
                  · rw [Finset.mem_singleton.1 ha2]; exact heq_z.symm
                  · rw [Finset.mem_singleton.1 ha2, Finset.mem_singleton.1 hb2]
          · have hlen6 : 6 ≤ p.length := by omega
            have hA_in : A ∈ poolDisj2 G Φ₁ M :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hA2, hfun_A.trans hA2,
                col, c₁, c₂, w₀, p, e₁, e₂, hcol_prop, hcol_ext, hcol_M, hp, hlen6,
                he12_ne, fun v h => hshare v h.1 h.2, hbi, rfl, hfst_eq⟩
            exact hAvoidDisj2 A hA_in hA_holds
      · have hA3 : 3 ≤ A.card := by omega
        have hA_in : A ∈ poolMulti G Φ₁ M :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hA3, hfun_A,
            col, c₁, c₂, w₀, p, hcol_prop, hcol_ext, hcol_M, hp, hbi, rfl⟩
        exact hAvoidMulti A hA_in hA_holds

/-- Complete `Φ₁` into a full acyclic list edge coloring via Section 5.2's 4-charge variable LLL. -/
private theorem complete_list_coloring_of_erasure
    {D : ℕ} (hD : 1 ≤ D)
    {σ C_X r₀ b₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hCX : 0 < C_X)
    (hr₀ : r₀ = σ ^ 2 / (100000 * (1 + C_X))) (hb₀ : b₀ = σ ^ 2 / 256)
    (L : G.edgeSet → Finset (Fin N)) (hdeg : G.maxDegree ≤ D)
    (Φ₁ : G.edgeSet → Option (Fin N)) (M : G.edgeSet → Finset (Fin N))
    (hΦL : ∀ e c, Φ₁ e = some c → c ∈ L e)
    (hΦprop : IsProperPartialGraphColoring G Φ₁)
    (hM : ∀ e : G.edgeSet, Φ₁ e = none →
      M e ⊆ L e ∧ (M e).card = Nat.ceil (σ * (D : ℝ)) ∧
      (∀ c ∈ M e, IsColorMissingAtEnds G Φ₁ e c ∧ ¬ ClosesOneBlankCycle G Φ₁ e c))
    (hNoOld : ∀ {w : Fin n} (p : G.Walk w w) (c₁ c₂ : Fin N), ¬ IsOldBichromaticCycle G Φ₁ p c₁ c₂)
    (hBlankDeg : ∀ v : Fin n, (graphBlankDeg G Φ₁ v : ℝ) ≤ r₀ * (D : ℝ))
    (hMixedSq : ∀ e : G.edgeSet, Φ₁ e = none →
      ((graphMixedSquareColors G Φ₁ e).card : ℝ) ≤ σ * (D : ℝ) / 64)
    (hAdj2 : ∀ x y : Fin n, x ≠ y → (∃ u : Fin n, G.Adj u x ∧ G.Adj u y) →
      ((graphAltPathColorPairs G Φ₁ x y 2).card : ℝ) ≤ C_X * (D : ℝ))
    (hDisj2 : ∀ e : G.edgeSet, Φ₁ e = none →
      ((graphDisjointTwoBlankPairs G Φ₁ e).card : ℝ) ≤ 2 * b₀ * (D : ℝ) ^ 2) :
    ∃ c : G.edgeSet → Fin N, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c := by
  classical
  let q : ℕ := Nat.ceil (σ * (D : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hσD_pos : 0 < σ * (D : ℝ) := mul_pos hσ0 hD_pos
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hσD_pos).ne'
  have hσD_le_q : σ * (D : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hM_card : ∀ e : GraphBlank G Φ₁, (M e.1).card = q := fun e => (hM e.1 e.2).2.1
  have hM_miss : ∀ (e : GraphBlank G Φ₁) (c : Fin N), c ∈ M e.1 → IsColorMissingAtEnds G Φ₁ e.1 c :=
    fun e c hc => ((hM e.1 e.2).2.2 c hc).1
  let w := menuDist G Φ₁ M hq_pos hM_card
  let d_bl : ℕ := Nat.floor (r₀ * (D : ℝ))
  have hr₀_pos : 0 < r₀ := by rw [hr₀]; positivity
  have hd_bl_bound : ∀ v : Fin n, graphBlankDeg G Φ₁ v ≤ d_bl := fun v => Nat.le_floor (hBlankDeg v)
  have hd_bl_real : (d_bl : ℝ) ≤ r₀ * (D : ℝ) := Nat.floor_le (by positivity)
  let Idx :=
    {S // S ∈ poolInc G Φ₁} ⊕ {S // S ∈ poolSq G Φ₁} ⊕ {A // A ∈ poolAdj2 G Φ₁} ⊕
    {A // A ∈ poolDisj2 G Φ₁ M} ⊕ {A // A ∈ poolMulti G Φ₁ M}
  let supp : Idx → Finset (GraphBlank G Φ₁)
    | Sum.inl S => S.1
    | Sum.inr (Sum.inl S) => S.1
    | Sum.inr (Sum.inr (Sum.inl A)) => A.1.image Prod.fst
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl A))) => A.1.image Prod.fst
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr A))) => A.1.image Prod.fst
  let B : Idx → Set (∀ e : GraphBlank G Φ₁, MenuChoice G Φ₁ M e)
    | Sum.inl S => {z | ∀ e₁ ∈ S.1, ∀ e₂ ∈ S.1, (z e₁).1 = (z e₂).1}
    | Sum.inr (Sum.inl S) => {z | ∀ e₁ ∈ S.1, ∀ e₂ ∈ S.1, (z e₁).1 = (z e₂).1}
    | Sum.inr (Sum.inr (Sum.inl A)) => {z | ∀ p ∈ A.1, (z p.1).1 = p.2}
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl A))) => {z | ∀ p ∈ A.1, (z p.1).1 = p.2}
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr A))) => {z | ∀ p ∈ A.1, (z p.1).1 = p.2}
  have hdep : ∀ b : Idx, EventDependsOn (B b) (supp b) := by
    intro b z₁ z₂ hagree
    rcases b with S | S | A | A | A
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      refine forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => ?_
      rw [hagree e₁ he₁, hagree e₂ he₂]
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      refine forall₂_congr fun e₁ he₁ => forall₂_congr fun e₂ he₂ => ?_
      rw [hagree e₁ he₁, hagree e₂ he₂]
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      refine forall₂_congr fun p hp => ?_
      rw [hagree p.1 (Finset.mem_image.2 ⟨p, hp, rfl⟩)]
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      refine forall₂_congr fun p hp => ?_
      rw [hagree p.1 (Finset.mem_image.2 ⟨p, hp, rfl⟩)]
    · simp only [B, supp, Set.mem_ofPred_eq] at hagree ⊢
      refine forall₂_congr fun p hp => ?_
      rw [hagree p.1 (Finset.mem_image.2 ⟨p, hp, rfl⟩)]
  have hsupp_ne : ∀ b : Idx, (supp b).Nonempty := by
    intro b
    rcases b with ⟨S, hS⟩ | ⟨S, hS⟩ | ⟨A, hA⟩ | ⟨A, hA⟩ | ⟨A, hA⟩
    · have h2 : S.card = 2 := (Finset.mem_filter.1 hS).2.1
      exact Finset.card_pos.1 (by dsimp [supp]; omega)
    · have h2 : S.card = 2 := (Finset.mem_filter.1 hS).2.1
      exact Finset.card_pos.1 (by dsimp [supp]; omega)
    · have h2 : (A.image Prod.fst).card = 2 := (Finset.mem_filter.1 hA).2.2.1
      exact Finset.card_pos.1 (by dsimp [supp]; omega)
    · have h2 : (A.image Prod.fst).card = 2 := (Finset.mem_filter.1 hA).2.2.1
      exact Finset.card_pos.1 (by dsimp [supp]; omega)
    · have h1 : 3 ≤ A.card := (Finset.mem_filter.1 hA).2.1
      have h2 : (A.image Prod.fst).card = A.card := (Finset.mem_filter.1 hA).2.2.1
      exact Finset.card_pos.1 (by dsimp [supp]; omega)
  have hcharge : ∀ e₀ : GraphBlank G Φ₁,
      ∑ b ∈ Finset.univ.filter (fun b : Idx => e₀ ∈ supp b),
        (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) ≤ 1 := by
    intro e₀
    have hsplit :
        ∑ b ∈ Finset.univ.filter (fun b : Idx => e₀ ∈ supp b),
          (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) =
          (∑ S ∈ (poolInc G Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1}) +
          (∑ S ∈ (poolSq G Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1}) +
          (∑ A ∈ (poolAdj2 G Φ₁).filter (fun A => e₀ ∈ A.image Prod.fst), (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}) +
          (∑ A ∈ (poolDisj2 G Φ₁ M).filter (fun A => e₀ ∈ A.image Prod.fst), (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}) +
          (∑ A ∈ (poolMulti G Φ₁ M).filter (fun A => e₀ ∈ A.image Prod.fst), (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}) := by
      rw [Finset.sum_filter]
      change ∑ b : Idx, (if e₀ ∈ supp b then (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) else 0) = _
      dsimp only [Idx]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [supp, B]
      rw [sum_subtype_ite_eq (poolInc G Φ₁) (fun S => e₀ ∈ S)
          (fun S => (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1}),
        sum_subtype_ite_eq (poolSq G Φ₁) (fun S => e₀ ∈ S)
          (fun S => (2 : ℝ) ^ S.card *
            (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1}),
        sum_subtype_ite_eq (poolAdj2 G Φ₁) (fun A => e₀ ∈ A.image Prod.fst)
          (fun A => (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}),
        sum_subtype_ite_eq (poolDisj2 G Φ₁ M) (fun A => e₀ ∈ A.image Prod.fst)
          (fun A => (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2}),
        sum_subtype_ite_eq (poolMulti G Φ₁ M) (fun A => e₀ ∈ A.image Prod.fst)
          (fun A => (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2})]
      ring
    rw [hsplit]
    have hC1 :
        ∑ S ∈ (poolInc G Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
          (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1} ≤
          8 * r₀ / σ := by
      have hterm : ∀ S ∈ (poolInc G Φ₁).filter (fun S => e₀ ∈ S),
          (2 : ℝ) ^ S.card * (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1} ≤
            4 * (q : ℝ)⁻¹ := by
        intro S hS
        rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2 with ⟨hcard2, e₁, e₂, hne, rfl, _⟩
        rw [hcard2]
        have hsub_ev :
            {z : ∀ b, MenuChoice G Φ₁ M b | ∀ a ∈ ({e₁, e₂} : Finset _), ∀ b ∈ ({e₁, e₂} : Finset _),
              (z a).1 = (z b).1} ⊆ {z | (z e₁).1 = (z e₂).1} :=
          fun z hz => hz e₁ (by simp) e₂ (by simp)
        have hp := (FinDist.probOf_mono _ hsub_ev).trans (probOf_pair_eq_le G Φ₁ M hq_pos hM_card hne)
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h22]; linarith
      calc
        _ ≤ (((poolInc G Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ) * (4 * (q : ℝ)⁻¹) := by
              simpa using Finset.sum_le_sum hterm
        _ ≤ (2 * (d_bl : ℝ)) * (4 * (q : ℝ)⁻¹) := by
              have hc : (((poolInc G Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ) ≤ 2 * (d_bl : ℝ) := by
                exact_mod_cast card_poolInc_at_le G Φ₁ hd_bl_bound e₀
              exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ (2 * (r₀ * (D : ℝ))) * (4 * (σ * (D : ℝ))⁻¹) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
                (inv_anti₀ hσD_pos hσD_le_q) (by norm_num)) (by positivity) (by positivity)
        _ = 8 * r₀ / σ := by field_simp [hσ0.ne', hD_pos.ne']; ring
    have hC2 :
        ∑ S ∈ (poolSq G Φ₁).filter (fun S => e₀ ∈ S), (2 : ℝ) ^ S.card *
          (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1} ≤
          1 / 16 := by
      have hterm : ∀ S ∈ (poolSq G Φ₁).filter (fun S => e₀ ∈ S),
          (2 : ℝ) ^ S.card * (prodDist w).probOf {z | ∀ e₁ ∈ S, ∀ e₂ ∈ S, (z e₁).1 = (z e₂).1} ≤
            4 * (q : ℝ)⁻¹ := by
        intro S hS
        rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2 with
          ⟨hcard2, e₁, e₂, _, _, _, _, _, _, _, _, _, hne, rfl, _⟩
        rw [hcard2]
        have hsub_ev :
            {z : ∀ b, MenuChoice G Φ₁ M b | ∀ a ∈ ({e₁, e₂} : Finset _), ∀ b ∈ ({e₁, e₂} : Finset _),
              (z a).1 = (z b).1} ⊆ {z | (z e₁).1 = (z e₂).1} :=
          fun z hz => hz e₁ (by simp) e₂ (by simp)
        have hp := (FinDist.probOf_mono _ hsub_ev).trans (probOf_pair_eq_le G Φ₁ M hq_pos hM_card hne)
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h22]; linarith
      calc
        _ ≤ (((poolSq G Φ₁).filter (fun S => e₀ ∈ S)).card : ℝ) * (4 * (q : ℝ)⁻¹) := by
              simpa using Finset.sum_le_sum hterm
        _ ≤ ((graphMixedSquareColors G Φ₁ e₀.1).card : ℝ) * (4 * (q : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_poolSq_at_le G Φ₁ hΦprop e₀)) (by positivity)
        _ ≤ (σ * (D : ℝ) / 64) * (4 * (σ * (D : ℝ))⁻¹) :=
              mul_le_mul (hMixedSq e₀.1 e₀.2)
                (mul_le_mul_of_nonneg_left (inv_anti₀ hσD_pos hσD_le_q) (by norm_num))
                (by positivity) (by positivity)
        _ = 1 / 16 := by field_simp [hσ0.ne', hD_pos.ne']; norm_num
    have hC3a :
        ∑ A ∈ (poolAdj2 G Φ₁).filter (fun A => e₀ ∈ A.image Prod.fst),
          (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
          16 * r₀ * C_X / σ ^ 2 := by
      have hterm : ∀ A ∈ (poolAdj2 G Φ₁).filter (fun A => e₀ ∈ A.image Prod.fst),
          (2 : ℝ) ^ (A.image Prod.fst).card * (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
            4 * ((q : ℝ)⁻¹) ^ 2 := by
        intro A hA
        have hA' := (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).2
        have hp := probOf_prescribed_le G Φ₁ M hq_pos hM_card A (hA'.2.1.trans hA'.1.symm)
        rw [hA'.2.1] at hp ⊢
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h22]; linarith
      calc
        _ ≤ (((poolAdj2 G Φ₁).filter (fun A => e₀ ∈ A.image Prod.fst)).card : ℝ) * (4 * ((q : ℝ)⁻¹) ^ 2) := by
              simpa using Finset.sum_le_sum hterm
        _ ≤ (4 * (d_bl : ℝ) * (C_X * (D : ℝ))) * (4 * ((q : ℝ)⁻¹) ^ 2) :=
              mul_le_mul_of_nonneg_right (card_poolAdj2_at_le G Φ₁ hCX hd_bl_bound hAdj2 e₀) (by positivity)
        _ ≤ (4 * (r₀ * (D : ℝ)) * (C_X * (D : ℝ))) * (4 * ((σ * (D : ℝ))⁻¹) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_bl_real (by norm_num)) (by positivity))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hσD_pos hσD_le_q) 2) (by norm_num))
                (by positivity) (by positivity)
        _ = 16 * r₀ * C_X / σ ^ 2 := by field_simp [hσ0.ne', hD_pos.ne']; ring
    have hC3b :
        ∑ A ∈ (poolDisj2 G Φ₁ M).filter (fun A => e₀ ∈ A.image Prod.fst),
          (2 : ℝ) ^ (A.image Prod.fst).card *
            (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
          1 / 32 := by
      have hterm : ∀ A ∈ (poolDisj2 G Φ₁ M).filter (fun A => e₀ ∈ A.image Prod.fst),
          (2 : ℝ) ^ (A.image Prod.fst).card * (prodDist w).probOf {z | ∀ p ∈ A, (z p.1).1 = p.2} ≤
            4 * ((q : ℝ)⁻¹) ^ 2 := by
        intro A hA
        have hA' := (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).2
        have hp := probOf_prescribed_le G Φ₁ M hq_pos hM_card A (hA'.2.1.trans hA'.1.symm)
        rw [hA'.2.1] at hp ⊢
        have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h22]; linarith
      calc
        _ ≤ (((poolDisj2 G Φ₁ M).filter (fun A => e₀ ∈ A.image Prod.fst)).card : ℝ) * (4 * ((q : ℝ)⁻¹) ^ 2) := by
              simpa using Finset.sum_le_sum hterm
        _ ≤ ((graphDisjointTwoBlankPairs G Φ₁ e₀.1).card : ℝ) * (4 * ((q : ℝ)⁻¹) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.2 (card_poolDisj2_at_le G Φ₁ M hΦprop hM_miss hd_bl_bound e₀)) (by positivity)
        _ ≤ (2 * b₀ * (D : ℝ) ^ 2) * (4 * ((σ * (D : ℝ))⁻¹) ^ 2) :=
              mul_le_mul (hDisj2 e₀.1 e₀.2)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hσD_pos hσD_le_q) 2) (by norm_num))
                (by positivity) (by rw [hb₀]; positivity)
        _ = 1 / 32 := by rw [hb₀]; field_simp [hσ0.ne', hD_pos.ne']; norm_num
    have hC4 := charge_multi_le G Φ₁ M hD hq_pos hσ0 hσ1 hCX hr₀ hσD_le_q hd_bl_real hdeg
      hΦprop hM_card hM_miss hd_bl_bound e₀
    have h1_num : 8 * r₀ / σ ≤ 8 / 100000 := by
      rw [hr₀]
      have hden : (0 : ℝ) < 1 + C_X := by linarith
      have h1 : σ / (1 + C_X) ≤ 1 := by rw [div_le_one hden]; linarith
      have hsimp : 8 * (σ ^ 2 / (100000 * (1 + C_X))) / σ = (8 / 100000) * (σ / (1 + C_X)) := by
        field_simp [hσ0.ne', hden.ne']
      rw [hsimp]; nlinarith
    have h3a_num : 16 * r₀ * C_X / σ ^ 2 ≤ 16 / 100000 := by
      rw [hr₀]
      have hden : (0 : ℝ) < 1 + C_X := by linarith
      have h1 : C_X / (1 + C_X) ≤ 1 := by rw [div_le_one hden]; linarith
      have hsimp : 16 * (σ ^ 2 / (100000 * (1 + C_X))) * C_X / σ ^ 2 =
          (16 / 100000) * (C_X / (1 + C_X)) := by
        field_simp [hσ0.ne', hden.ne']
      rw [hsimp]; nlinarith
    linarith
  obtain ⟨_, _, z, hz_avoid⟩ := variable_lll_completion w B supp hdep hsupp_ne hcharge
  exact acyclic_of_avoid_pools G L hΦL hΦprop (fun e he => ⟨(hM e he).1, (hM e he).2.2⟩) hNoOld z
    (fun S hS => hz_avoid (Sum.inl ⟨S, hS⟩))
    (fun S hS => hz_avoid (Sum.inr (Sum.inl ⟨S, hS⟩)))
    (fun A hA => hz_avoid (Sum.inr (Sum.inr (Sum.inl ⟨A, hA⟩))))
    (fun A hA => hz_avoid (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨A, hA⟩)))))
    (fun A hA => hz_avoid (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨A, hA⟩)))))

/-- **Theorem 2 (`thm:list`)** (`Fin`-indexed version). -/
theorem theorem2_list (erasure : ErasurePkg) : Theorem2ListAcyclicFinStmt := by
  intro E hE
  obtain ⟨α, σ, C_X, r₀, b₀, _, D₀, _, hσ0, hσ1, hCX, hr₀, hb₀, _, hD₀, hmain⟩ :=
    erasure.graphList E hE
  refine ⟨D₀, fun D hD n N G _ L hdeg hL => ?_⟩
  obtain ⟨hceil_le, hgraph⟩ := hmain D hD
  have hL' : ∀ e : G.edgeSet, Nat.ceil (α * (D : ℝ)) ≤ (L e).card :=
    fun e => hceil_le.trans (hL e)
  obtain ⟨Φ₁, M, hΦL, hΦprop, hM, hNoOld, _, hBlankDeg, hMixedSq, hAdj2, hDisj2⟩ :=
    hgraph n N G L hdeg hL'
  exact complete_list_coloring_of_erasure G (hD₀.trans hD) hσ0 hσ1 hCX hr₀ hb₀ L hdeg Φ₁ M
    hΦL hΦprop hM hNoOld hBlankDeg hMixedSq hAdj2 hDisj2

/-- **Corollary 1.1 (`cor:cutoff`)**: Fixed cutoff, logarithmic cutoff, and girth threshold. -/
theorem corollary1_cutoff_girth (erasure : ErasurePkg) :
    Corollary1CutoffGirthStmt.{u, v} := by
  have hT2 : Theorem2ListAcyclicStmt.{u, v} := lift_theorem2_list.{u, v} (theorem2_list erasure)
  constructor
  · intro E M_cut hE
    obtain ⟨D₀, hD₀⟩ := hT2 E hE
    refine ⟨D₀, fun D hD {V} _ G _ {Col} _ L hdeg hL => ?_⟩
    obtain ⟨c, hcL, hc_prop, hc_ac⟩ := hD₀ D hD G L hdeg hL
    exact ⟨⟨c, hcL, hc_prop, fun p hp _ c₁ c₂ => hc_ac p hp c₁ c₂⟩,
      ⟨c, hcL, hc_prop, fun p hp _ c₁ c₂ => hc_ac p hp c₁ c₂⟩⟩
  · intro E hE
    obtain ⟨_, _, _, _, _, g_E, _, _, _, _, _, _, _, hgE, _, _⟩ := erasure.graphList E hE
    obtain ⟨D₀, hD₀⟩ := hT2 E hE
    exact ⟨g_E, hgE, D₀, fun D hD {V} _ G _ {Col} _ L hdeg _ hL => hD₀ D hD G L hdeg hL⟩

end ListCompletionMain

end CFJM.ColoringApps
