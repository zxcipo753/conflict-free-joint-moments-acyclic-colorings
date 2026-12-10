import CFJM.DesignsAndBarriers.PropStar

/-! # Pruning the binary incidence graph of a star -/
namespace CFJM.DesignsAndBarriers
open scoped Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

/-- Every equal-label pair of distinct spokes is represented by a separate binary factor. -/
def StarBinaryFactors {D Q : ℕ} (confs : Finset (Finset (Fin D × Fin Q))) : Prop :=
  ∀ (i j : Fin D) (c : Fin Q), i ≠ j → {(i,c), (j,c)} ∈ confs

/-- A triangle of distinct sampled assignments in the binary conflict graph becomes
a simple cycle of length six after subdivision. -/
private theorem triangle_on_short_cycle {Res A : Type} [Fintype Res] [DecidableEq Res]
    [Fintype A] [DecidableEq A] (H : MatchingHostSpec Res A) (confs : Finset (Finset A))
    (S : Finset A) {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (fab : {a,b} ∈ confs) (fbc : {b,c} ∈ confs) (fca : {c,a} ∈ confs) {T : ℕ} (hT : 6 ≤ T) :
    OnShortIncCycle H confs S T a := by
  let G := incGraph H confs S
  let factor (x y : A) : IncNode Res A := .inr (.inr {x,y})
  have first {x y : A} (hx : x ∈ S) (hy : y ∈ S) (hxy : {x,y} ∈ confs) :
      G.Adj (.inl x) (factor x y) := by
    change x ∈ S ∧ {x,y} ∈ confs ∧ {x,y} ⊆ S ∧ x ∈ ({x,y} : Finset A)
    exact ⟨hx,hxy,Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),by simp⟩
  have second {x y : A} (hx : x ∈ S) (hy : y ∈ S) (hxy : {x,y} ∈ confs) :
      G.Adj (factor x y) (.inl y) := by
    change y ∈ S ∧ {x,y} ∈ confs ∧ {x,y} ⊆ S ∧ y ∈ ({x,y} : Finset A)
    exact ⟨hy,hxy,Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),by simp⟩
  let walk : G.Walk (.inl a) (.inl a) := .cons (first ha hb fab) (.cons (second ha hb fab)
    (.cons (first hb hc fbc) (.cons (second hb hc fbc) (.cons (first hc ha fca) (.cons (second hc ha fca) .nil)))))
  have neq {x y z : A} (hx : x ≠ y) (hz : x ≠ z) : ({x,y} : Finset A) ≠ {y,z} := by
    intro he
    have h : x ∈ ({y,z} : Finset A) := he ▸ Finset.mem_insert_self _ _
    simp [hx,hz] at h
  refine ⟨ha,walk,SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by change 3 ≤ 6; decide⟩,?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp [walk, factor,hab.symm,hbc,hca,neq hab hca.symm,
      (neq hca hbc.symm).symm,neq hbc hab.symm]
  · exact hT

theorem pruned_star_implies_binomial {Res : Type} [Fintype Res] [DecidableEq Res]
    {D Q T : ℕ} (hT : 6 ≤ T) (H : MatchingHostSpec Res (Fin D × Fin Q))
    (confs : Finset (Finset (Fin D × Fin Q))) (hf : StarBinaryFactors confs)
    (s : Fin D × Fin Q → Bool) (e₀ : Fin D) (c : Fin Q)
    (hs : (e₀,c) ∈ stage1Prune H confs T (sampleFinset s)) :
    starBinarySurvives D Q s e₀ c := by
  classical
  obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
  refine ⟨(Finset.mem_filter.mp hs).2,?_⟩
  by_contra! h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h
  obtain ⟨hi0, hi'⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hj0, hj'⟩ := (Finset.mem_filter.mp hj).2
  apply hn
  exact triangle_on_short_cycle H confs (sampleFinset s)
    (a := (e₀,c)) (b := (i,c)) (c := (j,c)) (by simp [hi0.symm]) (by simp [hij]) (by simp [hj0])
    hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    (hf _ _ _ hi0.symm) (hf _ _ _ hij) (hf _ _ _ hj0) hT

/-- Proposition 7 for the actual stage-one survivor event in any host containing the
binary factors, with both the explicit binomial bound and its vanishing limit. -/
theorem pruned_star_tail (α ν : ℝ) (hα : 1 < α) (hν : 0 < ν) (hν' : ν < 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ D₀ : ℕ, ∀ D ≥ D₀,
    let Q := Nat.ceil (α * (D : ℝ))
    let d := Nat.floor ((D : ℝ)^ν)
    let p := (d : ℝ) / (Q : ℝ)
    ∀ (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (e₀ : Fin D)
      {Res : Type} [Fintype Res] [DecidableEq Res] (H : MatchingHostSpec Res (Fin D × Fin Q))
      (confs : Finset (Finset (Fin D × Fin Q))), StarBinaryFactors confs → ∀ T ≥ 6,
      let μ := constBernoulliProd (ι := Fin D × Fin Q) p hp₀ hp₁
      let prob := μ.probOf {s | ∃ c : Fin Q, (e₀,c) ∈ stage1Prune H confs T (sampleFinset s)}
      prob ≤ (Q:ℝ)*p*((1-p)^(D-1) + ((D-1:ℕ):ℝ)*p*(1-p)^(D-2)) ∧ prob ≤ ε := by
  obtain ⟨D₀,h₀⟩ := prop7_star α ν hα hν hν' ε hε
  refine ⟨D₀, ?_⟩
  intro D hD Q d p hp₀ hp₁ e₀ Res _ _ H confs hf T hT
  obtain ⟨hbound,hsmall⟩ := h₀ D hD hp₀ hp₁ e₀
  have sub := (constBernoulliProd _ hp₀ hp₁).probOf_mono
    (fun s (hs : ∃ c, (e₀,c) ∈ stage1Prune H confs T (sampleFinset s)) => by
      obtain ⟨c,hc⟩ := hs
      exact ⟨c,pruned_star_implies_binomial hT H confs hf s e₀ c hc⟩ :
      {s | ∃ c, (e₀,c) ∈ stage1Prune H confs T (sampleFinset s)} ⊆
      {s | ∃ c, starBinarySurvives D _ s e₀ c})
  exact ⟨sub.trans hbound,sub.trans hsmall⟩

end CFJM.DesignsAndBarriers
