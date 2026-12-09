import CFJM.Erasure.HyperSquares

/-!
# Hypergraph Erasure Regimes (`partialList` and `bergeCommon`)

Assembles the two hypergraph regimes of `CFJM.Contracts.ErasurePkg` from Theorem 1 (`m3`),
`HyperHost`, `HyperErasure`, `HyperMoments`, and `HyperSquares` via symmetric LLL
(`prodDist_symmetric_lll_four_add_one`):
1. `erasure_partialList`: Theorem 5(b) exact list threshold `Q = (r - 1) D` (Section 7.3).
2. `erasure_bergeCommon`: bounded-codegree `r`-uniform hypergraphs with common palette
   `Q = ⌈((r - 1) + E₀ / 4) D⌉`, blank degree `≤ δ D`, and mixed-square opposites `≤ K_sq δ D`
   (Section 7.2).
-/

namespace CFJM.Erasure

open scoped BigOperators Classical
open Filter CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

section HyperLocalityAndTrajectory

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
  (L' : Fin m → Finset (Fin N))

/-- Assignment support ball: all hypergraph assignments whose hyperedge lies in
`hyperEdgeBall H v rad`. -/
def hyperAssignBall (v : Fin n) (rad : ℕ) : Finset (HyperAssign L') :=
  Finset.univ.filter fun x => x.1.1 ∈ hyperEdgeBall H v rad

lemma hyperAssignBall_mono (v : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hyperAssignBall H L' v r₁ ⊆ hyperAssignBall H L' v r₂ := by
  intro x hx
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    hyperEdgeBall_mono H v h (Finset.mem_filter.1 hx).2⟩

/-- If tapes agree on `hyperAssignBall H L' v (rad + (2 * g + 2) * rLoc)`, then the resulting
hypergraph colorings agree on every hyperedge in `hyperEdgeBall H v rad`. -/
lemma hyperColoringOf_eq_on_ball_of_agree
    {Tape : HyperAssign L' → Type} {g rLoc rad : ℕ}
    (M : (∀ x, Tape x) → Finset (HyperAssign L'))
    (hdep : ∀ x : HyperAssign L',
      EventDependsOn {ω | x ∈ M ω} ((hyperColorHost H L' g).assignBall x rLoc))
    {v : Fin n} {ω₁ ω₂ : ∀ x, Tape x}
    (hagree : ∀ y ∈ hyperAssignBall H L' v (rad + (2 * g + 2) * rLoc), ω₁ y = ω₂ y)
    {e : Fin m} (he : e ∈ hyperEdgeBall H v rad) :
    hyperColoringOf L' (M ω₁) e = hyperColoringOf L' (M ω₂) e := by
  have hfilt : (M ω₁).filter (fun x => x.1.1 = e) = (M ω₂).filter (fun x => x.1.1 = e) := by
    ext x
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hxM, hxe⟩ <;> refine ⟨?_, hxe⟩
    · exact (hdep x ω₁ ω₂ (fun y hy => hagree y (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hyperColorHost_assignBall_sub_edgeBall H L' (hxe.symm ▸ he) hy⟩))).1 hxM
    · exact (hdep x ω₁ ω₂ (fun y hy => hagree y (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hyperColorHost_assignBall_sub_edgeBall H L' (hxe.symm ▸ he) hy⟩))).2 hxM
  have hp : (fun x : HyperAssign L' => x ∈ M ω₁ ∧ x.1.1 = e) =
      (fun x => x ∈ M ω₂ ∧ x.1.1 = e) := by
    funext x
    apply propext
    simpa only [Finset.mem_filter] using (Finset.ext_iff.1 hfilt x)
  have hex := congrArg (fun P : HyperAssign L' → Prop => ∃ x, P x) hp
  have choose_eq {P Q : HyperAssign L' → Prop} (h : P = Q)
      (h₁ : ∃ x, P x) (h₂ : ∃ x, Q x) : h₁.choose = h₂.choose := by
    subst Q
    rfl
  unfold hyperColoringOf
  by_cases h₁ : ∃ x ∈ M ω₁, x.1.1 = e
  · have h₂ : ∃ x ∈ M ω₂, x.1.1 = e := hex.mp h₁
    simp only [h₁, h₂, ↓reduceDIte]
    exact congrArg (fun x : HyperAssign L' => some x.1.2) (choose_eq hp h₁ h₂)
  · have h₂ : ¬ ∃ x ∈ M ω₂, x.1.1 = e := fun h => h₁ (hex.mpr h)
    simp only [h₁, h₂, ↓reduceDIte]

/-- Any event determined by `hyperColoringOf L' (M ω)` on `hyperEdgeBall H v rad` depends only
on the tape coordinates in `hyperAssignBall H L' v (rad + (2 * g + 2) * rLoc)`. -/
lemma hyper_eventDependsOn_of_ball
    {Tape : HyperAssign L' → Type} {g rLoc rad : ℕ}
    (M : (∀ x, Tape x) → Finset (HyperAssign L'))
    (hdep : ∀ x : HyperAssign L',
      EventDependsOn {ω | x ∈ M ω} ((hyperColorHost H L' g).assignBall x rLoc))
    {v : Fin n} (P : (Fin m → Option (Fin N)) → Prop)
    (hP : ∀ Φ₁ Φ₂ : Fin m → Option (Fin N),
      (∀ e ∈ hyperEdgeBall H v rad, Φ₁ e = Φ₂ e) → (P Φ₁ ↔ P Φ₂)) :
    EventDependsOn {ω | P (hyperColoringOf L' (M ω))}
      (hyperAssignBall H L' v (rad + (2 * g + 2) * rLoc)) := by
  intro ω₁ ω₂ hagree
  exact hP _ _ fun e he => hyperColoringOf_eq_on_ball_of_agree H L' M hdep hagree he

/-- Dependency-graph degree bound for vertex-indexed `hyperAssignBall H L' · R_ball` supports. -/
lemma hyperAssignBall_depDeg_le {D : ℕ} (hdeg : H.MaxDegLe D) (R_ball : ℕ) (v : Fin n) :
    (Finset.univ.filter fun u : Fin n =>
      u ≠ v ∧ ¬ Disjoint (hyperAssignBall H L' v R_ball) (hyperAssignBall H L' u R_ball)).card ≤
      ((r - 1) * D + 1) ^ (2 * R_ball + 1) := by
  have hsub : (Finset.univ.filter fun u : Fin n =>
      u ≠ v ∧ ¬ Disjoint (hyperAssignBall H L' v R_ball) (hyperAssignBall H L' u R_ball)) ⊆
      hyperVertexBall H v (2 * R_ball + 1) := by
    intro u hu
    rcases (Finset.mem_filter.1 hu).2 with ⟨_, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxv, hxu⟩
    have hndE : ¬ Disjoint (hyperEdgeBall H v R_ball) (hyperEdgeBall H u R_ball) :=
      Finset.not_disjoint_iff.2 ⟨x.1.1, (Finset.mem_filter.1 hxv).2, (Finset.mem_filter.1 hxu).2⟩
    have hmem := hyperVertexBall_of_inter_hyperEdgeBall H hndE
    rwa [show R_ball + R_ball + 1 = 2 * R_ball + 1 by omega] at hmem
  exact (Finset.card_le_card hsub).trans (card_hyperVertexBall_le H hdeg v (2 * R_ball + 1))

/-- Initial blank degree at `v` equals `|U ∩ vac(M)|` where `U = (edgesAt H v).image Sum.inl`,
so Theorem 1(a2) trajectory concentration at `i = R` directly controls initial blanks at `v`. -/
lemma hyper_init_blankDeg_tail_le
    {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {D Q g R : ℕ} {ξ ζ ω₀ κ_tr : ℝ}
    (hR : 1 ≤ R) (hQpos : 1 ≤ Q)
    (hdeg : H.MaxDegLe D) (hLcard : ∀ e : Fin m, (L' e).card = Q)
    (M : ℕ → Ω → Finset (HyperAssign L'))
    (htraj : ∀ U : Finset (HyperRes n m N), U.card ≤ D →
      μ.probOf {ω | ∃ i ≤ R,
        (ζ + ω₀) * (D : ℝ) <
          |((U \ (hyperColorHost H L' g).vac (M i ω)).card : ℝ) -
            ((i : ℝ) * (1 - ξ) / (R : ℝ)) *
              ∑ u ∈ U, ((hyperColorHost H L' g).resDeg u : ℝ) / (Q : ℝ)|} ≤
        Real.exp (- (D : ℝ) ^ κ_tr))
    (hξ0 : 0 ≤ ξ)
    (v : Fin n) :
    μ.probOf {ω | (ξ + ζ + ω₀) * (D : ℝ) <
      (hyperBlankDeg H (hyperColoringOf L' (M R ω)) v : ℝ)} ≤
      Real.exp (- (D : ℝ) ^ κ_tr) := by
  let U : Finset (HyperRes n m N) := (edgesAt H v).image Sum.inl
  have hUcard : U.card = (edgesAt H v).card := Finset.card_image_of_injective _ Sum.inl_injective
  have hU_le_D : U.card ≤ D := hUcard.symm ▸ hdeg v
  have hQne : (Q : ℝ) ≠ 0 := (Nat.cast_pos.2 hQpos).ne'
  have hsumU : ∑ u ∈ U, ((hyperColorHost H L' g).resDeg u : ℝ) / (Q : ℝ) = (U.card : ℝ) := by
    have h1 : ∀ u ∈ U, ((hyperColorHost H L' g).resDeg u : ℝ) / (Q : ℝ) = 1 := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨e, _, rfl⟩
      rw [hyperColorHost_target_deg H L' g e, hLcard e, div_self hQne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.2 hR).ne'
  have hτR : (R : ℝ) * (1 - ξ) / (R : ℝ) = 1 - ξ := by field_simp [hRne]
  have hsub : {ω | (ξ + ζ + ω₀) * (D : ℝ) <
      (hyperBlankDeg H (hyperColoringOf L' (M R ω)) v : ℝ)} ⊆
      {ω | ∃ i ≤ R, (ζ + ω₀) * (D : ℝ) <
        |((U \ (hyperColorHost H L' g).vac (M i ω)).card : ℝ) -
          ((i : ℝ) * (1 - ξ) / (R : ℝ)) *
            ∑ u ∈ U, ((hyperColorHost H L' g).resDeg u : ℝ) / (Q : ℝ)|} := by
    intro ω hω
    change (ξ + ζ + ω₀) * (D : ℝ) < (hyperBlankDeg H (hyperColoringOf L' (M R ω)) v : ℝ) at hω
    refine ⟨R, le_rfl, ?_⟩
    rw [hτR, hsumU]
    have hblank_eq : hyperBlankDeg H (hyperColoringOf L' (M R ω)) v =
        (U ∩ (hyperColorHost H L' g).vac (M R ω)).card := by
      have himg : (Finset.univ.filter fun e : Fin m =>
          v ∈ H.verts e ∧ hyperColoringOf L' (M R ω) e = none).image Sum.inl =
          U ∩ (hyperColorHost H L' g).vac (M R ω) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, U, edgesAt]
        constructor
        · rintro ⟨e, ⟨hve, hnone⟩, rfl⟩
          exact ⟨⟨e, hve, rfl⟩, (hyperColoringOf_eq_none_iff H L').1 hnone⟩
        · rintro ⟨⟨e, hve, rfl⟩, hvac⟩
          exact ⟨e, ⟨hve, (hyperColoringOf_eq_none_iff H L').2 hvac⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Sum.inl_injective]; rfl
    have hpart : (U \ (hyperColorHost H L' g).vac (M R ω)).card +
        (U ∩ (hyperColorHost H L' g).vac (M R ω)).card = U.card :=
      Finset.card_sdiff_add_card_inter U _
    have hcast : ((U \ (hyperColorHost H L' g).vac (M R ω)).card : ℝ) +
        (hyperBlankDeg H (hyperColoringOf L' (M R ω)) v : ℝ) = (U.card : ℝ) := by
      rw [hblank_eq]; exact_mod_cast hpart
    have hUle : (U.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hU_le_D
    have hξU : ξ * (U.card : ℝ) ≤ ξ * (D : ℝ) := mul_le_mul_of_nonneg_left hUle hξ0
    have hneg : (ζ + ω₀) * (D : ℝ) <
        ((1 - ξ) * (U.card : ℝ) - ((U \ (hyperColorHost H L' g).vac (M R ω)).card : ℝ)) := by
      linarith only [hω, hcast, hξU]
    exact lt_of_lt_of_le hneg (by
      rw [abs_sub_comm]
      exact le_abs_self _)
  exact (μ.probOf_mono hsub).trans (htraj U hU_le_D)

/-- Union-bound helper for `EventDependsOn` on unions of two events with a shared support. -/
lemma eventDependsOn_union_same {ι : Type*} {α : ι → Type*} {A B : Set (∀ i, α i)}
    {S : Finset ι} (hA : EventDependsOn A S) (hB : EventDependsOn B S) :
    EventDependsOn (A ∪ B) S := by
  intro ω₁ ω₂ h
  exact or_congr (hA ω₁ ω₂ h) (hB ω₁ ω₂ h)

lemma eventDependsOn_biUnion_same {ι κ : Type*} {α : ι → Type*} (s : Finset κ)
    (A : κ → Set (∀ i, α i)) {S : Finset ι}
    (hA : ∀ k ∈ s, EventDependsOn (A k) S) :
    EventDependsOn (⋃ k ∈ s, A k) S := by
  intro ω₁ ω₂ h
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun k => and_congr_right fun hk => hA k hk ω₁ ω₂ h

lemma probOf_union_le {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (A B : Set Ω) :
    μ.probOf (A ∪ B) ≤ μ.probOf A + μ.probOf B :=
  μ.probOf_union_le A B

lemma probOf_biUnion_le {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset κ) (A : κ → Set Ω) :
    μ.probOf (⋃ k ∈ s, A k) ≤ ∑ k ∈ s, μ.probOf (A k) :=
  μ.probOf_biUnion_le s A

end HyperLocalityAndTrajectory

private lemma cycleMomentSize_le (D : ℕ) : kParam D * logCutoff D ≤ MParam D := by
  unfold MParam
  nlinarith only [Nat.zero_le (kParam D * logCutoff D), Nat.zero_le (kParam D)]

private lemma squareMomentSize_le (D : ℕ) :
    kParam D * (logCutoff D + 4) + kParam D ≤ MParam D := by
  unfold MParam
  nlinarith only [Nat.zero_le (kParam D * logCutoff D), Nat.zero_le (kParam D)]

private lemma pathDecay_le {k L : ℕ} {c d a t : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hsize : (k : ℝ) * (L : ℝ) ^ 2 ≤ d)
    (hfirst : a ^ 2 * d ^ 2 * t ^ (L / 2 - 1) ≤ 1 / 2)
    (hsecond : c * d ^ 2 * t ^ (L / 4) ≤ 1 / 2) :
    (a * d) ^ 2 * t ^ (L / 2 - 1) +
      c * ((k * (L / 2) : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) * d * t ^ (L / 2 / 2) ≤ 1 := by
  have hhalf : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L 2
  have hprod : ((k * (L / 2) : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ d := by
    refine le_trans ?_ hsize
    rw [Nat.cast_mul, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hhalf hhalf (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hc)
    (mul_nonneg hd (pow_nonneg ht (L / 4)))
  rw [show L / 2 / 2 = L / 4 by omega, mul_pow]
  linarith only [hfirst, hsecond, hscaled]

/-! ## Regime 4: Exact List Threshold `Q = (r - 1) D` (`Theorem5bPartialListFinStmt`) -/

set_option maxHeartbeats 800000 in
/-- **Regime 4 (`partialList`, Section 7.3)**: Exact list threshold `Q = (r - 1) D` gives a
proper Berge-acyclic partial edge coloring with blank degree `≤ ε D` at every vertex. -/
theorem erasure_partialList (m3 : MetaTheoremPkg) : Theorem5bPartialListFinStmt := by
  intro r m₀ ε hr hm₀ hε
  -- Fixed parameter choices independent of `D`
  let ξ : ℝ := min (ε / 12) (1 / 16)
  have hξ0 : 0 < ξ := lt_min (by linarith) (by norm_num)
  have hξ_lt : ξ < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hξ_le_ε : ξ ≤ ε / 12 := min_le_left _ _
  let ζ : ℝ := ξ / 8
  have hζ0 : 0 < ζ := by dsimp [ζ]; linarith
  have hζ_le : ζ ≤ ξ / 8 := le_rfl
  let ε_j : ℝ := ξ / 4
  have hεj0 : 0 < ε_j := by dsimp only [ε_j]; linarith only [hξ0]
  let ω₀ : ℝ := ε / 12
  have hω0 : 0 < ω₀ := by dsimp [ω₀]; linarith
  let ρ : ℝ := (1 - (3 / 4 : ℝ) * ξ) / ((r - 1 : ℕ) : ℝ)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hρ0 : 0 < ρ := div_pos (by linarith) hr1_pos
  let lam : ℝ := ((r - 1 : ℕ) : ℝ) * ρ
  have hlam_eq : lam = 1 - (3 / 4 : ℝ) * ξ := by
    dsimp [lam, ρ]; field_simp [hr1_pos.ne']
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by linarith
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  -- Choose even girth cutoff `g ≥ 4` so the disjoint cycle-tail constant is `≤ (ε / 6) / 20`
  let C_cyc : ℝ := 10 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 / (1 - lam))
  have hCcyc_pos : 0 < C_cyc := by dsimp [C_cyc]; positivity
  obtain ⟨g, _, hg6, hg6dvd, hg_pow⟩ := exists_mul_six_pow_lt hlam0.le hlam1
    (div_pos (show (0 : ℝ) < ε / 12 by linarith) hCcyc_pos) 4
  have hg4 : 4 ≤ g := by omega
  have hge : Even g := by rcases hg6dvd with ⟨q, rfl⟩; exact ⟨3 * q, by omega⟩
  have hg_cyc : C_cyc * lam ^ (g - 2) ≤ ε / 12 := by
    have h := mul_lt_mul_of_pos_left hg_pow hCcyc_pos
    rw [mul_div_cancel₀ _ hCcyc_pos.ne'] at h
    exact h.le
  -- Invoke Theorem 1 (`m3`) and `hyperColorHost_satisfiesHypotheses`
  obtain ⟨D_host, hDhost1, hHost⟩ := hyperColorHost_satisfiesHypotheses r m₀ g hr hm₀
  obtain ⟨R, rLoc, θ, κ, hR1, hθ0, hκ0,
    D_deg, D_joint, κ_traj, D_traj, _, _, _, _, _,
    hκtraj_pos, _, _, hMeta⟩ := m3.theorem1_meta_type0 (hyperHostParams r m₀ g) ξ ζ hξ0 hξ_lt hζ0 hζ_le
  -- Gather all asymptotic `D` conditions into one `Eventually` filter
  have hEv_M := eventually_MParam_le_floor_rpow hθ0
  have hEv_ratio := eventually_kL_poly_le
    (show 0 ≤ (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one 1 2
  have hEv_Z1 := eventually_kL_poly_le
    (show (0 : ℝ) ≤ 40 by norm_num)
    (show (0 : ℝ) < ε / 24 by linarith) zero_lt_one 2 0
  have hEv_Z2 := eventually_kL_poly_le
    (show 0 ≤ 20 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
    (show (0 : ℝ) < ε / 24 by linarith) zero_lt_one 1 3
  have hEv_P0 := eventually_kL_poly_le
    (show (0 : ℝ) ≤ 402 by norm_num)
    (show (0 : ℝ) < ε / 3 by linarith) zero_lt_one 2 0
  have hEv_P1 := eventually_poly_mul_lam_logCutoff_le
    (show 0 ≤ ((r : ℝ) + 1) ^ 2 by positivity) hlam0 hlam1
    (show (0 : ℝ) < 1 / 2 by norm_num) 2 2 1 (by omega)
  have hEv_P2 := eventually_poly_mul_lam_logCutoff_le
    (show 0 ≤ 4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
    hlam0 hlam1 (show (0 : ℝ) < 1 / 2 by norm_num) 2 4 0 (by omega)
  have hEv_P2k := eventually_kL_poly_le
    (show (0 : ℝ) ≤ 1 by norm_num) zero_lt_one zero_lt_one 1 2
  have hEv_traj := eventually_exp_neg_rpow_le_ten_inv_k (hκtraj_pos ω₀ hω0)
  have hEv_lll := eventually_lll_bound
    (show (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ r - 1))
    (show (1 : ℝ) ≤ 3 by norm_num) 0 4 (4 * g * rLoc + 4 * rLoc + 3) (by omega)
  have hEv_gL : ∀ᶠ D : ℕ in atTop, g ≤ logCutoff D := by
    filter_upwards [eventually_log_ge ((g : ℝ) + 1)] with D hlog
    have hsq : (g : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g]
      nlinarith
    exact_mod_cast hsq.trans (logCutoff_ge_sq_log D)
  have hEv_all : ∀ᶠ D : ℕ in atTop,
      max (max 2 D_host) (max D_deg (max (D_joint ε_j) (D_traj ω₀))) ≤ D ∧
      g ≤ logCutoff D ∧
      MParam D ≤ Nat.floor ((D : ℝ) ^ θ) ∧
      (r : ℝ) ^ 2 * (m₀ : ℝ) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 2) ≤ (1 / 2) * (D : ℝ) ^ (1 : ℝ) ∧
      (40 : ℝ) * ((kParam D : ℝ) ^ 2 * (logCutoff D : ℝ) ^ 0) ≤ (ε / 24) * (D : ℝ) ^ (1 : ℝ) ∧
      20 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 3) ≤
        (ε / 24) * (D : ℝ) ^ (1 : ℝ) ∧
      (402 : ℝ) * ((kParam D : ℝ) ^ 2 * (logCutoff D : ℝ) ^ 0) ≤ (ε / 3) * (D : ℝ) ^ (1 : ℝ) ∧
      ((r : ℝ) + 1) ^ 2 * (D : ℝ) ^ 2 * lam ^ (logCutoff D / 2 - 1) ≤ 1 / 2 ∧
      4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
        (D : ℝ) ^ 2 * lam ^ (logCutoff D / 4 - 0) ≤ 1 / 2 ∧
      (1 : ℝ) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 2) ≤ 1 * (D : ℝ) ^ (1 : ℝ) ∧
      Real.exp (- (D : ℝ) ^ (κ_traj ω₀)) ≤ (10 : ℝ)⁻¹ ^ kParam D ∧
      4 * (3 * (D : ℝ) ^ 0 * (10 : ℝ)⁻¹ ^ kParam D) *
        ((((r - 1 : ℕ) : ℝ) * (D : ℝ) + 1) ^ (4 * logCutoff D + (4 * g * rLoc + 4 * rLoc + 3)) + 1) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max (max 2 D_host) (max D_deg (max (D_joint ε_j) (D_traj ω₀)))),
      hEv_gL, hEv_M, hEv_ratio, hEv_Z1, hEv_Z2, hEv_P0, hEv_P1, hEv_P2, hEv_P2k, hEv_traj, hEv_lll]
      with D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [Filter.eventually_atTop] at hEv_all
  obtain ⟨D₀, hD₀⟩ := hEv_all
  refine ⟨D₀, fun D hD n m N H L hdeg hcod hLsz => ?_⟩
  rcases hD₀ D hD with ⟨hDge, hgL, hMcap, hratio_raw, hZ1_raw, hZ2_raw, hP0_raw,
    hP1_raw, hP2_raw, hP2k_raw, hTraj_le, hLLL_num⟩
  have hD2 : 2 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDge
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
  have hD_host : D_host ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDge
  have hD_deg : D_deg ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDge
  have hD_joint : D_joint ε_j ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hDge)
  have hD_traj : D_traj ω₀ ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hDge)
  let Q : ℕ := (r - 1) * D
  have hDQ : D ≤ Q := by
    dsimp [Q]; calc D = 1 * D := (one_mul D).symm
      _ ≤ (r - 1) * D := Nat.mul_le_mul_right D (by omega)
  have hQpos : 1 ≤ Q := hD1.trans hDQ
  have hQle : (Q : ℝ) ≤ ((r : ℝ) + 1) * (D : ℝ) := by
    dsimp [Q]; push_cast
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; linarith
    exact mul_le_mul_of_nonneg_right hr1 hDpos.le
  -- Trim each list `L e` to exact size `Q = (r - 1) * D`
  have htrim : ∀ e : Fin m, ∃ S : Finset (Fin N), S ⊆ L e ∧ S.card = Q :=
    fun e => Finset.exists_subset_card_eq (hLsz e)
  let L' : Fin m → Finset (Fin N) := fun e => (htrim e).choose
  have hL'_sub : ∀ e, L' e ⊆ L e := fun e => (htrim e).choose_spec.1
  have hL'_card : ∀ e, (L' e).card = Q := fun e => (htrim e).choose_spec.2
  have hHyp := hHost D Q hD_host hDQ hQle H L' hdeg hcod hL'_card
  obtain ⟨Tape, instF, dist, M, goodDeg, _, _, hMcf, hMdep, _, _, hJointMeta, hTrajMeta, _, _⟩ :=
    hMeta D Q (hyperColorHost H L' g) hD_deg hHyp
  let _ := instF
  let μ := prodDist dist
  let Φ₀ : (∀ x, Tape x) → Fin m → Option (Fin N) := fun ω => hyperColoringOf L' (M R ω)
  let Lcut : ℕ := logCutoff D
  let k : ℕ := kParam D
  have hL16 : 16 ≤ Lcut := logCutoff_ge_16 hD2
  have hLe : Even Lcut := logCutoff_even
  have hk1 : 1 ≤ k := kParam_pos hD2
  -- Compatibility-free unconditional joint inclusion bound with `pStar = ρ / D`
  have hjoint_F : ∀ F : Finset (HyperAssign L'), F.card ≤ MParam D →
      μ.probOf {ω | F ⊆ M R ω} ≤ (ρ / (D : ℝ)) ^ F.card := by
    intro F hF
    have hpStar_eq : ((1 - ξ) + ε_j) / (Q : ℝ) = ρ / (D : ℝ) := by
      dsimp [Q, ε_j, ρ]; push_cast; field_simp [hr1_pos.ne', hDpos.ne']; ring
    have h := joint_uncond_le_of_meta (hyperColorHost H L' g) μ (M R) (hMcf R · le_rfl)
      (div_nonneg hρ0.le hDpos.le) zero_le_one (le_of_eq hpStar_eq)
      (fun v hv => by
        rcases Finset.mem_image.1 hv with ⟨e, _, rfl⟩
        rw [hyperColorHost_target_deg H L' g e, hL'_card e, mul_div_cancel_right₀ _ (Nat.cast_pos.2 hQpos).ne']
        exact le_min zero_le_one (by dsimp only [ζ, ε_j]; linarith only [hξ0]))
      (fun _ _ => min_le_left _ _)
      (fun F' H' hFm hFH hcard => (hJointMeta ε_j hεj0 hD_joint R le_rfl F' H' hFm hFH hcard).2 rfl)
      (by rw [hpStar_eq]; exact div_nonneg hρ0.le hDpos.le)
      F ∅ (Finset.empty_subset _) (by simpa using hF.trans hMcap)
    simpa using h
  -- Shared scale inequalities
  have hratio : (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * Lcut : ℕ) : ℝ) * (Lcut : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hDpos]
    simpa only [Real.rpow_one, pow_one, pow_two, Nat.cast_mul, mul_assoc] using hratio_raw
  have hratio_half : (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * (Lcut / 2) : ℕ) : ℝ) * ((Lcut / 2 : ℕ) : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    refine le_trans ?_ hratio
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    have h1 : k * (Lcut / 2) ≤ k * Lcut := Nat.mul_le_mul_left k (Nat.div_le_self Lcut 2)
    have h2 : Lcut / 2 ≤ Lcut := Nat.div_le_self Lcut 2
    have hmul := mul_le_mul (by exact_mod_cast h1 : ((k * (Lcut / 2) : ℕ) : ℝ) ≤ ((k * Lcut : ℕ) : ℝ))
      (by exact_mod_cast h2 : ((Lcut / 2 : ℕ) : ℝ) ≤ (Lcut : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul
      (show 0 ≤ (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
  -- Bad events per vertex `v : Fin n`
  let R_ball : ℕ := 2 * Lcut + 1 + (2 * g + 2) * rLoc
  let supp : Fin n → Finset (HyperAssign L') := fun v => hyperAssignBall H L' v R_ball
  let B_init : Fin n → Set (∀ x, Tape x) := fun v =>
    {ω | (ξ + ζ + ω₀) * (D : ℝ) < (hyperBlankDeg H (Φ₀ ω) v : ℝ)}
  let B_Z : Fin n → Set (∀ x, Tape x) := fun v =>
    {ω | (ε / 6) * (D : ℝ) < ((hyperZPairs H g Lcut (Φ₀ ω) v).card : ℝ)}
  let B_P : Fin n → Set (∀ x, Tape x) := fun v =>
    {ω | 201 * (k : ℝ) ^ 2 < ((hyperPathPairs H (Lcut / 2) (Φ₀ ω) v).card : ℝ)}
  let Bad : Fin n → Set (∀ x, Tape x) := fun v => B_init v ∪ B_Z v ∪ B_P v
  -- Locality for `Bad v`
  have hBad_dep : ∀ v : Fin n, EventDependsOn (Bad v) (supp v) := by
    intro v
    have hdep_init : EventDependsOn (B_init v) (supp v) :=
      hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
        (fun Φ => (ξ + ζ + ω₀) * (D : ℝ) < (hyperBlankDeg H Φ v : ℝ))
        (fun Φ₁ Φ₂ hagree => by
          have heq : hyperBlankDeg H Φ₁ v = hyperBlankDeg H Φ₂ v := by
            unfold hyperBlankDeg
            congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨hve, hΦ⟩ <;> refine ⟨hve, ?_⟩
            · have he : e ∈ hyperEdgeBall H v (2 * Lcut + 1) :=
                Finset.mem_biUnion.2 ⟨v, self_mem_hyperVertexBall H v _,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩⟩
              rw [← hagree e he]; exact hΦ
            · have he : e ∈ hyperEdgeBall H v (2 * Lcut + 1) :=
                Finset.mem_biUnion.2 ⟨v, self_mem_hyperVertexBall H v _,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩⟩
              rw [hagree e he]; exact hΦ
          rw [heq])
    have hdep_Z : EventDependsOn (B_Z v) (supp v) :=
      hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
        (fun Φ => (ε / 6) * (D : ℝ) < ((hyperZPairs H g Lcut Φ v).card : ℝ))
        (fun Φ₁ Φ₂ hagree => by rw [hyperZPairs_congr H hagree])
    have hdep_P : EventDependsOn (B_P v) (supp v) :=
      hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
        (fun Φ => 201 * (k : ℝ) ^ 2 < ((hyperPathPairs H (Lcut / 2) Φ v).card : ℝ))
        (fun Φ₁ Φ₂ hagree => by
          rw [hyperPathPairs_congr H fun e he =>
            hagree e (hyperEdgeBall_mono H v (by omega) he)])
    exact eventDependsOn_union_same (eventDependsOn_union_same hdep_init hdep_Z) hdep_P
  -- Probability bound `≤ 3 * (10⁻¹)^k` for `Bad v`
  have hBad_prob : ∀ v : Fin n, μ.probOf (Bad v) ≤ 3 * (10 : ℝ)⁻¹ ^ k := by
    intro v
    have h1 : μ.probOf (B_init v) ≤ (10 : ℝ)⁻¹ ^ k :=
      (hyper_init_blankDeg_tail_le H L' μ hR1 hQpos hdeg hL'_card M
        (hTrajMeta ω₀ hω0 hD_traj) hξ0.le v).trans hTraj_le
    have h2 : μ.probOf (B_Z v) ≤ (10 : ℝ)⁻¹ ^ k := by
      refine hyperZPairs_tail_le H L' μ (M R) hD1 hr hm₀ hg4 hgL hk1 hdeg hcod
        (fun e => (hL'_card e).le) hQle hρ0 hlam1 (by positivity) (hMcf R · le_rfl)
        (fun F hF => hjoint_F F (hF.trans (cycleMomentSize_le D)))
        hratio ?_ v
      simp only [Real.rpow_one, pow_zero, mul_one, pow_one] at hZ1_raw hZ2_raw
      dsimp only
      have hcy : 10 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
          lam ^ (g - 2) / (1 - lam) * (D : ℝ)) ≤ (ε / 12) * (D : ℝ) := by
        have hEq : 10 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
            lam ^ (g - 2) / (1 - lam) * (D : ℝ)) = (C_cyc * lam ^ (g - 2)) * (D : ℝ) := by
          dsimp [C_cyc]; ring
        rw [hEq]; exact mul_le_mul_of_nonneg_right hg_cyc hDpos.le
      linarith only [hZ1_raw, hZ2_raw, hcy]
    have h3 : μ.probOf (B_P v) ≤ (10 : ℝ)⁻¹ ^ k := by
      refine hyperPathPairs_tail_le H L' μ (M R) hD1 hr hm₀ (by omega) logCutoff_half_even hk1
        hdeg hcod (fun e => (hL'_card e).le) hQle hρ0 hlam1 (hMcf R · le_rfl)
        (fun F hF => hjoint_F F ((hF.trans (Nat.mul_le_mul_left k (Nat.div_le_self Lcut 2))).trans
          (cycleMomentSize_le D)))
        hratio_half ?_ v
      exact pathDecay_le (by positivity) hDpos.le hlam0.le
        (by simpa only [one_mul, pow_one, Real.rpow_one] using hP2k_raw) hP1_raw hP2_raw
    have hu1 := probOf_union_le μ (B_init v ∪ B_Z v) (B_P v)
    have hu2 := probOf_union_le μ (B_init v) (B_Z v)
    change μ.probOf (B_init v ∪ B_Z v ∪ B_P v) ≤ _
    linarith only [hu1, hu2, h1, h2, h3]
  -- Apply symmetric LLL!
  have hLLL_deg : ∀ v : Fin n, (Finset.univ.filter fun u : Fin n =>
      u ≠ v ∧ ¬ Disjoint (supp v) (supp u)).card ≤ ((r - 1) * D + 1) ^ (2 * R_ball + 1) :=
    fun v => hyperAssignBall_depDeg_le H L' hdeg R_ball v
  have hLLL_ineq : 4 * (3 * (10 : ℝ)⁻¹ ^ k) *
      (((((r - 1) * D + 1) ^ (2 * R_ball + 1) : ℕ) : ℝ) + 1) ≤ 1 := by
    have hexp : 2 * R_ball + 1 = 4 * Lcut + (4 * g * rLoc + 4 * rLoc + 3) := by
      dsimp [R_ball]; ring
    rw [hexp]; push_cast
    simpa [pow_zero, mul_one] using hLLL_num
  obtain ⟨_, ω, hω⟩ := prodDist_symmetric_lll_four_add_one dist Bad supp hBad_dep hBad_prob hLLL_deg hLLL_ineq
  -- Output erased partial coloring `Φ₁`
  refine ⟨hyperErase H g Lcut (Φ₀ ω), ?_, ?_, ?_⟩
  · intro e c hc
    have h0 := (hyperErase_eq_some_imp H hc).1
    exact hL'_sub e (hyperColoringOf_mem_list H L' (hMcf R ω le_rfl).1 h0)
  · exact hyperErase_acyclic H hg4 hge (by omega)
      (hyperColoringOf_proper H L' (hMcf R ω le_rfl).1)
      (fun _ => hyperColoringOf_no_short_cycle H L' (hMcf R ω le_rfl))
  · intro v
    have hnot : ω ∉ Bad v := hω v
    have hni : (hyperBlankDeg H (Φ₀ ω) v : ℝ) ≤ (ξ + ζ + ω₀) * (D : ℝ) :=
      not_lt.1 fun h => hnot (Or.inl (Or.inl h))
    have hnZ : ((hyperZPairs H g Lcut (Φ₀ ω) v).card : ℝ) ≤ (ε / 6) * (D : ℝ) :=
      not_lt.1 fun h => hnot (Or.inl (Or.inr h))
    have hnP : ((hyperPathPairs H (Lcut / 2) (Φ₀ ω) v).card : ℝ) ≤ 201 * (k : ℝ) ^ 2 :=
      not_lt.1 fun h => hnot (Or.inr h)
    have hdet : (hyperBlankDeg H (hyperErase H g Lcut (Φ₀ ω)) v : ℝ) ≤
        (hyperBlankDeg H (Φ₀ ω) v : ℝ) + 2 * ((hyperZPairs H g Lcut (Φ₀ ω) v).card : ℝ) +
          2 * ((hyperPathPairs H (Lcut / 2) (Φ₀ ω) v).card : ℝ) := by
      exact_mod_cast hyperErase_blankDeg_le H (g := g) hL16 hLe (hyperColoringOf_proper H L' (hMcf R ω le_rfl).1) v
    simp only [Real.rpow_one, pow_zero, mul_one] at hP0_raw
    have hξζω : ξ + ζ + ω₀ ≤ ε / 3 := by dsimp only [ζ, ω₀]; linarith only [hξ_le_ε, hε]
    have h1 : (ξ + ζ + ω₀) * (D : ℝ) ≤ (ε / 3) * (D : ℝ) := mul_le_mul_of_nonneg_right hξζω hDpos.le
    change (hyperBlankDeg H (hyperErase H g Lcut (Φ₀ ω)) v : ℝ) ≤ ε * (D : ℝ)
    linarith only [hdet, hni, hnZ, hnP, h1, hP0_raw]

/-! ## Regime 3: Bounded-Codegree Hypergraph Common Palette (`bergeCommon`) -/

set_option maxHeartbeats 800000 in
/-- **Regime 3 (`bergeCommon`, Section 7.2)**: Bounded-codegree `r`-uniform hypergraphs with
common palette `Q = ⌈((r - 1) + E₀ / 4) D⌉` have a proper Berge-acyclic partial edge coloring
with blank degree `≤ δ D` and mixed-square opposites `≤ K_sq δ D`. -/
theorem erasure_bergeCommon (m3 : MetaTheoremPkg) :
    ∀ (r m₀ : ℕ) (E : ℝ), 2 ≤ r → 1 ≤ m₀ → 0 < E →
      let E₀ : ℝ := min E (1 / 2)
      let α : ℝ := ((r : ℝ) - 1) + E₀ / 4
      let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
      let K_sq : ℝ := (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)
      let δ : ℝ := (E₀ / (16 * C_r)) ^ 2
      ∃ D₀ : ℕ, 1 ≤ D₀ ∧
        ∀ (D : ℕ), D₀ ≤ D →
          let Q : ℕ := Nat.ceil (α * (D : ℝ))
          ∀ (n m : ℕ) (H : UniformHypergraph (Fin n) (Fin m) r),
            H.MaxDegLe D → H.MaxCodegLe m₀ →
            ∃ Φ₁ : Fin m → Option (Fin Q),
              IsBergeAcyclicPartialEdgeColoring H Φ₁ ∧
              (∀ v : Fin n,
                ((Finset.univ.filter (fun e : Fin m => v ∈ H.verts e ∧ Φ₁ e = none)).card : ℝ) ≤
                  δ * (D : ℝ)) ∧
              (∀ e : Fin m, Φ₁ e = none →
                ((hyperMixedSquareOpposites H Φ₁ e).card : ℝ) ≤ K_sq * δ * (D : ℝ)) := by
  intro r m₀ E hr hm₀ hE
  dsimp only
  let E₀ : ℝ := min E (1 / 2)
  let α : ℝ := ((r : ℝ) - 1) + E₀ / 4
  let C_r : ℝ := 128 * (1 + (m₀ : ℝ)) * ((r : ℝ) + 1) ^ 4
  let K_sq : ℝ := (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)
  let δ : ℝ := (E₀ / (16 * C_r)) ^ 2
  have hE₀_pos : 0 < E₀ := lt_min hE (by norm_num)
  have hE₀_le : E₀ ≤ 1 / 2 := min_le_right _ _
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
  have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by linarith
  have hα_gt : ((r - 1 : ℕ) : ℝ) < α := by dsimp [α]; rw [hr1_eq]; linarith
  have hα_pos : 0 < α := lt_trans hr1_pos hα_gt
  have hCr_pos : 0 < C_r := by dsimp [C_r]; positivity
  have hδ0 : 0 < δ := sq_pos_of_pos (div_pos hE₀_pos (by positivity))
  -- Edge-inclusion density `ρ ∈ (α⁻¹, (r - 1)⁻¹)` so `lam = (r - 1) * ρ < 1`
  let ρ : ℝ := (α⁻¹ + (((r - 1 : ℕ) : ℝ))⁻¹) / 2
  have hinv_lt : α⁻¹ < (((r - 1 : ℕ) : ℝ))⁻¹ := inv_strictAnti₀ hr1_pos hα_gt
  have hαinv_lt_ρ : α⁻¹ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_r1inv : ρ < (((r - 1 : ℕ) : ℝ))⁻¹ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := lt_trans (inv_pos.2 hα_pos) hαinv_lt_ρ
  let lam : ℝ := ((r - 1 : ℕ) : ℝ) * ρ
  have hlam0 : 0 < lam := mul_pos hr1_pos hρ0
  have hlam1 : lam < 1 := by
    dsimp [lam]
    calc ((r - 1 : ℕ) : ℝ) * ρ < ((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hρ_lt_r1inv hr1_pos
      _ = 1 := mul_inv_cancel₀ hr1_pos.ne'
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  -- Arm constant for mixed squares (`K_arm`)
  let K_arm : ℝ := (r : ℝ) * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) * ((r : ℝ) + 1)
  have hKarm_pos : 0 < K_arm := by dsimp [K_arm]; positivity
  -- Nibble slack `ξ` small enough to control both initial blanks (`≤ δ / 3`) and `10 * K_arm * η ≤ δ / 4`
  let ξ : ℝ := min (min (δ / 12) (1 / 16)) (δ / (120 * K_arm))
  have hξ0 : 0 < ξ := lt_min (lt_min (by linarith) (by norm_num)) (div_pos hδ0 (by positivity))
  have hξ_lt : ξ < 1 / 8 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hξ_le_δ : ξ ≤ δ / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have hξ_le_arm : ξ ≤ δ / (120 * K_arm) := min_le_right _ _
  let ζ : ℝ := ξ / 8
  have hζ0 : 0 < ζ := by dsimp [ζ]; linarith
  have hζ_le : ζ ≤ ξ / 8 := le_rfl
  let ε_j : ℝ := ξ
  have hεj0 : 0 < ε_j := hξ0
  let ω₀ : ℝ := δ / 12
  have hω0 : 0 < ω₀ := by dsimp [ω₀]; linarith
  let η : ℝ := 3 * ξ
  have hη0 : 0 ≤ η := by dsimp [η]; linarith
  -- Choose even girth cutoff `g ≥ 4` small enough for BOTH `Z_v` and `S_e`
  let C_cyc_base : ℝ := (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 / (1 - lam)
  have hCcb_pos : 0 < C_cyc_base := by dsimp [C_cyc_base]; positivity
  let C_g : ℝ := max (10 * C_cyc_base) (10 * K_arm * C_cyc_base)
  have hCg_pos : 0 < C_g := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨g, _, hg6, hg6dvd, hg_pow⟩ := exists_mul_six_pow_lt hlam0.le hlam1
    (div_pos (show (0 : ℝ) < δ / 12 by linarith) hCg_pos) 4
  have hg4 : 4 ≤ g := by omega
  have hge : Even g := by rcases hg6dvd with ⟨q, rfl⟩; exact ⟨3 * q, by omega⟩
  have hg_both : C_g * lam ^ (g - 2) ≤ δ / 12 := by
    have h := mul_lt_mul_of_pos_left hg_pow hCg_pos
    rw [mul_div_cancel₀ _ hCg_pos.ne'] at h
    exact h.le
  -- Invoke Theorem 1 (`m3`) and `hyperColorHost_satisfiesHypotheses`
  obtain ⟨D_host, hDhost1, hHost⟩ := hyperColorHost_satisfiesHypotheses r m₀ g hr hm₀
  obtain ⟨R, rLoc, θ, κ, hR1, hθ0, hκ0,
    D_deg, D_joint, κ_traj, D_traj, _, _, _, _, _,
    hκtraj_pos, _, _, hMeta⟩ := m3.theorem1_meta_type0 (hyperHostParams r m₀ g) ξ ζ hξ0 hξ_lt hζ0 hζ_le
  -- Gather all asymptotic `D` conditions into one `Eventually` filter
  have hEv_M := eventually_MParam_le_floor_rpow hθ0
  have hEv_ratio := eventually_kL_poly_le
    (show 0 ≤ (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one 1 2
  have hEv_Z1 := eventually_kL_poly_le
    (show (0 : ℝ) ≤ 40 by norm_num)
    (show (0 : ℝ) < δ / 24 by linarith) zero_lt_one 2 0
  have hEv_Z2 := eventually_kL_poly_le
    (show 0 ≤ 20 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
    (show (0 : ℝ) < δ / 24 by linarith) zero_lt_one 1 3
  have hEv_P0 := eventually_kL_poly_le
    (show (0 : ℝ) ≤ 402 by norm_num)
    (show (0 : ℝ) < δ / 3 by linarith) zero_lt_one 2 0
  have hEv_P1 := eventually_poly_mul_lam_logCutoff_le
    (show 0 ≤ ((r : ℝ) + 1) ^ 2 by positivity) hlam0 hlam1
    (show (0 : ℝ) < 1 / 2 by norm_num) 2 2 1 (by omega)
  have hEv_P2 := eventually_poly_mul_lam_logCutoff_le
    (show 0 ≤ 4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
    hlam0 hlam1 (show (0 : ℝ) < 1 / 2 by norm_num) 2 4 0 (by omega)
  have hEv_P2k := eventually_kL_poly_le
    (show (0 : ℝ) ≤ 1 by norm_num) zero_lt_one zero_lt_one 1 2
  -- Square-moment polylog and path-decay absorptions (`C_omit`, `W_exc`, `B_seg`, `B_stop`)
  let C_sq_lin : ℝ := 10 * ((r : ℝ) ^ 2 * (m₀ : ℝ) +
    (r : ℝ) ^ 2 * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) ^ 2 * ((r : ℝ) + 1) +
    K_arm * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) / (1 - lam)))
  have hCsql_nn : 0 ≤ C_sq_lin := by dsimp [C_sq_lin]; positivity
  have hEv_S_lin := eventually_kL_poly_le (show 0 ≤ 6 * C_sq_lin by positivity)
    (show (0 : ℝ) < δ / 4 by linarith) zero_lt_one 1 1
  have hEv_S_seg := eventually_poly_mul_lam_logCutoff_le
    (show 0 ≤ 10 * K_arm * ((r : ℝ) * ((r : ℝ) + 1) ^ 2) by positivity)
    hlam0 hlam1 (show (0 : ℝ) < δ / 4 by linarith) 1 2 2 (by omega)
  have hEv_traj := eventually_exp_neg_rpow_le_ten_inv_k (hκtraj_pos ω₀ hω0)
  have hEv_lll := eventually_lll_bound
    (show (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ r - 1))
    (show (1 : ℝ) ≤ 4 by norm_num) 1 4 (4 * g * rLoc + 4 * rLoc + 11) (by omega)
  have hEv_gL : ∀ᶠ D : ℕ in atTop, g ≤ logCutoff D := by
    filter_upwards [eventually_log_ge ((g : ℝ) + 1)] with D hlog
    have hsq : (g : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g]
      nlinarith
    exact_mod_cast hsq.trans (logCutoff_ge_sq_log D)
  have hEv_all : ∀ᶠ D : ℕ in atTop,
      max (max 3 D_host) (max D_deg (max (D_joint ε_j) (D_traj ω₀))) ≤ D ∧
      g ≤ logCutoff D ∧
      MParam D ≤ Nat.floor ((D : ℝ) ^ θ) ∧
      (r : ℝ) ^ 2 * (m₀ : ℝ) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 2) ≤ (1 / 2) * (D : ℝ) ^ (1 : ℝ) ∧
      (40 : ℝ) * ((kParam D : ℝ) ^ 2 * (logCutoff D : ℝ) ^ 0) ≤ (δ / 24) * (D : ℝ) ^ (1 : ℝ) ∧
      20 * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 3) ≤
        (δ / 24) * (D : ℝ) ^ (1 : ℝ) ∧
      (402 : ℝ) * ((kParam D : ℝ) ^ 2 * (logCutoff D : ℝ) ^ 0) ≤ (δ / 3) * (D : ℝ) ^ (1 : ℝ) ∧
      ((r : ℝ) + 1) ^ 2 * (D : ℝ) ^ 2 * lam ^ (logCutoff D / 2 - 1) ≤ 1 / 2 ∧
      4 * ((r - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (m₀ : ℝ) *
        (D : ℝ) ^ 2 * lam ^ (logCutoff D / 4 - 0) ≤ 1 / 2 ∧
      (1 : ℝ) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 2) ≤ 1 * (D : ℝ) ^ (1 : ℝ) ∧
      (6 * C_sq_lin) * ((kParam D : ℝ) ^ 1 * (logCutoff D : ℝ) ^ 1) ≤ (δ / 4) * (D : ℝ) ^ (1 : ℝ) ∧
      10 * K_arm * ((r : ℝ) * ((r : ℝ) + 1) ^ 2) * (D : ℝ) ^ 1 * lam ^ (logCutoff D / 2 - 2) ≤ δ / 4 ∧
      Real.exp (- (D : ℝ) ^ (κ_traj ω₀)) ≤ (10 : ℝ)⁻¹ ^ kParam D ∧
      4 * (4 * (D : ℝ) ^ 1 * (10 : ℝ)⁻¹ ^ kParam D) *
        ((((r - 1 : ℕ) : ℝ) * (D : ℝ) + 1) ^ (4 * logCutoff D + (4 * g * rLoc + 4 * rLoc + 11)) + 1) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max (max 3 D_host) (max D_deg (max (D_joint ε_j) (D_traj ω₀)))),
      hEv_gL, hEv_M, hEv_ratio, hEv_Z1, hEv_Z2, hEv_P0, hEv_P1, hEv_P2, hEv_P2k,
      hEv_S_lin, hEv_S_seg, hEv_traj, hEv_lll]
      with D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [Filter.eventually_atTop] at hEv_all
  obtain ⟨D₀, hD₀⟩ := hEv_all
  refine ⟨max 1 D₀, le_max_left _ _, fun D hD n m H hdeg hcod => ?_⟩
  rcases hD₀ D (le_trans (le_max_right _ _) hD) with
    ⟨hDge, hgL, hMcap, hratio_raw, hZ1_raw, hZ2_raw, hP0_raw,
     hP1_raw, hP2_raw, hP2k_raw, hSlin_raw, hSseg_raw, hTraj_le, hLLL_num⟩
  have hD3 : 3 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDge
  have hD2 : 2 ≤ D := by omega
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
  have hD_host : D_host ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDge
  have hD_deg : D_deg ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDge
  have hD_joint : D_joint ε_j ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hDge)
  have hD_traj : D_traj ω₀ ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hDge)
  let Q : ℕ := Nat.ceil (α * (D : ℝ))
  have hQ_ge_αD : α * (D : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hDQ : D ≤ Q := by
    have h1 : (D : ℝ) ≤ α * (D : ℝ) := le_mul_of_one_le_left hDpos.le (hr1_ge1.trans hα_gt.le)
    exact_mod_cast h1.trans hQ_ge_αD
  have hQpos : 1 ≤ Q := hD1.trans hDQ
  have hQle : (Q : ℝ) ≤ ((r : ℝ) + 1) * (D : ℝ) := by
    have hlt : (Q : ℝ) < α * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hD3' : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD3
    have hslack := mul_le_mul_of_nonneg_right hE₀_le hDpos.le
    dsimp [α] at hlt
    linarith only [hlt, hslack, hD3']
  let L' : Fin m → Finset (Fin Q) := fun _ => Finset.univ
  have hL'_card : ∀ e : Fin m, (L' e).card = Q := fun _ => by simp [L']
  have hHyp := hHost D Q hD_host hDQ hQle H L' hdeg hcod hL'_card
  obtain ⟨Tape, instF, dist, M, goodDeg, _, _, hMcf, hMdep, _, _, hJointMeta, hTrajMeta, _, _⟩ :=
    hMeta D Q (hyperColorHost H L' g) hD_deg hHyp
  let _ := instF
  let μ := prodDist dist
  let Φ₀ : (∀ x, Tape x) → Fin m → Option (Fin Q) := fun ω => hyperColoringOf L' (M R ω)
  let Lcut : ℕ := logCutoff D
  let k : ℕ := kParam D
  have hL16 : 16 ≤ Lcut := logCutoff_ge_16 hD2
  have hLe : Even Lcut := logCutoff_even
  have hk1 : 1 ≤ k := kParam_pos hD2
  -- Compatibility-free unconditional joint inclusion + vacancy bound with `pStar = ρ / D` and `η = 3 * ξ`
  have hjoint_FH : ∀ (F : Finset (HyperAssign L')) (Hset : Finset (HyperRes n m Q)),
      Hset ⊆ (hyperColorHost H L' g).targets →
      F.card + Hset.card ≤ MParam D →
      μ.probOf {ω | F ⊆ M R ω ∧ Hset ⊆ (hyperColorHost H L' g).vac (M R ω)} ≤
        (ρ / (D : ℝ)) ^ F.card * η ^ Hset.card := by
    intro F Hset hHtgt hcard
    have hpStar_le : ((1 - ξ) + ε_j) / (Q : ℝ) ≤ ρ / (D : ℝ) := by
      have h1 : (1 - ξ) + ε_j = 1 := by dsimp [ε_j]; ring
      rw [h1]
      calc 1 / (Q : ℝ) ≤ 1 / (α * (D : ℝ)) := one_div_le_one_div_of_le (by positivity) hQ_ge_αD
        _ = α⁻¹ / (D : ℝ) := by simp only [div_eq_mul_inv, one_mul, mul_inv_rev, mul_comm]
        _ ≤ ρ / (D : ℝ) := div_le_div_of_nonneg_right hαinv_lt_ρ.le hDpos.le
    refine joint_uncond_le_of_meta (hyperColorHost H L' g) μ (M R) (hMcf R · le_rfl)
      (div_nonneg hρ0.le hDpos.le) hη0 hpStar_le
      (fun v hv => by
        rcases Finset.mem_image.1 hv with ⟨e, _, rfl⟩
        rw [hyperColorHost_target_deg H L' g e, hL'_card e, mul_div_cancel_right₀ _ (Nat.cast_pos.2 hQpos).ne']
        exact le_min zero_le_one (by dsimp only [ζ, ε_j]; linarith only [hξ0]))
      (fun v hv => by
        rcases Finset.mem_image.1 hv with ⟨e, _, rfl⟩
        rw [hyperColorHost_target_deg H L' g e, hL'_card e, mul_div_cancel_right₀ _ (Nat.cast_pos.2 hQpos).ne']
        exact (min_le_right _ _).trans (by dsimp only [ζ, ε_j, η]; linarith only [hξ0]))
      (fun F' H' hFm hFH hc => (hJointMeta ε_j hεj0 hD_joint R le_rfl F' H' hFm hFH hc).2 rfl)
      (div_nonneg (by dsimp only [ε_j]; linarith only [hξ0]) (Nat.cast_nonneg _))
      F Hset hHtgt (hcard.trans hMcap)
  have hjoint_F : ∀ F : Finset (HyperAssign L'), F.card ≤ MParam D →
      μ.probOf {ω | F ⊆ M R ω} ≤ (ρ / (D : ℝ)) ^ F.card := fun F hF => by
    simpa using hjoint_FH F ∅ (Finset.empty_subset _) (by simpa using hF)
  -- Shared scale inequalities
  have hratio : (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * Lcut : ℕ) : ℝ) * (Lcut : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hDpos]
    simpa only [Real.rpow_one, pow_one, pow_two, Nat.cast_mul, mul_assoc] using hratio_raw
  have hratio_half : (r : ℝ) ^ 2 * (m₀ : ℝ) * ((k * (Lcut / 2) : ℕ) : ℝ) * ((Lcut / 2 : ℕ) : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    refine le_trans ?_ hratio
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    have h1 : k * (Lcut / 2) ≤ k * Lcut := Nat.mul_le_mul_left k (Nat.div_le_self Lcut 2)
    have h2 : Lcut / 2 ≤ Lcut := Nat.div_le_self Lcut 2
    have hmul := mul_le_mul (by exact_mod_cast h1 : ((k * (Lcut / 2) : ℕ) : ℝ) ≤ ((k * Lcut : ℕ) : ℝ))
      (by exact_mod_cast h2 : ((Lcut / 2 : ℕ) : ℝ) ≤ (Lcut : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul
      (show 0 ≤ (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
  -- Vertex-indexed bad events (incorporating mixed squares on all incident edges `e ∈ edgesAt H v`)
  let R_ball : ℕ := 2 * Lcut + 5 + (2 * g + 2) * rLoc
  let supp : Fin n → Finset (HyperAssign L') := fun v => hyperAssignBall H L' v R_ball
  let B_init : Fin n → Set (∀ x, Tape x) := fun v =>
    {ω | (ξ + ζ + ω₀) * (D : ℝ) < (hyperBlankDeg H (Φ₀ ω) v : ℝ)}
  let B_Z : Fin n → Set (∀ x, Tape x) := fun v =>
    {ω | (δ / 6) * (D : ℝ) < ((hyperZPairs H g Lcut (Φ₀ ω) v).card : ℝ)}
  let B_P : Fin n → Set (∀ x, Tape x) := fun v =>
    {ω | 201 * (k : ℝ) ^ 2 < ((hyperPathPairs H (Lcut / 2) (Φ₀ ω) v).card : ℝ)}
  let B_S : Fin m → Set (∀ x, Tape x) := fun e =>
    {ω | δ * (D : ℝ) < ((hyperMixedSquareColors H (hyperErase H g Lcut (Φ₀ ω)) e).card : ℝ)}
  let Bad : Fin n → Set (∀ x, Tape x) := fun v =>
    B_init v ∪ B_Z v ∪ B_P v ∪ ⋃ e ∈ edgesAt H v, B_S e
  -- Locality for `Bad v`
  have hBad_dep : ∀ v : Fin n, EventDependsOn (Bad v) (supp v) := by
    intro v
    have hdep_init : EventDependsOn (B_init v) (supp v) :=
      hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
        (fun Φ => (ξ + ζ + ω₀) * (D : ℝ) < (hyperBlankDeg H Φ v : ℝ))
        (fun Φ₁ Φ₂ hagree => by
          have heq : hyperBlankDeg H Φ₁ v = hyperBlankDeg H Φ₂ v := by
            unfold hyperBlankDeg; congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor <;> rintro ⟨hve, hΦ⟩ <;> refine ⟨hve, ?_⟩
            · have he : e ∈ hyperEdgeBall H v (2 * Lcut + 5) :=
                Finset.mem_biUnion.2 ⟨v, self_mem_hyperVertexBall H v _,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩⟩
              rw [← hagree e he]; exact hΦ
            · have he : e ∈ hyperEdgeBall H v (2 * Lcut + 5) :=
                Finset.mem_biUnion.2 ⟨v, self_mem_hyperVertexBall H v _,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩⟩
              rw [hagree e he]; exact hΦ
          rw [heq])
    have hdep_Z : EventDependsOn (B_Z v) (supp v) :=
      hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
        (fun Φ => (δ / 6) * (D : ℝ) < ((hyperZPairs H g Lcut Φ v).card : ℝ))
        (fun Φ₁ Φ₂ hagree => by
          rw [hyperZPairs_congr H fun e he => hagree e (hyperEdgeBall_mono H v (by omega) he)])
    have hdep_P : EventDependsOn (B_P v) (supp v) :=
      hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
        (fun Φ => 201 * (k : ℝ) ^ 2 < ((hyperPathPairs H (Lcut / 2) Φ v).card : ℝ))
        (fun Φ₁ Φ₂ hagree => by
          rw [hyperPathPairs_congr H fun e he => hagree e (hyperEdgeBall_mono H v (by omega) he)])
    have hdep_S : EventDependsOn (⋃ e ∈ edgesAt H v, B_S e) (supp v) :=
      eventDependsOn_biUnion_same (edgesAt H v) B_S fun e he =>
        hyper_eventDependsOn_of_ball H L' (M R) (hMdep R le_rfl)
          (fun Φ => δ * (D : ℝ) < ((hyperMixedSquareColors H (hyperErase H g Lcut Φ) e).card : ℝ))
          (fun Φ₁ Φ₂ hagree => by
            rw [hyperMixedSquareColors_congr H (Finset.mem_filter.1 he).2 hagree])
    exact eventDependsOn_union_same
      (eventDependsOn_union_same (eventDependsOn_union_same hdep_init hdep_Z) hdep_P) hdep_S
  -- Tail probability bound `≤ (10⁻¹)^k` for each mixed-square event `B_S e`
  have hS_prob : ∀ e : Fin m, μ.probOf (B_S e) ≤ (10 : ℝ)⁻¹ ^ k := by
    intro e
    refine hyperMixedSquareColors_tail_le H L' μ (M R) hD1 hr hm₀ hg4 hgL hL16 hLe hk1
      hdeg hcod (fun e' => (hL'_card e').le) hQle hρ0 hlam1 hη0 hδ0 (hMcf R · le_rfl)
      (fun F Hset hHtgt hcard => hjoint_FH F Hset hHtgt (hcard.trans (squareMomentSize_le D)))
      ?_ e
    dsimp only
    simp only [Real.rpow_one, pow_one] at hSlin_raw hSseg_raw
    -- Bound `(1 + k * (Lcut + 4)) ≤ 6 * k * Lcut` and `(k * (Lcut + 4)) ≤ 6 * k * Lcut`
    have hkle : (k : ℝ) ≤ (k : ℝ) * (Lcut : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ Lcut by omega))
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1kL : ((1 + k * (Lcut + 4) : ℕ) : ℝ) ≤ 6 * ((k : ℝ) * (Lcut : ℝ)) := by
      push_cast
      linarith only [hkle, hk1']
    have hkL4 : ((k * (Lcut + 4) : ℕ) : ℝ) ≤ 6 * ((k : ℝ) * (Lcut : ℝ)) := by
      push_cast
      linarith only [hkle, hk1']
    -- Linear terms: `10 * (C_omit + W_exc + K_arm * D * B_stop) ≤ (δ / 4) * D`
    have hlin_sum :
        10 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((1 + k * (Lcut + 4) : ℕ) : ℝ) +
          (r : ℝ) ^ 2 * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) ^ 2 * ((r : ℝ) + 1) *
            ((1 + k * (Lcut + 4) : ℕ) : ℝ) +
          K_arm * (D : ℝ) * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
            (((k * (Lcut + 4) : ℕ) : ℝ) / (D : ℝ)) / (1 - lam))) ≤
        (δ / 4) * (D : ℝ) := by
      have hstop_eq : K_arm * (D : ℝ) * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) *
          (((k * (Lcut + 4) : ℕ) : ℝ) / (D : ℝ)) / (1 - lam)) =
          K_arm * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) / (1 - lam)) *
            ((k * (Lcut + 4) : ℕ) : ℝ) := by
        field_simp [hDpos.ne', h1mlam.ne']
      rw [hstop_eq]
      have h1 : 10 * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((1 + k * (Lcut + 4) : ℕ) : ℝ) +
            (r : ℝ) ^ 2 * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) ^ 2 * ((r : ℝ) + 1) *
              ((1 + k * (Lcut + 4) : ℕ) : ℝ) +
            K_arm * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) / (1 - lam)) *
              ((k * (Lcut + 4) : ℕ) : ℝ)) ≤
          (6 * C_sq_lin) * ((k : ℝ) * (Lcut : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left h1kL (show 0 ≤ (r : ℝ) ^ 2 * (m₀ : ℝ) by positivity)
        have hb := mul_le_mul_of_nonneg_left h1kL
          (show 0 ≤ (r : ℝ) ^ 2 * ((r - 1 : ℕ) : ℝ) ^ 3 * (m₀ : ℝ) ^ 2 * ((r : ℝ) + 1) by positivity)
        have hc := mul_le_mul_of_nonneg_left hkL4
          (show 0 ≤ K_arm * ((r : ℝ) ^ 2 * (m₀ : ℝ) * ((r : ℝ) + 1) / (1 - lam)) by positivity)
        dsimp only [C_sq_lin]; linarith only [ha, hb, hc]
      exact h1.trans hSlin_raw
    -- Vacancy term: `10 * K_arm * D * η ≤ (δ / 4) * D`
    have hvac_le : 10 * (K_arm * (D : ℝ) * η) ≤ (δ / 4) * (D : ℝ) := by
      have h1 : 30 * K_arm * ξ ≤ δ / 4 := by
        have h := mul_le_mul_of_nonneg_left hξ_le_arm (show 0 ≤ 30 * K_arm by positivity)
        calc 30 * K_arm * ξ ≤ 30 * K_arm * (δ / (120 * K_arm)) := h
          _ = δ / 4 := by field_simp [hKarm_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right h1 hDpos.le
      dsimp only [η]; linarith only [h2]
    -- Cycle term: `10 * K_arm * D * B_cyc ≤ (δ / 4) * D`
    have hcyc_le : 10 * (K_arm * (D : ℝ) *
        ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 * lam ^ (g - 2) / (1 - lam))) ≤
        (δ / 4) * (D : ℝ) := by
      have h1 : 10 * K_arm * C_cyc_base * lam ^ (g - 2) ≤ δ / 12 :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam0.le _)).trans hg_both
      have h2 := mul_le_mul_of_nonneg_right h1 hDpos.le
      dsimp [C_cyc_base] at h2
      have hEq : 10 * (K_arm * (D : ℝ) * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) *
          ((r : ℝ) + 1) ^ 2 * lam ^ (g - 2) / (1 - lam))) =
          10 * K_arm * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 / (1 - lam)) *
            lam ^ (g - 2) * (D : ℝ) := by ring
      have hdδ := mul_nonneg hδ0.le hDpos.le
      linarith only [hEq, h2, hdδ]
    -- Segment term: `10 * K_arm * D * B_seg ≤ (δ / 4) * D`
    have hseg_le : 10 * (K_arm * (D : ℝ) *
        ((r : ℝ) * ((r : ℝ) + 1) ^ 2 * (D : ℝ) * lam ^ (Lcut / 2 - 2))) ≤ (δ / 4) * (D : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hSseg_raw hDpos.le
      linarith only [h2]
    simp only [K_arm, lam] at hlin_sum hvac_le hcyc_le hseg_le
    linarith only [hlin_sum, hvac_le, hcyc_le, hseg_le]
  -- Vertex-level bad probability bound `≤ 4 * D * (10⁻¹)^k`
  have hBad_prob : ∀ v : Fin n, μ.probOf (Bad v) ≤ 4 * (D : ℝ) * (10 : ℝ)⁻¹ ^ k := by
    intro v
    have h1 : μ.probOf (B_init v) ≤ (10 : ℝ)⁻¹ ^ k :=
      (hyper_init_blankDeg_tail_le H L' μ hR1 hQpos hdeg hL'_card M
        (hTrajMeta ω₀ hω0 hD_traj) hξ0.le v).trans hTraj_le
    have h2 : μ.probOf (B_Z v) ≤ (10 : ℝ)⁻¹ ^ k := by
      refine hyperZPairs_tail_le H L' μ (M R) hD1 hr hm₀ hg4 hgL hk1 hdeg hcod
        (fun e => (hL'_card e).le) hQle hρ0 hlam1 (by positivity) (hMcf R · le_rfl)
        (fun F hF => hjoint_F F (hF.trans (cycleMomentSize_le D)))
        hratio ?_ v
      simp only [Real.rpow_one, pow_zero, mul_one, pow_one] at hZ1_raw hZ2_raw
      dsimp only
      have hcy : 10 * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) ^ 2 *
          lam ^ (g - 2) / (1 - lam) * (D : ℝ)) ≤ (δ / 12) * (D : ℝ) := by
        have h1' : 10 * C_cyc_base * lam ^ (g - 2) ≤ δ / 12 :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlam0.le _)).trans hg_both
        calc
          _ = (10 * C_cyc_base * lam ^ (g - 2)) * (D : ℝ) := by
            dsimp only [C_cyc_base]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1' hDpos.le
      linarith only [hZ1_raw, hZ2_raw, hcy]
    have h3 : μ.probOf (B_P v) ≤ (10 : ℝ)⁻¹ ^ k := by
      refine hyperPathPairs_tail_le H L' μ (M R) hD1 hr hm₀ (by omega) logCutoff_half_even hk1
        hdeg hcod (fun e => (hL'_card e).le) hQle hρ0 hlam1 (hMcf R · le_rfl)
        (fun F hF => hjoint_F F ((hF.trans (Nat.mul_le_mul_left k (Nat.div_le_self Lcut 2))).trans
          (cycleMomentSize_le D)))
        hratio_half ?_ v
      exact pathDecay_le (by positivity) hDpos.le hlam0.le
        (by simpa only [one_mul, pow_one, Real.rpow_one] using hP2k_raw) hP1_raw hP2_raw
    have h4 : μ.probOf (⋃ e ∈ edgesAt H v, B_S e) ≤ (D : ℝ) * (10 : ℝ)⁻¹ ^ k := by
      calc μ.probOf (⋃ e ∈ edgesAt H v, B_S e)
          ≤ ∑ e ∈ edgesAt H v, μ.probOf (B_S e) := probOf_biUnion_le μ (edgesAt H v) B_S
        _ ≤ ∑ _e ∈ edgesAt H v, (10 : ℝ)⁻¹ ^ k := Finset.sum_le_sum fun e _ => hS_prob e
        _ = ((edgesAt H v).card : ℝ) * (10 : ℝ)⁻¹ ^ k := by simp
        _ ≤ (D : ℝ) * (10 : ℝ)⁻¹ ^ k :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v) (by positivity)
    have hu1 := probOf_union_le μ (B_init v ∪ B_Z v ∪ B_P v) (⋃ e ∈ edgesAt H v, B_S e)
    have hu2 := probOf_union_le μ (B_init v ∪ B_Z v) (B_P v)
    have hu3 := probOf_union_le μ (B_init v) (B_Z v)
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hscale := mul_le_mul_of_nonneg_right hD_ge1 (show 0 ≤ (10 : ℝ)⁻¹ ^ k by positivity)
    change μ.probOf (B_init v ∪ B_Z v ∪ B_P v ∪ ⋃ e ∈ edgesAt H v, B_S e) ≤ _
    linarith only [hscale, h1, h2, h3, h4, hu1, hu2, hu3]
  -- Apply symmetric LLL!
  have hLLL_deg : ∀ v : Fin n, (Finset.univ.filter fun u : Fin n =>
      u ≠ v ∧ ¬ Disjoint (supp v) (supp u)).card ≤ ((r - 1) * D + 1) ^ (2 * R_ball + 1) :=
    fun v => hyperAssignBall_depDeg_le H L' hdeg R_ball v
  have hLLL_ineq : 4 * (4 * (D : ℝ) * (10 : ℝ)⁻¹ ^ k) *
      (((((r - 1) * D + 1) ^ (2 * R_ball + 1) : ℕ) : ℝ) + 1) ≤ 1 := by
    have hexp : 2 * R_ball + 1 = 4 * Lcut + (4 * g * rLoc + 4 * rLoc + 11) := by
      dsimp [R_ball]; ring
    rw [hexp]; push_cast
    simpa [pow_one] using hLLL_num
  obtain ⟨_, ω, hω⟩ := prodDist_symmetric_lll_four_add_one dist Bad supp hBad_dep hBad_prob hLLL_deg hLLL_ineq
  -- Output erased partial coloring `Φ₁`
  let Φ₁ : Fin m → Option (Fin Q) := hyperErase H g Lcut (Φ₀ ω)
  have hacyc : IsBergeAcyclicPartialEdgeColoring H Φ₁ :=
    hyperErase_acyclic H hg4 hge (by omega)
      (hyperColoringOf_proper H L' (hMcf R ω le_rfl).1)
      (fun _ => hyperColoringOf_no_short_cycle H L' (hMcf R ω le_rfl))
  refine ⟨Φ₁, hacyc, ?_, ?_⟩
  · intro v
    have hnot : ω ∉ Bad v := hω v
    have hni : (hyperBlankDeg H (Φ₀ ω) v : ℝ) ≤ (ξ + ζ + ω₀) * (D : ℝ) :=
      not_lt.1 fun h => hnot (Or.inl (Or.inl (Or.inl h)))
    have hnZ : ((hyperZPairs H g Lcut (Φ₀ ω) v).card : ℝ) ≤ (δ / 6) * (D : ℝ) :=
      not_lt.1 fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have hnP : ((hyperPathPairs H (Lcut / 2) (Φ₀ ω) v).card : ℝ) ≤ 201 * (k : ℝ) ^ 2 :=
      not_lt.1 fun h => hnot (Or.inl (Or.inr h))
    have hdet : (hyperBlankDeg H Φ₁ v : ℝ) ≤
        (hyperBlankDeg H (Φ₀ ω) v : ℝ) + 2 * ((hyperZPairs H g Lcut (Φ₀ ω) v).card : ℝ) +
          2 * ((hyperPathPairs H (Lcut / 2) (Φ₀ ω) v).card : ℝ) := by
      exact_mod_cast hyperErase_blankDeg_le H (g := g) hL16 hLe (hyperColoringOf_proper H L' (hMcf R ω le_rfl).1) v
    simp only [Real.rpow_one, pow_zero, mul_one] at hP0_raw
    have hξζω : ξ + ζ + ω₀ ≤ δ / 3 := by dsimp only [ζ, ω₀]; linarith only [hξ_le_δ, hδ0]
    have h1 : (ξ + ζ + ω₀) * (D : ℝ) ≤ (δ / 3) * (D : ℝ) := mul_le_mul_of_nonneg_right hξζω hDpos.le
    change (hyperBlankDeg H Φ₁ v : ℝ) ≤ δ * (D : ℝ)
    linarith only [hdet, hni, hnZ, hnP, h1, hP0_raw]
  · intro e he_none
    -- Pick any vertex `v ∈ H.verts e` (exists since `r ≥ 2`)
    have hne : (H.verts e).Nonempty := Finset.card_pos.1 (by rw [H.unif e]; omega)
    obtain ⟨v, hv⟩ := hne
    have hnot : ω ∉ Bad v := hω v
    have hneS : ω ∉ B_S e := fun h => hnot (Or.inr (Set.mem_iUnion.2 ⟨e, Set.mem_iUnion.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, h⟩⟩))
    have hSc : ((hyperMixedSquareColors H Φ₁ e).card : ℝ) ≤ δ * (D : ℝ) := not_lt.1 hneS
    have hopp := card_hyperMixedSquareOpposites_le H hcod hacyc.1 he_none
    have hKsq_nn : 0 ≤ K_sq := by dsimp [K_sq]; positivity
    calc ((hyperMixedSquareOpposites H Φ₁ e).card : ℝ)
        ≤ K_sq * ((hyperMixedSquareColors H Φ₁ e).card : ℝ) := hopp
      _ ≤ K_sq * (δ * (D : ℝ)) := mul_le_mul_of_nonneg_left hSc hKsq_nn
      _ = K_sq * δ * (D : ℝ) := by ring

end

end CFJM.Erasure
