import CFJM.Pruning.AttachProb

/-!
# Witness Chain Tail Bounds (Lemma 2.1 Case 1 & Case 2)

Implements the greedy `k`-witness chain reduction (`ShortChain`) and stretched-exponential
short-circuit tail bounds for both:
- **Case 1 (`shortIncCycle_tail_case1`)**: augmented host circuits of length `≤ cal.T` under
  `sampleDist` (`π = p`), consumed by `degree_tail`.
- **Case 2 (`union_sample_circuit_tail`)**: no-partner `C₂ = ∅` union-sample circuits of length
  `≤ cal.T'` through `x₀` or a conflict `h ∋ x₀` under any inhomogeneous Bernoulli product with
  marginals `≤ 2p` — directly supplying Field 4 of `PruningPkg`.
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section ShortChainDef

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Sampled assignments at resource `v` lying on a short incidence cycle (`≤ cal.T`) in the
augmented host. -/
noncomputable def badAtRes (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (s : Assign → Bool) (v : Res) : Finset Assign := by
  classical
  exact (H.assignsAt v).filter fun x =>
    x ∈ sampleFinset s ∧ OnShortIncCycle H (augConflicts H cal.hp D) (sampleFinset s) cal.T x

lemma mem_badAtRes_iff (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (s : Assign → Bool) (v : Res) (x : Assign) :
    x ∈ badAtRes H cal D s v ↔
      x ∈ H.assignsAt v ∧ x ∈ sampleFinset s ∧
        OnShortIncCycle H (augConflicts H cal.hp D) (sampleFinset s) cal.T x := by
  classical
  unfold badAtRes
  rw [Finset.mem_filter]

/-- Unified greedy `r`-witness chain rooted at resource `v₀` with maximum cycle length `len`. -/
def ShortChain (H : MatchingHostSpec Res Assign) (cal : MetaCalendar) (D : ℕ)
    (v₀ : Res) (len : ℕ) : ℕ → Finset Assign → (Assign → Bool) → Prop
  | 0, U, u => U ⊆ sampleFinset u
  | r + 1, U, u =>
      let Cont := fun S' u' => S'.card ≤ U.card + cal.B ∧ ShortChain H cal D v₀ len r S' u'
      -- (R1) Root hits another old resource `w ∈ usedRes H U`, `w ≠ v₀`
      (∃ w ∈ usedRes H U, w ≠ v₀ ∧ ∃ x₀ ∈ H.assignsAt v₀, x₀ ∉ U ∧ w ∈ H.res x₀ ∧
        ShortChain H cal D v₀ len r (insert x₀ U) u) ∨
      -- (R2) Root completes an augmented pair conflict with `w ∈ U`
      (∃ w ∈ U, ∃ x₀ ∈ augPairNbrs H cal.hp D w, x₀ ∉ U ∧ v₀ ∈ H.res x₀ ∧
        ShortChain H cal D v₀ len r (insert x₀ U) u) ∨
      -- (R3) Root completes a rank-`j` (`3 ≤ j ≤ ℓ`) conflict with `j - 1` pins in `U`
      (∃ j ∈ Finset.Icc 3 cal.hp.ℓ, ∃ P ∈ U.powersetCard (j - 1),
        ∃ C ∈ H.conflictsOfSize j, P ⊆ C ∧ ∃ x₀ ∈ C, x₀ ∉ U ∧
          ShortChain H cal D v₀ len r (insert x₀ U) u) ∨
      -- (R4) Fresh root followed by an invariant-breaking `m`-step attachment (`2 ≤ m ≤ len / 2`)
      (∃ x₀ ∈ H.assignsAt v₀, x₀ ∉ U ∧ ∃ m ∈ Finset.Icc 2 (len / 2),
        AttachProp H cal.hp D Cont (insert x₀ U) x₀ m true u)

/-- Helper: whenever a root `x₀ ∈ H.assignsAt v₀ \ U` fails `IsFreshResStep`, one of (R1)–(R3) fires. -/
private lemma root_notFresh_shortChain
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses cal.hp D Q) {v₀ : Res} {len r : ℕ}
    {U : Finset Assign} {x₀ : Assign} {u : Assign → Bool}
    (hx₀v : x₀ ∈ H.assignsAt v₀) (hx₀U : x₀ ∉ U)
    (hnotFresh : ¬ IsFreshResStep H (augConflicts H cal.hp D) U v₀ x₀)
    (hrec : ShortChain H cal D v₀ len r (insert x₀ U) u) :
    ShortChain H cal D v₀ len (r + 1) U u := by
  classical
  have hv₀x₀ : v₀ ∈ H.res x₀ := (Finset.mem_filter.1 hx₀v).2
  unfold IsFreshResStep at hnotFresh
  rw [not_and_or] at hnotFresh
  simp only [ShortChain]
  rcases hnotFresh with hres_hit | hconf_hit
  · push Not at hres_hit
    rcases hres_hit with ⟨w, hwx₀, hwU, hwv₀⟩
    exact Or.inl ⟨w, hwU, hwv₀, x₀, hx₀v, hx₀U, hwx₀, hrec⟩
  · push Not at hconf_hit
    rcases hconf_hit with ⟨C, hCaug, hCsub, hx₀C⟩
    have hbounds := augConflicts_card_bounds hHyp hCaug
    have hPsub : C.erase x₀ ⊆ U := by
      intro y hy
      rcases Finset.mem_erase.1 hy with ⟨hyx, hyC⟩
      exact (Finset.mem_insert.1 (hCsub hyC)).resolve_left hyx
    have hPcard : (C.erase x₀).card = C.card - 1 := Finset.card_erase_of_mem hx₀C
    by_cases hC2 : C.card = 2
    · rcases Finset.card_eq_one.1 (by omega : (C.erase x₀).card = 1) with ⟨w, hw⟩
      have hwP : w ∈ C.erase x₀ := hw.symm ▸ Finset.mem_singleton_self w
      have hwU : w ∈ U := hPsub hwP
      have hwne : w ≠ x₀ := (Finset.mem_erase.1 hwP).1
      have hCeq : C = {w, x₀} := by rw [← Finset.insert_erase hx₀C, hw, Finset.pair_comm]
      have hx₀nbr : x₀ ∈ augPairNbrs H cal.hp D w :=
        (mem_augPairNbrs_iff H cal.hp D w x₀).2 ⟨hwne.symm, hCeq ▸ hCaug⟩
      exact Or.inr <| Or.inl ⟨w, hwU, x₀, hx₀nbr, hx₀U, hv₀x₀, hrec⟩
    · have hC3 : 3 ≤ C.card := by omega
      have hCsz := augConflicts_mem_conflictsOfSize_of_three_le hCaug hC3
      exact Or.inr <| Or.inr <| Or.inl
        ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
         C.erase x₀, Finset.mem_powersetCard.2 ⟨hPsub, hPcard⟩,
         C, hCsz, Finset.erase_subset _ _, x₀, hx₀C, hx₀U, hrec⟩

private lemma one_le_B (cal : MetaCalendar) : 1 ≤ cal.B := by
  unfold MetaCalendar.B
  have := cal.hp.hℓ
  nlinarith

private lemma T_le_T' (cal : MetaCalendar) : cal.T ≤ cal.T' := by
  unfold MetaCalendar.T MetaCalendar.T'
  omega

private lemma one_add_half_mul_ell_le_B (cal : MetaCalendar) {m : ℕ} (hm : m ≤ cal.T' / 2) :
    1 + m * cal.hp.ℓ ≤ cal.B := by
  unfold MetaCalendar.B
  have h1 : m ≤ cal.T' := hm.trans (Nat.div_le_self _ _)
  have h2 : m * cal.hp.ℓ ≤ cal.T' * cal.hp.ℓ := Nat.mul_le_mul_right _ h1
  nlinarith [cal.hp.hℓ]

/-- **Case 1 Chain Construction**: `l ≤ (badAtRes H cal D s v₀).card` implies `ShortChain ... cal.T`. -/
lemma shortChain_of_badAtRes_case1
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (s : Assign → Bool) (v₀ : Res) (l : ℕ) (hl : l ≤ (badAtRes H cal D s v₀).card) :
    ∀ (r : ℕ) (U : Finset Assign),
      U ⊆ sampleFinset s →
      U.card + r * cal.B ≤ l →
      ShortChain H cal D v₀ cal.T r U s
  | 0, _, hUs, _ => hUs
  | r + 1, U, hUs, hbound => by
      classical
      have hB_pos := one_le_B cal
      have hUlt : U.card < (badAtRes H cal D s v₀).card := by
        have : 1 ≤ (r + 1) * cal.B := Nat.mul_pos (by omega) hB_pos
        omega
      have hne : (badAtRes H cal D s v₀ \ U).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact absurd (Finset.card_le_card hemp) (by omega)
      rcases hne with ⟨x₀, hx₀mem⟩
      rw [Finset.mem_sdiff, mem_badAtRes_iff] at hx₀mem
      rcases hx₀mem with ⟨⟨hx₀v, hx₀s, _, σ, hσ_cyc, hσ_len⟩, hx₀U⟩
      have hU1_sub : insert x₀ U ⊆ sampleFinset s := Finset.insert_subset_iff.2 ⟨hx₀s, hUs⟩
      have hU1_card : (insert x₀ U).card = U.card + 1 := Finset.card_insert_of_notMem hx₀U
      by_cases hfresh : IsFreshResStep H (augConflicts H cal.hp D) U v₀ x₀
      · obtain ⟨steps, hlen, hchain, hy_sup, hf_sup⟩ := bipartite_walk_decompose σ
        have h3 : 3 ≤ σ.length := hσ_cyc.three_le_length
        have hm_mem : steps.length ∈ Finset.Icc 2 (cal.T / 2) := by
          rw [Finset.mem_Icc]; omega
        have hsteps_sub : ∀ st ∈ steps, stepAdd st ⊆ sampleFinset s :=
          fun st hst => (mem_snd_of_mem_steps H _ steps hchain hst).2.2.1
        have hsteps_card : ∀ st ∈ steps, (stepAdd st).card ≤ cal.hp.ℓ := by
          intro st hst
          rcases st with ⟨f, z'⟩
          cases f with
          | inl _ => simp [stepAdd]; have := cal.hp.hℓ; omega
          | inr C =>
              have hCaug := (mem_snd_of_mem_steps H _ steps hchain hst).2.2.2 C rfl
              exact (augConflicts_card_bounds hHyp hCaug.1).2
        let S_fin := finalSet (insert x₀ U) steps
        have hSfin_sub : S_fin ⊆ sampleFinset s := finalSet_subset_of_steps steps hU1_sub hsteps_sub
        have hSfin_card : S_fin.card ≤ U.card + cal.B := by
          have h1 := card_finalSet_le steps (insert x₀ U) hsteps_card
          have hmT' : steps.length ≤ cal.T' / 2 :=
            (Finset.mem_Icc.1 hm_mem).2.trans (Nat.div_le_div_right (T_le_T' cal))
          have h2 := one_add_half_mul_ell_le_B cal hmT'
          dsimp [S_fin]; omega
        have hyes : HasCycleAt (incGraph H (augConflicts H cal.hp D) S_fin) (Sum.inl x₀) := by
          refine incGraph_hasCycleAt_of_avoid H _ hσ_cyc ?_ ?_
          · intro y hy
            rcases hy_sup y hy with rfl | ⟨st, hst, rfl⟩
            · exact subset_finalSet steps _ (Finset.mem_insert_self _ _)
            · have hm := (mem_snd_of_mem_steps H _ steps hchain hst).2.1
              refine stepAdd_subset_finalSet steps _ hst ?_
              rcases st with ⟨f, z'⟩
              cases f with
              | inl _ => simp [stepAdd]
              | inr C => exact hm.2.2.2
          · intro C hC
            rcases hf_sup (Sum.inr C) hC with ⟨st, hst, hfst⟩
            rcases st with ⟨f, z'⟩
            dsimp only at hfst; subst hfst
            exact stepAdd_subset_finalSet steps _ hst
        have hinv0 : DelInv H cal.hp D x₀ (insert x₀ U) := delInv_of_fresh_root hx₀U hfresh
        have hrec : ShortChain H cal D v₀ cal.T r S_fin s :=
          shortChain_of_badAtRes_case1 hHyp s v₀ l hl r S_fin hSfin_sub (by
            rw [Nat.add_mul, Nat.one_mul] at hbound; omega)
        simp only [ShortChain]
        refine Or.inr <| Or.inr <| Or.inr ⟨x₀, hx₀v, hx₀U, steps.length, hm_mem, ?_⟩
        exact attachProp_true_of_break_case1 hHyp
          (fun S' u' => S'.card ≤ U.card + cal.B ∧ ShortChain H cal D v₀ cal.T r S' u')
          (sampleFinset s) s x₀ steps (insert x₀ U) x₀
          (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          hinv0 hyes hchain ⟨hSfin_card, hrec⟩
      · refine root_notFresh_shortChain hHyp hx₀v hx₀U hfresh ?_
        exact shortChain_of_badAtRes_case1 hHyp s v₀ l hl r (insert x₀ U) hU1_sub (by
          rw [Nat.add_mul, Nat.one_mul] at hbound; omega)

/-- **Case 2 Chain Construction (no partners)**:
`l ≤ (virtCircuitBadRoots H cal.T' v₀ u).card` implies `ShortChain ... cal.T'`. -/
lemma shortChain_of_virtBadRoots_case2
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (hnp : ∀ x y : Assign, ¬ arePartners H cal.hp D x y)
    (u : Assign → Bool) (v₀ : Res) (l : ℕ) (hl : l ≤ (virtCircuitBadRoots H cal.T' v₀ u).card) :
    ∀ (r : ℕ) (U : Finset Assign),
      U ⊆ sampleFinset u →
      U.card + r * cal.B ≤ l →
      ShortChain H cal D v₀ cal.T' r U u
  | 0, _, hUu, _ => hUu
  | r + 1, U, hUu, hbound => by
      classical
      have haug_eq : augConflicts H cal.hp D = H.conflicts := by
        refine augConflicts_eq_of_no_partners H cal.hp D ?_
        intro j hj2 hjl x y hne
        by_contra hgt
        exact hnp x y ⟨hne, j, Finset.mem_Ico.2 ⟨hj2, hjl⟩, lt_of_not_ge hgt⟩
      have hB_pos := one_le_B cal
      have hUlt : U.card < (virtCircuitBadRoots H cal.T' v₀ u).card := by
        have : 1 ≤ (r + 1) * cal.B := Nat.mul_pos (by omega) hB_pos
        omega
      have hne : (virtCircuitBadRoots H cal.T' v₀ u \ U).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact absurd (Finset.card_le_card hemp) (by omega)
      rcases hne with ⟨x₀, hx₀mem⟩
      rw [Finset.mem_sdiff, virtCircuitBadRoots, Finset.mem_filter] at hx₀mem
      rcases hx₀mem with ⟨⟨hx₀v, hx₀true, hkind⟩, hx₀U⟩
      have hx₀u : x₀ ∈ sampleFinset u := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀true⟩
      have hU1_sub : insert x₀ U ⊆ sampleFinset u := Finset.insert_subset_iff.2 ⟨hx₀u, hUu⟩
      have hU1_card : (insert x₀ U).card = U.card + 1 := Finset.card_insert_of_notMem hx₀U
      by_cases hfresh : IsFreshResStep H (augConflicts H cal.hp D) U v₀ x₀
      · have hfresh_orig : IsFreshResStep H H.conflicts U v₀ x₀ := haug_eq ▸ hfresh
        rcases hkind with ⟨_, σ, hσ_cyc, hσ_len⟩ | ⟨h₀, hh₀orig, hh₀sub, hx₀h₀, σ, hσ_cyc, hσ_len⟩
        · -- Kind A: short cycle through `Sum.inl x₀`
          obtain ⟨steps, hlen, hchain, hy_sup, hf_sup⟩ := bipartite_walk_decompose σ
          have h3 : 3 ≤ σ.length := hσ_cyc.three_le_length
          have hm_mem : steps.length ∈ Finset.Icc 2 (cal.T' / 2) := by
            rw [Finset.mem_Icc]; omega
          have hsteps_sub : ∀ st ∈ steps, stepAdd st ⊆ sampleFinset u :=
            fun st hst => (mem_snd_of_mem_steps H _ steps hchain hst).2.2.1
          have hsteps_card : ∀ st ∈ steps, (stepAdd st).card ≤ cal.hp.ℓ := by
            intro st hst
            rcases st with ⟨f, z'⟩
            cases f with
            | inl _ => simp [stepAdd]; have := cal.hp.hℓ; omega
            | inr C =>
                have hCorig := (mem_snd_of_mem_steps H _ steps hchain hst).2.2.2 C rfl
                exact (hHyp.C1_matching C hCorig.1).2.2
          let S_fin := finalSet (insert x₀ U) steps
          have hSfin_sub : S_fin ⊆ sampleFinset u := finalSet_subset_of_steps steps hU1_sub hsteps_sub
          have hSfin_card : S_fin.card ≤ U.card + cal.B := by
            have h1 := card_finalSet_le steps (insert x₀ U) hsteps_card
            have h2 := one_add_half_mul_ell_le_B cal (Finset.mem_Icc.1 hm_mem).2
            dsimp [S_fin]; omega
          have hyes : HasCycleAt (incGraph H H.conflicts S_fin) (Sum.inl x₀) := by
            refine incGraph_hasCycleAt_of_avoid H _ hσ_cyc ?_ ?_
            · intro y hy
              rcases hy_sup y hy with rfl | ⟨st, hst, rfl⟩
              · exact subset_finalSet steps _ (Finset.mem_insert_self _ _)
              · have hm := (mem_snd_of_mem_steps H _ steps hchain hst).2.1
                refine stepAdd_subset_finalSet steps _ hst ?_
                rcases st with ⟨f, z'⟩
                cases f with
                | inl _ => simp [stepAdd]
                | inr C => exact hm.2.2.2
            · intro C hC
              rcases hf_sup (Sum.inr C) hC with ⟨st, hst, hfst⟩
              rcases st with ⟨f, z'⟩
              dsimp only at hfst; subst hfst
              exact stepAdd_subset_finalSet steps _ hst
          have hno0 := not_hasCycleAt_of_fresh_root_case2 hx₀U hfresh_orig
          have hrec : ShortChain H cal D v₀ cal.T' r S_fin u :=
            shortChain_of_virtBadRoots_case2 hHyp hnp u v₀ l hl r S_fin hSfin_sub (by
              rw [Nat.add_mul, Nat.one_mul] at hbound; omega)
          simp only [ShortChain]
          refine Or.inr <| Or.inr <| Or.inr ⟨x₀, hx₀v, hx₀U, steps.length, hm_mem, ?_⟩
          exact attachProp_true_of_break_case2 hHyp hnp
            (fun S' u' => S'.card ≤ U.card + cal.B ∧ ShortChain H cal D v₀ cal.T' r S' u')
            (sampleFinset u) u (Sum.inl x₀) steps (insert x₀ U) x₀
            (Finset.mem_insert_self _ _) hno0 hyes hchain ⟨hSfin_card, hrec⟩
        · -- Kind B: short cycle through conflict factor `Sum.inr (Sum.inr h₀)` with `x₀ ∈ h₀`
          obtain ⟨z₁, rest, hz₁h₀, hlen, hchain_all, hy_sup, hC_sup⟩ :=
            bipartite_factor_cycle_decompose hx₀u hh₀orig hh₀sub hx₀h₀ hσ_cyc
          have h3 : 3 ≤ σ.length := hσ_cyc.three_le_length
          have hm_mem : rest.length + 1 ∈ Finset.Icc 2 (cal.T' / 2) := by
            rw [Finset.mem_Icc]; omega
          have hrest : IsBipartiteChain (incGraph H H.conflicts (sampleFinset u)) z₁ rest :=
            hchain_all.2.2
          have hrest_sub : ∀ st ∈ rest, stepAdd st ⊆ sampleFinset u :=
            fun st hst => (mem_snd_of_mem_steps H _ rest hrest hst).2.2.1
          have hrest_card : ∀ st ∈ rest, (stepAdd st).card ≤ cal.hp.ℓ := by
            intro st hst
            rcases st with ⟨f, z'⟩
            cases f with
            | inl _ => simp [stepAdd]; have := cal.hp.hℓ; omega
            | inr C =>
                have hCorig := (mem_snd_of_mem_steps H _ rest hrest hst).2.2.2 C rfl
                exact (hHyp.C1_matching C hCorig.1).2.2
          let U₂ := insert x₀ U ∪ h₀
          let S_fin := finalSet U₂ rest
          have hU₂_sub : U₂ ⊆ sampleFinset u := Finset.union_subset hU1_sub hh₀sub
          have hSfin_sub : S_fin ⊆ sampleFinset u := finalSet_subset_of_steps rest hU₂_sub hrest_sub
          have hSfin_card : S_fin.card ≤ U.card + cal.B := by
            have h1 := card_finalSet_le rest U₂ hrest_card
            have hU₂_card : U₂.card ≤ U.card + 1 + cal.hp.ℓ := by
              have hc := Finset.card_union_le (insert x₀ U) h₀
              have hh₀c := (hHyp.C1_matching h₀ hh₀orig).2.2
              dsimp only [U₂]
              omega
            have h2 := one_add_half_mul_ell_le_B cal (Finset.mem_Icc.1 hm_mem).2
            rw [Nat.add_mul, Nat.one_mul] at h2
            dsimp [S_fin]; omega
          have hyes : HasCycleAt (incGraph H H.conflicts S_fin) (Sum.inr (Sum.inr h₀)) := by
            refine incGraph_hasCycleAt_of_avoid H _ hσ_cyc ?_ ?_
            · intro y hy
              rcases hy_sup y hy with rfl | ⟨st, hst, rfl⟩
              · exact subset_finalSet rest U₂ (Finset.mem_union_right _ hz₁h₀)
              · have hm := (mem_snd_of_mem_steps H _ rest hrest hst).2.1
                refine stepAdd_subset_finalSet rest U₂ hst ?_
                rcases st with ⟨f, z'⟩
                cases f with
                | inl _ => simp [stepAdd]
                | inr C => exact hm.2.2.2
            · intro C hC
              rcases hC_sup C hC with rfl | ⟨st, hst, hfst⟩
              · exact Finset.subset_union_right.trans (subset_finalSet rest U₂)
              · rcases st with ⟨f, z'⟩
                dsimp only at hfst; subst hfst
                exact stepAdd_subset_finalSet rest U₂ hst
          have hrec : ShortChain H cal D v₀ cal.T' r S_fin u :=
            shortChain_of_virtBadRoots_case2 hHyp hnp u v₀ l hl r S_fin hSfin_sub (by
              rw [Nat.add_mul, Nat.one_mul] at hbound; omega)
          simp only [ShortChain]
          refine Or.inr <| Or.inr <| Or.inr ⟨x₀, hx₀v, hx₀U, rest.length + 1, hm_mem, ?_⟩
          exact attachProp_true_of_factor_cycle_case2 hHyp hnp
            (fun S' u' => S'.card ≤ U.card + cal.B ∧ ShortChain H cal D v₀ cal.T' r S' u')
            (sampleFinset u) u hfresh_orig hh₀orig hx₀h₀ hz₁h₀ rest hyes hrest ⟨hSfin_card, hrec⟩
      · refine root_notFresh_shortChain hHyp hx₀v hx₀U hfresh ?_
        exact shortChain_of_virtBadRoots_case2 hHyp hnp u v₀ l hl r (insert x₀ U) hU1_sub (by
          rw [Nat.add_mul, Nat.one_mul] at hbound; omega)

end ShortChainDef

section ChainTailBounds

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Total constant factor per single witness step. -/
noncomputable def cStepTotal (cal : MetaCalendar) : ℝ :=
  (cal.hp.s : ℝ) + 1 + (cal.hp.ℓ : ℝ) ^ 2 + (cal.T' : ℝ) * (cBranch cal.hp) ^ (cal.T' / 2)

private lemma cStepTotal_pos (cal : MetaCalendar) : 0 < cStepTotal cal := by
  unfold cStepTotal
  have := cBranch_pos cal.hp
  positivity

/-- Eventually one witness step costs at most `D ^ (-β / 5)` for any `Rπ ≤ 2 * d`. -/
lemma witness_single_step_bound (cal : MetaCalendar) :
    ∃ D_wit : ℕ, 1 ≤ D_wit ∧ ∀ D : ℕ, D_wit ≤ D →
      let M : ℝ := (D : ℝ) ^ cal.θ₀ + (cal.B : ℝ) + 3
      cStepTotal cal * M ^ cal.A * (2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3)) ≤
        (D : ℝ) ^ (-(cal.hp.β / 5)) := by
  have hθ : 0 < cal.θ₀ := cal.θ₀_pos
  have hexp : (cal.A : ℝ) * cal.θ₀ + (cal.B : ℝ) * cal.ν < cal.hp.β / 12 :=
    cal.A_θ₀_add_B_ν_lt
  have hβ20 : 0 < cal.hp.β / 20 := div_pos cal.hp.hβ0 (by norm_num)
  let K0 : ℝ := cStepTotal cal * (2 : ℝ) ^ cal.A * (2 : ℝ) ^ cal.B
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_rpow_ge ((cal.B : ℝ) + 3) cal.θ₀ hθ
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_rpow_ge K0 (cal.hp.β / 20) hβ20
  refine ⟨max 2 (max N₁ N₂), by omega, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hB3 : (cal.B : ℝ) + 3 ≤ (D : ℝ) ^ cal.θ₀ := hN₁ D (by omega)
  have hK0 : K0 ≤ (D : ℝ) ^ (cal.hp.β / 20) := hN₂ D (by omega)
  let M : ℝ := (D : ℝ) ^ cal.θ₀ + (cal.B : ℝ) + 3
  have hM_le : M ≤ 2 * (D : ℝ) ^ cal.θ₀ := by dsimp [M]; linarith
  have hd_le : 2 * (cal.d D : ℝ) ≤ 2 * (D : ℝ) ^ cal.ν := by
    have := d_le_rpow_ν cal D; linarith
  have hpowM : M ^ cal.A ≤ (2 * (D : ℝ) ^ cal.θ₀) ^ cal.A :=
    pow_le_pow_left₀ (by dsimp [M]; positivity) hM_le cal.A
  have hpowd : (2 * (cal.d D : ℝ)) ^ cal.B ≤ (2 * (D : ℝ) ^ cal.ν) ^ cal.B :=
    pow_le_pow_left₀ (by positivity) hd_le cal.B
  have hrwA : ((D : ℝ) ^ cal.θ₀) ^ cal.A = (D : ℝ) ^ ((cal.A : ℝ) * cal.θ₀) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, mul_comm]
  have hrwB : ((D : ℝ) ^ cal.ν) ^ cal.B = (D : ℝ) ^ ((cal.B : ℝ) * cal.ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, mul_comm]
  have hprod_exp :
      (D : ℝ) ^ ((cal.A : ℝ) * cal.θ₀) * (D : ℝ) ^ ((cal.B : ℝ) * cal.ν) *
        (D : ℝ) ^ (-(cal.hp.β / 3)) ≤ (D : ℝ) ^ (-(cal.hp.β / 4)) := by
    rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]
    exact Real.rpow_le_rpow_of_exponent_le hD1R (by linarith)
  have hcomb : (D : ℝ) ^ (cal.hp.β / 20) * (D : ℝ) ^ (-(cal.hp.β / 4)) =
      (D : ℝ) ^ (-(cal.hp.β / 5)) := by
    rw [← Real.rpow_add hDpos]
    congr 1; ring
  have hC0 := cStepTotal_pos cal
  calc
    cStepTotal cal * M ^ cal.A * (2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3))
        ≤ cStepTotal cal * (2 * (D : ℝ) ^ cal.θ₀) ^ cal.A * (2 * (D : ℝ) ^ cal.ν) ^ cal.B *
            (D : ℝ) ^ (-(cal.hp.β / 3)) := by gcongr
    _ = K0 * ((D : ℝ) ^ ((cal.A : ℝ) * cal.θ₀) * (D : ℝ) ^ ((cal.B : ℝ) * cal.ν) *
          (D : ℝ) ^ (-(cal.hp.β / 3))) := by
        rw [mul_pow, mul_pow, hrwA, hrwB]; dsimp [K0]; ring
    _ ≤ (D : ℝ) ^ (cal.hp.β / 20) * (D : ℝ) ^ (-(cal.hp.β / 4)) :=
        mul_le_mul hK0 hprod_exp (by positivity) (by positivity)
    _ = (D : ℝ) ^ (-(cal.hp.β / 5)) := hcomb

private lemma probOf_biUnion_bound' {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (E : ι → Set Ω) {C B : ℝ}
    (hcard : (s.card : ℝ) ≤ C) (hB0 : 0 ≤ B) (hB : ∀ i ∈ s, μ.probOf (E i) ≤ B) :
    μ.probOf (⋃ i ∈ s, E i) ≤ C * B := by
  calc
    μ.probOf (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.probOf (E i) := μ.probOf_biUnion_le s E
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * B := mul_le_mul_of_nonneg_right hcard hB0

private lemma probOf_and_le' {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (P : Prop) (Q : Ω → Prop) {B : ℝ} (hB0 : 0 ≤ B) (h : P → μ.probOf {u | Q u} ≤ B) :
    μ.probOf {u | P ∧ Q u} ≤ B := by
  by_cases hP : P
  · exact (μ.probOf_mono (fun _ hu => hu.2)).trans (h hP)
  · have hemp : {u : Ω | P ∧ Q u} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun hu => hP hu.1
    rw [hemp, μ.probOf_empty]; exact hB0

/-- **Unified `ShortChain` Probability Bound** for any independent Bernoulli product with
coordinate marginals `q x ≤ π`, where `1 ≤ Q * π ≤ 2 * cal.d D` and `len ≤ cal.T'`. -/
lemma probOf_shortChain_le
    {H : MatchingHostSpec Res Assign} {cal : MetaCalendar} {D Q : ℕ}
    (hD : 1 ≤ D) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    (hpart_le : ∀ x : Assign, ((partnersOf H cal.hp D x).card : ℝ) ≤ (D : ℝ) ^ (1 - cal.hp.β / 2) / 3)
    (haug_C2 : ∀ j ∈ Finset.Icc 2 cal.hp.ℓ, ∀ x : Assign,
      (confDegIn (augConflicts H cal.hp D) Finset.univ j x : ℝ) ≤ (cal.hp.Γ + 1) * (D : ℝ) ^ (j - 1))
    (haug_C4 : ∀ x : Assign, ∀ v : Res,
      (((augPairNbrs H cal.hp D x).filter (fun y => v ∈ H.res y)).card : ℝ) ≤ (D : ℝ) ^ (1 - cal.hp.β / 2))
    (haug_C5 : ∀ x y : Assign, x ≠ y →
      ((augPairNbrs H cal.hp D x ∩ augPairNbrs H cal.hp D y).card : ℝ) ≤ (D : ℝ) ^ (1 - cal.hp.β / 2))
    (q : Assign → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {π : ℝ} (hπ0 : 0 ≤ π) (hqπ : ∀ x, q x ≤ π)
    (hRπ1 : 1 ≤ (Q : ℝ) * π) (hRπ2d : (Q : ℝ) * π ≤ 2 * (cal.d D : ℝ))
    (v₀ : Res) (len : ℕ) (hlen : len ≤ cal.T') (l : ℕ) (hl_le : (l : ℝ) ≤ (D : ℝ) ^ cal.θ₀)
    (hstep : let M : ℝ := (D : ℝ) ^ cal.θ₀ + (cal.B : ℝ) + 3
      cStepTotal cal * M ^ cal.A * (2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3)) ≤
        (D : ℝ) ^ (-(cal.hp.β / 5))) :
    ∀ (r : ℕ) (U : Finset Assign),
      U.card + r * cal.B ≤ l →
      (prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)).probOf
          {u | ShortChain H cal D v₀ len r U u} ≤
        π ^ U.card * ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ r := by
  classical
  let μ := prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)
  let Rπ : ℝ := (Q : ℝ) * π
  let M : ℝ := (D : ℝ) ^ cal.θ₀ + (cal.B : ℝ) + 3
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (D : ℝ) ^ cal.θ₀ := Real.rpow_nonneg hDpos.le _
    dsimp [M]; linarith
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hRπ0 : 0 ≤ Rπ := le_trans zero_le_one hRπ1
  have hBpos := one_le_B cal
  have hℓ2 := cal.hp.hℓ
  have hℓ_le_A : cal.hp.ℓ ≤ cal.A := by
    unfold MetaCalendar.A; nlinarith
  have h1_le_B : 1 ≤ cal.B := hBpos
  have hcB1 : 1 ≤ cBranch cal.hp := one_le_cBranch cal.hp
  have hDπ1_β : (D : ℝ) ^ (1 - cal.hp.β) * π ≤ Rπ * (D : ℝ) ^ (-(cal.hp.β / 3)) := by
    have hsplit : (D : ℝ) ^ (1 - cal.hp.β) = (D : ℝ) * (D : ℝ) ^ (-cal.hp.β) := by
      rw [sub_eq_add_neg, Real.rpow_add hDpos, Real.rpow_one]
    have hDβ : (D : ℝ) ^ (-cal.hp.β) ≤ (D : ℝ) ^ (-(cal.hp.β / 3)) :=
      Real.rpow_le_rpow_of_exponent_le hD1R (by linarith [cal.hp.hβ0])
    have hDπ : (D : ℝ) * π ≤ Rπ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hHyp.H1_Q_ge) hπ0
    calc
      (D : ℝ) ^ (1 - cal.hp.β) * π = ((D : ℝ) * π) * (D : ℝ) ^ (-cal.hp.β) := by rw [hsplit]; ring
      _ ≤ Rπ * (D : ℝ) ^ (-(cal.hp.β / 3)) :=
          mul_le_mul hDπ hDβ (Real.rpow_nonneg hDpos.le _) hRπ0
  have hDπ1_β2 : (D : ℝ) ^ (1 - cal.hp.β / 2) * π ≤ Rπ * (D : ℝ) ^ (-(cal.hp.β / 3)) := by
    have hsplit : (D : ℝ) ^ (1 - cal.hp.β / 2) = (D : ℝ) * (D : ℝ) ^ (-(cal.hp.β / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hDpos, Real.rpow_one]
    have hDβ : (D : ℝ) ^ (-(cal.hp.β / 2)) ≤ (D : ℝ) ^ (-(cal.hp.β / 3)) :=
      Real.rpow_le_rpow_of_exponent_le hD1R (by linarith [cal.hp.hβ0])
    have hDπ : (D : ℝ) * π ≤ Rπ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hHyp.H1_Q_ge) hπ0
    calc
      (D : ℝ) ^ (1 - cal.hp.β / 2) * π = ((D : ℝ) * π) * (D : ℝ) ^ (-(cal.hp.β / 2)) := by rw [hsplit]; ring
      _ ≤ Rπ * (D : ℝ) ^ (-(cal.hp.β / 3)) :=
          mul_le_mul hDπ hDβ (Real.rpow_nonneg hDpos.le _) hRπ0
  intro r
  induction r with
  | zero =>
      intro U _
      simp only [ShortChain, pow_zero, mul_one]
      exact bernoulliProd_probOf_subset_le q hq0 hq1 hqπ U
  | succ r ih =>
      intro U hbound
      have hU_le_l : U.card ≤ l := by
        have : 1 ≤ (r + 1) * cal.B := Nat.mul_pos (by omega) hBpos
        omega
      have hUM : (U.card : ℝ) ≤ M := by
        have hUR : (U.card : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hU_le_l
        dsimp [M]; linarith
      let Ψ : ℝ := ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ r
      have hΨ0 : 0 ≤ Ψ := by positivity
      let unitR : ℝ := M ^ cal.A * (2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3)) * (π ^ U.card * Ψ)
      have hRπ_le_2dB : Rπ ≤ (2 * (cal.d D : ℝ)) ^ cal.B := by
        have h2d1 : 1 ≤ 2 * (cal.d D : ℝ) := hRπ1.trans hRπ2d
        exact hRπ2d.trans (by simpa using pow_le_pow_right₀ h2d1 h1_le_B)
      have hih_ins : ∀ x₀ : Assign, x₀ ∉ U →
          μ.probOf {u | ShortChain H cal D v₀ len r (insert x₀ U) u} ≤ π * (π ^ U.card * Ψ) := by
        intro x₀ hx₀U
        have hc : (insert x₀ U).card = U.card + 1 := Finset.card_insert_of_notMem hx₀U
        have hb' : (insert x₀ U).card + r * cal.B ≤ l := by
          rw [Nat.add_mul, Nat.one_mul] at hbound; omega
        have h := ih (insert x₀ U) hb'
        rw [hc, pow_succ] at h
        exact h.trans_eq (by ring)
      have hπUΨ0 : 0 ≤ π * (π ^ U.card * Ψ) := by positivity
      let Cont := fun S' u' => S'.card ≤ U.card + cal.B ∧ ShortChain H cal D v₀ len r S' u'
      let ER1 := {u | ∃ w ∈ usedRes H U, w ≠ v₀ ∧ ∃ x₀ ∈ H.assignsAt v₀, x₀ ∉ U ∧ w ∈ H.res x₀ ∧
        ShortChain H cal D v₀ len r (insert x₀ U) u}
      let ER2 := {u | ∃ w ∈ U, ∃ x₀ ∈ augPairNbrs H cal.hp D w, x₀ ∉ U ∧ v₀ ∈ H.res x₀ ∧
        ShortChain H cal D v₀ len r (insert x₀ U) u}
      let ER3 := {u | ∃ j ∈ Finset.Icc 3 cal.hp.ℓ, ∃ P ∈ U.powersetCard (j - 1),
        ∃ C ∈ H.conflictsOfSize j, P ⊆ C ∧ ∃ x₀ ∈ C, x₀ ∉ U ∧
          ShortChain H cal D v₀ len r (insert x₀ U) u}
      let ER4 := {u | ∃ x₀ ∈ H.assignsAt v₀, x₀ ∉ U ∧ ∃ m ∈ Finset.Icc 2 (len / 2),
        AttachProp H cal.hp D Cont (insert x₀ U) x₀ m true u}
      have hER1 : μ.probOf ER1 ≤ (cal.hp.s : ℝ) * unitR := by
        have hsub : ER1 ⊆ ⋃ w ∈ (usedRes H U).filter (· ≠ v₀),
            ⋃ x₀ ∈ Finset.univ.filter (fun z => v₀ ∈ H.res z ∧ w ∈ H.res z),
              {u | x₀ ∉ U ∧ ShortChain H cal D v₀ len r (insert x₀ U) u} := by
          intro u ⟨w, hw, hwv, x₀, hx₀v, hx₀U, hwx₀, hrec⟩
          exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hw, hwv⟩)
            (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx₀v).2, hwx₀⟩)
              ⟨hx₀U, hrec⟩)
        have hwcard : (((usedRes H U).filter (· ≠ v₀)).card : ℝ) ≤ (cal.hp.s : ℝ) * M := by
          have h1 : (((usedRes H U).filter (· ≠ v₀)).card : ℝ) ≤ ((usedRes H U).card : ℝ) :=
            Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))
          have h2 : ((usedRes H U).card : ℝ) ≤ (cal.hp.s : ℝ) * (U.card : ℝ) := by
            exact_mod_cast card_usedRes_le hHyp U
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hUM (Nat.cast_nonneg _)))
        refine le_trans (b := ((cal.hp.s : ℝ) * M) * ((D : ℝ) ^ (1 - cal.hp.β) * (π * (π ^ U.card * Ψ)))) ?_ ?_
        · refine (μ.probOf_mono hsub).trans
            (probOf_biUnion_bound' μ ((usedRes H U).filter (· ≠ v₀)) _ hwcard (by positivity) fun w hw => ?_)
          have hwv : v₀ ≠ w := (Finset.mem_filter.1 hw).2.symm
          refine probOf_biUnion_bound' μ (Finset.univ.filter (fun z => v₀ ∈ H.res z ∧ w ∈ H.res z)) _
            (hHyp.H2_codeg v₀ w hwv) hπUΨ0 fun x₀ _ => ?_
          exact probOf_and_le' μ _ _ hπUΨ0 (hih_ins x₀)
        · have hM_A : M ≤ M ^ cal.A := by
            simpa using pow_le_pow_right₀ hM1 (by omega : 1 ≤ cal.A)
          calc
            ((cal.hp.s : ℝ) * M) * ((D : ℝ) ^ (1 - cal.hp.β) * (π * (π ^ U.card * Ψ)))
                = (cal.hp.s : ℝ) * (M * ((D : ℝ) ^ (1 - cal.hp.β) * π) * (π ^ U.card * Ψ)) := by ring
            _ ≤ (cal.hp.s : ℝ) * (M ^ cal.A * (Rπ * (D : ℝ) ^ (-(cal.hp.β / 3))) * (π ^ U.card * Ψ)) := by gcongr
            _ ≤ (cal.hp.s : ℝ) * (M ^ cal.A * ((2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3))) * (π ^ U.card * Ψ)) := by gcongr
            _ = (cal.hp.s : ℝ) * unitR := by dsimp [unitR]; ring
      have hER2 : μ.probOf ER2 ≤ 1 * unitR := by
        have hsub : ER2 ⊆ ⋃ w ∈ U, ⋃ x₀ ∈ (augPairNbrs H cal.hp D w).filter (fun z => v₀ ∈ H.res z),
            {u | x₀ ∉ U ∧ ShortChain H cal D v₀ len r (insert x₀ U) u} := by
          intro u ⟨w, hw, x₀, hxn, hx₀U, hv₀x, hrec⟩
          exact Set.mem_biUnion hw (Set.mem_biUnion (Finset.mem_filter.2 ⟨hxn, hv₀x⟩) ⟨hx₀U, hrec⟩)
        refine le_trans (b := M * ((D : ℝ) ^ (1 - cal.hp.β / 2) * (π * (π ^ U.card * Ψ)))) ?_ ?_
        · refine (μ.probOf_mono hsub).trans
            (probOf_biUnion_bound' μ U _ hUM (by positivity) fun w _ => ?_)
          refine probOf_biUnion_bound' μ ((augPairNbrs H cal.hp D w).filter (fun z => v₀ ∈ H.res z)) _
            (haug_C4 w v₀) hπUΨ0 fun x₀ _ => ?_
          exact probOf_and_le' μ _ _ hπUΨ0 (hih_ins x₀)
        · have hM_A : M ≤ M ^ cal.A := by simpa using pow_le_pow_right₀ hM1 (by omega : 1 ≤ cal.A)
          calc
            M * ((D : ℝ) ^ (1 - cal.hp.β / 2) * (π * (π ^ U.card * Ψ)))
                = M * ((D : ℝ) ^ (1 - cal.hp.β / 2) * π) * (π ^ U.card * Ψ) := by ring
            _ ≤ M ^ cal.A * (Rπ * (D : ℝ) ^ (-(cal.hp.β / 3))) * (π ^ U.card * Ψ) := by gcongr
            _ ≤ M ^ cal.A * ((2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3))) * (π ^ U.card * Ψ) := by gcongr
            _ = 1 * unitR := by dsimp [unitR]; ring
      have hER3 : μ.probOf ER3 ≤ (cal.hp.ℓ : ℝ) ^ 2 * unitR := by
        have hsub : ER3 ⊆ ⋃ j ∈ Finset.Icc 3 cal.hp.ℓ, ⋃ P ∈ U.powersetCard (j - 1),
            ⋃ C ∈ (H.conflictsOfSize j).filter (fun C => P ⊆ C),
              ⋃ x₀ ∈ C, {u | x₀ ∉ U ∧ ShortChain H cal D v₀ len r (insert x₀ U) u} := by
          intro u ⟨j, hj, P, hP, C, hC, hPC, x₀, hx₀C, hx₀U, hrec⟩
          exact Set.mem_biUnion hj (Set.mem_biUnion hP
            (Set.mem_biUnion (Finset.mem_filter.2 ⟨hC, hPC⟩) (Set.mem_biUnion hx₀C ⟨hx₀U, hrec⟩)))
        have hIcc : ((Finset.Icc 3 cal.hp.ℓ).card : ℝ) ≤ (cal.hp.ℓ : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : cal.hp.ℓ + 1 - 3 ≤ cal.hp.ℓ)
        refine le_trans (b := (cal.hp.ℓ : ℝ) * (M ^ cal.hp.ℓ *
            ((D : ℝ) ^ (1 - cal.hp.β) * ((cal.hp.ℓ : ℝ) * (π * (π ^ U.card * Ψ)))))) ?_ ?_
        · refine (μ.probOf_mono hsub).trans
            (probOf_biUnion_bound' μ (Finset.Icc 3 cal.hp.ℓ) _ hIcc (by positivity) fun j hj => ?_)
          rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
          have hPcard : ((U.powersetCard (j - 1)).card : ℝ) ≤ M ^ cal.hp.ℓ := by
            have h1 : ((U.powersetCard (j - 1)).card : ℝ) ≤ (U.card : ℝ) ^ (j - 1) := by
              exact_mod_cast card_powersetCard_le_pow U (j - 1)
            exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hUM _).trans
              (pow_le_pow_right₀ hM1 (by omega)))
          refine probOf_biUnion_bound' μ (U.powersetCard (j - 1)) _ hPcard (by positivity) fun P hP => ?_
          have hc3 := hHyp.C3_multi_pin j (by omega) hjl (j - 1) (by omega) (by omega) P
            (Finset.mem_powersetCard.1 hP).2
          have hcast : (((j - (j - 1) : ℕ) : ℝ) - cal.hp.β) = 1 - cal.hp.β := by
            rw [show j - (j - 1) = 1 by omega]; norm_num
          rw [hcast] at hc3
          refine probOf_biUnion_bound' μ ((H.conflictsOfSize j).filter (fun C => P ⊆ C)) _ hc3
            (by positivity) fun C hC => ?_
          have hCc : (C.card : ℝ) ≤ (cal.hp.ℓ : ℝ) := by
            have hc := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
            exact_mod_cast (hc.le.trans hjl)
          refine probOf_biUnion_bound' μ C _ hCc hπUΨ0 fun x₀ _ => ?_
          exact probOf_and_le' μ _ _ hπUΨ0 (hih_ins x₀)
        · have hM_A : M ^ cal.hp.ℓ ≤ M ^ cal.A := pow_le_pow_right₀ hM1 hℓ_le_A
          calc
            (cal.hp.ℓ : ℝ) * (M ^ cal.hp.ℓ * ((D : ℝ) ^ (1 - cal.hp.β) * ((cal.hp.ℓ : ℝ) * (π * (π ^ U.card * Ψ)))))
                = (cal.hp.ℓ : ℝ) ^ 2 * (M ^ cal.hp.ℓ * ((D : ℝ) ^ (1 - cal.hp.β) * π) * (π ^ U.card * Ψ)) := by ring
            _ ≤ (cal.hp.ℓ : ℝ) ^ 2 * (M ^ cal.A * (Rπ * (D : ℝ) ^ (-(cal.hp.β / 3))) * (π ^ U.card * Ψ)) := by gcongr
            _ ≤ (cal.hp.ℓ : ℝ) ^ 2 * (M ^ cal.A * ((2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3))) * (π ^ U.card * Ψ)) := by gcongr
            _ = (cal.hp.ℓ : ℝ) ^ 2 * unitR := by dsimp [unitR]; ring
      have hER4 : μ.probOf ER4 ≤ ((cal.T' : ℝ) * (cBranch cal.hp) ^ (cal.T' / 2)) * unitR := by
        have hCont_bound : ∀ S' : Finset Assign, (S'.card : ℝ) ≤ M →
            μ.probOf {u | Cont S' u} ≤ π ^ S'.card * Ψ := by
          intro S' _
          refine probOf_and_le' μ _ _ (by positivity) fun hcard => ?_
          have hb' : S'.card + r * cal.B ≤ l := by rw [Nat.add_mul, Nat.one_mul] at hbound; omega
          exact ih S' hb'
        have hsub : ER4 ⊆ ⋃ x₀ ∈ H.assignsAt v₀, ⋃ m ∈ Finset.Icc 2 (len / 2),
            {u | x₀ ∉ U ∧ AttachProp H cal.hp D Cont (insert x₀ U) x₀ m true u} := by
          intro u ⟨x₀, hx₀v, hx₀U, m, hm, hA⟩
          exact Set.mem_biUnion hx₀v (Set.mem_biUnion hm ⟨hx₀U, hA⟩)
        have hIcc_le : ((Finset.Icc 2 (len / 2)).card : ℝ) ≤ (cal.T' : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : len / 2 + 1 - 2 ≤ cal.T')
        have hB1 : 1 ≤ cal.B := hBpos
        have hQcard : ((H.assignsAt v₀).card : ℝ) ≤ (Q : ℝ) := Nat.cast_le.2 (card_assignsAt_le_Q hHyp v₀)
        refine le_trans (b := (Q : ℝ) * ((cal.T' : ℝ) *
            ((cBranch cal.hp) ^ (cal.T' / 2) * M ^ cal.A * (2 * (cal.d D : ℝ)) ^ (cal.B - 1) *
              (D : ℝ) ^ (-(cal.hp.β / 3)) * (π * (π ^ U.card * Ψ))))) ?_ ?_
        · refine (μ.probOf_mono hsub).trans
            (probOf_biUnion_bound' μ (H.assignsAt v₀) _ hQcard (by positivity) fun x₀ _ => ?_)
          refine probOf_biUnion_bound' μ (Finset.Icc 2 (len / 2)) _ hIcc_le (by positivity) fun m hm => ?_
          have hm_T' : m ≤ cal.T' / 2 := (Finset.mem_Icc.1 hm).2.trans (Nat.div_le_div_right hlen)
          refine probOf_and_le' μ _ _ (by positivity) fun hx₀U => ?_
          have hcap : ((insert x₀ U).card : ℝ) + (m : ℝ) * (cal.hp.ℓ : ℝ) ≤ M := by
            have hc : (insert x₀ U).card = U.card + 1 := Finset.card_insert_of_notMem hx₀U
            have h1 := one_add_half_mul_ell_le_B cal hm_T'
            have hnat : (insert x₀ U).card + m * cal.hp.ℓ ≤ l + cal.B := by omega
            have hR : ((insert x₀ U).card : ℝ) + (m : ℝ) * (cal.hp.ℓ : ℝ) ≤ (l : ℝ) + (cal.B : ℝ) := by
              exact_mod_cast hnat
            dsimp [M]; linarith
          have hatt := probOf_attachProp_le hD hHyp hpart_le haug_C2 haug_C4 haug_C5
            μ hπ0 hRπ1 Cont M Ψ hM1 hΨ0 hCont_bound m (insert x₀ U) x₀ true
            (Finset.mem_insert_self _ _) hcap
          simp only [↓reduceIte] at hatt
          rw [Finset.card_insert_of_notMem hx₀U, pow_succ] at hatt
          have hℓm_A : cal.hp.ℓ * m ≤ cal.A := by
            unfold MetaCalendar.A
            have h1 : m ≤ cal.T' := hm_T'.trans (Nat.div_le_self _ _)
            nlinarith [cal.hp.hℓ]
          have hℓm_B1 : cal.hp.ℓ * m ≤ cal.B - 1 := by
            have h1 := one_add_half_mul_ell_le_B cal hm_T'
            rw [Nat.mul_comm] at h1
            omega
          have h2d1 : 1 ≤ 2 * (cal.d D : ℝ) := hRπ1.trans hRπ2d
          have h1 : (cBranch cal.hp) ^ m ≤ (cBranch cal.hp) ^ (cal.T' / 2) :=
            pow_le_pow_right₀ hcB1 hm_T'
          have h2 : (M ^ cal.hp.ℓ) ^ m ≤ M ^ cal.A := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hM1 hℓm_A
          have h3 : (Rπ ^ cal.hp.ℓ) ^ m ≤ (2 * (cal.d D : ℝ)) ^ (cal.B - 1) := by
            rw [← pow_mul]
            exact (pow_le_pow_left₀ hRπ0 hRπ2d _).trans (pow_le_pow_right₀ h2d1 hℓm_B1)
          rw [mul_pow, mul_pow] at hatt
          calc
            μ.probOf {u | AttachProp H cal.hp D Cont (insert x₀ U) x₀ m true u}
                ≤ (cBranch cal.hp) ^ m * (M ^ cal.hp.ℓ) ^ m * (Rπ ^ cal.hp.ℓ) ^ m *
                    (D : ℝ) ^ (-(cal.hp.β / 3)) * (π * (π ^ U.card * Ψ)) :=
                  hatt.trans_eq (by dsimp [Rπ]; ring)
            _ ≤ (cBranch cal.hp) ^ (cal.T' / 2) * M ^ cal.A * (2 * (cal.d D : ℝ)) ^ (cal.B - 1) *
                  (D : ℝ) ^ (-(cal.hp.β / 3)) * (π * (π ^ U.card * Ψ)) := by gcongr
        · have h2dB : (2 * (cal.d D : ℝ)) * (2 * (cal.d D : ℝ)) ^ (cal.B - 1) =
              (2 * (cal.d D : ℝ)) ^ cal.B := by
            rw [← pow_succ', show cal.B - 1 + 1 = cal.B by omega]
          calc
            (Q : ℝ) * ((cal.T' : ℝ) * ((cBranch cal.hp) ^ (cal.T' / 2) * M ^ cal.A *
                (2 * (cal.d D : ℝ)) ^ (cal.B - 1) * (D : ℝ) ^ (-(cal.hp.β / 3)) * (π * (π ^ U.card * Ψ))))
                = (cal.T' : ℝ) * (cBranch cal.hp) ^ (cal.T' / 2) * M ^ cal.A *
                  (Rπ * (2 * (cal.d D : ℝ)) ^ (cal.B - 1)) * (D : ℝ) ^ (-(cal.hp.β / 3)) * (π ^ U.card * Ψ) := by
                  dsimp [Rπ]; ring
            _ ≤ (cal.T' : ℝ) * (cBranch cal.hp) ^ (cal.T' / 2) * M ^ cal.A *
                  ((2 * (cal.d D : ℝ)) * (2 * (cal.d D : ℝ)) ^ (cal.B - 1)) *
                  (D : ℝ) ^ (-(cal.hp.β / 3)) * (π ^ U.card * Ψ) := by gcongr
            _ = ((cal.T' : ℝ) * (cBranch cal.hp) ^ (cal.T' / 2)) * unitR := by
                  rw [h2dB]; dsimp [unitR]; ring
      have hsplit : {u | ShortChain H cal D v₀ len (r + 1) U u} ⊆ ER1 ∪ (ER2 ∪ (ER3 ∪ ER4)) :=
        fun _ hu => hu
      have hcomb : μ.probOf {u | ShortChain H cal D v₀ len (r + 1) U u} ≤ cStepTotal cal * unitR := by
        have hm := μ.probOf_mono hsplit
        have hle := hm.trans ((μ.probOf_union_le ER1 _).trans (add_le_add hER1
          ((μ.probOf_union_le ER2 _).trans (add_le_add hER2
            ((μ.probOf_union_le ER3 ER4).trans (add_le_add hER3 hER4))))))
        refine hle.trans_eq ?_
        unfold cStepTotal; ring
      calc
        μ.probOf {u | ShortChain H cal D v₀ len (r + 1) U u}
            ≤ (cStepTotal cal * M ^ cal.A * (2 * (cal.d D : ℝ)) ^ cal.B * (D : ℝ) ^ (-(cal.hp.β / 3))) *
                (π ^ U.card * Ψ) := hcomb.trans_eq (by dsimp [unitR]; ring)
        _ ≤ (D : ℝ) ^ (-(cal.hp.β / 5)) * (π ^ U.card * Ψ) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = π ^ U.card * ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ (r + 1) := by
              dsimp [Ψ]; rw [pow_succ']; ring

/-- Helper converting `((D : ℝ) ^ (-β/5)) ^ k` (for `k = ⌊D^θ₀⌋ / B`) into `exp(- D^(θ₀/2))`. -/
private lemma chain_pow_le_exp (cal : MetaCalendar) :
    ∃ D_exp : ℕ, 1 ≤ D_exp ∧ ∀ D : ℕ, D_exp ≤ D →
      let l := Nat.floor ((D : ℝ) ^ cal.θ₀)
      let k := l / cal.B
      ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ k ≤ Real.exp (- (D : ℝ) ^ (cal.θ₀ / 2)) := by
  have hθ := cal.θ₀_pos
  have hθ2 : 0 < cal.θ₀ / 2 := half_pos hθ
  have hβ5 : 0 < cal.hp.β / 5 := div_pos cal.hp.hβ0 (by norm_num)
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_rpow_ge (2 : ℝ) cal.θ₀ hθ
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_rpow_ge (2 * (cal.B : ℝ)) cal.θ₀ hθ
  obtain ⟨N₃, _, hN₃⟩ := exists_nat_rpow_ge (20 * (cal.B : ℝ) / cal.hp.β) (cal.θ₀ / 2) hθ2
  let N_log : ℕ := Nat.ceil (Real.exp 1) + 1
  refine ⟨max 2 (max N_log (max (max N₁ N₂) N₃)), by omega, fun D hD => ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hBpos := one_le_B cal
  have hBposR : (0 : ℝ) < (cal.B : ℝ) := by exact_mod_cast hBpos
  let l := Nat.floor ((D : ℝ) ^ cal.θ₀)
  let k := l / cal.B
  have h2_le : (2 : ℝ) ≤ (D : ℝ) ^ cal.θ₀ := hN₁ D (by omega)
  have h2B_le : 2 * (cal.B : ℝ) ≤ (D : ℝ) ^ cal.θ₀ := hN₂ D (by omega)
  have hN3_le : 20 * (cal.B : ℝ) / cal.hp.β ≤ (D : ℝ) ^ (cal.θ₀ / 2) := hN₃ D (by omega)
  have hl_gt : (D : ℝ) ^ cal.θ₀ / 2 ≤ (l : ℝ) := by
    have := Nat.lt_floor_add_one ((D : ℝ) ^ cal.θ₀); linarith
  have hB_le_l : cal.B ≤ l := by
    have : (cal.B : ℝ) ≤ (l : ℝ) := by linarith
    exact_mod_cast this
  have hk_pos : 1 ≤ k := Nat.div_pos hB_le_l hBpos
  have hl_lt : l < (k + 1) * cal.B := by
    simpa [k, mul_comm] using Nat.lt_mul_div_succ l hBpos
  have hl_le_2kB : l ≤ 2 * k * cal.B := by
    have : (k + 1) * cal.B ≤ (2 * k) * cal.B := Nat.mul_le_mul_right cal.B (by omega)
    omega
  have hk_ge : (D : ℝ) ^ cal.θ₀ / (4 * (cal.B : ℝ)) ≤ (k : ℝ) := by
    have hlR : (l : ℝ) ≤ 2 * (k : ℝ) * (cal.B : ℝ) := by exact_mod_cast hl_le_2kB
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hDθ_split : (D : ℝ) ^ cal.θ₀ = (D : ℝ) ^ (cal.θ₀ / 2) * (D : ℝ) ^ (cal.θ₀ / 2) := by
    rw [← Real.rpow_add hDpos]; congr 1; ring
  have hk_β5 : (D : ℝ) ^ (cal.θ₀ / 2) ≤ (cal.hp.β / 5) * (k : ℝ) := by
    have h1 : (D : ℝ) ^ (cal.θ₀ / 2) ≤ (cal.hp.β / (20 * (cal.B : ℝ))) * (D : ℝ) ^ cal.θ₀ := by
      rw [hDθ_split]
      have hmul := mul_le_mul_of_nonneg_right hN3_le (Real.rpow_nonneg hDpos.le (cal.θ₀ / 2))
      have hβpos := cal.hp.hβ0
      have hne : (20 * (cal.B : ℝ)) ≠ 0 := by positivity
      have hcoef : (cal.hp.β / (20 * (cal.B : ℝ))) * (20 * (cal.B : ℝ) / cal.hp.β) = 1 := by
        field_simp [hβpos.ne', hne]
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ cal.hp.β / (20 * (cal.B : ℝ)))
      calc
        (D : ℝ) ^ (cal.θ₀ / 2)
            = (cal.hp.β / (20 * (cal.B : ℝ))) * (20 * (cal.B : ℝ) / cal.hp.β * (D : ℝ) ^ (cal.θ₀ / 2)) := by
              rw [← mul_assoc, hcoef, one_mul]
        _ ≤ (cal.hp.β / (20 * (cal.B : ℝ))) * ((D : ℝ) ^ (cal.θ₀ / 2) * (D : ℝ) ^ (cal.θ₀ / 2)) := hmul2
    have h2 : (cal.hp.β / (20 * (cal.B : ℝ))) * (D : ℝ) ^ cal.θ₀ =
        (cal.hp.β / 5) * ((D : ℝ) ^ cal.θ₀ / (4 * (cal.B : ℝ))) := by ring
    have h3 := mul_le_mul_of_nonneg_left hk_ge hβ5.le
    linarith
  have hlog_ge : (1 : ℝ) ≤ Real.log (D : ℝ) := by
    have hexp_le : Real.exp 1 ≤ (D : ℝ) := by
      have hceil : Nat.ceil (Real.exp 1) ≤ D := by dsimp [N_log] at hD; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hpow_exp : ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ k =
      Real.exp (- ((cal.hp.β / 5) * (k : ℝ)) * Real.log (D : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, Real.rpow_def_of_pos hDpos]
    congr 1; ring
  change ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ k ≤ Real.exp (- (D : ℝ) ^ (cal.θ₀ / 2))
  rw [hpow_exp]
  refine Real.exp_le_exp.2 ?_
  have hmul : (D : ℝ) ^ (cal.θ₀ / 2) * 1 ≤ ((cal.hp.β / 5) * (k : ℝ)) * Real.log (D : ℝ) :=
    mul_le_mul hk_β5 hlog_ge zero_le_one (by positivity)
  linarith

/-- **Case 1 Short-Cycle Tail**: under `sampleDist`, at any resource `v`, the probability that
at least `⌊D^θ₀⌋` sampled assignments at `v` lie on short augmented circuits (`≤ cal.T`) is at
most `exp(- D ^ (cal.θ₀ / 2))`. -/
theorem shortIncCycle_tail_case1 (cal : MetaCalendar) :
    ∃ D_short : ℕ, ∃ hD_short : 1 ≤ D_short,
      ∀ (D Q : ℕ) (hD : D_short ≤ D),
        ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res]
          [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q) (v : Res),
          (sampleDist cal (hD_short.trans hD) hHyp.H1_Q_ge).probOf
            {s | Nat.floor ((D : ℝ) ^ cal.θ₀) ≤ (badAtRes H cal D s v).card} ≤
            Real.exp (- (D : ℝ) ^ (cal.θ₀ / 2)) := by
  obtain ⟨D_aug, hD_aug, haug⟩ := exists_D_aug cal.hp
  obtain ⟨D_wit, hD_wit, hwit⟩ := witness_single_step_bound cal
  obtain ⟨D_exp, hD_exp, hexp⟩ := chain_pow_le_exp cal
  let D₀ := max D_aug (max D_wit D_exp)
  have hD₀ : 1 ≤ D₀ := le_trans hD_aug (le_max_left _ _)
  refine ⟨D₀, hD₀, fun D Q hD Res Assign _ _ _ _ H hHyp v => ?_⟩
  have hD1 : 1 ≤ D := hD₀.trans hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by have := hHyp.H1_Q_ge; omega : 0 < Q)
  obtain ⟨hpart_le, haug_C2, haug_C4, haug_C5⟩ := haug D Q (le_trans (le_max_left _ _) hD) H hHyp
  let l := Nat.floor ((D : ℝ) ^ cal.θ₀)
  let k := l / cal.B
  have hk_bound : (∅ : Finset Assign).card + k * cal.B ≤ l := by
    simp only [Finset.card_empty, zero_add]
    exact Nat.div_mul_le_self l cal.B
  have hsub : {s : Assign → Bool | l ≤ (badAtRes H cal D s v).card} ⊆
      {s | ShortChain H cal D v cal.T k ∅ s} :=
    fun s hs => shortChain_of_badAtRes_case1 hHyp s v l hs k ∅ (Finset.empty_subset _) hk_bound
  have hQp : (Q : ℝ) * cal.pEdge D Q = (cal.d D : ℝ) := by
    unfold MetaCalendar.pEdge; rw [mul_div_cancel₀ _ hQpos.ne']
  have hRπ1 : 1 ≤ (Q : ℝ) * cal.pEdge D Q := by
    rw [hQp]; exact_mod_cast one_le_d cal hD1
  have hRπ2d : (Q : ℝ) * cal.pEdge D Q ≤ 2 * (cal.d D : ℝ) := by
    rw [hQp]; linarith [Nat.cast_nonneg (α := ℝ) (cal.d D)]
  have hchain := probOf_shortChain_le hD1 hHyp hpart_le haug_C2 haug_C4 haug_C5
    (fun _ => cal.pEdge D Q) (fun _ => cal.pEdge_nonneg D Q)
    (fun _ => cal.pEdge_le_one hD1 hHyp.H1_Q_ge)
    (cal.pEdge_nonneg D Q) (fun _ => le_rfl) hRπ1 hRπ2d
    v cal.T (T_le_T' cal) l (Nat.floor_le (Real.rpow_nonneg hDpos.le _))
    (hwit D (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD)) k ∅ hk_bound
  simp only [Finset.card_empty, pow_zero, one_mul] at hchain
  have hprob : (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
      {s | l ≤ (badAtRes H cal D s v).card} ≤ ((D : ℝ) ^ (-(cal.hp.β / 5))) ^ k :=
    ((sampleDist cal hD1 hHyp.H1_Q_ge).probOf_mono hsub).trans hchain
  exact hprob.trans (hexp D (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD))

/-- **`PruningPkg` Field 4 (`union_sample_circuit_tail`)**:
Lemma 2.1 Case 2 no-partner union-sample short-circuit tail for Theorem 1(c). -/
theorem union_sample_circuit_tail (cal : MetaCalendar) :
    ∃ κ_virt : ℝ, 0 < κ_virt ∧ ∃ D_virt : ℕ, 1 ≤ D_virt ∧
      ∀ (D Q : ℕ) (_hD : D_virt ≤ D),
        ∀ {Res Assign : Type} [Fintype Res] [DecidableEq Res]
          [Fintype Assign] [DecidableEq Assign]
          (H : MatchingHostSpec Res Assign) (_hHyp : H.SatisfiesHypotheses cal.hp D Q),
          H.conflictsOfSize 2 = ∅ →
          (∀ j : ℕ, 2 ≤ j → j < cal.hp.ℓ → ∀ x y : Assign, x ≠ y →
            ((H.link j x ∩ H.link j y).card : ℝ) ≤ (D : ℝ) ^ ((j : ℝ) - cal.hp.β / 3)) →
          ∀ (q : Assign → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
            (_hq2p : ∀ x, q x ≤ 2 * cal.pEdge D Q) (v : Res),
            (prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)).probOf
              {u | (cal.d D : ℝ) / 32 < ((virtCircuitBadRoots H cal.T' v u).card : ℝ)} ≤
              Real.exp (- (D : ℝ) ^ κ_virt) := by
  obtain ⟨D_aug, hD_aug, haug⟩ := exists_D_aug cal.hp
  obtain ⟨D_wit, hD_wit, hwit⟩ := witness_single_step_bound cal
  obtain ⟨D_exp, hD_exp, hexp⟩ := chain_pow_le_exp cal
  obtain ⟨D_d, _, hD_d⟩ := eventually_half_rpow_le_d cal
  have hdiff : 0 < cal.ν - cal.θ₀ := by linarith [cal.two_θ₀_lt_ν, cal.θ₀_pos]
  obtain ⟨D_32, _, hD_32⟩ := exists_nat_rpow_ge (64 : ℝ) (cal.ν - cal.θ₀) hdiff
  let D_virt := max D_aug (max D_wit (max D_exp (max D_d D_32)))
  have hD_virt : 1 ≤ D_virt := le_trans hD_aug (le_max_left _ _)
  refine ⟨cal.θ₀ / 2, half_pos cal.θ₀_pos, D_virt, hD_virt,
    fun D Q hD Res Assign _ _ _ _ H hHyp _hC2 hno_part q hq0 hq1 hq2p v => ?_⟩
  have hD1 : 1 ≤ D := hD_virt.trans hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by have := hHyp.H1_Q_ge; omega : 0 < Q)
  obtain ⟨hpart_le, haug_C2, haug_C4, haug_C5⟩ := haug D Q (le_trans (le_max_left _ _) hD) H hHyp
  have hnp : ∀ x y : Assign, ¬ arePartners H cal.hp D x y := by
    intro x y ⟨hne, j, hj, hgt⟩
    rcases Finset.mem_Ico.1 hj with ⟨hj2, hjl⟩
    linarith [hno_part j hj2 hjl x y hne]
  let l := Nat.floor ((D : ℝ) ^ cal.θ₀)
  let k := l / cal.B
  have hDθ_le_d32 : (D : ℝ) ^ cal.θ₀ ≤ (cal.d D : ℝ) / 32 := by
    have hd_half : (1 / 2 : ℝ) * (D : ℝ) ^ cal.ν ≤ (cal.d D : ℝ) :=
      hD_d D (by omega)
    have h64 : (64 : ℝ) ≤ (D : ℝ) ^ (cal.ν - cal.θ₀) := hD_32 D (by omega)
    have hmul := mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg hDpos.le cal.θ₀)
    rw [← Real.rpow_add hDpos, sub_add_cancel] at hmul
    linarith
  have hsub_l : {u : Assign → Bool | (cal.d D : ℝ) / 32 < ((virtCircuitBadRoots H cal.T' v u).card : ℝ)} ⊆
      {u | l ≤ (virtCircuitBadRoots H cal.T' v u).card} := by
    intro u hu
    have hl_le : (l : ℝ) ≤ (D : ℝ) ^ cal.θ₀ := Nat.floor_le (Real.rpow_nonneg hDpos.le _)
    have hlt : (l : ℝ) < ((virtCircuitBadRoots H cal.T' v u).card : ℝ) := lt_of_le_of_lt (hl_le.trans hDθ_le_d32) hu
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hk_bound : (∅ : Finset Assign).card + k * cal.B ≤ l := by
    simp only [Finset.card_empty, zero_add]
    exact Nat.div_mul_le_self l cal.B
  have hsub_chain : {u : Assign → Bool | l ≤ (virtCircuitBadRoots H cal.T' v u).card} ⊆
      {u | ShortChain H cal D v cal.T' k ∅ u} :=
    fun u hu => shortChain_of_virtBadRoots_case2 hHyp hnp u v l hu k ∅ (Finset.empty_subset _) hk_bound
  have hQ2p : (Q : ℝ) * (2 * cal.pEdge D Q) = 2 * (cal.d D : ℝ) := by
    unfold MetaCalendar.pEdge; field_simp [hQpos.ne']
  have hRπ1 : 1 ≤ (Q : ℝ) * (2 * cal.pEdge D Q) := by
    rw [hQ2p]
    have hd1 : (1 : ℝ) ≤ (cal.d D : ℝ) := by exact_mod_cast one_le_d cal hD1
    linarith
  have hRπ2d : (Q : ℝ) * (2 * cal.pEdge D Q) ≤ 2 * (cal.d D : ℝ) := by rw [hQ2p]
  have hchain := probOf_shortChain_le hD1 hHyp hpart_le haug_C2 haug_C4 haug_C5
    q hq0 hq1 (mul_nonneg (by norm_num) (cal.pEdge_nonneg D Q)) hq2p hRπ1 hRπ2d
    v cal.T' le_rfl l (Nat.floor_le (Real.rpow_nonneg hDpos.le _))
    (hwit D (by omega)) k ∅ hk_bound
  simp only [Finset.card_empty, pow_zero, one_mul] at hchain
  exact (((prodDist fun x => FinDist.bernoulli (q x) (hq0 x) (hq1 x)).probOf_mono
    (hsub_l.trans hsub_chain)).trans hchain).trans (hexp D (by omega))

end ChainTailBounds

end CFJM.Pruning
