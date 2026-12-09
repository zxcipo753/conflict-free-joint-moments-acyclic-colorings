import CFJM.Pruning.FreshInvariants

/-!
# Unified `AttachProp` Recursion and Single-Step Probability Bound

Defines the unified 16-branch recursive attachment predicate `AttachProp` covering both
Case 1 (augmented host) and Case 2 (no-partner union sample), proves extraction from any
invariant-breaking bipartite chain (`attachProp_true_of_break_case1` and
`attachProp_true_of_break_case2`), and establishes the general single-step induction bound
`probOf_attachProp_le` under any independent Bernoulli product with marginals `≤ π`.
-/

namespace CFJM.Pruning

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section AttachPropDef

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Unified recursive attachment predicate for a `r`-step bipartite walk starting at `(S, cur)`.
Every saving branch sets `needBreak := false`; every fresh/zero-growth branch preserves `needBreak`. -/
def AttachProp (H : MatchingHostSpec Res Assign) (hp : HostParams) (D : ℕ)
    (Cont : Finset Assign → (Assign → Bool) → Prop) :
    Finset Assign → Assign → ℕ → Bool → (Assign → Bool) → Prop
  | S, _, 0, needBreak, u => needBreak = false ∧ Cont S u
  | S, cur, r + 1, needBreak, u =>
      let Next (S' : Finset Assign) (z' : Assign) (nb : Bool) : Prop :=
        AttachProp H hp D Cont S' z' r nb u
      -- (B1) Zero-growth step
      (∃ z' ∈ S, Next S z' needBreak) ∨
      -- (B2a) Saving resource step: second old resource
      (∃ v ∈ H.res cur, ∃ w ∈ usedRes H S, w ≠ v ∧
        ∃ z' ∈ H.assignsAt v, z' ∉ S ∧ w ∈ H.res z' ∧ Next (insert z' S) z' false) ∨
      -- (B2b) Saving resource step: completed augmented pair conflict
      (∃ v ∈ H.res cur, ∃ w ∈ S, ∃ z' ∈ augPairNbrs H hp D w,
        z' ∉ S ∧ v ∈ H.res z' ∧ Next (insert z' S) z' false) ∨
      -- (B2c) Saving resource step: completed rank-`j` (`3 ≤ j ≤ ℓ`) conflict
      (∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ P ∈ S.powersetCard (j - 1),
        ∃ C ∈ H.conflictsOfSize j, P ⊆ C ∧ ∃ z' ∈ C, z' ∉ S ∧ Next (insert z' S) z' false) ∨
      -- (B2d) Fresh resource step (no saving)
      (∃ v ∈ H.res cur, ∃ z' ∈ H.assignsAt v, z' ∉ S ∧ Next (insert z' S) z' needBreak) ∨
      -- (B3a) Saving conflict step: multi-pin `2 ≤ b < j ≤ ℓ`
      (∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ b ∈ Finset.Ico 2 j, ∃ P ∈ S.powersetCard b,
        ∃ C ∈ H.conflictsOfSize j, C ∩ S = P ∧ ∃ z' ∈ C, Next (S ∪ C) z' false) ∨
      -- (B3b) Saving conflict step: partner pair `{cur, z}`
      (∃ z ∈ partnersOf H hp D cur, z ∉ S ∧
        ∃ z' ∈ ({cur, z} : Finset Assign), Next (insert z S) z' false) ∨
      -- (B3c1) Saving conflict step (`n = 1`): `z` hits old resource
      (∃ w ∈ usedRes H S, ∃ z ∈ H.pairNbrs cur, z ∉ S ∧ w ∈ H.res z ∧
        ∃ z' ∈ ({cur, z} : Finset Assign), Next (insert z S) z' false) ∨
      -- (B3c2) Saving conflict step (`n ≥ 2`): `z ∈ C \ S` hits old resource
      (∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ usedRes H S, ∃ z ∈ H.assignsAt w, z ≠ cur ∧
        ∃ C ∈ H.conflictsOfSize j, C ∩ S = {cur} ∧ z ∈ C ∧ ∃ z' ∈ C, Next (S ∪ C) z' false) ∨
      -- (B3d1) Saving conflict step (`n = 1`): `z` partnered to `w ∈ S`
      (∃ w ∈ S, ∃ z ∈ partnersOf H hp D w, z ∉ S ∧
        ∃ z' ∈ ({cur, z} : Finset Assign), Next (insert z S) z' false) ∨
      -- (B3d2) Saving conflict step (`n ≥ 2`): `z ∈ C \ S` partnered to `w ∈ S`
      (∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ S, ∃ z ∈ partnersOf H hp D w, z ≠ cur ∧
        ∃ C ∈ H.conflictsOfSize j, C ∩ S = {cur} ∧ z ∈ C ∧ ∃ z' ∈ C, Next (S ∪ C) z' false) ∨
      -- (B3e) Saving conflict step: crossing conflict `C'` with `1 ≤ |C' \ S| < j - 1`
      (∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ j' ∈ Finset.Icc 2 hp.ℓ, ∃ p' ∈ Finset.Ico 1 j',
        ∃ P' ∈ S.powersetCard p', ∃ C' ∈ augConflicts H hp D,
          C'.card = j' ∧ C' ∩ S = P' ∧
          ∃ C ∈ H.conflictsOfSize j, C ∩ S = {cur} ∧ (C' \ P') ⊆ C ∧ (C' \ P').card < j - 1 ∧
          ∃ z' ∈ C, Next (S ∪ C) z' false) ∨
      -- (B3f) Saving conflict step: crossing conflict `C'` with `C' \ S = C \ S` and `|P'| ≥ 2`
      (∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ j' ∈ Finset.Icc 3 hp.ℓ, ∃ p' ∈ Finset.Ico 2 j',
        ∃ P' ∈ S.powersetCard p', ∃ C' ∈ H.conflictsOfSize j',
          C' ∩ S = P' ∧ j' - p' = j - 1 ∧
          ∃ z' ∈ insert cur (C' \ P'), Next (S ∪ insert cur (C' \ P')) z' false) ∨
      -- (B3g1) Saving conflict step (`n = 1`): crossing pair `{w, z}`
      (∃ w ∈ S, w ≠ cur ∧ ∃ z ∈ augPairNbrs H hp D cur ∩ augPairNbrs H hp D w,
        z ∉ S ∧ ∃ z' ∈ ({cur, z} : Finset Assign), Next (insert z S) z' false) ∨
      -- (B3g2) Saving conflict step (`n ≥ 2`): non-partner common link `Z`
      (∃ j ∈ Finset.Icc 3 hp.ℓ, ∃ w ∈ S, w ≠ cur ∧ ¬ arePartners H hp D cur w ∧
        ∃ Z ∈ H.link (j - 1) cur ∩ H.link (j - 1) w,
          Z.card = j - 1 ∧ Disjoint Z S ∧
          ∃ z' ∈ insert cur Z, Next (S ∪ insert cur Z) z' false) ∨
      -- (B3h) Fresh conflict step (no saving)
      (∃ j ∈ Finset.Icc 2 hp.ℓ, ∃ C ∈ H.conflictsOfSize j,
        C ∩ S = {cur} ∧ ∃ z' ∈ C, Next (S ∪ C) z' needBreak)

/-- Single-step constant factor multiplying `M ^ hp.ℓ * R_π ^ hp.ℓ` in `probOf_attachProp_le`. -/
def cBranch (hp : HostParams) : ℝ :=
  7 + 4 * (hp.s : ℝ) + (hp.s : ℝ) ^ 2 +
    (hp.ℓ : ℝ) ^ 2 * (3 + (hp.s : ℝ) + (hp.Γ + 1)) +
    (hp.ℓ : ℝ) ^ 3 +
    (hp.ℓ : ℝ) ^ 4 * (1 + (hp.Γ + 1))

lemma one_le_cBranch (hp : HostParams) : (1 : ℝ) ≤ cBranch hp := by
  unfold cBranch
  have hs : (0 : ℝ) ≤ (hp.s : ℝ) := Nat.cast_nonneg _
  have hℓ : (0 : ℝ) ≤ (hp.ℓ : ℝ) := Nat.cast_nonneg _
  have hΓ : (0 : ℝ) ≤ hp.Γ := by linarith [hp.hΓ]
  have hnn : 0 ≤ 4 * (hp.s : ℝ) + (hp.s : ℝ) ^ 2 +
      (hp.ℓ : ℝ) ^ 2 * (3 + (hp.s : ℝ) + (hp.Γ + 1)) +
      (hp.ℓ : ℝ) ^ 3 + (hp.ℓ : ℝ) ^ 4 * (1 + (hp.Γ + 1)) := by positivity
  linarith

lemma cBranch_pos (hp : HostParams) : 0 < cBranch hp :=
  lt_of_lt_of_le zero_lt_one (one_le_cBranch hp)

end AttachPropDef

section ExtractionFromSteps

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Once a saving has been taken (`needBreak = false`), any bipartite chain realizes `AttachProp`. -/
lemma attachProp_false_of_steps
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (Cont : Finset Assign → (Assign → Bool) → Prop)
    (S₀ : Finset Assign) (u : Assign → Bool) :
    ∀ (steps : List (Factor Res Assign × Assign)) (S : Finset Assign) (cur : Assign),
      cur ∈ S →
      IsBipartiteChain (incGraph H (augConflicts H hp D) S₀) cur steps →
      Cont (finalSet S steps) u →
      AttachProp H hp D Cont S cur steps.length false u
  | [], _, _, _, _, hCont => ⟨rfl, hCont⟩
  | (f, z') :: rest, S, cur, hcurS, ⟨hadj1, hadj2, hrest⟩, hCont => by
      let confs := augConflicts H hp D
      have hCont' : Cont (finalSet (S ∪ stepAdd (f, z')) rest) u := by
        simpa [finalSet] using hCont
      have ih := fun hz'mem =>
        attachProp_false_of_steps hHyp Cont S₀ u rest (S ∪ stepAdd (f, z')) z' hz'mem hrest hCont'
      simp only [List.length_cons, AttachProp]
      cases f with
      | inl v =>
          have hS'_eq : S ∪ stepAdd (Sum.inl v, z') = S ∪ {z'} := rfl
          by_cases hzS : z' ∈ S
          · have hS'' : S ∪ stepAdd (Sum.inl v, z') = S := by
              rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
            exact Or.inl ⟨z', hzS, by have h := ih (hS''.symm ▸ hzS); rwa [hS''] at h⟩
          · have hS'' : S ∪ stepAdd (Sum.inl v, z') = insert z' S := by
              rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
            have hz_at : z' ∈ H.assignsAt v :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj2.2⟩
            have h := ih (hS''.symm ▸ Finset.mem_insert_self _ _)
            rw [hS''] at h
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨v, hadj1.2, z', hz_at, hzS, h⟩
      | inr C =>
          have hCaug : C ∈ confs := hadj1.2.1
          have hcurC : cur ∈ C := hadj1.2.2.2
          have hzC : z' ∈ C := hadj2.2.2.2
          have hbounds := augConflicts_card_bounds hHyp hCaug
          have hih := ih (Finset.mem_union_right _ hzC)
          by_cases hCS : C ⊆ S
          · have hS'' : S ∪ C = S := Finset.union_eq_left.2 hCS
            rw [show S ∪ stepAdd (Sum.inr C, z') = S from hS''] at hih
            exact Or.inl ⟨z', hCS hzC, hih⟩
          · have hlt : (C ∩ S).card < C.card := by
              have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := C) (s₂ := S))
              by_contra hge
              have heq : C ∩ S = C :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              exact hCS (heq ▸ Finset.inter_subset_right)
            by_cases hP2 : 2 ≤ (C ∩ S).card
            · have hC3 : 3 ≤ C.card := by omega
              have hCsz := augConflicts_mem_conflictsOfSize_of_three_le hCaug hC3
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
                 (C ∩ S).card, Finset.mem_Ico.2 ⟨hP2, hlt⟩,
                 C ∩ S, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩,
                 C, hCsz, rfl, z', hzC, hih⟩
            · have hP1 : C ∩ S = {cur} := by
                have hpos : 1 ≤ (C ∩ S).card :=
                  Finset.card_pos.2 ⟨cur, Finset.mem_inter.2 ⟨hcurC, hcurS⟩⟩
                rcases Finset.card_eq_one.1 (by omega : (C ∩ S).card = 1) with ⟨w, hw⟩
                have hm : cur ∈ C ∩ S := Finset.mem_inter.2 ⟨hcurC, hcurS⟩
                rw [hw, Finset.mem_singleton] at hm
                rwa [← hm] at hw
              rcases Finset.mem_union.1 hCaug with hCorig | hCpart
              · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
                  ⟨C.card, Finset.mem_Icc.2 hbounds, C, Finset.mem_filter.2 ⟨hCorig, rfl⟩,
                   hP1, z', hzC, hih⟩
              · rw [mem_partnerPairs_iff] at hCpart
                rcases hCpart with ⟨a, b, hab, rfl⟩
                have hcases : (cur = a ∧ b ∉ S ∧ ({a, b} : Finset Assign) = {cur, b} ∧
                    S ∪ {a, b} = insert b S ∧ b ∈ partnersOf H hp D cur) ∨
                    (cur = b ∧ a ∉ S ∧ ({a, b} : Finset Assign) = {cur, a} ∧
                    S ∪ {a, b} = insert a S ∧ a ∈ partnersOf H hp D cur) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hcurC
                  rcases hcurC with rfl | rfl
                  · left
                    have hbS : b ∉ S := fun hb => by
                      have hm : b ∈ ({cur, b} : Finset Assign) ∩ S :=
                        Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hb⟩
                      rw [hP1, Finset.mem_singleton] at hm
                      exact hab.1 hm.symm
                    have hSU : S ∪ ({cur, b} : Finset Assign) = insert b S := by
                      ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro (h | rfl | rfl); exact Or.inr h; exact Or.inr hcurS; exact Or.inl rfl
                      · rintro (rfl | h); exact Or.inr (Or.inr rfl); exact Or.inl h
                    exact ⟨rfl, hbS, rfl, hSU, (mem_partnersOf_iff H hp D cur b).2 hab⟩
                  · right
                    have haS : a ∉ S := fun ha => by
                      have hm : a ∈ ({a, cur} : Finset Assign) ∩ S :=
                        Finset.mem_inter.2 ⟨Finset.mem_insert_self a {cur}, ha⟩
                      rw [hP1, Finset.mem_singleton] at hm
                      exact hab.1 hm
                    have hSU : S ∪ ({a, cur} : Finset Assign) = insert a S := by
                      ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro (h | rfl | rfl); exact Or.inr h; exact Or.inl rfl; exact Or.inr hcurS
                      · rintro (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl h
                    exact ⟨rfl, haS, Finset.pair_comm a cur, hSU,
                      (mem_partnersOf_iff H hp D cur a).2 (arePartners_symm hab)⟩
                rcases hcases with ⟨_, hbS, hCeq, hSU, hbP⟩ | ⟨_, haS, hCeq, hSU, haP⟩
                · rw [show S ∪ stepAdd (Sum.inr {a, b}, z') = insert b S from hSU] at hih
                  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                    ⟨b, hbP, hbS, z', hCeq ▸ hzC, hih⟩
                · rw [show S ∪ stepAdd (Sum.inr {a, b}, z') = insert a S from hSU] at hih
                  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                    ⟨a, haP, haS, z', hCeq ▸ hzC, hih⟩

/-- Helper: whenever a resource step `z' ∉ S` fails `IsFreshResStep`, one of the saving branches
(B2a, B2b, B2c) fires with `needBreak := false`. -/
private lemma resStep_notFresh_attachProp
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (Cont : Finset Assign → (Assign → Bool) → Prop) (u : Assign → Bool)
    {S : Finset Assign} {cur z' : Assign} {v : Res} {r : ℕ}
    (hvcur : v ∈ H.res cur) (hvz' : v ∈ H.res z') (hz'S : z' ∉ S)
    (hnotFresh : ¬ IsFreshResStep H (augConflicts H hp D) S v z')
    (hNext : AttachProp H hp D Cont (insert z' S) z' r false u) :
    AttachProp H hp D Cont S cur (r + 1) true u := by
  classical
  simp only [AttachProp]
  have hz'_at : z' ∈ H.assignsAt v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvz'⟩
  unfold IsFreshResStep at hnotFresh
  rw [not_and_or] at hnotFresh
  rcases hnotFresh with hres_hit | hconf_hit
  · push Not at hres_hit
    rcases hres_hit with ⟨w, hwz', hwS, hwv⟩
    exact Or.inr <| Or.inl ⟨v, hvcur, w, hwS, hwv, z', hz'_at, hz'S, hwz', hNext⟩
  · push Not at hconf_hit
    rcases hconf_hit with ⟨C, hCaug, hCsub, hz'C⟩
    have hbounds := augConflicts_card_bounds hHyp hCaug
    have hPsub : C.erase z' ⊆ S := by
      intro y hy
      rcases Finset.mem_erase.1 hy with ⟨hyz', hyC⟩
      exact (Finset.mem_insert.1 (hCsub hyC)).resolve_left hyz'
    have hPcard : (C.erase z').card = C.card - 1 := Finset.card_erase_of_mem hz'C
    by_cases hC2 : C.card = 2
    · rcases Finset.card_eq_one.1 (by omega : (C.erase z').card = 1) with ⟨w, hw⟩
      have hwP : w ∈ C.erase z' := hw.symm ▸ Finset.mem_singleton_self w
      have hwS : w ∈ S := hPsub hwP
      have hw_ne : w ≠ z' := (Finset.mem_erase.1 hwP).1
      have hC_eq : C = {w, z'} := by
        rw [← Finset.insert_erase hz'C, hw, Finset.pair_comm]
      have hz'_nbr : z' ∈ augPairNbrs H hp D w :=
        (mem_augPairNbrs_iff H hp D w z').2 ⟨hw_ne.symm, hC_eq ▸ hCaug⟩
      exact Or.inr <| Or.inr <| Or.inl ⟨v, hvcur, w, hwS, z', hz'_nbr, hz'S, hvz', hNext⟩
    · have hC3 : 3 ≤ C.card := by omega
      have hCsz := augConflicts_mem_conflictsOfSize_of_three_le hCaug hC3
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
         C.erase z', Finset.mem_powersetCard.2 ⟨hPsub, hPcard⟩,
         C, hCsz, Finset.erase_subset _ _, z', hz'C, hz'S, hNext⟩

/-- Helper: whenever a 1-pin original conflict step `C ∈ H.conflicts` (`C ∩ S = {cur}`) fails
`IsFreshConfStepCase1`, one of the saving branches (B3c1–B3g2) fires with `needBreak := false`. -/
private lemma confStep_notFresh_attachProp
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (Cont : Finset Assign → (Assign → Bool) → Prop) (u : Assign → Bool)
    {S C : Finset Assign} {cur z' : Assign} {r : ℕ}
    (hcurS : cur ∈ S) (hCorig : C ∈ H.conflicts) (hCint : C ∩ S = {cur}) (hz'C : z' ∈ C)
    (hnotFresh : ¬ IsFreshConfStepCase1 H hp D S cur C)
    (hNext : AttachProp H hp D Cont (S ∪ C) z' r false u) :
    AttachProp H hp D Cont S cur (r + 1) true u := by
  classical
  let confs := augConflicts H hp D
  let Z := C.erase cur
  have hcurC : cur ∈ C := (Finset.mem_inter.1 (hCint.symm ▸ Finset.mem_singleton_self cur)).1
  have hbounds : 2 ≤ C.card ∧ C.card ≤ hp.ℓ := (hHyp.C1_matching C hCorig).2
  have hZcard : Z.card = C.card - 1 := Finset.card_erase_of_mem hcurC
  have hZdisjS : Disjoint Z S := by
    rw [Finset.disjoint_left]
    intro z hzZ hzS
    have hm : z ∈ C ∩ S := Finset.mem_inter.2 ⟨Finset.mem_of_mem_erase hzZ, hzS⟩
    rw [hCint, Finset.mem_singleton] at hm
    exact (Finset.mem_erase.1 hzZ).1 hm
  have hSC_eq : S ∪ C = S ∪ Z := by
    ext y
    simp only [Finset.mem_union, Z, Finset.mem_erase]
    constructor
    · rintro (hyS | hyC)
      · exact Or.inl hyS
      · by_cases hyc : y = cur
        · exact Or.inl (hyc ▸ hcurS)
        · exact Or.inr ⟨hyc, hyC⟩
    · rintro (hyS | ⟨_, hyC⟩)
      · exact Or.inl hyS
      · exact Or.inr hyC
  have hcard2_helper : C.card = 2 →
      ∃ z ∈ Z, z ∉ S ∧ C = {cur, z} ∧ S ∪ C = insert z S ∧ z ∈ H.pairNbrs cur := by
    intro h2
    rcases Finset.card_eq_one.1 (by omega : Z.card = 1) with ⟨z, hz⟩
    have hzZ : z ∈ Z := hz.symm ▸ Finset.mem_singleton_self z
    have hzS : z ∉ S := Finset.disjoint_left.1 hZdisjS hzZ
    have hzne : z ≠ cur := (Finset.mem_erase.1 hzZ).1
    have hCeq : C = {cur, z} := by rw [← Finset.insert_erase hcurC, ← hz]
    have hSU : S ∪ C = insert z S := by
      rw [hSC_eq, hz, Finset.union_comm, Finset.singleton_union]
    have hznbr : z ∈ H.pairNbrs cur :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hzne, hCeq ▸ hCorig⟩
    exact ⟨z, hzZ, hzS, hCeq, hSU, hznbr⟩
  simp only [AttachProp]
  unfold IsFreshConfStepCase1 at hnotFresh
  have hcases :
      (∃ z ∈ Z, ¬ Disjoint (H.res z) (usedRes H S)) ∨
      (∃ z ∈ Z, ∃ w ∈ S, arePartners H hp D z w) ∨
      (∃ C' ∈ confs, C' ⊆ S ∪ C ∧ (C' ∩ S).Nonempty ∧ (C' ∩ Z).Nonempty ∧
        C' ≠ C ∧ ¬ ∃ w ∈ S, w ≠ cur ∧ arePartners H hp D cur w ∧ C' = insert w Z) := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h1, h2, h3⟩
    apply hnotFresh
    refine ⟨hCorig, hCint, h1, h2, ?_⟩
    intro C' hC' hsub hSne hZne
    by_cases heq : C' = C
    · exact Or.inl heq
    · exact Or.inr (h3 C' hC' hsub hSne hZne heq)
  rcases hcases with ⟨z, hzZ, hnd⟩ | ⟨z, hzZ, w, hwS, hpart⟩ |
      ⟨C', hC'aug, hC'sub, hSne, hZne, hC'ne, hno_part_C'⟩
  · -- Branch 3c1 / 3c2: `z ∈ Z` hits `w ∈ usedRes H S`
    obtain ⟨w, hwz, hwS⟩ := Finset.not_disjoint_iff.1 hnd
    have hzne : z ≠ cur := (Finset.mem_erase.1 hzZ).1
    have hzC : z ∈ C := Finset.mem_of_mem_erase hzZ
    by_cases hC2 : C.card = 2
    · obtain ⟨z₀, hz₀Z, hz₀S, hCeq, hSU, hz₀nbr⟩ := hcard2_helper hC2
      have hzz₀ : z = z₀ := by
        have h1 : Z = {z₀} := by
          rcases Finset.card_eq_one.1 (by omega : Z.card = 1) with ⟨a, ha⟩
          have hm : z₀ ∈ Z := hz₀Z
          rw [ha, Finset.mem_singleton] at hm
          rwa [← hm] at ha
        simpa [h1] using hzZ
      subst hzz₀
      rw [hSU] at hNext
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨w, hwS, z, hz₀nbr, hz₀S, hwz, z', hCeq ▸ hz'C, hNext⟩
    · have hC3 : 3 ≤ C.card := by omega
      have hzw : z ∈ H.assignsAt w := Finset.mem_filter.2 ⟨Finset.mem_univ _, hwz⟩
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩, w, hwS, z, hzw, hzne,
         C, Finset.mem_filter.2 ⟨hCorig, rfl⟩, hCint, hzC, z', hz'C, hNext⟩
  · -- Branch 3d1 / 3d2: `z ∈ Z` is partnered to `w ∈ S`
    have hzne : z ≠ cur := (Finset.mem_erase.1 hzZ).1
    have hzC : z ∈ C := Finset.mem_of_mem_erase hzZ
    have hzp : z ∈ partnersOf H hp D w :=
      (mem_partnersOf_iff H hp D w z).2 (arePartners_symm hpart)
    by_cases hC2 : C.card = 2
    · obtain ⟨z₀, hz₀Z, hz₀S, hCeq, hSU, _⟩ := hcard2_helper hC2
      have hzz₀ : z = z₀ := by
        have h1 : Z = {z₀} := by
          rcases Finset.card_eq_one.1 (by omega : Z.card = 1) with ⟨a, ha⟩
          have hm : z₀ ∈ Z := hz₀Z
          rw [ha, Finset.mem_singleton] at hm
          rwa [← hm] at ha
        simpa [h1] using hzZ
      subst hzz₀
      rw [hSU] at hNext
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl ⟨w, hwS, z, hzp, hz₀S, z', hCeq ▸ hz'C, hNext⟩
    · have hC3 : 3 ≤ C.card := by omega
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl
        ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩, w, hwS, z, hzp, hzne,
         C, Finset.mem_filter.2 ⟨hCorig, rfl⟩, hCint, hzC, z', hz'C, hNext⟩
  · -- Crossing conflict `C'` (Branches 3e / 3f / 3g1 / 3g2)
    let P' := C' ∩ S
    let Z' := C' \ P'
    have hC'bounds := augConflicts_card_bounds hHyp hC'aug
    have hZ'_sub_Z : Z' ⊆ Z := by
      intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hyC', hyP'⟩
      have hyS : y ∉ S := fun h => hyP' (Finset.mem_inter.2 ⟨hyC', h⟩)
      exact (Finset.mem_union.1 (hSC_eq ▸ hC'sub hyC')).resolve_left hyS
    have hZ'_sub_C : Z' ⊆ C := hZ'_sub_Z.trans (Finset.erase_subset _ _)
    have hZ'_eq_inter : Z' = C' ∩ Z := by
      ext y
      simp only [Z', P', Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hyC', hyP'⟩
        have hyS : y ∉ S := fun h => hyP' ⟨hyC', h⟩
        exact ⟨hyC', (Finset.mem_union.1 (hSC_eq ▸ hC'sub hyC')).resolve_left hyS⟩
      · rintro ⟨hyC', hyZ⟩
        exact ⟨hyC', fun h => Finset.disjoint_left.1 hZdisjS hyZ h.2⟩
    have hZ'_pos : 1 ≤ Z'.card := Finset.card_pos.2 (hZ'_eq_inter.symm ▸ hZne)
    have hP'_pos : 1 ≤ P'.card := Finset.card_pos.2 hSne
    have hZ'_card : Z'.card = C'.card - P'.card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_left
    have hP'_lt : P'.card < C'.card := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := C') (s₂ := S))
      omega
    have hZ'_le : Z'.card ≤ C.card - 1 := by
      rw [← hZcard]
      exact Finset.card_le_card hZ'_sub_Z
    by_cases hlt : Z'.card < C.card - 1
    · -- Branch 3e
      have hC3 : 3 ≤ C.card := by omega
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
         C'.card, Finset.mem_Icc.2 hC'bounds,
         P'.card, Finset.mem_Ico.2 ⟨hP'_pos, hP'_lt⟩,
         P', Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩,
         C', hC'aug, rfl, rfl,
         C, Finset.mem_filter.2 ⟨hCorig, rfl⟩, hCint, hZ'_sub_C, hlt, z', hz'C, hNext⟩
    · -- `Z' = Z`, so `C = insert cur Z'`
      have hZ'_eq_Z : Z' = Z :=
        Finset.eq_of_subset_of_card_le hZ'_sub_Z (by omega)
      have hC_eq : insert cur Z' = C := by
        rw [hZ'_eq_Z]
        exact Finset.insert_erase hcurC
      by_cases hP'2 : 2 ≤ P'.card
      · -- Branch 3f
        have hC'3 : 3 ≤ C'.card := by omega
        have hC'sz := augConflicts_mem_conflictsOfSize_of_three_le hC'aug hC'3
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨C.card, Finset.mem_Icc.2 hbounds,
           C'.card, Finset.mem_Icc.2 ⟨hC'3, hC'bounds.2⟩,
           P'.card, Finset.mem_Ico.2 ⟨hP'2, hP'_lt⟩,
           P', Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩,
           C', hC'sz, rfl, by omega, z', hC_eq.symm ▸ hz'C, hC_eq.symm ▸ hNext⟩
      · -- `P' = {w}` with `w ∈ S`, `w ≠ cur`
        rcases Finset.card_eq_one.1 (by omega : P'.card = 1) with ⟨w, hw⟩
        have hwP' : w ∈ P' := hw.symm ▸ Finset.mem_singleton_self w
        have hwS : w ∈ S := (Finset.mem_inter.1 hwP').2
        have hwC' : w ∈ C' := (Finset.mem_inter.1 hwP').1
        have hC'_eq : C' = insert w Z := by
          have h1 : C' = P' ∪ Z' := (Finset.union_sdiff_of_subset Finset.inter_subset_left).symm
          rw [h1, hw, hZ'_eq_Z, Finset.singleton_union]
        have hw_ne : w ≠ cur := fun heq => hC'ne (by rw [hC'_eq, heq, Finset.insert_erase hcurC])
        by_cases hC2 : C.card = 2
        · -- Branch 3g1
          obtain ⟨z₀, hz₀Z, hz₀S, hCeq2, hSU, _⟩ := hcard2_helper hC2
          have hZ_sing : Z = {z₀} := by
            rcases Finset.card_eq_one.1 (by omega : Z.card = 1) with ⟨a, ha⟩
            have hm : z₀ ∈ Z := hz₀Z
            rw [ha, Finset.mem_singleton] at hm
            rwa [← hm] at ha
          have hC'_pair : C' = {w, z₀} := by rw [hC'_eq, hZ_sing]
          have hne_cur : z₀ ≠ cur := (Finset.mem_erase.1 hz₀Z).1
          have hne_w : z₀ ≠ w := fun heq => hz₀S (heq ▸ hwS)
          have hz₀_nbr1 : z₀ ∈ augPairNbrs H hp D cur :=
            (mem_augPairNbrs_iff H hp D cur z₀).2 ⟨hne_cur, Finset.mem_union_left _ (hCeq2 ▸ hCorig)⟩
          have hz₀_nbr2 : z₀ ∈ augPairNbrs H hp D w :=
            (mem_augPairNbrs_iff H hp D w z₀).2 ⟨hne_w, hC'_pair ▸ hC'aug⟩
          rw [hSU] at hNext
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨w, hwS, hw_ne, z₀, Finset.mem_inter.2 ⟨hz₀_nbr1, hz₀_nbr2⟩,
             hz₀S, z', hCeq2 ▸ hz'C, hNext⟩
        · -- Branch 3g2
          have hC3 : 3 ≤ C.card := by omega
          have hnp : ¬ arePartners H hp D cur w := fun hp' =>
            hno_part_C' ⟨w, hwS, hw_ne, hp', hC'_eq⟩
          have hC'_card : C'.card = C.card := by omega
          have hC'sz : C' ∈ H.conflictsOfSize C.card := by
            have := augConflicts_mem_conflictsOfSize_of_three_le hC'aug (by omega)
            rwa [hC'_card] at this
          have hZ_link_cur : Z ∈ H.link (C.card - 1) cur := by
            refine Finset.mem_image.2 ⟨C, Finset.mem_filter.2 ⟨?_, hcurC⟩, rfl⟩
            refine Finset.mem_filter.2 ⟨hCorig, ?_⟩
            omega
          have hw_notZ : w ∉ Z := fun h => Finset.disjoint_left.1 hZdisjS h hwS
          have hC'_erase : C'.erase w = Z := by
            rw [hC'_eq, Finset.erase_insert hw_notZ]
          have hZ_link_w : Z ∈ H.link (C.card - 1) w := by
            refine Finset.mem_image.2 ⟨C', Finset.mem_filter.2 ⟨?_, hwC'⟩, hC'_erase⟩
            have hsz := Finset.mem_filter.1 hC'sz
            refine Finset.mem_filter.2 ⟨hsz.1, ?_⟩
            omega
          have hC_ins : insert cur Z = C := Finset.insert_erase hcurC
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩, w, hwS, hw_ne, hnp,
             Z, Finset.mem_inter.2 ⟨hZ_link_cur, hZ_link_w⟩, hZcard, hZdisjS,
             z', hC_ins.symm ▸ hz'C, hC_ins.symm ▸ hNext⟩

/-- **Case 1 Extraction**: any bipartite chain breaking `DelInv H hp D x₀ S` realizes
`AttachProp ... true`. -/
lemma attachProp_true_of_break_case1
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (Cont : Finset Assign → (Assign → Bool) → Prop)
    (S₀ : Finset Assign) (u : Assign → Bool) (x₀ : Assign) :
    ∀ (steps : List (Factor Res Assign × Assign)) (S : Finset Assign) (cur : Assign),
      x₀ ∈ S → cur ∈ S →
      DelInv H hp D x₀ S →
      HasCycleAt (incGraph H (augConflicts H hp D) (finalSet S steps)) (Sum.inl x₀) →
      IsBipartiteChain (incGraph H (augConflicts H hp D) S₀) cur steps →
      Cont (finalSet S steps) u →
      AttachProp H hp D Cont S cur steps.length true u
  | [], S, _, _, _, hinv, hyes, _, _ =>
      absurd hyes (not_hasCycleAt_of_delInv hinv)
  | (f, z') :: rest, S, cur, hx₀S, hcurS, hinv, hyesFinal, ⟨hadj1, hadj2, hrest⟩, hCont => by
      classical
      let confs := augConflicts H hp D
      have hCont' : Cont (finalSet (S ∪ stepAdd (f, z')) rest) u := by
        simpa [finalSet] using hCont
      have hyesFinal' : HasCycleAt (incGraph H confs
          (finalSet (S ∪ stepAdd (f, z')) rest)) (Sum.inl x₀) := by
        simpa [finalSet] using hyesFinal
      have hif_false := fun hz'mem =>
        attachProp_false_of_steps hHyp Cont S₀ u rest (S ∪ stepAdd (f, z')) z' hz'mem hrest hCont'
      have hif_true := fun hx₀' hz'mem hinv' =>
        attachProp_true_of_break_case1 hHyp Cont S₀ u x₀ rest (S ∪ stepAdd (f, z')) z'
          hx₀' hz'mem hinv' hyesFinal' hrest hCont'
      cases f with
      | inl v =>
          have hS'_eq : S ∪ stepAdd (Sum.inl v, z') = S ∪ {z'} := rfl
          by_cases hzS : z' ∈ S
          · have hS'' : S ∪ stepAdd (Sum.inl v, z') = S := by
              rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
            have ht := hif_true (hS''.symm ▸ hx₀S) (hS''.symm ▸ hzS) (hS''.symm ▸ hinv)
            rw [hS''] at ht
            exact Or.inl ⟨z', hzS, ht⟩
          · have hS'' : S ∪ stepAdd (Sum.inl v, z') = insert z' S := by
              rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
            by_cases hfresh : IsFreshResStep H confs S v z'
            · have hinv' : DelInv H hp D x₀ (insert z' S) :=
                delInv_of_fresh_resStep hx₀S hzS hfresh hinv
              have ht := hif_true
                (hS''.symm ▸ Finset.mem_insert_of_mem hx₀S)
                (hS''.symm ▸ Finset.mem_insert_self _ _)
                (hS''.symm ▸ hinv')
              rw [hS''] at ht
              have hz_at : z' ∈ H.assignsAt v :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj2.2⟩
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                ⟨v, hadj1.2, z', hz_at, hzS, ht⟩
            · have hf := hif_false (hS''.symm ▸ Finset.mem_insert_self _ _)
              rw [hS''] at hf
              exact resStep_notFresh_attachProp hHyp Cont u hadj1.2 hadj2.2 hzS hfresh hf
      | inr C =>
          have hCaug : C ∈ confs := hadj1.2.1
          have hcurC : cur ∈ C := hadj1.2.2.2
          have hzC : z' ∈ C := hadj2.2.2.2
          have hbounds := augConflicts_card_bounds hHyp hCaug
          by_cases hCS : C ⊆ S
          · have hS'' : S ∪ C = S := Finset.union_eq_left.2 hCS
            have ht := hif_true (hS''.symm ▸ hx₀S) (hS''.symm ▸ hCS hzC) (hS''.symm ▸ hinv)
            rw [show S ∪ stepAdd (Sum.inr C, z') = S from hS''] at ht
            exact Or.inl ⟨z', hCS hzC, ht⟩
          · have hlt : (C ∩ S).card < C.card := by
              have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := C) (s₂ := S))
              by_contra hge
              have heq : C ∩ S = C :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              exact hCS (heq ▸ Finset.inter_subset_right)
            by_cases hP2 : 2 ≤ (C ∩ S).card
            · have hC3 : 3 ≤ C.card := by omega
              have hCsz := augConflicts_mem_conflictsOfSize_of_three_le hCaug hC3
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
                 (C ∩ S).card, Finset.mem_Ico.2 ⟨hP2, hlt⟩,
                 C ∩ S, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩,
                 C, hCsz, rfl, z', hzC, hif_false (Finset.mem_union_right _ hzC)⟩
            · have hP1 : C ∩ S = {cur} := by
                have hpos : 1 ≤ (C ∩ S).card :=
                  Finset.card_pos.2 ⟨cur, Finset.mem_inter.2 ⟨hcurC, hcurS⟩⟩
                rcases Finset.card_eq_one.1 (by omega : (C ∩ S).card = 1) with ⟨w, hw⟩
                have hm : cur ∈ C ∩ S := Finset.mem_inter.2 ⟨hcurC, hcurS⟩
                rw [hw, Finset.mem_singleton] at hm
                rwa [← hm] at hw
              rcases Finset.mem_union.1 hCaug with hCorig | hCpart
              · by_cases hfresh : IsFreshConfStepCase1 H hp D S cur C
                · have hinv' : DelInv H hp D x₀ (S ∪ C) :=
                    delInv_of_fresh_confStep hx₀S hcurS hfresh hinv
                  have ht := hif_true (Finset.mem_union_left _ hx₀S)
                    (Finset.mem_union_right _ hzC) hinv'
                  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
                    ⟨C.card, Finset.mem_Icc.2 hbounds, C, Finset.mem_filter.2 ⟨hCorig, rfl⟩,
                     hP1, z', hzC, ht⟩
                · exact confStep_notFresh_attachProp hHyp Cont u hcurS hCorig hP1 hzC hfresh
                    (hif_false (Finset.mem_union_right _ hzC))
              · -- Partner pair step `{cur, z}`: always takes saving branch B3b!
                rw [mem_partnerPairs_iff] at hCpart
                rcases hCpart with ⟨a, b, hab, rfl⟩
                have hf := hif_false (Finset.mem_union_right _ hzC)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hcurC
                rcases hcurC with rfl | rfl
                · have hbS : b ∉ S := fun hb => by
                    have hm : b ∈ ({cur, b} : Finset Assign) ∩ S :=
                      Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hb⟩
                    rw [hP1, Finset.mem_singleton] at hm
                    exact hab.1 hm.symm
                  have hSU : S ∪ ({cur, b} : Finset Assign) = insert b S := by
                    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro (h | rfl | rfl); exact Or.inr h; exact Or.inr hcurS; exact Or.inl rfl
                    · rintro (rfl | h); exact Or.inr (Or.inr rfl); exact Or.inl h
                  rw [show S ∪ stepAdd (Sum.inr {cur, b}, z') = insert b S from hSU] at hf
                  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                    ⟨b, (mem_partnersOf_iff H hp D cur b).2 hab, hbS, z', hzC, hf⟩
                · have haS : a ∉ S := fun ha => by
                    have hm : a ∈ ({a, cur} : Finset Assign) ∩ S :=
                      Finset.mem_inter.2 ⟨Finset.mem_insert_self a {cur}, ha⟩
                    rw [hP1, Finset.mem_singleton] at hm
                    exact hab.1 hm
                  have hSU : S ∪ ({a, cur} : Finset Assign) = insert a S := by
                    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro (h | rfl | rfl); exact Or.inr h; exact Or.inl rfl; exact Or.inr hcurS
                    · rintro (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl h
                  rw [show S ∪ stepAdd (Sum.inr {a, cur}, z') = insert a S from hSU] at hf
                  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                    ⟨a, (mem_partnersOf_iff H hp D cur a).2 (arePartners_symm hab), haS,
                     z', Finset.pair_comm a cur ▸ hzC, hf⟩

/-- **Case 2 Extraction (no partners)**: any bipartite chain creating a cycle at ANY `target`
(`Sum.inl x₀` or `Sum.inr (Sum.inr h₀)`) realizes `AttachProp ... true`. -/
lemma attachProp_true_of_break_case2
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (hnp : ∀ x y : Assign, ¬ arePartners H hp D x y)
    (Cont : Finset Assign → (Assign → Bool) → Prop)
    (S₀ : Finset Assign) (u : Assign → Bool) (target : IncNode Res Assign) :
    ∀ (steps : List (Factor Res Assign × Assign)) (S : Finset Assign) (cur : Assign),
      cur ∈ S →
      ¬ HasCycleAt (incGraph H H.conflicts S) target →
      HasCycleAt (incGraph H H.conflicts (finalSet S steps)) target →
      IsBipartiteChain (incGraph H H.conflicts S₀) cur steps →
      Cont (finalSet S steps) u →
      AttachProp H hp D Cont S cur steps.length true u
  | [], S, _, _, hno, hyes, _, _ => absurd hyes hno
  | (f, z') :: rest, S, cur, hcurS, hnoS, hyesFinal, ⟨hadj1, hadj2, hrest⟩, hCont => by
      classical
      have haug_eq : augConflicts H hp D = H.conflicts := by
        refine augConflicts_eq_of_no_partners H hp D ?_
        intro j hj2 hjl x y hne
        by_contra hgt
        exact hnp x y ⟨hne, j, Finset.mem_Ico.2 ⟨hj2, hjl⟩, lt_of_not_ge hgt⟩
      have hCont' : Cont (finalSet (S ∪ stepAdd (f, z')) rest) u := by
        simpa [finalSet] using hCont
      have hyesFinal' : HasCycleAt (incGraph H H.conflicts
          (finalSet (S ∪ stepAdd (f, z')) rest)) target := by
        simpa [finalSet] using hyesFinal
      have hchain_aug : IsBipartiteChain (incGraph H (augConflicts H hp D) S₀) z' rest := by
        rwa [haug_eq]
      have hif_false := fun hz'mem =>
        attachProp_false_of_steps hHyp Cont S₀ u rest (S ∪ stepAdd (f, z')) z'
          hz'mem hchain_aug hCont'
      have hif_true := fun hz'mem hno' =>
        attachProp_true_of_break_case2 hHyp hnp Cont S₀ u target rest (S ∪ stepAdd (f, z')) z'
          hz'mem hno' hyesFinal' hrest hCont'
      cases f with
      | inl v =>
          have hS'_eq : S ∪ stepAdd (Sum.inl v, z') = S ∪ {z'} := rfl
          by_cases hzS : z' ∈ S
          · have hS'' : S ∪ stepAdd (Sum.inl v, z') = S := by
              rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
            have ht := hif_true (hS''.symm ▸ hzS) (hS''.symm ▸ hnoS)
            rw [hS''] at ht
            exact Or.inl ⟨z', hzS, ht⟩
          · have hS'' : S ∪ stepAdd (Sum.inl v, z') = insert z' S := by
              rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
            by_cases hfresh : IsFreshResStep H (augConflicts H hp D) S v z'
            · have hfresh_orig : IsFreshResStep H H.conflicts S v z' := haug_eq ▸ hfresh
              have hno' := not_hasCycleAt_of_fresh_resStep_case2 hzS hfresh_orig hnoS
              have ht := hif_true (hS''.symm ▸ Finset.mem_insert_self _ _) (hS''.symm ▸ hno')
              rw [hS''] at ht
              have hz_at : z' ∈ H.assignsAt v :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj2.2⟩
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                ⟨v, hadj1.2, z', hz_at, hzS, ht⟩
            · have hf := hif_false (hS''.symm ▸ Finset.mem_insert_self _ _)
              rw [hS''] at hf
              exact resStep_notFresh_attachProp hHyp Cont u hadj1.2 hadj2.2 hzS hfresh hf
      | inr C =>
          have hCorig : C ∈ H.conflicts := hadj1.2.1
          have hcurC : cur ∈ C := hadj1.2.2.2
          have hzC : z' ∈ C := hadj2.2.2.2
          have hbounds : 2 ≤ C.card ∧ C.card ≤ hp.ℓ := (hHyp.C1_matching C hCorig).2
          by_cases hCS : C ⊆ S
          · have hS'' : S ∪ C = S := Finset.union_eq_left.2 hCS
            have ht := hif_true (hS''.symm ▸ hCS hzC) (hS''.symm ▸ hnoS)
            rw [show S ∪ stepAdd (Sum.inr C, z') = S from hS''] at ht
            exact Or.inl ⟨z', hCS hzC, ht⟩
          · have hlt : (C ∩ S).card < C.card := by
              have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := C) (s₂ := S))
              by_contra hge
              have heq : C ∩ S = C :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              exact hCS (heq ▸ Finset.inter_subset_right)
            by_cases hP2 : 2 ≤ (C ∩ S).card
            · have hC3 : 3 ≤ C.card := by omega
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                ⟨C.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
                 (C ∩ S).card, Finset.mem_Ico.2 ⟨hP2, hlt⟩,
                 C ∩ S, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩,
                 C, Finset.mem_filter.2 ⟨hCorig, rfl⟩, rfl, z', hzC,
                 hif_false (Finset.mem_union_right _ hzC)⟩
            · have hP1 : C ∩ S = {cur} := by
                have hpos : 1 ≤ (C ∩ S).card :=
                  Finset.card_pos.2 ⟨cur, Finset.mem_inter.2 ⟨hcurC, hcurS⟩⟩
                rcases Finset.card_eq_one.1 (by omega : (C ∩ S).card = 1) with ⟨w, hw⟩
                have hm : cur ∈ C ∩ S := Finset.mem_inter.2 ⟨hcurC, hcurS⟩
                rw [hw, Finset.mem_singleton] at hm
                rwa [← hm] at hw
              by_cases hfresh : IsFreshConfStepCase1 H hp D S cur C
              · have hfresh2 := isFreshConfStepCase2_of_case1_no_partners hHyp hnp hcurS hfresh
                have hno' := not_hasCycleAt_of_fresh_confStep_case2 hHyp hcurS hfresh2 hnoS
                have ht := hif_true (Finset.mem_union_right _ hzC) hno'
                exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
                  ⟨C.card, Finset.mem_Icc.2 hbounds, C, Finset.mem_filter.2 ⟨hCorig, rfl⟩,
                   hP1, z', hzC, ht⟩
              · exact confStep_notFresh_attachProp hHyp Cont u hcurS hCorig hP1 hzC hfresh
                  (hif_false (Finset.mem_union_right _ hzC))

/-- **Case 2 Kind B Prefix Extraction**: for a factor cycle through `h₀ ∋ x₀` (`h₀ ⊈ insert x₀ U`)
with `steps' = (Sum.inr h₀, z₁) :: rest`, realizes `AttachProp ... (insert x₀ U) x₀ (rest.length + 1) true u`. -/
lemma attachProp_true_of_factor_cycle_case2
    {H : MatchingHostSpec Res Assign} {hp : HostParams} {D Q : ℕ}
    (hHyp : H.SatisfiesHypotheses hp D Q)
    (hnp : ∀ x y : Assign, ¬ arePartners H hp D x y)
    (Cont : Finset Assign → (Assign → Bool) → Prop)
    (S₀ : Finset Assign) (u : Assign → Bool)
    {U h₀ : Finset Assign} {v₀ : Res} {x₀ z₁ : Assign}
    (hfreshRoot : IsFreshResStep H H.conflicts U v₀ x₀)
    (hCorig : h₀ ∈ H.conflicts) (hx₀h₀ : x₀ ∈ h₀) (hz₁h₀ : z₁ ∈ h₀)
    (rest : List (Factor Res Assign × Assign))
    (hyesFinal : HasCycleAt (incGraph H H.conflicts
      (finalSet (insert x₀ U ∪ h₀) rest)) (Sum.inr (Sum.inr h₀)))
    (hrest : IsBipartiteChain (incGraph H H.conflicts S₀) z₁ rest)
    (hCont : Cont (finalSet (insert x₀ U ∪ h₀) rest) u) :
    AttachProp H hp D Cont (insert x₀ U) x₀ (rest.length + 1) true u := by
  classical
  let S := insert x₀ U
  have haug_eq : augConflicts H hp D = H.conflicts := by
    refine augConflicts_eq_of_no_partners H hp D ?_
    intro j hj2 hjl x y hne
    by_contra hgt
    exact hnp x y ⟨hne, j, Finset.mem_Ico.2 ⟨hj2, hjl⟩, lt_of_not_ge hgt⟩
  have hx₀S : x₀ ∈ S := Finset.mem_insert_self _ _
  have hbounds : 2 ≤ h₀.card ∧ h₀.card ≤ hp.ℓ := (hHyp.C1_matching h₀ hCorig).2
  have hnot_sub : ¬ h₀ ⊆ S := fun hsub => hfreshRoot.2 h₀ hCorig hsub hx₀h₀
  have hlt : (h₀ ∩ S).card < h₀.card := by
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := h₀) (s₂ := S))
    by_contra hge
    have heq : h₀ ∩ S = h₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hnot_sub (heq ▸ Finset.inter_subset_right)
  have hrest_aug : IsBipartiteChain (incGraph H (augConflicts H hp D) S₀) z₁ rest := by
    rwa [haug_eq]
  have hif_false : AttachProp H hp D Cont (S ∪ h₀) z₁ rest.length false u :=
    attachProp_false_of_steps hHyp Cont S₀ u rest (S ∪ h₀) z₁
      (Finset.mem_union_right _ hz₁h₀) hrest_aug hCont
  by_cases hP2 : 2 ≤ (h₀ ∩ S).card
  · have hC3 : 3 ≤ h₀.card := by omega
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨h₀.card, Finset.mem_Icc.2 ⟨hC3, hbounds.2⟩,
       (h₀ ∩ S).card, Finset.mem_Ico.2 ⟨hP2, hlt⟩,
       h₀ ∩ S, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩,
       h₀, Finset.mem_filter.2 ⟨hCorig, rfl⟩, rfl, z₁, hz₁h₀, hif_false⟩
  · have hP1 : h₀ ∩ S = {x₀} := by
      have hpos : 1 ≤ (h₀ ∩ S).card :=
        Finset.card_pos.2 ⟨x₀, Finset.mem_inter.2 ⟨hx₀h₀, hx₀S⟩⟩
      rcases Finset.card_eq_one.1 (by omega : (h₀ ∩ S).card = 1) with ⟨w, hw⟩
      have hm : x₀ ∈ h₀ ∩ S := Finset.mem_inter.2 ⟨hx₀h₀, hx₀S⟩
      rw [hw, Finset.mem_singleton] at hm
      rwa [← hm] at hw
    by_cases hfresh : IsFreshConfStepCase1 H hp D S x₀ h₀
    · have hfresh2 := isFreshConfStepCase2_of_case1_no_partners hHyp hnp hx₀S hfresh
      have hno2 : ¬ HasCycleAt (incGraph H H.conflicts (S ∪ h₀)) (Sum.inr (Sum.inr h₀)) :=
        not_hasCycleAt_new_conf_case2 hHyp hx₀S hfresh2
      have ht : AttachProp H hp D Cont (S ∪ h₀) z₁ rest.length true u :=
        attachProp_true_of_break_case2 hHyp hnp Cont S₀ u (Sum.inr (Sum.inr h₀))
          rest (S ∪ h₀) z₁ (Finset.mem_union_right _ hz₁h₀) hno2 hyesFinal hrest hCont
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨h₀.card, Finset.mem_Icc.2 hbounds, h₀, Finset.mem_filter.2 ⟨hCorig, rfl⟩,
         hP1, z₁, hz₁h₀, ht⟩
    · exact confStep_notFresh_attachProp hHyp Cont u hx₀S hCorig hP1 hz₁h₀ hfresh hif_false

end ExtractionFromSteps


end CFJM.Pruning
