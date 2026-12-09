import CFJM.Contracts
import Mathlib.Data.Finset.Interval

/-!
# Proposition 6 (`prop:cover`): Incident-Pair Correspondence Barriers on `C₄`

1. On `C₄`, for every `Q ≥ 1`, two `Q`-list assignments induce fiberwise isomorphic
   incident-pair correspondence covers while one allows a proper 2-color transversal and
   every transversal of the other uses 4 distinct colors.
2. On `C₄` with fibers `Fin Q` (`Q ≥ 1`), there is a full permutation incident cover
   whose cross-fiber graph is connected.
-/

namespace CFJM.DesignsAndBarriers

open CFJM.SpecGate

namespace PropCover

private def e0 : cycleGraph4.edgeSet := ⟨s((0 : Fin 4), 1), by decide⟩
private def e1 : cycleGraph4.edgeSet := ⟨s((1 : Fin 4), 2), by decide⟩
private def e2 : cycleGraph4.edgeSet := ⟨s((2 : Fin 4), 3), by decide⟩
private def e3 : cycleGraph4.edgeSet := ⟨s((3 : Fin 4), 0), by decide⟩

private def edgeOfIdx : Fin 4 → cycleGraph4.edgeSet
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨2, _⟩ => e2
  | ⟨3, _⟩ => e3

private lemma edge_eq_cases (e : cycleGraph4.edgeSet) :
    e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [cycleGraph4] at hs
    · left; rfl
    · right; right; right; exact Subtype.ext Sym2.eq_swap
    · left; exact Subtype.ext Sym2.eq_swap
    · right; left; rfl
    · right; left; exact Subtype.ext Sym2.eq_swap
    · right; right; left; rfl
    · right; right; right; rfl
    · right; right; left; exact Subtype.ext Sym2.eq_swap

private lemma edgeOfIdx_inj : Function.Injective edgeOfIdx := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert h; decide)

private lemma edgeOfIdx_surj : Function.Surjective edgeOfIdx := by
  intro e
  rcases edge_eq_cases e with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private lemma edgeOfIdx_bij : Function.Bijective edgeOfIdx :=
  ⟨edgeOfIdx_inj, edgeOfIdx_surj⟩

private noncomputable def edgeEquiv : cycleGraph4.edgeSet ≃ Fin 4 :=
  (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm

private lemma edgeEquiv_e0 : edgeEquiv e0 = 0 := by
  change (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm (edgeOfIdx 0) = 0
  exact (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm_apply_apply 0

private lemma edgeEquiv_e1 : edgeEquiv e1 = 1 := by
  change (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm (edgeOfIdx 1) = 1
  exact (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm_apply_apply 1

private lemma edgeEquiv_e2 : edgeEquiv e2 = 2 := by
  change (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm (edgeOfIdx 2) = 2
  exact (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm_apply_apply 2

private lemma edgeEquiv_e3 : edgeEquiv e3 = 3 := by
  change (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm (edgeOfIdx 3) = 3
  exact (Equiv.ofBijective edgeOfIdx edgeOfIdx_bij).symm_apply_apply 3

private lemma incident_iff_adj_idx {e₁ e₂ : cycleGraph4.edgeSet} :
    EdgesIncident cycleGraph4 e₁ e₂ ↔
      ((edgeEquiv e₁).1 + 1) % 4 = (edgeEquiv e₂).1 ∨
      ((edgeEquiv e₂).1 + 1) % 4 = (edgeEquiv e₁).1 := by
  rcases edge_eq_cases e₁ with rfl | rfl | rfl | rfl <;>
    rcases edge_eq_cases e₂ with rfl | rfl | rfl | rfl
  all_goals
    simp only [edgeEquiv_e0, edgeEquiv_e1, edgeEquiv_e2, edgeEquiv_e3]
    constructor
    · intro h
      rcases h with ⟨hne, x, hx1, hx2⟩
      fin_cases x <;> simp [e0, e1, e2, e3] at hne hx1 hx2 ⊢
    · intro h
      first
      | (exfalso; revert h; decide)
      | (refine ⟨by decide, ?_⟩;
          first
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨3, by decide, by decide⟩
          | exact ⟨0, by decide, by decide⟩)

private lemma incident_parity_ne {e₁ e₂ : cycleGraph4.edgeSet}
    (h : EdgesIncident cycleGraph4 e₁ e₂) :
    (edgeEquiv e₁).1 % 2 ≠ (edgeEquiv e₂).1 % 2 := by
  have hadj := incident_iff_adj_idx.1 h
  have h1 := (edgeEquiv e₁).2
  have h2 := (edgeEquiv e₂).2
  rcases hadj with h' | h' <;> omega

private theorem prop6_part1 :
    ∀ Q : ℕ, 1 ≤ Q →
      ∃ (L₁ L₂ : cycleGraph4.edgeSet → Finset ℕ),
        (∀ e, (L₁ e).card = Q ∧ (L₂ e).card = Q) ∧
        Nonempty (IncidentCoverIso cycleGraph4
          (equalityListIncidentCover cycleGraph4 L₁)
          (equalityListIncidentCover cycleGraph4 L₂)) ∧
        (∃ c : cycleGraph4.edgeSet → ℕ, (∀ e, c e ∈ L₁ e) ∧ IsProperEdgeColoringCol cycleGraph4 c ∧
          (Finset.univ.image c).card ≤ 2) ∧
        (∀ c : cycleGraph4.edgeSet → ℕ, (∀ e, c e ∈ L₂ e) → (Finset.univ.image c).card = 4) := by
  intro Q hQ
  let L₁ : cycleGraph4.edgeSet → Finset ℕ := fun e =>
    if (edgeEquiv e).1 % 2 = 0 then Finset.Ico 0 Q else Finset.Ico Q (2 * Q)
  let L₂ : cycleGraph4.edgeSet → Finset ℕ := fun e =>
    Finset.Ico ((edgeEquiv e).1 * Q) (((edgeEquiv e).1 + 1) * Q)
  have hcard : ∀ e, (L₁ e).card = Q ∧ (L₂ e).card = Q := by
    intro e
    constructor
    · dsimp [L₁]
      split_ifs
      · simp
      · rw [Nat.card_Ico]; omega
    · dsimp [L₂]
      rw [Nat.card_Ico]
      ring_nf
      omega
  have hL₁_disj : ∀ {e₁ e₂}, EdgesIncident cycleGraph4 e₁ e₂ → Disjoint (L₁ e₁) (L₁ e₂) := by
    intro e₁ e₂ h
    have hpar := incident_parity_ne h
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    dsimp [L₁] at ha1 ha2
    split_ifs at ha1 ha2 with h1 h2 h2
    · exact hpar (by omega)
    · rw [Finset.mem_Ico] at ha1 ha2; omega
    · rw [Finset.mem_Ico] at ha1 ha2; omega
    · exact hpar (by omega)
  have hL₂_disj : ∀ {e₁ e₂}, e₁ ≠ e₂ → Disjoint (L₂ e₁) (L₂ e₂) := by
    intro e₁ e₂ hne
    have hidx : (edgeEquiv e₁).1 ≠ (edgeEquiv e₂).1 := fun h =>
      hne (edgeEquiv.injective (Fin.ext h))
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    dsimp [L₂] at ha1 ha2
    rw [Finset.mem_Ico] at ha1 ha2
    rcases lt_or_gt_of_ne hidx with hlt | hgt
    · have : ((edgeEquiv e₁).1 + 1) * Q ≤ (edgeEquiv e₂).1 * Q :=
        Nat.mul_le_mul_right Q hlt
      omega
    · have : ((edgeEquiv e₂).1 + 1) * Q ≤ (edgeEquiv e₁).1 * Q :=
        Nat.mul_le_mul_right Q hgt
      omega
  refine ⟨L₁, L₂, hcard, ?_, ?_, ?_⟩
  · let φ : ∀ e : cycleGraph4.edgeSet, {c : ℕ // c ∈ L₁ e} ≃ {c : ℕ // c ∈ L₂ e} := fun e =>
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, (hcard e).1, (hcard e).2])
    refine ⟨⟨φ, ?_⟩⟩
    intro e₁ e₂ h a b
    have h1 : ¬ (equalityListIncidentCover cycleGraph4 L₁).rel h a b := by
      intro heq
      exact Finset.disjoint_left.1 (hL₁_disj h) a.2 (heq.symm ▸ b.2)
    have h2 : ¬ (equalityListIncidentCover cycleGraph4 L₂).rel h (φ e₁ a) (φ e₂ b) := by
      intro heq
      exact Finset.disjoint_left.1 (hL₂_disj h.1) (φ e₁ a).2 (heq.symm ▸ (φ e₂ b).2)
    exact iff_of_false h1 h2
  · let c : cycleGraph4.edgeSet → ℕ := fun e =>
      if (edgeEquiv e).1 % 2 = 0 then 0 else Q
    refine ⟨c, ?_, ?_, ?_⟩
    · intro e
      dsimp [c, L₁]
      split_ifs <;> rw [Finset.mem_Ico] <;> omega
    · intro e₁ e₂ hne hsh
      have hinc : EdgesIncident cycleGraph4 e₁ e₂ := ⟨hne, hsh⟩
      have hpar := incident_parity_ne hinc
      dsimp [c]
      split_ifs with h1 h2 h2
      · exfalso; exact hpar (by omega)
      · omega
      · omega
      · exfalso; exact hpar (by omega)
    · have hsub : Finset.univ.image c ⊆ ({0, Q} : Finset ℕ) := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨e, _, rfl⟩
        dsimp [c]
        split_ifs <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · intro c hc
    have hinj : Function.Injective c := by
      intro e₁ e₂ heq
      by_contra hne
      exact Finset.disjoint_left.1 (hL₂_disj hne) (hc e₁) (heq ▸ hc e₂)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simpa using Fintype.card_congr edgeEquiv

private theorem prop6_part2 :
    ∀ Q : ℕ, 1 ≤ Q →
      ∃ C : IncidentCover cycleGraph4 (fun _ => Fin Q),
        (∀ {e₁ e₂} (h : EdgesIncident cycleGraph4 e₁ e₂),
          (∀ a : Fin Q, ∃ b : Fin Q, C.rel h a b) ∧
          (∀ b : Fin Q, ∃ a : Fin Q, C.rel h a b)) ∧
        (∀ p q : Σ _e : cycleGraph4.edgeSet, Fin Q,
          Relation.ReflTransGen C.CrossAdj p q) := by
  intro Q hQ
  let step : Fin Q → Fin Q := fun a => ⟨(a.1 + 1) % Q, Nat.mod_lt _ (by omega)⟩
  let unstep : Fin Q → Fin Q := fun a => ⟨(a.1 + (Q - 1)) % Q, Nat.mod_lt _ (by omega)⟩
  have hstep_inv : ∀ a : Fin Q, unstep (step a) = a := by
    intro a
    apply Fin.ext
    dsimp [step, unstep]
    rw [Nat.mod_add_mod]
    have hEq : a.1 + 1 + (Q - 1) = a.1 + Q := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
  have hunstep_inv : ∀ a : Fin Q, step (unstep a) = a := by
    intro a
    apply Fin.ext
    dsimp [step, unstep]
    rw [Nat.mod_add_mod]
    have hEq : a.1 + (Q - 1) + 1 = a.1 + Q := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
  have hstep_inj : Function.Injective step := Function.LeftInverse.injective hstep_inv
  let C : IncidentCover cycleGraph4 (fun _ => Fin Q) :=
    { rel := fun {e₁ e₂} _ a b =>
        if edgeEquiv e₁ = 3 ∧ edgeEquiv e₂ = 0 then step a = b
        else if edgeEquiv e₁ = 0 ∧ edgeEquiv e₂ = 3 then a = step b
        else a = b
      symm := fun {e₁ e₂} _ a b h => by
        rcases edge_eq_cases e₁ with rfl | rfl | rfl | rfl <;>
          rcases edge_eq_cases e₂ with rfl | rfl | rfl | rfl <;>
          simp only [edgeEquiv_e0, edgeEquiv_e1, edgeEquiv_e2, edgeEquiv_e3] at h ⊢ <;>
          simpa using h.symm
      inj_right := fun {e₁ e₂} _ a b₁ b₂ h1 h2 => by
        split_ifs at h1 h2
        · exact h1.symm.trans h2
        · exact hstep_inj (h1.symm.trans h2)
        · exact h1.symm.trans h2 }
  refine ⟨C, ?_, ?_⟩
  · intro e₁ e₂ _
    constructor
    · intro a
      dsimp [C]
      split_ifs
      · exact ⟨step a, rfl⟩
      · exact ⟨unstep a, (hunstep_inv a).symm⟩
      · exact ⟨a, rfl⟩
    · intro b
      dsimp [C]
      split_ifs
      · exact ⟨unstep b, hunstep_inv b⟩
      · exact ⟨step b, rfl⟩
      · exact ⟨b, rfl⟩
  · have h01 : ∀ a : Fin Q, C.CrossAdj ⟨e0, a⟩ ⟨e1, a⟩ := fun a =>
      ⟨incident_iff_adj_idx.2 (by simp [edgeEquiv_e0, edgeEquiv_e1]),
        by simp [C, edgeEquiv_e0, edgeEquiv_e1]⟩
    have h12 : ∀ a : Fin Q, C.CrossAdj ⟨e1, a⟩ ⟨e2, a⟩ := fun a =>
      ⟨incident_iff_adj_idx.2 (by simp [edgeEquiv_e1, edgeEquiv_e2]),
        by simp [C, edgeEquiv_e1, edgeEquiv_e2]⟩
    have h23 : ∀ a : Fin Q, C.CrossAdj ⟨e2, a⟩ ⟨e3, a⟩ := fun a =>
      ⟨incident_iff_adj_idx.2 (by simp [edgeEquiv_e2, edgeEquiv_e3]),
        by simp [C, edgeEquiv_e2, edgeEquiv_e3]⟩
    have h30 : ∀ a : Fin Q, C.CrossAdj ⟨e3, a⟩ ⟨e0, step a⟩ := fun a =>
      ⟨incident_iff_adj_idx.2 (by simp [edgeEquiv_e3, edgeEquiv_e0]),
        by simp [C, edgeEquiv_e3, edgeEquiv_e0]⟩
    have hsym : ∀ {x y}, C.CrossAdj x y → C.CrossAdj y x := fun {x y} ⟨h, hr⟩ =>
      ⟨⟨h.1.symm, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩, C.symm h x.2 y.2 hr⟩
    have hturn : ∀ a : Fin Q, Relation.ReflTransGen C.CrossAdj ⟨e0, a⟩ ⟨e0, step a⟩ := fun a =>
      Relation.ReflTransGen.head (h01 a) <|
      Relation.ReflTransGen.head (h12 a) <|
      Relation.ReflTransGen.head (h23 a) <|
      Relation.ReflTransGen.single (h30 a)
    have hiter : ∀ (k : ℕ) (a : Fin Q),
        Relation.ReflTransGen C.CrossAdj ⟨e0, a⟩ ⟨e0, ⟨(a.1 + k) % Q, Nat.mod_lt _ (by omega)⟩⟩ := by
      intro k
      induction k with
      | zero =>
        intro a
        have hEq : (⟨(a.1 + 0) % Q, Nat.mod_lt _ (by omega)⟩ : Fin Q) = a := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt a.2]
        rw [hEq]
      | succ k ih =>
        intro a
        refine (ih a).trans ?_
        have hEq : step ⟨(a.1 + k) % Q, Nat.mod_lt _ (by omega)⟩ =
            ⟨(a.1 + (k + 1)) % Q, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          dsimp [step]
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simpa [hEq] using hturn ⟨(a.1 + k) % Q, Nat.mod_lt _ (by omega)⟩
    have he0_all : ∀ a b : Fin Q, Relation.ReflTransGen C.CrossAdj ⟨e0, a⟩ ⟨e0, b⟩ := by
      intro a b
      let k : ℕ := (b.1 + Q - a.1) % Q
      have hEq : (⟨(a.1 + k) % Q, Nat.mod_lt _ (by omega)⟩ : Fin Q) = b := by
        apply Fin.ext
        dsimp [k]
        rw [Nat.add_mod_mod]
        have ha : a.1 < Q := a.2
        have hb : b.1 < Q := b.2
        have hsum : a.1 + (b.1 + Q - a.1) = b.1 + Q := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      simpa [hEq] using hiter k a
    have hto_e0 : ∀ (e : cycleGraph4.edgeSet) (a : Fin Q),
        Relation.ReflTransGen C.CrossAdj ⟨e, a⟩ ⟨e0, a⟩ := by
      intro e a
      rcases edge_eq_cases e with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (hsym (h01 a))
      · exact Relation.ReflTransGen.head (hsym (h12 a)) (Relation.ReflTransGen.single (hsym (h01 a)))
      · exact Relation.ReflTransGen.head (hsym (h23 a)) <|
          Relation.ReflTransGen.head (hsym (h12 a)) (Relation.ReflTransGen.single (hsym (h01 a)))
    have hfrom_e0 : ∀ (e : cycleGraph4.edgeSet) (a : Fin Q),
        Relation.ReflTransGen C.CrossAdj ⟨e0, a⟩ ⟨e, a⟩ := by
      intro e a
      rcases edge_eq_cases e with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (h01 a)
      · exact Relation.ReflTransGen.head (h01 a) (Relation.ReflTransGen.single (h12 a))
      · exact Relation.ReflTransGen.head (h01 a) <|
          Relation.ReflTransGen.head (h12 a) (Relation.ReflTransGen.single (h23 a))
    intro p q
    exact (hto_e0 p.1 p.2).trans ((he0_all p.2 q.2).trans (hfrom_e0 q.1 q.2))

end PropCover

/-- **Proposition 6 (`prop:cover`)**: Incident-pair correspondence barriers on `C₄`. -/
theorem prop6_cover : Section10PropCoverStmt :=
  ⟨PropCover.prop6_part1, PropCover.prop6_part2⟩

end CFJM.DesignsAndBarriers
