import CFJM.Erasure.HyperHost

/-!
# Deterministic Hypergraph Erasure, Rooted Counts, Mixed Squares, and Locality

Provides the deterministic Section 4.4–4.5 erasure map `hyperErase` for `r`-uniform hypergraphs
(`bergeCommon` and `partialList`) together with:
- Properness and full Berge-acyclicity (`hyperErase_acyclic`) when short cycles `< g` are absent.
- Half-path extraction (`hyperPath_extract_half`) and avoiding-root segment extraction
  (`hyperPath_extract_seg_avoid`) for `L`-paths.
- Deterministic blank-degree bound (`hyperErase_blankDeg_le`) via `hyperZPairs` and `hyperPathPairs`.
- Deterministic mixed-square opposite count bound (`card_hyperMixedSquareOpposites_le`) via
  `hyperMixedSquareColors` and `K_sq = r^2 * (r - 1)^2 * m₀`.
- Ground-ball locality lemmas showing all predicates depend only on `Φ` inside bounded `hyperEdgeBall`.
-/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

section HyperErasureDet

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)

/-- Parity helper for alternating color selection after a shift `s + k`. -/
lemma alt_color_shift_add {α : Type*} (c₁ c₂ : α) (s k : ℕ) :
    (if Even (s + k) then c₁ else c₂) =
      (if Even k then (if Even s then c₁ else c₂) else (if Even s then c₂ else c₁)) := by
  by_cases hs : Even s <;> by_cases hk : Even k
  · have h : Even (s + k) := hs.add hk
    simp [hs, hk, h]
  · have h : ¬ Even (s + k) := by
      rw [Nat.not_even_iff_odd] at hk ⊢
      exact hs.add_odd hk
    simp [hs, hk, h]
  · have h : ¬ Even (s + k) := by
      rw [Nat.not_even_iff_odd] at hs ⊢
      exact hs.add_even hk
    simp [hs, hk, h]
  · have h : Even (s + k) := by
      rw [Nat.not_even_iff_odd] at hs hk
      exact hs.add_odd hk
    simp [hs, hk, h]

/-- Parity helper for alternating color selection after a downward shift `s - k` (`k ≤ s`). -/
lemma alt_color_shift_sub {α : Type*} (c₁ c₂ : α) {s k : ℕ} (hks : k ≤ s) :
    (if Even (s - k) then c₁ else c₂) =
      (if Even k then (if Even s then c₁ else c₂) else (if Even s then c₂ else c₁)) := by
  have heq : (s - k) + k = s := Nat.sub_add_cancel hks
  by_cases hs : Even s <;> by_cases hk : Even k
  · have h : Even (s - k) := by
      rcases hs with ⟨a, ha⟩; rcases hk with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    simp [hs, hk, h]
  · have h : ¬ Even (s - k) := by
      intro hsub
      have := hsub.add (show Even k by
        rcases hs with ⟨a, ha⟩; rcases hsub with ⟨b, hb⟩; exact ⟨a - b, by omega⟩)
      exact hk (by rcases hs with ⟨a, ha⟩; rcases hsub with ⟨b, hb⟩; exact ⟨a - b, by omega⟩)
    simp [hs, hk, h]
  · have h : ¬ Even (s - k) := by
      intro hsub; exact hs (heq ▸ hsub.add hk)
    simp [hs, hk, h]
  · have h : Even (s - k) := by
      rw [Nat.not_even_iff_odd] at hs hk
      rcases hs with ⟨a, ha⟩; rcases hk with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    simp [hs, hk, h]

/-- Edge `e` lies on an alternating Berge cycle in `Φ` of length in `[g, L]`. -/
def HyperOnAltCycle (Φ : Fin m → Option (Fin N)) (g L : ℕ) (e : Fin m) : Prop :=
  ∃ (j : ℕ), g ≤ j ∧ j ≤ L ∧
    ∃ (cyc : BergeCycle H j) (c₁ c₂ : Fin N), c₁ ≠ c₂ ∧
      (∃ i : Fin j, cyc.es i = e) ∧
      ∀ i : Fin j, Φ (cyc.es i) = some (if Even i.1 then c₁ else c₂)

/-- Edge `e` lies on a simple alternating Berge path in `Φ` of length `len`. -/
def HyperOnAltPath (Φ : Fin m → Option (Fin N)) (len : ℕ) (e : Fin m) : Prop :=
  ∃ (P : BergePath H len) (c₁ c₂ : Fin N), c₁ ≠ c₂ ∧
    (∃ i : Fin len, P.es i = e) ∧
    ∀ i : Fin len, Φ (P.es i) = some (if Even i.1 then c₁ else c₂)

/-- Post-erasure partial hypergraph coloring: erase all edges on alternating Berge cycles of length
in `[g, L]` or alternating simple Berge `L`-paths. -/
def hyperErase (g L : ℕ) (Φ : Fin m → Option (Fin N)) (e : Fin m) : Option (Fin N) :=
  if HyperOnAltCycle H Φ g L e ∨ HyperOnAltPath H Φ L e then none else Φ e

/-- Blank degree at vertex `v` in a partial hypergraph coloring. -/
def hyperBlankDeg (Φ : Fin m → Option (Fin N)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m => v ∈ H.verts e ∧ Φ e = none).card

/-- Unordered color pairs `p` (`p.1 < p.2`) on alternating Berge cycles of length in `[g, L]`
having an edge containing vertex `v`. -/
def hyperZPairs (g L : ℕ) (Φ : Fin m → Option (Fin N)) (v : Fin n) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧ ∃ (j : ℕ), g ≤ j ∧ j ≤ L ∧ Even j ∧
      ∃ (cyc : BergeCycle H j) (i₀ : Fin j) (c₁ c₂ : Fin N),
        c₁ ≠ c₂ ∧ p = (min c₁ c₂, max c₁ c₂) ∧ v ∈ H.verts (cyc.es i₀) ∧
        ∀ i : Fin j, Φ (cyc.es i) = some (if Even i.1 then c₁ else c₂)

/-- Unordered color pairs `p` (`p.1 < p.2`) on simple alternating Berge paths of length `nlen`
starting at vertex `v`. -/
def hyperPathPairs (nlen : ℕ) (Φ : Fin m → Option (Fin N)) (v : Fin n) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧ ∃ (P : BergePath H nlen) (c₁ c₂ : Fin N),
      c₁ ≠ c₂ ∧ p = (min c₁ c₂, max c₁ c₂) ∧ P.vs 0 = v ∧
      ∀ i : Fin nlen, Φ (P.es i) = some (if Even i.1 then c₁ else c₂)

/-- Distinct side colors `a` witnessing a mixed Berge square at blank root `e`. -/
def hyperMixedSquareColors (Φ : Fin m → Option (Fin N)) (e : Fin m) : Finset (Fin N) :=
  Finset.univ.filter fun a =>
    Φ e = none ∧
    ∃ (f arm₁ arm₂ : Fin m) (v₁ v₂ w₁ w₂ : Fin n),
      f ≠ e ∧ Φ f = none ∧
      arm₁ ≠ arm₂ ∧ arm₁ ≠ e ∧ arm₁ ≠ f ∧ arm₂ ≠ e ∧ arm₂ ≠ f ∧
      Φ arm₁ = some a ∧ Φ arm₂ = some a ∧
      v₁ ∈ H.verts e ∧ v₂ ∈ H.verts e ∧ v₁ ≠ v₂ ∧
      w₁ ∈ H.verts f ∧ w₂ ∈ H.verts f ∧ w₁ ≠ w₂ ∧
      v₁ ≠ w₁ ∧ v₁ ≠ w₂ ∧ v₂ ≠ w₁ ∧ v₂ ≠ w₂ ∧
      v₁ ∈ H.verts arm₁ ∧ w₁ ∈ H.verts arm₁ ∧
      v₂ ∈ H.verts arm₂ ∧ w₂ ∈ H.verts arm₂

lemma hyperErase_eq_some_imp {g L : ℕ} {Φ : Fin m → Option (Fin N)} {e : Fin m} {c : Fin N}
    (h : hyperErase H g L Φ e = some c) :
    Φ e = some c ∧ ¬ HyperOnAltCycle H Φ g L e ∧ ¬ HyperOnAltPath H Φ L e := by
  unfold hyperErase at h
  by_cases her : HyperOnAltCycle H Φ g L e ∨ HyperOnAltPath H Φ L e
  · simp only [her, ↓reduceIte] at h
    exact (Option.some_ne_none _ h.symm).elim
  · simp only [her, ↓reduceIte] at h
    exact ⟨h, (not_or.1 her).1, (not_or.1 her).2⟩

lemma hyperErase_proper {g L : ℕ} {Φ : Fin m → Option (Fin N)}
    (hprop : IsProperPartialHyperEdgeColoring H Φ) :
    IsProperPartialHyperEdgeColoring H (hyperErase H g L Φ) := by
  intro e₁ e₂ hne hnd c h1 h2
  exact hprop e₁ e₂ hne hnd c (hyperErase_eq_some_imp H h1).1 (hyperErase_eq_some_imp H h2).1

/-- Full Berge-acyclicity of `hyperErase H g L Φ` whenever `Φ` is proper and has no bichromatic
Berge cycle of length in `[4, g - 2]` (for even `g ≥ 4`). -/
lemma hyperErase_acyclic {g L : ℕ} (hg4 : 4 ≤ g) (hge : Even g) (hL1 : 1 ≤ L)
    {Φ : Fin m → Option (Fin N)}
    (hprop : IsProperPartialHyperEdgeColoring H Φ)
    (hnoshort : ∀ (k : ℕ), 4 ≤ k → k ≤ g - 2 → ∀ (cyc : BergeCycle H k) (c₁ c₂ : Fin N),
      ∃ i : Fin k, Φ (cyc.es i) ≠ some c₁ ∧ Φ (cyc.es i) ≠ some c₂) :
    IsBergeAcyclicPartialEdgeColoring H (hyperErase H g L Φ) := by
  refine ⟨hyperErase_proper H hprop, ?_⟩
  intro k hk4 cyc c₁ c₂
  by_contra hall
  push Not at hall
  have hcol1 : ∀ i : Fin k, hyperErase H g L Φ (cyc.es i) = some c₁ ∨
      hyperErase H g L Φ (cyc.es i) = some c₂ := by
    intro i
    by_cases h1 : hyperErase H g L Φ (cyc.es i) = some c₁
    · exact Or.inl h1
    · exact Or.inr (hall i h1)
  have hcol0 : ∀ i : Fin k, Φ (cyc.es i) = some c₁ ∨ Φ (cyc.es i) = some c₂ := fun i =>
    (hcol1 i).elim (fun h => Or.inl (hyperErase_eq_some_imp H h).1)
      (fun h => Or.inr (hyperErase_eq_some_imp H h).1)
  have hnot_er : ∀ i : Fin k,
      ¬ HyperOnAltCycle H Φ g L (cyc.es i) ∧ ¬ HyperOnAltPath H Φ L (cyc.es i) := fun i =>
    (hcol1 i).elim (fun h => (hyperErase_eq_some_imp H h).2)
      (fun h => (hyperErase_eq_some_imp H h).2)
  obtain ⟨heven, a, b, hab, _, halt⟩ := bergeCycle_bichromatic_even_alt H hprop cyc hcol0
  by_cases hkg : k < g
  · have hkle : k ≤ g - 2 := by
      rcases heven with ⟨q₁, hq₁⟩
      rcases hge with ⟨q₂, hq₂⟩
      omega
    obtain ⟨i, hi1, hi2⟩ := hnoshort k hk4 hkle cyc c₁ c₂
    exact (hcol0 i).elim hi1 hi2
  · by_cases hkL : k ≤ L
    · have h0 : HyperOnAltCycle H Φ g L (cyc.es ⟨0, by omega⟩) :=
        ⟨k, by omega, hkL, cyc, a, b, hab, ⟨⟨0, by omega⟩, rfl⟩, halt⟩
      exact (hnot_er ⟨0, by omega⟩).1 h0
    · -- `L < k`: extract an alternating `L`-path prefix starting at `0`
      let P : BergePath H L := {
        vs := fun t => cyc.vs ⟨t.1, by omega⟩
        es := fun t => cyc.es ⟨t.1, by omega⟩
        vs_inj := fun t₁ t₂ h => Fin.ext (by
          have := congrArg Fin.val (cyc.vs_inj h); dsimp only at this; omega)
        es_inj := fun t₁ t₂ h => Fin.ext (by
          have := congrArg Fin.val (cyc.es_inj h); dsimp only at this; omega)
        inc_left := fun t => cyc.inc_left ⟨t.1, by omega⟩
        inc_right := fun t => by
          have hr := cyc.inc_right ⟨t.1, by omega⟩
          have hmod : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          convert hr using 2
          exact Fin.ext hmod.symm
      }
      have hLpos : 0 < L := by omega
      have h0 : HyperOnAltPath H Φ L (cyc.es ⟨0, by omega⟩) :=
        ⟨P, a, b, hab, ⟨⟨0, hLpos⟩, rfl⟩, fun t => halt ⟨t.1, by omega⟩⟩
      exact (hnot_er ⟨0, by omega⟩).2 h0

/-- From any edge `P.es i₀` of an alternating `L`-path (`16 ≤ L`, `Even L`) and ANY vertex
`v ∈ H.verts (P.es i₀)` (displayed or non-displayed), extract an alternating simple Berge path
of length `L / 2` starting at `v` with the same color pair. -/
lemma hyperPath_extract_half {L : ℕ} (hL : 16 ≤ L) (_hLe : Even L)
    {Φ : Fin m → Option (Fin N)} (P : BergePath H L) {c₁ c₂ : Fin N} (hc12 : c₁ ≠ c₂)
    (hcol : ∀ i : Fin L, Φ (P.es i) = some (if Even i.1 then c₁ else c₂))
    (i₀ : Fin L) {v : Fin n} (hv : v ∈ H.verts (P.es i₀)) :
    (min c₁ c₂, max c₁ c₂) ∈ hyperPathPairs H (L / 2) Φ v := by
  have hlt : min c₁ c₂ < max c₁ c₂ := lt_of_le_of_ne (min_le_max) fun heq => by
    rcases le_total c₁ c₂ with h | h
    · rw [min_eq_left h, max_eq_right h] at heq; exact hc12 heq
    · rw [min_eq_right h, max_eq_left h] at heq; exact hc12 heq.symm
  have hpair_symm : (min c₂ c₁, max c₂ c₁) = (min c₁ c₂, max c₁ c₂) :=
    Prod.ext (min_comm c₂ c₁) (max_comm c₂ c₁)
  have hpair_if : ∀ s : ℕ,
      (min (if Even s then c₁ else c₂) (if Even s then c₂ else c₁),
        max (if Even s then c₁ else c₂) (if Even s then c₂ else c₁)) =
      (min c₁ c₂, max c₁ c₂) := by
    intro s; split_ifs <;> simp [hpair_symm]
  have hne_if : ∀ s : ℕ, (if Even s then c₁ else c₂) ≠ (if Even s then c₂ else c₁) := by
    intro s; split_ifs; exact hc12; exact hc12.symm
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, ?_⟩
  by_cases hdisp : ∃ t : Fin (L + 1), P.vs t = v
  · rcases hdisp with ⟨t, rfl⟩
    by_cases htl : t.1 ≤ L / 2
    · -- Forward subpath of length `L / 2` from `t`
      let Q : BergePath H (L / 2) := {
        vs := fun k => P.vs ⟨t.1 + k.1, by omega⟩
        es := fun k => P.es ⟨t.1 + k.1, by omega⟩
        vs_inj := fun k₁ k₂ h => Fin.ext (by
          have := congrArg Fin.val (P.vs_inj h); dsimp only at this; omega)
        es_inj := fun k₁ k₂ h => Fin.ext (by
          have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega)
        inc_left := fun k => P.inc_left ⟨t.1 + k.1, by omega⟩
        inc_right := fun k => by
          have hr := P.inc_right ⟨t.1 + k.1, by omega⟩
          convert hr using 2
          exact Fin.ext (by simp [Fin.val_succ]; omega)
      }
      refine ⟨Q, if Even t.1 then c₁ else c₂, if Even t.1 then c₂ else c₁,
        hne_if t.1, (hpair_if t.1).symm, by dsimp [Q], fun k => ?_⟩
      dsimp [Q]
      rw [hcol ⟨t.1 + k.1, by omega⟩, alt_color_shift_add]
    · -- Backward subpath of length `L / 2` from `t`
      let Q : BergePath H (L / 2) := {
        vs := fun k => P.vs ⟨t.1 - k.1, by omega⟩
        es := fun k => P.es ⟨t.1 - 1 - k.1, by omega⟩
        vs_inj := fun k₁ k₂ h => Fin.ext (by
          have := congrArg Fin.val (P.vs_inj h); dsimp only at this; omega)
        es_inj := fun k₁ k₂ h => Fin.ext (by
          have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega)
        inc_left := fun k => by
          have hr := P.inc_right ⟨t.1 - 1 - k.1, by omega⟩
          convert hr using 2; exact Fin.ext (by simp [Fin.val_castSucc]; omega)
        inc_right := fun k => by
          have hl := P.inc_left ⟨t.1 - 1 - k.1, by omega⟩
          convert hl using 2; exact Fin.ext (by simp [Fin.val_succ]; omega)
      }
      refine ⟨Q, if Even (t.1 - 1) then c₁ else c₂, if Even (t.1 - 1) then c₂ else c₁,
        hne_if (t.1 - 1), (hpair_if (t.1 - 1)).symm, by dsimp [Q],
        fun k => ?_⟩
      dsimp [Q]
      rw [hcol ⟨t.1 - 1 - k.1, by omega⟩, alt_color_shift_sub c₁ c₂ (by omega)]
  · push Not at hdisp
    by_cases hi : i₀.1 < L / 2
    · -- Prepend non-displayed `v` onto `P.es i₀` and go forward
      let Q : BergePath H (L / 2) := {
        vs := fun k => if k.1 = 0 then v else P.vs ⟨i₀.1 + k.1, by omega⟩
        es := fun k => P.es ⟨i₀.1 + k.1, by omega⟩
        vs_inj := fun k₁ k₂ h => by
          dsimp only at h
          by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0 <;> simp only [h1, h2] at h
          · exact Fin.ext (h1.trans h2.symm)
          · exact (hdisp _ h.symm).elim
          · exact (hdisp _ h).elim
          · have := congrArg Fin.val (P.vs_inj h); dsimp only at this; exact Fin.ext (by omega)
        es_inj := fun k₁ k₂ h => Fin.ext (by
          have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega)
        inc_left := fun k => by
          by_cases hk0 : k.1 = 0
          · simp only [Fin.val_castSucc, hk0, ↓reduceIte]
            convert hv using 2
          · simp only [Fin.val_castSucc, hk0, ↓reduceIte]
            exact P.inc_left ⟨i₀.1 + k.1, by omega⟩
        inc_right := fun k => by
          have hne : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
          simp only [hne, ↓reduceIte]
          have hr := P.inc_right ⟨i₀.1 + k.1, by omega⟩
          convert hr using 2
          exact Fin.ext (by simp [Fin.val_succ]; omega)
      }
      refine ⟨Q, if Even i₀.1 then c₁ else c₂, if Even i₀.1 then c₂ else c₁,
        hne_if i₀.1, (hpair_if i₀.1).symm, by simp [Q], fun k => ?_⟩
      dsimp [Q]
      rw [hcol ⟨i₀.1 + k.1, by omega⟩, alt_color_shift_add]
    · -- Prepend non-displayed `v` onto `P.es i₀` and go backward
      let Q : BergePath H (L / 2) := {
        vs := fun k => if k.1 = 0 then v else P.vs ⟨i₀.1 + 1 - k.1, by omega⟩
        es := fun k => P.es ⟨i₀.1 - k.1, by omega⟩
        vs_inj := fun k₁ k₂ h => by
          dsimp only at h
          by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0 <;> simp only [h1, h2] at h
          · exact Fin.ext (h1.trans h2.symm)
          · exact (hdisp _ h.symm).elim
          · exact (hdisp _ h).elim
          · have := congrArg Fin.val (P.vs_inj h); dsimp only at this; exact Fin.ext (by omega)
        es_inj := fun k₁ k₂ h => Fin.ext (by
          have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega)
        inc_left := fun k => by
          by_cases hk0 : k.1 = 0
          · simp only [Fin.val_castSucc, hk0, ↓reduceIte]
            convert hv using 2
          · simp only [Fin.val_castSucc, hk0, ↓reduceIte]
            have hr := P.inc_right ⟨i₀.1 - k.1, by omega⟩
            convert hr using 2; exact Fin.ext (by simp; omega)
        inc_right := fun k => by
          have hne : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
          simp only [hne, ↓reduceIte]
          have hl := P.inc_left ⟨i₀.1 - k.1, by omega⟩
          convert hl using 2; exact Fin.ext (by simp [Fin.val_succ])
      }
      refine ⟨Q, if Even i₀.1 then c₁ else c₂, if Even i₀.1 then c₂ else c₁,
        hne_if i₀.1, (hpair_if i₀.1).symm, by simp [Q], fun k => ?_⟩
      dsimp [Q]
      rw [hcol ⟨i₀.1 - k.1, by omega⟩, alt_color_shift_sub c₁ c₂ (by omega)]

/-- From an edge `f = P.es i₀` of an alternating `L`-path (`16 ≤ L`, `Even L`), extract an
alternating simple Berge segment `Q` of length `L / 2 - 1` starting at a vertex of `f`, avoiding
`f`, whose edges all lie on `P` (hence are erased) and whose colors alternate starting from the
other color `c_other`. -/
lemma hyperPath_extract_seg_avoid {L : ℕ} (hL : 16 ≤ L)
    {Φ : Fin m → Option (Fin N)} (P : BergePath H L) {c₁ c₂ : Fin N} (hc12 : c₁ ≠ c₂)
    (hcol : ∀ i : Fin L, Φ (P.es i) = some (if Even i.1 then c₁ else c₂))
    (i₀ : Fin L) :
    ∃ (Q : BergePath H (L / 2 - 1)) (c_f c_other : Fin N),
      c_f ≠ c_other ∧
      Φ (P.es i₀) = some c_f ∧
      Q.vs 0 ∈ H.verts (P.es i₀) ∧
      (∀ t : Fin (L / 2 - 1), ∃ i : Fin L, Q.es t = P.es i) ∧
      (∀ t : Fin (L / 2 - 1), Q.es t ≠ P.es i₀) ∧
      (∀ t : Fin (L / 2 - 1), Φ (Q.es t) = some (if Even t.1 then c_other else c_f)) := by
  let c_f := if Even i₀.1 then c₁ else c₂
  let c_other := if Even i₀.1 then c₂ else c₁
  have hne : c_f ≠ c_other := by dsimp [c_f, c_other]; split_ifs; exact hc12; exact hc12.symm
  have hcf : Φ (P.es i₀) = some c_f := hcol i₀
  by_cases hi : i₀.1 < L / 2
  · let Q : BergePath H (L / 2 - 1) := {
      vs := fun k => P.vs ⟨i₀.1 + 1 + k.1, by omega⟩
      es := fun k => P.es ⟨i₀.1 + 1 + k.1, by omega⟩
      vs_inj := fun k₁ k₂ h => Fin.ext (by
        have := congrArg Fin.val (P.vs_inj h); dsimp only at this; omega)
      es_inj := fun k₁ k₂ h => Fin.ext (by
        have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega)
      inc_left := fun k => P.inc_left ⟨i₀.1 + 1 + k.1, by omega⟩
      inc_right := fun k => by
        have hr := P.inc_right ⟨i₀.1 + 1 + k.1, by omega⟩
        convert hr using 2
        exact Fin.ext (by simp [Fin.val_succ]; omega)
    }
    refine ⟨Q, c_f, c_other, hne, hcf, ?_, fun t => ⟨⟨i₀.1 + 1 + t.1, by omega⟩, rfl⟩,
      fun t h => by have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega, fun t => ?_⟩
    · dsimp [Q]; convert P.inc_right i₀ using 2; exact Fin.ext (by simp [Fin.val_succ])
    · dsimp [Q]
      rw [hcol ⟨i₀.1 + 1 + t.1, by omega⟩, alt_color_shift_add]
      have hpar : Even (i₀.1 + 1) ↔ ¬ Even i₀.1 := Nat.even_add_one
      by_cases h0 : Even i₀.1
      · have hn : ¬ Even (i₀.1 + 1) := fun h => (hpar.1 h) h0
        simp [c_f, c_other, h0, hn]
      · have hy : Even (i₀.1 + 1) := hpar.2 h0
        simp [c_f, c_other, h0, hy]
  · let Q : BergePath H (L / 2 - 1) := {
      vs := fun k => P.vs ⟨i₀.1 - k.1, by omega⟩
      es := fun k => P.es ⟨i₀.1 - 1 - k.1, by omega⟩
      vs_inj := fun k₁ k₂ h => Fin.ext (by
        have := congrArg Fin.val (P.vs_inj h); dsimp only at this; omega)
      es_inj := fun k₁ k₂ h => Fin.ext (by
        have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega)
      inc_left := fun k => by
        have hr := P.inc_right ⟨i₀.1 - 1 - k.1, by omega⟩
        convert hr using 2; exact Fin.ext (by simp [Fin.val_castSucc]; omega)
      inc_right := fun k => by
        have hl := P.inc_left ⟨i₀.1 - 1 - k.1, by omega⟩
        convert hl using 2; exact Fin.ext (by simp [Fin.val_succ]; omega)
    }
    refine ⟨Q, c_f, c_other, hne, hcf, ?_, fun t => ⟨⟨i₀.1 - 1 - t.1, by omega⟩, rfl⟩,
      fun t h => by have := congrArg Fin.val (P.es_inj h); dsimp only at this; omega, fun t => ?_⟩
    · dsimp [Q]; convert P.inc_left i₀ using 2; exact Fin.ext (by simp)
    · dsimp [Q]
      rw [hcol ⟨i₀.1 - 1 - t.1, by omega⟩, alt_color_shift_sub c₁ c₂ (by omega)]
      have hpar : Even (i₀.1 - 1) ↔ ¬ Even i₀.1 := by
        have hEq : (i₀.1 - 1) + 1 = i₀.1 := by omega
        rw [← hEq, Nat.even_add_one]; tauto
      by_cases h0 : Even i₀.1
      · have hn : ¬ Even (i₀.1 - 1) := fun h => (hpar.1 h) h0
        simp [c_f, c_other, h0, hn]
      · have hy : Even (i₀.1 - 1) := hpar.2 h0
        simp [c_f, c_other, h0, hy]

/-- Deterministic blank-degree bound after erasure: every erased edge at `v` puts its color pair in
`hyperZPairs` or `hyperPathPairs`, and properness gives at most 2 edges at `v` per color pair. -/
lemma hyperErase_blankDeg_le {g L : ℕ} (hL : 16 ≤ L) (hLe : Even L)
    {Φ : Fin m → Option (Fin N)} (hprop : IsProperPartialHyperEdgeColoring H Φ) (v : Fin n) :
    hyperBlankDeg H (hyperErase H g L Φ) v ≤
      hyperBlankDeg H Φ v + 2 * (hyperZPairs H g L Φ v).card +
        2 * (hyperPathPairs H (L / 2) Φ v).card := by
  let S_all := Finset.univ.filter fun e : Fin m => v ∈ H.verts e ∧ hyperErase H g L Φ e = none
  let S_init := Finset.univ.filter fun e : Fin m => v ∈ H.verts e ∧ Φ e = none
  let S_cyc := Finset.univ.filter fun e : Fin m =>
    v ∈ H.verts e ∧ (Φ e).isSome ∧ HyperOnAltCycle H Φ g L e
  let S_path := Finset.univ.filter fun e : Fin m =>
    v ∈ H.verts e ∧ (Φ e).isSome ∧ HyperOnAltPath H Φ L e
  have hsub : S_all ⊆ S_init ∪ S_cyc ∪ S_path := by
    intro e he
    rcases (Finset.mem_filter.1 he).2 with ⟨hve, her⟩
    cases hΦ : Φ e with
    | none =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve, hΦ⟩))
    | some c =>
      unfold hyperErase at her
      split_ifs at her with hcond
      · rcases hcond with hc | hp
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve, by simp [hΦ], hc⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve, by simp [hΦ], hp⟩)
      · rw [hΦ] at her; exact (Option.some_ne_none _ her).elim
  -- Helper: any set of colored edges at `v` whose colors are covered by a set of pairs `Ps`
  -- has cardinality `≤ 2 * Ps.card` (since `Φ` is proper, each color appears on `≤ 1` edge at `v`)
  have hbound_by_pairs : ∀ (S : Finset (Fin m)) (Ps : Finset (Fin N × Fin N)),
      (∀ e ∈ S, v ∈ H.verts e ∧ ∃ c, Φ e = some c ∧ ∃ p ∈ Ps, c = p.1 ∨ c = p.2) →
      S.card ≤ 2 * Ps.card := by
    intro S Ps hcov
    rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · simp
    let cols : Finset (Fin N) := Ps.biUnion fun p => {p.1, p.2}
    have hcols_card : cols.card ≤ 2 * Ps.card := by
      calc cols.card
          ≤ ∑ p ∈ Ps, ({p.1, p.2} : Finset (Fin N)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Ps, 2 := Finset.sum_le_sum fun p _ => Finset.card_le_two
        _ = 2 * Ps.card := by simp [Nat.mul_comm]
    -- Map each `e ∈ S` to its color `c ∈ cols`; properness makes this injective on `S`
    let cDefault : Fin N := (hcov e₀ he₀).2.choose
    let colOf : Fin m → Fin N := fun e =>
      if h : e ∈ S then (hcov e h).2.choose else cDefault
    have himg_sub : S.image colOf ⊆ cols := by
      intro c hc
      rcases Finset.mem_image.1 hc with ⟨e, heS, rfl⟩
      dsimp [colOf]
      simp only [heS, ↓reduceDIte]
      rcases (hcov e heS).2.choose_spec with ⟨_, p, hpPs, hcp⟩
      refine Finset.mem_biUnion.2 ⟨p, hpPs, ?_⟩
      exact Finset.mem_insert.2 (hcp.imp id Finset.mem_singleton.2)
    have hinj : Set.InjOn colOf (S : Set (Fin m)) := by
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      dsimp [colOf] at heq
      have he₁' : e₁ ∈ S := he₁
      have he₂' : e₂ ∈ S := he₂
      simp only [he₁', he₂', ↓reduceDIte] at heq
      have hc1 := (hcov e₁ he₁').2.choose_spec.1
      have hc2 := (hcov e₂ he₂').2.choose_spec.1
      rw [← heq] at hc2
      have hnd : ¬ Disjoint (H.verts e₁) (H.verts e₂) :=
        Finset.not_disjoint_iff.2 ⟨v, (hcov e₁ he₁').1, (hcov e₂ he₂').1⟩
      exact hprop e₁ e₂ hne hnd _ hc1 hc2
    calc S.card = (S.image colOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ cols.card := Finset.card_le_card himg_sub
      _ ≤ 2 * Ps.card := hcols_card
  have hcyc_le : S_cyc.card ≤ 2 * (hyperZPairs H g L Φ v).card := by
    refine hbound_by_pairs S_cyc (hyperZPairs H g L Φ v) fun e he => ?_
    rcases (Finset.mem_filter.1 he).2 with ⟨hve, _, j, hgj, hjL, cyc, c₁, c₂, hc12, ⟨i₀, hi₀⟩, hcol⟩
    have hlt : min c₁ c₂ < max c₁ c₂ := lt_of_le_of_ne min_le_max fun heq => by
      rcases le_total c₁ c₂ with h | h
      · rw [min_eq_left h, max_eq_right h] at heq; exact hc12 heq
      · rw [min_eq_right h, max_eq_left h] at heq; exact hc12 heq.symm
    have heven_j : Even j := by
      have hcol2 : ∀ i : Fin j, Φ (cyc.es i) = some c₁ ∨ Φ (cyc.es i) = some c₂ := fun i => by
        rw [hcol i]; split_ifs <;> simp
      exact (bergeCycle_bichromatic_even_alt H hprop cyc hcol2).1
    have hpMem : (min c₁ c₂, max c₁ c₂) ∈ hyperZPairs H g L Φ v :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, j, hgj, hjL, heven_j, cyc, i₀, c₁, c₂,
        hc12, rfl, hi₀.symm ▸ hve, hcol⟩
    refine ⟨hve, if Even i₀.1 then c₁ else c₂, hi₀ ▸ hcol i₀,
      (min c₁ c₂, max c₁ c₂), hpMem, ?_⟩
    rcases le_total c₁ c₂ with h | h
    · rw [min_eq_left h, max_eq_right h]; split_ifs <;> simp
    · rw [min_eq_right h, max_eq_left h]; split_ifs <;> simp
  have hpath_le : S_path.card ≤ 2 * (hyperPathPairs H (L / 2) Φ v).card := by
    refine hbound_by_pairs S_path (hyperPathPairs H (L / 2) Φ v) fun e he => ?_
    rcases (Finset.mem_filter.1 he).2 with ⟨hve, _, P, c₁, c₂, hc12, ⟨i₀, hi₀⟩, hcol⟩
    have hpMem := hyperPath_extract_half H hL hLe P hc12 hcol i₀ (hi₀.symm ▸ hve)
    refine ⟨hve, if Even i₀.1 then c₁ else c₂, hi₀ ▸ hcol i₀,
      (min c₁ c₂, max c₁ c₂), hpMem, ?_⟩
    rcases le_total c₁ c₂ with h | h
    · rw [min_eq_left h, max_eq_right h]; split_ifs <;> simp
    · rw [min_eq_right h, max_eq_left h]; split_ifs <;> simp
  calc hyperBlankDeg H (hyperErase H g L Φ) v
      = S_all.card := rfl
    _ ≤ (S_init ∪ S_cyc ∪ S_path).card := Finset.card_le_card hsub
    _ ≤ (S_init ∪ S_cyc).card + S_path.card := Finset.card_union_le _ _
    _ ≤ S_init.card + S_cyc.card + S_path.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ hyperBlankDeg H Φ v + 2 * (hyperZPairs H g L Φ v).card +
          2 * (hyperPathPairs H (L / 2) Φ v).card := by
        dsimp [S_init, hyperBlankDeg]; omega

/-- Deterministic mixed-square opposite count bound: each side color `a` accounts for at most
`K_sq = r^2 * (r - 1)^2 * m₀` opposite blank edges `f` at a blank root `e`. -/
lemma card_hyperMixedSquareOpposites_le {m₀ : ℕ} (hcod : H.MaxCodegLe m₀)
    {Φ : Fin m → Option (Fin N)} (hprop : IsProperPartialHyperEdgeColoring H Φ)
    {e : Fin m} (he : Φ e = none) :
    ((hyperMixedSquareOpposites H Φ e).card : ℝ) ≤
      ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)) *
        ((hyperMixedSquareColors H Φ e).card : ℝ) := by
  -- For a vertex `v` and color `a`, there is at most one edge `arm` incident to `v` with `Φ arm = some a`
  let armAt (v : Fin n) (a : Fin N) : Finset (Fin m) :=
    (edgesAt H v).filter (fun arm => Φ arm = some a)
  have harm_card : ∀ v a, (armAt v a).card ≤ 1 := by
    intro v a
    refine Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => ?_
    by_contra hne
    rcases Finset.mem_filter.1 he₁ with ⟨hv1, hc1⟩
    rcases Finset.mem_filter.1 he₂ with ⟨hv2, hc2⟩
    have hnd : ¬ Disjoint (H.verts e₁) (H.verts e₂) :=
      Finset.not_disjoint_iff.2 ⟨v, (Finset.mem_filter.1 hv1).2, (Finset.mem_filter.1 hv2).2⟩
    exact hprop e₁ e₂ hne hnd a hc1 hc2
  -- Cover `hyperMixedSquareOpposites H Φ e` by a `Family (Fin m)` branched over side color `a`,
  -- `(v₁, v₂) ∈ H.verts e ×ˢ H.verts e`, `arm₁ ∈ armAt v₁ a`, `arm₂ ∈ armAt v₂ a`,
  -- `w₁ ∈ (H.verts arm₁).erase v₁`, `w₂ ∈ (H.verts arm₂).erase v₂`, `f ∈ edgesThrough H w₁ w₂`
  let fam : Family (Fin m) :=
    Family.branch (hyperMixedSquareColors H Φ e) fun a =>
    Family.branch (H.verts e ×ˢ H.verts e) fun vv =>
    Family.branch (armAt vv.1 a) fun arm₁ =>
    Family.branch (armAt vv.2 a) fun arm₂ =>
    Family.branch ((H.verts arm₁).erase vv.1) fun w₁ =>
    Family.branch ((H.verts arm₂).erase vv.2) fun w₂ =>
    Family.guard (w₁ ≠ w₂)
      (Family.branch (edgesThrough H w₁ w₂) fun f => Family.one f)
  have hcov : ∀ f ∈ hyperMixedSquareOpposites H Φ e, fam.Has f := by
    intro f hf
    rcases (Finset.mem_filter.1 hf).2 with
      ⟨hfe, hff, a, arm₁, arm₂, v₁, v₂, w₁, w₂,
        ha12, ha1e, ha1f, ha2e, ha2f, hca1, hca2, hv1e, hv2e, hv12,
        hw1f, hw2f, hw12, hv1w1, hv1w2, hv2w1, hv2w2, hv1a1, hw1a1, hv2a2, hw2a2⟩
    have haMem : a ∈ hyperMixedSquareColors H Φ e :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he, f, arm₁, arm₂, v₁, v₂, w₁, w₂,
        hfe, hff, ha12, ha1e, ha1f, ha2e, ha2f, hca1, hca2, hv1e, hv2e, hv12,
        hw1f, hw2f, hw12, hv1w1, hv1w2, hv2w1, hv2w2, hv1a1, hw1a1, hv2a2, hw2a2⟩
    refine Family.has_branch _ _ haMem ?_
    refine Family.has_branch _ _ (show (v₁, v₂) ∈ H.verts e ×ˢ H.verts e from
      Finset.mem_product.2 ⟨hv1e, hv2e⟩) ?_
    refine Family.has_branch _ _ (show arm₁ ∈ armAt v₁ a from
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1a1⟩, hca1⟩) ?_
    refine Family.has_branch _ _ (show arm₂ ∈ armAt v₂ a from
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2a2⟩, hca2⟩) ?_
    refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv1w1.symm, hw1a1⟩) ?_
    refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv2w2.symm, hw2a2⟩) ?_
    refine Family.has_guard hw12 ?_
    refine Family.has_branch _ _ (show f ∈ edgesThrough H w₁ w₂ from
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hw1f, hw2f⟩) ?_
    exact Family.has_one f
  have hcard_le : ((hyperMixedSquareOpposites H Φ e).card : ℝ) ≤ fam.eval (fun _ => (1 : ℝ)) := by
    have hsub : hyperMixedSquareOpposites H Φ e ⊆ fam.nodes.image fam.value := by
      intro f hf; rcases hcov f hf with ⟨i, hi, rfl⟩; exact Finset.mem_image.2 ⟨i, hi, rfl⟩
    calc ((hyperMixedSquareOpposites H Φ e).card : ℝ)
        ≤ ((fam.nodes.image fam.value).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (fam.nodes.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = fam.eval (fun _ => (1 : ℝ)) := by simp [Family.eval]
  refine hcard_le.trans ?_
  have hr1_cast : (((r - 1 : ℕ) : ℝ)) ≤ (r : ℝ) - 1 ∨ r = 0 := by
    cases r with
    | zero => exact Or.inr rfl
    | succ r' => left; rw [Nat.cast_sub (by omega : 1 ≤ r' + 1)]; simp
  have hr1_sq : (((r - 1 : ℕ) : ℝ)) ^ 2 ≤ ((r : ℝ) - 1) ^ 2 := by
    rcases hr1_cast with h | rfl
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    · norm_num
  have hstep : ∀ a ∈ hyperMixedSquareColors H Φ e,
      ∑ vv ∈ H.verts e ×ˢ H.verts e,
      ∑ arm₁ ∈ armAt vv.1 a,
      ∑ arm₂ ∈ armAt vv.2 a,
      ∑ w₁ ∈ (H.verts arm₁).erase vv.1,
      ∑ w₂ ∈ (H.verts arm₂).erase vv.2,
        (Family.guard (w₁ ≠ w₂) (Family.branch (edgesThrough H w₁ w₂) fun f => Family.one f)).eval
          (fun _ => (1 : ℝ)) ≤
      (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ) := by
    intro a _
    have h1 : ∀ vv ∈ H.verts e ×ˢ H.verts e,
        ∑ arm₁ ∈ armAt vv.1 a, ∑ arm₂ ∈ armAt vv.2 a,
        ∑ w₁ ∈ (H.verts arm₁).erase vv.1, ∑ w₂ ∈ (H.verts arm₂).erase vv.2,
          (Family.guard (w₁ ≠ w₂) (Family.branch (edgesThrough H w₁ w₂) fun f => Family.one f)).eval
            (fun _ => (1 : ℝ)) ≤
        (((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ) := by
      intro vv _
      have h2 : ∀ arm₁ ∈ armAt vv.1 a, ∀ arm₂ ∈ armAt vv.2 a,
          ∑ w₁ ∈ (H.verts arm₁).erase vv.1, ∑ w₂ ∈ (H.verts arm₂).erase vv.2,
            (Family.guard (w₁ ≠ w₂) (Family.branch (edgesThrough H w₁ w₂) fun f => Family.one f)).eval
              (fun _ => (1 : ℝ)) ≤
          (((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ) := by
        intro arm₁ ha1 arm₂ ha2
        have hv1 : vv.1 ∈ H.verts arm₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 ha1).1).2
        have hv2 : vv.2 ∈ H.verts arm₂ := (Finset.mem_filter.1 (Finset.mem_filter.1 ha2).1).2
        have h3 : ∀ w₁ w₂,
            (Family.guard (w₁ ≠ w₂) (Family.branch (edgesThrough H w₁ w₂) fun f => Family.one f)).eval
              (fun _ => (1 : ℝ)) ≤ (m₀ : ℝ) := by
          intro w₁ w₂
          simp only [Family.eval_guard, Family.eval_branch, Family.eval_one, Finset.sum_const,
            nsmul_eq_mul, mul_one]
          split_ifs with hne
          · exact_mod_cast hcod w₁ w₂ hne
          · exact Nat.cast_nonneg _
        calc ∑ w₁ ∈ (H.verts arm₁).erase vv.1, ∑ w₂ ∈ (H.verts arm₂).erase vv.2,
              (Family.guard (w₁ ≠ w₂) (Family.branch (edgesThrough H w₁ w₂) fun f => Family.one f)).eval
                (fun _ => (1 : ℝ))
            ≤ ∑ _w₁ ∈ (H.verts arm₁).erase vv.1, ∑ _w₂ ∈ (H.verts arm₂).erase vv.2, (m₀ : ℝ) :=
              Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => h3 w₁ w₂
          _ = (((H.verts arm₁).erase vv.1).card : ℝ) *
                ((((H.verts arm₂).erase vv.2).card : ℝ) * (m₀ : ℝ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
          _ = (((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ) := by
              rw [card_verts_erase H hv1, card_verts_erase H hv2]; ring
      calc ∑ arm₁ ∈ armAt vv.1 a, ∑ arm₂ ∈ armAt vv.2 a, _
          ≤ ∑ _arm₁ ∈ armAt vv.1 a, ∑ _arm₂ ∈ armAt vv.2 a, ((((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ)) :=
            Finset.sum_le_sum fun arm₁ ha1 => Finset.sum_le_sum fun arm₂ ha2 => h2 arm₁ ha1 arm₂ ha2
        _ = ((armAt vv.1 a).card : ℝ) * (((armAt vv.2 a).card : ℝ) * ((((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (1 * ((((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ))) := by
            refine mul_le_mul (by exact_mod_cast harm_card vv.1 a) ?_ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast harm_card vv.2 a) (by positivity)
        _ = (((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ) := by ring
    calc ∑ vv ∈ H.verts e ×ˢ H.verts e, _
        ≤ ∑ _vv ∈ H.verts e ×ˢ H.verts e, ((((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ)) :=
          Finset.sum_le_sum h1
      _ = ((H.verts e ×ˢ H.verts e).card : ℝ) * ((((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (r : ℝ) ^ 2 * ((((r - 1 : ℕ) : ℝ)) ^ 2 * (m₀ : ℝ)) := by
          rw [Finset.card_product, H.unif e]; push_cast; ring
      _ ≤ (r : ℝ) ^ 2 * (((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1_sq (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ) := by ring
  dsimp [fam]
  simp only [Family.eval_branch]
  calc ∑ a ∈ hyperMixedSquareColors H Φ e, _
      ≤ ∑ _a ∈ hyperMixedSquareColors H Φ e, ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = ((r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * (m₀ : ℝ)) * ((hyperMixedSquareColors H Φ e).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Ground-ball locality for hypergraph erasure predicates -/

lemma hyperOnAltCycle_congr {g L : ℕ} {Φ₁ Φ₂ : Fin m → Option (Fin N)}
    {u : Fin n} {rad : ℕ} {e : Fin m}
    (he : e ∈ hyperEdgeBall H u rad)
    (hagree : ∀ e' ∈ hyperEdgeBall H u (rad + (2 * L + 2)), Φ₁ e' = Φ₂ e') :
    HyperOnAltCycle H Φ₁ g L e ↔ HyperOnAltCycle H Φ₂ g L e := by
  have he_edge : ∀ (j : ℕ) (_ : j ≤ L) (cyc : BergeCycle H j) (i₀ : Fin j),
      cyc.es i₀ = e → ∀ i : Fin j, cyc.es i ∈ hyperEdgeBall H u (rad + (2 * L + 2)) := by
    intro j hjL cyc i₀ hi₀ i
    rcases Finset.mem_biUnion.1 he with ⟨w, hwu, hwe⟩
    have hw : w ∈ H.verts (cyc.es i₀) := hi₀.symm ▸ (Finset.mem_filter.1 hwe).2
    have hi_ball := bergeCycle_es_mem_ball H cyc hw i
    rcases Finset.mem_biUnion.1 hi_ball with ⟨z, hzw, hze⟩
    have hz_u : z ∈ hyperVertexBall H u (rad + (2 * j + 1)) := hyperVertexBall_trans H hwu hzw
    exact Finset.mem_biUnion.2 ⟨z, hyperVertexBall_mono H u (by omega) hz_u, hze⟩
  constructor <;>
  · rintro ⟨j, hgj, hjL, cyc, c₁, c₂, hc12, ⟨i₀, hi₀⟩, hcol⟩
    refine ⟨j, hgj, hjL, cyc, c₁, c₂, hc12, ⟨i₀, hi₀⟩, fun i => ?_⟩
    have hmem := he_edge j hjL cyc i₀ hi₀ i
    first | rw [← hagree _ hmem]; exact hcol i | rw [hagree _ hmem]; exact hcol i

lemma hyperOnAltPath_congr {L : ℕ} {Φ₁ Φ₂ : Fin m → Option (Fin N)}
    {u : Fin n} {rad : ℕ} {e : Fin m}
    (he : e ∈ hyperEdgeBall H u rad)
    (hagree : ∀ e' ∈ hyperEdgeBall H u (rad + (2 * L + 2)), Φ₁ e' = Φ₂ e') :
    HyperOnAltPath H Φ₁ L e ↔ HyperOnAltPath H Φ₂ L e := by
  have he_edge : ∀ (P : BergePath H L) (i₀ : Fin L),
      P.es i₀ = e → ∀ i : Fin L, P.es i ∈ hyperEdgeBall H u (rad + (2 * L + 2)) := by
    intro P i₀ hi₀ i
    rcases Finset.mem_biUnion.1 he with ⟨w, hwu, hwe⟩
    have hw : w ∈ H.verts (P.es i₀) := hi₀.symm ▸ (Finset.mem_filter.1 hwe).2
    have hvi0 : P.vs i₀.castSucc ∈ hyperVertexBall H (P.vs 0) L :=
      hyperVertexBall_mono H (P.vs 0) (by omega) (bergePath_vs_mem_ball H P i₀.castSucc)
    have hw_v0 : w ∈ hyperVertexBall H (P.vs 0) (L + 1) :=
      hyperVertexBall_step H hvi0 (P.inc_left i₀) hw
    have hv0_w : P.vs 0 ∈ hyperVertexBall H w (L + 1) := hyperVertexBall_symm H hw_v0
    have hvi_v0 : P.vs i.castSucc ∈ hyperVertexBall H (P.vs 0) L :=
      hyperVertexBall_mono H (P.vs 0) (by omega) (bergePath_vs_mem_ball H P i.castSucc)
    have hvi_w : P.vs i.castSucc ∈ hyperVertexBall H w (2 * L + 1) := by
      have h := hyperVertexBall_trans H hv0_w hvi_v0
      rwa [show L + 1 + L = 2 * L + 1 by omega] at h
    have hvi_u : P.vs i.castSucc ∈ hyperVertexBall H u (rad + (2 * L + 1)) :=
      hyperVertexBall_trans H hwu hvi_w
    exact Finset.mem_biUnion.2 ⟨P.vs i.castSucc, hyperVertexBall_mono H u (by omega) hvi_u,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, P.inc_left i⟩⟩
  constructor <;>
  · rintro ⟨P, c₁, c₂, hc12, ⟨i₀, hi₀⟩, hcol⟩
    refine ⟨P, c₁, c₂, hc12, ⟨i₀, hi₀⟩, fun i => ?_⟩
    have hmem := he_edge P i₀ hi₀ i
    first | rw [← hagree _ hmem]; exact hcol i | rw [hagree _ hmem]; exact hcol i

lemma hyperErase_congr {g L : ℕ} {Φ₁ Φ₂ : Fin m → Option (Fin N)}
    {u : Fin n} {rad : ℕ} {e : Fin m}
    (he : e ∈ hyperEdgeBall H u rad)
    (hagree : ∀ e' ∈ hyperEdgeBall H u (rad + (2 * L + 2)), Φ₁ e' = Φ₂ e') :
    hyperErase H g L Φ₁ e = hyperErase H g L Φ₂ e := by
  unfold hyperErase
  have h1 := hyperOnAltCycle_congr H (g := g) (L := L) he hagree
  have h2 := hyperOnAltPath_congr H (L := L) he hagree
  have h3 : Φ₁ e = Φ₂ e := hagree e (hyperEdgeBall_mono H u (by omega) he)
  simp only [h1, h2, h3]

lemma hyperZPairs_congr {g L : ℕ} {Φ₁ Φ₂ : Fin m → Option (Fin N)} {v : Fin n}
    (hagree : ∀ e' ∈ hyperEdgeBall H v (2 * L + 1), Φ₁ e' = Φ₂ e') :
    hyperZPairs H g L Φ₁ v = hyperZPairs H g L Φ₂ v := by
  ext p
  simp only [hyperZPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;>
  · rintro ⟨hlt, j, hgj, hjL, hev, cyc, i₀, c₁, c₂, hc12, hp, hvi, hcol⟩
    refine ⟨hlt, j, hgj, hjL, hev, cyc, i₀, c₁, c₂, hc12, hp, hvi, fun i => ?_⟩
    have hmem : cyc.es i ∈ hyperEdgeBall H v (2 * L + 1) :=
      hyperEdgeBall_mono H v (by omega) (bergeCycle_es_mem_ball H cyc hvi i)
    first | rw [← hagree _ hmem]; exact hcol i | rw [hagree _ hmem]; exact hcol i

lemma hyperPathPairs_congr {nlen : ℕ} {Φ₁ Φ₂ : Fin m → Option (Fin N)} {v : Fin n}
    (hagree : ∀ e' ∈ hyperEdgeBall H v nlen, Φ₁ e' = Φ₂ e') :
    hyperPathPairs H nlen Φ₁ v = hyperPathPairs H nlen Φ₂ v := by
  ext p
  simp only [hyperPathPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;>
  · rintro ⟨hlt, P, c₁, c₂, hc12, hp, hv0, hcol⟩
    refine ⟨hlt, P, c₁, c₂, hc12, hp, hv0, fun i => ?_⟩
    have hmem : P.es i ∈ hyperEdgeBall H v nlen := hv0 ▸ bergePath_es_mem_ball H P i
    first | rw [← hagree _ hmem]; exact hcol i | rw [hagree _ hmem]; exact hcol i

lemma hyperMixedSquareColors_congr {g L : ℕ} {Φ₁ Φ₂ : Fin m → Option (Fin N)}
    {u : Fin n} {e : Fin m} (he : u ∈ H.verts e)
    (hagree : ∀ e' ∈ hyperEdgeBall H u (2 * L + 5), Φ₁ e' = Φ₂ e') :
    hyperMixedSquareColors H (hyperErase H g L Φ₁) e =
      hyperMixedSquareColors H (hyperErase H g L Φ₂) e := by
  have hagree3 : ∀ e' ∈ hyperEdgeBall H u 3,
      hyperErase H g L Φ₁ e' = hyperErase H g L Φ₂ e' := fun e' he' =>
    hyperErase_congr H he' (fun e'' he'' =>
      hagree e'' (hyperEdgeBall_mono H u (by omega) he''))
  have he_b0 : e ∈ hyperEdgeBall H u 0 :=
    Finset.mem_biUnion.2 ⟨u, self_mem_hyperVertexBall H u 0,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  ext a
  simp only [hyperMixedSquareColors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;>
  · rintro ⟨her_e, f, arm₁, arm₂, v₁, v₂, w₁, w₂,
      hfe, her_f, ha12, ha1e, ha1f, ha2e, ha2f, hca1, hca2, hv1e, hv2e, hv12,
      hw1f, hw2f, hw12, hv1w1, hv1w2, hv2w1, hv2w2, hv1a1, hw1a1, hv2a2, hw2a2⟩
    have hv1_b1 : v₁ ∈ hyperVertexBall H u 1 :=
      hyperVertexBall_step H (self_mem_hyperVertexBall H u 0) he hv1e
    have hv2_b1 : v₂ ∈ hyperVertexBall H u 1 :=
      hyperVertexBall_step H (self_mem_hyperVertexBall H u 0) he hv2e
    have harm1_b3 : arm₁ ∈ hyperEdgeBall H u 3 :=
      Finset.mem_biUnion.2 ⟨v₁, hyperVertexBall_mono H u (by omega) hv1_b1,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1a1⟩⟩
    have harm2_b3 : arm₂ ∈ hyperEdgeBall H u 3 :=
      Finset.mem_biUnion.2 ⟨v₂, hyperVertexBall_mono H u (by omega) hv2_b1,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2a2⟩⟩
    have hw1_b2 : w₁ ∈ hyperVertexBall H u 2 := hyperVertexBall_step H hv1_b1 hv1a1 hw1a1
    have hf_b3 : f ∈ hyperEdgeBall H u 3 :=
      Finset.mem_biUnion.2 ⟨w₁, hyperVertexBall_mono H u (by omega) hw1_b2,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hw1f⟩⟩
    have he_b3 : e ∈ hyperEdgeBall H u 3 := hyperEdgeBall_mono H u (by omega) he_b0
    have hE := hagree3 e he_b3
    have hF := hagree3 f hf_b3
    have hA1 := hagree3 arm₁ harm1_b3
    have hA2 := hagree3 arm₂ harm2_b3
    refine ⟨?_, f, arm₁, arm₂, v₁, v₂, w₁, w₂,
      hfe, ?_, ha12, ha1e, ha1f, ha2e, ha2f, ?_, ?_, hv1e, hv2e, hv12,
      hw1f, hw2f, hw12, hv1w1, hv1w2, hv2w1, hv2w2, hv1a1, hw1a1, hv2a2, hw2a2⟩
    all_goals first | rw [← hE]; exact her_e | rw [hE]; exact her_e
                    | rw [← hF]; exact her_f | rw [hF]; exact her_f
                    | rw [← hA1]; exact hca1 | rw [hA1]; exact hca1
                    | rw [← hA2]; exact hca2 | rw [hA2]; exact hca2

end HyperErasureDet

end

end CFJM.Erasure
