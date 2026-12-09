import CFJM.Contracts
import CFJM.Legality.PartB
import CFJM.Legality.PartC

/-!
# CFJM Legality & Meta-Theorem Assembly (`CFJM.Legality`): Theorem 1(b), Theorem 1(c), and Full Theorem 1 Assembly

Assembles `Theorem1MetaStmt.{0, 0}` from `PruningPkg`, `NibblePkg`,
`CFJM.Legality.PartB` (prefix legality via Harris + load bound + binary Talagrand), and
`CFJM.Legality.PartC` (rank-independent safe original choices via virtual independent inspection),
exporting `CFJM.Legality.pkg : PruningPkg → NibblePkg → MetaTheoremPkg`.
-/

namespace CFJM.Legality

open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

/-- Full assembly of Theorem 1 (`Theorem1MetaStmt.{0, 0}`) from `PruningPkg` and
`NibblePkg`. -/
theorem theorem1_meta_type0_of_pkgs (pruning : PruningPkg) (nibble : NibblePkg) :
    Theorem1MetaStmt.{0, 0} := by
  classical
  intro hp ξ ζ hξ0 hξ hζ0 hζ
  let cal : MetaCalendar := ⟨hp, ξ, hξ0, hξ, ζ, hζ0, hζ⟩
  obtain ⟨θ, κ, D_base, D_joint, κ_traj, D_traj, hθ, hκ, hD_base, _hKd_all, hκ_traj, hPartA⟩ :=
    nibble.partA cal
  let σ_leg : ℝ → ℝ := fun c => sigmaLeg cal c
  let κ_leg : ℝ → ℝ := fun _ => kappaLeg cal
  let D_leg : ℝ → ℕ := fun c =>
    if hc : 0 < c then (exists_D_leg_partB cal c hc).choose else 1
  let SafeValid : ℝ → ℝ → ℝ → Prop := fun α ΛStar σ =>
    1 < α ∧ 0 ≤ ΛStar ∧ 0 < σ ∧ σ ≤ safeDensity α hp.s ΛStar / 64
  let κ_safe : ℝ → (ℕ → ℝ) → ℝ → ℝ → ℝ := fun α Λ ΛStar σ =>
    if h : SafeValid α ΛStar σ then
      (exists_D_safe_partC pruning nibble cal α Λ ΛStar σ h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    else 1
  let D_safe : ℝ → (ℕ → ℝ) → ℝ → ℝ → ℕ := fun α Λ ΛStar σ =>
    if h : SafeValid α ΛStar σ then
      (exists_D_safe_partC pruning nibble cal α Λ ΛStar σ h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.choose
    else 1
  refine ⟨cal.R, cal.rLoc, θ, κ, cal.R_pos, hθ, hκ,
    D_base, D_joint, κ_traj, D_traj, σ_leg, κ_leg, D_leg, κ_safe, D_safe,
    hκ_traj, ?_, ?_, ?_⟩
  · -- `0 < σ_leg c ∧ 0 < κ_leg c`
    intro c hc
    exact ⟨sigmaLeg_pos cal hc, kappaLeg_pos cal⟩
  · -- `0 < κ_safe α Λ ΛStar σ`
    intro α Λ ΛStar σ hα hΛStar hσ0 hσ
    have hv : SafeValid α ΛStar σ := ⟨hα, hΛStar, hσ0, hσ⟩
    simp only [κ_safe, hv, ↓reduceDIte]
    exact (exists_D_safe_partC pruning nibble cal α Λ ΛStar σ hα hΛStar hσ0 hσ).choose_spec.choose_spec.1
  · -- Per-host realization
    intro D Q Res Assign _ _ _ _ H hD hHyp
    obtain ⟨hKd, proc, hGoodDeg, hJoint, hTraj⟩ := hPartA D Q hD H hHyp
    let _ := proc.instF
    let M : ℕ → (∀ x, proc.Tape x) → Finset Assign := fun i ω =>
      nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (proc.tapeSample ω))
        (proc.tapeRaw ω) (proc.tapeKeep ω) i
    let goodDeg : Res → Set (∀ x, proc.Tape x) := fun v =>
      {ω | |(resDegIn H (prunedSet H cal D (proc.tapeSample ω)) v : ℝ) -
        (cal.d D : ℝ) * (H.resDeg v : ℝ) / (Q : ℝ)| ≤ cal.ζ * (cal.d D : ℝ)}
    refine ⟨proc.Tape, proc.instF, proc.dist, M, goodDeg,
      proc.M_zero, proc.M_mono, proc.M_conflictFree,
      proc.M_dependsOn, proc.goodDeg_dependsOn,
      hGoodDeg, hJoint, hTraj, ?_, ?_⟩
    · -- Part (b): Prefix legality at every blank round
      intro c hc hD_leg hOneJob v hv hdeg
      have hD_leg' : (exists_D_leg_partB cal c hc).choose ≤ D := by
        simpa only [D_leg, hc, ↓reduceDIte] using hD_leg
      exact (exists_D_leg_partB cal c hc).choose_spec.2 D Q hD_leg' H hHyp
        (hD_base.trans hD) hKd proc hOneJob v hv hdeg
    · -- Part (c): Rank-independent safe original choices
      intro α Λ ΛStar σ hα hΛStar hσ0 hσ hD_safe hOneJob hSafe v hv hdeg
      have hv_safe : SafeValid α ΛStar σ := ⟨hα, hΛStar, hσ0, hσ⟩
      have hD_safe' :
          (exists_D_safe_partC pruning nibble cal α Λ ΛStar σ hα hΛStar hσ0 hσ).choose_spec.choose ≤ D := by
        simpa only [D_safe, hv_safe, ↓reduceDIte] using hD_safe
      have hκ_eq :
          κ_safe α Λ ΛStar σ =
            (exists_D_safe_partC pruning nibble cal α Λ ΛStar σ hα hΛStar hσ0 hσ).choose := by
        simp only [κ_safe, hv_safe, ↓reduceDIte]
      rw [hκ_eq]
      exact (exists_D_safe_partC pruning nibble cal α Λ ΛStar σ hα hΛStar hσ0 hσ).choose_spec.choose_spec.2.2
        D Q hD_safe' H hHyp (hD_base.trans hD) hKd proc hOneJob hSafe v hv hdeg

/-- **`CFJM.Legality` Top-Level Export**. -/
theorem pkg (pruning : PruningPkg) (nibble : NibblePkg) : MetaTheoremPkg :=
  ⟨theorem1_meta_type0_of_pkgs pruning nibble⟩

end CFJM.Legality
