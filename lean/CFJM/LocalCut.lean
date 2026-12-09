import CFJM.ProbTools.Basic
import CFJM.LocalCut.Bernshteyn

/-!
# CFJM.LocalCut

Barrel module for Bernshteyn's Local Cut Lemma (`Bernshteyn.lean`) together with the
`CFJM.ProbTools.FinDist` → `CFJM.LocalCut.FinProbSpace` bridge (`toFinProbSpace`).
-/

namespace CFJM.LocalCut

/-- View a `CFJM.ProbTools.FinDist Ω` as a `CFJM.LocalCut.FinProbSpace Ω`. -/
noncomputable def toFinProbSpace {Ω : Type*} [Fintype Ω] (μ : CFJM.ProbTools.FinDist Ω) :
    FinProbSpace Ω :=
  ⟨μ.prob, μ.nonneg, μ.sum_eq_one⟩

lemma probEvent_toFinProbSpace_eq_probOf {Ω : Type*} [Fintype Ω]
    (μ : CFJM.ProbTools.FinDist Ω) (P : Ω → Prop) :
    probEvent (toFinProbSpace μ) P = μ.probOf {ω | P ω} := by
  classical
  simp only [probEvent, CFJM.ProbTools.FinDist.probOf, toFinProbSpace, Set.mem_ofPred_eq]

lemma condProb_toFinProbSpace {Ω : Type*} [Fintype Ω]
    (μ : CFJM.ProbTools.FinDist Ω) (P Q : Ω → Prop) :
    condProb (toFinProbSpace μ) P Q =
      if μ.probOf {ω | Q ω} = 0 then 0
      else μ.probOf {ω | P ω ∧ Q ω} / μ.probOf {ω | Q ω} := by
  simp only [condProb, probEvent_toFinProbSpace_eq_probOf]

end CFJM.LocalCut
