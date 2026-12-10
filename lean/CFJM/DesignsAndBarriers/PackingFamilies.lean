import CFJM.DesignsAndBarriers.LogConf
import CFJM.Erasure.Asymptotics

/-! # The extension criterion for the two high-girth packing models -/
namespace CFJM.DesignsAndBarriers
open scoped Classical
open CFJM.SpecGate CFJM.ProbTools

/-- Admissible prescribed blocks, with the holes left by those blocks alone. -/
structure PackingRules (Block Res : Type*) [DecidableEq Block] [DecidableEq Res] where
  legal : Finset Block → Prop
  vac : Finset Block → Finset Res
  restrict : ∀ {F S}, F ⊆ S → legal S → legal F
  vac_anti : ∀ {F S}, F ⊆ S → vac S ⊆ vac F

def completePackingRules (n q r g : ℕ) :
    PackingRules (CompleteBlock n q) (CompleteRes n r) where
  legal S := IsCompletePacking r S ∧ HasCompleteGirthGt r g S
  vac := completeVac
  restrict hf h := ⟨fun a ha b hb => h.1 a (hf ha) b (hf hb),
    fun T ht => h.2 T (ht.trans hf)⟩
  vac_anti hf := fun _ hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun b hb => (Finset.mem_filter.mp hm).2 b (hf hb)⟩

def partitePackingRules (q n r g : ℕ) :
    PackingRules (PartiteBlock q n) (PartiteRes q n r) where
  legal S := IsPartitePacking r S ∧ HasPartiteGirthGt r g S
  vac := partiteVac
  restrict hf h := ⟨fun a ha b hb => h.1 a (hf ha) b (hf hb),
    fun T ht => h.2 T (ht.trans hf)⟩
  vac_anti hf _ hm := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun b hb => (Finset.mem_filter.mp hm).2 b (hf hb)⟩

variable {Block Res : Type*} [Fintype Block] [DecidableEq Block] [Fintype Res] [DecidableEq Res]

def PackingRules.compatible (P : PackingRules Block Res) (R : Finset (ConfigWitness Block Res)) : Prop :=
  P.legal (R.biUnion ConfigWitness.blocks) ∧ R.biUnion ConfigWitness.holes ⊆ P.vac (R.biUnion ConfigWitness.blocks)

/-- The single-root hypothesis in (9.1), with only compatible extensions in the sum. -/
def ExtensionBound (P : PackingRules Block Res) (W : Finset (ConfigWitness Block Res))
    (k : ℕ) (p η B : ℝ) : Prop :=
  ∀ R ⊆ W, R.card < k → P.compatible R →
    ∑ w ∈ (W \ R).filter (fun w => P.compatible (insert w R)),
      p ^ (w.blocks \ R.biUnion ConfigWitness.blocks).card *
      η ^ (w.holes \ R.biUnion ConfigWitness.holes).card ≤ B

def FamilyExcess (P : PackingRules Block Res) (W : Finset (ConfigWitness Block Res))
    (k : ℕ) (B : ℝ) : Set (Finset Block) :=
  {S | (k : ℝ) + 10 * B ≤ ((W.filter (fun w => w.blocks ⊆ S ∧ w.holes ⊆ P.vac S)).card : ℝ)}

/-- A complete or transversal packing law from Theorem 5(a) supplies support legality and
the mixed bound. No conditional independence or positive probability of every compatible record is required. -/
theorem packing_log_conf (P : PackingRules Block Res) (μ : FinDist (Finset Block))
    (D k : ℕ) (p η θ B : ℝ) (W : Finset (ConfigWitness Block Res))
    (hpos : 0 < p) (hη : 0 < η) (hB : 0 < B)
    (hsupport : ∀ S, 0 < μ.prob S → P.legal S)
    (hW : ∀ w ∈ W, w.blocks.card + w.holes.card ≤ Nat.floor ((Real.log (D : ℝ)) ^ 2))
    (hsize : k * Nat.floor ((Real.log (D : ℝ)) ^ 2) ≤ Nat.floor ((D : ℝ) ^ θ))
    (hlaw : ∀ (F : Finset Block) (H : Finset Res), F.card + H.card ≤ Nat.floor ((D : ℝ)^θ) →
      μ.probOf {S | F ⊆ S ∧ H ⊆ P.vac S} ≤ p^F.card * η^H.card)
    (hext : ExtensionBound P W k p η B) :
    μ.probOf (FamilyExcess P W k B) ≤ ((10 : ℝ)⁻¹)^k := by
  apply compatible_log_conf P.vac μ D p η θ B k W P.compatible _ _ hpos hη hB hW hsize hlaw hext
  · intro R T hRT ht
    have mono (f : ConfigWitness Block Res → Finset Block) : R.biUnion f ⊆ T.biUnion f :=
      fun _ hx => by obtain ⟨w,hw,h⟩ := Finset.mem_biUnion.mp hx; exact Finset.mem_biUnion.mpr ⟨w,hRT hw,h⟩
    have hh : R.biUnion ConfigWitness.holes ⊆ T.biUnion ConfigWitness.holes := by
      intro v hv
      obtain ⟨w,hw,h⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨w,hRT hw,h⟩
    exact ⟨P.restrict (mono _) ht.1, hh.trans (ht.2.trans (P.vac_anti (mono _)))⟩
  · intro R S hS hw
    have pins : R.biUnion ConfigWitness.blocks ⊆ S := by
      intro b hb
      obtain ⟨w,hw',h⟩ := Finset.mem_biUnion.mp hb
      exact (hw w hw').1 h
    refine ⟨P.restrict pins (hsupport S hS),?_⟩
    intro v hv
    obtain ⟨w,hw',h⟩ := Finset.mem_biUnion.mp hv
    exact P.vac_anti pins ((hw w hw').2 h)

/-- Simultaneous form of Corollary 9.1. Index triples (root, length, family) by a finite set
of size at most D^K. Each family may have its own B. -/
theorem simultaneous_packing_families (K : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ D : ℕ in Filter.atTop, ∀ {ι : Type*} (P : PackingRules Block Res)
      (μ : FinDist (Finset Block)) (I : Finset ι) (W : ι → Finset (ConfigWitness Block Res))
      (B : ι → ℝ) (k : ℕ) (p η : ℝ),
      I.card ≤ D^K → 2*(Real.log (D:ℝ))^3 ≤ (k:ℝ) → 0 < p → 0 < η →
      (∀ S, 0 < μ.prob S → P.legal S) →
      k ≤ CFJM.Erasure.kParam D →
      (∀ (F : Finset Block) (H : Finset Res), F.card+H.card ≤ Nat.floor ((D:ℝ)^θ) →
        μ.probOf {S | F ⊆ S ∧ H ⊆ P.vac S} ≤ p^F.card * η^H.card) →
      (∀ i ∈ I, 0 < B i ∧ (∀ w ∈ W i, w.blocks.card+w.holes.card ≤ Nat.floor ((Real.log (D:ℝ))^2)) ∧
        ExtensionBound P (W i) k p η (B i)) →
      μ.probOf (⋃ i ∈ I, FamilyExcess P (W i) k (B i)) ≤ (10:ℝ)^(-(Real.log (D:ℝ))^3) := by
  filter_upwards [polynomial_family_tail K, CFJM.Erasure.eventually_MParam_le_floor_rpow hθ] with D union budget
  intro ι P μ I W B k p η hI hk hp hη hsup hkmax hlaw hf
  have hL : Nat.floor ((Real.log (D:ℝ))^2) ≤ CFJM.Contracts.logCutoff D :=
    Nat.floor_le_of_le (CFJM.Erasure.logCutoff_ge_sq_log D)
  have hsize : k * Nat.floor ((Real.log (D:ℝ))^2) ≤ Nat.floor ((D:ℝ)^θ) := by
    apply le_trans (Nat.mul_le_mul hkmax hL)
    apply le_trans _ budget
    unfold CFJM.Erasure.MParam
    exact Nat.mul_le_mul (by omega) (by omega)
  apply union μ I _ k hI hk
  intro i hi
  obtain ⟨hB,hW,hext⟩ := hf i hi
  exact packing_log_conf P μ D k p η θ (B i) (W i) hp hη hB hsup hW hsize hlaw hext

end CFJM.DesignsAndBarriers
