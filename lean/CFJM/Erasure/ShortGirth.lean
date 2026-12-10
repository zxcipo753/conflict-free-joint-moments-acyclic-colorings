import CFJM.Erasure.GraphHost
import CFJM.ColoringApps.ListCompletion
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace CFJM.Erasure
open scoped Classical
open CFJM.SpecGate CFJM.Contracts

private theorem girth_le_index_length {n k g : ℕ} {G : SimpleGraph (Fin n)}
    (hg : HasGirthAtLeast G g) (C : GraphCycle G k) : g ≤ k := by
  have hk := C.hk
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  have next (i : Fin (m+3)) : graphNext i = i+1 := by
    apply Fin.ext
    change (i.val+1) % _ = (i.val+1 % _) % _
    rw [Nat.add_mod_mod]
  have emb : SimpleGraph.IsContained (SimpleGraph.cycleGraph (m+3)) G := by
    refine ⟨⟨⟨C.vs, ?_⟩,C.vs_inj⟩⟩
    intro i j h
    have hmem : j ∈ (SimpleGraph.cycleGraph (m+3)).neighborSet i := h
    rw [SimpleGraph.cycleGraph_neighborSet] at hmem
    rcases hmem with h | h
    · change j = i-1 at h
      have hj : graphNext j = i := by rw [next,h]; abel
      exact (hj ▸ C.adj j).symm
    · change j = i+1 at h
      simpa only [next, h] using C.adj i
  obtain ⟨v,p,hp,hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp emb
  exact hlen ▸ hg p hp

/-- The actual graph-list host has no short cycle factors at the erasure cutoff.
The conclusion holds for every choice of lists, including every trimmed sublist. -/
theorem list_conflicts_empty_of_girth {n N g : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : G.edgeSet → Finset (Fin N)) (hg : HasGirthAtLeast G g) :
    (graphColorHost G L g none).conflicts = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨_,cyc, hc | hc⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
  · have hh := girth_le_index_length hg cyc
    obtain ⟨_,hle,_,_⟩ := hc
    omega
  · have hh := girth_le_index_length hg cyc
    exact (Nat.not_lt_of_ge hh) hc.1

/-- Use the erasure cutoff and its actual blank-edge completion. At this same cutoff
the input host (for every working list) equals the one with no short conflicts. -/
theorem cutoff_construction (erasure : ErasurePkg) (E : ℝ) (hE : 0 < E) :
    ∃ g D₀ : ℕ, 4 ≤ g ∧ ∀ D ≥ D₀, ∀ {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (L : G.edgeSet → Finset (Fin N)), G.maxDegree ≤ D → HasGirthAtLeast G g →
      (∀ e, Nat.floor ((1+E)*(D:ℝ)) ≤ (L e).card) →
      (∀ L' : G.edgeSet → Finset (Fin N), graphColorHost G L' g none =
        { graphColorHost G L' g none with conflicts := ∅ }) ∧
      ∃ c : G.edgeSet → Fin N, (∀ e, c e ∈ L e) ∧ IsAcyclicEdgeColoringCol G c := by
  obtain ⟨α,σ,C_X,r₀,b₀,g,D₀,_,hs₀,hs₁,hC,hr,hb,hg₀,hD₀,hmain⟩ := erasure.graphList E hE
  refine ⟨g,D₀,hg₀,?_⟩
  intro D hD n N G _ L hdeg hg hL
  constructor
  · intro L'
    cases heq : graphColorHost G L' g none with
    | mk res targets conflicts =>
      have h := list_conflicts_empty_of_girth G L' hg
      rw [heq] at h
      change conflicts = ∅ at h
      subst conflicts
      rfl
  · obtain ⟨hceil,he⟩ := hmain D hD
    obtain ⟨Φ,M,hL',hpro,hM,hNoOld,_,hblank,hsq,hadj,hdisj⟩ :=
      he n N G L hdeg (fun e => hceil.trans (hL e))
    exact CFJM.ColoringApps.complete_list_coloring_of_erasure G
      (hD₀.trans hD) hs₀ hs₁ hC hr hb L hdeg Φ M hL' hpro hM hNoOld hblank hsq hadj hdisj

end CFJM.Erasure
