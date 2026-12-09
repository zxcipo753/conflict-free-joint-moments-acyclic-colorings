import CFJM.Erasure.MomentEngine

/-!
# Hypergraph Coloring Host, Berge Paths, Gap-Filling Families, and Locality

Implements the `r`-uniform hypergraph coloring host encoding from Section 4.1 (`sec:erase`) for
both `bergeCommon` (Section 7.2) and `partialList` (Section 7.3):
- `BergePath H len`: simple Berge paths in an `r`-uniform hypergraph `H`.
- `gapSeqFam`, `openSeqFam`, `fillGapsFam`: witness families proving Eq. `(4.1)` (`eq:gap`) and
  multi-gap filling bounds for both `(C2)/(C3)` and Section 4.2–4.3 moment calculations.
- `hyperColorHost H L' g`: `MatchingHostSpec` with inclusion-minimal alternating Berge cycles
  of even length in `[4, g - 2]`, verifying `(H1)–(H2)` and `(C1)–(C5)`.
- Ground vertex/edge balls (`hyperVertexBall`, `hyperEdgeBall`) and locality transfer from
  `H.assignBall` to bounded-radius ground balls for Symmetric LLL.
-/

namespace CFJM.Erasure

open scoped BigOperators Classical
open CFJM.SpecGate CFJM.Contracts CFJM.ProbTools

noncomputable section

section HyperGraphBasics

variable {n m r : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)

/-- Hyperedges containing vertex `v`. -/
def edgesAt (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => v ∈ H.verts e)

/-- Hyperedges containing both `u` and `v`. -/
def edgesThrough (u v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => u ∈ H.verts e ∧ v ∈ H.verts e)

lemma card_edgesAt_le {D : ℕ} (hdeg : H.MaxDegLe D) (v : Fin n) :
    (edgesAt H v).card ≤ D :=
  hdeg v

lemma card_edgesThrough_le {m₀ : ℕ} (hcod : H.MaxCodegLe m₀) {u v : Fin n} (huv : u ≠ v) :
    (edgesThrough H u v).card ≤ m₀ :=
  hcod u v huv

lemma card_verts_erase {e : Fin m} {v : Fin n} (hv : v ∈ H.verts e) :
    ((H.verts e).erase v).card = r - 1 := by
  rw [Finset.card_erase_of_mem hv, H.unif e]

/-- Ground vertex ball of radius `rad` around `u` in the primal graph of `H`. -/
def hyperVertexBall (u : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u}
  | rad + 1 =>
      let prev := hyperVertexBall u rad
      prev ∪ prev.biUnion (fun v => (edgesAt H v).biUnion (fun e => H.verts e))

/-- Ground edge ball of radius `rad` around `u`: all hyperedges incident to `hyperVertexBall u rad`. -/
def hyperEdgeBall (u : Fin n) (rad : ℕ) : Finset (Fin m) :=
  (hyperVertexBall H u rad).biUnion (edgesAt H)

lemma self_mem_hyperVertexBall (u : Fin n) (rad : ℕ) : u ∈ hyperVertexBall H u rad := by
  induction rad with
  | zero => simp [hyperVertexBall]
  | succ k ih => exact Finset.mem_union_left _ ih

lemma hyperVertexBall_mono (u : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hyperVertexBall H u r₁ ⊆ hyperVertexBall H u r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma hyperEdgeBall_mono (u : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hyperEdgeBall H u r₁ ⊆ hyperEdgeBall H u r₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (hyperVertexBall_mono H u h)

lemma hyperVertexBall_step {u v w : Fin n} {rad : ℕ} (hv : v ∈ hyperVertexBall H u rad)
    {e : Fin m} (hve : v ∈ H.verts e) (hwe : w ∈ H.verts e) :
    w ∈ hyperVertexBall H u (rad + 1) := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, ?_⟩)
  exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hve⟩, hwe⟩

lemma hyperVertexBall_trans {u v w : Fin n} {r₁ r₂ : ℕ}
    (hv : v ∈ hyperVertexBall H u r₁) (hw : w ∈ hyperVertexBall H v r₂) :
    w ∈ hyperVertexBall H u (r₁ + r₂) := by
  induction r₂ generalizing w with
  | zero =>
    simp only [hyperVertexBall, Finset.mem_singleton] at hw
    simpa [hw] using hv
  | succ k ih =>
    rcases Finset.mem_union.1 hw with hw' | hw'
    · exact hyperVertexBall_mono H u (by omega : r₁ + k ≤ r₁ + (k + 1)) (ih hw')
    · rcases Finset.mem_biUnion.1 hw' with ⟨x, hx, hx'⟩
      rcases Finset.mem_biUnion.1 hx' with ⟨e, he, hwe⟩
      have hxe : x ∈ H.verts e := (Finset.mem_filter.1 he).2
      have hx_u : x ∈ hyperVertexBall H u (r₁ + k) := ih hx
      rw [← Nat.add_assoc]
      exact hyperVertexBall_step H hx_u hxe hwe

lemma hyperVertexBall_symm {u v : Fin n} {rad : ℕ} (hv : v ∈ hyperVertexBall H u rad) :
    u ∈ hyperVertexBall H v rad := by
  induction rad generalizing u v with
  | zero =>
    simp only [hyperVertexBall, Finset.mem_singleton] at hv ⊢
    exact hv.symm
  | succ k ih =>
    rcases Finset.mem_union.1 hv with hv' | hv'
    · exact hyperVertexBall_mono H v (Nat.le_succ k) (ih hv')
    · rcases Finset.mem_biUnion.1 hv' with ⟨x, hx, hx'⟩
      rcases Finset.mem_biUnion.1 hx' with ⟨e, he, hve⟩
      have hxe : x ∈ H.verts e := (Finset.mem_filter.1 he).2
      have hx_v : x ∈ hyperVertexBall H v 1 :=
        hyperVertexBall_step H (self_mem_hyperVertexBall H v 0) hve hxe
      have hu_x : u ∈ hyperVertexBall H x k := ih hx
      have hu_v : u ∈ hyperVertexBall H v (1 + k) := hyperVertexBall_trans H hx_v hu_x
      rwa [Nat.add_comm] at hu_v

lemma hyperVertexBall_of_inter_hyperEdgeBall {u v : Fin n} {r₁ r₂ : ℕ}
    (h : ¬ Disjoint (hyperEdgeBall H u r₁) (hyperEdgeBall H v r₂)) :
    v ∈ hyperVertexBall H u (r₁ + r₂ + 1) := by
  rw [Finset.not_disjoint_iff] at h
  rcases h with ⟨e, heu, hev⟩
  rcases Finset.mem_biUnion.1 heu with ⟨x, hxu, hxe⟩
  rcases Finset.mem_biUnion.1 hev with ⟨y, hyv, hye⟩
  have hx : x ∈ H.verts e := (Finset.mem_filter.1 hxe).2
  have hy : y ∈ H.verts e := (Finset.mem_filter.1 hye).2
  have hy_u : y ∈ hyperVertexBall H u (r₁ + 1) := hyperVertexBall_step H hxu hx hy
  have hv_y : v ∈ hyperVertexBall H y r₂ := hyperVertexBall_symm H hyv
  have hv_u := hyperVertexBall_trans H hy_u hv_y
  rwa [show r₁ + 1 + r₂ = r₁ + r₂ + 1 by omega] at hv_u

lemma card_hyperVertexBall_le {D : ℕ} (hdeg : H.MaxDegLe D) (u : Fin n) (rad : ℕ) :
    (hyperVertexBall H u rad).card ≤ ((r - 1) * D + 1) ^ rad := by
  induction rad with
  | zero => simp [hyperVertexBall]
  | succ k ih =>
    have hsub : hyperVertexBall H u (k + 1) ⊆
        (hyperVertexBall H u k).biUnion (fun v =>
          insert v ((edgesAt H v).biUnion (fun e => (H.verts e).erase v))) := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw' | hw'
      · exact Finset.mem_biUnion.2 ⟨w, hw', Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_biUnion.1 hw' with ⟨v, hv, hve⟩
        rcases Finset.mem_biUnion.1 hve with ⟨e, he, hwe⟩
        refine Finset.mem_biUnion.2 ⟨v, hv, ?_⟩
        by_cases hvw : w = v
        · subst hvw; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_erase.2 ⟨hvw, hwe⟩⟩)
    have hstep : ∀ v : Fin n,
        (insert v ((edgesAt H v).biUnion (fun e => (H.verts e).erase v))).card ≤ (r - 1) * D + 1 := by
      intro v
      calc (insert v ((edgesAt H v).biUnion (fun e => (H.verts e).erase v))).card
          ≤ ((edgesAt H v).biUnion (fun e => (H.verts e).erase v)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (∑ e ∈ edgesAt H v, ((H.verts e).erase v).card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _e ∈ edgesAt H v, (r - 1)) + 1 := by
            refine Nat.add_le_add_right (Finset.sum_le_sum fun e he => ?_) 1
            rw [card_verts_erase H (Finset.mem_filter.1 he).2]
        _ = (edgesAt H v).card * (r - 1) + 1 := by simp
        _ ≤ D * (r - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hdeg v)) 1
        _ = (r - 1) * D + 1 := by rw [Nat.mul_comm]
    calc (hyperVertexBall H u (k + 1)).card
        ≤ ((hyperVertexBall H u k).biUnion (fun v =>
            insert v ((edgesAt H v).biUnion (fun e => (H.verts e).erase v)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ hyperVertexBall H u k,
            (insert v ((edgesAt H v).biUnion (fun e => (H.verts e).erase v))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ hyperVertexBall H u k, ((r - 1) * D + 1) :=
          Finset.sum_le_sum fun v _ => hstep v
      _ = (hyperVertexBall H u k).card * ((r - 1) * D + 1) := by simp
      _ ≤ ((r - 1) * D + 1) ^ k * ((r - 1) * D + 1) := Nat.mul_le_mul_right _ ih
      _ = ((r - 1) * D + 1) ^ (k + 1) := by rw [pow_succ]

lemma card_hyperEdgeBall_le {D : ℕ} (hdeg : H.MaxDegLe D) (u : Fin n) (rad : ℕ) :
    (hyperEdgeBall H u rad).card ≤ D * ((r - 1) * D + 1) ^ rad := by
  calc (hyperEdgeBall H u rad).card
      ≤ ∑ v ∈ hyperVertexBall H u rad, (edgesAt H v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ hyperVertexBall H u rad, D := Finset.sum_le_sum fun v _ => hdeg v
    _ = (hyperVertexBall H u rad).card * D := by simp
    _ ≤ ((r - 1) * D + 1) ^ rad * D := Nat.mul_le_mul_right D (card_hyperVertexBall_le H hdeg u rad)
    _ = D * ((r - 1) * D + 1) ^ rad := Nat.mul_comm _ _

end HyperGraphBasics

section BergePathsAndGaps

variable {n m r : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)

/-- A simple Berge path of length `len` in `H`: `len + 1` distinct vertices `vs` and `len`
distinct edges `es` with `{vs i, vs (i + 1)} ⊆ H.verts (es i)`. -/
structure BergePath (len : ℕ) where
  vs : Fin (len + 1) → Fin n
  es : Fin len → Fin m
  vs_inj : Function.Injective vs
  es_inj : Function.Injective es
  inc_left : ∀ i : Fin len, vs i.castSucc ∈ H.verts (es i)
  inc_right : ∀ i : Fin len, vs i.succ ∈ H.verts (es i)

/-- Every vertex on a `BergePath` of length `len` lies in `hyperVertexBall (P.vs 0) len`. -/
lemma bergePath_vs_mem_ball {len : ℕ} (P : BergePath H len) (i : Fin (len + 1)) :
    P.vs i ∈ hyperVertexBall H (P.vs 0) i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact self_mem_hyperVertexBall H _ 0
  | succ k ih =>
    have hk' : k < len := by omega
    have hprev := ih (by omega)
    exact hyperVertexBall_step H hprev (P.inc_left ⟨k, hk'⟩) (P.inc_right ⟨k, hk'⟩)

/-- Every edge on a `BergePath` of length `len` lies in `hyperEdgeBall (P.vs 0) len`. -/
lemma bergePath_es_mem_ball {len : ℕ} (P : BergePath H len) (i : Fin len) :
    P.es i ∈ hyperEdgeBall H (P.vs 0) len := by
  have hv : P.vs i.castSucc ∈ hyperVertexBall H (P.vs 0) len :=
    hyperVertexBall_mono H (P.vs 0) (by omega : i.1 ≤ len) (bergePath_vs_mem_ball H P i.castSucc)
  exact Finset.mem_biUnion.2 ⟨P.vs i.castSucc, hv,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, P.inc_left i⟩⟩

/-- Every displayed vertex on a `BergeCycle` lies in `hyperVertexBall (cyc.vs 0) k`. -/
lemma bergeCycle_vs_mem_ball {k : ℕ} (cyc : BergeCycle H k) (i : Fin k) :
    cyc.vs i ∈ hyperVertexBall H (cyc.vs ⟨0, by have := cyc.hk; omega⟩) i.1 := by
  rcases i with ⟨t, ht⟩
  induction t with
  | zero => exact self_mem_hyperVertexBall H _ 0
  | succ t ih =>
    have ht' : t < k := by omega
    have hprev := ih ht'
    have hright := cyc.inc_right ⟨t, ht'⟩
    have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt ht
    have hright' : cyc.vs ⟨t + 1, ht⟩ ∈ H.verts (cyc.es ⟨t, ht'⟩) := by
      convert hright using 2
      exact Fin.ext hmod.symm
    exact hyperVertexBall_step H hprev (cyc.inc_left ⟨t, ht'⟩) hright'

/-- Every edge on a `BergeCycle` of length `k` lies in `hyperEdgeBall v k` for any vertex `v` of any
edge on the cycle. -/
lemma bergeCycle_es_mem_ball {k : ℕ} (cyc : BergeCycle H k) {v : Fin n} {i₀ : Fin k}
    (hv : v ∈ H.verts (cyc.es i₀)) (j : Fin k) :
    cyc.es j ∈ hyperEdgeBall H v (2 * k + 1) := by
  have hk0 : 0 < k := by have := cyc.hk; omega
  let v0 := cyc.vs ⟨0, hk0⟩
  have hi0 : cyc.vs i₀ ∈ hyperVertexBall H v0 k :=
    hyperVertexBall_mono H v0 (by omega) (bergeCycle_vs_mem_ball H cyc i₀)
  have hv_v0 : v ∈ hyperVertexBall H v0 (k + 1) :=
    hyperVertexBall_step H hi0 (cyc.inc_left i₀) hv
  have hv0_v : v0 ∈ hyperVertexBall H v (k + 1) := hyperVertexBall_symm H hv_v0
  have hj_v0 : cyc.vs j ∈ hyperVertexBall H v0 k :=
    hyperVertexBall_mono H v0 (by omega) (bergeCycle_vs_mem_ball H cyc j)
  have hj_v : cyc.vs j ∈ hyperVertexBall H v (2 * k + 1) := by
    have h := hyperVertexBall_trans H hv0_v hj_v0
    rwa [show k + 1 + k = 2 * k + 1 by omega] at h
  exact Finset.mem_biUnion.2 ⟨cyc.vs j, hj_v,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, cyc.inc_left j⟩⟩

/-- Gap-filling family for Eq. `(4.1)` (`eq:gap`): edge sequences of length `u ≥ 1` connecting
vertex `x` to vertex `y`. -/
def gapSeqFam : ℕ → Fin n → Fin n → Family (List (Fin m))
  | 0, _, _ => Family.empty
  | 1, x, y => Family.guard (x ≠ y)
      (Family.branch (edgesThrough H x y) fun e => Family.one [e])
  | u + 2, x, y =>
      Family.branch (edgesAt H x) fun e =>
      Family.branch ((H.verts e).erase x) fun x' =>
      Family.mapVal (List.cons e) (gapSeqFam (u + 1) x' y)

lemma gapSeqFam_length {u : ℕ} {x y : Fin n} {l : List (Fin m)}
    (hl : (gapSeqFam H u x y).Has l) : l.length = u := by
  induction u generalizing x l with
  | zero => exact (Family.has_empty_iff hl).elim
  | succ u ih =>
    cases u with
    | zero =>
      rcases (Family.has_guard_iff.1 hl).2 with ⟨⟨e, _⟩, _, rfl⟩
      rfl
    | succ u =>
      simp only [gapSeqFam, Family.has_branch_iff, Family.has_mapVal_iff] at hl
      rcases hl with ⟨e, _, x', _, rest, hrest, rfl⟩
      simp [ih hrest]

/-- Eq. `(4.1)` (`eq:gap`): a positive gap of length `u ≥ 1` between two fixed junctions has at most
`m₀ * ((r - 1) * D)^(u - 1)` fillings. -/
lemma gapSeqFam_eval_one_le {D m₀ : ℕ} (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    {u : ℕ} (hu : 1 ≤ u) (x y : Fin n) :
    (gapSeqFam H u x y).eval (fun _ => (1 : ℝ)) ≤
      (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1) := by
  induction u generalizing x with
  | zero => omega
  | succ u ih =>
    cases u with
    | zero =>
      simp only [gapSeqFam, Family.eval_guard, Family.eval_branch, Family.eval_one,
        Finset.sum_const, nsmul_eq_mul, mul_one, Nat.sub_self, pow_zero]
      split_ifs with hxy
      · exact_mod_cast hcod x y hxy
      · exact Nat.cast_nonneg _
    | succ u =>
      simp only [gapSeqFam, Family.eval_branch, Family.eval_mapVal]
      have hih : ∀ x' : Fin n, (gapSeqFam H (u + 1) x' y).eval (fun _ => (1 : ℝ)) ≤
          (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u := by
        intro x'
        simpa using ih (by omega) x'
      calc ∑ e ∈ edgesAt H x, ∑ x' ∈ (H.verts e).erase x,
            (gapSeqFam H (u + 1) x' y).eval (fun _ => (1 : ℝ))
          ≤ ∑ e ∈ edgesAt H x, ∑ _x' ∈ (H.verts e).erase x,
              ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u) :=
            Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x' _ => hih x'
        _ = ∑ e ∈ edgesAt H x,
              (((H.verts e).erase x).card : ℝ) * ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp
        _ = ((edgesAt H x).card : ℝ) * (((r - 1 : ℕ) : ℝ) *
              ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u)) := by
            have hcard : ∀ e ∈ edgesAt H x, ((H.verts e).erase x).card = r - 1 :=
              fun e he => card_verts_erase H (Finset.mem_filter.1 he).2
            rw [Finset.sum_congr rfl (fun e he => by rw [hcard e he]), Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (((r - 1 : ℕ) : ℝ) *
              ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hdeg x
        _ = (m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u + 1) := by
            rw [pow_succ]; ring

/-- Completeness of `gapSeqFam`: any valid edge-vertex chain of length `u ≥ 1` with distinct
consecutive vertices appears in `gapSeqFam H u (vs 0) (vs u)`. -/
lemma gapSeqFam_has_of_chain {u : ℕ} (hu : 1 ≤ u)
    (vs : Fin (u + 1) → Fin n) (es : Fin u → Fin m)
    (hne : ∀ i : Fin u, vs i.castSucc ≠ vs i.succ)
    (hleft : ∀ i : Fin u, vs i.castSucc ∈ H.verts (es i))
    (hright : ∀ i : Fin u, vs i.succ ∈ H.verts (es i)) :
    (gapSeqFam H u (vs 0) (vs ⟨u, Nat.lt_succ_self u⟩)).Has (List.ofFn es) := by
  induction u with
  | zero => omega
  | succ u ih =>
    cases u with
    | zero =>
      simp only [gapSeqFam, Family.has_guard_iff, Family.has_branch_iff, Family.has_one_iff]
      refine ⟨hne ⟨0, by omega⟩, es ⟨0, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hleft ⟨0, by omega⟩, hright ⟨0, by omega⟩⟩
      · simp [List.ofFn_succ]
    | succ u =>
      simp only [gapSeqFam, Family.has_branch_iff, Family.has_mapVal_iff]
      refine ⟨es 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hleft 0⟩,
        vs ⟨1, by omega⟩, Finset.mem_erase.2 ⟨(hne 0).symm, hright 0⟩,
        List.ofFn (fun i : Fin (u + 1) => es i.succ), ?_, ?_⟩
      · have htail := ih (by omega)
          (fun i : Fin (u + 2) => vs i.succ)
          (fun i : Fin (u + 1) => es i.succ)
          (fun i => hne i.succ)
          (fun i => hleft i.succ)
          (fun i => hright i.succ)
        simpa using htail
      · simp [List.ofFn_succ]

/-- Open-end hypergraph path family of length `u` starting from `x` (allowing `u = 0`). -/
def openSeqFam : ℕ → Fin n → Family (List (Fin m))
  | 0, _ => Family.one []
  | 1, x => Family.branch (edgesAt H x) fun e => Family.one [e]
  | u + 2, x =>
      Family.branch (edgesAt H x) fun e =>
      Family.branch ((H.verts e).erase x) fun x' =>
      Family.mapVal (List.cons e) (openSeqFam (u + 1) x')

lemma openSeqFam_length {u : ℕ} {x : Fin n} {l : List (Fin m)}
    (hl : (openSeqFam H u x).Has l) : l.length = u := by
  induction u generalizing x l with
  | zero =>
    rw [openSeqFam, Family.has_one_iff] at hl
    subst hl; rfl
  | succ u ih =>
    cases u with
    | zero =>
      simp only [openSeqFam, Family.has_branch_iff, Family.has_one_iff] at hl
      rcases hl with ⟨e, _, rfl⟩; rfl
    | succ u =>
      simp only [openSeqFam, Family.has_branch_iff, Family.has_mapVal_iff] at hl
      rcases hl with ⟨e, _, x', _, rest, hrest, rfl⟩
      simp [ih hrest]

lemma openSeqFam_eval_one_le {D : ℕ} (hdeg : H.MaxDegLe D) (u : ℕ) (x : Fin n) :
    (openSeqFam H u x).eval (fun _ => (1 : ℝ)) ≤
      if u = 0 then 1 else (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u - 1) := by
  induction u generalizing x with
  | zero => simp [openSeqFam]
  | succ u ih =>
    cases u with
    | zero =>
      simp only [openSeqFam, Family.eval_branch, Family.eval_one, Finset.sum_const, nsmul_eq_mul,
        mul_one, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
      exact_mod_cast hdeg x
    | succ u =>
      simp only [openSeqFam, Family.eval_branch, Family.eval_mapVal, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      have hih : ∀ x' : Fin n, (openSeqFam H (u + 1) x').eval (fun _ => (1 : ℝ)) ≤
          (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u := by
        intro x'
        simpa using ih x'
      calc ∑ e ∈ edgesAt H x, ∑ x' ∈ (H.verts e).erase x,
            (openSeqFam H (u + 1) x').eval (fun _ => (1 : ℝ))
          ≤ ∑ e ∈ edgesAt H x, ∑ _x' ∈ (H.verts e).erase x,
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u) :=
            Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x' _ => hih x'
        _ = ((edgesAt H x).card : ℝ) * (((r - 1 : ℕ) : ℝ) *
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u)) := by
            have hcard : ∀ e ∈ edgesAt H x, ((H.verts e).erase x).card = r - 1 :=
              fun e he => card_verts_erase H (Finset.mem_filter.1 he).2
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl (fun e he => by rw [hcard e he]), Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (((r - 1 : ℕ) : ℝ) *
              ((D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ u)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hdeg x
        _ = (D : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (u + 1) := by
            rw [pow_succ]; ring

lemma openSeqFam_has_of_chain {u : ℕ}
    (vs : Fin (u + 1) → Fin n) (es : Fin u → Fin m)
    (hne : ∀ i : Fin u, vs i.castSucc ≠ vs i.succ)
    (hleft : ∀ i : Fin u, vs i.castSucc ∈ H.verts (es i))
    (hright : ∀ i : Fin u, vs i.succ ∈ H.verts (es i)) :
    (openSeqFam H u (vs 0)).Has (List.ofFn es) := by
  induction u with
  | zero =>
    simp [openSeqFam, Family.has_one_iff]
  | succ u ih =>
    cases u with
    | zero =>
      simp only [openSeqFam, Family.has_branch_iff, Family.has_one_iff]
      exact ⟨es 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hleft 0⟩, by simp [List.ofFn_succ]⟩
    | succ u =>
      simp only [openSeqFam, Family.has_branch_iff, Family.has_mapVal_iff]
      refine ⟨es 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hleft 0⟩,
        vs ⟨1, by omega⟩, Finset.mem_erase.2 ⟨(hne 0).symm, hright 0⟩,
        List.ofFn (fun i : Fin (u + 1) => es i.succ), ?_, ?_⟩
      · simpa using ih (fun i : Fin (u + 2) => vs i.succ) (fun i : Fin (u + 1) => es i.succ)
          (fun i => hne i.succ) (fun i => hleft i.succ) (fun i => hright i.succ)
      · simp [List.ofFn_succ]

/-- Multi-gap filling family: fills a list of gap specifications `(startVert, endVert, gapLen)`
(allowing zero-length gaps where `startVert = endVert`). -/
def fillGapsFam : List (Fin n × Fin n × ℕ) → Family (List (List (Fin m)))
  | [] => Family.one []
  | (x, y, g) :: rest =>
      if g = 0 then
        Family.guard (x = y) (Family.mapVal (List.cons []) (fillGapsFam rest))
      else
        Family.branch (gapSeqFam H g x y).nodes fun idx =>
          Family.mapVal (List.cons ((gapSeqFam H g x y).value idx)) (fillGapsFam rest)

/-- Number of positive gaps in a specification list. -/
def posGapCount : List (Fin n × Fin n × ℕ) → ℕ
  | [] => 0
  | (_, _, g) :: rest => (if g = 0 then 0 else 1) + posGapCount rest

/-- Total edge length across a specification list. -/
def sumGapLen : List (Fin n × Fin n × ℕ) → ℕ
  | [] => 0
  | (_, _, g) :: rest => g + sumGapLen rest

lemma posGapCount_le_sumGapLen (specs : List (Fin n × Fin n × ℕ)) :
    posGapCount specs ≤ sumGapLen specs := by
  induction specs with
  | nil => simp [posGapCount, sumGapLen]
  | cons hd tl ih =>
    rcases hd with ⟨x, y, g⟩
    simp only [posGapCount, sumGapLen]
    split_ifs <;> omega

lemma fillGapsFam_eval_one_le {D m₀ : ℕ} (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    (specs : List (Fin n × Fin n × ℕ)) :
    (fillGapsFam H specs).eval (fun _ => (1 : ℝ)) ≤
      (m₀ : ℝ) ^ posGapCount specs *
        (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (sumGapLen specs - posGapCount specs) := by
  induction specs with
  | nil => simp [fillGapsFam, posGapCount, sumGapLen]
  | cons hd tl ih =>
    rcases hd with ⟨x, y, g⟩
    simp only [fillGapsFam, posGapCount, sumGapLen]
    split_ifs with hg
    · subst hg
      simp only [Family.eval_guard, Family.eval_mapVal, zero_add]
      split_ifs
      · exact ih
      · positivity
    · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg
      simp only [Family.eval_branch, Family.eval_mapVal]
      have hgap := gapSeqFam_eval_one_le H hdeg hcod hg1 x y
      have hsum : ∑ _idx ∈ (gapSeqFam H g x y).nodes, (fillGapsFam H tl).eval (fun _ => (1 : ℝ)) =
          (gapSeqFam H g x y).eval (fun _ => (1 : ℝ)) * (fillGapsFam H tl).eval (fun _ => (1 : ℝ)) := by
        simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      have hnonneg : 0 ≤ (fillGapsFam H tl).eval (fun _ => (1 : ℝ)) :=
        Family.eval_nonneg _ (fun _ _ => zero_le_one)
      have hmul := mul_le_mul hgap ih hnonneg (by positivity)
      have hle_tl := posGapCount_le_sumGapLen tl
      have hexp : g - 1 + (sumGapLen tl - posGapCount tl) =
          g + sumGapLen tl - (1 + posGapCount tl) := by omega
      calc (gapSeqFam H g x y).eval (fun _ => (1 : ℝ)) * (fillGapsFam H tl).eval (fun _ => (1 : ℝ))
          ≤ ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (g - 1)) *
              ((m₀ : ℝ) ^ posGapCount tl *
                (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (sumGapLen tl - posGapCount tl)) := hmul
        _ = (m₀ : ℝ) ^ (1 + posGapCount tl) *
              (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (g - 1 + (sumGapLen tl - posGapCount tl)) := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = (m₀ : ℝ) ^ (1 + posGapCount tl) *
              (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (g + sumGapLen tl - (1 + posGapCount tl)) := by
            rw [hexp]

end BergePathsAndGaps

section HyperColorHost

variable {n m r N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
  (L' : Fin m → Finset (Fin N))

/-- Resource type of the hypergraph coloring host: job `Sum.inl e` or vertex-color `Sum.inr (v, c)`. -/
abbrev HyperRes (n m N : ℕ) := Fin m ⊕ (Fin n × Fin N)

/-- Assignment type of the hypergraph coloring host: edge-color pairs `(e, c)` with `c ∈ L' e`. -/
abbrev HyperAssign (L' : Fin m → Finset (Fin N)) := { p : Fin m × Fin N // p.2 ∈ L' p.1 }

/-- Resource incidence set of assignment `(e, c)`: `{inl e} ∪ {inr (v, c) | v ∈ H.verts e}`. -/
def hyperAssignRes (x : HyperAssign L') : Finset (HyperRes n m N) :=
  insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun v => Sum.inr (v, x.1.2)))

/-- Alternating assignment set obtained by coloring a list of edges with alternating colors `c₁, c₂`. -/
def hyperAltListSet : List (Fin m) → Fin N → Fin N → Finset (HyperAssign L')
  | [], _, _ => ∅
  | e :: rest, c₁, c₂ =>
      if h : c₁ ∈ L' e then insert ⟨(e, c₁), h⟩ (hyperAltListSet rest c₂ c₁)
      else hyperAltListSet rest c₂ c₁

lemma hyperAltListSet_card_le (es : List (Fin m)) (c₁ c₂ : Fin N) :
    (hyperAltListSet L' es c₁ c₂).card ≤ es.length := by
  induction es generalizing c₁ c₂ with
  | nil => simp [hyperAltListSet]
  | cons e rest ih =>
    simp only [hyperAltListSet, List.length_cons]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih c₂ c₁) 1)
    · exact (ih c₂ c₁).trans (Nat.le_succ _)

lemma hyperAltListSet_mem_edges {es : List (Fin m)} {c₁ c₂ : Fin N} {x : HyperAssign L'}
    (hx : x ∈ hyperAltListSet L' es c₁ c₂) : x.1.1 ∈ es := by
  induction es generalizing c₁ c₂ with
  | nil => simp [hyperAltListSet] at hx
  | cons e rest ih =>
    simp only [hyperAltListSet] at hx
    split_ifs at hx
    · rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx')
    · exact List.mem_cons_of_mem _ (ih hx)

lemma hyperAltListSet_mem_colors {es : List (Fin m)} {c₁ c₂ : Fin N} {x : HyperAssign L'}
    (hx : x ∈ hyperAltListSet L' es c₁ c₂) : x.1.2 = c₁ ∨ x.1.2 = c₂ := by
  induction es generalizing c₁ c₂ with
  | nil => simp [hyperAltListSet] at hx
  | cons e rest ih =>
    simp only [hyperAltListSet] at hx
    split_ifs at hx
    · rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Or.inl rfl
      · exact (ih hx').symm
    · exact (ih hx).symm

lemma mem_hyperAltListSet_ofFn {k' : ℕ} (es' : Fin k' → Fin m) (d₁ d₂ : Fin N)
    (i : Fin k') (hi : (if Even i.1 then d₁ else d₂) ∈ L' (es' i)) :
    ⟨(es' i, if Even i.1 then d₁ else d₂), hi⟩ ∈
      hyperAltListSet L' (List.ofFn es') d₁ d₂ := by
  induction k' generalizing d₁ d₂ with
  | zero => exact Fin.elim0 i
  | succ k' ihk =>
    rw [List.ofFn_succ, hyperAltListSet]
    cases i using Fin.cases with
    | zero =>
      have h0 : Even (0 : ℕ) := Even.zero
      simp only [Fin.val_zero, h0, ↓reduceIte] at hi ⊢
      simp only [hi, ↓reduceDIte]
      exact Finset.mem_insert_self _ _
    | succ i' =>
      have hpar' : (if Even i'.succ.1 then d₁ else d₂) = (if Even i'.1 then d₂ else d₁) := by
        by_cases h : Even i'.1
        · have hne : ¬ Even (i'.1 + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
          simp [Fin.val_succ, h, hne]
        · have hev : Even (i'.1 + 1) := by rw [Nat.even_add_one]; exact h
          simp [Fin.val_succ, h, hev]
      have hrec := ihk (fun q => es' q.succ) d₂ d₁ i' (hpar' ▸ hi)
      have hrec' : ⟨(es' i'.succ, if Even i'.succ.1 then d₁ else d₂), hi⟩ ∈
          hyperAltListSet L' (List.ofFn fun q => es' q.succ) d₂ d₁ := by
        convert hrec using 1
        apply Subtype.ext; exact Prod.ext rfl hpar'
      by_cases h0L : d₁ ∈ L' (es' 0) <;> simp only [h0L, ↓reduceDIte]
      · exact Finset.mem_insert_of_mem hrec'
      · exact hrec'

lemma hyperAltListSet_ofFn_subset {k' : ℕ} (es' : Fin k' → Fin m) (d₁ d₂ : Fin N)
    {C : Finset (HyperAssign L')}
    (hall : ∀ i : Fin k', ∃ h : (if Even i.1 then d₁ else d₂) ∈ L' (es' i),
      ⟨(es' i, if Even i.1 then d₁ else d₂), h⟩ ∈ C) :
    hyperAltListSet L' (List.ofFn es') d₁ d₂ ⊆ C := by
  induction k' generalizing d₁ d₂ with
  | zero => simp [hyperAltListSet]
  | succ k' ihk =>
    rw [List.ofFn_succ, hyperAltListSet]
    have h0' := hall 0
    have h0ev : Even (0 : ℕ) := Even.zero
    simp only [Fin.val_zero, h0ev, ↓reduceIte] at h0'
    simp only [h0'.1, ↓reduceDIte]
    refine Finset.insert_subset h0'.2 (ihk (fun q => es' q.succ) d₂ d₁ fun q => ?_)
    have hq := hall q.succ
    have hpar' : (if Even q.succ.1 then d₁ else d₂) = (if Even q.1 then d₂ else d₁) := by
      by_cases h : Even q.1
      · have hne : ¬ Even (q.1 + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
        simp [Fin.val_succ, h, hne]
      · have hev : Even (q.1 + 1) := by rw [Nat.even_add_one]; exact h
        simp [Fin.val_succ, h, hev]
    rw [hpar'] at hq
    exact hq

/-- Predicate that a set of assignments `C` is a compatible matching in the hypergraph host. -/
def HyperIsMatching (C : Finset (HyperAssign L')) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (hyperAssignRes H L' x) (hyperAssignRes H L' y)

/-- Raw short conflicts: matching assignment sets forming an alternating Berge cycle of even
length `4 ≤ j ≤ g - 2`. -/
def hyperRawConflicts (g : ℕ) : Finset (Finset (HyperAssign L')) :=
  Finset.univ.filter fun C =>
    HyperIsMatching H L' C ∧ 4 ≤ C.card ∧ C.card ≤ g - 2 ∧ Even C.card ∧
    ∃ (cyc : BergeCycle H C.card) (c₁ c₂ : Fin N), c₁ ≠ c₂ ∧
      ∀ i : Fin C.card,
        ∃ h : (if Even i.1 then c₁ else c₂) ∈ L' (cyc.es i),
          ⟨(cyc.es i, if Even i.1 then c₁ else c₂), h⟩ ∈ C

/-- Inclusion-minimal short conflicts for `hyperColorHost`. -/
def hyperConflicts (g : ℕ) : Finset (Finset (HyperAssign L')) :=
  (hyperRawConflicts H L' g).filter fun C =>
    ∀ C' ∈ hyperRawConflicts H L' g, C' ⊆ C → C' = C

/-- The `MatchingHostSpec` for `r`-uniform hypergraph coloring with trimmed lists `L'` and
short-cycle cutoff `g`. -/
def hyperColorHost (g : ℕ) : MatchingHostSpec (HyperRes n m N) (HyperAssign L') where
  res := hyperAssignRes H L'
  targets := Finset.univ.image Sum.inl
  conflicts := hyperConflicts H L' g

/-- Partial hypergraph edge coloring induced by a matching `M` of `hyperColorHost`. -/
def hyperColoringOf (M : Finset (HyperAssign L')) (e : Fin m) : Option (Fin N) :=
  if h : ∃ x ∈ M, x.1.1 = e then some h.choose.1.2 else none

lemma hyperColoringOf_eq_some_iff {g : ℕ} {M : Finset (HyperAssign L')}
    (hM : (hyperColorHost H L' g).IsMatching M) {e : Fin m} {c : Fin N} :
    hyperColoringOf L' M e = some c ↔ ∃ h : c ∈ L' e, ⟨(e, c), h⟩ ∈ M := by
  constructor
  · intro heq
    unfold hyperColoringOf at heq
    split_ifs at heq with hex
    · have hchoose := hex.choose_spec
      have hc : hex.choose.1.2 = c := Option.some.inj heq
      have hx_eq : hex.choose = ⟨(e, c), hchoose.2 ▸ hc ▸ hex.choose.2⟩ := by
        apply Subtype.ext
        exact Prod.ext hchoose.2 hc
      exact ⟨hchoose.2 ▸ hc ▸ hex.choose.2, hx_eq ▸ hchoose.1⟩
  · rintro ⟨hc, hxM⟩
    unfold hyperColoringOf
    have hex : ∃ x ∈ M, x.1.1 = e := ⟨⟨(e, c), hc⟩, hxM, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    have hch := hex.choose_spec
    by_contra hne
    have hxne : hex.choose ≠ ⟨(e, c), hc⟩ := fun h => hne (by rw [h])
    have hdisj := hM hex.choose hch.1 ⟨(e, c), hc⟩ hxM hxne
    have hmem1 : (Sum.inl e : HyperRes n m N) ∈ hyperAssignRes H L' hex.choose := by
      unfold hyperAssignRes
      rw [hch.2]
      exact Finset.mem_insert_self _ _
    have hmem2 : (Sum.inl e : HyperRes n m N) ∈ hyperAssignRes H L' ⟨(e, c), hc⟩ :=
      Finset.mem_insert_self _ _
    exact Finset.disjoint_left.1 hdisj hmem1 hmem2

lemma hyperColoringOf_mem_list {g : ℕ} {M : Finset (HyperAssign L')}
    (hM : (hyperColorHost H L' g).IsMatching M) {e : Fin m} {c : Fin N}
    (hc : hyperColoringOf L' M e = some c) : c ∈ L' e :=
  ((hyperColoringOf_eq_some_iff H L' hM).1 hc).1

lemma hyperColoringOf_eq_none_iff {g : ℕ} {M : Finset (HyperAssign L')} {e : Fin m} :
    hyperColoringOf L' M e = none ↔ Sum.inl e ∈ (hyperColorHost H L' g).vac M := by
  unfold hyperColoringOf MatchingHostSpec.vac
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x hxM hmem
    simp only [hyperColorHost, hyperAssignRes, Finset.mem_insert, Finset.mem_image,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false] at hmem
    have hex : ∃ y ∈ M, y.1.1 = e := ⟨x, hxM, hmem.symm⟩
    simp only [hex, ↓reduceDIte] at h
    exact (Option.some_ne_none _ h).elim
  · intro hvac
    split_ifs with hex
    · rcases hex with ⟨x, hxM, hxe⟩
      exfalso
      apply hvac x hxM
      simp only [hyperColorHost, hyperAssignRes, Finset.mem_insert]
      exact Or.inl (congrArg Sum.inl hxe.symm)
    · rfl

lemma hyperColoringOf_proper {g : ℕ} {M : Finset (HyperAssign L')}
    (hM : (hyperColorHost H L' g).IsMatching M) :
    IsProperPartialHyperEdgeColoring H (hyperColoringOf L' M) := by
  intro e₁ e₂ hne hndisj c hc₁ hc₂
  rcases (hyperColoringOf_eq_some_iff H L' hM).1 hc₁ with ⟨h1, hm1⟩
  rcases (hyperColoringOf_eq_some_iff H L' hM).1 hc₂ with ⟨h2, hm2⟩
  have hxne : (⟨(e₁, c), h1⟩ : HyperAssign L') ≠ ⟨(e₂, c), h2⟩ := fun h =>
    hne (congrArg (fun z => z.1.1) h)
  have hdisj := hM _ hm1 _ hm2 hxne
  rw [Finset.not_disjoint_iff] at hndisj
  rcases hndisj with ⟨v, hv₁, hv₂⟩
  have hmem1 : (Sum.inr (v, c) : HyperRes n m N) ∈ hyperAssignRes H L' ⟨(e₁, c), h1⟩ :=
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, hv₁, rfl⟩)
  have hmem2 : (Sum.inr (v, c) : HyperRes n m N) ∈ hyperAssignRes H L' ⟨(e₂, c), h2⟩ :=
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, hv₂, rfl⟩)
  exact Finset.disjoint_left.1 hdisj hmem1 hmem2

/-- In a proper partial hypergraph coloring, any bichromatic Berge cycle of length `k ≥ 2` has
even length and alternating colors. -/
lemma bergeCycle_bichromatic_even_alt {Φ : Fin m → Option (Fin N)}
    (hprop : IsProperPartialHyperEdgeColoring H Φ) {k : ℕ} (cyc : BergeCycle H k)
    {c₁ c₂ : Fin N} (hcol : ∀ i : Fin k, Φ (cyc.es i) = some c₁ ∨ Φ (cyc.es i) = some c₂) :
    Even k ∧ ∃ a b : Fin N, a ≠ b ∧
      ({a, b} : Finset (Fin N)) = {c₁, c₂} ∧
      ∀ i : Fin k, Φ (cyc.es i) = some (if Even i.1 then a else b) := by
  have hk2 : 2 ≤ k := cyc.hk
  have h01_ne : cyc.es ⟨0, by omega⟩ ≠ cyc.es ⟨1, by omega⟩ :=
    fun h => by have := cyc.es_inj h; simp at this
  have h01_nd : ¬ Disjoint (H.verts (cyc.es ⟨0, by omega⟩)) (H.verts (cyc.es ⟨1, by omega⟩)) := by
    rw [Finset.not_disjoint_iff]
    refine ⟨cyc.vs ⟨1, by omega⟩, ?_, cyc.inc_left ⟨1, by omega⟩⟩
    have hr := cyc.inc_right ⟨0, by omega⟩
    have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    convert hr using 2; exact Fin.ext hmod.symm
  have hc12 : c₁ ≠ c₂ := by
    rintro rfl
    have h0 := (hcol ⟨0, by omega⟩).elim id id
    have h1 := (hcol ⟨1, by omega⟩).elim id id
    exact hprop _ _ h01_ne h01_nd c₁ h0 h1
  -- Pick `a` = color of `es 0`, `b` = the other color
  have hpick : ∃ a b : Fin N, a ≠ b ∧ ({a, b} : Finset (Fin N)) = {c₁, c₂} ∧
      Φ (cyc.es ⟨0, by omega⟩) = some a := by
    rcases hcol ⟨0, by omega⟩ with h0 | h0
    · exact ⟨c₁, c₂, hc12, rfl, h0⟩
    · exact ⟨c₂, c₁, hc12.symm, Finset.pair_comm c₂ c₁, h0⟩
  rcases hpick with ⟨a, b, hab, hpair, h0⟩
  have hcol_ab : ∀ i : Fin k, Φ (cyc.es i) = some a ∨ Φ (cyc.es i) = some b := by
    intro i
    rcases hcol i with h | h
    · have hm : c₁ ∈ ({a, b} : Finset (Fin N)) := hpair ▸ Finset.mem_insert_self c₁ {c₂}
      rcases Finset.mem_insert.1 hm with rfl | hm'
      · exact Or.inl h
      · rw [Finset.mem_singleton.1 hm'] at h; exact Or.inr h
    · have hm : c₂ ∈ ({a, b} : Finset (Fin N)) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
      rcases Finset.mem_insert.1 hm with rfl | hm'
      · exact Or.inl h
      · rw [Finset.mem_singleton.1 hm'] at h; exact Or.inr h
  have halt : ∀ t (ht : t < k), Φ (cyc.es ⟨t, ht⟩) = some (if Even t then a else b) := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have ht' : t < k := by omega
      have hprev := ih ht'
      have hne_e : cyc.es ⟨t, ht'⟩ ≠ cyc.es ⟨t + 1, ht⟩ :=
        fun h => by have := cyc.es_inj h; simp at this
      have hnd : ¬ Disjoint (H.verts (cyc.es ⟨t, ht'⟩)) (H.verts (cyc.es ⟨t + 1, ht⟩)) := by
        rw [Finset.not_disjoint_iff]
        refine ⟨cyc.vs ⟨t + 1, ht⟩, ?_, cyc.inc_left ⟨t + 1, ht⟩⟩
        have hr := cyc.inc_right ⟨t, ht'⟩
        have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt ht
        convert hr using 2; exact Fin.ext hmod.symm
      by_cases hev : Even t
      · have hnot : ¬ Even (t + 1) := by
          rcases hev with ⟨q, hq⟩; intro ⟨q', hq'⟩; omega
        simp only [hev, ↓reduceIte] at hprev
        simp only [hnot, ↓reduceIte]
        rcases hcol_ab ⟨t + 1, ht⟩ with ha | hb
        · exact (hprop _ _ hne_e hnd a hprev ha).elim
        · exact hb
      · have hev1 : Even (t + 1) := by
          rw [Nat.not_even_iff_odd] at hev
          rcases hev with ⟨q, hq⟩
          exact ⟨q + 1, by omega⟩
        simp only [hev, ↓reduceIte] at hprev
        simp only [hev1, ↓reduceIte]
        rcases hcol_ab ⟨t + 1, ht⟩ with ha | hb
        · exact ha
        · exact (hprop _ _ hne_e hnd b hprev hb).elim
  have hlast_ne : cyc.es ⟨k - 1, by omega⟩ ≠ cyc.es ⟨0, by omega⟩ :=
    fun h => by have := cyc.es_inj h; simp at this; omega
  have hlast_nd : ¬ Disjoint (H.verts (cyc.es ⟨k - 1, by omega⟩)) (H.verts (cyc.es ⟨0, by omega⟩)) := by
    rw [Finset.not_disjoint_iff]
    refine ⟨cyc.vs ⟨0, by omega⟩, ?_, cyc.inc_left ⟨0, by omega⟩⟩
    have hr := cyc.inc_right ⟨k - 1, by omega⟩
    have hmod : (k - 1 + 1) % k = 0 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
    convert hr using 2; exact Fin.ext hmod.symm
  have heven_k : Even k := by
    by_contra hodd
    have hev_prev : Even (k - 1) := by
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨q, hq⟩
      exact ⟨q, by omega⟩
    have hlast := halt (k - 1) (by omega)
    simp only [hev_prev, ↓reduceIte] at hlast
    exact hprop _ _ hlast_ne hlast_nd a hlast h0
  exact ⟨heven_k, a, b, hab, hpair, fun i => halt i.1 i.2⟩

/-- Any conflict-free matching of `hyperColorHost H L' g` induces a proper partial hypergraph
coloring with NO bichromatic Berge cycle of length in `[4, g - 2]`. -/
lemma hyperColoringOf_no_short_cycle {M : Finset (HyperAssign L')} {g : ℕ}
    (hcf : (hyperColorHost H L' g).IsConflictFree M)
    {k : ℕ} (hk4 : 4 ≤ k) (hkg : k ≤ g - 2) (cyc : BergeCycle H k) (c₁ c₂ : Fin N) :
    ∃ i : Fin k, hyperColoringOf L' M (cyc.es i) ≠ some c₁ ∧
      hyperColoringOf L' M (cyc.es i) ≠ some c₂ := by
  by_contra hall
  push Not at hall
  have hcol : ∀ i : Fin k,
      hyperColoringOf L' M (cyc.es i) = some c₁ ∨ hyperColoringOf L' M (cyc.es i) = some c₂ := by
    intro i
    by_cases h1 : hyperColoringOf L' M (cyc.es i) = some c₁
    · exact Or.inl h1
    · exact Or.inr (hall i h1)
  have hprop := hyperColoringOf_proper H L' hcf.1
  rcases bergeCycle_bichromatic_even_alt H hprop cyc hcol with ⟨heven, a, b, hab, _, halt⟩
  have hmem : ∀ i : Fin k,
      ∃ h : (if Even i.1 then a else b) ∈ L' (cyc.es i),
        ⟨(cyc.es i, if Even i.1 then a else b), h⟩ ∈ M :=
    fun i => (hyperColoringOf_eq_some_iff H L' hcf.1).1 (halt i)
  let f : Fin k → HyperAssign L' := fun i =>
    ⟨(cyc.es i, if Even i.1 then a else b), (hmem i).1⟩
  have hfinj : Function.Injective f := fun i j hij =>
    cyc.es_inj (congrArg (fun z => z.1.1) hij)
  let C : Finset (HyperAssign L') := Finset.univ.image f
  have hCsub : C ⊆ M := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact (hmem i).2
  have hCcard : C.card = k := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hCwit : ∃ (cyc' : BergeCycle H C.card) (a' b' : Fin N), a' ≠ b' ∧
      ∀ i : Fin C.card, ∃ h : (if Even i.1 then a' else b') ∈ L' (cyc'.es i),
        ⟨(cyc'.es i, if Even i.1 then a' else b'), h⟩ ∈ C := by
    rw [hCcard]
    exact ⟨cyc, a, b, hab, fun i => ⟨(hmem i).1, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩⟩
  have hCraw : C ∈ hyperRawConflicts H L' g := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hCcard ▸ hk4, hCcard ▸ hkg, hCcard ▸ heven, hCwit⟩
    intro x hx y hy hne
    exact hcf.1 x (hCsub hx) y (hCsub hy) hne
  -- Extract an inclusion-minimal element `C' ∈ hyperRawConflicts` contained in `C`
  have hex_min : ∃ C' ∈ hyperConflicts H L' g, C' ⊆ C := by
    have hne : (hyperRawConflicts H L' g |>.filter (fun C' => C' ⊆ C)).Nonempty :=
      ⟨C, Finset.mem_filter.2 ⟨hCraw, Finset.Subset.rfl⟩⟩
    obtain ⟨C', hC'mem, hmin⟩ := Finset.exists_min_image
      ((hyperRawConflicts H L' g).filter (fun C' => C' ⊆ C)) Finset.card hne
    rcases Finset.mem_filter.1 hC'mem with ⟨hC'raw, hC'sub⟩
    refine ⟨C', Finset.mem_filter.2 ⟨hC'raw, fun C'' hC''raw hsub'' => ?_⟩, hC'sub⟩
    have hcard_le : C'.card ≤ C''.card :=
      hmin C'' (Finset.mem_filter.2 ⟨hC''raw, hsub''.trans hC'sub⟩)
    exact Finset.eq_of_subset_of_card_le hsub'' hcard_le
  rcases hex_min with ⟨C', hC'conf, hC'sub⟩
  exact hcf.2 C' hC'conf (hC'sub.trans hCsub)

/-- Every assignment in `hyperColorHost` has `r + 1` resources. -/
lemma hyperAssignRes_card (x : HyperAssign L') :
    (hyperAssignRes H L' x).card = r + 1 := by
  unfold hyperAssignRes
  rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective _ (fun a b h => by injection h with h'; exact (Prod.mk.inj h').1)]
    rw [H.unif x.1.1]
  · simp

/-- Target job degree in `hyperColorHost` equals `(L' e).card`. -/
lemma hyperColorHost_target_deg (g : ℕ) (e : Fin m) :
    (hyperColorHost H L' g).resDeg (Sum.inl e) = (L' e).card := by
  unfold MatchingHostSpec.resDeg MatchingHostSpec.assignsAt hyperColorHost hyperAssignRes
  have hbij : (Finset.univ.filter fun x : HyperAssign L' =>
      (Sum.inl e : HyperRes n m N) ∈
        insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun v => Sum.inr (v, x.1.2)))).card =
      (Finset.univ : Finset { c : Fin N // c ∈ L' e }).card := by
    refine Finset.card_bij (fun x hx => ⟨x.1.2, ?_⟩) ?_ ?_ ?_
    · have hmem := (Finset.mem_filter.1 hx).2
      simp only [Finset.mem_insert, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false] at hmem
      exact hmem ▸ x.2
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hm1 := (Finset.mem_filter.1 hx₁).2
      have hm2 := (Finset.mem_filter.1 hx₂).2
      simp only [Finset.mem_insert, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false] at hm1 hm2
      have hc : x₁.1.2 = x₂.1.2 := congrArg Subtype.val hEq
      exact Subtype.ext (Prod.ext (hm1.symm.trans hm2) hc)
    · intro c _
      refine ⟨⟨(e, c.1), c.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      exact Subtype.ext rfl
  rw [hbij, Finset.card_univ, Fintype.card_coe]

/-- Non-target resource degree in `hyperColorHost` is at most `D`. -/
lemma hyperColorHost_other_deg {D : ℕ} (hdeg : H.MaxDegLe D) (g : ℕ) (v : Fin n) (c : Fin N) :
    (hyperColorHost H L' g).resDeg (Sum.inr (v, c)) ≤ D := by
  unfold MatchingHostSpec.resDeg MatchingHostSpec.assignsAt hyperColorHost hyperAssignRes
  have hinj : Set.InjOn (fun x : HyperAssign L' => x.1.1)
      ↑(Finset.univ.filter fun x : HyperAssign L' =>
        (Sum.inr (v, c) : HyperRes n m N) ∈
          insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2)))) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hm1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx₁)).2
    have hm2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx₂)).2
    simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
      false_or] at hm1 hm2
    rcases hm1 with ⟨_, _, _, hc1⟩
    rcases hm2 with ⟨_, _, _, hc2⟩
    exact Subtype.ext (Prod.ext heq (hc1.trans hc2.symm))
  have hmaps : Set.MapsTo (fun x : HyperAssign L' => x.1.1)
      ↑(Finset.univ.filter fun x : HyperAssign L' =>
        (Sum.inr (v, c) : HyperRes n m N) ∈
          insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))))
      ↑(edgesAt H v) := by
    intro x hx
    have hm := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
      false_or] at hm
    rcases hm with ⟨w, hw, hwv, _⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwv ▸ hw⟩)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (hdeg v)

/-- Pair codegree in `hyperColorHost` is at most `m₀` (assuming `1 ≤ m₀`). -/
lemma hyperColorHost_codeg_le {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hcod : H.MaxCodegLe m₀) (g : ℕ)
    (u v : HyperRes n m N) (huv : u ≠ v) :
    (hyperColorHost H L' g).codeg u v ≤ m₀ := by
  unfold MatchingHostSpec.codeg hyperColorHost hyperAssignRes
  cases u with
  | inl e₁ =>
    cases v with
    | inl e₂ =>
      have hene : e₁ ≠ e₂ := fun h => huv (congrArg Sum.inl h)
      have hempty : (Finset.univ.filter fun x : HyperAssign L' =>
          (Sum.inl e₁ : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))) ∧
          (Sum.inl e₂ : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2)))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases (Finset.mem_filter.1 hx).2 with ⟨h1, h2⟩
        simp only [Finset.mem_insert, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
          exists_false, or_false] at h1 h2
        exact hene (h1.trans h2.symm)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    | inr vc =>
      rcases vc with ⟨v₀, c₀⟩
      have hle1 : (Finset.univ.filter fun x : HyperAssign L' =>
          (Sum.inl e₁ : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))) ∧
          (Sum.inr (v₀, c₀) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2)))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        rcases (Finset.mem_filter.1 hx₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.1 hx₂).2 with ⟨h2a, h2b⟩
        simp only [Finset.mem_insert, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
          exists_false, or_false, Sum.inr.injEq, Prod.mk.injEq, false_or] at h1a h1b h2a h2b
        rcases h1b with ⟨_, _, _, hc1⟩
        rcases h2b with ⟨_, _, _, hc2⟩
        exact Subtype.ext (Prod.ext (h1a.symm.trans h2a) (hc1.trans hc2.symm))
      exact hle1.trans hm₀
  | inr vc =>
    cases v with
    | inl e₂ =>
      rcases vc with ⟨v₀, c₀⟩
      have hle1 : (Finset.univ.filter fun x : HyperAssign L' =>
          (Sum.inr (v₀, c₀) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))) ∧
          (Sum.inl e₂ : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2)))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        rcases (Finset.mem_filter.1 hx₁).2 with ⟨h1b, h1a⟩
        rcases (Finset.mem_filter.1 hx₂).2 with ⟨h2b, h2a⟩
        simp only [Finset.mem_insert, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
          exists_false, or_false, Sum.inr.injEq, Prod.mk.injEq, false_or] at h1a h1b h2a h2b
        rcases h1b with ⟨_, _, _, hc1⟩
        rcases h2b with ⟨_, _, _, hc2⟩
        exact Subtype.ext (Prod.ext (h1a.symm.trans h2a) (hc1.trans hc2.symm))
      exact hle1.trans hm₀
    | inr wd =>
      rcases vc with ⟨v₁, c₁⟩
      rcases wd with ⟨v₂, c₂⟩
      by_cases hc : c₁ = c₂
      · subst hc
        have hvne : v₁ ≠ v₂ := fun h => huv (by rw [h])
        have hinj : Set.InjOn (fun x : HyperAssign L' => x.1.1)
            ↑(Finset.univ.filter fun x : HyperAssign L' =>
              (Sum.inr (v₁, c₁) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))) ∧
              (Sum.inr (v₂, c₁) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2)))) := by
          intro x₁ hx₁ x₂ hx₂ heq
          rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hx₁)).2 with ⟨h1a, _⟩
          rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hx₂)).2 with ⟨h2a, _⟩
          simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            false_or] at h1a h2a
          rcases h1a with ⟨_, _, _, hc1⟩
          rcases h2a with ⟨_, _, _, hc2⟩
          exact Subtype.ext (Prod.ext heq (hc1.trans hc2.symm))
        have hmaps : Set.MapsTo (fun x : HyperAssign L' => x.1.1)
            ↑(Finset.univ.filter fun x : HyperAssign L' =>
              (Sum.inr (v₁, c₁) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))) ∧
              (Sum.inr (v₂, c₁) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))))
            ↑(edgesThrough H v₁ v₂) := by
          intro x hx
          rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2 with ⟨h1a, h1b⟩
          simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            false_or] at h1a h1b
          rcases h1a with ⟨w₁, hw₁, rfl, _⟩
          rcases h1b with ⟨w₂, hw₂, rfl, _⟩
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw₁, hw₂⟩)
        exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (hcod v₁ v₂ hvne)
      · have hempty : (Finset.univ.filter fun x : HyperAssign L' =>
            (Sum.inr (v₁, c₁) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2))) ∧
            (Sum.inr (v₂, c₂) : HyperRes n m N) ∈ insert (Sum.inl x.1.1) ((H.verts x.1.1).image (fun w => Sum.inr (w, x.1.2)))) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases (Finset.mem_filter.1 hx).2 with ⟨h1a, h1b⟩
          simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            false_or] at h1a h1b
          rcases h1a with ⟨_, _, _, hc1⟩
          rcases h1b with ⟨_, _, _, hc2⟩
          exact hc (hc1.symm.trans hc2)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _

/-- Rotate a `BergeCycle H k` so that index `s : Fin k` becomes index `0`. -/
def bergeCycleRotate {k : ℕ} (cyc : BergeCycle H k) (s : Fin k) : BergeCycle H k where
  hk := cyc.hk
  vs i := cyc.vs ⟨(s.1 + i.1) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
  es i := cyc.es ⟨(s.1 + i.1) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
  vs_inj := fun i j hij => by
    have hmod := congrArg Fin.val (cyc.vs_inj hij)
    dsimp only at hmod
    have hk : 0 < k := by have := cyc.hk; omega
    have hi := i.2; have hj := j.2; have hs := s.2
    have h1 : (s.1 + i.1) % k = (s.1 + j.1) % k := hmod
    apply Fin.ext
    have hsub : (s.1 + i.1) % k = if s.1 + i.1 < k then s.1 + i.1 else s.1 + i.1 - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (s.1 + j.1) % k = if s.1 + j.1 < k then s.1 + j.1 else s.1 + j.1 - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub, hsub2] at h1
    split_ifs at h1 <;> omega
  es_inj := fun i j hij => by
    have hmod := congrArg Fin.val (cyc.es_inj hij)
    dsimp only at hmod
    have hi := i.2; have hj := j.2; have hs := s.2
    have h1 : (s.1 + i.1) % k = (s.1 + j.1) % k := hmod
    apply Fin.ext
    have hsub : (s.1 + i.1) % k = if s.1 + i.1 < k then s.1 + i.1 else s.1 + i.1 - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (s.1 + j.1) % k = if s.1 + j.1 < k then s.1 + j.1 else s.1 + j.1 - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub, hsub2] at h1
    split_ifs at h1 <;> omega
  inc_left i := cyc.inc_left ⟨(s.1 + i.1) % k, Nat.mod_lt _ (by have := cyc.hk; omega)⟩
  inc_right i := by
    have hk : 0 < k := by have := cyc.hk; omega
    have h := cyc.inc_right ⟨(s.1 + i.1) % k, Nat.mod_lt _ hk⟩
    have hmod : ((s.1 + i.1) % k + 1) % k = (s.1 + (i.1 + 1) % k) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod s.1, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc]
    convert h using 2
    exact Fin.ext hmod.symm

lemma bergeCycleRotate_col {k : ℕ} (cyc : BergeCycle H k) (heven : Even k) (s : Fin k)
    {C : Finset (HyperAssign L')} {c₁ c₂ : Fin N}
    (hcycC : ∀ i : Fin k, ∃ h : (if Even i.1 then c₁ else c₂) ∈ L' (cyc.es i),
      ⟨(cyc.es i, if Even i.1 then c₁ else c₂), h⟩ ∈ C) :
    let a' : Fin N := if Even s.1 then c₁ else c₂
    let b' : Fin N := if Even s.1 then c₂ else c₁
    ∀ i : Fin k, ∃ h : (if Even i.1 then a' else b') ∈ L' ((bergeCycleRotate H cyc s).es i),
      ⟨((bergeCycleRotate H cyc s).es i, if Even i.1 then a' else b'), h⟩ ∈ C := by
  intro a' b' i
  have hk0 : 0 < k := by have := cyc.hk; omega
  let idx : Fin k := ⟨(s.1 + i.1) % k, Nat.mod_lt _ hk0⟩
  have hmod_ev : Even ((s.1 + i.1) % k) ↔ Even (s.1 + i.1) := by
    rcases heven with ⟨q, hq⟩
    have hdiv := Nat.div_add_mod (s.1 + i.1) k
    have hmul : k * ((s.1 + i.1) / k) = 2 * (q * ((s.1 + i.1) / k)) := by
      calc k * ((s.1 + i.1) / k) = (q + q) * ((s.1 + i.1) / k) := by
              exact congrArg (· * ((s.1 + i.1) / k)) hq
        _ = 2 * (q * ((s.1 + i.1) / k)) := by ring
    constructor
    · rintro ⟨t, ht⟩; exact ⟨q * ((s.1 + i.1) / k) + t, by omega⟩
    · rintro ⟨t, ht⟩; exact ⟨t - q * ((s.1 + i.1) / k), by omega⟩
  have hpar : Even idx.1 ↔ (Even s.1 ↔ Even i.1) := hmod_ev.trans Nat.even_add
  have hcol_eq : (if Even i.1 then a' else b') = (if Even idx.1 then c₁ else c₂) := by
    dsimp [a', b']
    by_cases hs : Even s.1 <;> by_cases hi : Even i.1
    · have hidx : Even idx.1 := hpar.2 (by tauto); simp [hs, hi, hidx]
    · have hidx : ¬ Even idx.1 := fun h => hi ((hpar.1 h).1 hs); simp [hs, hi, hidx]
    · have hidx : ¬ Even idx.1 := fun h => hs ((hpar.1 h).2 hi); simp [hs, hi, hidx]
    · have hidx : Even idx.1 := hpar.2 (by tauto); simp [hs, hi, hidx]
  have hres := hcycC idx
  change ∃ h : (if Even i.1 then a' else b') ∈ L' (cyc.es idx),
    ⟨(cyc.es idx, if Even i.1 then a' else b'), h⟩ ∈ C
  rw [hcol_eq]
  exact hres

/-- `(C2)` one-pin bound for `hyperColorHost`:
`pinDeg j {x} ≤ r * (r - 1) * m₀ * Q * ((r - 1) * D)^(j - 2)`. -/
lemma hyperColorHost_one_pin_le {D Q m₀ : ℕ} (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    (hQ : ∀ e : Fin m, (L' e).card ≤ Q) {g j : ℕ} (hj2 : 2 ≤ j) (x : HyperAssign L') :
    ((hyperColorHost H L' g).pinDeg j {x} : ℝ) ≤
      (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * (Q : ℝ) *
        (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2) := by
  by_cases hj4 : 4 ≤ j
  · let fam : Family (Finset (HyperAssign L')) :=
      Family.branch (H.verts x.1.1) fun v₀ =>
      Family.branch ((H.verts x.1.1).erase v₀) fun v₁ =>
      Family.branch (gapSeqFam H (j - 1) v₁ v₀).nodes fun idx =>
        let rest := (gapSeqFam H (j - 1) v₁ v₀).value idx
        match rest with
        | [] => Family.empty
        | e₁ :: _ =>
            Family.branch (L' e₁) fun c₂ =>
              Family.one (insert x (hyperAltListSet L' rest c₂ x.1.2))
    let S := (((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => {x} ⊆ C))
    have hcov : ∀ C ∈ S, fam.Has C := by
      intro C hC
      rcases Finset.mem_filter.1 hC with ⟨hCj, hxsub⟩
      rcases Finset.mem_filter.1 hCj with ⟨hCconf, hCcard⟩
      have hCraw := (Finset.mem_filter.1 hCconf).1
      have hxC : x ∈ C := hxsub (Finset.mem_singleton_self x)
      rcases (Finset.mem_filter.1 hCraw).2 with ⟨hmatch, _, _, hevenC, cyc, c₁, c₂, hc12, hcycC⟩
      -- Every element of `C` equals one of the `C.card` assignments of `cyc`
      let f : Fin C.card → HyperAssign L' := fun i =>
        ⟨(cyc.es i, if Even i.1 then c₁ else c₂), (hcycC i).1⟩
      have hfinj : Function.Injective f := fun a b hab =>
        cyc.es_inj (congrArg (fun z => z.1.1) hab)
      have hCeq : C = Finset.univ.image f := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩
          exact (hcycC i).2
        · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      rcases Finset.mem_image.1 (hCeq ▸ hxC) with ⟨s, _, hfs⟩
      -- Rotate `cyc` so `s` becomes `0`
      let cyc' := bergeCycleRotate H cyc s
      let a' : Fin N := x.1.2
      let b' : Fin N := if Even s.1 then c₂ else c₁
      have hxcol : a' = (if Even s.1 then c₁ else c₂) := by
        dsimp [a']; rw [← hfs]
      have hcyc'_col : ∀ i : Fin C.card,
          ∃ h : (if Even i.1 then a' else b') ∈ L' (cyc'.es i),
            ⟨(cyc'.es i, if Even i.1 then a' else b'), h⟩ ∈ C := by
        intro i
        have h := bergeCycleRotate_col H L' cyc hevenC s hcycC i
        simpa only [hxcol, cyc', b'] using h
      have h0e : cyc'.es ⟨0, by omega⟩ = x.1.1 := by
        have : cyc.es s = x.1.1 := congrArg (fun z => z.1.1) hfs
        simpa [cyc', bergeCycleRotate, Nat.mod_eq_of_lt s.2] using this
      let v₀ := cyc'.vs ⟨0, by omega⟩
      let v₁ := cyc'.vs ⟨1, by omega⟩
      have hv₀ : v₀ ∈ H.verts x.1.1 := h0e ▸ cyc'.inc_left ⟨0, by omega⟩
      have hv₁ : v₁ ∈ H.verts x.1.1 := by
        have hr := cyc'.inc_right ⟨0, by omega⟩
        have hmod : (0 + 1) % C.card = 1 := Nat.mod_eq_of_lt (by omega)
        have hr' : cyc'.vs ⟨1, by omega⟩ ∈ H.verts (cyc'.es ⟨0, by omega⟩) := by
          convert hr using 2; exact Fin.ext hmod.symm
        exact h0e ▸ hr'
      have hv01 : v₁ ≠ v₀ := fun h => by
        have := cyc'.vs_inj h; simp at this
      -- Build the `(j - 1)`-edge gap chain from `v₁` to `v₀`
      let vs_gap : Fin ((j - 1) + 1) → Fin n := fun t =>
        if ht : t.1 < j - 1 then cyc'.vs ⟨t.1 + 1, by omega⟩ else v₀
      let es_gap : Fin (j - 1) → Fin m := fun t => cyc'.es ⟨t.1 + 1, by omega⟩
      have hgap_has : (gapSeqFam H (j - 1) v₁ v₀).Has (List.ofFn es_gap) := by
        have h := gapSeqFam_has_of_chain H (by omega : 1 ≤ j - 1) vs_gap es_gap
          (fun t => by
            dsimp [vs_gap]
            split_ifs with h1 h2
            · intro heq; have := cyc'.vs_inj heq; simp at this
            · intro heq; have := cyc'.vs_inj heq; simp at this
            · omega
            · omega)
          (fun t => by
            dsimp [vs_gap, es_gap]
            simp only [t.2, ↓reduceDIte]
            exact cyc'.inc_left ⟨t.1 + 1, by omega⟩)
          (fun t => by
            dsimp [vs_gap, es_gap]
            have hr := cyc'.inc_right ⟨t.1 + 1, by omega⟩
            split_ifs with hlt
            · have hmod : (t.1 + 1 + 1) % C.card = t.1 + 1 + 1 := Nat.mod_eq_of_lt (by omega)
              convert hr using 2; exact Fin.ext hmod.symm
            · have hmod : (t.1 + 1 + 1) % C.card = 0 := by
                have hEq : t.1 + 1 + 1 = C.card := by omega
                rw [hEq, Nat.mod_self]
              convert hr using 2; exact Fin.ext hmod.symm)
        have hvs0 : vs_gap 0 = v₁ := by
          have h0lt : (0 : ℕ) < j - 1 := by omega
          dsimp [vs_gap, v₁]; simp only [h0lt, ↓reduceDIte]
        have hvsl : vs_gap ⟨j - 1, Nat.lt_succ_self _⟩ = v₀ := by
          have hnot : ¬ (j - 1) < j - 1 := lt_irrefl _
          dsimp [vs_gap]; simp only [hnot, ↓reduceDIte]
        rwa [hvs0, hvsl] at h
      rcases hgap_has with ⟨idx, hidx, hval⟩
      have hcons : ∃ tl, List.ofFn es_gap = es_gap ⟨0, by omega⟩ :: tl := by
        have hne : List.ofFn es_gap ≠ [] := by
          intro h0; have := congrArg List.length h0; simp at this; omega
        rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hEq⟩
        have hhd : hd = es_gap ⟨0, by omega⟩ := by
          have h0 := congrArg (fun l => l[0]?) hEq
          simp [show 0 < j - 1 by omega] at h0
          exact h0.symm
        exact ⟨tl, hhd ▸ hEq⟩
      rcases hcons with ⟨tl_gap, hcons⟩
      -- Show `insert x (hyperAltListSet L' (List.ofFn es_gap) b' a') = C`
      have hmem_alt : ∀ t : Fin (j - 1),
          ∃ h : (if Even t.1 then b' else a') ∈ L' (es_gap t),
            ⟨(es_gap t, if Even t.1 then b' else a'), h⟩ ∈
              hyperAltListSet L' (List.ofFn es_gap) b' a' ∧
            ⟨(es_gap t, if Even t.1 then b' else a'), h⟩ ∈ C := by
        intro t
        have hct := hcyc'_col ⟨t.1 + 1, by omega⟩
        have hpar : Even (t.1 + 1) ↔ ¬ Even t.1 := Nat.even_add_one
        have hcol_eq : (if Even t.1 then b' else a') =
            (if Even (t.1 + 1) then a' else b') := by
          by_cases ht : Even t.1
          · have hnt : ¬ Even (t.1 + 1) := fun h => (hpar.1 h) ht
            simp [ht, hnt]
          · have hnt : Even (t.1 + 1) := hpar.2 ht
            simp [ht, hnt]
        have hct' : ∃ h : (if Even t.1 then b' else a') ∈ L' (es_gap t),
            ⟨(es_gap t, if Even t.1 then b' else a'), h⟩ ∈ C := by
          rw [hcol_eq]; exact hct
        rcases hct' with ⟨hL, hCmem⟩
        exact ⟨hL, mem_hyperAltListSet_ofFn L' es_gap b' a' t hL, hCmem⟩
      have hC_eq_ins : insert x (hyperAltListSet L' (List.ofFn es_gap) b' a') = C := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy'
          · exact hxC
          · exact hyperAltListSet_ofFn_subset L' es_gap b' a'
              (fun t => ⟨(hmem_alt t).1, (hmem_alt t).2.2⟩) hy'
        · let gfun : Fin j → HyperAssign L' := fun i =>
            if hi : i.1 = 0 then x
            else ⟨(es_gap ⟨i.1 - 1, by omega⟩,
              if Even (i.1 - 1) then b' else a'), (hmem_alt ⟨i.1 - 1, by omega⟩).1⟩
          have hginj : Function.Injective gfun := by
            intro i₁ i₂ hEq
            dsimp [gfun] at hEq
            by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0 <;>
              simp only [h1, h2] at hEq
            · exact Fin.ext (h1.trans h2.symm)
            · exfalso
              have he : x.1.1 = es_gap ⟨i₂.1 - 1, by omega⟩ := congrArg (fun z => z.1.1) hEq
              have he' : cyc'.es ⟨0, by omega⟩ = cyc'.es ⟨i₂.1 - 1 + 1, by omega⟩ := h0e.trans he
              have hval' := congrArg Fin.val (cyc'.es_inj he')
              dsimp only at hval'; omega
            · exfalso
              have he : es_gap ⟨i₁.1 - 1, by omega⟩ = x.1.1 := congrArg (fun z => z.1.1) hEq
              have he' : cyc'.es ⟨i₁.1 - 1 + 1, by omega⟩ = cyc'.es ⟨0, by omega⟩ := he.trans h0e.symm
              have hval' := congrArg Fin.val (cyc'.es_inj he')
              dsimp only at hval'; omega
            · have he : es_gap ⟨i₁.1 - 1, by omega⟩ = es_gap ⟨i₂.1 - 1, by omega⟩ :=
                congrArg (fun z => z.1.1) hEq
              have hval' := congrArg Fin.val (cyc'.es_inj he)
              dsimp only at hval'
              exact Fin.ext (by omega)
          have hgsub : Finset.univ.image gfun ⊆ insert x (hyperAltListSet L' (List.ofFn es_gap) b' a') := by
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩
            dsimp [gfun]
            by_cases h0 : i.1 = 0 <;> simp only [h0]
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hmem_alt ⟨i.1 - 1, by omega⟩).2.1
          calc C.card = j := hCcard
            _ = (Finset.univ.image gfun).card := by
                rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
            _ ≤ (insert x (hyperAltListSet L' (List.ofFn es_gap) b' a')).card :=
                Finset.card_le_card hgsub
      -- Now assemble `fam.Has C`!
      dsimp [fam]
      refine Family.has_branch _ _ hv₀ ?_
      refine Family.has_branch _ _ (Finset.mem_erase.2 ⟨hv01, hv₁⟩) ?_
      refine Family.has_branch _ _ hidx ?_
      rw [hval, hcons]
      have hb'mem : b' ∈ L' (es_gap ⟨0, by omega⟩) := by
        simpa using (hmem_alt ⟨0, by omega⟩).1
      refine Family.has_branch _ _ hb'mem ?_
      rw [← hcons, hC_eq_ins]
      exact Family.has_one C
    -- Now bound `S.card ≤ fam.eval 1`!
    have hcard_le : (S.card : ℝ) ≤ fam.eval (fun _ => (1 : ℝ)) := by
      have hsub : S ⊆ fam.nodes.image fam.value := by
        intro C hC
        rcases hcov C hC with ⟨i, hi, rfl⟩
        exact Finset.mem_image.2 ⟨i, hi, rfl⟩
      calc (S.card : ℝ)
          ≤ ((fam.nodes.image fam.value).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (fam.nodes.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = fam.eval (fun _ => (1 : ℝ)) := by simp [Family.eval]
    refine hcard_le.trans ?_
    dsimp [fam]
    simp only [Family.eval_branch]
    have hinner : ∀ (v₀ : Fin n) (v₁ : Fin n) (idx : (gapSeqFam H (j - 1) v₁ v₀).Index),
        (match (gapSeqFam H (j - 1) v₁ v₀).value idx with
        | [] => Family.empty
        | e₁ :: _ => Family.branch (L' e₁) fun c₂ =>
            Family.one (insert x (hyperAltListSet L' ((gapSeqFam H (j - 1) v₁ v₀).value idx) c₂ x.1.2))).eval
          (fun _ => (1 : ℝ)) ≤ (Q : ℝ) := by
      intro v₀ v₁ idx
      cases hval : (gapSeqFam H (j - 1) v₁ v₀).value idx with
      | nil => simp
      | cons e₁ rest =>
        simp only [Family.eval_branch, Family.eval_one, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hQ e₁
    calc ∑ v₀ ∈ H.verts x.1.1, ∑ v₁ ∈ (H.verts x.1.1).erase v₀,
          ∑ idx ∈ (gapSeqFam H (j - 1) v₁ v₀).nodes, _
        ≤ ∑ v₀ ∈ H.verts x.1.1, ∑ v₁ ∈ (H.verts x.1.1).erase v₀,
            ∑ _idx ∈ (gapSeqFam H (j - 1) v₁ v₀).nodes, (Q : ℝ) :=
          Finset.sum_le_sum fun v₀ _ => Finset.sum_le_sum fun v₁ _ =>
            Finset.sum_le_sum fun idx _ => hinner v₀ v₁ idx
      _ = ∑ v₀ ∈ H.verts x.1.1, ∑ v₁ ∈ (H.verts x.1.1).erase v₀,
            (Q : ℝ) * (gapSeqFam H (j - 1) v₁ v₀).eval (fun _ => (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun v₁ _ => ?_
          simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      _ ≤ ∑ v₀ ∈ H.verts x.1.1, ∑ _v₁ ∈ (H.verts x.1.1).erase v₀,
            (Q : ℝ) * ((m₀ : ℝ) * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2)) := by
          refine Finset.sum_le_sum fun v₀ _ => Finset.sum_le_sum fun v₁ _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
          simpa [show j - 1 - 1 = j - 2 by omega] using
            gapSeqFam_eval_one_le H hdeg hcod (by omega : 1 ≤ j - 1) v₁ v₀
      _ = (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * (Q : ℝ) *
            (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_congr rfl (fun v₀ hv₀ => by rw [card_verts_erase H hv₀])]
          rw [Finset.sum_const, H.unif x.1.1, nsmul_eq_mul]
          ring
  · -- `j < 4`: no conflicts of size `j`, so `pinDeg j {x} = 0`
    have hempty : ((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => {x} ⊆ C) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      rcases Finset.mem_filter.1 hC with ⟨hCj, _⟩
      rcases Finset.mem_filter.1 hCj with ⟨hCconf, hCcard⟩
      have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 hCconf).1).2.2.1
      omega
    change ((((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => {x} ⊆ C)).card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- `(C3)` multi-pin bound for `hyperColorHost`: for `2 ≤ b < j ≤ g - 2` and `P.card = b`,
`pinDeg j P ≤ K_multi(r, m₀, g) * D^(j - b - 1)`. -/
lemma hyperColorHost_multi_pin_le {D Q m₀ : ℕ} (hD : 1 ≤ D) (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀)
    (hdeg : H.MaxDegLe D) (hcod : H.MaxCodegLe m₀)
    (hQ : ∀ e : Fin m, (L' e).card ≤ Q) (hQC : (Q : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (D : ℝ))
    {g j b : ℕ} (hj : j ≤ g) (hb2 : 2 ≤ b) (hbj : b < j)
    {P : Finset (HyperAssign L')} (hP : P.card = b) :
    ((hyperColorHost H L' g).pinDeg j P : ℝ) ≤
      ((g : ℝ) ^ (2 * g) * ((r : ℝ) ^ (2 * g)) * (m₀ : ℝ) ^ g *
        (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g)) * (D : ℝ) ^ (j - b - 1) := by
  by_cases hj4 : 4 ≤ j ∧ Even j
  · rcases hj4 with ⟨hj4, heven_j⟩
    -- Build a branching family over:
    -- 1. ordered bijection `ord : Fin b → P` (`b^b` branches, using `Fintype (Fin b → {x // x ∈ P})`)
    -- 2. gap lengths `gl : Fin b → Fin j` (`j^b` branches) with `∑ gl = j - b`
    -- 3. entrance/exit junctions `junc : Fin b → Fin n × Fin n` with `u_i, v_i ∈ H.verts (ord i).edge`
    -- 4. gap fillings from `fillGapsFam`
    -- 5. optional free color `c₂` (only when all pins in `P` share the same color!)
    let specsOf (ord : Fin b → { x // x ∈ P }) (gl : Fin b → Fin j)
        (junc : Fin b → Fin n × Fin n) : List (Fin n × Fin n × ℕ) :=
      List.ofFn fun i : Fin b =>
        ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)
    let juncFinset (ord : Fin b → { x // x ∈ P }) : Finset (Fin b → Fin n × Fin n) :=
      Fintype.piFinset fun i => H.verts (ord i).1.1.1 ×ˢ H.verts (ord i).1.1.1
    let allSameCol : Bool := decide (∀ x ∈ P, ∀ y ∈ P, x.1.2 = y.1.2)
    -- Reconstruct the conflict `C` from `(ord, gl, fills, otherCol)`
    let buildC (ord : Fin b → { x // x ∈ P }) (fills : List (List (Fin m)))
        (cEven cOdd : Fin N) (startPar : Fin b → Bool) : Finset (HyperAssign L') :=
      P ∪ (Finset.univ : Finset (Fin b)).biUnion fun i =>
        let seg := fills.getD i.1 []
        if startPar i then hyperAltListSet L' seg cOdd cEven
        else hyperAltListSet L' seg cEven cOdd
    -- Actually, compute starting parity of gap `i` directly from `gl`!
    let posOf (gl : Fin b → Fin j) (i : Fin b) : ℕ :=
      ∑ t ∈ Finset.univ.filter (fun t : Fin b => t.1 < i.1), ((gl t).1 + 1)
    let buildFromFill (ord : Fin b → { x // x ∈ P }) (gl : Fin b → Fin j)
        (fills : List (List (Fin m))) (cEven cOdd : Fin N) : Finset (HyperAssign L') :=
      P ∪ (Finset.univ : Finset (Fin b)).biUnion fun i =>
        let seg := fills.getD i.1 []
        if Even (posOf gl i) then hyperAltListSet L' seg cOdd cEven
        else hyperAltListSet L' seg cEven cOdd
    let innerFam (ord : Fin b → { x // x ∈ P }) (gl : Fin b → Fin j)
        (junc : Fin b → Fin n × Fin n) (idx : (fillGapsFam H (specsOf ord gl junc)).Index) :
        Family (Finset (HyperAssign L')) :=
      let fills := (fillGapsFam H (specsOf ord gl junc)).value idx
      let c0 := (ord ⟨0, by omega⟩).1.1.2
      if allSameCol = true then
        match fills.flatten with
        | [] => Family.empty
        | e₁ :: _ =>
            Family.branch (L' e₁) fun cOdd =>
              Family.one (buildFromFill ord gl fills c0 cOdd)
      else
        match (P.image (fun z => z.1.2)).erase c0 |>.toList with
        | [] => Family.empty
        | cOdd :: _ => Family.one (buildFromFill ord gl fills c0 cOdd)
    let fam : Family (Finset (HyperAssign L')) :=
      Family.branch (Finset.univ : Finset (Fin b → { x // x ∈ P })) fun ord =>
      Family.branch ((Finset.univ : Finset (Fin b → Fin j)).filter fun gl =>
        ∑ i : Fin b, (gl i).1 = j - b ∧
        (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)) fun gl =>
      Family.branch (juncFinset ord) fun junc =>
      Family.branch (fillGapsFam H (specsOf ord gl junc)).nodes (innerFam ord gl junc)
    let S := ((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => P ⊆ C)
    -- Step 1: every `C ∈ S` is covered by `fam`
    have hcov : ∀ C ∈ S, fam.Has C := by
      intro C hC
      rcases Finset.mem_filter.1 hC with ⟨hCj, hPsub⟩
      rcases Finset.mem_filter.1 hCj with ⟨hCconf, hCcard⟩
      have hCraw := (Finset.mem_filter.1 hCconf).1
      rcases (Finset.mem_filter.1 hCraw).2 with ⟨hmatch, _, _, hevenC, cyc, c₁, c₂, hc12, hcycC⟩
      -- Map each `i : Fin C.card` to its assignment in `C`
      let f : Fin C.card → HyperAssign L' := fun i =>
        ⟨(cyc.es i, if Even i.1 then c₁ else c₂), (hcycC i).1⟩
      have hfinj : Function.Injective f := fun a b hab =>
        cyc.es_inj (congrArg (fun z => z.1.1) hab)
      have hCeq : C = Finset.univ.image f := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact (hcycC i).2
        · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      -- Pick any element of `P` to rotate `cyc` so position `0` is in `P`
      have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x₀, hx₀P⟩ := hPne
      rcases Finset.mem_image.1 (hCeq ▸ hPsub hx₀P) with ⟨s₀, _, hfs₀⟩
      let cyc' := bergeCycleRotate H cyc s₀
      let a' : Fin N := x₀.1.2
      let b' : Fin N := if Even s₀.1 then c₂ else c₁
      have hxcol : a' = (if Even s₀.1 then c₁ else c₂) := by dsimp [a']; rw [← hfs₀]
      have hab' : a' ≠ b' := by
        rw [hxcol]; dsimp [b']
        split_ifs <;> [exact hc12; exact hc12.symm]
      have hcyc'_col : ∀ i : Fin C.card,
          ∃ h : (if Even i.1 then a' else b') ∈ L' (cyc'.es i),
            ⟨(cyc'.es i, if Even i.1 then a' else b'), h⟩ ∈ C := by
        intro i
        have h := bergeCycleRotate_col H L' cyc hevenC s₀ hcycC i
        simpa only [hxcol, cyc', b'] using h
      let f' : Fin C.card → HyperAssign L' := fun i =>
        ⟨(cyc'.es i, if Even i.1 then a' else b'), (hcyc'_col i).1⟩
      have hf'inj : Function.Injective f' := fun p q hpq =>
        cyc'.es_inj (congrArg (fun z => z.1.1) hpq)
      have hCeq' : C = Finset.univ.image f' := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact (hcyc'_col i).2
        · rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin]
      have hf'0 : f' ⟨0, by omega⟩ = x₀ := by
        apply Subtype.ext
        refine Prod.ext ?_ (by simp [f', a'])
        have : cyc.es s₀ = x₀.1.1 := congrArg (fun z => z.1.1) hfs₀
        simpa [f', cyc', bergeCycleRotate, Nat.mod_eq_of_lt s₀.2] using this
      -- Collect the `b` indices in `Fin C.card` whose `f'` lands in `P`
      let pinIdxs : Finset (Fin C.card) := Finset.univ.filter (fun i => f' i ∈ P)
      have hpinCard : pinIdxs.card = b := by
        have hbij : pinIdxs.image f' = P := by
          ext y
          simp only [Finset.mem_image, pinIdxs, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hy
            rcases Finset.mem_image.1 (hCeq' ▸ hPsub hy) with ⟨i, _, rfl⟩
            exact ⟨i, hy, rfl⟩
        rw [← hP, ← hbij, Finset.card_image_of_injective _ hf'inj]
      have h0in : (⟨0, by omega⟩ : Fin C.card) ∈ pinIdxs := by
        simp [pinIdxs, hf'0, hx₀P]
      -- Order `pinIdxs` in strictly increasing order `pos : Fin b ↪o Fin C.card`
      let pos := pinIdxs.orderEmbOfFin hpinCard
      have hpos0 : (pos ⟨0, by omega⟩).1 = 0 := by
        have hle : pos ⟨0, by omega⟩ ≤ ⟨0, by omega⟩ := by
          have hmem : (⟨0, by omega⟩ : Fin C.card) ∈ Set.range pos := by
            rw [Finset.range_orderEmbOfFin]; exact h0in
          rcases hmem with ⟨k, hk⟩
          rw [← hk]
          exact pos.monotone (show (⟨0, by omega⟩ : Fin b) ≤ k from Nat.zero_le k.1)
        exact Nat.eq_zero_of_le_zero hle
      have hpos_strict : ∀ i₁ i₂ : Fin b, i₁ < i₂ → (pos i₁).1 < (pos i₂).1 :=
        fun _ _ h => pos.strictMono h
      -- Define `ord`, `gl`, `junc`
      let ord : Fin b → { x // x ∈ P } := fun i =>
        ⟨f' (pos i), (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem pinIdxs hpinCard i)).2⟩
      have hord0 : (ord ⟨0, by omega⟩).1 = x₀ := by
        have h0eq : pos ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hpos0
        simpa [ord, h0eq] using hf'0
      let nextPosNat (i : Fin b) : ℕ :=
        if hi : i.1 + 1 < b then (pos ⟨i.1 + 1, hi⟩).1 else j
      have hpos_lt_next : ∀ i : Fin b, (pos i).1 < nextPosNat i := by
        intro i
        dsimp [nextPosNat]
        split_ifs with hi
        · exact hpos_strict i ⟨i.1 + 1, hi⟩ (by simp [Fin.lt_def])
        · have := (pos i).2; omega
      let gl : Fin b → Fin j := fun i =>
        ⟨nextPosNat i - (pos i).1 - 1, by
          have := hpos_lt_next i
          dsimp [nextPosNat] at this ⊢
          split_ifs at this ⊢ with hi
          · have := (pos ⟨i.1 + 1, hi⟩).2; omega
          · omega⟩
      have hgl_sum : ∑ i : Fin b, (gl i).1 = j - b := by
        have htele : ∀ t (ht : t ≤ b),
            ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.1 < t), ((gl i).1 + 1) =
              if htb : t < b then (pos ⟨t, htb⟩).1 else j := by
          intro t
          induction t with
          | zero =>
            intro _
            have hempty : Finset.univ.filter (fun i : Fin b => i.1 < 0) = ∅ := by
              ext i; simp
            have hb_lt : (0 : ℕ) < b := by omega
            rw [hempty, Finset.sum_empty]
            simp only [hb_lt, ↓reduceDIte, hpos0]
          | succ t iht =>
            intro ht
            have hsplit : Finset.univ.filter (fun i : Fin b => i.1 < t + 1) =
                insert ⟨t, by omega⟩ (Finset.univ.filter (fun i : Fin b => i.1 < t)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]
              omega
            have hnotmem : (⟨t, by omega⟩ : Fin b) ∉
                Finset.univ.filter (fun i : Fin b => i.1 < t) := by
              simp
            have ht_lt : t < b := by omega
            rw [hsplit, Finset.sum_insert hnotmem, iht (by omega)]
            simp only [ht_lt, ↓reduceDIte]
            have hlt := hpos_lt_next ⟨t, by omega⟩
            dsimp [gl, nextPosNat] at hlt ⊢
            split_ifs at hlt ⊢ <;> omega
        have hall := htele b le_rfl
        have huniv : Finset.univ.filter (fun i : Fin b => i.1 < b) = Finset.univ := by
          ext i; simp
        have hbnlt : ¬ b < b := lt_irrefl b
        rw [huniv] at hall
        simp only [hbnlt, ↓reduceDIte] at hall
        rw [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hall
        omega
      have hposOf_eq : ∀ i : Fin b, posOf gl i = (pos i).1 := by
        intro i
        have htele : ∀ t (ht : t < b),
            ∑ s ∈ Finset.univ.filter (fun s : Fin b => s.1 < t), ((gl s).1 + 1) =
              (pos ⟨t, ht⟩).1 := by
          intro t
          induction t with
          | zero =>
            intro _
            have hempty : Finset.univ.filter (fun s : Fin b => s.1 < 0) = ∅ := by ext s; simp
            rw [hempty, Finset.sum_empty, hpos0]
          | succ t iht =>
            intro ht
            have hsplit : Finset.univ.filter (fun s : Fin b => s.1 < t + 1) =
                insert ⟨t, by omega⟩ (Finset.univ.filter (fun s : Fin b => s.1 < t)) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hsplit, Finset.sum_insert (by simp), iht (by omega)]
            have hlt := hpos_lt_next ⟨t, by omega⟩
            dsimp [gl, nextPosNat] at hlt ⊢
            simp only [ht, ↓reduceDIte] at hlt ⊢
            omega
        exact htele i.1 i.2
      have hsame_gl : allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1 := by
        intro hsame i
        have hall_eq : ∀ x ∈ P, ∀ y ∈ P, x.1.2 = y.1.2 := of_decide_eq_true hsame
        -- Every `pos k` has color `a'` = `x₀.1.2`, hence `Even (pos k).1`!
        have hpos_ev : ∀ k : Fin b, Even (pos k).1 := by
          intro k
          have hcolk : (f' (pos k)).1.2 = x₀.1.2 :=
            hall_eq _ (ord k).2 _ hx₀P
          dsimp [f'] at hcolk
          by_contra hodd
          simp only [hodd, ↓reduceIte] at hcolk
          exact hab' hcolk.symm
        have hnext_ev : Even (nextPosNat i) := by
          dsimp [nextPosNat]
          split_ifs with hi
          · exact hpos_ev ⟨i.1 + 1, hi⟩
          · exact heven_j
        have hlt := hpos_lt_next i
        rcases hpos_ev i with ⟨q₁, hq₁⟩
        rcases hnext_ev with ⟨q₂, hq₂⟩
        dsimp [gl]; omega
      let junc : Fin b → Fin n × Fin n := fun i =>
        (cyc'.vs (pos i), cyc'.vs ⟨((pos i).1 + 1) % C.card, Nat.mod_lt _ (by omega)⟩)
      have hjunc_mem : junc ∈ juncFinset ord := by
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_product.2 ⟨cyc'.inc_left (pos i), cyc'.inc_right (pos i)⟩
      have hgap_bound : ∀ (i : Fin b) (t : Fin (gl i).1), (pos i).1 + 1 + t.1 < C.card := by
        intro i t
        have ht := t.2
        have hlt := hpos_lt_next i
        dsimp [gl, nextPosNat] at ht hlt
        split_ifs at ht hlt with hi
        · have hp := (pos ⟨i.1 + 1, hi⟩).2; omega
        · omega
      -- Build the gap edge lists `fills : List (List (Fin m))`
      let segOf (i : Fin b) : List (Fin m) :=
        List.ofFn fun t : Fin (gl i).1 => cyc'.es ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩
      let fills : List (List (Fin m)) := List.ofFn segOf
      have hfills_has : (fillGapsFam H (specsOf ord gl junc)).Has fills := by
        -- Prove general membership in `fillGapsFam` for `List.ofFn`
        have hgen : ∀ (l : List (Fin b)),
            (fillGapsFam H (l.map fun i =>
              ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1))).Has
              (l.map segOf) := by
          intro l
          induction l with
          | nil => exact Family.has_one []
          | cons i tl ih =>
            simp only [List.map_cons, fillGapsFam]
            split_ifs with hg0
            · have hseg0 : segOf i = [] := by
                dsimp [segOf]; simp [hg0]
              rw [hseg0]
              refine Family.has_guard ?_ (Family.has_mapVal _ ih)
              have hlt := hpos_lt_next i
              dsimp [gl, nextPosNat] at hg0 hlt
              dsimp [junc]
              congr 1; apply Fin.ext; dsimp only
              split_ifs at hg0 hlt with hi
              · have hmod1 : (i.1 + 1) % b = i.1 + 1 := Nat.mod_eq_of_lt hi
                have hpos_eq : (pos i).1 + 1 = (pos ⟨i.1 + 1, hi⟩).1 := by omega
                have hltC : (pos i).1 + 1 < C.card := by
                  rw [hpos_eq]; exact (pos ⟨i.1 + 1, hi⟩).2
                rw [Nat.mod_eq_of_lt hltC, hpos_eq]
                exact congrArg (fun z => (pos z).1) (Fin.ext hmod1.symm)
              · have hmodb : (i.1 + 1) % b = 0 := by
                  have : i.1 + 1 = b := by omega
                  rw [this, Nat.mod_self]
                have hEqC : (pos i).1 + 1 = C.card := by omega
                rw [hEqC, Nat.mod_self]
                have hfin : (⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = ⟨0, by omega⟩ :=
                  Fin.ext hmodb
                rw [hfin]; exact hpos0.symm
            · have hg1 : 1 ≤ (gl i).1 := Nat.pos_of_ne_zero hg0
              have hlt := hpos_lt_next i
              let vs_g : Fin ((gl i).1 + 1) → Fin n := fun t =>
                cyc'.vs ⟨((pos i).1 + 1 + t.1) % C.card, Nat.mod_lt _ (by omega)⟩
              let es_g : Fin (gl i).1 → Fin m := fun t =>
                cyc'.es ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩
              have hseg_in : (gapSeqFam H (gl i).1 (junc i).2
                  (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1).Has (segOf i) := by
                have hch := gapSeqFam_has_of_chain H hg1 vs_g es_g
                  (fun t => by
                    dsimp [vs_g]
                    intro heq
                    have hval := congrArg Fin.val (cyc'.vs_inj heq)
                    dsimp only at hval
                    have hbound := hgap_bound i t
                    rw [Nat.mod_eq_of_lt hbound] at hval
                    by_cases hlast : (pos i).1 + 1 + (t.1 + 1) < C.card
                    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
                    · have hEqC : (pos i).1 + 1 + (t.1 + 1) = C.card := by omega
                      rw [hEqC, Nat.mod_self] at hval; omega)
                  (fun t => by
                    dsimp [vs_g, es_g]
                    have hbound := hgap_bound i t
                    convert cyc'.inc_left ⟨(pos i).1 + 1 + t.1, hbound⟩ using 2
                    exact Fin.ext (Nat.mod_eq_of_lt hbound))
                  (fun t => by
                    dsimp [vs_g, es_g]
                    have hbound := hgap_bound i t
                    have hinc := cyc'.inc_right ⟨(pos i).1 + 1 + t.1, hbound⟩
                    convert hinc using 2)
                have hv0 : vs_g 0 = (junc i).2 := by
                  dsimp [vs_g, junc]
                have hvl : vs_g ⟨(gl i).1, Nat.lt_succ_self _⟩ =
                    (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1 := by
                  dsimp [vs_g, junc]
                  congr 1; apply Fin.ext; dsimp only
                  dsimp [gl, nextPosNat] at hlt ⊢
                  split_ifs at hlt ⊢ with hi
                  · have hmod1 : (i.1 + 1) % b = i.1 + 1 := Nat.mod_eq_of_lt hi
                    have hsum_eq : (pos i).1 + 1 + ((pos ⟨i.1 + 1, hi⟩).1 - (pos i).1 - 1) =
                        (pos ⟨i.1 + 1, hi⟩).1 := by omega
                    rw [hsum_eq, Nat.mod_eq_of_lt (pos ⟨i.1 + 1, hi⟩).2]
                    exact congrArg (fun z => (pos z).1) (Fin.ext hmod1.symm)
                  · have hmodb : (i.1 + 1) % b = 0 := by
                      have : i.1 + 1 = b := by omega
                      rw [this, Nat.mod_self]
                    have hsum_eq : (pos i).1 + 1 + (j - (pos i).1 - 1) = C.card := by omega
                    rw [hsum_eq, Nat.mod_self]
                    have hfin : (⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = ⟨0, by omega⟩ :=
                      Fin.ext hmodb
                    rw [hfin]; exact hpos0.symm
                rw [hv0, hvl] at hch
                exact hch
              rcases hseg_in with ⟨idx, hidx, hval⟩
              refine Family.has_branch _ _ hidx ?_
              rw [hval]
              exact Family.has_mapVal _ ih
        have hfin := hgen (List.finRange b)
        have h1 : specsOf ord gl junc = (List.finRange b).map fun i =>
            ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1) := by
          simp [specsOf, List.ofFn_eq_map]
        have h2 : fills = (List.finRange b).map segOf := by
          simp [fills, List.ofFn_eq_map]
        rw [h1, h2]
        exact hfin
      rcases hfills_has with ⟨idx, hidx, hval_fills⟩
      -- Show `buildFromFill ord gl fills a' b' = C`
      have hbuild_eq : buildFromFill ord gl fills a' b' = C := by
        have hgetD : ∀ i : Fin b, fills.getD i.1 [] = segOf i := by
          intro i
          simp [fills, List.getD_eq_getElem?_getD, i.2]
        have hmem_seg : ∀ (i : Fin b) (t : Fin (gl i).1),
            f' ⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩ ∈
              (if Even (posOf gl i) then hyperAltListSet L' (segOf i) b' a'
               else hyperAltListSet L' (segOf i) a' b') := by
          intro i t
          rw [hposOf_eq i]
          let hbound := hgap_bound i t
          by_cases hp : Even (pos i).1
          · simp only [hp, ↓reduceIte]
            have hpar : (if Even ((pos i).1 + 1 + t.1) then a' else b') =
                (if Even t.1 then b' else a') := by
              have hev : Even ((pos i).1 + 1 + t.1) ↔ ¬ Even t.1 := by
                rcases hp with ⟨q, hq⟩
                constructor
                · rintro ⟨w, hw⟩ ⟨u, hu⟩; omega
                · intro hnt; rw [Nat.not_even_iff_odd] at hnt; rcases hnt with ⟨u, hu⟩
                  exact ⟨q + u + 1, by omega⟩
              by_cases ht : Even t.1 <;> simp [ht, hev]
            have hL : (if Even t.1 then b' else a') ∈ L' (cyc'.es ⟨(pos i).1 + 1 + t.1, hbound⟩) :=
              hpar ▸ (hcyc'_col ⟨(pos i).1 + 1 + t.1, hbound⟩).1
            have hm := mem_hyperAltListSet_ofFn L'
              (fun q : Fin (gl i).1 => cyc'.es ⟨(pos i).1 + 1 + q.1, hgap_bound i q⟩) b' a' t hL
            convert hm using 1
            apply Subtype.ext; exact Prod.ext rfl hpar
          · simp only [hp, ↓reduceIte]
            have hpar : (if Even ((pos i).1 + 1 + t.1) then a' else b') =
                (if Even t.1 then a' else b') := by
              have hev : Even ((pos i).1 + 1 + t.1) ↔ Even t.1 := by
                rw [Nat.not_even_iff_odd] at hp; rcases hp with ⟨q, hq⟩
                constructor
                · rintro ⟨w, hw⟩; exact ⟨w - q - 1, by omega⟩
                · rintro ⟨u, hu⟩; exact ⟨q + u + 1, by omega⟩
              by_cases ht : Even t.1 <;> simp [ht, hev]
            have hL : (if Even t.1 then a' else b') ∈ L' (cyc'.es ⟨(pos i).1 + 1 + t.1, hbound⟩) :=
              hpar ▸ (hcyc'_col ⟨(pos i).1 + 1 + t.1, hbound⟩).1
            have hm := mem_hyperAltListSet_ofFn L'
              (fun q : Fin (gl i).1 => cyc'.es ⟨(pos i).1 + 1 + q.1, hgap_bound i q⟩) a' b' t hL
            convert hm using 1
            apply Subtype.ext; exact Prod.ext rfl hpar
        -- Show both inclusions `buildFromFill ⊆ C` and `C ⊆ buildFromFill`
        apply Finset.Subset.antisymm
        · refine Finset.union_subset hPsub (Finset.biUnion_subset.2 fun i _ => ?_)
          rw [hgetD i, hposOf_eq i]
          by_cases hp : Even (pos i).1
          · simp only [hp, ↓reduceIte]
            refine hyperAltListSet_ofFn_subset L' _ b' a' fun t => ?_
            have hbound := hgap_bound i t
            have hpar : (if Even ((pos i).1 + 1 + t.1) then a' else b') =
                (if Even t.1 then b' else a') := by
              have hev : Even ((pos i).1 + 1 + t.1) ↔ ¬ Even t.1 := by
                rcases hp with ⟨q, hq⟩
                constructor
                · rintro ⟨w, hw⟩ ⟨u, hu⟩; omega
                · intro hnt; rw [Nat.not_even_iff_odd] at hnt; rcases hnt with ⟨u, hu⟩
                  exact ⟨q + u + 1, by omega⟩
              by_cases ht : Even t.1 <;> simp [ht, hev]
            rw [← hpar]; exact hcyc'_col ⟨(pos i).1 + 1 + t.1, hbound⟩
          · simp only [hp, ↓reduceIte]
            refine hyperAltListSet_ofFn_subset L' _ a' b' fun t => ?_
            have hbound := hgap_bound i t
            have hpar : (if Even ((pos i).1 + 1 + t.1) then a' else b') =
                (if Even t.1 then a' else b') := by
              have hev : Even ((pos i).1 + 1 + t.1) ↔ Even t.1 := by
                rw [Nat.not_even_iff_odd] at hp; rcases hp with ⟨q, hq⟩
                constructor
                · rintro ⟨w, hw⟩; exact ⟨w - q - 1, by omega⟩
                · rintro ⟨u, hu⟩; exact ⟨q + u + 1, by omega⟩
              by_cases ht : Even t.1 <;> simp [ht, hev]
            rw [← hpar]; exact hcyc'_col ⟨(pos i).1 + 1 + t.1, hbound⟩
        · intro y hy
          rcases Finset.mem_image.1 (hCeq' ▸ hy) with ⟨k, _, rfl⟩
          by_cases hkp : f' k ∈ P
          · exact Finset.mem_union_left _ hkp
          · -- Find the largest `i : Fin b` with `(pos i).1 < k.1`
            have hne_le : (Finset.univ.filter fun i : Fin b => (pos i).1 ≤ k.1).Nonempty :=
              ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hpos0]; exact Nat.zero_le _⟩⟩
            obtain ⟨i, himem, himax⟩ := Finset.exists_max_image _ (fun i : Fin b => i.1) hne_le
            have hle : (pos i).1 ≤ k.1 := (Finset.mem_filter.1 himem).2
            have hlt : (pos i).1 < k.1 := by
              refine lt_of_le_of_ne hle fun heq => hkp ?_
              have hfin : pos i = k := Fin.ext heq
              rw [← hfin]; exact (ord i).2
            have hk_lt_next : k.1 < nextPosNat i := by
              dsimp [nextPosNat]
              split_ifs with hi
              · by_contra hge
                push Not at hge
                have hle_max := himax ⟨i.1 + 1, hi⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
                dsimp only at hle_max; omega
              · have := k.2; omega
            refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
            rw [hgetD i]
            let t : Fin (gl i).1 := ⟨k.1 - (pos i).1 - 1, by dsimp [gl]; omega⟩
            have hkeq : (⟨(pos i).1 + 1 + t.1, hgap_bound i t⟩ : Fin C.card) = k :=
              Fin.ext (by dsimp [t]; omega)
            rw [← hkeq]
            exact hmem_seg i t
      -- Now exhibit `fam.Has C`
      dsimp [fam]
      refine Family.has_branch _ _ (Finset.mem_univ ord) ?_
      refine Family.has_branch _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ gl, hgl_sum, hsame_gl⟩) ?_
      refine Family.has_branch _ _ hjunc_mem ?_
      refine Family.has_branch _ _ hidx ?_
      dsimp [innerFam]
      rw [hval_fills, hord0]
      by_cases hsame : allSameCol = true
      · simp only [hsame]
        have hgl0 : 1 ≤ (gl ⟨0, by omega⟩).1 := hsame_gl hsame ⟨0, by omega⟩
        -- Since `gl 0 ≥ 1`, `fills.flatten` starts with `cyc'.es 1`!
        have hflat_cons : ∃ rest, fills.flatten = cyc'.es ⟨1, by omega⟩ :: rest := by
          have hne_fills : fills ≠ [] := by
            intro h0; have := congrArg List.length h0; simp [fills] at this; omega
          rcases List.exists_cons_of_ne_nil hne_fills with ⟨hd_f, tl_f, hEq_f⟩
          have hhd_f : hd_f = segOf ⟨0, by omega⟩ := by
            have h0 := congrArg (fun l => l[0]?) hEq_f
            simp [fills, show 0 < b by omega] at h0
            exact h0.symm
          have hne_seg : segOf ⟨0, by omega⟩ ≠ [] := by
            intro h0; have := congrArg List.length h0; simp [segOf] at this; omega
          rcases List.exists_cons_of_ne_nil hne_seg with ⟨hd_s, tl_s, hEq_s⟩
          have hhd_s : hd_s = cyc'.es ⟨1, by omega⟩ := by
            have hgl0' : 0 < (gl ⟨0, by omega⟩).1 := by omega
            have h0 := congrArg (fun l => l[0]?) hEq_s
            simp only [segOf, List.getElem?_ofFn, hgl0', ↓reduceDIte, List.getElem?_cons_zero,
              Option.some.injEq] at h0
            rw [← h0]; congr 1; apply Fin.ext; dsimp only; rw [hpos0]
          rw [hEq_f, hhd_f, hEq_s, hhd_s, List.flatten_cons, List.cons_append]
          exact ⟨tl_s ++ tl_f.flatten, rfl⟩
        rcases hflat_cons with ⟨rest, hflat⟩
        rw [hflat]
        have hb'mem : b' ∈ L' (cyc'.es ⟨1, by omega⟩) := by
          have h1 := (hcyc'_col ⟨1, by omega⟩).1
          simpa using h1
        refine Family.has_branch _ _ hb'mem ?_
        rw [hbuild_eq]
        exact Family.has_one C
      · simp only [hsame]
        -- Since `allSameCol = false`, there is some `z ∈ P` with `z.1.2 ≠ a'`, so `((P.image color).erase a').toList = [b']`!
        have hPcols : (P.image (fun z => z.1.2)).erase a' = {b'} := by
          ext c
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨hcne, z, hzP, rfl⟩
            rcases Finset.mem_image.1 (hCeq' ▸ hPsub hzP) with ⟨k, _, rfl⟩
            dsimp [f'] at hcne ⊢
            by_cases hk : Even k.1
            · simp only [hk, ↓reduceIte] at hcne; simp at hcne
            · simp only [hk, ↓reduceIte]
          · rintro rfl
            refine ⟨hab'.symm, ?_⟩
            have hnotall : ¬ ∀ x ∈ P, ∀ y ∈ P, x.1.2 = y.1.2 := fun h =>
              hsame (decide_eq_true h)
            push Not at hnotall
            rcases hnotall with ⟨x, hxP, y, hyP, hxy⟩
            have hmem_ab : ∀ z ∈ P, z.1.2 = a' ∨ z.1.2 = b' := by
              intro z hzP
              rcases Finset.mem_image.1 (hCeq' ▸ hPsub hzP) with ⟨k, _, rfl⟩
              dsimp [f']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
            rcases hmem_ab x hxP with hx | hx
            · rcases hmem_ab y hyP with hy | hy
              · exact (hxy (hx.trans hy.symm)).elim
              · exact ⟨y, hyP, hy⟩
            · exact ⟨x, hxP, hx⟩
        rw [hPcols]
        simp only [Finset.toList_singleton]
        rw [hbuild_eq]
        exact Family.has_one C
    -- Step 2: evaluate `fam.eval 1`!
    have hcard_le : (S.card : ℝ) ≤ fam.eval (fun _ => (1 : ℝ)) := by
      have hsub : S ⊆ fam.nodes.image fam.value := by
        intro C hC
        rcases hcov C hC with ⟨i, hi, rfl⟩
        exact Finset.mem_image.2 ⟨i, hi, rfl⟩
      calc (S.card : ℝ)
          ≤ ((fam.nodes.image fam.value).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (fam.nodes.card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = fam.eval (fun _ => (1 : ℝ)) := by simp [Family.eval]
    refine hcard_le.trans ?_
    -- Compute `sumGapLen` and `posGapCount` for `specsOf ord gl junc`
    have hsum_specs : ∀ ord gl junc,
        sumGapLen (specsOf ord gl junc) = ∑ i : Fin b, (gl i).1 := by
      intro ord gl junc
      have hgen : ∀ (l : List (Fin b)),
          sumGapLen (l.map fun i => ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)) =
            (l.map fun i => (gl i).1).sum := by
        intro l; induction l with
        | nil => rfl
        | cons i tl ih => simp [sumGapLen, ih]
      have h1 : specsOf ord gl junc = (List.finRange b).map fun i =>
          ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1) := by
        simp [specsOf, List.ofFn_eq_map]
      rw [h1, hgen]
      simpa using (Fin.sum_univ_def (fun i : Fin b => (gl i).1)).symm
    have hpos_specs : ∀ ord gl junc,
        posGapCount (specsOf ord gl junc) =
          (Finset.univ.filter (fun i : Fin b => 1 ≤ (gl i).1)).card := by
      intro ord gl junc
      have hgen : ∀ (l : List (Fin b)),
          posGapCount (l.map fun i => ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1)) =
            (l.map fun i => if (gl i).1 = 0 then 0 else 1).sum := by
        intro l; induction l with
        | nil => rfl
        | cons i tl ih => simp [posGapCount, ih]
      have h1 : specsOf ord gl junc = (List.finRange b).map fun i =>
          ((junc i).2, (junc ⟨(i.1 + 1) % b, Nat.mod_lt _ (by omega)⟩).1, (gl i).1) := by
        simp [specsOf, List.ofFn_eq_map]
      rw [h1, hgen]
      rw [show ((List.finRange b).map fun i => if (gl i).1 = 0 then 0 else 1).sum =
          ∑ i : Fin b, (if (gl i).1 = 0 then 0 else 1) from
          (Fin.sum_univ_def _).symm]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : (gl i).1 = 0 <;> simp [h0, Nat.one_le_iff_ne_zero]
    -- Inner bound for fixed `(ord, gl, junc)`
    have hinner : ∀ (ord : Fin b → { x // x ∈ P }) (gl : Fin b → Fin j),
        ∑ i : Fin b, (gl i).1 = j - b →
        (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1) →
        ∀ (junc : Fin b → Fin n × Fin n),
        ∑ idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes,
            (innerFam ord gl junc idx).eval (fun _ => (1 : ℝ)) ≤
          (m₀ : ℝ) ^ g * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g) * (D : ℝ) ^ (j - b - 1) := by
      intro ord gl hgl_sum hgl_same junc
      have hfg := fillGapsFam_eval_one_le H hdeg hcod (specsOf ord gl junc)
      rw [hsum_specs ord gl junc, hpos_specs ord gl junc, hgl_sum] at hfg
      let u := (Finset.univ.filter (fun i : Fin b => 1 ≤ (gl i).1)).card
      have hu_le_b : u ≤ b := by
        calc u ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
          _ = b := by simp
      have hu_le_g : u ≤ g := hu_le_b.trans (by omega)
      have hm₀_pow : (m₀ : ℝ) ^ u ≤ (m₀ : ℝ) ^ g :=
        pow_le_pow_right₀ (by exact_mod_cast hm₀) hu_le_g
      have hr1_pow : (((r - 1 : ℕ) : ℝ)) ^ (j - b - u) ≤ (((r - 1 : ℕ) : ℝ)) ^ g :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r - 1)) (by omega)
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      by_cases hsame : allSameCol = true
      · have hu_eq_b : u = b := by
          have hall : Finset.univ.filter (fun i : Fin b => 1 ≤ (gl i).1) = Finset.univ := by
            ext i; simp [hgl_same hsame i]
          simp [u, hall]
        have hstep : ∀ idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes,
            (innerFam ord gl junc idx).eval (fun _ => (1 : ℝ)) ≤ (Q : ℝ) := by
          intro idx _
          dsimp [innerFam]
          simp only [hsame, ↓reduceIte]
          cases hfl : ((fillGapsFam H (specsOf ord gl junc)).value idx).flatten with
          | nil => simp
          | cons e₁ rest =>
            simp only [Family.eval_branch, Family.eval_one, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hQ e₁
        calc ∑ idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes,
              (innerFam ord gl junc idx).eval (fun _ => (1 : ℝ))
            ≤ ∑ _idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes, (Q : ℝ) :=
              Finset.sum_le_sum hstep
          _ = (Q : ℝ) * (fillGapsFam H (specsOf ord gl junc)).eval (fun _ => (1 : ℝ)) := by
              simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
          _ ≤ (((r + 1 : ℕ) : ℝ) * (D : ℝ)) *
                ((m₀ : ℝ) ^ u * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - b - u)) :=
              mul_le_mul hQC hfg (Family.eval_nonneg _ (fun _ _ => zero_le_one)) (by positivity)
          _ = (m₀ : ℝ) ^ u * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ (j - b - u)) *
                ((D : ℝ) * (D : ℝ) ^ (j - b - u)) := by rw [mul_pow]; ring
          _ ≤ (m₀ : ℝ) ^ g * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g) *
                (D : ℝ) ^ (j - b - 1) := by
              have hDpow : (D : ℝ) * (D : ℝ) ^ (j - b - u) ≤ (D : ℝ) ^ (j - b - 1) := by
                rw [← pow_succ']
                refine pow_le_pow_right₀ hD_ge1 ?_
                rw [hu_eq_b]
                have hge : b ≤ ∑ i : Fin b, (gl i).1 := by
                  calc b = ∑ _i : Fin b, 1 := by simp
                    _ ≤ ∑ i : Fin b, (gl i).1 := Finset.sum_le_sum fun i _ => hgl_same hsame i
                omega
              have h1 : (m₀ : ℝ) ^ u * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ (j - b - u)) ≤
                  (m₀ : ℝ) ^ g * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g) := by
                have hm1 := mul_le_mul_of_nonneg_right hm₀_pow (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ))
                exact mul_le_mul hm1 hr1_pow (by positivity) (by positivity)
              exact mul_le_mul h1 hDpow (by positivity) (by positivity)
      · have hu1 : 1 ≤ u := by
          by_contra hu0
          have hzero : ∀ i : Fin b, (gl i).1 = 0 := by
            intro i
            by_contra hne
            have hmem : i ∈ Finset.univ.filter (fun i : Fin b => 1 ≤ (gl i).1) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            have hpos := Finset.card_pos.2 ⟨i, hmem⟩
            exact hu0 hpos
          have hsum0 : ∑ i : Fin b, (gl i).1 = 0 := Finset.sum_eq_zero fun i _ => hzero i
          omega
        have hstep : ∀ idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes,
            (innerFam ord gl junc idx).eval (fun _ => (1 : ℝ)) ≤ 1 := by
          intro idx _
          dsimp [innerFam]
          simp only [hsame]
          cases ((P.image (fun z => z.1.2)).erase (ord ⟨0, by omega⟩).1.1.2).toList <;> simp
        calc ∑ idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes,
              (innerFam ord gl junc idx).eval (fun _ => (1 : ℝ))
            ≤ ∑ _idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes, (1 : ℝ) :=
              Finset.sum_le_sum hstep
          _ = (fillGapsFam H (specsOf ord gl junc)).eval (fun _ => (1 : ℝ)) := by
              simp only [Family.eval, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (m₀ : ℝ) ^ u * (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - b - u) := hfg
          _ = (m₀ : ℝ) ^ u * 1 * (((r - 1 : ℕ) : ℝ) ^ (j - b - u)) * (D : ℝ) ^ (j - b - u) := by
              rw [mul_pow]; ring
          _ ≤ (m₀ : ℝ) ^ g * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g) *
                (D : ℝ) ^ (j - b - 1) := by
              have hDpow : (D : ℝ) ^ (j - b - u) ≤ (D : ℝ) ^ (j - b - 1) :=
                pow_le_pow_right₀ hD_ge1 (by omega)
              have hr1ge : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
              have h1 : (m₀ : ℝ) ^ u * 1 * (((r - 1 : ℕ) : ℝ) ^ (j - b - u)) ≤
                  (m₀ : ℝ) ^ g * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g) := by
                have hm1 := mul_le_mul hm₀_pow hr1ge zero_le_one (by positivity)
                exact mul_le_mul hm1 hr1_pow (by positivity) (by positivity)
              exact mul_le_mul h1 hDpow (by positivity) (by positivity)
    -- Sum over `ord`, `gl`, `junc`
    dsimp [fam]
    simp only [Family.eval_branch]
    have hcard_ord : (Finset.univ : Finset (Fin b → { x // x ∈ P })).card ≤ g ^ g := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hP]
      calc b ^ b ≤ g ^ b := Nat.pow_le_pow_left (by omega) b
        _ ≤ g ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have hcard_gl : ((Finset.univ : Finset (Fin b → Fin j)).filter fun gl =>
        ∑ i : Fin b, (gl i).1 = j - b ∧ (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)).card ≤
        g ^ g := by
      calc _ ≤ (Finset.univ : Finset (Fin b → Fin j)).card := Finset.card_filter_le _ _
        _ = j ^ b := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        _ ≤ g ^ b := Nat.pow_le_pow_left hj b
        _ ≤ g ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have hcard_junc : ∀ ord, (juncFinset ord).card ≤ r ^ (2 * g) := by
      intro ord
      dsimp [juncFinset]
      rw [Fintype.card_piFinset]
      have hprod : ∏ i : Fin b, (H.verts (ord i).1.1.1 ×ˢ H.verts (ord i).1.1.1).card =
          r ^ (2 * b) := by
        have heach : ∀ i : Fin b,
            (H.verts (ord i).1.1.1 ×ˢ H.verts (ord i).1.1.1).card = r ^ 2 := by
          intro i; rw [Finset.card_product, H.unif, sq]
        rw [Finset.prod_congr rfl fun i _ => heach i, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
      rw [hprod]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    let innerB : ℝ := (m₀ : ℝ) ^ g * (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g) *
      (D : ℝ) ^ (j - b - 1)
    calc ∑ ord ∈ (Finset.univ : Finset (Fin b → { x // x ∈ P })),
          ∑ gl ∈ (Finset.univ.filter fun gl : Fin b → Fin j =>
            ∑ i : Fin b, (gl i).1 = j - b ∧ (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)),
          ∑ junc ∈ juncFinset ord,
          ∑ idx ∈ (fillGapsFam H (specsOf ord gl junc)).nodes,
            (innerFam ord gl junc idx).eval (fun _ => (1 : ℝ))
        ≤ ∑ ord ∈ (Finset.univ : Finset (Fin b → { x // x ∈ P })),
            ∑ _gl ∈ (Finset.univ.filter fun gl : Fin b → Fin j =>
              ∑ i : Fin b, (gl i).1 = j - b ∧ (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)),
            ∑ _junc ∈ juncFinset ord, innerB := by
          refine Finset.sum_le_sum fun ord _ => Finset.sum_le_sum fun gl hgl =>
            Finset.sum_le_sum fun junc _ => ?_
          rcases (Finset.mem_filter.1 hgl).2 with ⟨h1, h2⟩
          exact hinner ord gl h1 h2 junc
      _ ≤ ((g ^ g : ℕ) : ℝ) * (((g ^ g : ℕ) : ℝ) * (((r ^ (2 * g) : ℕ) : ℝ) * innerB)) := by
          have hsum_const : ∀ ord,
              ∑ _gl ∈ (Finset.univ.filter fun gl : Fin b → Fin j =>
                ∑ i : Fin b, (gl i).1 = j - b ∧ (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)),
              ∑ _junc ∈ juncFinset ord, innerB =
              ((Finset.univ.filter fun gl : Fin b → Fin j =>
                ∑ i : Fin b, (gl i).1 = j - b ∧ (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)).card : ℝ) *
                (((juncFinset ord).card : ℝ) * innerB) := by
            intro ord
            simp only [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_congr rfl fun ord _ => hsum_const ord]
          have hinnerB_nn : 0 ≤ innerB := by dsimp [innerB]; positivity
          have h1 : ∀ ord, ((juncFinset ord).card : ℝ) * innerB ≤ ((r ^ (2 * g) : ℕ) : ℝ) * innerB :=
            fun ord => mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_junc ord) hinnerB_nn
          have h2 : ∀ ord, ((Finset.univ.filter fun gl : Fin b → Fin j =>
              ∑ i : Fin b, (gl i).1 = j - b ∧ (allSameCol = true → ∀ i : Fin b, 1 ≤ (gl i).1)).card : ℝ) *
              (((juncFinset ord).card : ℝ) * innerB) ≤
              ((g ^ g : ℕ) : ℝ) * (((r ^ (2 * g) : ℕ) : ℝ) * innerB) := fun ord =>
            mul_le_mul (by exact_mod_cast hcard_gl) (h1 ord)
              (mul_nonneg (Nat.cast_nonneg _) hinnerB_nn) (Nat.cast_nonneg _)
          calc ∑ ord : Fin b → { x // x ∈ P }, _
              ≤ ∑ _ord : Fin b → { x // x ∈ P },
                  ((g ^ g : ℕ) : ℝ) * (((r ^ (2 * g) : ℕ) : ℝ) * innerB) :=
                Finset.sum_le_sum fun ord _ => h2 ord
            _ = ((Finset.univ : Finset (Fin b → { x // x ∈ P })).card : ℝ) *
                  (((g ^ g : ℕ) : ℝ) * (((r ^ (2 * g) : ℕ) : ℝ) * innerB)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((g ^ g : ℕ) : ℝ) * (((g ^ g : ℕ) : ℝ) * (((r ^ (2 * g) : ℕ) : ℝ) * innerB)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ord)
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hinnerB_nn))
      _ = ((g : ℝ) ^ (2 * g) * ((r : ℝ) ^ (2 * g)) * (m₀ : ℝ) ^ g *
            (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g)) * (D : ℝ) ^ (j - b - 1) := by
          dsimp [innerB]
          push_cast
          rw [show 2 * g = g + g by omega, pow_add (g : ℝ) g g]
          ring
  · have hempty : ((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => P ⊆ C) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      rcases Finset.mem_filter.1 hC with ⟨hCj, _⟩
      rcases Finset.mem_filter.1 hCj with ⟨hCconf, hCcard⟩
      have hraw := (Finset.mem_filter.1 (Finset.mem_filter.1 hCconf).1).2
      exact hj4 ⟨hCcard ▸ hraw.2.1, hCcard ▸ hraw.2.2.2.1⟩
    change ((((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => P ⊆ C)).card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Canonical `HostParams` for the `r`-uniform hypergraph coloring host with cutoff `g`. -/
def hyperHostParams (r m₀ g : ℕ) : HostParams where
  s := r + 1
  hs := by omega
  ℓ := max 2 (g - 2)
  hℓ := le_max_left _ _
  C₀ := (r : ℝ) + 1
  hC₀ := by linarith [Nat.cast_nonneg (α := ℝ) r]
  Γ := max 1 ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) * (((r - 1 : ℕ) : ℝ) ^ g))
  hΓ := le_max_left _ _
  β := 1 / 2
  hβ0 := by norm_num
  hβ1 := by norm_num
  δ₀ := 1 / 8
  hδ₀0 := by norm_num
  hδ₀1 := by norm_num

/-- Master hypothesis verification for `hyperColorHost`: holds for all sufficiently large `D`
(uniformly in `n, m, N, H, L'`). -/
lemma hyperColorHost_satisfiesHypotheses (r m₀ g : ℕ) (hr : 2 ≤ r) (hm₀ : 1 ≤ m₀) :
    ∃ D_host : ℕ, 1 ≤ D_host ∧
      ∀ (D Q : ℕ), D_host ≤ D → D ≤ Q → (Q : ℝ) ≤ ((r : ℝ) + 1) * (D : ℝ) →
        ∀ {n m N : ℕ} (H : UniformHypergraph (Fin n) (Fin m) r)
          (L' : Fin m → Finset (Fin N)),
          H.MaxDegLe D → H.MaxCodegLe m₀ →
          (∀ e : Fin m, (L' e).card = Q) →
          (hyperColorHost H L' g).SatisfiesHypotheses (hyperHostParams r m₀ g) D Q := by
  let K_multi : ℕ := g ^ (2 * g) * r ^ (2 * g) * m₀ ^ g * (r + 1) * (r - 1) ^ g
  refine ⟨max 1 (max (m₀ ^ 2) (K_multi ^ 2)), le_max_left _ _, ?_⟩
  intro D Q hD hDQ hQle n m N H L' hdeg hcod hLcard
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDm : m₀ ^ 2 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hDK : K_multi ^ 2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hsqrtD : ∀ M : ℕ, M ^ 2 ≤ D → (M : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) := by
    intro M hM
    have hM' : ((M : ℝ)) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hM
    calc (M : ℝ) = ((M : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
          norm_num
      _ ≤ (D : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hM' (by norm_num)
  have hC2_empty : (hyperColorHost H L' g).conflictsOfSize 2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    rcases Finset.mem_filter.1 hC with ⟨hconf, hcard⟩
    have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 hconf).1).2.2.1
    omega
  have hpair_empty : ∀ x : HyperAssign L', (hyperColorHost H L' g).pairNbrs x = ∅ := by
    intro x
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rcases (Finset.mem_filter.1 hy).2 with ⟨hne, hmem⟩
    have h2 : ({x, y} : Finset (HyperAssign L')) ∈ (hyperColorHost H L' g).conflictsOfSize 2 :=
      Finset.mem_filter.2 ⟨hmem, Finset.card_pair hne.symm⟩
    rw [hC2_empty] at h2
    exact Finset.notMem_empty _ h2
  refine {
    H1_size := fun x => by
      change 1 ≤ (hyperAssignRes H L' x).card ∧ (hyperAssignRes H L' x).card ≤ r + 1
      rw [hyperAssignRes_card H L' x]; omega
    H1_Q_ge := hDQ
    H1_Q_le := hQle
    H1_target_deg := fun v hv => by
      rcases Finset.mem_image.1 hv with ⟨e, _, rfl⟩
      rw [hyperColorHost_target_deg H L' g e, hLcard e]
      exact ⟨by dsimp [hyperHostParams]; linarith [Nat.cast_nonneg (α := ℝ) Q], le_rfl⟩
    H1_other_deg := fun v hv => by
      cases v with
      | inl e => exact (hv (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩)).elim
      | inr vc => exact hyperColorHost_other_deg H L' hdeg g vc.1 vc.2
    H2_codeg := fun u v huv => by
      have h1 : ((hyperColorHost H L' g).codeg u v : ℝ) ≤ (m₀ : ℝ) := by
        exact_mod_cast hyperColorHost_codeg_le H L' hm₀ hcod g u v huv
      have h2 : (m₀ : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) := hsqrtD m₀ hDm
      have h12 : (1 : ℝ) - (hyperHostParams r m₀ g).β = 1 / 2 := by
        dsimp [hyperHostParams]; norm_num
      rw [h12]
      exact h1.trans h2
    C1_matching := fun C hC => by
      have hraw := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2
      refine ⟨hraw.1, by omega, ?_⟩
      dsimp [hyperHostParams]; omega
    C1_minimal := fun C₁ hC₁ C₂ hC₂ hsub =>
      (Finset.mem_filter.1 hC₂).2 C₁ (Finset.mem_filter.1 hC₁).1 hsub
    C2_one_pin := fun j hj2 hjℓ x => by
      have h1 := hyperColorHost_one_pin_le H L' hdeg hcod (fun e => (hLcard e).le) (g := g) hj2 x
      have hjg : j - 2 ≤ g := by dsimp [hyperHostParams] at hjℓ; omega
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      have hr1_pow : (((r - 1 : ℕ) : ℝ)) ^ (j - 2) ≤ (((r - 1 : ℕ) : ℝ)) ^ g :=
        pow_le_pow_right₀ hr1_ge1 hjg
      calc ((hyperColorHost H L' g).pinDeg j {x} : ℝ)
          ≤ (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * (Q : ℝ) *
              (((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (j - 2) := h1
        _ ≤ (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * (((r : ℝ) + 1) * (D : ℝ)) *
              ((((r - 1 : ℕ) : ℝ) ^ g) * (D : ℝ) ^ (j - 2)) := by
            rw [mul_pow]
            have ha := mul_le_mul_of_nonneg_left hQle (by positivity : 0 ≤ (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ))
            have hb := mul_le_mul_of_nonneg_right hr1_pow (pow_nonneg hD_nn (j - 2))
            exact mul_le_mul ha hb (by positivity) (by positivity)
        _ = ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) * (((r - 1 : ℕ) : ℝ) ^ g)) *
              ((D : ℝ) * (D : ℝ) ^ (j - 2)) := by ring
        _ = ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m₀ : ℝ) * ((r : ℝ) + 1) * (((r - 1 : ℕ) : ℝ) ^ g)) *
              (D : ℝ) ^ (j - 1) := by
            congr 1
            rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
        _ ≤ (hyperHostParams r m₀ g).Γ * (D : ℝ) ^ (j - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hD_nn _)
    C3_multi_pin := fun j hj2 hjℓ b hb2 hbj P hP => by
      have hjg : j ≤ g := by
        dsimp [hyperHostParams] at hjℓ
        by_cases h4 : 4 ≤ j
        · omega
        · -- `j < 4` means `b = 2, j = 3`, where `pinDeg 3 P = 0`!
          omega
      by_cases hj4 : 4 ≤ j
      · have h1 := hyperColorHost_multi_pin_le H L' hD1 hr hm₀ hdeg hcod
          (fun e => (hLcard e).le) (by simpa [Nat.cast_add, Nat.cast_one] using hQle)
          (g := g) hjg hb2 hbj hP
        have hK_le : ((g : ℝ) ^ (2 * g) * ((r : ℝ) ^ (2 * g)) * (m₀ : ℝ) ^ g *
            (((r + 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) ^ g)) = (K_multi : ℝ) := by
          dsimp [K_multi]; push_cast; ring
        rw [hK_le] at h1
        have hK_sqrt : (K_multi : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) := hsqrtD K_multi hDK
        have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
        calc ((hyperColorHost H L' g).pinDeg j P : ℝ)
            ≤ (K_multi : ℝ) * (D : ℝ) ^ (j - b - 1) := h1
          _ ≤ (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (j - b - 1) :=
              mul_le_mul_of_nonneg_right hK_sqrt (pow_nonneg hDpos.le _)
          _ = (D : ℝ) ^ (1 / 2 + ((j - b - 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hDpos]
          _ = (D : ℝ) ^ (((j - b : ℕ) : ℝ) - (hyperHostParams r m₀ g).β) := by
              congr 1
              rw [Nat.cast_sub (by omega : 1 ≤ j - b)]
              dsimp [hyperHostParams]; push_cast; ring
      · have hempty : ((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => P ⊆ C) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro C hC
          rcases Finset.mem_filter.1 hC with ⟨hCj, _⟩
          rcases Finset.mem_filter.1 hCj with ⟨hCconf, hCcard⟩
          have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 hCconf).1).2.2.1
          omega
        change ((((hyperColorHost H L' g).conflictsOfSize j).filter (fun C => P ⊆ C)).card : ℝ) ≤ _
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    C4_pair_res := fun x v => by
      rw [hpair_empty x]
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    C5_pair_common := fun x y _ => by
      rw [hpair_empty x]
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  }

/-- Ground locality transfer: every assignment in `(hyperColorHost H L' g).assignBall x rLoc` has
its hyperedge inside `hyperEdgeBall H u (rad + (2 * g + 1) * rLoc)` whenever `x.1.1 ∈ hyperEdgeBall H u rad`. -/
lemma hyperColorHost_assignBall_sub_edgeBall {g : ℕ} {u : Fin n} {rad rLoc : ℕ}
    {x y : HyperAssign L'}
    (hx : x.1.1 ∈ hyperEdgeBall H u rad)
    (hy : y ∈ (hyperColorHost H L' g).assignBall x rLoc) :
    y.1.1 ∈ hyperEdgeBall H u (rad + (2 * g + 2) * rLoc) := by
  induction rLoc generalizing y with
  | zero =>
    simp only [MatchingHostSpec.assignBall, Finset.mem_singleton] at hy
    subst hy
    simpa using hx
  | succ k ih =>
    have hmul : (2 * g + 2) * (k + 1) = (2 * g + 2) * k + (2 * g + 2) := by ring
    simp only [MatchingHostSpec.assignBall, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hy
    rcases hy with hy' | ⟨z, hz, hstep⟩
    · exact hyperEdgeBall_mono H u (by omega) (ih hy')
    · have hz_ball : z.1.1 ∈ hyperEdgeBall H u (rad + (2 * g + 2) * k) := ih hz
      rcases Finset.mem_biUnion.1 hz_ball with ⟨w, hw_ball, hwe⟩
      have hwz : w ∈ H.verts z.1.1 := (Finset.mem_filter.1 hwe).2
      rcases hstep with hnd | ⟨C, hCconf, hzC, hyC⟩
      · -- Shared resource: either same edge (`z.1.1 = y.1.1`) or shared vertex `v ∈ H.verts z ∩ H.verts y`
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨res, hresz, hresy⟩
        simp only [hyperColorHost, hyperAssignRes, Finset.mem_insert, Finset.mem_image] at hresz hresy
        rcases hresz with rfl | ⟨v, hvz, rfl⟩
        · rcases hresy with heq | ⟨_, _, hcontra⟩
          · injection heq with heq'
            rw [← heq']
            exact hyperEdgeBall_mono H u (by omega) hz_ball
          · exact (Sum.inl_ne_inr hcontra.symm).elim
        · rcases hresy with hcontra | ⟨v', hvy, heq⟩
          · exact (Sum.inl_ne_inr hcontra.symm).elim
          · injection heq with heq'
            have hvv' : v = v' := (Prod.mk.inj heq').1.symm
            have hv_ball : v ∈ hyperVertexBall H u (rad + (2 * g + 2) * k + 1) :=
              hyperVertexBall_step H hw_ball hwz hvz
            refine Finset.mem_biUnion.2 ⟨v, hyperVertexBall_mono H u (by omega) hv_ball,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hvv' ▸ hvy⟩⟩
      · -- Shared short conflict `C` of size `≤ g - 2`: `z.1.1` and `y.1.1` lie on the same Berge cycle
        have hraw := (Finset.mem_filter.1 (Finset.mem_filter.1 hCconf).1).2
        rcases hraw with ⟨_, _, hCg, _, cyc, c₁, c₂, _, hcycC⟩
        let f : Fin C.card → HyperAssign L' := fun i =>
          ⟨(cyc.es i, if Even i.1 then c₁ else c₂), (hcycC i).1⟩
        have hfinj : Function.Injective f := fun a b hab =>
          cyc.es_inj (congrArg (fun q => q.1.1) hab)
        have hCeq : C = Finset.univ.image f := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro q hq; rcases Finset.mem_image.1 hq with ⟨i, _, rfl⟩; exact (hcycC i).2
          · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        rcases Finset.mem_image.1 (hCeq ▸ hzC) with ⟨iz, _, hfz⟩
        rcases Finset.mem_image.1 (hCeq ▸ hyC) with ⟨iy, _, hfy⟩
        have hez : cyc.es iz = z.1.1 := congrArg (fun q => q.1.1) hfz
        have hey : cyc.es iy = y.1.1 := congrArg (fun q => q.1.1) hfy
        have hy_from_w : y.1.1 ∈ hyperEdgeBall H w (2 * C.card + 1) :=
          hey ▸ bergeCycle_es_mem_ball H cyc (hez.symm ▸ hwz) iy
        rcases Finset.mem_biUnion.1 hy_from_w with ⟨v, hvw, hvy⟩
        have hv_u : v ∈ hyperVertexBall H u (rad + (2 * g + 2) * k + (2 * C.card + 1)) :=
          hyperVertexBall_trans H hw_ball hvw
        refine Finset.mem_biUnion.2 ⟨v, hyperVertexBall_mono H u (by omega) hv_u, hvy⟩

end HyperColorHost

end

end CFJM.Erasure
