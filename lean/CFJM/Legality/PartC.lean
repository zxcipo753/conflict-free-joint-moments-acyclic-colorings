import CFJM.Legality.PartC_Graph

/-!
# Theorem 1(c): Rank-Independent Safe Original Choices via Virtual Inspection (Section 3.4)

Formalizes the virtual independent inspection proof of Theorem 1(c), Eq. `(1.3)`:
- Independent inspection sample `inspDist` at job `v` and exact coordinatewise coupling
  with `sampleDist` (`sampleProdInsp_eq_mapEquiv`, union-sample pushforward `probOf_unionSample_eq`).
- Four sampling bounds (`Good1`: ≥ 13d/16 inspected roots; `Good2`: ≤ d/32 coincidences;
  `Good3`: ≤ d/32 short-circuit bad roots via `pruning.union_sample_circuit_tail`;
  `Good4`: non-job resource degrees ≤ (1 - 3a/4)d and disjoint-petal rank caps ≤ 4 m_j).
- Conditional nibble independence (within and across surviving roots via `PartC_Graph` Cases 1–5),
  per-root success probability ≥ `safeDensity α hp.s ΛStar`, and lower Chernoff concentration.
- Two-way Fubini integration (`proc.fubini_sample` + Markov return factor `8 / 5`).
-/

namespace CFJM.Legality

open scoped BigOperators
open CFJM.SpecGate
open CFJM.ProbTools
open CFJM.Contracts

section InspectionSpace

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Per-coordinate inspection probability at job `v`: `p = d / Q` on `H.assignsAt v`, `0` outside. -/
noncomputable def inspProb (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (D Q : ℕ) (v : Res) (x : Assign) : ℝ :=
  if x ∈ H.assignsAt v then cal.pEdge D Q else 0

lemma inspProb_nonneg (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (D Q : ℕ) (v : Res) (x : Assign) : 0 ≤ inspProb H cal D Q v x := by
  dsimp [inspProb]
  split_ifs
  · exact cal.pEdge_nonneg D Q
  · exact le_rfl

lemma inspProb_le_pEdge (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (D Q : ℕ) (v : Res) (x : Assign) : inspProb H cal D Q v x ≤ cal.pEdge D Q := by
  dsimp [inspProb]
  split_ifs
  · exact le_rfl
  · exact cal.pEdge_nonneg D Q

lemma inspProb_le_one (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res) (x : Assign) :
    inspProb H cal D Q v x ≤ 1 :=
  (inspProb_le_pEdge H cal D Q v x).trans (cal.pEdge_le_one hD hDQ)

/-- Independent inspection distribution `r` on `Assign → Bool` supported on `H.assignsAt v`. -/
noncomputable def inspDist (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res) : FinDist (Assign → Bool) :=
  bernoulliProd (inspProb H cal D Q v)
    (inspProb_nonneg H cal D Q v) (inspProb_le_one H cal hD hDQ v)

/-- Marginal inclusion probability `p + q - p q` of the union sample `s || r`. -/
noncomputable def unionProb (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (D Q : ℕ) (v : Res) (x : Assign) : ℝ :=
  let p := cal.pEdge D Q
  let q := inspProb H cal D Q v x
  p + q - p * q

lemma unionProb_nonneg (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res) (x : Assign) :
    0 ≤ unionProb H cal D Q v x := by
  dsimp [unionProb]
  have hp0 := cal.pEdge_nonneg D Q
  have hp1 := cal.pEdge_le_one hD hDQ
  have hq0 := inspProb_nonneg H cal D Q v x
  nlinarith

lemma unionProb_le_one (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res) (x : Assign) :
    unionProb H cal D Q v x ≤ 1 := by
  dsimp [unionProb]
  have hp1 := cal.pEdge_le_one hD hDQ
  have hq1 := inspProb_le_one H cal hD hDQ v x
  nlinarith

lemma unionProb_le_two_pEdge (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    (D Q : ℕ) (v : Res) (x : Assign) :
    unionProb H cal D Q v x ≤ 2 * cal.pEdge D Q := by
  dsimp [unionProb]
  have hp0 := cal.pEdge_nonneg D Q
  have hq0 := inspProb_nonneg H cal D Q v x
  have hqp := inspProb_le_pEdge H cal D Q v x
  nlinarith

/-- Equivalence `(Assign → Bool) × (Assign → Bool) ≃ (Assign → Bool × Bool)`. -/
def pairFnEquiv (Assign : Type) :
    ((Assign → Bool) × (Assign → Bool)) ≃ (Assign → Bool × Bool) where
  toFun sr x := (sr.1 x, sr.2 x)
  invFun f := (fun x => (f x).1, fun x => (f x).2)
  left_inv sr := by ext <;> rfl
  right_inv f := by ext <;> rfl

/-- Coordinatewise coupled distribution on `Assign → Bool × Bool`. -/
noncomputable def coupledPairDist (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res) :
    FinDist (Assign → Bool × Bool) :=
  prodDist fun x =>
    (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prod
      (FinDist.bernoulli (inspProb H cal D Q v x)
        (inspProb_nonneg H cal D Q v x) (inspProb_le_one H cal hD hDQ v x))

lemma sampleProdInsp_prob_eq (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res)
    (sr : (Assign → Bool) × (Assign → Bool)) :
    ((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v)).prob sr =
      (coupledPairDist H cal hD hDQ v).prob (pairFnEquiv Assign sr) := by
  simp only [FinDist.prod_prob, sampleDist, constBernoulliProd, inspDist, bernoulliProd,
    coupledPairDist, prodDist_prob, pairFnEquiv, Equiv.coe_fn_mk]
  rw [← Finset.prod_mul_distrib]

lemma sampleProdInsp_probOf_eq (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res)
    (E : Set ((Assign → Bool) × (Assign → Bool))) :
    ((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v)).probOf E =
      (coupledPairDist H cal hD hDQ v).probOf ((pairFnEquiv Assign).symm ⁻¹' E) := by
  classical
  have h1 : (coupledPairDist H cal hD hDQ v).probOf ((pairFnEquiv Assign).symm ⁻¹' E) =
      (FinDist.mapEquiv (pairFnEquiv Assign).symm (coupledPairDist H cal hD hDQ v)).probOf E :=
    (FinDist.mapEquiv_probOf (pairFnEquiv Assign).symm (coupledPairDist H cal hD hDQ v) E).symm
  rw [h1]
  unfold FinDist.probOf
  refine Finset.sum_congr rfl fun sr _ => ?_
  by_cases hsr : sr ∈ E
  · simp only [hsr, ↓reduceIte, FinDist.mapEquiv_prob, Equiv.symm_symm]
    exact sampleProdInsp_prob_eq H cal hD hDQ v sr
  · simp [hsr]

/-- Exact pushforward law of the union sample `s || r` under `sampleDist × inspDist`. -/
lemma probOf_unionSample_eq (H : MatchingHostSpec Res Assign) (cal : MetaCalendar)
    {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q) (v : Res) (E : Set (Assign → Bool)) :
    ((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v)).probOf
        {sr | unionSample sr.1 sr.2 ∈ E} =
      (bernoulliProd (unionProb H cal D Q v)
        (unionProb_nonneg H cal hD hDQ v) (unionProb_le_one H cal hD hDQ v)).probOf E := by
  classical
  have hmap := FinDist.map_probOf ((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v))
    (fun sr => unionSample sr.1 sr.2) E
  rw [show {sr : (Assign → Bool) × (Assign → Bool) | unionSample sr.1 sr.2 ∈ E} =
      (fun sr => unionSample sr.1 sr.2) ⁻¹' E from rfl, ← hmap]
  suffices hdist :
      ∀ u : Assign → Bool,
        (((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v)).map
          (fun sr => unionSample sr.1 sr.2)).prob u =
        (bernoulliProd (unionProb H cal D Q v)
          (unionProb_nonneg H cal hD hDQ v) (unionProb_le_one H cal hD hDQ v)).prob u by
    unfold FinDist.probOf
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [hdist u]
  intro u
  dsimp only [FinDist.map]
  rw [Finset.sum_filter]
  let d_pair := coupledPairDist H cal hD hDQ v
  have hrew :
      (∑ sr : (Assign → Bool) × (Assign → Bool),
          if unionSample sr.1 sr.2 = u then
            ((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v)).prob sr
          else 0) =
        ∑ f : Assign → Bool × Bool,
          if (∀ x : Assign, ((f x).1 || (f x).2) = u x) then d_pair.prob f else 0 := by
    refine Fintype.sum_equiv (pairFnEquiv Assign) _ _ fun sr => ?_
    have heq : (unionSample sr.1 sr.2 = u) ↔
        ∀ x : Assign, (((pairFnEquiv Assign sr) x).1 || ((pairFnEquiv Assign sr) x).2) = u x := by
      constructor
      · intro h x; exact congrFun h x
      · intro h; funext x; exact h x
    by_cases h : unionSample sr.1 sr.2 = u
    · rw [ite_eq_left_iff.2 (fun hn => absurd h hn),
        ite_eq_left_iff.2 (fun hn => absurd (heq.1 h) hn)]
      exact sampleProdInsp_prob_eq H cal hD hDQ v sr
    · rw [ite_eq_right_iff.2 (fun hn => absurd hn h),
        ite_eq_right_iff.2 (fun hn => absurd (heq.2 hn) h)]
  rw [hrew]
  have hprod_term : ∀ f : Assign → Bool × Bool,
      (if (∀ x : Assign, ((f x).1 || (f x).2) = u x) then d_pair.prob f else 0) =
        ∏ x : Assign,
          if ((f x).1 || (f x).2) = u x then
            (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prob (f x).1 *
            (FinDist.bernoulli (inspProb H cal D Q v x)
              (inspProb_nonneg H cal D Q v x) (inspProb_le_one H cal hD hDQ v x)).prob (f x).2
          else 0 := by
    intro f
    by_cases hall : ∀ x : Assign, ((f x).1 || (f x).2) = u x
    · rw [ite_eq_left_iff.2 (fun hn => absurd hall hn)]
      dsimp [d_pair, coupledPairDist, prodDist]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [ite_eq_left_iff.2 (fun hn => absurd (hall x) hn)]
    · rw [ite_eq_right_iff.2 (fun hn => absurd hn hall)]
      push Not at hall
      rcases hall with ⟨x₀, hx₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ x₀)
        (ite_eq_right_iff.2 (fun hn => absurd hn hx₀))
  simp_rw [hprod_term]
  have hps := (Fintype.prod_sum fun x (p : Bool × Bool) =>
    if (p.1 || p.2) = u x then
      (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prob p.1 *
      (FinDist.bernoulli (inspProb H cal D Q v x)
        (inspProb_nonneg H cal D Q v x) (inspProb_le_one H cal hD hDQ v x)).prob p.2
    else 0).symm
  rw [hps]
  dsimp [bernoulliProd, prodDist]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, FinDist.bernoulli_prob_true, FinDist.bernoulli_prob_false]
  cases u x
  · simp; dsimp [unionProb]; ring
  · simp; dsimp [unionProb]; ring

end InspectionSpace

section SamplingTails

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Good1 tail: fewer than `(13 / 16) * d` inspected roots at job `v` has probability
`≤ exp (- d / 448)`. -/
lemma probOf_inspCount_lt_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (H : MatchingHostSpec Res Assign) {v : Res}
    (hdeg : (7 / 8 : ℝ) * (Q : ℝ) ≤ (H.resDeg v : ℝ)) :
    (inspDist H cal hD hDQ v).probOf
        {r | (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) <
          (13 / 16 : ℝ) * (cal.d D : ℝ)} ≤
      Real.exp (- (cal.d D : ℝ) / 448) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hDQ)
  let X : Assign → (Assign → Bool) → ℝ := fun x r => cond (r x) (1 : ℝ) 0
  have hind : MutuallyIndepVars (inspDist H cal hD hDQ v) (H.assignsAt v) X := by
    dsimp [inspDist, bernoulliProd]
    exact MutuallyIndepVars.of_coords _ (H.assignsAt v) (fun _ b => cond b (1 : ℝ) 0)
  have hmean : (7 / 8 : ℝ) * (cal.d D : ℝ) ≤
      ∑ x ∈ H.assignsAt v, (inspDist H cal hD hDQ v).expect (X x) := by
    have hterm : ∀ x ∈ H.assignsAt v,
        (inspDist H cal hD hDQ v).expect (X x) = cal.pEdge D Q := by
      intro x hx
      dsimp [inspDist, X]
      rw [expect_boolIndicator_bernoulliProd]
      simp [inspProb, hx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hmul : (7 / 8 : ℝ) * (Q : ℝ) * cal.pEdge D Q ≤
        ((H.assignsAt v).card : ℝ) * cal.pEdge D Q :=
      mul_le_mul_of_nonneg_right hdeg (cal.pEdge_nonneg D Q)
    have hsimp : (7 / 8 : ℝ) * (Q : ℝ) * cal.pEdge D Q = (7 / 8 : ℝ) * (cal.d D : ℝ) := by
      dsimp [MetaCalendar.pEdge]; field_simp [hQ_pos.ne']
    linarith
  have hch := chernoff_lower_le (inspDist H cal hD hDQ v) (H.assignsAt v) hind
    (fun _ _ r => by dsimp [X]; cases r _ <;> norm_num)
    (fun _ _ r => by dsimp [X]; cases r _ <;> norm_num)
    hmean (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num : (1 / 14 : ℝ) ≤ 1)
  have hsub :
      {r : Assign → Bool | (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) <
          (13 / 16 : ℝ) * (cal.d D : ℝ)} ⊆
        {r : Assign → Bool | ∑ x ∈ H.assignsAt v, X x r ≤
          (1 - (1 / 14 : ℝ)) * ((7 / 8 : ℝ) * (cal.d D : ℝ))} := by
    intro r hr
    have heq : ∑ x ∈ H.assignsAt v, X x r =
        (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) :=
      boolCount_eq_card (H.assignsAt v) r
    have hthr : (1 - (1 / 14 : ℝ)) * ((7 / 8 : ℝ) * (cal.d D : ℝ)) =
        (13 / 16 : ℝ) * (cal.d D : ℝ) := by ring
    change ∑ x ∈ H.assignsAt v, X x r ≤ _
    rw [heq, hthr]
    exact le_of_lt hr
  have hexp : - (1 / 14 : ℝ) ^ 2 * ((7 / 8 : ℝ) * (cal.d D : ℝ)) / 2 =
      - (cal.d D : ℝ) / 448 := by ring
  rw [hexp] at hch
  exact ((inspDist H cal hD hDQ v).probOf_mono hsub).trans hch

/-- Good2 tail: more than `d / 32` coincidences `s x = true ∧ r x = true` at job `v`
has probability `≤ exp (- d / 192)` once `cal.d D * 64 ≤ Q`. -/
lemma probOf_coinc_gt_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (h64 : 64 * cal.d D ≤ Q)
    (H : MatchingHostSpec Res Assign) {v : Res} (hdeg_le : H.resDeg v ≤ Q) :
    ((sampleDist cal hD hDQ).prod (inspDist H cal hD hDQ v)).probOf
        {sr | (cal.d D : ℝ) / 32 <
          (((H.assignsAt v).filter (fun x => sr.1 x = true ∧ sr.2 x = true)).card : ℝ)} ≤
      Real.exp (- (cal.d D : ℝ) / 192) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hDQ)
  rw [sampleProdInsp_probOf_eq]
  let μ := coupledPairDist H cal hD hDQ v
  let X : Assign → (Assign → Bool × Bool) → ℝ := fun x f => cond ((f x).1 && (f x).2) (1 : ℝ) 0
  have hind : MutuallyIndepVars μ (H.assignsAt v) X := by
    dsimp [μ, coupledPairDist]
    exact MutuallyIndepVars.of_coords
      (fun x => (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prod
        (FinDist.bernoulli (inspProb H cal D Q v x)
          (inspProb_nonneg H cal D Q v x) (inspProb_le_one H cal hD hDQ v x)))
      (H.assignsAt v) (fun _ (p : Bool × Bool) => cond (p.1 && p.2) (1 : ℝ) 0)
  have hmean : ∑ x ∈ H.assignsAt v, μ.expect (X x) ≤ (cal.d D : ℝ) / 64 := by
    have hterm : ∀ x ∈ H.assignsAt v, μ.expect (X x) = cal.pEdge D Q ^ 2 := by
      intro x hx
      dsimp [μ, coupledPairDist, X]
      rw [prodDist_expect_coord
        (d := fun x => (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q) (cal.pEdge_le_one hD hDQ)).prod
          (FinDist.bernoulli (inspProb H cal D Q v x)
            (inspProb_nonneg H cal D Q v x) (inspProb_le_one H cal hD hDQ v x)))
        x (fun (p : Bool × Bool) => cond (p.1 && p.2) (1 : ℝ) 0)]
      unfold FinDist.expect
      rw [Fintype.sum_prod_type]
      simp [inspProb, hx, sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hdeg_r : ((H.assignsAt v).card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hdeg_le
    have h64_r : (64 : ℝ) * (cal.d D : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h64
    calc
      ((H.assignsAt v).card : ℝ) * cal.pEdge D Q ^ 2
          ≤ (Q : ℝ) * cal.pEdge D Q ^ 2 :=
        mul_le_mul_of_nonneg_right hdeg_r (sq_nonneg _)
      _ = (cal.d D : ℝ) * ((cal.d D : ℝ) / (Q : ℝ)) := by
        dsimp [MetaCalendar.pEdge]; field_simp [hQ_pos.ne']
      _ ≤ (cal.d D : ℝ) * (1 / 64 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [div_le_iff₀ hQ_pos]; linarith
      _ = (cal.d D : ℝ) / 64 := by ring
  have hch := chernoff_upper_le_one μ (H.assignsAt v) hind
    (fun _ _ f => by dsimp [X]; cases (f _).1 <;> cases (f _).2 <;> norm_num)
    (fun _ _ f => by dsimp [X]; cases (f _).1 <;> cases (f _).2 <;> norm_num)
    hmean (by positivity) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
  have hsub :
      (pairFnEquiv Assign).symm ⁻¹'
        {sr | (cal.d D : ℝ) / 32 <
          (((H.assignsAt v).filter (fun x => sr.1 x = true ∧ sr.2 x = true)).card : ℝ)} ⊆
      {f | (1 + (1 : ℝ)) * ((cal.d D : ℝ) / 64) ≤ ∑ x ∈ H.assignsAt v, X x f} := by
    intro f hf
    change (1 + (1 : ℝ)) * ((cal.d D : ℝ) / 64) ≤ ∑ x ∈ H.assignsAt v, X x f
    have hsum_eq : ∑ x ∈ H.assignsAt v, X x f =
        (((H.assignsAt v).filter (fun x => (f x).1 = true ∧ (f x).2 = true)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [X]
      cases (f x).1 <;> cases (f x).2 <;> simp
    rw [hsum_eq]
    have hthr : (1 + (1 : ℝ)) * ((cal.d D : ℝ) / 64) = (cal.d D : ℝ) / 32 := by ring
    rw [hthr]
    exact le_of_lt hf
  have hexp : - (1 : ℝ) ^ 2 * ((cal.d D : ℝ) / 64) / 3 = - (cal.d D : ℝ) / 192 := by ring
  rw [hexp] at hch
  exact (μ.probOf_mono hsub).trans hch

/-- Good4a single-resource tail: for a non-job resource `w ∉ H.targets`,
`Pr(resDegIn H (sampleFinset s) w > (1 - 3 a / 4) d) ≤ exp (- c_a * d)` where `a = 1 - α⁻¹`. -/
lemma probOf_nonJobDeg_gt_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (H : MatchingHostSpec Res Assign) {α : ℝ} (hα : 1 < α)
    (hQ : Q = Nat.ceil (α * (D : ℝ)))
    {w : Res} (hw_deg : H.resDeg w ≤ D) :
    let a : ℝ := 1 - α⁻¹
    let δ : ℝ := a / (4 * (1 - a))
    (sampleDist cal hD hDQ).probOf
        {s | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} ≤
      Real.exp (- (δ ^ 2 / (2 + δ)) * ((1 - a) * (cal.d D : ℝ))) := by
  classical
  intro a δ
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hDQ)
  have h1ma : 1 - a = α⁻¹ := by dsimp [a]; ring
  have h1ma_pos : 0 < 1 - a := by rw [h1ma]; exact inv_pos.2 hα_pos
  have ha_pos : 0 < a := by
    dsimp [a]
    have hinv : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    linarith
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  let X : Assign → (Assign → Bool) → ℝ := fun x s => cond (s x) (1 : ℝ) 0
  have hind : MutuallyIndepVars (sampleDist cal hD hDQ) (H.assignsAt w) X := by
    dsimp [sampleDist, constBernoulliProd]
    exact MutuallyIndepVars.of_coords _ (H.assignsAt w) (fun _ b => cond b (1 : ℝ) 0)
  have hDQ_inv : (D : ℝ) / (Q : ℝ) ≤ 1 - a := by
    rw [h1ma, div_le_iff₀ hQ_pos]
    have hQ_ge : α * (D : ℝ) ≤ (Q : ℝ) := by rw [hQ]; exact Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_left hQ_ge (inv_nonneg.2 hα_pos.le)
    have hsimp : α⁻¹ * (α * (D : ℝ)) = (D : ℝ) := by field_simp [hα_pos.ne']
    linarith
  have hmean : ∑ x ∈ H.assignsAt w, (sampleDist cal hD hDQ).expect (X x) ≤
      (1 - a) * (cal.d D : ℝ) := by
    have hterm : ∀ x ∈ H.assignsAt w, (sampleDist cal hD hDQ).expect (X x) = cal.pEdge D Q := by
      intro x _
      dsimp [sampleDist, constBernoulliProd, X]
      simpa [bernoulliProd] using expect_boolIndicator_bernoulliProd
        (fun _ : Assign => cal.pEdge D Q) (fun _ => cal.pEdge_nonneg D Q)
        (fun _ => cal.pEdge_le_one hD hDQ) x
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hdeg_r : ((H.assignsAt w).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hw_deg
    calc
      ((H.assignsAt w).card : ℝ) * cal.pEdge D Q
          ≤ (D : ℝ) * cal.pEdge D Q := mul_le_mul_of_nonneg_right hdeg_r (cal.pEdge_nonneg D Q)
      _ = ((D : ℝ) / (Q : ℝ)) * (cal.d D : ℝ) := by dsimp [MetaCalendar.pEdge]; ring
      _ ≤ (1 - a) * (cal.d D : ℝ) := mul_le_mul_of_nonneg_right hDQ_inv (Nat.cast_nonneg _)
  have hch := chernoff_upper_le (sampleDist cal hD hDQ) (H.assignsAt w) hind
    (fun _ _ s => by dsimp [X]; cases s _ <;> norm_num)
    (fun _ _ s => by dsimp [X]; cases s _ <;> norm_num)
    hmean (by positivity) hδ0
  have hsub :
      {s : Assign → Bool | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} ⊆
        {s : Assign → Bool | (1 + δ) * ((1 - a) * (cal.d D : ℝ)) ≤ ∑ x ∈ H.assignsAt w, X x s} := by
    intro s hs
    have hdeg_eq : (resDegIn H (sampleFinset s) w : ℝ) = ∑ x ∈ H.assignsAt w, X x s := by
      have hfilt_eq :
          (sampleFinset s).filter (fun x => w ∈ H.res x) =
            (H.assignsAt w).filter (fun x => s x = true) := by
        ext x
        simp only [sampleFinset, MatchingHostSpec.assignsAt, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact and_comm
      dsimp [resDegIn]
      rw [hfilt_eq]
      exact (boolCount_eq_card (H.assignsAt w) s).symm
    have hthr : (1 + δ) * ((1 - a) * (cal.d D : ℝ)) = (1 - 3 * a / 4) * (cal.d D : ℝ) := by
      dsimp [δ]
      field_simp [h1ma_pos.ne']
      ring
    change (1 + δ) * ((1 - a) * (cal.d D : ℝ)) ≤ ∑ x ∈ H.assignsAt w, X x s
    rw [hthr, ← hdeg_eq]
    exact le_of_lt hs
  exact ((sampleDist cal hD hDQ).probOf_mono hsub).trans hch

/-- Predicate that `s` contains `b` rank-`j` conflicts at `x` with pairwise disjoint sampled petals. -/
def HasDisjointSampledPetals (H : MatchingHostSpec Res Assign) (x : Assign) (j b : ℕ)
    (s : Assign → Bool) : Prop :=
  ∃ F : Finset (Finset Assign), F.card = b ∧
    (∀ C ∈ F, C ∈ H.conflictsOfSize j ∧ x ∈ C ∧ C.erase x ⊆ sampleFinset s) ∧
    (F : Set (Finset Assign)).PairwiseDisjoint (fun C => C.erase x)

/-- Good4b unordered-family bound: for fixed `x`, `3 ≤ j ≤ ℓ`, and `b = ⌊4 m_j⌋ + 1`,
`Pr(HasDisjointSampledPetals H x j b s) ≤ (3 / 4) ^ b` (and `0` when `Λ j = 0`). -/
lemma probOf_disjointSampledPetals_le (cal : MetaCalendar) {D Q : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (H : MatchingHostSpec Res Assign) {α : ℝ} (hα : 1 < α)
    (hQ : Q = Nat.ceil (α * (D : ℝ)))
    {j : ℕ} (hj3 : 3 ≤ j) {Λj : ℝ} (hΛj_nn : 0 ≤ Λj)
    {x : Assign} (hpin : (H.pinDeg j {x} : ℝ) ≤ Λj * (Q : ℝ) * (D : ℝ) ^ (j - 2)) :
    let m_j : ℝ := Λj * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1)
    let b : ℕ := Nat.floor (4 * m_j) + 1
    (sampleDist cal hD hDQ).probOf {s | HasDisjointSampledPetals H x j b s} ≤
      if Λj = 0 then 0 else (3 / 4 : ℝ) ^ b := by
  classical
  intro m_j b
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hDQ)
  have hb_pos : 0 < b := Nat.succ_pos _
  by_cases hΛ0 : Λj = 0
  · rw [ite_eq_left_iff.2 (fun hn => absurd hΛ0 hn)]
    rw [hΛ0, zero_mul, zero_mul] at hpin
    have hpin0 : H.pinDeg j {x} = 0 := by
      have : (H.pinDeg j {x} : ℝ) ≤ 0 := hpin
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hempty : {s : Assign → Bool | HasDisjointSampledPetals H x j b s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨F, hFcard, hFmem, _⟩
      have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
      rcases hFne with ⟨C, hCF⟩
      have hC := hFmem C hCF
      have hpos : 0 < H.pinDeg j {x} :=
        Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC.1, Finset.singleton_subset_iff.2 hC.2.1⟩⟩
      omega
    rw [hempty, FinDist.probOf_empty]
  · rw [ite_eq_right_iff.2 (fun hn => absurd hn hΛ0)]
    let μ := sampleDist (Assign := Assign) cal hD hDQ
    let Cand := (H.conflictsOfSize j).filter (fun C => ({x} : Finset Assign) ⊆ C)
    let DisjTuples : Finset (Fin b → Finset Assign) :=
      Finset.univ.filter fun f =>
        (∀ i, f i ∈ Cand) ∧ Function.Injective f ∧
        Pairwise fun i₁ i₂ => Disjoint ((f i₁).erase x) ((f i₂).erase x)
    let N_ord : (Assign → Bool) → ℝ := fun s =>
      ∑ f ∈ DisjTuples, FinDist.ind {s' : Assign → Bool | ∀ i, (f i).erase x ⊆ sampleFinset s'} s
    have hN_nn : ∀ s, 0 ≤ N_ord s := fun s =>
      Finset.sum_nonneg fun _ _ => FinDist.ind_nonneg _ s
    -- Deterministic lower bound: `HasDisjointSampledPetals → b ! ≤ N_ord s`
    have hsub : {s | HasDisjointSampledPetals H x j b s} ⊆
        {s | (b.factorial : ℝ) ≤ N_ord s} := by
      intro s hs
      rcases hs with ⟨F, hFcard, hFmem, hFdisj⟩
      have heqF : Fintype.card {C // C ∈ F} = b := by rw [Fintype.card_coe, hFcard]
      let eq0 : Fin b ≃ {C // C ∈ F} := (Fintype.equivFinOfCardEq heqF).symm
      let toF : Equiv.Perm (Fin b) → (Fin b → Finset Assign) := fun π i => (eq0 (π i)).1
      have htoF_inj : Function.Injective toF := by
        intro π₁ π₂ heq
        ext i
        have hi : (eq0 (π₁ i)).1 = (eq0 (π₂ i)).1 := congrFun heq i
        have hi' : eq0 (π₁ i) = eq0 (π₂ i) := Subtype.ext hi
        exact congrArg Fin.val (eq0.injective hi')
      have htoF_mem : ∀ π : Equiv.Perm (Fin b),
          toF π ∈ DisjTuples.filter (fun f => ∀ i, (f i).erase x ⊆ sampleFinset s) := by
        intro π
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · intro i
          have hCi := hFmem (eq0 (π i)).1 (eq0 (π i)).2
          exact Finset.mem_filter.2 ⟨hCi.1, Finset.singleton_subset_iff.2 hCi.2.1⟩
        · intro i₁ i₂ h
          exact π.injective (eq0.injective (Subtype.ext h))
        · intro i₁ i₂ hne
          have hneF : (eq0 (π i₁)).1 ≠ (eq0 (π i₂)).1 := fun h =>
            hne (π.injective (eq0.injective (Subtype.ext h)))
          exact hFdisj (Finset.mem_coe.2 (eq0 (π i₁)).2) (Finset.mem_coe.2 (eq0 (π i₂)).2) hneF
        · intro i
          exact (hFmem (eq0 (π i)).1 (eq0 (π i)).2).2.2
      have hcard_le :
          b.factorial ≤ (DisjTuples.filter (fun f => ∀ i, (f i).erase x ⊆ sampleFinset s)).card := by
        calc
          b.factorial = Fintype.card (Equiv.Perm (Fin b)) := by rw [Fintype.card_perm, Fintype.card_fin]
          _ ≤ (DisjTuples.filter (fun f => ∀ i, (f i).erase x ⊆ sampleFinset s)).card := by
            have h := Finset.card_le_card_of_injOn
              (s := (Finset.univ : Finset (Equiv.Perm (Fin b))))
              (t := DisjTuples.filter (fun f => ∀ i, (f i).erase x ⊆ sampleFinset s))
              toF (fun π _ => Finset.mem_coe.2 (htoF_mem π))
              (fun π₁ _ π₂ _ h => htoF_inj h)
            simpa using h
      have hNord_eq :
          N_ord s = ((DisjTuples.filter (fun f => ∀ i, (f i).erase x ⊆ sampleFinset s)).card : ℝ) := by
        dsimp [N_ord]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : ∀ i, (f i).erase x ⊆ sampleFinset s <;> simp [FinDist.ind, hf]
      change (b.factorial : ℝ) ≤ N_ord s
      rw [hNord_eq]
      exact_mod_cast hcard_le
    -- Expectation upper bound `E[N_ord] ≤ m_j ^ b`
    have hExp : μ.expect N_ord ≤ m_j ^ b := by
      rw [μ.expect_sum]
      have hterm : ∀ f ∈ DisjTuples,
          μ.expect (FinDist.ind {s' : Assign → Bool | ∀ i, (f i).erase x ⊆ sampleFinset s'}) =
            (cal.pEdge D Q ^ (j - 1)) ^ b := by
        intro f hf
        rcases Finset.mem_filter.1 hf with ⟨_, hfcand, _, hfdisj⟩
        rw [μ.expect_ind]
        let U_f : Finset Assign := Finset.univ.biUnion (fun i => (f i).erase x)
        have hEqEv :
            {s' : Assign → Bool | ∀ i, (f i).erase x ⊆ sampleFinset s'} =
              {s' : Assign → Bool | ∀ u ∈ U_f, s' u = true} := by
          ext s'
          simp only [Set.mem_ofPred_eq, U_f, Finset.mem_biUnion, Finset.mem_univ, true_and,
            forall_exists_index]
          constructor
          · intro h u i hui
            exact (Finset.mem_filter.1 (h i hui)).2
          · intro h i u hui
            exact Finset.mem_filter.2 ⟨Finset.mem_univ u, h u i hui⟩
        rw [hEqEv]
        have hU_card : U_f.card = b * (j - 1) := by
          dsimp [U_f]
          rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hfdisj hne)]
          have hpet : ∀ i : Fin b, ((f i).erase x).card = j - 1 := by
            intro i
            rcases Finset.mem_filter.1 (hfcand i) with ⟨hCj, hxC⟩
            have hcardj : (f i).card = j := (Finset.mem_filter.1 hCj).2
            rw [Finset.card_erase_of_mem (Finset.singleton_subset_iff.1 hxC), hcardj]
          simp [hpet]
        have hcompl := prodDist_probOf_not_all_true
          (fun _ : Assign => FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q)
            (cal.pEdge_le_one hD hDQ)) U_f
        have hEqCompl :
            {s' : Assign → Bool | ¬ ∀ u ∈ U_f, s' u = true} =
              ({s' : Assign → Bool | ∀ u ∈ U_f, s' u = true})ᶜ := rfl
        rw [hEqCompl, FinDist.probOf_compl] at hcompl
        have hprod_p :
            ∏ _u ∈ U_f, (FinDist.bernoulli (cal.pEdge D Q) (cal.pEdge_nonneg D Q)
              (cal.pEdge_le_one hD hDQ)).prob true = cal.pEdge D Q ^ U_f.card := by
          simp
        rw [hprod_p, hU_card, mul_comm, pow_mul] at hcompl
        dsimp [μ, sampleDist, constBernoulliProd]
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hDisj_card : DisjTuples.card ≤ Cand.card ^ b := by
        let toFun : {f // f ∈ DisjTuples} → (Fin b → {C // C ∈ Cand}) :=
          fun f i => ⟨f.1 i, (Finset.mem_filter.1 f.2).2.1 i⟩
        have hinj : Function.Injective toFun := by
          intro f₁ f₂ h
          apply Subtype.ext
          funext i
          exact congrArg Subtype.val (congrFun h i)
        calc
          DisjTuples.card = Fintype.card {f // f ∈ DisjTuples} := (Fintype.card_coe _).symm
          _ ≤ Fintype.card (Fin b → {C // C ∈ Cand}) := Fintype.card_le_of_injective toFun hinj
          _ = Cand.card ^ b := by simp
      have hDQ_inv : (D : ℝ) / (Q : ℝ) ≤ α⁻¹ := by
        rw [div_le_iff₀ hQ_pos]
        have hQ_ge : α * (D : ℝ) ≤ (Q : ℝ) := by rw [hQ]; exact Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_left hQ_ge (inv_nonneg.2 hα_pos.le)
        have hsimp : α⁻¹ * (α * (D : ℝ)) = (D : ℝ) := by field_simp [hα_pos.ne']
        linarith
      have hbase_le : (Cand.card : ℝ) * cal.pEdge D Q ^ (j - 1) ≤ m_j := by
        have hjm : j - 1 = (j - 2) + 1 := by omega
        calc
          (Cand.card : ℝ) * cal.pEdge D Q ^ (j - 1)
              ≤ (Λj * (Q : ℝ) * (D : ℝ) ^ (j - 2)) * cal.pEdge D Q ^ (j - 1) :=
            mul_le_mul_of_nonneg_right hpin (pow_nonneg (cal.pEdge_nonneg D Q) _)
          _ = Λj * ((D : ℝ) / (Q : ℝ)) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1) := by
            dsimp [MetaCalendar.pEdge]
            rw [div_pow, hjm, pow_succ (Q : ℝ) (j - 2), div_pow]
            field_simp [hQ_pos.ne']
          _ ≤ Λj * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1) := by
            gcongr
          _ = m_j := rfl
      calc
        (DisjTuples.card : ℝ) * (cal.pEdge D Q ^ (j - 1)) ^ b
            ≤ (Cand.card : ℝ) ^ b * (cal.pEdge D Q ^ (j - 1)) ^ b :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hDisj_card)
            (pow_nonneg (pow_nonneg (cal.pEdge_nonneg D Q) _) _)
        _ = ((Cand.card : ℝ) * cal.pEdge D Q ^ (j - 1)) ^ b := (mul_pow _ _ _).symm
        _ ≤ m_j ^ b := pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (cal.pEdge_nonneg D Q) _)) hbase_le b
    -- Apply Markov + `pow_div_factorial_le_exp_div_pow` + `e / 4 ≤ 3 / 4`
    have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos b)
    have hmk := probOf_ge_le_expect_div μ N_ord hN_nn hfac_pos
    have hm_nn : 0 ≤ m_j := by dsimp [m_j]; positivity
    have hstirl := pow_div_factorial_le_exp_div_pow hm_nn hb_pos
    have h4m_lt : 4 * m_j < (b : ℝ) := by
      dsimp [b]; push_cast; exact Nat.lt_floor_add_one (4 * m_j)
    have he_lt3 : Real.exp 1 ≤ 3 := by
      have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 6 : ℝ)); linarith
      have hprod : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 6 : ℝ)).le
        linarith
      have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h2 6
        _ ≤ 3 := by norm_num
    have hbase_34 : Real.exp 1 * m_j / (b : ℝ) ≤ 3 / 4 := by
      have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb_pos
      rw [div_le_iff₀ hb_pos_r]
      nlinarith
    calc
      μ.probOf {s | HasDisjointSampledPetals H x j b s}
          ≤ μ.probOf {s | (b.factorial : ℝ) ≤ N_ord s} := μ.probOf_mono hsub
      _ ≤ μ.expect N_ord / (b.factorial : ℝ) := hmk
      _ ≤ m_j ^ b / (b.factorial : ℝ) := div_le_div_of_nonneg_right hExp hfac_pos.le
      _ ≤ (Real.exp 1 * m_j / (b : ℝ)) ^ b := hstirl
      _ ≤ (3 / 4 : ℝ) ^ b := pow_le_pow_left₀ (by positivity) hbase_34 b

end SamplingTails

section ConditionalNibble

variable {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]

/-- Fixed-host conditional nibble lower bound on a single surviving root `x`:
under `Good4`, `Pr(root x passes all resource & virtual conflict tests | s, r) ≥ safeDensity α s ΛStar`. -/
lemma cond_root_success_ge_safeDensity (cal : MetaCalendar) {D Q : ℕ}
    (hKd : cal.K ≤ cal.d D) (hd2 : 2 ≤ cal.d D)
    {H : MatchingHostSpec Res Assign} (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {α : ℝ} (hα : 1 < α) {Λ : ℕ → ℝ} {ΛStar : ℝ}
    (hSafe : H.SatisfiesSafeHypotheses cal.hp D Q α Λ ΛStar)
    {v : Res} {s r : Assign → Bool} {S : Finset Assign} (hS : S ⊆ sampleFinset s)
    {x : Assign} (hx : x ∈ survRoots H cal v s r)
    (hres_cap : ∀ w ∈ (H.res x).erase v,
      (resDegIn H S w : ℝ) ≤ (1 - 3 * (1 - α⁻¹) / 4) * (cal.d D : ℝ))
    (hconf_cap : ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
      (((virtConfs H S x).filter (fun C => C.card = j)).card : ℝ) ≤
        4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1)))
    (hmarg : ∀ y ∈ S,
      (nibbleCondDist H H.conflicts cal hKd S).probOf
        {rk | y ∈ nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R} =
        cal.τ / (cal.d D : ℝ))
    (hloc : ∀ y ∈ S,
      EventDependsOn
        {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
          y ∈ nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R}
        (childSupp H cal S y)) :
    let μ_rk := nibbleCondDist H H.conflicts cal hKd S
    let M_of := fun rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) =>
      nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R
    let E_root : Set (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) :=
      {rk | (∀ w ∈ (H.res x).erase v, ∀ y ∈ S.filter (fun y => w ∈ H.res y), y ∉ M_of rk) ∧
            (∀ C ∈ virtConfs H S x, ∃ y ∈ C.erase x, y ∉ M_of rk)}
    safeDensity α cal.hp.s ΛStar ≤ μ_rk.probOf E_root := by
  classical
  intro μ_rk M_of E_root
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) := Nat.cast_pos.2 (by omega)
  let a : ℝ := 1 - α⁻¹
  have ha_pos : 0 < a := by dsimp [a]; linarith [inv_lt_one_of_one_lt₀ hα]
  have ha_lt1 : a < 1 := by dsimp [a]; linarith [inv_pos.2 hα_pos]
  -- Index all resource & virtual-conflict test events via `Sum Res (Finset Assign)`
  let idx : Finset (Res ⊕ Finset Assign) :=
    ((H.res x).erase v).image Sum.inl ∪ (virtConfs H S x).image Sum.inr
  let ev : (Res ⊕ Finset Assign) → Set (Assign → Option (Fin cal.R) × (Fin cal.R → Bool))
    | Sum.inl w => {rk | ∀ y ∈ S.filter (fun y => w ∈ H.res y), y ∉ M_of rk}
    | Sum.inr C => {rk | ∃ y ∈ C.erase x, y ∉ M_of rk}
  let supp : (Res ⊕ Finset Assign) → Finset Assign
    | Sum.inl w => resGroupSupp H cal S w
    | Sum.inr C => confGroupSupp H cal S x C
  have hE_eq : E_root = ⋂ g ∈ idx, ev g := by
    ext rk
    simp only [E_root, idx, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hres, hconf⟩ g (⟨w, hw, rfl⟩ | ⟨C, hC, rfl⟩)
      · exact hres w hw
      · exact hconf C hC
    · intro hall
      exact ⟨fun w hw => hall (Sum.inl w) (Or.inl ⟨w, hw, rfl⟩),
        fun C hC => hall (Sum.inr C) (Or.inr ⟨C, hC, rfl⟩)⟩
  have hev_dep : ∀ g ∈ idx, EventDependsOn (ev g) (supp g) := by
    intro g hg
    rcases Finset.mem_union.1 hg with hres | hconf
    · rcases Finset.mem_image.1 hres with ⟨w, _, rfl⟩
      have heq : ev (Sum.inl w) =
          ⋂ y ∈ S.filter (fun y => w ∈ H.res y), ({rk | y ∈ M_of rk})ᶜ := by
        ext rk; simp [ev]
      rw [heq]
      exact eventDependsOn_biInter _ _ (fun y => childSupp H cal S y) fun y hy =>
        eventDependsOn_compl (hloc y (Finset.mem_filter.1 hy).1)
    · rcases Finset.mem_image.1 hconf with ⟨C, hC, rfl⟩
      have hCsub : C.erase x ⊆ S := (Finset.mem_filter.1 hC).2.2
      have heq : ev (Sum.inr C) = (⋂ y ∈ C.erase x, {rk | y ∈ M_of rk})ᶜ := by
        ext rk; simp [ev]
      rw [heq]
      exact eventDependsOn_compl (eventDependsOn_biInter _ _ (fun y => childSupp H cal S y)
        fun y hy => hloc y (hCsub hy))
  have hdisj_idx : (idx : Set (Res ⊕ Finset Assign)).PairwiseDisjoint supp := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (supp g₁) (supp g₂)
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hg₁) with h1 | h1 <;>
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hg₂) with h2 | h2
    · rcases Finset.mem_image.1 h1 with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨w₂, hw₂, rfl⟩
      exact disjoint_resGroupSupp hS hx hw₁ hw₂ (fun h => hne (congrArg Sum.inl h))
    · rcases Finset.mem_image.1 h1 with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨C, hC, rfl⟩
      dsimp [supp, confGroupSupp]
      rw [Finset.disjoint_biUnion_right]
      intro y hy
      exact disjoint_resGroupSupp_childSupp hS hx hw hC hy
    · rcases Finset.mem_image.1 h1 with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨w, hw, rfl⟩
      dsimp [supp, confGroupSupp]
      rw [Finset.disjoint_biUnion_left]
      intro y hy
      exact (disjoint_resGroupSupp_childSupp hS hx hw hC hy).symm
    · rcases Finset.mem_image.1 h1 with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨C₂, hC₂, rfl⟩
      exact disjoint_confGroupSupp_same_root hS hx hC₁ hC₂ (fun h => hne (congrArg Sum.inr h))
  -- Factor `μ_rk.probOf E_root` into resource product × conflict product
  have hfactor :
      μ_rk.probOf E_root =
        (∏ w ∈ (H.res x).erase v, μ_rk.probOf (ev (Sum.inl w))) *
        (∏ C ∈ virtConfs H S x, μ_rk.probOf (ev (Sum.inr C))) := by
    rw [hE_eq]
    dsimp [μ_rk, nibbleCondDist]
    rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ idx ev supp hev_dep hdisj_idx]
    have hdisj_sides :
        Disjoint (((H.res x).erase v).image Sum.inl) ((virtConfs H S x).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨_, _, h⟩
      cases h
    dsimp [idx]
    rw [Finset.prod_union hdisj_sides,
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
  -- Resource factor lower bound: `∏ w, Pr(ev (inl w)) ≥ (a / 2) ^ (s - 1)`
  have hres_prod :
      ((a / 2) ^ (cal.hp.s - 1)) ≤ ∏ w ∈ (H.res x).erase v, μ_rk.probOf (ev (Sum.inl w)) := by
    have hterm : ∀ w ∈ (H.res x).erase v, a / 2 ≤ μ_rk.probOf (ev (Sum.inl w)) := by
      intro w hw
      have heq : ev (Sum.inl w) =
          ⋂ y ∈ S.filter (fun y => w ∈ H.res y), ({rk | y ∈ M_of rk})ᶜ := by
        ext rk; simp [ev]
      rw [heq]
      have hunion := μ_rk.one_sub_sum_le_probOf_biInter_compl (S.filter (fun y => w ∈ H.res y))
        (fun y => {rk | y ∈ M_of rk})
      have hsum_eq :
          ∑ y ∈ S.filter (fun y => w ∈ H.res y), μ_rk.probOf {rk | y ∈ M_of rk} =
            (resDegIn H S w : ℝ) * (cal.τ / (cal.d D : ℝ)) := by
        have hcongr : ∀ y ∈ S.filter (fun y => w ∈ H.res y),
            μ_rk.probOf {rk | y ∈ M_of rk} = cal.τ / (cal.d D : ℝ) := fun y hy =>
          hmarg y (Finset.mem_filter.1 hy).1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [hsum_eq] at hunion
      have hcap := hres_cap w hw
      have hτ_pos := cal.τ_pos
      have hτ_lt1 := cal.τ_lt_one
      have hprod_le :
          (resDegIn H S w : ℝ) * (cal.τ / (cal.d D : ℝ)) ≤ (1 - 3 * a / 4) * cal.τ := by
        have h1 : (resDegIn H S w : ℝ) * (cal.τ / (cal.d D : ℝ)) ≤
            ((1 - 3 * a / 4) * (cal.d D : ℝ)) * (cal.τ / (cal.d D : ℝ)) :=
          mul_le_mul_of_nonneg_right hcap (div_nonneg hτ_pos.le hd_pos.le)
        have h2 : ((1 - 3 * a / 4) * (cal.d D : ℝ)) * (cal.τ / (cal.d D : ℝ)) =
            (1 - 3 * a / 4) * cal.τ := by field_simp [hd_pos.ne']
        linarith
      have h13a_nn : 0 ≤ 1 - 3 * a / 4 := by linarith
      nlinarith
    have hcard_er : ((H.res x).erase v).card ≤ cal.hp.s - 1 := by
      have hvx : v ∈ H.res x := (Finset.mem_filter.1 (survRoots_spec hS hx).1).2
      rw [Finset.card_erase_of_mem hvx]
      exact Nat.sub_le_sub_right (hHyp.H1_size x).2 1
    have ha2_le1 : a / 2 ≤ 1 := by linarith
    calc
      (a / 2) ^ (cal.hp.s - 1) ≤ (a / 2) ^ ((H.res x).erase v).card :=
        pow_le_pow_of_le_one (by positivity) ha2_le1 hcard_er
      _ = ∏ _w ∈ (H.res x).erase v, (a / 2) := (Finset.prod_const _).symm
      _ ≤ ∏ w ∈ (H.res x).erase v, μ_rk.probOf (ev (Sum.inl w)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm
  -- Conflict factor lower bound: `∏ C, Pr(ev (inr C)) ≥ exp (- 10 * ΛStar)`
  have hconf_prod :
      Real.exp (- 10 * ΛStar) ≤ ∏ C ∈ virtConfs H S x, μ_rk.probOf (ev (Sum.inr C)) := by
    have hterm_C : ∀ C ∈ virtConfs H S x,
        Real.exp (- 2 * (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1)) ≤
          μ_rk.probOf (ev (Sum.inr C)) := by
      intro C hC
      rcases Finset.mem_filter.1 hC with ⟨hCm, hxC, hCer_S⟩
      have hC_ge3 : 3 ≤ C.card := by
        have h2 := (hHyp.C1_matching C hCm).2.1
        by_contra hlt
        have h2eq : C.card = 2 := by omega
        have hmem2 : C ∈ H.conflictsOfSize 2 := Finset.mem_filter.2 ⟨hCm, h2eq⟩
        rw [hSafe.hC2_empty] at hmem2
        exact Finset.notMem_empty C hmem2
      have hdisj_ch : (C.erase x : Set Assign).PairwiseDisjoint (childSupp H cal S) :=
        fun y₁ hy₁ y₂ hy₂ hne =>
          disjoint_childSupp_same_conf hS hx hC (Finset.mem_coe.1 hy₁) (Finset.mem_coe.1 hy₂) hne
      have heq_ev : ev (Sum.inr C) = (⋂ y ∈ C.erase x, {rk | y ∈ M_of rk})ᶜ := by
        ext rk; simp [ev]
      rw [heq_ev, μ_rk.probOf_compl]
      dsimp [μ_rk, nibbleCondDist]
      rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ (C.erase x)
        (fun y => {rk | y ∈ M_of rk}) (childSupp H cal S)
        (fun y hy => hloc y (hCer_S hy)) hdisj_ch]
      have hprod_eq :
          ∏ y ∈ C.erase x, (nibbleCondDist H H.conflicts cal hKd S).probOf {rk | y ∈ M_of rk} =
            (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) := by
        have hcongr : ∀ y ∈ C.erase x,
            (nibbleCondDist H H.conflicts cal hKd S).probOf {rk | y ∈ M_of rk} =
              cal.τ / (cal.d D : ℝ) := fun y hy => hmarg y (hCer_S hy)
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem hxC]
      dsimp only [nibbleCondDist] at hprod_eq
      rw [hprod_eq]
      have hτd_nn : 0 ≤ cal.τ / (cal.d D : ℝ) := div_nonneg cal.τ_pos.le hd_pos.le
      have hτd_half : cal.τ / (cal.d D : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hd_pos]
        have hd2_r : (2 : ℝ) ≤ (cal.d D : ℝ) := by exact_mod_cast hd2
        linarith [cal.τ_lt_one]
      have hpow_half : (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) ≤ 1 / 2 := by
        calc
          (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) ≤ (cal.τ / (cal.d D : ℝ)) ^ 1 :=
            pow_le_pow_of_le_one hτd_nn (hτd_half.trans (by norm_num)) (by omega)
          _ = cal.τ / (cal.d D : ℝ) := pow_one _
          _ ≤ 1 / 2 := hτd_half
      exact exp_neg_two_mul_le_one_sub (pow_nonneg hτd_nn _) hpow_half
    have hsum_exp :
        ∑ C ∈ virtConfs H S x, (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) ≤ 4 * ΛStar := by
      have hpart :
          virtConfs H S x ⊆
            (Finset.Icc 3 cal.hp.ℓ).biUnion (fun j => (virtConfs H S x).filter (fun C => C.card = j)) := by
        intro C hC
        have hCm : C ∈ H.conflicts := (Finset.mem_filter.1 hC).1
        have hsz := (hHyp.C1_matching C hCm).2
        have hge3 : 3 ≤ C.card := by
          by_contra hlt
          have h2eq : C.card = 2 := by omega
          have hmem2 : C ∈ H.conflictsOfSize 2 := Finset.mem_filter.2 ⟨hCm, h2eq⟩
          rw [hSafe.hC2_empty] at hmem2
          exact Finset.notMem_empty C hmem2
        exact Finset.mem_biUnion.2 ⟨C.card, Finset.mem_Icc.2 ⟨hge3, hsz.2⟩,
          Finset.mem_filter.2 ⟨hC, rfl⟩⟩
      have hpw :
          (Finset.Icc 3 cal.hp.ℓ : Set ℕ).PairwiseDisjoint
            (fun j => (virtConfs H S x).filter (fun C => C.card = j)) := by
        intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro C h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      have hsum_le :
          ∑ C ∈ virtConfs H S x, (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) ≤
            ∑ j ∈ Finset.Icc 3 cal.hp.ℓ,
              ∑ C ∈ (virtConfs H S x).filter (fun C => C.card = j),
                (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) := by
        rw [← Finset.sum_biUnion hpw]
        exact Finset.sum_le_sum_of_subset_of_nonneg hpart
          (fun _ _ _ => pow_nonneg (div_nonneg cal.τ_pos.le hd_pos.le) _)
      have hrank : ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
          ∑ C ∈ (virtConfs H S x).filter (fun C => C.card = j),
              (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) ≤
            4 * (Λ j * (α⁻¹) ^ (j - 2)) := by
        intro j hj
        have hcongr : ∀ C ∈ (virtConfs H S x).filter (fun C => C.card = j),
            (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1) = (cal.τ / (cal.d D : ℝ)) ^ (j - 1) :=
          fun C hC => by rw [(Finset.mem_filter.1 hC).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hτ_le1 : cal.τ / (cal.d D : ℝ) ≤ 1 / (cal.d D : ℝ) :=
          div_le_div_of_nonneg_right cal.τ_lt_one.le hd_pos.le
        have hpow_le : (cal.τ / (cal.d D : ℝ)) ^ (j - 1) ≤ 1 / (cal.d D : ℝ) ^ (j - 1) := by
          calc
            (cal.τ / (cal.d D : ℝ)) ^ (j - 1) ≤ (1 / (cal.d D : ℝ)) ^ (j - 1) :=
              pow_le_pow_left₀ (div_nonneg cal.τ_pos.le hd_pos.le) hτ_le1 _
            _ = 1 / (cal.d D : ℝ) ^ (j - 1) := by rw [one_div_pow]
        calc
          (((virtConfs H S x).filter (fun C => C.card = j)).card : ℝ) *
              (cal.τ / (cal.d D : ℝ)) ^ (j - 1)
              ≤ (4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1))) *
                (1 / (cal.d D : ℝ) ^ (j - 1)) :=
            mul_le_mul (hconf_cap j hj) hpow_le
              (pow_nonneg (div_nonneg cal.τ_pos.le hd_pos.le) _)
              (by
                have hΛj := hSafe.hΛ_nonneg j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
                positivity)
          _ = 4 * (Λ j * (α⁻¹) ^ (j - 2)) := by field_simp [hd_pos.ne']
      calc
        ∑ C ∈ virtConfs H S x, (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1)
            ≤ ∑ j ∈ Finset.Icc 3 cal.hp.ℓ, 4 * (Λ j * (α⁻¹) ^ (j - 2)) :=
          hsum_le.trans (Finset.sum_le_sum hrank)
        _ = 4 * ∑ j ∈ Finset.Icc 3 cal.hp.ℓ, Λ j * (α⁻¹) ^ (j - 2) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ΛStar := mul_le_mul_of_nonneg_left hSafe.hΛ_sum (by norm_num)
    calc
      Real.exp (- 10 * ΛStar)
          ≤ Real.exp (- 2 * ∑ C ∈ virtConfs H S x, (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1)) := by
            refine Real.exp_le_exp.2 ?_
            linarith [hSafe.hΛStar_nonneg]
      _ = ∏ C ∈ virtConfs H S x, Real.exp (- 2 * (cal.τ / (cal.d D : ℝ)) ^ (C.card - 1)) := by
            rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ C ∈ virtConfs H S x, μ_rk.probOf (ev (Sum.inr C)) :=
            Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm_C
  rw [hfactor]
  dsimp [safeDensity]
  exact mul_le_mul hres_prod hconf_prod (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ => FinDist.probOf_nonneg _ _)

/-- Conditional Chernoff tail on the surviving virtual-inspection roots for a fixed good
sample/inspection pair `(s, r)`. -/
private lemma partC_cond_good_le (cal : MetaCalendar) {D Q : ℕ}
    (hKd : cal.K ≤ cal.d D) (hd2 : 2 ≤ cal.d D)
    (hd_half_r : (1 / 2 : ℝ) * (D : ℝ) ^ cal.ν ≤ (cal.d D : ℝ))
    {H : MatchingHostSpec Res Assign} (hHyp : H.SatisfiesHypotheses cal.hp D Q)
    {α : ℝ} (hα : 1 < α) {Λ : ℕ → ℝ} {ΛStar : ℝ}
    (hSafe : H.SatisfiesSafeHypotheses cal.hp D Q α Λ ΛStar)
    {v : Res} {s r : Assign → Bool} {S : Finset Assign}
    (hS_sub : S ⊆ sampleFinset s)
    (hRsurv_card : (3 / 4 : ℝ) * (cal.d D : ℝ) ≤ ((survRoots H cal v s r).card : ℝ))
    (hres_all : ∀ w ∈ (H.assignsAt v).biUnion (fun x => (H.res x).erase v),
      (resDegIn H (sampleFinset s) w : ℝ) ≤ (1 - 3 * (1 - α⁻¹) / 4) * (cal.d D : ℝ))
    (hpet_all : ∀ x ∈ H.assignsAt v, ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
      ¬ HasDisjointSampledPetals H x j
        (Nat.floor (4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1))) + 1) s)
    (hmarg : ∀ y ∈ S, (nibbleCondDist H H.conflicts cal hKd S).probOf
      {rk | y ∈ nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R} =
      cal.τ / (cal.d D : ℝ))
    (hloc : ∀ y ∈ S, EventDependsOn
      {rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool) |
        y ∈ nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R}
      (incAssignBall H H.conflicts S y cal.t)) :
    (nibbleCondDist H H.conflicts cal hKd S).probOf
      {rk | H.IsConflictFree (nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R) ∧
        (((H.safeChoices (nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R) v).filter
          (fun x => r x = true)).card : ℝ) <
          safeDensity α cal.hp.s ΛStar * (cal.d D : ℝ) / 3} ≤
      Real.exp (- ((25 / 432 : ℝ) * safeDensity α cal.hp.s ΛStar) * (D : ℝ) ^ cal.ν) := by
  classical
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) := Nat.cast_pos.2 (by omega)
  let hStar : ℝ := safeDensity α cal.hp.s ΛStar
  have hhStar_pos : 0 < hStar := by
    dsimp [hStar, safeDensity]
    exact mul_pos (pow_pos (by linarith [inv_lt_one_of_one_lt₀ hα]) _) (Real.exp_pos _)
  let Rsurv := survRoots H cal v s r
  let μ_rk := nibbleCondDist H H.conflicts cal hKd S
  let M_of := fun (rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) =>
    nibbleMatching H H.conflicts S (fun z => (rk z).1) (fun z => (rk z).2) cal.R
  let E_root : Assign → Set (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) := fun x =>
    {rk | (∀ w ∈ (H.res x).erase v, ∀ y ∈ S.filter (fun y => w ∈ H.res y), y ∉ M_of rk) ∧
          (∀ C ∈ virtConfs H S x, ∃ y ∈ C.erase x, y ∉ M_of rk)}
  let X : Assign → (Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) → ℝ :=
    fun x rk => FinDist.ind (E_root x) rk
  have hX_dep : ∀ x ∈ Rsurv, CFJM.ProbTools.DependsOn (X x) (rootSupp H cal v S x) := by
    intro x _
    rw [← eventDependsOn_iff_ind]
    have heq_root : E_root x =
        (⋂ w ∈ (H.res x).erase v, ⋂ y ∈ S.filter (fun y => w ∈ H.res y), ({rk | y ∈ M_of rk})ᶜ) ∩
        (⋂ C ∈ virtConfs H S x, (⋂ y ∈ C.erase x, {rk | y ∈ M_of rk})ᶜ) := by
      ext rk
      simp only [E_root, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      push Not
      rfl
    rw [heq_root]
    refine eventDependsOn_inter ?_ ?_
    · exact eventDependsOn_biInter _ _ (resGroupSupp H cal S) fun w _ =>
        eventDependsOn_biInter _ _ (childSupp H cal S) fun y hy =>
          eventDependsOn_compl (hloc y (Finset.mem_filter.1 hy).1)
    · exact eventDependsOn_biInter _ _ (confGroupSupp H cal S x) fun C hC =>
        eventDependsOn_compl (eventDependsOn_biInter _ _ (childSupp H cal S) fun y hy =>
          hloc y ((Finset.mem_filter.1 hC).2.2 hy))
  have hind_X : MutuallyIndepVars μ_rk Rsurv X :=
    MutuallyIndepVars.of_disjoint_supports _ Rsurv X (rootSupp H cal v S) hX_dep
      (fun x₁ hx₁ x₂ hx₂ hne =>
        disjoint_rootSupp hS_sub (Finset.mem_coe.1 hx₁) (Finset.mem_coe.1 hx₂) hne)
  have hmean_X : (3 / 4 : ℝ) * hStar * (cal.d D : ℝ) ≤ ∑ x ∈ Rsurv, μ_rk.expect (X x) := by
    have hterm : ∀ x ∈ Rsurv, hStar ≤ μ_rk.expect (X x) := by
      intro x hx
      rw [FinDist.expect_ind]
      have hxv : x ∈ H.assignsAt v := (survRoots_spec hS_sub hx).1
      have hres_cap : ∀ w ∈ (H.res x).erase v,
          (resDegIn H S w : ℝ) ≤ (1 - 3 * (1 - α⁻¹) / 4) * (cal.d D : ℝ) := by
        intro w hw
        have hw_nj : w ∈ (H.assignsAt v).biUnion (fun x => (H.res x).erase v) :=
          Finset.mem_biUnion.2 ⟨x, hxv, hw⟩
        have hmono : resDegIn H S w ≤ resDegIn H (sampleFinset s) w :=
          Finset.card_le_card (Finset.filter_subset_filter _ hS_sub)
        exact (Nat.cast_le.2 hmono).trans (hres_all w hw_nj)
      have hconf_cap : ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
          (((virtConfs H S x).filter (fun C => C.card = j)).card : ℝ) ≤
            4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1)) := by
        intro j hj
        let F_j := (virtConfs H S x).filter (fun C => C.card = j)
        have hlt_b : F_j.card <
            Nat.floor (4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1))) + 1 := by
          by_contra hge
          push Not at hge
          obtain ⟨Fsub, hFsub_le, hFsub_card⟩ := Finset.exists_subset_card_eq hge
          apply hpet_all x hxv j hj
          refine ⟨Fsub, hFsub_card, ?_, ?_⟩
          · intro C hCF
            have hC := Finset.mem_filter.1 (hFsub_le hCF)
            have hCv := Finset.mem_filter.1 hC.1
            exact ⟨Finset.mem_filter.2 ⟨hCv.1, hC.2⟩, hCv.2.1, hCv.2.2.trans hS_sub⟩
          · intro C₁ hC₁ C₂ hC₂ hne
            exact virtConfs_disjoint_petals hS_sub hx
              (Finset.mem_filter.1 (hFsub_le (Finset.mem_coe.1 hC₁))).1
              (Finset.mem_filter.1 (hFsub_le (Finset.mem_coe.1 hC₂))).1 hne
        have hle_fl : F_j.card ≤
            Nat.floor (4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1))) :=
          Nat.lt_succ_iff.1 hlt_b
        have hm_nn : 0 ≤ 4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1)) := by
          have hΛj := hSafe.hΛ_nonneg j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
          positivity
        exact (Nat.cast_le.2 hle_fl).trans (Nat.floor_le hm_nn)
      exact cond_root_success_ge_safeDensity cal hKd hd2 hHyp hα hSafe hS_sub hx
        hres_cap hconf_cap hmarg hloc
    calc
      (3 / 4 : ℝ) * hStar * (cal.d D : ℝ)
          = ((3 / 4 : ℝ) * (cal.d D : ℝ)) * hStar := by ring
      _ ≤ (Rsurv.card : ℝ) * hStar := mul_le_mul_of_nonneg_right hRsurv_card hhStar_pos.le
      _ = ∑ _x ∈ Rsurv, hStar := by simp
      _ ≤ ∑ x ∈ Rsurv, μ_rk.expect (X x) := Finset.sum_le_sum hterm
  have hch := chernoff_lower_le μ_rk Rsurv hind_X
    (fun x _ rk => FinDist.ind_nonneg _ rk) (fun x _ rk => FinDist.ind_le_one _ rk)
    hmean_X (by positivity) (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num : (5 / 9 : ℝ) ≤ 1)
  have hsub_ev :
      {rk | H.IsConflictFree (M_of rk) ∧
        (((H.safeChoices (M_of rk) v).filter (fun x => r x = true)).card : ℝ) <
          hStar * (cal.d D : ℝ) / 3} ⊆
      {rk | ∑ x ∈ Rsurv, X x rk ≤ (1 - (5 / 9 : ℝ)) * ((3 / 4 : ℝ) * hStar * (cal.d D : ℝ))} := by
    intro rk ⟨hCF, hlt⟩
    have hX_le_N : ∑ x ∈ Rsurv, X x rk ≤
        (((H.safeChoices (M_of rk) v).filter (fun x => r x = true)).card : ℝ) := by
      have hsum_card : ∑ x ∈ Rsurv, X x rk =
          ((Rsurv.filter (fun x => rk ∈ E_root x)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [X]
        by_cases h : rk ∈ E_root x <;> simp [FinDist.ind, h]
      rw [hsum_card]
      have hsub_fin : Rsurv.filter (fun x => rk ∈ E_root x) ⊆
          (H.safeChoices (M_of rk) v).filter (fun x => r x = true) := by
        intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxR, hxk⟩
        have hsp := survRoots_spec hS_sub hxR
        have hM_sub_S : M_of rk ⊆ S := Finset.filter_subset _ _
        exact Finset.mem_filter.2
          ⟨mem_safeChoices_of_root_tests hM_sub_S hCF hsp.1 hxk.1 hxk.2, hsp.2.1⟩
      exact_mod_cast Finset.card_le_card hsub_fin
    have hthr : (1 - (5 / 9 : ℝ)) * ((3 / 4 : ℝ) * hStar * (cal.d D : ℝ)) =
        hStar * (cal.d D : ℝ) / 3 := by ring
    change ∑ x ∈ Rsurv, X x rk ≤ _
    rw [hthr]
    exact hX_le_N.trans hlt.le
  have hexp_cmp :
      Real.exp (- (5 / 9 : ℝ) ^ 2 * ((3 / 4 : ℝ) * hStar * (cal.d D : ℝ)) / 2) ≤
        Real.exp (- ((25 / 432 : ℝ) * hStar) * (D : ℝ) ^ cal.ν) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : - (5 / 9 : ℝ) ^ 2 * ((3 / 4 : ℝ) * hStar * (cal.d D : ℝ)) / 2 =
        - (25 / 216 : ℝ) * hStar * (cal.d D : ℝ) := by ring
    rw [h1]
    nlinarith [hd_half_r, hhStar_pos]
  exact ((μ_rk.probOf_mono hsub_ev).trans hch).trans hexp_cmp

end ConditionalNibble

section MainPartC

/-- **Theorem 1(c) (Rank-independent safe original choices, Eq. `(1.3)`)**:
Given `pruning : PruningPkg`, `nibble : NibblePkg`, `cal : MetaCalendar`, and fixed
`(α, Λ, ΛStar, σ)` satisfying `1 < α`, `0 ≤ ΛStar`, `0 < σ ≤ safeDensity α s ΛStar / 64`,
there exist a positive exponent `κ_safe > 0` and uniform threshold `D_safe : ℕ` proving `(1.3)`. -/
theorem exists_D_safe_partC (pruning : PruningPkg) (nibble : NibblePkg) (cal : MetaCalendar)
    (α : ℝ) (Λ : ℕ → ℝ) (ΛStar σ : ℝ)
    (hα : 1 < α) (_hΛStar : 0 ≤ ΛStar) (_hσ0 : 0 < σ)
    (hσ : σ ≤ safeDensity α cal.hp.s ΛStar / 64) :
    ∃ (κ_safe : ℝ) (D_safe : ℕ), 0 < κ_safe ∧ 1 ≤ D_safe ∧
      ∀ (D Q : ℕ) (_hD : D_safe ≤ D)
        {Res Assign : Type} [Fintype Res] [DecidableEq Res] [Fintype Assign] [DecidableEq Assign]
        (H : MatchingHostSpec Res Assign) (hHyp : H.SatisfiesHypotheses cal.hp D Q)
        (hD1 : 1 ≤ D) (hKd : cal.K ≤ cal.d D)
        (proc : NibbleProcess cal D Q hD1 hHyp.H1_Q_ge hKd H),
        letI := proc.instF
        let μ := prodDist proc.dist
        let M_R : (∀ x, proc.Tape x) → Finset Assign := fun ω =>
          nibbleMatching H (augConflicts H cal.hp D) (prunedSet H cal D (proc.tapeSample ω))
            (proc.tapeRaw ω) (proc.tapeKeep ω) cal.R
        H.IsOneJob →
        H.SatisfiesSafeHypotheses cal.hp D Q α Λ ΛStar →
        ∀ v ∈ H.targets, (7 / 8 : ℝ) * (Q : ℝ) ≤ (H.resDeg v : ℝ) →
          μ.probOf {ω | ((H.safeChoices (M_R ω) v).card : ℝ) < 4 * σ * (Q : ℝ)} ≤
            Real.exp (- (D : ℝ) ^ κ_safe) := by
  classical
  -- Unpack fixed-host law and Case-2 union-sample circuit tail
  obtain ⟨D_law, hD_law_pos, hKd_law, hLaw⟩ := nibble.fixed_host_law cal
  obtain ⟨κ_virt, hκ_virt_pos, D_virt, hD_virt_pos, hVirt⟩ := pruning.union_sample_circuit_tail cal
  -- Choose clean positive exponent `κ_safe = min(ν, κ_virt) / 2`
  let κ_safe : ℝ := min cal.ν κ_virt / 2
  have hκ_pos : 0 < κ_safe := div_pos (lt_min cal.ν_pos hκ_virt_pos) (by norm_num)
  have hκ_lt_ν : κ_safe < cal.ν := by
    have h1 : κ_safe ≤ cal.ν / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [cal.ν_pos]
  have hκ_lt_virt : κ_safe < κ_virt := by
    have h1 : κ_safe ≤ κ_virt / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hκ_lt_2ν : κ_safe < 2 * cal.ν := by linarith [cal.ν_pos]
  -- Useful constants depending only on `(cal, α, Λ, ΛStar)`
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  let a : ℝ := 1 - α⁻¹
  have ha_pos : 0 < a := by dsimp [a]; linarith [inv_lt_one_of_one_lt₀ hα]
  have h1ma_pos : 0 < 1 - a := by dsimp [a]; linarith [inv_pos.2 hα_pos]
  let hStar : ℝ := safeDensity α cal.hp.s ΛStar
  have hhStar_pos : 0 < hStar := by
    dsimp [hStar, safeDensity]
    exact mul_pos (pow_pos (by linarith) _) (Real.exp_pos _)
  -- Asymptotic thresholds for all 6 error terms (each bounded by `(1 / 10) * exp (- D ^ κ_safe)` so `8 / 5 * sum ≤ exp (- D ^ κ_safe)`)
  obtain ⟨D_d, hD_d_pos, hd_half⟩ := exists_cal_d_ge_half cal
  have h1mν_pos : 0 < 1 - cal.ν := sub_pos.2 cal.ν_lt_one
  obtain ⟨D_64, hD_64_pos, h64_rpow⟩ := exists_nat_rpow_ge h1mν_pos 64
  -- Term 1: Good1 (`exp (- d / 448)`)
  obtain ⟨D_t1, hD_t1_pos, ht1⟩ := exists_poly_mul_exp_neg_le_scaled
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 896)
    (by norm_num : (0 : ℝ) < 1 / 10) 0 hκ_pos hκ_lt_ν
  -- Term 2: Good2 (`exp (- d / 192)`)
  obtain ⟨D_t2, hD_t2_pos, ht2⟩ := exists_poly_mul_exp_neg_le_scaled
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 384)
    (by norm_num : (0 : ℝ) < 1 / 10) 0 hκ_pos hκ_lt_ν
  -- Term 3: Good3 (`exp (- D ^ κ_virt)`)
  obtain ⟨D_t3, hD_t3_pos, ht3⟩ := exists_poly_mul_exp_neg_le_scaled
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 10) 0 hκ_pos hκ_lt_virt
  -- Term 4: Good4a (non-job resources, `s * C₀ * D * exp (- c_a * d)`)
  let δ_a : ℝ := a / (4 * (1 - a))
  have hδ_a_pos : 0 < δ_a := div_pos ha_pos (by linarith)
  let c_a : ℝ := (δ_a ^ 2 / (2 + δ_a)) * (1 - a) / 2
  have hc_a_pos : 0 < c_a := by dsimp [c_a]; positivity
  let C_4a : ℝ := (cal.hp.s : ℝ) * cal.hp.C₀
  have hC_4a_pos : 0 < C_4a := by
    dsimp [C_4a]; have := cal.hp.hs; have := cal.hp.hC₀; positivity
  obtain ⟨D_t4a, hD_t4a_pos, ht4a⟩ := exists_poly_mul_exp_neg_le_scaled
    hC_4a_pos hc_a_pos (by norm_num : (0 : ℝ) < 1 / 10) 1 hκ_pos hκ_lt_ν
  -- Term 5: Good4b (rank-`j` disjoint petals, per rank `j ∈ Icc 3 ℓ`)
  have hrank_ex : ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
      ∃ D_j : ℕ, 1 ≤ D_j ∧ ∀ D : ℕ, D_j ≤ D →
        0 < Λ j →
        (cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ) *
          Real.exp (- (Real.log (4 / 3) * Λ j * (α⁻¹) ^ (cal.hp.ℓ - 2)) * (D : ℝ) ^ (2 * cal.ν)) ≤
          (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    intro j _
    by_cases hΛj : 0 < Λ j
    · have hC_4b : 0 < (cal.hp.ℓ : ℝ) * cal.hp.C₀ := by
        have := cal.hp.hℓ; have := cal.hp.hC₀; positivity
      have hc_4b : 0 < Real.log (4 / 3) * Λ j * (α⁻¹) ^ (cal.hp.ℓ - 2) := by
        have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
        positivity
      obtain ⟨D_j, hD_j_pos, hD_j⟩ := exists_poly_mul_exp_neg_le_scaled
        hC_4b hc_4b (by norm_num : (0 : ℝ) < 1 / 10) 1 hκ_pos hκ_lt_2ν
      exact ⟨D_j, hD_j_pos, fun D hD _ => by simpa [pow_one] using hD_j D hD⟩
    · exact ⟨1, le_rfl, fun _ _ hpos => absurd hpos hΛj⟩
  let D_rank : ℕ → ℕ := fun j =>
    if hj : j ∈ Finset.Icc 3 cal.hp.ℓ then (hrank_ex j hj).choose else 1
  let D_t4b : ℕ := max 1 ((Finset.Icc 3 cal.hp.ℓ).sup D_rank)
  -- Term 6: Conditional Chernoff (`exp (- (25 / 216) * hStar * d)`)
  have hc_cond : 0 < (25 / 432 : ℝ) * hStar := by positivity
  obtain ⟨D_t6, hD_t6_pos, ht6⟩ := exists_poly_mul_exp_neg_le_scaled
    (by norm_num : (0 : ℝ) < 1) hc_cond (by norm_num : (0 : ℝ) < 1 / 10) 0 hκ_pos hκ_lt_ν
  -- Combine all thresholds into `D_safe`
  let D_safe : ℕ :=
    max (max (max D_law D_virt) (max D_d D_64))
      (max (max (max D_t1 D_t2) (max D_t3 D_t4a)) (max D_t4b D_t6))
  have hD_safe_pos : 1 ≤ D_safe :=
    le_trans hD_law_pos (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨κ_safe, D_safe, hκ_pos, hD_safe_pos, ?_⟩
  intro D Q hD Res Assign _ _ _ _ H hHyp hD1 hKd proc
  let _ := proc.instF
  intro μ M_R hOneJob hSafe v hv hdeg
  -- Extract individual threshold inequalities
  have hD_law : D_law ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD_virt : D_virt ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD_d : D_d ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hD_64 : D_64 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hD_t1 : D_t1 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)))
  have hD_t2 : D_t2 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)))
  have hD_t3 : D_t3 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)))
  have hD_t4a : D_t4a ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)))
  have hD_t4b : D_t4b ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have hD_t6 : D_t6 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hHyp.H1_Q_ge)
  have hd_spec := hd_half D hD_d
  have hd_half_r : (1 / 2 : ℝ) * (D : ℝ) ^ cal.ν ≤ (cal.d D : ℝ) := hd_spec.1
  have hd2 : 2 ≤ cal.d D := hd_spec.2
  have hd_pos : (0 : ℝ) < (cal.d D : ℝ) := Nat.cast_pos.2 (by omega)
  have h64_le_Q : 64 * cal.d D ≤ Q := by
    have h1 : (64 : ℝ) ≤ (D : ℝ) ^ (1 - cal.ν) := h64_rpow D hD_64
    have h2 : (cal.d D : ℝ) ≤ (D : ℝ) ^ cal.ν := Nat.floor_le (by positivity)
    have h3 : (64 : ℝ) * (cal.d D : ℝ) ≤ (D : ℝ) := by
      have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hD_pos.le _)
      have hadd : (D : ℝ) ^ (1 - cal.ν) * (D : ℝ) ^ cal.ν = (D : ℝ) := by
        rw [← Real.rpow_add hD_pos]; simp
      linarith
    have hDQ : (D : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hHyp.H1_Q_ge
    exact_mod_cast h3.trans hDQ
  -- No partners: `augConflicts H cal.hp D = H.conflicts`
  have hno_part : ∀ j : ℕ, 2 ≤ j → j < cal.hp.ℓ → ∀ x y : Assign, x ≠ y →
      ((H.link j x ∩ H.link j y).card : ℝ) ≤ (D : ℝ) ^ ((j : ℝ) - cal.hp.β / 3) := by
    intro j hj2 hjl x y hne
    have h := hSafe.hno_partner (j + 1) (by omega) (by omega) x y hne
    simpa [Nat.add_sub_cancel] using h
  have haug_eq : augConflicts H cal.hp D = H.conflicts :=
    augConflicts_eq_of_no_partners H cal.hp D hno_part
  -- Step 1: Markov return on `(μ.prod ν_insp)`
  let ν_insp := inspDist H cal hD1 hHyp.H1_Q_ge v
  let BadSafe : Set (∀ x, proc.Tape x) :=
    {ω | ((H.safeChoices (M_R ω) v).card : ℝ) < 4 * σ * (Q : ℝ)}
  let N_insp : Finset Assign → (Assign → Bool) → ℕ := fun M r =>
    ((H.safeChoices M v).filter (fun x => r x = true)).card
  let BadJoint : Set ((∀ x, proc.Tape x) × (Assign → Bool)) :=
    {p | (N_insp (M_R p.1) p.2 : ℝ) < hStar * (cal.d D : ℝ) / 3}
  have hmarkov_ret :
      (5 / 8 : ℝ) * μ.probOf BadSafe ≤ (μ.prod ν_insp).probOf BadJoint := by
    rw [FinDist.prod_probOf_fubini]
    unfold FinDist.probOf
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hω : ω ∈ BadSafe
    · rw [ite_eq_left_iff.2 (fun hn => absurd hω hn)]
      have hsafe_lt : ((H.safeChoices (M_R ω) v).card : ℝ) < hStar * (Q : ℝ) / 8 := by
        have h1 : ((H.safeChoices (M_R ω) v).card : ℝ) < 4 * σ * (Q : ℝ) := hω
        have h2 : 4 * σ ≤ hStar / 16 := by dsimp [hStar]; linarith
        nlinarith
      have hexp_N :
          ν_insp.expect (fun r => (N_insp (M_R ω) r : ℝ)) =
            ((H.safeChoices (M_R ω) v).card : ℝ) * cal.pEdge D Q := by
        have hrew : (fun r => (N_insp (M_R ω) r : ℝ)) =
            fun r => ∑ x ∈ H.safeChoices (M_R ω) v, cond (r x) (1 : ℝ) 0 := by
          ext r; simp [N_insp]
        rw [hrew, ν_insp.expect_sum]
        have hterm : ∀ x ∈ H.safeChoices (M_R ω) v,
            ν_insp.expect (fun r => cond (r x) (1 : ℝ) 0) = cal.pEdge D Q := by
          intro x hx
          have hxv : x ∈ H.assignsAt v := (Finset.mem_filter.1 hx).1
          dsimp [ν_insp, inspDist]
          rw [expect_boolIndicator_bernoulliProd]
          simp [inspProb, hxv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hthr_pos : 0 < hStar * (cal.d D : ℝ) / 3 := by positivity
      have hmk := markov_nat_le ν_insp (fun r => N_insp (M_R ω) r) hthr_pos
      have hge_le : ν_insp.probOf {r | hStar * (cal.d D : ℝ) / 3 ≤ (N_insp (M_R ω) r : ℝ)} ≤ 3 / 8 := by
        have hexp_lt : ν_insp.expect (fun r => (N_insp (M_R ω) r : ℝ)) ≤ hStar * (cal.d D : ℝ) / 8 := by
          rw [hexp_N]
          have h1 := mul_le_mul_of_nonneg_right hsafe_lt.le (cal.pEdge_nonneg D Q)
          have h2 : hStar * (Q : ℝ) / 8 * cal.pEdge D Q = hStar * (cal.d D : ℝ) / 8 := by
            dsimp [MetaCalendar.pEdge]; field_simp [hQ_pos.ne']
          linarith
        calc
          ν_insp.probOf {r | hStar * (cal.d D : ℝ) / 3 ≤ (N_insp (M_R ω) r : ℝ)}
              ≤ ν_insp.expect (fun r => (N_insp (M_R ω) r : ℝ)) / (hStar * (cal.d D : ℝ) / 3) := hmk
          _ ≤ (hStar * (cal.d D : ℝ) / 8) / (hStar * (cal.d D : ℝ) / 3) :=
            div_le_div_of_nonneg_right hexp_lt hthr_pos.le
          _ = 3 / 8 := by field_simp [hhStar_pos.ne', hd_pos.ne']
      have hcompl_eq : {r | (ω, r) ∈ BadJoint} =
          ({r | hStar * (cal.d D : ℝ) / 3 ≤ (N_insp (M_R ω) r : ℝ)})ᶜ := by
        ext r; simp [BadJoint]
      have hge58 : (5 / 8 : ℝ) ≤ ν_insp.probOf {r | (ω, r) ∈ BadJoint} := by
        rw [hcompl_eq, ν_insp.probOf_compl]; linarith
      have hmul := mul_le_mul_of_nonneg_left hge58 (μ.nonneg ω)
      change (5 / 8 : ℝ) * μ.prob ω ≤ μ.prob ω * ν_insp.probOf {r | (ω, r) ∈ BadJoint}
      linarith [hmul]
    · rw [ite_eq_right_iff.2 (fun hn => absurd hn hω), mul_zero]
      exact mul_nonneg (μ.nonneg ω) (ν_insp.probOf_nonneg _)
  -- Step 2: Disintegrate `(μ.prod ν_insp).probOf BadJoint` via `proc.fubini_sample`
  let M_of_s := fun (s : Assign → Bool) (rk : Assign → Option (Fin cal.R) × (Fin cal.R → Bool)) =>
    nibbleMatching H H.conflicts (prunedSet H cal D s) (fun z => (rk z).1) (fun z => (rk z).2) cal.R
  have hfub_joint :
      (μ.prod ν_insp).probOf BadJoint =
        ∑ sr : (Assign → Bool) × (Assign → Bool),
          ((sampleDist cal hD1 hHyp.H1_Q_ge).prod ν_insp).prob sr *
            (nibbleCondDist H H.conflicts cal hKd (prunedSet H cal D sr.1)).probOf
              {rk | H.IsConflictFree (M_of_s sr.1 rk) ∧
                (N_insp (M_of_s sr.1 rk) sr.2 : ℝ) < hStar * (cal.d D : ℝ) / 3} := by
    rw [FinDist.prod_probOf_fubini]
    have hswap :
        ∑ ω : ∀ x, proc.Tape x, μ.prob ω * ν_insp.probOf {r | (ω, r) ∈ BadJoint} =
          ∑ r : Assign → Bool, ν_insp.prob r * μ.probOf {ω | (ω, r) ∈ BadJoint} := by
      unfold FinDist.probOf
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (ω, r) ∈ BadJoint
      · simp [h]; ring
      · simp [h]
    rw [hswap, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr_ev :
        {ω | (ω, r) ∈ BadJoint} =
          {ω | H.IsConflictFree (M_of_s (proc.tapeSample ω) (fun x => (proc.tapeRaw ω x, proc.tapeKeep ω x))) ∧
            (N_insp (M_of_s (proc.tapeSample ω) (fun x => (proc.tapeRaw ω x, proc.tapeKeep ω x))) r : ℝ) <
              hStar * (cal.d D : ℝ) / 3} := by
      ext ω
      have hMeq : M_R ω = M_of_s (proc.tapeSample ω) (fun x => (proc.tapeRaw ω x, proc.tapeKeep ω x)) := by
        dsimp [M_R, M_of_s]; rw [haug_eq]
      have hCF : H.IsConflictFree (M_R ω) := proc.M_conflictFree cal.R ω le_rfl
      simp only [BadJoint, Set.mem_ofPred_eq, ← hMeq, hCF, true_and]
    rw [hcongr_ev, proc.fubini_sample (fun s rk => H.IsConflictFree (M_of_s s rk) ∧
      (N_insp (M_of_s s rk) r : ℝ) < hStar * (cal.d D : ℝ) / 3)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [haug_eq, FinDist.prod_prob]
    ring
  -- Step 3: Define the 5 bad sampling events on `sr = (s, r)`
  let ν_s : FinDist (Assign → Bool) := sampleDist (Assign := Assign) cal hD1 hHyp.H1_Q_ge
  let ν_sr : FinDist ((Assign → Bool) × (Assign → Bool)) := ν_s.prod ν_insp
  let nonJobRes : Finset Res := (H.assignsAt v).biUnion (fun x => (H.res x).erase v)
  let m_of : ℕ → ℝ := fun j => Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1)
  let b_of : ℕ → ℕ := fun j => Nat.floor (4 * m_of j) + 1
  let Bad1 : Set ((Assign → Bool) × (Assign → Bool)) :=
    {sr | (((H.assignsAt v).filter (fun x => sr.2 x = true)).card : ℝ) <
      (13 / 16 : ℝ) * (cal.d D : ℝ)}
  let Bad2 : Set ((Assign → Bool) × (Assign → Bool)) :=
    {sr | (cal.d D : ℝ) / 32 <
      (((H.assignsAt v).filter (fun x => sr.1 x = true ∧ sr.2 x = true)).card : ℝ)}
  let Bad3 : Set ((Assign → Bool) × (Assign → Bool)) :=
    {sr | (cal.d D : ℝ) / 32 <
      ((virtCircuitBadRoots H cal.T' v (unionSample sr.1 sr.2)).card : ℝ)}
  let Bad4a : Set ((Assign → Bool) × (Assign → Bool)) :=
    {sr | ∃ w ∈ nonJobRes, (1 - 3 * a / 4) * (cal.d D : ℝ) <
      (resDegIn H (sampleFinset sr.1) w : ℝ)}
  let Bad4b : Set ((Assign → Bool) × (Assign → Bool)) :=
    {sr | ∃ x ∈ H.assignsAt v, ∃ j ∈ Finset.Icc 3 cal.hp.ℓ,
      HasDisjointSampledPetals H x j (b_of j) sr.1}
  let GoodSR : Set ((Assign → Bool) × (Assign → Bool)) :=
    (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4a ∪ Bad4b)ᶜ
  -- Step 4: Bound each of `Bad1`, `Bad2`, `Bad3`, `Bad4a`, `Bad4b` by `(1 / 10) * exp (- D ^ κ_safe)`
  have hBad1 : ν_sr.probOf Bad1 ≤ (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    have h1 := FinDist.prod_probOf_snd ν_s ν_insp
      {r | (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) <
        (13 / 16 : ℝ) * (cal.d D : ℝ)}
    have h2 : ν_sr.probOf Bad1 = ν_insp.probOf
        {r | (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) <
          (13 / 16 : ℝ) * (cal.d D : ℝ)} := h1
    rw [h2]
    have hch := probOf_inspCount_lt_le cal hD1 hHyp.H1_Q_ge H hdeg
    have hexp : Real.exp (- (cal.d D : ℝ) / 448) ≤ Real.exp (- (1 / 896 : ℝ) * (D : ℝ) ^ cal.ν) :=
      Real.exp_le_exp.2 (by linarith)
    have ht := ht1 D hD_t1
    rw [pow_zero, mul_one, one_mul] at ht
    exact hch.trans (hexp.trans ht)
  have hBad2 : ν_sr.probOf Bad2 ≤ (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    have hch := probOf_coinc_gt_le cal hD1 hHyp.H1_Q_ge h64_le_Q H (hHyp.H1_target_deg v hv).2
    have hexp : Real.exp (- (cal.d D : ℝ) / 192) ≤ Real.exp (- (1 / 384 : ℝ) * (D : ℝ) ^ cal.ν) :=
      Real.exp_le_exp.2 (by linarith)
    have ht := ht2 D hD_t2
    rw [pow_zero, mul_one, one_mul] at ht
    exact hch.trans (hexp.trans ht)
  have hBad3 : ν_sr.probOf Bad3 ≤ (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    have hpush := probOf_unionSample_eq H cal hD1 hHyp.H1_Q_ge v
      {u | (cal.d D : ℝ) / 32 < ((virtCircuitBadRoots H cal.T' v u).card : ℝ)}
    have htail := hVirt D Q hD_virt H hHyp hSafe.hC2_empty hno_part
      (unionProb H cal D Q v) (unionProb_nonneg H cal hD1 hHyp.H1_Q_ge v)
      (unionProb_le_one H cal hD1 hHyp.H1_Q_ge v) (unionProb_le_two_pEdge H cal D Q v) v
    have h3 : ν_sr.probOf Bad3 ≤ Real.exp (- (D : ℝ) ^ κ_virt) := by
      change ν_sr.probOf {sr | unionSample sr.1 sr.2 ∈
        {u | (cal.d D : ℝ) / 32 < ((virtCircuitBadRoots H cal.T' v u).card : ℝ)}} ≤ _
      rw [hpush]
      exact htail
    have ht := ht3 D hD_t3
    simp only [pow_zero, mul_one, one_mul, neg_mul] at ht
    exact h3.trans ht
  have hBad4a : ν_sr.probOf Bad4a ≤ (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    have hfst := FinDist.prod_probOf_fst (sampleDist cal hD1 hHyp.H1_Q_ge) ν_insp
      {s | ∃ w ∈ nonJobRes, (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)}
    have heq : ν_sr.probOf Bad4a = (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
        (⋃ w ∈ nonJobRes, {s | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)}) := by
      have hset : {s | ∃ w ∈ nonJobRes, (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} =
          ⋃ w ∈ nonJobRes, {s | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} := by
        ext s; simp
      rw [← hset]
      exact hfst
    rw [heq]
    have hsingle : ∀ w ∈ nonJobRes,
        (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
            {s | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} ≤
          Real.exp (- c_a * (D : ℝ) ^ cal.ν) := by
      intro w hw
      rcases Finset.mem_biUnion.1 hw with ⟨x, hxv, hwx⟩
      have hw_not_tgt : w ∉ H.targets := by
        intro hwt
        have hvx : v ∈ H.res x := (Finset.mem_filter.1 hxv).2
        rcases Finset.mem_erase.1 hwx with ⟨hwv, hwx'⟩
        have hcard1 := hOneJob x
        have hsub2 : ({v, w} : Finset Res) ⊆ (H.res x).filter (· ∈ H.targets) := by
          intro u hu
          rcases Finset.mem_insert.1 hu with rfl | hu'
          · exact Finset.mem_filter.2 ⟨hvx, hv⟩
          · rw [Finset.mem_singleton.1 hu']; exact Finset.mem_filter.2 ⟨hwx', hwt⟩
        have h2le : 2 ≤ ((H.res x).filter (· ∈ H.targets)).card :=
          (Finset.card_pair hwv.symm) ▸ Finset.card_le_card hsub2
        omega
      have hw_deg : H.resDeg w ≤ D := hHyp.H1_other_deg w hw_not_tgt
      have hch := probOf_nonJobDeg_gt_le cal hD1 hHyp.H1_Q_ge H hα hSafe.hQ hw_deg
      refine hch.trans (Real.exp_le_exp.2 ?_)
      have hc_eq : (δ_a ^ 2 / (2 + δ_a)) * (1 - a) = 2 * c_a := by dsimp [c_a]; ring
      have hmul_le : c_a * (D : ℝ) ^ cal.ν ≤ (δ_a ^ 2 / (2 + δ_a)) * ((1 - a) * (cal.d D : ℝ)) := by
        have h1 : 2 * c_a * ((1 / 2 : ℝ) * (D : ℝ) ^ cal.ν) ≤ 2 * c_a * (cal.d D : ℝ) :=
          mul_le_mul_of_nonneg_left hd_half_r (by positivity)
        have h2 : (δ_a ^ 2 / (2 + δ_a)) * ((1 - a) * (cal.d D : ℝ)) = 2 * c_a * (cal.d D : ℝ) := by
          rw [← mul_assoc, hc_eq]
        linarith
      linarith
    have hcard_nj : (nonJobRes.card : ℝ) ≤ C_4a * (D : ℝ) := by
      have hnat : nonJobRes.card ≤ (H.assignsAt v).card * cal.hp.s := by
        calc
          nonJobRes.card ≤ ∑ x ∈ H.assignsAt v, ((H.res x).erase v).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ H.assignsAt v, cal.hp.s :=
            Finset.sum_le_sum fun x _ => Finset.card_erase_le.trans (hHyp.H1_size x).2
          _ = (H.assignsAt v).card * cal.hp.s := by simp
      have hvQ : ((H.assignsAt v).card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hHyp.H1_target_deg v hv).2
      have hnat_r : (nonJobRes.card : ℝ) ≤ ((H.assignsAt v).card : ℝ) * (cal.hp.s : ℝ) := by
        exact_mod_cast hnat
      calc
        (nonJobRes.card : ℝ) ≤ (Q : ℝ) * (cal.hp.s : ℝ) :=
          hnat_r.trans (mul_le_mul_of_nonneg_right hvQ (Nat.cast_nonneg _))
        _ ≤ (cal.hp.C₀ * (D : ℝ)) * (cal.hp.s : ℝ) :=
          mul_le_mul_of_nonneg_right hHyp.H1_Q_le (Nat.cast_nonneg _)
        _ = C_4a * (D : ℝ) := by dsimp [C_4a]; ring
    have ht := ht4a D hD_t4a
    rw [pow_one] at ht
    calc
      (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
          (⋃ w ∈ nonJobRes, {s | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)})
          ≤ ∑ w ∈ nonJobRes, (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
              {s | (1 - 3 * a / 4) * (cal.d D : ℝ) < (resDegIn H (sampleFinset s) w : ℝ)} :=
        (sampleDist cal hD1 hHyp.H1_Q_ge).probOf_biUnion_le _ _
      _ ≤ ∑ _w ∈ nonJobRes, Real.exp (- c_a * (D : ℝ) ^ cal.ν) := Finset.sum_le_sum hsingle
      _ = (nonJobRes.card : ℝ) * Real.exp (- c_a * (D : ℝ) ^ cal.ν) := by simp
      _ ≤ (C_4a * (D : ℝ)) * Real.exp (- c_a * (D : ℝ) ^ cal.ν) :=
        mul_le_mul_of_nonneg_right hcard_nj (Real.exp_pos _).le
      _ ≤ (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := ht
  have hBad4b : ν_sr.probOf Bad4b ≤ (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    have hfst := FinDist.prod_probOf_fst (sampleDist cal hD1 hHyp.H1_Q_ge) ν_insp
      {s | ∃ x ∈ H.assignsAt v, ∃ j ∈ Finset.Icc 3 cal.hp.ℓ,
        HasDisjointSampledPetals H x j (b_of j) s}
    have hpair_eq :
        {s | ∃ x ∈ H.assignsAt v, ∃ j ∈ Finset.Icc 3 cal.hp.ℓ,
          HasDisjointSampledPetals H x j (b_of j) s} =
        ⋃ p ∈ (H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ),
          {s | HasDisjointSampledPetals H p.1 p.2 (b_of p.2) s} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product, Finset.mem_Icc,
        Prod.exists]
      constructor
      · rintro ⟨x, hx, j, hj, h⟩; exact ⟨x, j, ⟨hx, hj⟩, h⟩
      · rintro ⟨x, j, ⟨hx, hj⟩, h⟩; exact ⟨x, hx, j, hj, h⟩
    have hrew : ν_sr.probOf Bad4b = (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
        (⋃ p ∈ (H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ),
          {s | HasDisjointSampledPetals H p.1 p.2 (b_of p.2) s}) := by
      rw [← hpair_eq]; exact hfst
    rw [hrew]
    have hsingle : ∀ p ∈ (H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ),
        (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
            {s | HasDisjointSampledPetals H p.1 p.2 (b_of p.2) s} ≤
          (1 / (10 * ((cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ)))) * Real.exp (- (D : ℝ) ^ κ_safe) := by
      intro ⟨x, j⟩ hp
      rcases Finset.mem_product.1 hp with ⟨_, hj⟩
      rcases Finset.mem_Icc.1 hj with ⟨hj3, hjl⟩
      have hΛj_nn := hSafe.hΛ_nonneg j hj3 hjl
      have hpin := hSafe.hpin j hj3 hjl x
      have htail := probOf_disjointSampledPetals_le cal hD1 hHyp.H1_Q_ge H hα hSafe.hQ hj3 hΛj_nn hpin
      dsimp only at htail
      have hden_pos : 0 < (cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ) := by
        have := cal.hp.hℓ; have := cal.hp.hC₀; positivity
      by_cases hΛ0 : Λ j = 0
      · rw [ite_eq_left_iff.2 (fun hn => absurd hΛ0 hn)] at htail
        exact htail.trans (by positivity)
      · rw [ite_eq_right_iff.2 (fun hn => absurd hn hΛ0)] at htail
        have hΛ_pos : 0 < Λ j := lt_of_le_of_ne hΛj_nn (Ne.symm hΛ0)
        have hDj_le : D_rank j ≤ D :=
          (Finset.le_sup (f := D_rank) hj).trans ((le_max_right 1 _).trans hD_t4b)
        have hsp := (hrank_ex j hj).choose_spec
        have hD_rank_eq : D_rank j = (hrank_ex j hj).choose := by
          simp only [D_rank, hj, ↓reduceDIte]
        have hbound_j := hsp.2 D (hD_rank_eq ▸ hDj_le) hΛ_pos
        -- Compare `(3 / 4) ^ (b_of j)` against `exp (- log(4/3) * Λ j * (α⁻¹)^(ℓ - 2) * D^(2ν))`
        have h34_eq : (3 / 4 : ℝ) ^ (b_of j) = Real.exp (- Real.log (4 / 3) * (b_of j : ℝ)) := by
          rw [← Real.rpow_natCast (3 / 4 : ℝ) (b_of j),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
          have hlog34 : Real.log (3 / 4 : ℝ) = - Real.log (4 / 3 : ℝ) := by
            rw [← Real.log_inv]; norm_num
          rw [hlog34]
        have hb_ge : Λ j * (α⁻¹) ^ (cal.hp.ℓ - 2) * (D : ℝ) ^ (2 * cal.ν) ≤ (b_of j : ℝ) := by
          have h4m_le : 4 * m_of j ≤ (b_of j : ℝ) :=
            le_of_lt (by dsimp [b_of]; push_cast; exact Nat.lt_floor_add_one (4 * m_of j))
          have hα_pow : (α⁻¹) ^ (cal.hp.ℓ - 2) ≤ (α⁻¹) ^ (j - 2) :=
            pow_le_pow_of_le_one (inv_nonneg.2 hα_pos.le) (inv_lt_one_of_one_lt₀ hα).le (by omega)
          have hd_pow : (cal.d D : ℝ) ^ 2 ≤ (cal.d D : ℝ) ^ (j - 1) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ cal.d D)) (by omega)
          have hd_sq : (1 / 4 : ℝ) * (D : ℝ) ^ (2 * cal.ν) ≤ (cal.d D : ℝ) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hd_half_r 2
            have h2 : ((1 / 2 : ℝ) * (D : ℝ) ^ cal.ν) ^ 2 = (1 / 4 : ℝ) * (D : ℝ) ^ (2 * cal.ν) := by
              rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ cal.ν) 2,
                ← Real.rpow_mul hD_pos.le]
              ring_nf
            linarith only [h1, h2]
          have h4m_ge : Λ j * (α⁻¹) ^ (cal.hp.ℓ - 2) * (D : ℝ) ^ (2 * cal.ν) ≤ 4 * m_of j := by
            dsimp [m_of]
            have h1 : (α⁻¹) ^ (cal.hp.ℓ - 2) * ((1 / 4 : ℝ) * (D : ℝ) ^ (2 * cal.ν)) ≤
                (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1) :=
              mul_le_mul hα_pow (hd_sq.trans hd_pow) (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hΛ_pos] : (0 : ℝ) ≤ 4 * Λ j)
            linarith only [h2]
          exact h4m_ge.trans h4m_le
        have h34_le : (3 / 4 : ℝ) ^ (b_of j) ≤
            Real.exp (- (Real.log (4 / 3) * Λ j * (α⁻¹) ^ (cal.hp.ℓ - 2)) * (D : ℝ) ^ (2 * cal.ν)) := by
          rw [h34_eq]
          refine Real.exp_le_exp.2 ?_
          have hlog_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hb_ge hlog_pos.le
          linarith only [hmul]
        have hdiv_le :
            Real.exp (- (Real.log (4 / 3) * Λ j * (α⁻¹) ^ (cal.hp.ℓ - 2)) * (D : ℝ) ^ (2 * cal.ν)) ≤
              (1 / (10 * ((cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ)))) * Real.exp (- (D : ℝ) ^ κ_safe) := by
          rw [one_div, mul_comm _ (Real.exp _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith only [hbound_j]
        exact htail.trans (h34_le.trans hdiv_le)
    have hcard_prod : (((H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ)).card : ℝ) ≤
        (cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ) := by
      rw [Finset.card_product, Nat.cast_mul]
      have hvQ : ((H.assignsAt v).card : ℝ) ≤ cal.hp.C₀ * (D : ℝ) :=
        (by exact_mod_cast (hHyp.H1_target_deg v hv).2 : ((H.assignsAt v).card : ℝ) ≤ (Q : ℝ)).trans
          hHyp.H1_Q_le
      have hIcc : ((Finset.Icc 3 cal.hp.ℓ).card : ℝ) ≤ (cal.hp.ℓ : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : cal.hp.ℓ + 1 - 3 ≤ cal.hp.ℓ)
      have hmul := mul_le_mul hvQ hIcc (Nat.cast_nonneg _) (by have := cal.hp.hC₀; positivity)
      linarith only [hmul]
    have hden_pos : 0 < (cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ) := by
      have := cal.hp.hℓ; have := cal.hp.hC₀; positivity
    calc
      (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
          (⋃ p ∈ (H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ),
            {s | HasDisjointSampledPetals H p.1 p.2 (b_of p.2) s})
          ≤ ∑ p ∈ (H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ),
              (sampleDist cal hD1 hHyp.H1_Q_ge).probOf
                {s | HasDisjointSampledPetals H p.1 p.2 (b_of p.2) s} :=
        (sampleDist cal hD1 hHyp.H1_Q_ge).probOf_biUnion_le _ _
      _ ≤ ∑ _p ∈ (H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ),
            (1 / (10 * ((cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ)))) * Real.exp (- (D : ℝ) ^ κ_safe) :=
        Finset.sum_le_sum hsingle
      _ = (((H.assignsAt v) ×ˢ (Finset.Icc 3 cal.hp.ℓ)).card : ℝ) *
            ((1 / (10 * ((cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ)))) * Real.exp (- (D : ℝ) ^ κ_safe)) := by
        simp
      _ ≤ ((cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ)) *
            ((1 / (10 * ((cal.hp.ℓ : ℝ) * cal.hp.C₀ * (D : ℝ)))) * Real.exp (- (D : ℝ) ^ κ_safe)) :=
        mul_le_mul_of_nonneg_right hcard_prod (by positivity)
      _ = (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
        have hℓ_pos : (0 : ℝ) < (cal.hp.ℓ : ℝ) := Nat.cast_pos.2 (by have := cal.hp.hℓ; omega)
        have hC₀_pos : (0 : ℝ) < cal.hp.C₀ := lt_of_lt_of_le zero_lt_one cal.hp.hC₀
        field_simp [hℓ_pos.ne', hC₀_pos.ne', hD_pos.ne']
  -- Step 5: On `sr ∈ GoodSR`, bound the conditional nibble tail by `(1 / 10) * exp (- D ^ κ_safe)`
  have hCondGood : ∀ sr ∈ GoodSR,
      (nibbleCondDist H H.conflicts cal hKd (prunedSet H cal D sr.1)).probOf
        {rk | H.IsConflictFree (M_of_s sr.1 rk) ∧
          (N_insp (M_of_s sr.1 rk) sr.2 : ℝ) < hStar * (cal.d D : ℝ) / 3} ≤
        (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    intro ⟨s, r⟩ hgood
    have hnot1 : ¬ ((s, r) ∈ Bad1) := fun h => hgood (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hnot2 : ¬ ((s, r) ∈ Bad2) := fun h => hgood (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hnot3 : ¬ ((s, r) ∈ Bad3) := fun h => hgood (Or.inl (Or.inl (Or.inr h)))
    have hnot4a : ¬ ((s, r) ∈ Bad4a) := fun h => hgood (Or.inl (Or.inr h))
    have hnot4b : ¬ ((s, r) ∈ Bad4b) := fun h => hgood (Or.inr h)
    let S := prunedSet H cal D s
    have hpr := pruning.prunedSet_isPrunedHost H cal D s
    have hS_sub : S ⊆ sampleFinset s := hpr.1
    have hS_pruned : IsPrunedHost H (augConflicts H cal.hp D) cal D S := hpr.2
    have hlaw_S := hLaw D Q hD_law H hHyp S hS_pruned
    rw [haug_eq] at hlaw_S
    have hRsurv_card : (3 / 4 : ℝ) * (cal.d D : ℝ) ≤ ((survRoots H cal v s r).card : ℝ) := by
      have h1 : (13 / 16 : ℝ) * (cal.d D : ℝ) ≤
          (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) := not_lt.1 hnot1
      have h2 : (((H.assignsAt v).filter (fun x => s x = true ∧ r x = true)).card : ℝ) ≤
          (cal.d D : ℝ) / 32 := not_lt.1 hnot2
      have h3 : ((virtCircuitBadRoots H cal.T' v (unionSample s r)).card : ℝ) ≤
          (cal.d D : ℝ) / 32 := not_lt.1 hnot3
      have hsub_all :
          (H.assignsAt v).filter (fun x => r x = true) ⊆
            survRoots H cal v s r ∪ (H.assignsAt v).filter (fun x => s x = true ∧ r x = true) ∪
              virtCircuitBadRoots H cal.T' v (unionSample s r) := by
        intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxv, hrx⟩
        by_cases hsx : s x = true
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨hxv, hsx, hrx⟩))
        · have hsxf : s x = false := Bool.eq_false_iff.2 hsx
          by_cases hbad : x ∈ virtCircuitBadRoots H cal.T' v (unionSample s r)
          · exact Finset.mem_union_right _ hbad
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hxv, hrx, hsxf⟩, hbad⟩))
      have hcard_un :
          ((H.assignsAt v).filter (fun x => r x = true)).card ≤
            (survRoots H cal v s r).card + ((H.assignsAt v).filter (fun x => s x = true ∧ r x = true)).card +
              (virtCircuitBadRoots H cal.T' v (unionSample s r)).card :=
        (Finset.card_le_card hsub_all).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hcard_r :
          (((H.assignsAt v).filter (fun x => r x = true)).card : ℝ) ≤
            ((survRoots H cal v s r).card : ℝ) +
            (((H.assignsAt v).filter (fun x => s x = true ∧ r x = true)).card : ℝ) +
            ((virtCircuitBadRoots H cal.T' v (unionSample s r)).card : ℝ) := by
        exact_mod_cast hcard_un
      linarith only [h1, h2, h3, hcard_r]
    have hres_all : ∀ w ∈ (H.assignsAt v).biUnion (fun x => (H.res x).erase v),
        (resDegIn H (sampleFinset s) w : ℝ) ≤ (1 - 3 * (1 - α⁻¹) / 4) * (cal.d D : ℝ) := by
      intro w hw
      by_contra hgt; push Not at hgt; exact hnot4a ⟨w, hw, hgt⟩
    have hpet_all : ∀ x ∈ H.assignsAt v, ∀ j ∈ Finset.Icc 3 cal.hp.ℓ,
        ¬ HasDisjointSampledPetals H x j
          (Nat.floor (4 * (Λ j * (α⁻¹) ^ (j - 2) * (cal.d D : ℝ) ^ (j - 1))) + 1) s :=
      fun x hx j hj h => hnot4b ⟨x, hx, j, hj, h⟩
    have htail_cond := partC_cond_good_le cal hKd hd2 hd_half_r hHyp hα hSafe
      hS_sub hRsurv_card hres_all hpet_all hlaw_S.1 hlaw_S.2
    have ht := ht6 D hD_t6
    rw [pow_zero, mul_one, one_mul] at ht
    exact htail_cond.trans ht
  -- Step 6: Combine all 6 bounds and multiply by `8 / 5`
  have hBadJoint_le : (μ.prod ν_insp).probOf BadJoint ≤ (6 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
    rw [hfub_joint]
    have hsplit_sr :
        ∑ sr : (Assign → Bool) × (Assign → Bool),
            ν_sr.prob sr *
              (nibbleCondDist H H.conflicts cal hKd (prunedSet H cal D sr.1)).probOf
                {rk | H.IsConflictFree (M_of_s sr.1 rk) ∧
                  (N_insp (M_of_s sr.1 rk) sr.2 : ℝ) < hStar * (cal.d D : ℝ) / 3} ≤
          ν_sr.probOf GoodSRᶜ + (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
      have hpt : ∀ sr : (Assign → Bool) × (Assign → Bool),
          ν_sr.prob sr *
              (nibbleCondDist H H.conflicts cal hKd (prunedSet H cal D sr.1)).probOf
                {rk | H.IsConflictFree (M_of_s sr.1 rk) ∧
                  (N_insp (M_of_s sr.1 rk) sr.2 : ℝ) < hStar * (cal.d D : ℝ) / 3} ≤
            (if sr ∈ GoodSRᶜ then ν_sr.prob sr else 0) +
              ν_sr.prob sr * ((1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe)) := by
        intro sr
        by_cases hg : sr ∈ GoodSR
        · have hng : sr ∉ GoodSRᶜ := fun h => h hg
          rw [ite_eq_right_iff.2 (fun hn => absurd hn hng), zero_add]
          exact mul_le_mul_of_nonneg_left (hCondGood sr hg) (ν_sr.nonneg sr)
        · have hng : sr ∈ GoodSRᶜ := hg
          rw [ite_eq_left_iff.2 (fun hn => absurd hng hn)]
          have hle1 : (nibbleCondDist H H.conflicts cal hKd (prunedSet H cal D sr.1)).probOf
              {rk | H.IsConflictFree (M_of_s sr.1 rk) ∧
                (N_insp (M_of_s sr.1 rk) sr.2 : ℝ) < hStar * (cal.d D : ℝ) / 3} ≤ 1 :=
            FinDist.probOf_le_one _ _
          have h1 := mul_le_mul_of_nonneg_left hle1 (ν_sr.nonneg sr)
          have hnn : 0 ≤ ν_sr.prob sr * ((1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe)) :=
            mul_nonneg (ν_sr.nonneg sr) (by positivity)
          linarith only [h1, hnn]
      calc
        ∑ sr, ν_sr.prob sr * _
            ≤ ∑ sr, ((if sr ∈ GoodSRᶜ then ν_sr.prob sr else 0) +
                ν_sr.prob sr * ((1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe))) :=
          Finset.sum_le_sum fun sr _ => hpt sr
        _ = (∑ sr, if sr ∈ GoodSRᶜ then ν_sr.prob sr else 0) +
              (∑ sr, ν_sr.prob sr) * ((1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = ν_sr.probOf GoodSRᶜ + (1 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
          rw [ν_sr.sum_eq_one, one_mul]
          congr 1
          unfold FinDist.probOf
          refine Finset.sum_congr rfl fun sr _ => by by_cases h : sr ∈ GoodSRᶜ <;> simp [h]
    have hGoodC_le : ν_sr.probOf GoodSRᶜ ≤ (5 / 10 : ℝ) * Real.exp (- (D : ℝ) ^ κ_safe) := by
      have hcc : GoodSRᶜ = Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4a ∪ Bad4b := compl_compl _
      rw [hcc]
      have hu1 := ν_sr.probOf_union_le (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4a) Bad4b
      have hu2 := ν_sr.probOf_union_le (Bad1 ∪ Bad2 ∪ Bad3) Bad4a
      have hu3 := ν_sr.probOf_union_le (Bad1 ∪ Bad2) Bad3
      have hu4 := ν_sr.probOf_union_le Bad1 Bad2
      linarith only [hu1, hu2, hu3, hu4, hBad1, hBad2, hBad3, hBad4a, hBad4b]
    linarith only [hsplit_sr, hGoodC_le]
  have hexp_pos : 0 < Real.exp (- (D : ℝ) ^ κ_safe) := Real.exp_pos _
  change μ.probOf BadSafe ≤ Real.exp (- (D : ℝ) ^ κ_safe)
  linarith only [hmarkov_ret, hBadJoint_le, hexp_pos]

end MainPartC

end CFJM.Legality
