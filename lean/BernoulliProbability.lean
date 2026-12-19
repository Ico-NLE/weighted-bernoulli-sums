import StrictEquality

/-!
A probability-space form of the weighted Bernoulli theorem.

The bits may live on any probability space. Their joint law is derived from
Mathlib's iIndepFun, and the threshold is the integral of the weighted sum.
No normalization assumption is needed. The real-valued probability μ.real
is the usual probability, since μ is a probability measure.
-/

open MeasureTheory ProbabilityTheory Finset
open WeightedBernoulli.Centered WeightedBernoulli.Sharpness
open OMA.S_arxiv_2606_30287

namespace WeightedBernoulli.Probability

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {p : ℝ} {B : Fin m → Ω → Bool}

/-- The weighted sum of the selected coordinates. -/
def X (w : Fin m → ℝ) (B : Fin m → Ω → Bool) (ω : Ω) : ℝ :=
  ∑ i, w i * (if B i ω then 1 else 0)

/-- The selected weight is a measurable real random variable. -/
lemma measurable_X (hB : ∀ i, Measurable (B i)) (w : Fin m → ℝ) : Measurable (X w B) := by
  unfold X
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (Measurable.ite
    ((measurableSet_singleton true).preimage (hB i)) measurable_const measurable_const)

lemma bit_law (hB : ∀ i, Measurable (B i)) (hpB : ∀ i, μ.real {ω | B i ω = true} = p)
    (i : Fin m) (b : Bool) : μ.real (B i ⁻¹' {b}) = if b then p else 1-p := by
  cases b with
  | true => exact hpB i
  | false =>
    have e : B i ⁻¹' {false} = {ω | B i ω = true}ᶜ := by
      ext ω
      cases h : B i ω <;> simp [h]
    have hm : MeasurableSet {ω | B i ω = true} :=
      (measurableSet_singleton true).preimage (hB i)
    rw [e,probReal_compl_eq_one_sub hm,hpB]
    rfl

omit [MeasurableSpace Ω] in
lemma pattern (B : Fin m → Ω → Bool) (x : Fin m → Bool) :
    {ω | (fun i => B i ω) = x} = ⋂ i ∈ (univ : Finset (Fin m)), B i ⁻¹' {x i} := by
  ext ω
  simp [funext_iff]

/-- Every atom of the joint law has exactly its product mass. -/
lemma joint_mass (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (x : Fin m → Bool) :
    μ.real {ω | (fun i => B i ω) = x} = mass p x := by
  have H := hi.measure_inter_preimage_eq_mul univ (sets := fun i => {x i})
    (fun _ _ => measurableSet_singleton _)
  rw [pattern,measureReal_def,H,ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => bit_law hB hpB i (x i)

/-- Transfer any event on the vector of bits to the finite sum used in the proof. -/
lemma law (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (P : (Fin m → Bool) → Prop)
    [DecidablePred P] : μ.real {ω | P (fun i => B i ω)} =
      ∑ x, mass p x * (if P x then 1 else 0) := by
  let V := fun ω i => B i ω
  let E := fun x => if P x then {ω | V ω = x} else (∅ : Set Ω)
  have he : {ω | P (fun i => B i ω)} = ⋃ x, E x := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨V ω,by rw [show E (V ω) = _ from if_pos (show P (V ω) from h)]; rfl⟩
    rintro ⟨x,hx⟩
    by_cases h : P x
    · have eq : V ω = x := by simpa [E,h] using hx
      change P (V ω)
      exact eq.symm ▸ h
    · simp [E,h] at hx
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro ω hx hy
    by_cases px : P x
    · by_cases py : P y
      · have hx' : V ω = x := by simpa [E,px] using hx
        have hy' : V ω = y := by simpa [E,py] using hy
        exact hxy (hx'.symm.trans hy')
      · simp [E,py] at hy
    · simp [E,px] at hx
  have hm (x) : MeasurableSet (E x) := by
    unfold E
    split
    · unfold V
      rw [pattern]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurableSet_singleton _).preimage (hB i)
    · exact MeasurableSet.empty
  rw [he,measureReal_iUnion_fintype hd hm]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x
  · simpa only [E,V,if_pos hx,mul_one] using joint_mass hB hi hpB x
  · simp [E,hx]

/-- The expected selected weight is p times the total weight. -/
lemma expectation (hB : ∀ i, Measurable (B i))
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ) :
    (∫ ω, X w B ω ∂μ) = p * ∑ i, w i := by
  let E := fun i => {ω | B i ω = true}
  have hm (i) : MeasurableSet (E i) := (measurableSet_singleton true).preimage (hB i)
  have hx : X w B = fun ω => ∑ i, w i * (E i).indicator (1 : Ω → ℝ) ω := by
    ext ω
    simp [X,E,Set.indicator]
  rw [hx,integral_finsetSum,mul_sum]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul,integral_indicator_one (hm i)]
    change w i * μ.real {ω | B i ω = true} = _
    rw [hpB,mul_comm]
  · intro i _
    exact ((integrable_const (1:ℝ)).indicator (hm i)).const_mul (w i)

lemma total_pos (w : Fin m → ℝ) (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) :
    0 < ∑ i, w i := by
  let _ : NeZero m := ⟨by omega⟩
  exact sum_pos (fun i _ => hw i) univ_nonempty

def normalized (w : Fin m → ℝ) (i : Fin m) : ℝ := w i / ∑ j, w j

lemma normalized_pos (w : Fin m → ℝ) (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) :
    ∀ i, 0 < normalized w i := fun i => div_pos (hw i) (total_pos w hm hw)

lemma normalized_one (w : Fin m → ℝ) (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) :
    ∑ i, normalized w i = 1 := by
  unfold normalized
  rw [← sum_div,div_self (total_pos w hm hw).ne']

lemma normalized_total (w : Fin m → ℝ) (x : Fin m → Bool) :
    total (normalized w) x = total w x / ∑ i, w i := by
  simp only [normalized,total,sum_div,div_mul_eq_mul_div]

lemma at_mean_law (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) :
    μ.real {ω | (∫ y, X w B y ∂μ) ≤ X w B ω} = probAboveMean m (normalized w) p := by
  rw [expectation hB hpB]
  change μ.real {ω | p * (∑ i, w i) ≤ total w (fun i => B i ω)} =
    hit (normalized w) p p
  rw [law hB hi hpB (fun x => p * (∑ i, w i) ≤ total w x)]
  apply sum_congr rfl
  intro x _
  simp only [normalized_total,le_div_iff₀ (total_pos w hm hw)]

lemma above_mean_law (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) :
    μ.real {ω | (∫ y, X w B y ∂μ) < X w B ω} = above (normalized w) p p := by
  rw [expectation hB hpB]
  change μ.real {ω | p * (∑ i, w i) < total w (fun i => B i ω)} = _
  rw [law hB hi hpB (fun x => p * (∑ i, w i) < total w x)]
  apply sum_congr rfl
  intro x _
  simp only [normalized_total,lt_div_iff₀ (total_pos w hm hw)]

/-- Conjecture 1 on an arbitrary probability space, with any positive total weight. -/
theorem at_mean (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) (hp : 0 ≤ p) (h3 : p ≤ 1/3) :
    p ≤ μ.real {ω | (∫ y, X w B y ∂μ) ≤ X w B ω} := by
  rw [at_mean_law hB hi hpB w hm hw]
  exact OMA.solution p hp h3 m _ hm (normalized_pos w hm hw) (normalized_one w hm hw)

/-- Below the endpoint the same lower bound holds for strict exceedance. -/
theorem above_mean (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) (hp : 0 ≤ p) (h3 : p < 1/3) :
    p ≤ μ.real {ω | (∫ y, X w B y ∂μ) < X w B ω} := by
  rw [above_mean_law hB hi hpB w hm hw]
  exact strictly_above hp h3 _ hm (normalized_pos w hm hw) (normalized_one w hm hw)

/-- Equality in the original conjecture on an arbitrary probability space. -/
theorem at_mean_eq_iff (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) (hp : 0 < p) (h3 : p ≤ 1/3) :
    μ.real {ω | (∫ y, X w B y ∂μ) ≤ X w B ω} = p ↔
      ∃ i, (1-p)*(∑ j, w j) < w i := by
  rw [at_mean_law hB hi hpB w hm hw,
    equality_iff hp h3 _ hm (normalized_pos w hm hw) (normalized_one w hm hw)]
  simp only [normalized,lt_div_iff₀ (total_pos w hm hw)]

/-- Equality in the strict bound on an arbitrary probability space. -/
theorem above_mean_eq_iff (hB : ∀ i, Measurable (B i)) (hi : iIndepFun B μ)
    (hpB : ∀ i, μ.real {ω | B i ω = true} = p) (w : Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ i, 0 < w i) (hp : 0 < p) (h3 : p < 1/3) :
    μ.real {ω | (∫ y, X w B y ∂μ) < X w B ω} = p ↔
      ∃ i, (1-p)*(∑ j, w j) ≤ w i := by
  rw [above_mean_law hB hi hpB w hm hw,
    strict_equality_iff hp h3 _ (normalized_pos w hm hw) (normalized_one w hm hw)]
  simp only [normalized,le_div_iff₀ (total_pos w hm hw)]

end

end WeightedBernoulli.Probability
