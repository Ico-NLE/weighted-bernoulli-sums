import WeightedBernoulli

/-!
Sharpness and a strict event corollary for the weighted Bernoulli theorem.
Uses the standalone proof of OMA.solution. No additional hypotheses on weights.
-/

open Filter Topology Finset OMA.S_arxiv_2606_30287 WeightedBernoulli.Centered

namespace WeightedBernoulli.Sharpness

noncomputable section

variable {m : ℕ} {p : ℝ}

def total (w : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ i, w i * (if x i then 1 else 0)

/-- Separate the cutoff u from the bias t. -/
def hit (w : Fin m → ℝ) (u t : ℝ) : ℝ :=
  ∑ x, mass t x * (if u ≤ total w x then 1 else 0)

def above (w : Fin m → ℝ) (u t : ℝ) : ℝ :=
  ∑ x, mass t x * (if u < total w x then 1 else 0)

lemma mass_pos (hp : 0 < p) (h1 : p < 1) (x : Fin m → Bool) : 0 < mass p x :=
  prod_pos fun _ _ => by split <;> first | exact hp | exact sub_pos.mpr h1

lemma mass_one (p : ℝ) (m : ℕ) : ∑ x : Fin m → Bool, mass p x = 1 := by
  simpa only [avg, mul_one] using avg_const p (fun _ : Fin m => (0:ℝ)) 1

lemma hit_bounds (hp : 0 < p) (h1 : p < 1) (w : Fin m → ℝ) (u : ℝ) :
    0 ≤ hit w u p ∧ hit w u p ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro x _
    have := mass_pos hp h1 x
    split <;> positivity
  · refine le_trans ?_ (mass_one p m).le
    apply sum_le_sum
    intro x _
    have := mass_pos hp h1 x
    split <;> simp [this.le]

lemma hit_mono (hp : 0 < p) (h1 : p < 1) (w : Fin m → ℝ) {u v : ℝ} (h : u ≤ v) :
    hit w v p ≤ hit w u p := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (mass_pos hp h1 x).le
  split_ifs <;> first | norm_num; done | linarith

lemma hit_zero (hp : 0 < p) (h1 : p < 1) (w : Fin m → ℝ) {u : ℝ} (h : hit w u p = 0) :
    ∑ i, w i < u := by
  by_contra! hle
  have H : 0 < hit w u p := by
    refine sum_pos' ?_ ⟨fun _ => true, mem_univ _, ?_⟩
    · intro x _
      have := mass_pos hp h1 x
      split <;> positivity
    · simpa [total, hle] using mass_pos hp h1 (fun _ : Fin m => true)
  exact H.ne' h

lemma hit_split (w : Fin (m+1) → ℝ) (i : Fin (m+1)) (u t : ℝ) :
    hit w u t = (1-t) * hit (fun j => w (i.succAbove j)) u t +
      t * hit (fun j => w (i.succAbove j)) (u-w i) t := by
  unfold hit
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.insertNthEquiv_apply, mul_sum, mass, total]
  rw [add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro x _
  all_goals
    conv_lhs => rw [Fin.prod_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove, Bool.false_eq_true,
      if_false, if_true, mul_zero, mul_one, zero_add, mul_assoc, sub_le_iff_le_add']

/-- Derivative bound for a monotone threshold, with the equality condition.
The probability is evaluated at p, with a fixed cutoff u. -/
lemma derivative_bound (hp : 0 < p) (h1 : p < 1) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (u : ℝ) :
    ∃ d : ℝ, HasDerivAt (hit w u) d p ∧
      hit w u p * (1-hit w u p) ≤ p*(1-p)*d ∧
      (0 < hit w u p → hit w u p < 1 → p*(1-p)*d ≤ hit w u p * (1-hit w u p) →
        ∃ i, (∑ j, w j) - w i < u) := by
  induction m generalizing u with
  | zero =>
    have H : hit w u = fun _ => if u ≤ 0 then (1:ℝ) else 0 := by
      funext t
      simp [hit, mass, total]
    rw [H]
    refine ⟨0, hasDerivAt_const _ _, ?_⟩
    split <;> norm_num
  | succ m ih =>
    let i : Fin (m+1) := 0
    let v := fun j => w (i.succAbove j)
    obtain ⟨d₀,H₀,L₀,_⟩ := ih v (fun j => hw _) u
    obtain ⟨d₁,H₁,L₁,E₁⟩ := ih v (fun j => hw _) (u - w i)
    let a := hit v u p
    let b := hit v (u - w i) p
    have ax : 0 ≤ a := (hit_bounds hp h1 v u).1
    have bx : b ≤ 1 := (hit_bounds hp h1 v _).2
    have ab : a ≤ b := hit_mono hp h1 v (sub_le_self _ (hw i).le)
    have D := (((hasDerivAt_id' p).const_sub 1).mul H₀).add ((hasDerivAt_id' p).mul H₁)
    let d := -1*a+(1-p)*d₀+(1*b+p*d₁)
    have eq : hit w u = (fun t => 1-t) * hit v u + (fun t => t) * hit v (u - w i) := by
      funext t
      exact hit_split w i u t
    refine ⟨d, by rw [eq]; exact D, ?_⟩
    rw [hit_split w i u p]
    change ((1-p)*a+p*b) * (1 - ((1-p)*a+p*b)) ≤ p*(1-p)*d ∧
      (0 < (1-p)*a+p*b → (1-p)*a+p*b < 1 →
      p*(1-p)*d ≤ ((1-p)*a+p*b)*(1 - ((1-p)*a+p*b)) → _)
    have hq := sub_pos.mpr h1
    have s₀ := mul_nonneg hq.le (sub_nonneg.mpr L₀)
    have s₁ := mul_nonneg hp.le (sub_nonneg.mpr L₁)
    have s₂ := mul_nonneg (mul_pos hp hq).le
      (mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ 1-(b-a) by linarith))
    change 0 ≤ (1-p)*(p*(1-p)*d₀-a*(1-a)) at s₀
    change 0 ≤ p*(p*(1-p)*d₁-b*(1-b)) at s₁
    dsimp only [d]
    constructor
    · linarith only [s₀,s₁,s₂]
    intro hlo hhi heq
    have zs : p*(1-p)*((b-a)*(1-(b-a))) ≤ 0 := by linarith only [heq,s₀,s₁]
    rcases eq_or_lt_of_le ab with same|diff
    · have h : (1-p)*a + p*b = b := by rw [same]; ring
      rw [h] at hlo hhi
      have ez : p*(1-p)*d₁ ≤ b*(1-b) := by
        apply le_of_mul_le_mul_left _ hp
        linarith only [heq,s₀,s₂]
      obtain ⟨j,hj⟩ := E₁ hlo hhi ez
      refine ⟨i.succAbove j, ?_⟩
      rw [Fin.sum_univ_succAbove w i]
      change (∑ k, w (i.succAbove k)) - w (i.succAbove j) < u - w i at hj
      linarith only [hj]
    · have za : a = 0 := by
        by_contra ne
        have := lt_of_le_of_ne ax (Ne.symm ne)
        exact (not_lt.mpr zs) (mul_pos (mul_pos hp hq) (mul_pos (sub_pos.mpr diff)
          (by linarith only [this,bx])))
      refine ⟨i, ?_⟩
      rw [Fin.sum_univ_succAbove w i, add_sub_cancel_left]
      exact hit_zero hp h1 v za

lemma stable_left (w : Fin m → ℝ) (p : ℝ) :
    ∀ᶠ t in 𝓝[<] p, hit w p t = probAboveMean m w t := by
  have H : ∀ᶠ t in 𝓝[<] p, ∀ x : Fin m → Bool, (p ≤ total w x ↔ t ≤ total w x) := by
    refine eventually_all.mpr fun x => ?_
    by_cases h : p ≤ total w x
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true h ((show t < p from ht).le.trans h)
    · filter_upwards [(eventually_gt_nhds (not_le.mp h)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio p))] with t ht
      exact iff_of_false h (not_le.mpr ht)
  filter_upwards [H] with t ht
  change hit w p t = hit w t t
  apply sum_congr rfl
  intro x _
  simp only [ht x]

lemma big_weight (hp : 0 < p) (h3 : p ≤ 1/3) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (i : Fin m) (hi : 1-p < w i) :
    probAboveMean m w p = p := by
  change hit w p p = p
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let v := fun j => w (i.succAbove j)
    rw [Fin.sum_univ_succAbove w i] at hs
    have H : (∑ j, v j) < p := by dsimp [v]; linarith
    have loss : hit v p p = 0 := by
      apply sum_eq_zero
      intro x _
      have hx : total v x < p := by
        apply lt_of_le_of_lt _ H
        apply sum_le_sum
        intro j _
        have hv : 0 < v j := hw _
        split <;> simp [hv.le]
      rw [if_neg (not_le.mpr hx), mul_zero]
    have win : hit v (p-w i) p = 1 := by
      refine Eq.trans ?_ (mass_one p m)
      apply sum_congr rfl
      intro x _
      have hx : 0 ≤ total v x := by
        apply sum_nonneg
        intro j _
        have hv : 0 < v j := hw _
        split <;> positivity
      rw [if_pos (show p - w i ≤ total v x by linarith),mul_one]
    rw [hit_split w i p p, loss, win]
    ring

/-- Equality in the non-strict inequality occurs exactly when a single weight
is larger than the total complementary share 1-p. -/
theorem equality_iff (hp : 0 < p) (h3 : p ≤ 1/3) (w : Fin m → ℝ) (hm : 1 ≤ m)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    probAboveMean m w p = p ↔ ∃ i, 1-p < w i := by
  refine ⟨?_, fun ⟨i,hi⟩ => big_weight hp h3 w hw hs i hi⟩
  intro he
  have h1 : p < 1 := by linarith
  change hit w p p = p at he
  obtain ⟨d,D,_,E⟩ := derivative_bound hp h1 w hw p
  have du : d ≤ 1 := by
    apply le_of_tendsto (D.tendsto_slope.mono_left (nhdsLT_le_nhdsNE p))
    filter_upwards [stable_left w p, self_mem_nhdsWithin,
      (eventually_gt_nhds hp).filter_mono (nhdsWithin_le_nhds (s := Set.Iio p))] with t ht htp hpos
    have lt : t < p := htp
    have key := OMA.solution t hpos.le (lt.le.trans h3) m w hm hw hs
    rw [slope_def_field,ht,he]
    exact (div_le_iff_of_neg (sub_neg.mpr lt)).mpr (by linarith)
  rw [he,hs] at E
  obtain ⟨i,h⟩ := E hp h1 (by simpa using mul_le_mul_of_nonneg_left du (mul_pos hp (sub_pos.mpr h1)).le)
  exact ⟨i,by linarith⟩

/-- Taking the right-hand limit removes the ties below the endpoint. -/
theorem strictly_above (hp : 0 ≤ p) (h3 : p < 1/3) (w : Fin m → ℝ) (hm : 1 ≤ m)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) : p ≤ above w p p := by
  have cont : Continuous (above w p) := by
    unfold above mass
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i _
    split <;> fun_prop
  have L : Tendsto (fun t : ℝ => t) (𝓝[>] p) (𝓝 p) := nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto L (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds h3).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi p))] with t hlt ht
  have lt : p < t := hlt
  have pos := hp.trans_lt lt
  refine le_trans (OMA.solution t pos.le ht.le m w hm hw hs) ?_
  change hit w t t ≤ above w p t
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (mass_pos pos (by linarith) x).le
  split_ifs <;> first | norm_num; done | linarith

end

end WeightedBernoulli.Sharpness
