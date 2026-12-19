import Sharpness

/-!
Equality for the strict event below one third.

For strictly positive biases below one third, P[Z > p] = p is equivalent to
the presence of a weight at least 1-p. This strengthens the right-limit
corollary. In the upper strip, inspect the slack in the proof of the bound.
At smaller biases a pair of disjoint strict successes supplies strict slack.
-/

open Filter Topology Finset OMA.S_arxiv_2606_30287 WeightedBernoulli.Centered
  WeightedBernoulli.Transfer

namespace WeightedBernoulli.Sharpness
noncomputable section

variable {m : ℕ} {p r a b c : ℝ}

/-- The expectation inequality is strict if it is strict at any outcome. -/
lemma avg_lt_at (hp : 0 < p) (h1 : p < 1) (w : Fin m → ℝ)
    {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z)
    (x : Fin m → Bool) (hx : f (Z p w x) < g (Z p w x)) : avg p w f < avg p w g := by
  apply sum_lt_sum
  · intro y _
    exact mul_le_mul_of_nonneg_left (h _) (mass_pos hp h1 y).le
  exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left hx (mass_pos hp h1 x)⟩

lemma all_true (p : ℝ) (w : Fin m → ℝ) :
    Z p w (fun _ => true) = (1-p)*(∑ i, w i) := by
  simp [Z,sum_mul, mul_comm]

lemma all_false (p : ℝ) (w : Fin m → ℝ) :
    Z p w (fun _ => false) = -(p*(∑ i, w i)) := by
  simp [Z,mul_sum, mul_comm]

lemma rebate_strict (h : Head p r a b c) : 0 < rebate p r c :=
  lt_min h.band.p0 (div_pos h.c0 h.band.r0)

/-- These four bounds correspond to losing zero, one, two or three pairs. -/
lemma gap_zero_loss (h : Head p r a b c) :
    1-2*p < slope p b * (a-1) + rebate p r c := by
  rcases lt_or_ge b (1-p) with hb|hb
  · linarith only [(slope_short h hb).1,rebate_pos h,h.band.p0]
  rw [Centered.slope,if_pos hb,one_mul,rebate,← min_add_add_left,lt_min_iff]
  constructor
  · have K : (r-2)/(r+1) = 1-3*p := by
      apply (div_eq_iff (by linarith [h.band.r2] : r+1 ≠ 0)).mpr
      linarith only [h.band.odds]
    have J : (r-2)/(r+1) < (r-2)/3 :=
      div_lt_div_of_pos_left (by linarith [h.band.r2]) (by norm_num) (by linarith [h.band.r2])
    linarith only [h.total,h.ab,h.bc,K,J]
  · by_cases k : c ≤ 1
    · have C : (2-r)*c ≥ (2-r)*1 := mul_le_mul_of_nonpos_left k (by linarith [h.band.r2])
      have L : 1/2 < a-1+c/r := by
        rw [← sub_lt_iff_lt_add',lt_div_iff₀ h.band.r0]
        have R := mul_pos (show 0 < r-1 by linarith [h.band.r2])
          (show 0 < r-2 by linarith [h.band.r2])
        linarith only [C,R,mul_le_mul_of_nonneg_right
          (show r-1-c ≤ 2*(a-1) by linarith only [h.ab,h.total]) h.band.r0.le]
      linarith only [L,h.band.lower]
    · have H : p ≤ c/r := (le_div_iff₀ h.band.r0).mpr (by linarith [h.band.odds,h.band.p0])
      have K := mul_pos (show 0 < r-2 by linarith [h.band.r2])
        (show 0 < 1-3*p by linarith [h.band.upper])
      linarith only [H,h.band.odds,h.total,h.ab,h.bc,K]

lemma gap_one_loss (h : Head p r a b c) {z : ℝ} (ha : a-1 ≤ z) (hu : r-a ≤ z) :
    1-p < slope p b * z + rebate p r c := by
  rcases lt_or_ge b (1-p) with hb|hb
  · exact lt_add_of_le_of_pos (le_trans (slope_short h hb).1
      (mul_le_mul_of_nonneg_left ha (slope_nonneg h))) (rebate_strict h)
  rw [Centered.slope,if_pos hb,one_mul,rebate,← min_add_add_left,lt_min_iff]
  have zmin : (r-1)/2 ≤ z := by linarith only [ha,hu]
  constructor
  · have G : 1-2*p = p*(r-1) := by linarith only [h.band.odds]
    linarith only [zmin,G,mul_pos (show 0 < 1/2-p by linarith [h.band.upper])
      (show 0 < r-1 by linarith [h.band.r2])]
  · have G : 1-p < (r-1)/2+1/(3*r) := by
      rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by have := h.band.r0; positivity)]
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ r+1 by linarith [h.band.r2])
      have Z : 0 < (r-2)*(3*r^2-1) :=
        mul_pos (by linarith [h.band.r2]) (by nlinarith [h.band.r2])
      linarith only [Z,congrArg (fun t => r*t) h.band.odds]
    have H : 1/(3*r) ≤ c/r := by
      rw [show 1/(3*r) = (1/3)/r by have := h.band.r0; field_simp]
      exact div_le_div_of_nonneg_right h.c_low h.band.r0.le
    linarith only [G,zmin,H]

lemma gap_two_loss (h : Head p r a b c) :
    1 < slope p b * (r-b) + rebate p r c := by
  rcases lt_or_ge b (1-p) with hb|hb
  · linarith only [(slope_short h hb).2,rebate_pos h]
  rw [Centered.slope,if_pos hb,one_mul,rebate,← min_add_add_left,lt_min_iff]
  have G : b/6 ≤ c/r := (le_div_iff₀ h.band.r0).mpr (by
    linarith only [h.half,mul_le_mul_of_nonneg_left h.band.r3 h.b0.le])
  constructor <;> linarith only [G,h.b_high,h.band.r2,h.band.lower]

lemma gap_three_loss (h : Head p r a b c) :
    1+p < slope p b * (r-c) + rebate p r c := by
  rw [rebate,← min_add_add_left,lt_min_iff]
  rcases lt_or_ge b (1-p) with hb|hb
  · have J := (slope_short h hb).2
    have B := (slope_value h).1
    have e := mul_le_mul_of_nonneg_left h.bc (slope_nonneg h)
    have L : b/3 ≤ c/r + slope p b*(b-c) := by
      have c3 : c/3 ≤ c/r := div_le_div_of_nonneg_left h.c0.le h.band.r0 h.band.r3
      linarith only [c3,h.bc,mul_le_mul_of_nonneg_right B (sub_nonneg.mpr h.bc)]
    constructor <;> linarith only [e,J,L,h.b_low,h.band.upper]
  rw [Centered.slope,if_pos hb,one_mul]
  have c3 : c/3 ≤ c/r := div_le_div_of_nonneg_left h.c0.le h.band.r0 h.band.r3
  constructor <;> linarith only [h.c_high,h.band.r2,h.band.upper,c3]

lemma low_loss_gap (h : Head p r a b c) {z : ℝ} (ha : a-1 ≤ z) (hu : z < r) :
    p*(1-p)*(slope p b * (-z) - rebate p r c) < lead p a b c (-z) := by
  rw [lead_neg h ha hu]
  apply mul_lt_mul_of_pos_left _ (mul_pos h.band.p0 h.band.q0)
  rcases lt_or_ge z (r-a) with hx|hx
  · rw [if_neg (not_le.mpr hx),if_neg (show ¬ r-b ≤ z by linarith [h.ab]),
      if_neg (show ¬ r-c ≤ z by linarith [h.ab,h.bc])]
    linarith only [gap_zero_loss h,mul_le_mul_of_nonneg_left ha (slope_nonneg h)]
  rw [if_pos hx]
  rcases lt_or_ge z (r-b) with hb|hb
  · rw [if_neg (not_le.mpr hb),if_neg (show ¬ r-c ≤ z by linarith [h.bc])]
    linarith only [gap_one_loss h ha hx]
  rw [if_pos hb]
  split
  next hc =>
    linarith only [gap_three_loss h,mul_le_mul_of_nonneg_left hc (slope_nonneg h)]
  · linarith only [gap_two_loss h,mul_le_mul_of_nonneg_left hb (slope_nonneg h)]

/-- At every negative argument the bound for small variance has slack. -/
lemma low_neg_gap (h : Head p r a b c) {z : ℝ} (hz : 0 < z) :
    p*(1-p)*(slope p b * clipped p (-z) + rebate p r c * balance r (a-1) (-z))
      < lead p a b c (-z) := by
  have P := h.band.p0
  have Q := h.band.q0
  have L := slope_nonneg h
  have ua : 0 ≤ (a-1)/r := div_nonneg (sub_nonneg.mpr h.a1.le) h.band.r0.le
  rw [clipped,if_neg (show ¬ 1 < -z by linarith),
    balance,if_neg (show ¬ (a-1)/r < -z by linarith)]
  rcases lt_or_ge z (a-1) with ha|ha
  · rw [if_neg (show ¬ -z ≤ -(a-1) by linarith),mul_zero,sub_zero,mul_zero,add_zero]
    exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (mul_pos P Q)
      (mul_neg_of_pos_of_neg (show 0 < slope p b by linarith [(slope_value h).1]) (by linarith))) (win_first h (by linarith))
  rw [if_pos (show -z ≤ -(a-1) by linarith),mul_zero,zero_sub,mul_neg_one,← sub_eq_add_neg]
  rcases lt_or_ge z r with hu|hu
  · exact low_loss_gap h ha hu
  have k : 0 ≤ mix p a b c (passes (-z)) := by
    rw [← mix_const p a b c 0]
    apply mix_le h
    intro x _ _
    exact passes_pos _ _
  have J : 1 < (1-p)*(slope p b*z+rebate p r c) := by
    exact lt_of_le_of_lt (slope_all_loss h) (mul_lt_mul_of_pos_left
      (lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left hu L) (rebate_strict h)) Q)
  unfold lead
  linarith only [k,mul_lt_mul_of_pos_left J P]

theorem low_variance_gap {m : ℕ} [Nonempty (Fin m)] (h : Head p r a b c) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hc : ∀ i, w i ≤ c) (hv : variance p w ≤ cutoff r) (ih : comparison p r w) :
    0 < avg p w (lead p a b c) := by
  have M : avg p w (fun y => p*(1-p)*(slope p b * clipped p y +
      rebate p r c * balance r (a-1) y)) < avg p w (lead p a b c) := by
    apply avg_lt_at h.band.p0 h.band.p1 w _ (fun _ => false)
    · rw [all_false]
      exact low_neg_gap h (mul_pos h.band.p0 (sum_pos (fun i _ => hw i) univ_nonempty))
    intro y
    rcases lt_or_ge 0 y with hy|hy
    · exact low_pos h hy
    rw [← neg_neg y]
    exact low_neg h (by linarith)
  rw [avg_smul,avg_add,avg_smul,avg_smul] at M
  exact lt_of_le_of_lt (mul_nonneg (mul_nonneg h.band.p0.le h.band.q0.le)
    (add_nonneg (mul_nonneg (slope_nonneg h) (clip_mean h w (fun i => (hw i).le) hc hv))
      (mul_nonneg (rebate_pos h) (ih (a-1) (sub_pos.mpr h.a1))))) M

theorem high_variance_gap {m : ℕ} (h : Head p r a b c) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, w i ≤ c) (hv : cutoff r < variance p w) : 0 < avg p w (lead p a b c) := by
  have P := h.band.p0
  have Q := h.band.q0
  have H := secant P.le h.band.p1.le w hw (lead p a b c) (primitive p a b c)
    (fun i => primitive_slope h (hw i) (hc i)) 0
  simp only [zero_add] at H
  have B : avg p w (fun _ => 0) ≤ avg p w (surplus p r a b c) :=
    avg_le P.le h.band.p1.le w (high_pointwise h)
  unfold surplus at B
  rw [avg_const,avg_add,avg_sub,avg_sub,avg_sub,avg_add,avg_smul,avg_smul,avg_smul,
    avg_sub,avg_smul,avg_zero h.band w hw,second_moment P.le h.band.p1.le w hw,avg_const] at B
  have R := reflect_sq P.le (by linarith [h.band.upper]) w hw (-1)
  have vn : 0 ≤ variance p w := by unfold variance; positivity
  apply pos_of_mul_pos_right _ (show 0 ≤ 10*variance p w + 35/2 by positivity)
  linarith only [H,B,R,hv]

lemma comparable_gap {m : ℕ} [Nonempty (Fin m)] (h : Band p r) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hs : (1-2*p)*a ≤ b) (h2 : b ≤ 2*c)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ c)
    (ih : ∀ u : Fin (m+1) → ℝ, (∀ i, 0 < u i) → p ≤ avg p u strictWin) :
    p < avg p (Fin.cons a (Fin.cons b (Fin.cons c w))) strictWin := by
  let t := p*(a+b+c)
  have ht : 0 < t := mul_pos h.p0 (by linarith)
  have e : Head p r (a/t) (b/t) (c/t) := by
    refine ⟨h,div_pos hc ht,div_le_div_of_nonneg_right hb ht.le,div_le_div_of_nonneg_right ha ht.le,?_,?_,?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h2 ht.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hs ht.le
    · rw [← add_div,← add_div,div_eq_iff ht.ne']
      have E : (1+r)*p = 1 := by linarith only [h.odds]
      dsimp [t]
      rw [← mul_assoc,E,one_mul]
  let W := fun i => w i/t
  have hw' : ∀ i, 0 ≤ W i := fun i => (div_pos (hw i) ht).le
  have hc' : ∀ i, W i ≤ c/t := fun i => div_le_div_of_nonneg_right (hcap i) ht.le
  have K : comparison p r W := by
    apply compare_tail h
    intro x hx
    apply ih
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hx
    · simp only [Fin.cons_succ,W]
      exact div_pos (hw _) ht
  rw [← scale_strict ht,divide_cons,divide_cons,divide_cons,triple_expand e]
  apply lt_add_of_pos_right
  rcases le_or_gt (variance p W) (cutoff r) with hv|hv
  · exact low_variance_gap e W (fun i => div_pos (hw i) ht) hc' hv K
  exact high_variance_gap e W hw' hc' hv


/-- The minorant is strict past the upper hinge. -/
lemma test_gap (h : Band p r) (ha : 0 < a) {z : ℝ} (hz : (1-p)*a < z) :
    (1-p)^2*p*(posSq (-(p*a)+z) - posSq (-(p*a)-z)) <
      (1-2*p)*(z*test p a z) := by
  have P := h.p0
  have Q := h.q0
  have A := mul_pos P ha
  have Z0 := (mul_pos Q ha).trans hz
  have D : p*a < z := by linarith only [hz,mul_pos (show 0 < 1-2*p by linarith [h.upper]) ha]
  have N : 0 < 2*p*(1-p)*a := by positivity
  simp only [posSq,test]
  rw [max_eq_left (show 0 ≤ -(p*a)+z by linarith),
    max_eq_right (show -(p*a)-z ≤ 0 by linarith),
    max_eq_left (show 0 ≤ z-p*a by linarith),
    max_eq_left (show 0 ≤ z-(1-p)*a by linarith),
    max_eq_right (show -z-2*p*(1-p)*a ≤ 0 by linarith)]
  have g : 0 < a*p^3+(p^2+(1-3*p))*z := by
    have H : 0 < 1-3*p := by linarith [h.upper]
    positivity
  linarith only [mul_pos (mul_pos Q (sub_pos.mpr hz)) g]

lemma dominant_gap [Nonempty (Fin m)] (h : Band p r) (ha : 0 < a) (hap : a ≤ p)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ (1-2*p)*a)
    (hs : a + ∑ i, w i = 1) : 0 < avg p w (score p a) := by
  have P := h.p0
  have Q := h.q0
  have hw0 := fun i => (hw i).le
  have s := secant P.le h.p1.le w hw0 (score p a) (test p a)
    (fun i => test_secant P.le h.p1.le (hw0 i) (hcap i)) 0
  simp only [zero_add] at s
  have b := avg_lt_at P h.p1 w (test_minorant P.le h.upper.le ha.le) (fun _ => true)
    (test_gap h ha (by rw [all_true]; exact mul_lt_mul_of_pos_left (by linarith [h.upper]) Q))
  rw [avg_smul,avg_sub,avg_smul] at b
  have R := reflect_sq P.le (by linarith [h.upper]) w hw0 (-(p*a))
  have g : 0 < avg p w (fun z => z * test p a z) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 1-2*p by linarith [h.upper])
    exact lt_of_le_of_lt (mul_nonneg (by positivity) (sub_nonneg.mpr R)) b
  exact pos_of_mul_pos_right (g.trans_le s) (variance_pos P h.p1 w hw).le

lemma pair_gap [Nonempty (Fin m)] (h : Band p r) (ha : b ≤ a) (hb : 0 < b) (hap : a ≤ p)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ i, 2*w i ≤ b)
    (hs : a + (b + ∑ i, w i) = 1) :
    p < avg p (Fin.cons a (Fin.cons b w)) strictWin := by
  have I : p ≤ avg p (Fin.cons (a+b) w) strictWin := by
    apply strict_strip h _ _ (by omega)
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · linarith
    exact hw _
  unfold strictWin at I
  rw [split_score] at I
  unfold score at I
  rw [avg_sub,avg_smul,avg_smul] at I
  have J := pair_middle h ha hb w hw hc
  have N : avg p w (fun _ => 0) < avg p w (fun y => if p*(a+b) < y then 1 else 0) := by
    refine avg_lt_at h.p0 h.p1 w (fun y => by split <;> norm_num) (fun _ => true) ?_
    have ht : p*(a+b) < (1-p)*(∑ i, w i) := by
      have ex : (∑ i, w i) = 1-a-b := by linarith
      rw [ex]
      linarith only [ha,hap,h.upper]
    rw [all_true,if_pos ht]
    norm_num
  rw [avg_const] at N
  rw [pair_expand]
  linarith only [mul_le_mul_of_nonneg_left I h.p0.le,
    mul_nonneg (mul_nonneg h.p0.le h.q0.le) J,
    mul_pos (mul_pos h.q0 (show 0 < 1-2*p by linarith [h.upper])) N]

lemma take_max_sum (p : ℝ) (w : Fin (m+1) → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (a : ℝ) (v : Fin m → ℝ), 0 < a ∧ (∀ i, 0 < v i) ∧ (∀ i, v i ≤ a) ∧
      (∀ s : ℝ, (∀ i, w i ≤ s) → a ≤ s) ∧ ((∑ i, w i) = a + ∑ i, v i) ∧
      (∀ f : ℝ → ℝ, avg p w f = avg p (Fin.cons a v) f) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨w i,fun j => w (i.succAbove j),hw i,fun j => hw _,fun j => hi _ (Finset.mem_univ _),
    fun _ e => e i,Fin.sum_univ_succAbove w i,?_⟩
  intro f
  unfold avg Z mass
  conv_lhs => rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i)]
  conv_rhs => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.insertNthEquiv_apply, Fin.consEquiv_apply]
  conv_lhs => rw [Fin.prod_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
  conv_rhs => rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.cons_zero,Fin.cons_succ]

/-- The upper strip is strictly above the bound when no single bit suffices. -/
lemma upper_gap (h : Band p r) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hsmall : ∀ i, w i ≤ p) :
    p < avg p w strictWin := by
  have dim : 4 ≤ m := by
    by_contra! hdim
    have H := sum_le_sum (s := univ) (fun i _ => hsmall i)
    rw [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have L : (m:ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    linarith only [H,h.upper,mul_le_mul_of_nonneg_right L h.p0.le]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' dim
  obtain ⟨a,u,ha,hu,ua,aw,sa,e⟩ := take_max_sum p w hw
  obtain ⟨b,v,hb,hv,vb,ub,sb,f⟩ := take_max_sum p u hu
  have ba := ub a ua
  have hap := aw p hsmall
  rw [sa,sb] at hs
  rw [e,prepend_avg a f]
  by_cases dom : b ≤ (1-2*p)*a
  · have W : ∀ i, 0 < (Fin.cons b v : Fin (n+3) → ℝ) i := by
      intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact hb
      exact hv _
    have cap : ∀ i, (Fin.cons b v : Fin (n+3) → ℝ) i ≤ (1-2*p)*a := by
      intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact dom
      exact (vb _).trans dom
    unfold strictWin
    rw [split_score]
    apply lt_add_of_pos_right
    apply dominant_gap h ha hap _ W cap
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] using hs
  obtain ⟨c,x,hc,hx,xc,vc,sc,g⟩ := take_max_sum p v hv
  have cb := vc b vb
  rw [prepend_avg a (prepend_avg b g)]
  by_cases sep : 2*c ≤ b
  · apply pair_gap h ba hb hap
    · intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact hc
      exact hx _
    · intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact sep
      exact le_trans (mul_le_mul_of_nonneg_left (xc _) (by norm_num)) sep
    · rw [sc] at hs
      simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] using hs
  exact comparable_gap h ba cb hc (le_of_not_ge dom) (le_of_not_ge sep) x hx xc
    (fun v hv => strict_strip h _ v (by omega) hv)

lemma above_eq_avg (w : Fin m → ℝ) (hs : ∑ i, w i = 1) :
    above w p p = avg p w strictWin := by
  have E (x : Fin m → Bool) : Z p w x = total w x - p := by
    simp [Z,total,mul_sub,sum_sub_distrib,← sum_mul,hs]
  simp only [above,avg,strictWin,E,sub_pos]


/-- The right-limit proof works unchanged if some of the coefficients vanish. -/
lemma above_nonnegative (hp : 0 ≤ p) (h3 : p < 1/3) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : p ≤ above w p p := by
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
  refine le_trans (allow_zero t (OMA.solution t pos.le ht.le) m w hw hs) ?_
  change hit w t t ≤ above w p t
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (mass_pos pos (by linarith) x).le
  split_ifs <;> first | norm_num; done | linarith


lemma partition_small (hp : 0 < p) (h3 : p < 1/3) (w : Fin m → ℝ)
    (hs : ∑ i, w i = 1) (hw : ∀ i, w i ≤ p) :
    ∃ x : Fin m → Bool, p < total w x ∧ total w x < 1-p := by
  let L : Finset (Finset (Fin m)) := univ.filter (fun s => (∑ i ∈ s, w i) ≤ p)
  have he : ∅ ∈ L := by simp [L,hp.le]
  obtain ⟨s,hmem,hmax⟩ := Finset.exists_max_image L Finset.card ⟨∅,he⟩
  have hlow := (mem_filter.mp hmem).2
  obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
    by_contra! h
    have H : s = univ := eq_univ_of_forall h
    rw [H,hs] at hlow
    linarith
  have hwin : p < ∑ j ∈ insert i s, w j := by
    by_contra! h
    have H := hmax (insert i s) (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [card_insert_of_notMem hi] at H
    omega
  refine ⟨fun j => decide (j ∈ insert i s),?_⟩
  have E : total w (fun j => decide (j ∈ insert i s)) = ∑ j ∈ insert i s, w j := by
    simp [total, ← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [E]
  refine ⟨hwin,?_⟩
  rw [sum_insert hi]
  linarith only [hw i,hlow,h3]

def rest (w : Fin m → ℝ) (x : Fin m → Bool) : Fin m → ℝ :=
  fun i => if x i then 0 else w i

lemma rest_total (w : Fin m → ℝ) (x : Fin m → Bool) (hs : ∑ i, w i = 1) :
    (∑ i, rest w x i) + total w x = 1 := by
  unfold total
  rw [← sum_add_distrib]
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro i _
  cases h : x i <;> simp [rest,h]

/-- First choose x at bias p, then thin its complement at bias u. -/
lemma disjoint_strict {u : ℝ} (he : (1-p)*u=p) (w : Fin m → ℝ) :
    above w p p = ∑ x, mass p x * above (rest w x) p u := by
  let coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r
  let d (a : Bool × Bool) := coin p a.1 * coin u a.2
  let f (a : Bool × Bool) := !a.1 && a.2
  have hd : ∑ a, d a = 1 := by
    simp [Fintype.sum_prod_type, d, coin]
    ring
  have H := balanced_of_true d f p hd (by simpa [Fintype.sum_prod_type, f, d, coin] using he)
  have J : above w p p = ∑ x : Fin m → Bool × Bool, (∏ i, d (x i)) *
      (if p < total w (f ∘ x) then 1 else 0) := by
    simpa only [above,mass,H] using product_pushforward (I := Fin m) f d
      (fun y => if p < total w y then 1 else 0)
  rw [J]
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  unfold above
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change (∏ i, coin p (x i) * coin u (y i)) *
    (if p < total w (fun i => !x i && y i) then 1 else 0) = _
  rw [Finset.prod_mul_distrib, mul_assoc]
  have h : total w (fun i => !x i && y i) = total (rest w x) y := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp [rest,h]
  rw [h]
  rfl

lemma above_pos (hp : 0 < p) (h1 : p < 1) (w : Fin m → ℝ) {t : ℝ}
    (h : t < ∑ i, w i) : 0 < above w t p := by
  refine sum_pos' ?_ ⟨fun _ => true, mem_univ _, ?_⟩
  · intro x _
    have := mass_pos hp h1 x
    split <;> positivity
  · simpa [total,h] using mass_pos hp h1 (fun _ : Fin m => true)

/-- A partition into two winning sets gives slack in the transfer argument. -/
lemma small_gap (hp : 0 < p) (h4 : p < 1/4) (w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hsmall : ∀ i, w i ≤ p) :
    p < above w p p := by
  let u := p/(1-p)
  have Q : 0 < 1-p := by linarith
  have pu : 0 < u := div_pos hp Q
  have hu : u < 1/3 := (div_lt_iff₀ Q).mpr (by linarith)
  have he : (1-p)*u = p := by unfold u; field_simp
  have h1 : p < 1 := by linarith
  have hu1 : u < 1 := by linarith
  have H (x : Fin m → Bool) :
      (if p < total w x then 0 else u) ≤ above (rest w x) p u := by
    split
    · apply sum_nonneg
      intro y _
      have := mass_pos pu hu1 y
      split <;> positivity
    next hx =>
      let v := rest w x
      let S := ∑ i, v i
      have ha : S + total w x = 1 := rest_total w x hs
      have S0 : 0 < S := by linarith
      have h0 : ∀ i, 0 ≤ v i/S := by
        intro i
        apply div_nonneg _ S0.le
        unfold v rest
        split <;> simp [(hw i).le]
      have hsum : ∑ i, v i/S = 1 := by rw [← sum_div,div_self S0.ne']
      apply (above_nonnegative pu.le hu _ h0 hsum).trans
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (mass_pos pu hu1 y).le
      have eq : total (fun i => v i/S) y = total v y / S := by
        simp only [total,Finset.sum_div,div_mul_eq_mul_div]
      rw [eq]
      by_cases good : u < total v y / S
      · have hg := (lt_div_iff₀ S0).mp good
        have hf := mul_le_mul_of_nonneg_right (show 1-p ≤ S by linarith) pu.le
        have hxy : p < total (rest w x) y := by
          change p < total v y
          linarith only [hg,hf,he]
        rw [if_pos good,if_pos hxy]
      · rw [if_neg good]
        split <;> norm_num
  have K : ∑ x : Fin m → Bool, mass p x * (if p < total w x then 0 else u) =
      u*(1-above w p p) := by
    rw [← mass_one p m]
    unfold above
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> ring
  have L : u*(1-above w p p) < above w p p := by
    rw [← K,disjoint_strict he]
    apply sum_lt_sum
    · exact fun x _ => mul_le_mul_of_nonneg_left (H x) (mass_pos hp h1 x).le
    obtain ⟨x,hitx,room⟩ := partition_small hp (by linarith) w hs hsmall
    refine ⟨x,mem_univ _,mul_lt_mul_of_pos_left ?_ (mass_pos hp h1 x)⟩
    rw [if_pos hitx]
    apply above_pos pu hu1
    linarith only [room,rest_total w x hs]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+u by positivity)
  linarith only [L,he]

lemma above_split (w : Fin (m+1) → ℝ) (i : Fin (m+1)) (u t : ℝ) :
    above w u t = (1-t) * above (fun j => w (i.succAbove j)) u t +
      t * above (fun j => w (i.succAbove j)) (u-w i) t := by
  unfold above
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => Bool) i), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.insertNthEquiv_apply, mul_sum, mass, total]
  rw [add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro x _
  all_goals
    conv_lhs => rw [Fin.prod_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove, Bool.false_eq_true,
      if_false, if_true, mul_zero, mul_one, zero_add, mul_assoc, sub_lt_iff_lt_add']

lemma above_large (hp : 0 < p) (h3 : p < 1/3) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (i : Fin m) (hi : p < w i) :
    above w p p = p ↔ 1-p ≤ w i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let v := fun j => w (i.succAbove j)
    rw [Fin.sum_univ_succAbove w i] at hs
    have win : above v (p-w i) p = 1 := by
      refine Eq.trans ?_ (mass_one p m)
      apply sum_congr rfl
      intro x _
      have hx : 0 ≤ total v x := by
        apply sum_nonneg
        intro j _
        have hv : 0 < v j := hw _
        split <;> positivity
      rw [if_pos (show p - w i < total v x by linarith),mul_one]
    rw [above_split w i p p, win, mul_one]
    change (1-p)*above v p p + p = p ↔ _
    constructor
    · intro he
      by_contra! h
      have hh : p < ∑ j, v j := by dsimp [v]; linarith
      have K := mul_pos (show 0 < 1-p by linarith) (above_pos hp (by linarith) v hh)
      linarith
    · intro h
      have H : (∑ j, v j) ≤ p := by dsimp [v]; linarith
      have loss : above v p p = 0 := by
        apply sum_eq_zero
        intro x _
        have hx : total v x ≤ p := by
          apply le_trans _ H
          apply sum_le_sum
          intro j _
          have hv : 0 < v j := hw _
          split <;> simp [hv.le]
        rw [if_neg (not_lt.mpr hx), mul_zero]
      rw [loss,mul_zero,zero_add]

/-- Equality in the strict-event bound is equivalent to a weight at least 1-p. -/
theorem strict_equality_iff (hp : 0 < p) (h3 : p < 1/3) (w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    above w p p = p ↔ ∃ i, 1-p ≤ w i := by
  constructor
  · intro he
    by_cases small : ∀ i, w i ≤ p
    · exfalso
      apply (ne_of_gt _ : above w p p ≠ p) he
      rcases lt_or_ge p (1/4) with h4|h4
      · exact small_gap hp h4 w hw hs small
      rw [above_eq_avg w hs]
      exact upper_gap (r := (1-p)/p) ⟨h4,h3,div_mul_cancel₀ _ hp.ne'⟩ w hw hs small
    push Not at small
    obtain ⟨i,hi⟩ := small
    exact ⟨i,(above_large hp h3 w hw hs i hi).mp he⟩
  rintro ⟨i,hi⟩
  exact (above_large hp h3 w hw hs i (by linarith)).mpr hi

end

end WeightedBernoulli.Sharpness
