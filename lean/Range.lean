import StrictEquality

/-!
Sharp parameter ranges for the two inequalities. For the counterexamples we
compute the law for two and three equal summands. See also Proposition 7 of
Milojević and Sudakov, arXiv:2606.30287.
-/

open Finset WeightedBernoulli.Sharpness WeightedBernoulli.Transfer
namespace WeightedBernoulli.Range
noncomputable section

/-- All finite positive weight vectors of total weight one. -/
def universal (p : ℝ) : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → p ≤ hit w p p

/-- The same property for the strict event. -/
def universalStrict (p : ℝ) : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → p ≤ above w p p

variable {p : ℝ}

private lemma hit_step (m : ℕ) (a u p : ℝ) :
    hit (fun _ : Fin (m+1) => a) u p =
    (1-p) * hit (fun _ : Fin m => a) u p +
    p * hit (fun _ : Fin m => a) (u-a) p :=
  hit_split _ 0 _ _

private lemma above_step (m : ℕ) (a u p : ℝ) :
    above (fun _ : Fin (m+1) => a) u p =
    (1-p) * above (fun _ : Fin m => a) u p +
    p * above (fun _ : Fin m => a) (u-a) p :=
  above_split _ 0 _ _

private lemma thirds (h : 1/3 < p) (h' : p < 1/2) :
    hit (fun _ : Fin 3 => 1/3) p p < p := by
  rw [hit_step 2, hit_step 1, hit_step 1]
  repeat rw [hit_step 0]
  simp only [hit, total, Centered.mass, Fintype.sum_unique, Finset.univ_eq_empty,
    Finset.sum_empty, Finset.prod_empty]
  have hs : 0 < p*(1-2*p)*(1-p) := by
    have H₀ : 0 < p := by linarith
    have H₁ : 0 < 1-2*p := by linarith
    have H₂ : 0 < 1-p := by linarith
    positivity
  split_ifs <;> linarith

private lemma halves (h : 1/2 < p) (h' : p < 1) :
    hit (fun _ : Fin 2 => 1/2) p p < p := by
  rw [hit_step 1, hit_step 0, hit_step 0]
  simp only [hit, total, Centered.mass, Fintype.sum_unique, Finset.univ_eq_empty,
    Finset.sum_empty, Finset.prod_empty]
  have hs := mul_pos (show 0 < p by linarith) (sub_pos.mpr h')
  split_ifs <;> linarith

/-- The complete set of biases for the non-strict event. -/
theorem admissible (hp : 0 ≤ p) (h1 : p ≤ 1) :
    universal p ↔ p ≤ 1/3 ∨ p = 1/2 ∨ p = 1 := by
  constructor
  · intro H
    rcases le_or_gt p (1/3) with h|h
    · exact Or.inl h
    right
    rcases lt_trichotomy p (1/2) with h'|h'|h'
    · exact ((thirds h h').not_ge (H 3 (fun _ => 1/3) (by decide)
        (by intros; norm_num) (by norm_num))).elim
    · exact Or.inl h'
    rcases h1.eq_or_lt with he|hl
    · exact Or.inr he
    exact ((halves h' hl).not_ge (H 2 (fun _ => 1/2) (by decide)
      (by intros; norm_num) (by norm_num))).elim
  · rintro (h|rfl|rfl) m w hm hw hs
    · exact OMA.solution p hp h m w hm hw hs
    · change 1/2 ≤ OMA.S_arxiv_2606_30287.probAboveMean m w (1/2)
      simpa using reciprocal 2 (by decide) m w hs
    · change 1 ≤ OMA.S_arxiv_2606_30287.probAboveMean m w 1
      simpa using reciprocal 1 (by decide) m w hs

/-- The complete set of biases for the strict event. -/
theorem admissible_strict (hp : 0 ≤ p) (h1 : p ≤ 1) :
    universalStrict p ↔ p < 1/3 := by
  constructor
  · intro H
    have nonstrict : universal p := by
      intro m w hm hw hs
      refine le_trans (H m w hm hw hs) ?_
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ =>
        by split <;> first | exact hp | exact sub_nonneg.mpr h1)
      split_ifs <;> linarith
    rcases (admissible hp h1).mp nonstrict with h|rfl|rfl
    · rcases h.lt_or_eq with hl|rfl
      · exact hl
      have hh := H 3 (fun _ => 1/3) (by decide) (by intros; norm_num) (by norm_num)
      rw [above_step 2, above_step 1, above_step 1] at hh
      repeat rw [above_step 0] at hh
      norm_num [above, total, Centered.mass] at hh
    · have hh := H 2 (fun _ => 1/2) (by decide) (by intros; norm_num) (by norm_num)
      rw [above_step 1, above_step 0, above_step 0] at hh
      norm_num [above, total, Centered.mass] at hh
    · have hh := H 1 (fun _ => 1) (by decide) (by intros; norm_num) (by norm_num)
      rw [above_step 0] at hh
      norm_num [above, total, Centered.mass] at hh
  · intro h m w hm hw hs
    exact strictly_above hp h w hm hw hs

end
end WeightedBernoulli.Range
