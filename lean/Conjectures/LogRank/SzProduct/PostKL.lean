import Conjectures.LogRank.SzProduct.Base

/- Posterior selection and mass transfer for the end of Song–Zhang, Lemma 3.11.
An exponential tilt on a single event suffices, including when its complement
has zero mass. -/

namespace SZC.Post
open Finset
noncomputable section

variable {Y Z : Type} [Fintype Y] [Fintype Z]

def KL (ρ q : Y → ℝ) := ∑ j, ρ j * Real.log (ρ j / q j)

lemma tilt_atom {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : ℝ) :
    a * t ≤ a * Real.log (a / b) + b * Real.exp t - a := by
  rcases ha.eq_or_lt with hz|hp
  · subst a
    simpa using (mul_pos hb (Real.exp_pos t)).le
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp t / (a / b) by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' (div_pos hp hb).ne', Real.log_exp] at h
  have he : a * (Real.exp t / (a / b)) = b * Real.exp t := by field_simp
  have hm := mul_le_mul_of_nonneg_left h ha
  rw [mul_sub, mul_sub, he, mul_one] at hm
  linarith only [hm]

lemma tilt {ρ q : Y → ℝ} (hρ : Law ρ) (hq : Full q) (t : Y → ℝ) :
    ∑ j, ρ j * t j ≤ KL ρ q + (∑ j, q j * Real.exp (t j)) - 1 := by
  have h := sum_le_sum (s := (univ : Finset Y))
    (fun j _ => tilt_atom (hρ.1 j) (hq.1 j) (t j))
  simpa only [KL, sum_sub_distrib, sum_add_distrib, hρ.2] using h

lemma KL_nonneg {ρ q : Y → ℝ} (hρ : Law ρ) (hq : Full q) : 0 ≤ KL ρ q := by
  simpa [hq.2] using tilt hρ hq (fun _ => 0)

lemma event_mass {ρ q : Y → ℝ} (hρ : Law ρ) (hq : Full q) (B : Finset Y)
    (hB : 3/4 ≤ ∑ j ∈ B, ρ j) (D : ℝ) (hd : 1 ≤ D) (hkl : KL ρ q ≤ 2 * D) :
    Real.exp (-(4 * D)) ≤ ∑ j ∈ B, q j := by
  classical
  let t := fun j => if j ∈ B then 4 * D else 0
  have ht : ∑ j, ρ j * t j = (∑ j ∈ B, ρ j) * (4 * D) := by
    simp only [t, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_mul]
  have hq' : ∑ j, q j * Real.exp (t j) ≤ 1 + (∑ j ∈ B, q j) * Real.exp (4 * D) := by
    calc
      _ ≤ ∑ j, (q j + if j ∈ B then q j * Real.exp (4 * D) else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j ∈ B
        · simpa [t, hj] using add_le_add_left (hq.1 j).le (q j * Real.exp (4 * D))
        · simp [t,hj]
      _ = _ := by
        rw [sum_add_distrib, hq.2, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_mul]
  have hu := tilt hρ hq t
  rw [ht] at hu
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith only [hd, hu, hkl, hq', mul_le_mul_of_nonneg_right hB (show 0 ≤ D by linarith)]

lemma some_le {w f : Z → ℝ} (hw : Law w) {r : ℝ} (h : ∑ z, w z * f z ≤ r) :
    ∃ z, f z ≤ r := by
  obtain ⟨z,hz⟩ := hw.support
  by_contra! hn
  have hs : ∑ i, w i * r < ∑ i, w i * f i :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i).le (hw.1 i))
      ⟨z, mem_univ z, mul_lt_mul_of_pos_left (hn z) hz⟩
  rw [← sum_mul, hw.2, one_mul] at hs
  exact hs.not_ge h

/-- Optimize one weighted sum instead of applying two independent Markov bounds. -/
lemma select {w : Z → ℝ} {q : Y → ℝ} {ρ : Z → Y → ℝ} {I d : ℝ}
    (hq : Full q) (hw : Law w) (hρ : ∀ z, Law (ρ z)) (hd : 0 ≤ d)
    (hI : ∑ z, w z * KL (ρ z) q ≤ I) {R : Z → ℝ} (hr : ∀ z, 0 ≤ R z)
    (he : 128 * d * (∑ z, w z * R z) ≤ 1) :
    0 ≤ I ∧ ∃ z, KL (ρ z) q ≤ 2 * (I + 1) ∧ 4 * d * R z ≤ 1/16 := by
  have hn : 0 ≤ I :=
    (sum_nonneg fun z _ => mul_nonneg (hw.1 z) (KL_nonneg (hρ z) hq)).trans hI
  have hp : 0 < I + 1 := by linarith
  let F := fun z => KL (ρ z) q + ((I + 1) * (128 * d)) * R z
  have hcost : ∑ z, w z * F z ≤ 2 * (I + 1) := by
    calc
      _ = (∑ z, w z * KL (ρ z) q) + (I + 1) * (128 * d * ∑ z, w z * R z) := by
        simp only [F, mul_add, sum_add_distrib]
        congr 1
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => by ring
      _ ≤ _ := by linarith only [hI, mul_le_mul_of_nonneg_left he hp.le]
  obtain ⟨z,hz⟩ := some_le hw hcost
  dsimp only [F] at hz
  refine ⟨hn, z, ?_, ?_⟩
  · exact (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hp.le (mul_nonneg (by norm_num) hd)) (hr z))).trans hz
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hz, KL_nonneg (hρ z) hq]

end
end SZC.Post
