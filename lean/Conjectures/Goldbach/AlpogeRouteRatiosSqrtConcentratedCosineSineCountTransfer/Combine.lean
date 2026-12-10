import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineCountTransfer.Half

namespace CountTransfer
open Finset

theorem combine (S : Finset ℝ) (m n : ℝ → ℕ) (H : ℝ → ℂ)
    (A B C D u v r : ℂ)
    (ha : r*A = (∑ i ∈ S, (m i : ℂ)*H i) + u)
    (hb : r*B = (∑ i ∈ S, (m i : ℂ)*H (-i)) + u)
    (hc' : r*C = (∑ i ∈ S, (n i : ℂ)*H i) + v)
    (hd : r*D = (∑ i ∈ S, (n i : ℂ)*H (-i)) + v) :
    r*((A+B)/2-(C+D)/2) =
      (∑ i ∈ S, (((m i : ℝ) - (n i : ℝ) : ℝ) : ℂ) * hc H |i|) + (u-v) ∧
    r*((A-B)/(2*Complex.I)-(C-D)/(2*Complex.I)) =
      ∑ i ∈ S, ((((m i : ℝ) - (n i : ℝ))*sgn i : ℝ) : ℂ) * hs H |i| := by
  have he : (∑ i ∈ S, (((m i : ℝ)-(n i : ℝ) : ℝ) : ℂ)*hc H |i|) =
      ((∑ i ∈ S, (m i : ℂ)*H i) + (∑ i ∈ S, (m i : ℂ)*H (-i)) -
       ((∑ i ∈ S, (n i : ℂ)*H i) + (∑ i ∈ S, (n i : ℂ)*H (-i))))/2 := by
    simp only [hc_abs]
    calc
      _ = ∑ i ∈ S, (((m i : ℂ)*H i + (m i : ℂ)*H (-i)) -
          ((n i : ℂ)*H i + (n i : ℂ)*H (-i)))/2 := by
        apply sum_congr rfl
        intro i hi
        simp only [hc, Complex.ofReal_sub, Complex.ofReal_natCast]
        ring
      _ = _ := by rw [← sum_div]; simp only [sum_sub_distrib, sum_add_distrib]
  have ho : (∑ i ∈ S, ((((m i : ℝ)-(n i : ℝ))*sgn i : ℝ) : ℂ)*hs H |i|) =
      ((∑ i ∈ S, (m i : ℂ)*H i) - (∑ i ∈ S, (m i : ℂ)*H (-i)) -
       ((∑ i ∈ S, (n i : ℂ)*H i) - (∑ i ∈ S, (n i : ℂ)*H (-i))))/(2*Complex.I) := by
    simp only [Complex.ofReal_mul, mul_assoc, hs_abs]
    calc
      _ = ∑ i ∈ S, (((m i : ℂ)*H i - (m i : ℂ)*H (-i)) -
          ((n i : ℂ)*H i - (n i : ℂ)*H (-i)))/(2*Complex.I) := by
        apply sum_congr rfl
        intro i hi
        simp only [hs, Complex.ofReal_sub, Complex.ofReal_natCast]
        ring
      _ = _ := by rw [← sum_div]; simp only [sum_sub_distrib]
  constructor
  · rw [he, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_add, mul_add, ha, hb, hc', hd]
    ring
  · rw [ho, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_sub, mul_sub, ha, hb, hc', hd]
    ring

end CountTransfer
