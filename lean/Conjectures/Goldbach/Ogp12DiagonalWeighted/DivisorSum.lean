import Conjectures.Goldbach.Ogp12DiagonalWeighted.RootModes
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction
noncomputable section

def labels (a b U V q : ℕ) : Finset ℕ :=
  (Icc 1 (U * V)).filter fun d => Odd d ∧ d.Coprime (a * b * q)

def leading (V d : ℕ) : ℝ := if d ≤ V then (moebius d : ℝ) else 0

def constantPart (U V d : ℕ) : ℝ := -(leading V d * Real.log d + shortCoeff U V d)

def divisorWeight (U V n d : ℕ) : ℝ := leading V d * Real.log n + constantPart U V d

def mainCoeff (a b U V q : ℕ) : ℝ :=
  ∑ d ∈ labels a b U V q, constantPart U V d * (roots a b d / (d : ℝ))

def logCoeff (a b U V q : ℕ) : ℝ :=
  ∑ d ∈ labels a b U V q, leading V d * (roots a b d / (d : ℝ))

def nonzeroModes (a b U V q : ℕ) (z : ℕ × ℤ) : ℝ :=
  ∑ d ∈ labels a b U V q, divisorWeight U V (normSq a b z) d * modes a b d z

lemma primitive_norm {a b : ℕ} (ha : 0 < a) {X : ℝ} {q c : ℕ} (hc : c.Coprime q)
    {z : ℕ × ℤ} (hz : z ∈ primitivePairs a b X q c) :
    1 ≤ normSq a b z ∧ (normSq a b z).Coprime (a * b * q) := by
  obtain ⟨hr, _, _, hcop_ab⟩ := mem_filter.mp hz
  have hm := (mem_filter.mp hr).1
  have he : Nat.ModEq q (normSq a b z) c := (mem_pairs.mp hm).2.2.2.2.2
  have hcop_q : (normSq a b z).Coprime q := he.gcd_eq.trans hc
  exact ⟨(mem_Icc.mp (normSq_mem ha hm)).1, hcop_ab.mul_right hcop_q⟩

lemma labels_dividing {a b n U V q : ℕ} (hn : 1 ≤ n) (ho : Odd n)
    (hc : n.Coprime (a * b * q)) :
    (labels a b U V q).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ≤ U * V) := by
  ext d
  simp only [labels, mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2, by omega⟩, h.1.1.2⟩, fun h =>
    ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, ho.of_dvd_nat h.1.1, hc.coprime_dvd_left h.1.1⟩, h.1.1⟩⟩

lemma leading_sum {U V n : ℕ} (hu : 1 ≤ U) :
    (∑ d ∈ n.divisors with d ≤ U * V, leading V d * (Real.log n - Real.log d)) =
      ∑ d ∈ n.divisors with d ≤ V, (moebius d : ℝ) * Real.log (n / d : ℕ) := by
  have hs : (n.divisors.filter fun d => d ≤ V) ⊆ (n.divisors.filter fun d => d ≤ U * V) := by
    intro d hd
    obtain ⟨hd, hv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, hv.trans (Nat.le_mul_of_pos_left _ hu)⟩
  symm
  refine Eq.trans (b := ∑ d ∈ n.divisors with d ≤ V, leading V d * (Real.log n - Real.log d)) ?_ ?_
  · refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd, hv⟩ := mem_filter.mp hd
    have hp := Nat.pos_of_mem_divisors hd
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
    rw [leading, ite_eq_left hv, Nat.cast_div_charZero hd,
      Real.log_div (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hp.ne')]
  · refine sum_subset hs fun d hd hnot => ?_
    have h : ¬ d ≤ V := fun h => hnot (mem_filter.mpr ⟨(mem_filter.mp hd).1, h⟩)
    rw [leading, ite_eq_right h, zero_mul]

lemma typeI_as_labels {a b n U V q : ℕ} (hu : 1 ≤ U) (hn : 1 ≤ n) (ho : Odd n)
    (hc : n.Coprime (a * b * q)) :
    typeI U V n = ∑ d ∈ labels a b U V q, divisorWeight U V n d * (if d ∣ n then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [labels_dividing hn ho hc, typeI, ← leading_sum hu, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold divisorWeight constantPart
  ring

theorem typeI_modes {a b : ℕ} (ha : 0 < a) {X : ℝ} {q c U V : ℕ} (hu : 1 ≤ U)
    (hc : c.Coprime q) {z : ℕ × ℤ} (hz : z ∈ primitivePairs a b X q c) :
    typeI U V (normSq a b z) = nonzeroModes a b U V q z +
      (Real.log (normSq a b z) * logCoeff a b U V q + mainCoeff a b U V q) := by
  obtain ⟨hn, hcop⟩ := primitive_norm ha hc hz
  obtain ⟨_, hp, ho, _⟩ := mem_filter.mp hz
  rw [typeI_as_labels hu hn ho hcop, nonzeroModes, logCoeff, mainCoeff, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd_mem := mem_filter.mp hd
  have hdb : d.Coprime b := (Nat.Coprime.coprime_mul_right_right hd_mem.2.2).coprime_mul_left_right
  rw [divisor_modes (mem_Icc.mp hd_mem.1).1 hdb hp, divisorWeight]
  ring

def highSum (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ d ∈ labels a b (smallCut X θ) (largeCut X) q, ∑ z ∈ primitivePairs a b X q c,
    Real.log z.1 * divisorWeight (smallCut X θ) (largeCut X) (normSq a b z) d * modes a b d z

def axisSum (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c, Real.log z.1

def axisLogSum (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c, Real.log z.1 * Real.log (normSq a b z)

theorem firstSum_modes {a b : ℕ} (ha : 0 < a) {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 1 / 8)
    {q c : ℕ} (hc : c.Coprime q) :
    firstSum a b X θ q c = highSum a b X θ q c +
      (axisLogSum a b X q c * logCoeff a b (smallCut X θ) (largeCut X) q +
       axisSum a b X q c * mainCoeff a b (smallCut X θ) (largeCut X) q) := by
  have hu : 1 ≤ smallCut X θ :=
    Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ.le))
  rw [firstSum, highSum, axisLogSum, axisSum, sum_comm (s := labels a b _ _ q), sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [typeI_modes ha hu hc hz, nonzeroModes, mul_add, mul_sum]
  simp only [mul_assoc, mul_add]

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
