import Conjectures.Goldbach.Ogp12FiWeighted.RootModes
import Conjectures.Goldbach.Ogp12FiWeighted.Progressions

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset ArithmeticFunction
noncomputable section

def labels (U V q : ℕ) := (Icc 1 (U * V)).filter fun d => Odd d ∧ d.Coprime q

def leading (V d : ℕ) : ℝ := if d ≤ V then (moebius d : ℝ) else 0

def constantPart (U V d : ℕ) : ℝ := -(leading V d * Real.log d + shortCoeff U V d)

def divisorWeight (U V n d : ℕ) : ℝ := leading V d * Real.log n + constantPart U V d

def mainCoeff (U V q : ℕ) : ℝ := ∑ d ∈ labels U V q, constantPart U V d * (roots d / (d : ℝ))

def logCoeff (U V q : ℕ) : ℝ := ∑ d ∈ labels U V q, leading V d * (roots d / (d : ℝ))

def nonzeroModes (U V q : ℕ) (z : ℕ × ℤ) : ℝ :=
  ∑ d ∈ labels U V q, divisorWeight U V (normSq z) d * modes d z

lemma primitive_norm {X : ℝ} {q c : ℕ} (hc : c.Coprime q) {z : ℕ × ℤ}
    (hz : z ∈ primitivePairs X q c) : 1 ≤ normSq z ∧ (normSq z).Coprime q := by
  have hm := (mem_filter.mp (mem_filter.mp hz).1).1
  have he : Nat.ModEq q (normSq z) c := (mem_pairs.mp hm).2.2
  exact ⟨(mem_Icc.mp (norm_mem hm)).1, he.gcd_eq.trans hc⟩

lemma labels_dividing {n U V q : ℕ} (hn : 1 ≤ n) (ho : Odd n) (hc : n.Coprime q) :
    (labels U V q).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ≤ U * V) := by
  ext d
  simp only [labels, mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2, by omega⟩, h.1.1.2⟩, fun h =>
    ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, ho.of_dvd_nat h.1.1, hc.of_dvd_left h.1.1⟩, h.1.1⟩⟩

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

lemma typeI_as_labels {n U V q : ℕ} (hu : 1 ≤ U) (hn : 1 ≤ n) (ho : Odd n) (hc : n.Coprime q) :
    typeI U V n = ∑ d ∈ labels U V q, divisorWeight U V n d * (if d ∣ n then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [labels_dividing hn ho hc, typeI, ← leading_sum hu, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold divisorWeight constantPart; ring

theorem typeI_modes {X : ℝ} {q c U V : ℕ} (hu : 1 ≤ U) (hc : c.Coprime q) {z : ℕ × ℤ}
    (hz : z ∈ primitivePairs X q c) :
    typeI U V (normSq z) = nonzeroModes U V q z +
      (Real.log (normSq z) * logCoeff U V q + mainCoeff U V q) := by
  obtain ⟨hn, hcop⟩ := primitive_norm hc hz
  obtain ⟨_, hp, ho⟩ := mem_filter.mp hz
  rw [typeI_as_labels hu hn ho hcop, nonzeroModes, logCoeff, mainCoeff, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [divisor_modes (mem_Icc.mp (mem_filter.mp hd).1).1 hp, divisorWeight]
  ring

def highSum (X θ : ℝ) (q c : ℕ) :=
  ∑ d ∈ labels (smallCut X θ) (largeCut X) q, ∑ z ∈ primitivePairs X q c,
    Real.log z.1 * divisorWeight (smallCut X θ) (largeCut X) (normSq z) d * modes d z

def axisSum (X : ℝ) (q c : ℕ) := ∑ z ∈ primitivePairs X q c, Real.log z.1

def axisLogSum (X : ℝ) (q c : ℕ) := ∑ z ∈ primitivePairs X q c, Real.log z.1 * Real.log (normSq z)

theorem firstSum_modes {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 1 / 8) {q c : ℕ} (hc : c.Coprime q) :
    firstSum X θ q c = highSum X θ q c +
      (axisLogSum X q c * logCoeff (smallCut X θ) (largeCut X) q +
       axisSum X q c * mainCoeff (smallCut X θ) (largeCut X) q) := by
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ.le))
  rw [firstSum, highSum, axisLogSum, axisSum, sum_comm (s := labels _ _ q), sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [typeI_modes hu hc hz, nonzeroModes, mul_add, mul_sum]
  simp only [mul_assoc, mul_add]

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
