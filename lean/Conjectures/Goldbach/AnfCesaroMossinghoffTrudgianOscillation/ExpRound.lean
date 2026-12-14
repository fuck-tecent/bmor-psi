import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpSeries

/-! Error control for the integer Horner polynomial.
The error is measured in integer units, before division by the scale. -/

noncomputable section
namespace CesOsc.ExpEval
open Fixed

private theorem step_bounds {s t p d u c w : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hps : p ≤ s) (hd : 2 ≤ d)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (ht' : 0 ≤ s*u-t) (ht'' : s*u-t < 1)
    (hc : |p-s*c| ≤ 4)
    (hw : 0 ≤ t*(s-p)/s/d - w) (hw' : t*(s-p)/s/d - w < 1) :
    w ≤ s ∧ |w-s*(u*(1-c)/d)| ≤ 4 := by
  have hd' : 0 < d := by linarith
  have ht₀ : t ≤ s := by nlinarith
  have hf : 0 ≤ (s-p)/s := div_nonneg (by linarith) hs.le
  have hf' : (s-p)/s ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
  have hlow : t * (s-p) / s ≤ s := by
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_right ht hf').trans ht₀
  have hu₁ : |(s*u-t)*((s-p)/s)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht' hf)]
    exact (mul_le_of_le_one_right ht' hf').trans ht''.le
  have hu₂ : |u*(p-s*c)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hu]
    exact (mul_le_mul hu' hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have herr : |s*(u*(1-c)) - t*(s-p)/s| ≤ 3 := by
    rw [show s*(u*(1-c)) - t*(s-p)/s = (s*u-t)*((s-p)/s) + u*(p-s*c) by
      field_simp
      ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hdiv : |s*(u*(1-c)/d) - t*(s-p)/s/d| ≤ 2 := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hd', div_le_iff₀ hd']
    linarith
  constructor
  · have hs' : t * (s-p) / s / d ≤ s := (div_le_iff₀ hd').mpr (by nlinarith)
    linarith
  · rw [abs_le] at hdiv ⊢
    constructor <;> linarith

theorem horner_bounds (k t : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (ht : 0 ≤ (S k : ℝ) * u - t) (ht' : (S k : ℝ) * u - t < 1) (n j : ℕ) :
    cosHorner k (S k) t n j ≤ S k ∧
    |(cosHorner k (S k) t n j : ℝ) - S k * exactHorner u n j| ≤ 4 := by
  induction n generalizing j with
  | zero => simp [cosHorner, exactHorner]
  | succ n ih =>
    obtain ⟨hp,hc⟩ := ih (j+1)
    let p := cosHorner k (S k) t n (j+1)
    have hd : 2 ≤ cosDen j := by unfold cosDen; nlinarith
    have hw := div_bounds (t * (S k - p)) (S k * cosDen j)
      (Nat.mul_pos (S_pos _) (by omega))
    have hwdef : cosStep k (S k) t j p = t * (S k - p) / (S k * cosDen j) := by
      change Nat.shiftRight (t * (S k - p)) k / cosDen j = _
      rw [shift_eq_div, Nat.div_div_eq_div_mul]
    rw [← hwdef, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_mul, ← div_div] at hw
    have bounds := step_bounds (cast_S_pos k) (Nat.cast_nonneg t) (Nat.cast_nonneg p)
      (by exact_mod_cast hp) (by exact_mod_cast hd) hu hu' ht ht' hc hw.1 hw.2
    rw [cosHorner, exactHorner]
    exact ⟨by exact_mod_cast bounds.1, bounds.2⟩

end CesOsc.ExpEval
