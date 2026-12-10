import Mathlib

namespace KcNpcShift

def rationalError (θ : ℝ) (h a : ℤ) : ℝ := (h : ℝ) * θ - (a : ℝ)

def rationalLabel (s a h ah : ℤ) : ℤ := s * ah - h * a

theorem error_difference (θ δ : ℝ) (h₁ h₂ a₁ a₂ : ℤ)
    (he₁ : |rationalError θ h₁ a₁| ≤ δ)
    (he₂ : |rationalError θ h₂ a₂| ≤ δ) :
    |rationalError θ (h₂ - h₁) (a₂ - a₁)| ≤ 2 * δ := by
  have h₁' := abs_le.mp he₁
  have h₂' := abs_le.mp he₂
  have hid : rationalError θ (h₂ - h₁) (a₂ - a₁) =
      rationalError θ h₂ a₂ - rationalError θ h₁ a₁ := by
    unfold rationalError
    push_cast
    ring
  rw [hid]
  apply abs_le.mpr
  constructor <;> linarith [h₁'.1, h₁'.2, h₂'.1, h₂'.2]

theorem label_identity (θ : ℝ) (s a h ah : ℤ) :
    (rationalLabel s a h ah : ℝ) =
      (h : ℝ) * rationalError θ s a - (s : ℝ) * rationalError θ h ah := by
  unfold rationalLabel rationalError
  push_cast
  ring

theorem label_bound (θ N S E δ : ℝ) (s a h ah : ℤ)
    (hN : 0 ≤ N) (hS : 0 ≤ S)
    (hh : |(h : ℝ)| ≤ N) (hs : |(s : ℝ)| ≤ S)
    (he : |rationalError θ s a| ≤ E)
    (hherr : |rationalError θ h ah| ≤ δ) :
    |(rationalLabel s a h ah : ℝ)| ≤ N * E + S * δ := by
  rw [label_identity θ s a h ah]
  calc
    _ ≤ |(h : ℝ) * rationalError θ s a| +
        |(s : ℝ) * rationalError θ h ah| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((h : ℝ) * rationalError θ s a)
          (-((s : ℝ) * rationalError θ h ah))
    _ = |(h : ℝ)| * |rationalError θ s a| +
        |(s : ℝ)| * |rationalError θ h ah| := by rw [abs_mul, abs_mul]
    _ ≤ N * E + S * δ := add_le_add
      (mul_le_mul hh he (abs_nonneg _) hN)
      (mul_le_mul hs hherr (abs_nonneg _) hS)

theorem same_label_relation (θ : ℝ) (s a h₁ h₂ a₁ a₂ : ℤ)
    (hz : rationalLabel s a h₁ a₁ = rationalLabel s a h₂ a₂) :
    (((h₂ - h₁ : ℤ) : ℝ) * rationalError θ s a) =
      (s : ℝ) * (rationalError θ h₂ a₂ - rationalError θ h₁ a₁) := by
  have hzR := congrArg (fun z : ℤ => (z : ℝ)) hz
  unfold rationalLabel at hzR
  push_cast at hzR
  unfold rationalError
  push_cast
  nlinarith only [hzR]

theorem same_label_far_pair (θ δ R : ℝ) (s a h₁ h₂ a₁ a₂ : ℤ)
    (hR : 0 < R) (hgap : R ≤ ((h₂ - h₁ : ℤ) : ℝ))
    (he₁ : |rationalError θ h₁ a₁| ≤ δ)
    (he₂ : |rationalError θ h₂ a₂| ≤ δ)
    (hz : rationalLabel s a h₁ a₁ = rationalLabel s a h₂ a₂) :
    |rationalError θ s a| ≤ 2 * |(s : ℝ)| * δ / R := by
  have hd : |rationalError θ h₂ a₂ - rationalError θ h₁ a₁| ≤ 2 * δ := by
    have h₁' := abs_le.mp he₁
    have h₂' := abs_le.mp he₂
    apply abs_le.mpr
    constructor <;> linarith [h₁'.1, h₁'.2, h₂'.1, h₂'.2]
  have hgap' : R ≤ |((h₂ - h₁ : ℤ) : ℝ)| := hgap.trans (le_abs_self _)
  have hprod : R * |rationalError θ s a| ≤ 2 * |(s : ℝ)| * δ := by
    calc
      _ ≤ |((h₂ - h₁ : ℤ) : ℝ)| * |rationalError θ s a| :=
        mul_le_mul_of_nonneg_right hgap' (abs_nonneg _)
      _ = |(s : ℝ)| *
          |rationalError θ h₂ a₂ - rationalError θ h₁ a₁| := by
        rw [← abs_mul, same_label_relation θ s a h₁ h₂ a₁ a₂ hz, abs_mul]
      _ ≤ |(s : ℝ)| * (2 * δ) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = _ := by ring
  apply (le_div_iff₀ hR).mpr
  nlinarith only [hprod]

end KcNpcShift
