import Conjectures.Goldbach.KcTargetThm12Existence.SliceCongruences

namespace KcChangedInterval

namespace Slice

/-- Construct the normalized affine slice by dividing by the common gcd of
the two integer coefficients. -/
def ofGcdBase (b b' e s q c ξ eBase xBase : ℤ)
    (hbase : q * xBase - c * s * eBase = ξ - c * b) : Slice :=
  ofBase b b' e s q c ξ (Int.gcd q (c * s)) eBase xBase
    (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) hbase

variable (T : Slice)

/-- Recover the unique integer abscissa of any pair in a normalized slice. -/
theorem parameterize (hκ : T.κ ≠ 0) (hq : T.q ≠ 0)
    (hcop : IsCoprime T.eStep T.xStep) (ep xx : ℤ)
    (h : T.q * xx - T.c * T.s * ep = T.ξ - T.c * T.b) :
    T.ePrime ((ep - T.eBase) / T.eStep) = ep ∧
      T.x ((ep - T.eBase) / T.eStep) = xx := by
  have hδ : T.eStep * (xx - T.xBase) = T.xStep * (ep - T.eBase) := by
    apply mul_left_cancel₀ hκ
    rw [← mul_assoc, ← mul_assoc, T.eStep_spec, T.xStep_spec]
    linear_combination h - T.base_spec
  have hdvd : T.eStep ∣ ep - T.eBase :=
    hcop.dvd_of_dvd_mul_left (hδ ▸ dvd_mul_right T.eStep (xx - T.xBase))
  have hcalc : T.eStep * ((ep - T.eBase) / T.eStep) = ep - T.eBase := by
    rw [mul_comm, Int.ediv_mul_cancel hdvd]
  constructor
  · dsimp only [ePrime]
    omega
  · have hstep : T.eStep ≠ 0 := fun hs => hq (by simpa only [hs, mul_zero] using T.eStep_spec.symm)
    have hxx : T.xStep * ((ep - T.eBase) / T.eStep) = xx - T.xBase := by
      apply mul_left_cancel₀ hstep
      rw [mul_left_comm, hcalc, hδ]
    dsimp only [x]
    omega

/-- The two slope coefficients obtained from the gcd are coprime, and the
abscissa slope is positive when `q` is positive. -/
theorem ofGcdBase_slopes (b b' e s q c ξ eBase xBase : ℤ)
    (hbase : q * xBase - c * s * eBase = ξ - c * b)
    (hq : 0 < q) :
    let T := ofGcdBase b b' e s q c ξ eBase xBase hbase
    0 < T.κ ∧ 0 < T.eStep ∧ IsCoprime T.eStep T.xStep := by
  let T := ofGcdBase b b' e s q c ξ eBase xBase hbase
  have hg : 0 < Int.gcd q (c * s) := Int.gcd_pos_of_ne_zero_left _ hq.ne'
  have hκ : 0 < T.κ := by
    change (0 : ℤ) < (Int.gcd q (c * s) : ℤ)
    exact_mod_cast hg
  have hstep : 0 < T.eStep := by
    by_contra! hn
    exact (not_lt_of_ge (Int.mul_nonpos_of_nonneg_of_nonpos hκ.le hn))
      (T.eStep_spec ▸ hq)
  exact ⟨hκ, hstep, Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)⟩

theorem ofGcdBase_kappa_le (b b' e s q c ξ eBase xBase : ℤ)
    (hbase : q * xBase - c * s * eBase = ξ - c * b)
    (hqc : IsCoprime q c) (hs : 0 < s) :
    (ofGcdBase b b' e s q c ξ eBase xBase hbase).κ ≤ s := by
  have hd : (Int.gcd q (c * s) : ℤ) ∣ s :=
    (hqc.of_isCoprime_of_dvd_left (Int.gcd_dvd_left q (c * s))).dvd_of_dvd_mul_left
      (Int.gcd_dvd_right q (c * s))
  exact Int.le_of_dvd hs hd

/-- Scaling the original frame determinant identity (C.19) gives (C.32). -/
theorem determinant_scaled (n j u : ℤ)
    (h : j * T.e * (T.b - T.ePrime n * T.s) - u * T.x n =
      T.ePrime n * (T.b' - T.e * T.s)) :
    T.vertical j u * (T.b - T.ePrime n * T.s) - T.ξ * u =
      T.q * T.ePrime n * (T.b' - T.e * T.s) := by
  unfold vertical
  linear_combination T.q * h + u * T.affine_identity n

end Slice

open Finset

/-- Between two integer endpoints the value of a real affine function remains
between its values at those endpoints, in either slope direction. -/
theorem affine_between {lo hi n : ℤ} (hn : n ∈ Icc lo hi)
    (a d A B : ℝ) (hlo : A ≤ a + d * lo ∧ a + d * lo ≤ B)
    (hhi : A ≤ a + d * hi ∧ a + d * hi ≤ B) :
    A ≤ a + d * n ∧ a + d * n ≤ B := by
  have hl : (lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hr : (n : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
  by_cases hd : 0 ≤ d
  · have h₁ := mul_le_mul_of_nonneg_left hl hd
    have h₂ := mul_le_mul_of_nonneg_left hr hd
    constructor <;> linarith only [h₁, h₂, hlo.1, hhi.2]
  · have h₁ := mul_le_mul_of_nonpos_left hl (le_of_not_ge hd)
    have h₂ := mul_le_mul_of_nonpos_left hr (le_of_not_ge hd)
    constructor <;> linarith only [h₁, h₂, hlo.2, hhi.1]

end KcChangedInterval
