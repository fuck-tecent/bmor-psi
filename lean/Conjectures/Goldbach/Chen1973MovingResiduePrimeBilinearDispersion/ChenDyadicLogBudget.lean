import Mathlib
namespace ChenMoving

theorem large_conductor_log_budget {X M K R τ : ℝ}
    (hx : 0 ≤ X) (hm : 0 ≤ M) (hk : 0 ≤ K) (hr : 0 < R) (ht : 0 < τ)
    (hvol : M*K ≤ X) (hsmall : 1 ≤ τ*R)
    (hmlo : 1 ≤ τ*Real.sqrt M) (hklo : 1 ≤ τ*Real.sqrt K)
    (hlarge : R ≤ τ*Real.sqrt X) :
    (4*M*K + 2*(2*R)*M*Real.sqrt K + 2*(2*R)*Real.sqrt M*K +
      (2*R)^2*Real.sqrt (M*K))/R ≤ 16*τ*X := by
  have vol : 0 ≤ M*K := mul_nonneg hm hk
  have sqM : Real.sqrt M ≤ τ*M := by
    have h := mul_le_mul_of_nonneg_right hmlo (Real.sqrt_nonneg M)
    rwa [one_mul,mul_assoc,Real.mul_self_sqrt hm] at h
  have sqK : Real.sqrt K ≤ τ*K := by
    have h := mul_le_mul_of_nonneg_right hklo (Real.sqrt_nonneg K)
    rwa [one_mul,mul_assoc,Real.mul_self_sqrt hk] at h
  have h1 : M*K ≤ τ*X*R := by
    calc M*K ≤ X := hvol
         _ = X*1 := (mul_one _).symm
         _ ≤ X*(τ*R) := mul_le_mul_of_nonneg_left hsmall hx
         _ = _ := by ring
  have h2 : M*Real.sqrt K ≤ τ*X := by
    nlinarith only [mul_le_mul_of_nonneg_left sqK hm,
      mul_le_mul_of_nonneg_left hvol ht.le]
  have h3 : Real.sqrt M*K ≤ τ*X := by
    nlinarith only [mul_le_mul_of_nonneg_right sqM hk,
      mul_le_mul_of_nonneg_left hvol ht.le]
  have h4 : R*Real.sqrt (M*K) ≤ τ*X := by
    calc R*Real.sqrt (M*K) ≤ (τ*Real.sqrt X)*Real.sqrt X :=
           mul_le_mul hlarge (Real.sqrt_le_sqrt hvol) (Real.sqrt_nonneg _) (by positivity)
         _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hx]
  apply (div_le_iff₀ hr).mpr
  nlinarith only [h1, mul_le_mul_of_nonneg_right h2 hr.le,
    mul_le_mul_of_nonneg_right h3 hr.le,mul_le_mul_of_nonneg_right h4 hr.le]

end ChenMoving
