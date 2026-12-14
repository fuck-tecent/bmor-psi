import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

open Finset
open scoped Classical

namespace ADouble.Min

theorem divisor_bound {ℓ h X : ℕ} {Y : ℝ} (hl : 1 ≤ ℓ) (hh : 1 ≤ h) (hX : 1 ≤ X)
    (hr : 0 < Y) (ja : Y ≤ (ℓ:ℝ)) (hc : ℓ.Coprime h) (Qtop : ℕ) :
    (∑ q ∈ (Icc (-(Qtop:ℤ)) (Qtop:ℤ)).filter (fun q =>
      0 < (ℓ:ℤ)*q-h ∧ (ℓ:ℤ)*q-h ≤ (4*X:ℕ) ∧ ((ℓ:ℤ)*q-h).natAbs.Coprime h),
      (((ℓ:ℤ)*q-h).natAbs.divisors.card:ℝ)^2) ≤
       4*((4*(X:ℝ)/Y)*(1+Real.log ((4*X:ℕ):ℝ))^3+
         ((4*X:ℕ):ℝ)^(3/4:ℝ)*(1+Real.log ((4*X:ℕ):ℝ))^2) := by
  refine le_of_eq_of_le ?_ (GoldbachVaughan.qbp hl hh hX hr ja hc Qtop)
  have pos (q : ℤ) (hq : 0 < (ℓ:ℤ)*q-h) : 0 < q := by
    by_contra! hu
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg ℓ) hu
    omega
  have eqn (q : ℤ) (hq : 0 < (ℓ:ℤ)*q-h) : ((ℓ:ℤ)*q-h).natAbs = ℓ*q.toNat-h := by
    have ht : (↑(ℓ*q.toNat):ℤ) = (ℓ:ℤ)*q := by rw [Nat.cast_mul, Int.toNat_of_nonneg (pos q hq).le]
    omega
  refine sum_bij (fun q _ => q.toNat) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hi,h₁,h₂,h₃⟩ := mem_filter.mp hq
    have ht : (↑(ℓ*q.toNat):ℤ) = (ℓ:ℤ)*q := by rw [Nat.cast_mul, Int.toNat_of_nonneg (pos q h₁).le]
    rw [eqn q h₁] at h₃
    have hq' := pos q h₁
    have := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega,by omega,h₃⟩
  · intro q hq r hr e
    have := pos q (mem_filter.mp hq).2.1
    have := pos r (mem_filter.mp hr).2.1
    omega
  · intro q hq
    obtain ⟨hi,h₁,h₂,h₃⟩ := mem_filter.mp hq
    have hp : 0 < (ℓ:ℤ)*(q:ℤ)-h := by rw [← Nat.cast_mul]; omega
    have := mem_Icc.mp hi
    refine ⟨(q:ℤ), mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp,?_,?_⟩,by omega⟩
    · rw [← Nat.cast_mul]
      omega
    · rw [eqn _ hp, Int.toNat_natCast]
      exact h₃
  · intro q hq
    simp only [eqn q (mem_filter.mp hq).2.1]
end ADouble.Min
