import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearMoments
open Finset OAI.Problem337
namespace KcSqrtLogBilinear

theorem shifted_kernel (l : ℤ) (M : ℕ) (x : ℝ) :
    ‖∑ u ∈ Ico l (l+M), HyperbolaCorrelation.phase (x*(u : ℝ))‖ ≤
      VaughanBilinear.geometricBound M x := by
  have hsum : HyperbolaCorrelation.phase (x*(l : ℝ)) *
      (∑ j ∈ Finset.range M, HyperbolaCorrelation.phase (x*(j : ℝ))) =
        ∑ u ∈ Ico l (l+M), HyperbolaCorrelation.phase (x*(u : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => l+(j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_range.mp hj
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro i _ j _ h
      omega
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_Ico.mp hu
      exact ⟨(u-l).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [← HyperbolaCorrelation.phase_add, Int.cast_add, Int.cast_natCast, mul_add]
  rw [← hsum, norm_mul, HyperbolaCorrelation.norm_phase, one_mul]
  exact VaughanBilinear.phase_sum_le_geometricBound x M

theorem linear_grid (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hc : IsCoprime a (q : ℤ)) (hθ : |θ-(a : ℝ)/q| ≤ 1/(q : ℝ)^2)
    (l r : ℤ) (M N : ℕ) :
    (∑ v ∈ Ico r (r+N), ‖∑ u ∈ Ico l (l+M),
      HyperbolaCorrelation.phase ((θ*(u : ℝ))*(v : ℝ))‖) ≤
        (2*(N : ℝ)/q+1)*(2*(M : ℝ)+4*(q : ℝ)*(1+Real.log (2*(q : ℝ)))) := by
  let J := Ico r (r+N)
  have hinj : Set.InjOn (fun v : ℤ => -v) (J : Set ℤ) := by
    intro x _ y _ h
    exact neg_injective h
  have hb := VaughanBilinear.sum_geometricBound_difference_le θ a q hq hc hθ M J
    (fun v : ℤ => -v) (-r - (N : ℤ) + 1) N (by
      intro v hv
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hv
      exact mem_Ico.mpr ⟨by omega,by omega⟩) hinj 0
  simp only [zero_sub, neg_neg] at hb
  apply le_trans _ hb
  apply sum_le_sum
  intro v _
  conv_lhs => enter [1,2,u]; rw [mul_right_comm]
  exact shifted_kernel l M (θ*(v : ℝ))
end KcSqrtLogBilinear
