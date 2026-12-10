import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.KernelEstimate

open Finset Real
namespace IwaniecShift

/-- The actual prime transition contracts uniformly by 39/40 while log n ≤ L/2. -/
theorem interior_contraction : ∃ M : ℝ, ∀ (upper : Bool) (m n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ n → M ≤ Real.log m → 2*Real.log n ≤ L →
    let W (t : ℝ) := profile upper (sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (39/40:ℝ)/((1+(sieveCoordinate L n)^2)*Real.sqrt L) := by
  obtain ⟨C,hC,H⟩ := discrete_kernel_estimate
  refine ⟨160*C,?_⟩
  intro upper m n L hm hmn hM hn
  have hml := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
  have hnl : 0 < Real.log n := hml.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hmn))
  have hL : 0 < L := by linarith
  have hd : 0 < L-log n := by linarith
  let u := sieveCoordinate L n
  have hu2 : u^2 = L/log n - 1 := Real.sq_sqrt (by
    apply sub_nonneg.mpr ((one_le_div hnl).mpr (by linarith)))
  have hu1 : 1 ≤ u^2 := by rw [hu2]; exact (le_sub_iff_add_le).mpr ((le_div_iff₀ hnl).mpr (by linarith))
  have hu : 1 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  have H' := H upper m n L hm hmn (by linarith) (fun _ => hu)
  have hprof : profile upper u ≤ 1/u^2 := by
    cases upper with
    | false => rfl
    | true => exact one_div_le_one_div_of_le (by linarith) (le_max_right ..)
  have hnorm : profile upper u*(1+u^2) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right hprof (by positivity)).trans
    rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity : 0<u^2)]
    linarith
  have hroot : Real.sqrt L ≤ 2*Real.sqrt (L-log n) := by
    have hs := Real.sqrt_le_sqrt (show L ≤ 4*(L-log n) by linarith)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt (4:ℝ)=2 by norm_num] at hs
  have hweight : profile upper u/Real.sqrt (L-log n) ≤ 4/((1+u^2)*Real.sqrt L) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hd) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg L),hroot]
  have hC' : C/log m ≤ 1/160 := (div_le_iff₀ hml).mpr (by linarith)
  dsimp only at H' ⊢
  apply H'.trans
  change (19/20:ℝ)/((1+u^2)*Real.sqrt L) + C/log m*(profile upper u/_) ≤ _
  have he := mul_le_mul hC' hweight (by
    have hp : 0 ≤ profile upper u := by
      cases upper <;> simp [profile]
      positivity
    exact div_nonneg hp (Real.sqrt_nonneg _)) (by norm_num)
  change _ ≤ (39/40:ℝ)/((1+u^2)*Real.sqrt L)
  exact (add_le_add le_rfl he).trans_eq (by ring)

end IwaniecShift
