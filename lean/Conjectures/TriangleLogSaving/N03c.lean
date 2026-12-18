import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory AddCircle Set
open scoped InnerProductSpace ComplexConjugate

theorem Conjectures.TriangleLogSaving.N03c : (∀ (f g : ℝ → ℂ),
  Function.Periodic f 1 → Function.Periodic g 1 →
  MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 1)) →
  MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc 0 1)) →
  let fhat : (ℝ → ℂ) → ℤ → ℂ := fun h k =>
    ∫ x in (0 : ℝ)..1,
      h x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  Summable (fun k : ℤ => ‖fhat f k * fhat g (2 - k)‖) ∧
  fhat (fun x => f x * g x) 2 = ∑' k : ℤ, fhat f k * fhat g (2 - k)) := by
  intro f g _ _ hf hg fhat
  have coeff (h : ℝ → ℂ) (k : ℤ) :
      fhat h k = fourierCoeff (liftIoc (1 : ℝ) 0 h) k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul]
    dsimp only [fhat]
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [liftIoc_coe_apply (by simpa using hx : x ∈ Ioc (0 : ℝ) (0 + 1)),
      smul_eq_mul, fourier_coe_apply, mul_comm (h x)]
    congr 2
    push_cast
    ring
  let F := liftIoc (1 : ℝ) 0 f
  let G := liftIoc (1 : ℝ) 0 g
  have hF : MemLp F 2 haarAddCircle := by
    apply MemLp.haarAddCircle
    apply MemLp.memLp_liftIoc
    simpa using hf
  have hG : MemLp G 2 haarAddCircle := by
    apply MemLp.haarAddCircle
    apply MemLp.memLp_liftIoc
    simpa using hg
  let W := fun z : AddCircle (1 : ℝ) => fourier (-2) z * G z
  have hW : MemLp W 2 haarAddCircle := by
    apply hG.of_le
    · exact (map_continuous (fourier (-2))).aestronglyMeasurable.mul hG.aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      dsimp only [W]
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  let X := hW.star.toLp
  let Y := hF.toLp
  have hx : ∀ᵐ z ∂haarAddCircle, conj (X z) = fourier (-2) z * G z := by
    filter_upwards [hW.star.coeFn_toLp] with z hz
    change X z = conj (W z) at hz
    rw [hz, starRingEnd_self_apply]
  have left (k : ℤ) : ⟪X, fourierBasis k⟫_ℂ = fhat g (2 - k) := by
    rw [coeff, L2.inner_def, coe_fourierBasis, fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hx, coeFn_fourierLp 2 k] with z hz hzk
    rw [RCLike.inner_apply', hz, hzk, smul_eq_mul,
      show -(2 - k) = -2 + k by ring, fourier_add]
    change fourier (-2) z * G z * fourier k z = fourier (-2) z * fourier k z * G z
    ring
  have right (k : ℤ) : ⟪fourierBasis k, Y⟫_ℂ = fhat f k := by
    rw [← fourierBasis.repr_apply_apply, fourierBasis_repr, coeff]
    exact congrFun (fourierCoeff_congr_ae hF.coeFn_toLp) k
  have total : ⟪X, Y⟫_ℂ = fhat (fun x => f x * g x) 2 := by
    rw [coeff, L2.inner_def, fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hx, hF.coeFn_toLp] with z hz hfz
    change Y z = F z at hfz
    rw [RCLike.inner_apply', hz, hfz, smul_eq_mul]
    change fourier (-2) z * G z * F z = fourier (-2) z * (F z * G z)
    ring
  have hs := fourierBasis.hasSum_inner_mul_inner X Y
  rw [total] at hs
  have result : HasSum (fun k : ℤ => fhat f k * fhat g (2 - k))
      (fhat (fun x => f x * g x) 2) := by
    apply hs.congr_fun
    intro k
    rw [left, right, mul_comm]
  exact ⟨result.summable.norm, result.tsum_eq.symm⟩
