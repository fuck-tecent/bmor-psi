import Conjectures.Tfc.Tf044.RieszParam

open MeasureTheory Set Filter Real TfcTf000
namespace TF44
variable {N : ℕ}

theorem rowSimplify (a b k D : ℝ) {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    t^(a-1)*(1+t)^(-(a+b))*(D*(t/(1+t)^2*r^2)^(-k)) =
      D*r^(-2*k)*(t^(a-k-1)*(1+t)^(-(a+b-2*k))) := by
  have ht' : 0 < 1+t := by positivity
  rw [mul_rpow (by positivity : 0 ≤ t/(1+t)^2) (sq_nonneg r),
    div_rpow ht.le (sq_nonneg _),← rpow_natCast_mul hr.le,← rpow_natCast_mul ht'.le,
    Nat.cast_ofNat,show 2 * -k = -(2*k) by ring, rpow_neg ht'.le (2*k),div_inv_eq_mul,
    show -(2*k)= -2*k by ring,
    show a-k-1=a-1+ -k by ring,show -(a+b-2*k)= -(a+b)+2*k by ring,
    rpow_add ht,rpow_add ht']
  ring

theorem rowFubini {a b u v D : ℝ} (x : Space N) (hu : 0<u) (hv : 0<v) (hd : 0<D)
    (he : ∀ t : ℝ, 0<t → (∫ y, row a b x t y) = D*(t^(u-1)*(1+t)^(-(u+v)))) :
    (∫ y, ∫ t : ℝ in Ioi 0, row a b x t y) = D*ProbabilityTheory.beta u v := by
  have h : (∫ t : ℝ in Ioi 0, ∫ y, row a b x t y) = D*ProbabilityTheory.beta u v := by
    rw [←CriticalScale.beta_prime hu hv,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi he
  have hi : Integrable (Function.uncurry (row a b x))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
    apply (integrable_prod_iff (rowMeas a b x).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_contra bad
      have ht' : 0<t := ht
      have pos : 0 < (∫ y, row a b x t y) := by rw [he t ht']; positivity
      exact pos.ne' (integral_undef bad)
    · have eq : (fun t => ∫ y, ‖Function.uncurry (row a b x) (t,y)‖) =ᵐ[volume.restrict (Ioi 0)]
          fun t => ∫ y, row a b x t y := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg (rowPos a b x ht y))
      apply Integrable.congr _ eq.symm
      by_contra bad
      exact (mul_pos hd (ProbabilityTheory.beta_pos hu hv)).ne' (h.symm.trans (integral_undef bad))
  exact (integral_integral_swap hi).symm.trans h

end TF44
