import Conjectures.Goldbach.Anon16Fermat5p19.ArchLog
import Conjectures.Goldbach.Anon16Fermat5p19.UnitAverage
import Mathlib.RingTheory.ClassGroup.Basic

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real
variable {K : Type*} [Field K] [NumberField K]

def normA (a : K) : ℝ := ((|Algebra.norm ℚ a| : ℚ) : ℝ)

lemma normA_eq (a : K) : normA a = ∏ v : InfinitePlace K, (v a) ^ v.mult := by
  rw [prod_eq_abs_norm]
  simp [normA]

lemma normA_pos {a : K} (ha : a ≠ 0) : 0 < normA a := by
  rw [normA_eq]
  exact Finset.prod_pos fun v _ => pow_pos (pos_iff.mpr ha) _

def shiftAux (a : K) (v : InfinitePlace K) : ℝ :=
  (v.mult:ℝ) * (Real.log (v a) - Real.log (normA a) / Module.finrank ℚ K)

def logShift (a : K) : logSpace K := fun v => shiftAux a v.val

lemma shiftAux_sum {a : K} (ha : a ≠ 0) : ∑ v, shiftAux a v = 0 := by
  unfold shiftAux
  have h : ∑ v : InfinitePlace K, (v.mult:ℝ) * Real.log (v a) = Real.log (normA a) := by
    rw [normA_eq,Real.log_prod (fun v _ => pow_ne_zero _ (pos_iff.mpr ha).ne')]
    simp_rw [Real.log_pow]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,h,←Finset.sum_mul,←Nat.cast_sum,sum_mult_eq,
    mul_div_cancel₀ _ dim_nonzero,sub_self]

lemma coord_logShift {a : K} (ha : a ≠ 0) (v : InfinitePlace K) :
    coord (logShift a) v = shiftAux a v := by
  by_cases hv : v = w₀
  · have hs := shiftAux_sum ha
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hs
    rw [hv,coord_base]
    exact (eq_neg_of_add_eq_zero_left hs).symm
  exact coord_rest (logShift a) ⟨v,hv⟩

lemma logShift_unit (u : (𝓞 K)ˣ) :
    logShift (u:K) = logEmbedding K (Additive.ofMul u) := by
  funext v
  simp [logShift,shiftAux,normA,NumberField.Units.norm,logEmbedding_component]

lemma scal_shift {a : K} (ha : a ≠ 0) (r : ℝ) (x : logSpace K) (v : InfinitePlace K) :
    scal (r - Real.log (normA a)) x v * v a = scal r (logShift a + x) v := by
  unfold scal
  rw [coord_add,coord_logShift ha,shiftAux,add_div,mul_div_cancel_left₀ _ (mult_nonzero _)]
  conv_lhs => rhs; rw [← Real.exp_log (pos_iff.mpr ha)]
  rw [← Real.exp_add]
  congr 1
  rw [sub_div]
  ring

lemma norm_shift {a : K} {I J : Frac K}
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * I.val) :
    cNorm J = normA a * cNorm I := by
  unfold cNorm normA
  rw [h,map_mul,FractionalIdeal.absNorm_span_singleton,Rat.cast_mul,mul_left_comm]

def fracEquiv {a : K} (ha : a ≠ 0) {I J : Frac K}
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * I.val) :
    (I : Submodule (𝓞 K) K) ≃ (J : Submodule (𝓞 K) K) := by
  have he := FractionalIdeal.eq_spanSingleton_mul.mp h
  refine Equiv.ofBijective (fun z => ⟨a*z.val,he.2 _ z.property⟩) ⟨?_,?_⟩
  · exact fun _ _ e => Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val e))
  · intro y
    obtain ⟨z,hz,ez⟩ := he.1 _ y.property
    exact ⟨⟨z,hz⟩,Subtype.ext ez⟩

lemma coneTheta_shift {a : K} (ha : a ≠ 0) {I J : Frac K}
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * I.val)
    (y : ℝ) (x : logSpace K) : coneTheta J y x = coneTheta I y (logShift a + x) := by
  unfold coneTheta idealTheta
  rw [← (fracEquiv ha h).tsum_eq, norm_shift h,Real.log_mul (normA_pos ha).ne' (cNorm_pos I).ne',
    (add_comm (Real.log (normA a))), ← sub_sub]
  refine tsum_congr fun z => ?_
  change archTerm _ (a*z.val) = _
  unfold archTerm
  simp_rw [map_mul,←mul_assoc,scal_shift ha]

lemma coneTheta_periodic (I : Frac K) (y : ℝ) : Angle.Periodic (coneTheta I y) := by
  rw [Angle.periodic_iff]
  intro u x
  have h : FractionalIdeal.spanSingleton (𝓞 K)⁰ (u:K) = 1 := by
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K u.val) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  rw [← logShift_unit]
  exact (coneTheta_shift (NumberField.Units.coe_ne_zero u) (I:=I) (J:=I)
    (by rw [h,one_mul]) y x).symm

end
end Fermat519.Mixed
