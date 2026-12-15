import Conjectures.Goldbach.Anon16Fermat5p19.TorusLat
import Mathlib.Analysis.Fourier.AddCircleMulti

namespace Fermat519.Poisson
noncomputable section
open Real Complex Filter Set MeasureTheory Topology UnitAddTorus
variable {d : Type*} [Fintype d]

def q : C((d → ℝ), UnitAddTorus d) where
  toFun x := fun i => x i
  continuous_toFun := continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

theorem q_quot : IsQuotientMap (q (d:=d)) :=
   (IsOpenQuotientMap.piMap (f := fun _ : d => (fun x : ℝ => (x:UnitAddCircle)))
     (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap

theorem q_add (n : d → ℤ) (x : d → ℝ) : q (ic n + x) = q x := by
  ext i
  change (((n i:ℝ) + x i : ℝ) : UnitAddCircle) = _
  have hn : (((n i:ℝ) : UnitAddCircle)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n i, zsmul_one _⟩
  rw [AddCircle.coe_add,hn,zero_add]
  rfl

theorem q_zero : q (0 : d → ℝ) = 0 := by
  funext i
  rfl

theorem same_q {x y : d → ℝ} (h : q x = q y) : ∃ n : d → ℤ, ic n + y = x := by
  have hi (i : d) : ∃ k : ℤ, (k:ℝ) = x i - y i := by
    have h0 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]; exact congrFun h i
    simpa only [zsmul_one] using (AddCircle.coe_eq_zero_iff _).mp h0
  choose n hn using hi
  exact ⟨n,funext fun i => (eq_sub_iff_add_eq.mp (hn i))⟩

def wrap (f : (d → ℝ) → ℂ) (x : d → ℝ) := ∑' n : d → ℤ, f (ic n + x)
theorem wrap_factors (f : (d → ℝ) → ℂ) : Function.FactorsThrough (wrap f) q := by
  intro x y h
  obtain ⟨n,rfl⟩ := same_q h
  unfold wrap
  rw [← Equiv.tsum_eq (Equiv.addRight n) (fun m => f (ic m + y))]
  exact tsum_congr fun m => by
    rw [←add_assoc,show ic (Equiv.addRight n m) = ic m + ic n from map_add (intMap d) m n]

def phase (m : d → ℤ) (x : d → ℝ) : ℂ :=
  Complex.exp (-2 * ↑Real.pi * I * ↑(∑ i, (m i:ℝ) * x i))

theorem phase_eq (m : d → ℤ) (x : d → ℝ) : mFourier (-m) (q x) = phase m x := by
  simp only [mFourier,q,ContinuousMap.coe_mk,Pi.neg_apply,fourier_coe_apply,
    phase,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  congr 1
  ring

def FTAt (f : (d → ℝ) → ℂ) (m : d → ℤ) := ∫ x, phase m x * f x

theorem poisson {f : (d → ℝ) → ℂ} (hf : Integrable f) (hc : Continuous (wrap f))
    (hs : Summable (FTAt f)) :
    (∑' n : d → ℤ, f (ic n)) = ∑' m : d → ℤ, FTAt f m := by
  let g : C((d → ℝ),ℂ) := ⟨wrap f,hc⟩
  let F := q_quot.lift g (wrap_factors f)
  have he (x : d → ℝ) : F (q x) = wrap f x :=
    DFunLike.congr_fun (q_quot.lift_comp g (wrap_factors f)) x
  have hcoef : mFourierCoeff F = FTAt f := by
    funext m
    have hi : Integrable (fun x => phase m x * f x) := by
      simp_rw [←phase_eq]
      exact hf.bdd_mul (((mFourier (-m)).continuous.comp q.continuous).aestronglyMeasurable)
        (c := 1) (Eventually.of_forall fun x =>
          ((mFourier (-m)).norm_coe_le_norm (q x)).trans_eq mFourier_norm)
    rw [mFourierCoeff_eq_integral F m 0,FTAt,integral_fold hi]
    apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun i => measurableSet_Ioc))
    intro x _
    change mFourier (-m) (q x) • F (q x) = _
    simp only [he,wrap,←phase_eq,q_add,smul_eq_mul,tsum_mul_left]
  have hm : Summable (mFourierCoeff F) := hcoef ▸ hs
  have hz := (hasSum_mFourier_series_apply_of_summable hm 0).tsum_eq
  have hx := he 0
  rw [q_zero] at hx
  simp only [hcoef,hx,wrap,add_zero,mFourier, ContinuousMap.coe_mk,Pi.zero_apply,
    fourier_eval_zero,Finset.prod_const_one,smul_eq_mul,mul_one] at hz
  exact hz.symm

end
end Fermat519.Poisson
