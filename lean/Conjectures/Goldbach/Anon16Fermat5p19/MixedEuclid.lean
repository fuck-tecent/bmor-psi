import Conjectures.Goldbach.Anon16Fermat5p19.GaussianFE
import Conjectures.Goldbach.Anon16Fermat5p19.MixedDual
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped nonZeroDivisors Classical ComplexConjugate
variable {K : Type*} [Field K] [NumberField K]

abbrev RV (K : Type*) [Field K] := {w : InfinitePlace K // IsReal w}
abbrev CV (K : Type*) [Field K] := {w : InfinitePlace K // IsComplex w}

abbrev ZArch (ι : Type*) := WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
abbrev Eucl (K : Type*) [Field K] :=
  WithLp 2 (EuclideanSpace ℝ (RV K) × ZArch (CV K))

variable (ι : Type*) [Fintype ι]
def complexSplit : (ι → ℂ) ≃L[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => (fun i => (x i).re, fun i => (x i).im)
    invFun := fun y i => ⟨y.1 i,y.2 i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      ext i <;> simp [Complex.real_smul] }

theorem complexSplit_preserving : MeasurePreserving (complexSplit ι) := by
  exact (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι).comp
    (volume_preserving_arrowCongr' (Equiv.refl ι) Complex.measurableEquivRealProd
      Complex.volume_preserving_equiv_real_prod)

def complexEmbed : (ι → ℂ) ≃L[ℝ] (ZArch ι) :=
  let j := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  (complexSplit ι).trans ((j.prodCongr j).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm)

theorem complexEmbed_preserving : MeasurePreserving (complexEmbed ι) := by
  have p := PiLp.volume_preserving_toLp ι
  exact (WithLp.volume_preserving_toLp (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
    ((p.prod p).comp (complexSplit_preserving ι))

variable (K) in
def embedEucl : mixedSpace K ≃L[ℝ] Eucl K :=
  let j := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RV K => ℝ)).symm
  (j.prodCongr (complexEmbed (CV K))).trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

theorem embedEucl_preserving : MeasurePreserving (embedEucl K) := by
  exact (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (RV K)) (ZArch (CV K))).comp
    ((PiLp.volume_preserving_toLp (RV K)).prod (complexEmbed_preserving (CV K)))

theorem embedEucl_inner (x y : mixedSpace K) :
    inner ℝ (embedEucl K x) (embedEucl K y) = dot x y := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,PiLp.inner_apply,PiLp.inner_apply,
    PiLp.inner_apply]
  change (∑ i, inner ℝ (x.1 i) (y.1 i)) +
    ((∑ i, inner ℝ (x.2 i).re (y.2 i).re) + ∑ i, inner ℝ (x.2 i).im (y.2 i).im) = _
  simp only [dot,Real.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, Finset.sum_add_distrib]

theorem embedEucl_sq (x : mixedSpace K) :
    ‖embedEucl K x‖^2 = (∑ i, (x.1 i)^2) + ∑ i, ‖x.2 i‖^2 := by
  rw [←real_inner_self_eq_norm_sq,embedEucl_inner,dot]
  simp only [pow_two,Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end
end Fermat519.Mixed
