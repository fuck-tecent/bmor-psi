import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Bridge
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Strip
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Factors
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Euler

noncomputable section
namespace DeltaRankin
open MeasureTheory DRMeasure
open scoped UpperHalfPlane

def kernel (s z : ℂ) := ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s

lemma foldW (z : ℍ) (s : ℂ) : folded (W s) z =
    (∑' r : CosetIdx, ((r.out⁻¹ • z).im:ℂ)^s) * V z := by
  rw [folded, ← tsum_mul_right]
  exact tsum_congr fun r => congrArg (((r.out⁻¹ • z).im:ℂ)^s * ·) (isModInv_gamma0 vinv _ z)

lemma kernelEq {s : ℂ} (hs : 1 < s.re) :
    (fun z : ℍ => (z.im:ℂ)^2 * kernel s z) = fun z => K s * folded (W s) z := by
  funext z
  rw [kernel, delta_eq, UpperHalfPlane.coe_im, eisen z hs, foldW, V, A,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

lemma result {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (kernel s) dom ∧
    ∃ l : ℂ, HasProd (fac s) l ∧
      (2:ℂ)^13 * (∫ z in dom, kernel s z) = xi s * G s * l := by
  obtain ⟨hi,he⟩ := unfoldInt (wc s) (wp s) (stripInt hs)
  obtain ⟨hc,hv⟩ := convertDom (kernel s)
  rw [kernelEq hs] at hc hv
  refine ⟨hc.mpr (hi.const_mul _), _, euler hs, ?_⟩
  rw [hv,integral_const_mul,he,stripEq hs]
  exact finishFactors hs (series s)
