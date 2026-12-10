import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Factors
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Moment
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Scalar
/- The exterior integral uses the polynomial product majorant of
SqrtMellinActualTail.boxed (0d063621) and ShortCutActual.bound. -/
namespace AnchorExterior
open Complex Set MeasureTheory
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open AnchorExteriorMoment
open scoped Classical
noncomputable section
def combined (q : ℕ) [NeZero q] (η : ℝ) (x y : ℝ) :=
  pairs q η true false x y + pairs q η false true x y - pairs q η true true x y
def kernelTerm (q : ℕ) [NeZero q] (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  ‖W (point η p.1) (point η p.2) * combined q η p.1 p.2‖
def height (q : ℕ) := 30*L q + 60

theorem dominates (hg : GRH) {η : ℝ} (he : 0<η) (he' : η≤1/16)
    {q : ℕ} [NeZero q] (hq : 3≤q) (p : ℝ × ℝ) :
    kernelTerm q η p ≤ (3*loss*amp η*(q:ℝ))*product k (a η q,b η) p := by
  let x := p.1
  let y := p.2
  let F := loss*(q:ℝ)*affine η q x*affine η q y
  have h1 : ‖pairs q η true false x y‖ ≤ F :=
    pairs_le hg he he' hq x y _ _ (by norm_num [cost,loss])
  have h2 : ‖pairs q η false true x y‖ ≤ F :=
    pairs_le hg he he' hq x y _ _ (by norm_num [cost,loss])
  have h3 : ‖pairs q η true true x y‖ ≤ F :=
    pairs_le hg he he' hq x y _ _ (by norm_num [cost,loss])
  have hS : ‖combined q η x y‖ ≤ 3*F := by
    unfold combined
    have h := norm_add_le (pairs q η true false x y) (pairs q η false true x y)
    have hh := norm_sub_le (pairs q η true false x y+pairs q η false true x y) (pairs q η true true x y)
    linarith only [h1,h2,h3,h,hh]
  have hw := W_bound η x y he he'
  calc
    _ = ‖W (point η x) (point η y)‖ * ‖combined q η x y‖ := norm_mul _ _
    _ ≤ _ := (mul_le_mul hw hS (norm_nonneg _) (by positivity [amp_pos η])).trans_eq (by
      dsimp only [F,affine,product,profile,poly,x,y]; ring)

theorem tail (hg : GRH) {η : ℝ} (he : 0<η) (he' : η≤1/16)
    {q : ℕ} [NeZero q] (hq : 3≤q) :
    (∫ p in outside (height q), kernelTerm q η p) ≤ 3*(2:ℝ)^24 / ((2:ℝ)^100*(q:ℝ)^2*η^2) := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨ha,hb⟩ := coeff he he' hq
  have hAB : 0≤(a η q,b η).1 ∧ 0≤(a η q,b η).2 := ⟨by dsimp; linarith,hb⟩
  have hT : 0≤height q := by
    unfold height L
    linarith only [Real.log_nonneg (by linarith : 1≤2*(q:ℝ))]
  let C := 3*loss*amp η*(q:ℝ)
  have hC : 0 ≤ C := by dsimp only [C,loss]; positivity [amp_pos η]
  have hp := product_integrable k_pos hAB
  have hdom := hp.const_mul C
  have hscalar := ShortCutActual.bound (q:ℝ) η hqR he he'
  calc
    _ ≤ ∫ p in outside (height q), C*product k (a η q,b η) p := integral_mono_of_nonneg
      (.of_forall fun p => norm_nonneg _) hdom.integrableOn (.of_forall (dominates hg he he' hq))
    _ = C*(∫ p in outside (height q), product k (a η q,b η) p) := integral_const_mul _ _
    _ ≤ C*(8*Real.exp (-k*height q)*tailA k (a η q,b η) 0*tailA k (a η q,b η) (height q)) :=
      mul_le_mul_of_nonneg_left (outside_bound k_pos hAB hT) hC
    _ = (3*loss)*(8*Real.exp 20*(20:ℝ)^(-2-2*η)*(q:ℝ)*Real.exp (-k*height q)*
          tailA k (a η q,b η) 0*tailA k (a η q,b η) (height q)) := by dsimp only [C,amp]; ring
    _ ≤ (3*loss)*(1/((2:ℝ)^100*(q:ℝ)^2*η^2)) :=
      mul_le_mul_of_nonneg_left hscalar (by norm_num [loss])
    _ = _ := by dsimp only [loss]; ring
end
end AnchorExterior
