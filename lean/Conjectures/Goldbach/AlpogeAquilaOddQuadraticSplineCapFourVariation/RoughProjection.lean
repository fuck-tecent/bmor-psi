import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RectProjection
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Curvature

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace KernelCert

theorem chord_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {a b x T : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hT : 0 ≤ T)
    (hl : ‖F x-F a‖ ≤ T*Real.sqrt (x-a)) (hr : ‖F x-F b‖ ≤ T*Real.sqrt (b-x)) :
    ‖F x-chord a b x (F a) (F b)‖ ≤ T*Real.sqrt ((b-a)/2) := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hd := sub_pos.mpr hab
  have ha := sub_nonneg.mpr hx.1
  have hb := sub_nonneg.mpr hx.2
  have hu : 0 ≤ u := div_nonneg hb hd.le
  have hv : 0 ≤ v := div_nonneg ha hd.le
  have h1 : u+v = 1 := by dsimp [u,v]; field_simp; ring
  have he : F x-chord a b x (F a) (F b) = u • (F x-F a)+v • (F x-F b) := by
    have h := congrArg (fun c : ℝ ↦ c • F x) h1
    simp only [add_smul,one_smul] at h
    change F x-(u • F a+v • F b) = _
    simp only [smul_sub]
    calc
      _ = (u • F x+v • F x)-(u • F a+v • F b) := by rw [h]
      _ = _ := by abel
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
  apply (add_le_add (mul_le_mul_of_nonneg_left hl hu) (mul_le_mul_of_nonneg_left hr hv)).trans
  rw [show u*(T*Real.sqrt (x-a))+v*(T*Real.sqrt (b-x)) =
    T*(u*Real.sqrt (x-a)+v*Real.sqrt (b-x)) by ring]
  apply mul_le_mul_of_nonneg_left _ hT
  have hm : (u*Real.sqrt (x-a)+v*Real.sqrt (b-x))^2 ≤ u*(x-a)+v*(b-x) := by
    calc
      _ = (u+v)*(u*(Real.sqrt (x-a))^2+v*(Real.sqrt (b-x))^2)-
        u*v*(Real.sqrt (x-a)-Real.sqrt (b-x))^2 := by ring
      _ ≤ _ := by
        rw [h1,one_mul,Real.sq_sqrt ha,Real.sq_sqrt hb]
        exact sub_le_self _ (by positivity)
  have hd' : u*(x-a)+v*(b-x) ≤ (b-a)/2 := by
    dsimp [u,v]
    field_simp
    nlinarith only [sq_nonneg (2*x-a-b)]
  exact (Real.le_sqrt (by positivity) (by linarith)).mpr (hm.trans hd')

theorem curvature_projection {s : ℝ} (hs : 0 < s) :
    ‖spectralMap s Fit.B2vec‖ ≤ ‖projected s Fit.B2vec‖+(1-retained)*‖Fit.B2vec‖+
      Fit.variationNumber*Real.sqrt (s/32) := by
  have hT : 0 ≤ Fit.variationNumber := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  apply projection_bound s Fit.B2vec (by positivity)
  intro j _ z hz
  obtain ⟨hl,hh⟩ := fine_in_coarse j
  have hz' : z ∈ Icc (coarseLo j) (coarseHi j) := ⟨hl.trans hz.1.le,hz.2.trans hh⟩
  have h0 : 0 ≤ s*z-s*coarseLo j := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz'.1 hs.le)
  have h1 : s*z-s*coarseHi j ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz'.2 hs.le)
  have hL := Fit.curvature_exchange (s*z) (s*coarseLo j)
  have hR := Fit.curvature_exchange (s*z) (s*coarseHi j)
  rw [abs_of_nonneg h0] at hL
  rw [abs_of_nonpos h1,neg_sub] at hR
  have hc := chord_holder (fun t ↦ translateL t Fit.B2vec) (mul_lt_mul_of_pos_left (coarse_strict j) hs)
    ⟨sub_nonneg.mp h0,sub_nonpos.mp h1⟩ hT hL hR
  rw [chord_scale hs.ne',← mul_sub,coarse_width] at hc
  exact hc.trans_eq (by congr 2; ring)

end KernelCert
end AquilaSpline
