import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part051
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

section
namespace GoldbachDot.HinzMitsuiHeatScalars
open Set HinzMitsuiHeatWeight HinzMitsuiHeatBump HinzMitsuiSmoothAngle

theorem bump_norm (x : ℝ) : ‖angularBump x‖ ≤ 3 := by
  have hx := abs_nonneg x
  by_cases hh : |x|≤1
  · unfold angularBump
    rw [max_eq_right (sub_nonneg.mpr hh),Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
    have ha : (1-|x|)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hx]
    nlinarith only [mul_le_mul ha (show 1+2*|x|≤3 by linarith) (by linarith : 0≤1+2*|x|) (by norm_num : (0:ℝ)≤1)]
  · rw [angularBump,max_eq_left (by linarith),zero_pow (by norm_num),zero_mul,norm_zero]
    norm_num

theorem slope_norm (x : ℝ) : ‖angularSlope x‖ ≤ 6 := by
  by_cases hh : |x|≤1
  · rw [angularSlope,min_eq_right hh,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs x,
      Real.norm_eq_abs (|x|-1),abs_of_nonneg (by norm_num : (0:ℝ)≤6),
      abs_of_nonpos (sub_nonpos.mpr hh)]
    have hx := abs_nonneg x
    nlinarith only [mul_le_mul hh (show -(|x|-1)≤1 by linarith) (by linarith : 0≤ -(|x|-1)) (by norm_num : (0:ℝ)≤1)]
  · rw [angularSlope,min_eq_left (le_of_not_ge hh),sub_self,mul_zero,norm_zero]
    norm_num

theorem bump_sub_norm (x y : ℝ) : ‖angularBump x-angularBump y‖ ≤ 6*‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p _ ↦ (angularBump_hasDerivAt p).hasDerivWithinAt)
    (fun p _ ↦ slope_norm p) (mem_univ y) (mem_univ x)

theorem slope_sub_norm (x y : ℝ) : ‖angularSlope x-angularSlope y‖ ≤ 12*‖x-y‖ := by
  simpa only [dist_eq_norm,NNReal.coe_ofNat] using
    lipschitzWith_iff_dist_le_mul.mp angularSlope_lipschitz x y

 
theorem norm_product_sub_norm {U : ℝ} {z w : ℝ×ℝ}
    (hz₁ : 0≤z.1 ∧ z.1≤U) (hw₂ : 0≤w.2 ∧ w.2≤U) :
    ‖z.1*z.2-w.1*w.2‖ ≤ 2*U*‖z-w‖ := by
  have hU := hz₁.1.trans hz₁.2
  rw [show z.1*z.2-w.1*w.2=z.1*(z.2-w.2)+w.2*(z.1-w.1) by ring]
  calc
    _ ≤ ‖z.1*(z.2-w.2)‖+‖w.2*(z.1-w.1)‖ := norm_add_le _ _
    _ = z.1*‖z.2-w.2‖+w.2*‖z.1-w.1‖ := by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hz₁.1,Real.norm_of_nonneg hw₂.1]
    _ ≤ U*‖z-w‖+U*‖z-w‖ := add_le_add
      (mul_le_mul hz₁.2 (norm_snd_le (z-w)) (norm_nonneg _) hU)
      (mul_le_mul hw₂.2 (norm_fst_le (z-w)) (norm_nonneg _) hU)
    _ = _ := by ring

theorem gaussian_norm {τ u : ℝ} (hτ : 0≤τ) (hu : 0≤u)
    {z : ℝ×ℝ} (hz₁ : u≤z.1) (hz₂ : u≤z.2) :
    ‖Real.exp (-τ*(z.1*z.2))‖ ≤ Real.exp (-τ*u^2) := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hp : u^2 ≤ z.1*z.2 := by
    nlinarith only [mul_le_mul hz₁ hz₂ hu (hu.trans hz₁)]
  exact mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hτ)

private theorem gaussian_scalar_sub_norm {τ A a b : ℝ} (hτ : 0≤τ) (ha : A≤a) (hb : A≤b) :
    ‖Real.exp (-τ*a)-Real.exp (-τ*b)‖ ≤ τ*Real.exp (-τ*A)*‖a-b‖ := by
  apply (convex_Ici A).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p _ ↦ ((hasDerivAt_id p).const_mul (-τ)).exp.hasDerivWithinAt) _ hb ha
  intro p hp
  simp only [id_eq,mul_one,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_neg,Real.norm_of_nonneg hτ]
  rw [mul_comm _ τ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hτ))) hτ

 


theorem gaussian_sub_norm {τ u U : ℝ} (hτ : 0≤τ) (hu : 0≤u) {z w : ℝ×ℝ}
    (hz₁ : z.1∈Icc u U) (hz₂ : z.2∈Icc u U) (hw₁ : w.1∈Icc u U) (hw₂ : w.2∈Icc u U) :
    ‖Real.exp (-τ*(z.1*z.2))-Real.exp (-τ*(w.1*w.2))‖ ≤
      τ*Real.exp (-τ*u^2)*(2*U*‖z-w‖) := by
  have hz : u^2≤z.1*z.2 := by nlinarith only [mul_le_mul hz₁.1 hz₂.1 hu (hu.trans hz₁.1)]
  have hw : u^2≤w.1*w.2 := by nlinarith only [mul_le_mul hw₁.1 hw₂.1 hu (hu.trans hw₁.1)]
  exact (gaussian_scalar_sub_norm hτ hz hw).trans (mul_le_mul_of_nonneg_left
    (norm_product_sub_norm ⟨hu.trans hz₁.1,hz₁.2⟩ ⟨hu.trans hw₂.1,hw₂.2⟩)
    (mul_nonneg hτ (Real.exp_pos _).le))


end GoldbachDot.HinzMitsuiHeatScalars

end

section
namespace GoldbachDot.HinzMitsuiHeatDerivativeBound
open Set HinzMitsuiHeatWeight HinzMitsuiHeatBump HinzMitsuiSmoothAngle
  HinzMitsuiHeatFactors HinzMitsuiHeatScalars

private theorem norm_smul_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (X Y : E) : ‖a • X - b • Y‖ ≤ ‖a‖*‖X-Y‖+‖a-b‖*‖Y‖ := by
  have he : a • X-b • Y = a • (X-Y)+(a-b) • Y := by rw [smul_sub,sub_smul]; abel
  rw [he]
  simpa only [norm_smul] using norm_add_le (a • (X-Y)) ((a-b) • Y)

private noncomputable def G (P τ : ℝ) (z : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  angularSlope (angleOf P z) • Dangle P z + (-τ) • (angularBump (angleOf P z) • Dnorm z)

private theorem Dheat_factor (P τ : ℝ) (z : ℝ×ℝ) :
    Dheat P τ z = Real.exp (-τ*(z.1*z.2)) • G P τ z := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [Dheat,G,add_apply,smul_apply,smul_eq_mul]
  ring

private theorem G_norm {P τ u U : ℝ} (hτ : 0≤τ) (hu : 0<u) {z : ℝ×ℝ}
    (hz₁ : z.1∈Icc u U) (hz₂ : z.2∈Icc u U) :
    ‖G P τ z‖ ≤ 6*angularConstant P*u⁻¹+6*τ*U := by
  have hU := hu.le.trans (hz₁.1.trans hz₁.2)
  have hterm₁ : ‖angularSlope (angleOf P z) • Dangle P z‖ ≤
      6*(angularConstant P*u⁻¹) := by
    rw [norm_smul]
    exact mul_le_mul (slope_norm _) (Dangle_norm hu hz₁.1 hz₂.1) (norm_nonneg _) (by norm_num)
  have hterm₂ : ‖(-τ) • (angularBump (angleOf P z) • Dnorm z)‖ ≤ τ*(3*(2*U)) := by
    rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (bump_norm _) (Dnorm_norm ⟨hu.le.trans hz₁.1,hz₁.2⟩ ⟨hu.le.trans hz₂.1,hz₂.2⟩)
        (norm_nonneg _) (by norm_num)) hτ
  unfold G
  exact (norm_add_le _ _).trans (by linarith)

private theorem G_sub_norm {P τ u U : ℝ} (hτ : 0≤τ) (hu : 0<u) {z w : ℝ×ℝ}
    (hz₁ : z.1∈Icc u U) (hz₂ : z.2∈Icc u U) (hw₁ : w.1∈Icc u U) (hw₂ : w.2∈Icc u U) :
    ‖G P τ z-G P τ w‖ ≤
      ((6*angularConstant P+12*(angularConstant P)^2)*(u^2)⁻¹+
        τ*(6+12*angularConstant P*U*u⁻¹))*‖z-w‖ := by
  let L := angularConstant P
  let d := ‖z-w‖
  have hL : 0≤L := angularConstant_nonneg P
  have hd : 0≤d := norm_nonneg _
  have hU := hu.le.trans (hz₁.1.trans hz₁.2)
  have ha : ‖angleOf P z-angleOf P w‖≤L*u⁻¹*d :=
    angle_sub_norm hu hz₁.1 hz₂.1 hw₁.1 hw₂.1
  have hs1 : ‖angularSlope (angleOf P z) • Dangle P z -
      angularSlope (angleOf P w) • Dangle P w‖ ≤ (6*L+12*L^2)*(u^2)⁻¹*d := by
    refine (norm_smul_difference _ _ _ _).trans ?_
    calc
      _ ≤ 6*(L*(u^2)⁻¹*d)+(12*(L*u⁻¹*d))*(L*u⁻¹) := by
        exact add_le_add
          (mul_le_mul (slope_norm _) (Dangle_sub_norm hu hz₁.1 hz₂.1 hw₁.1 hw₂.1)
            (norm_nonneg _) (by norm_num))
          (mul_le_mul ((slope_sub_norm _ _).trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
            (Dangle_norm hu hw₁.1 hw₂.1) (norm_nonneg _) (by positivity))
      _ = _ := by rw [←inv_pow]; ring
  have hs2 : ‖angularBump (angleOf P z) • Dnorm z -
        angularBump (angleOf P w) • Dnorm w‖ ≤ (6+12*L*U*u⁻¹)*d := by
    refine (norm_smul_difference _ _ _ _).trans ?_
    calc
      _ ≤ 3*(2*d)+(6*(L*u⁻¹*d))*(2*U) := by
        exact add_le_add (mul_le_mul (bump_norm _) (Dnorm_sub_norm z w) (norm_nonneg _) (by norm_num))
          (mul_le_mul ((bump_sub_norm _ _).trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
            (Dnorm_norm ⟨hu.le.trans hw₁.1,hw₁.2⟩ ⟨hu.le.trans hw₂.1,hw₂.2⟩)
            (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hrew : G P τ z-G P τ w =
      (angularSlope (angleOf P z) • Dangle P z - angularSlope (angleOf P w) • Dangle P w) +
      (-τ) • (angularBump (angleOf P z) • Dnorm z - angularBump (angleOf P w) • Dnorm w) := by
    apply ContinuousLinearMap.ext
    intro p
    simp only [G,add_apply,sub_apply,smul_apply,smul_eq_mul]
    ring
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_neg,Real.norm_of_nonneg hτ]
  exact (add_le_add hs1 (mul_le_mul_of_nonneg_left hs2 hτ)).trans_eq (by dsimp [L,d]; ring)

 


theorem Dheat_sub_norm_rect {P τ u U : ℝ} (hτ : 0≤τ) (hu : 0<u) {z w : ℝ×ℝ}
    (hz₁ : z.1∈Icc u U) (hz₂ : z.2∈Icc u U) (hw₁ : w.1∈Icc u U) (hw₂ : w.2∈Icc u U) :
    ‖Dheat P τ z-Dheat P τ w‖ ≤
      Real.exp (-τ*u^2)*((6*angularConstant P+12*(angularConstant P)^2)*(u^2)⁻¹+
        τ*(6+24*angularConstant P*U*u⁻¹)+12*τ^2*U^2)*‖z-w‖ := by
  let L := angularConstant P
  let d := ‖z-w‖
  let e := Real.exp (-τ*u^2)
  have hL : 0≤L := angularConstant_nonneg P
  have hd : 0≤d := norm_nonneg _
  have hU := hu.le.trans (hz₁.1.trans hz₁.2)
  have he : 0≤e := (Real.exp_pos _).le
  rw [Dheat_factor,Dheat_factor]
  refine (norm_smul_difference _ _ _ _).trans ?_
  calc
    _ ≤ e*(((6*L+12*L^2)*(u^2)⁻¹+τ*(6+12*L*U*u⁻¹))*d)
        + (τ*e*(2*U*d))*(6*L*u⁻¹+6*τ*U) := by
      exact add_le_add
        (mul_le_mul (gaussian_norm hτ hu.le hz₁.1 hz₂.1)
          (G_sub_norm hτ hu hz₁ hz₂ hw₁ hw₂) (norm_nonneg _) he)
        (mul_le_mul (gaussian_sub_norm hτ hu.le hz₁ hz₂ hw₁ hw₂) (G_norm hτ hu hw₁ hw₂)
          (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [L,d,e]; ring

end GoldbachDot.HinzMitsuiHeatDerivativeBound

end

section
namespace GoldbachDot.HinzMitsuiHeatMidpoint

open Set MeasureTheory
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

 

theorem norm_taylor_sub_le {S : Set E} (hS : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F} {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hd : ∀ p ∈ S, HasFDerivWithinAt f (D p) S p)
    {M R : ℝ} (hM : 0 ≤ M) (hR : ∀ p ∈ S, ‖p-x‖ ≤ R)
    (hD : ∀ p ∈ S, ‖D p - D x‖ ≤ M * ‖p-x‖) :
    ‖f y - f x - D x (y-x)‖ ≤ M * R * ‖y-x‖ := by
  have hh (p : E) (hp : p ∈ S) :
      HasFDerivWithinAt (fun z ↦ f z - D x z) (D p-D x) S p :=
    (hd p hp).sub (D x).hasFDerivAt.hasFDerivWithinAt
  have hb (p : E) (hp : p ∈ S) : ‖D p-D x‖ ≤ M*R :=
    (hD p hp).trans (mul_le_mul_of_nonneg_left (hR p hp) hM)
  have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hh hb hx hy
  rwa [map_sub, show f y - f x - (D x y - D x x) =
    (f y - D x y) - (f x - D x x) by abel]

 


theorem norm_midpoint_pair_le {S : Set E} (hS : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F} {x v : E}
    (hx : x ∈ S) (hp : x+v ∈ S) (hm : x-v ∈ S)
    (hd : ∀ p ∈ S, HasFDerivWithinAt f (D p) S p)
    {M R : ℝ} (hM : 0 ≤ M) (hR : ∀ p ∈ S, ‖p-x‖ ≤ R)
    (hD : ∀ p ∈ S, ‖D p - D x‖ ≤ M * ‖p-x‖) :
    ‖(f (x+v) + f (x-v)) - (f x + f x)‖ ≤ 2 * (M * R * ‖v‖) := by
  have hpos := norm_taylor_sub_le hS hx hp hd hM hR hD
  have hneg := norm_taylor_sub_le hS hx hm hd hM hR hD
  rw [show x+v-x=v by abel] at hpos
  rw [show x-v-x= -v by abel, norm_neg, map_neg] at hneg
  calc
    _ = ‖(f (x+v)-f x-D x v)+(f (x-v)-f x-(-D x v))‖ := by
      congr 1
      abel
    _ ≤ ‖f (x+v)-f x-D x v‖+‖f (x-v)-f x-(-D x v)‖ := norm_add_le _ _
    _ ≤ _ := by linarith


end GoldbachDot.HinzMitsuiHeatMidpoint

end

section
namespace GoldbachDot.HinzMitsuiHeatCell

open Set MeasureTheory HinzMitsuiHeatMidpoint
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

 


theorem norm_integral_sub_midpoint_le
    {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MeasurePreserving (fun v : E ↦ -v) μ μ)
    {S : Set E} (hS : Convex ℝ S) {f : E → F} {D : E → E →L[ℝ] F} {x : E} (hx : x∈S)
    (hf : Integrable (fun v ↦ f (x+v)) μ)
    (hd : ∀ p ∈ S, HasFDerivWithinAt f (D p) S p)
    {M R : ℝ} (hM : 0 ≤ M) (hR : ∀ p ∈ S, ‖p-x‖ ≤ R)
    (hD : ∀ p ∈ S, ‖D p-D x‖ ≤ M * ‖p-x‖)
    (hsupp : ∀ᵐ v ∂μ, x+v ∈ S ∧ x-v ∈ S) :
    ‖(∫ v, f (x+v) ∂μ) - μ.real univ • f x‖ ≤ (M * R^2) * μ.real univ := by
  have hreflect : (∫ v, f (x-v) ∂μ) = ∫ v, f (x+v) ∂μ := by
    simpa only [sub_eq_add_neg] using hμ.integral_comp (MeasurableEquiv.neg E).measurableEmbedding
      (fun v ↦ f (x+v))
  have hneg : Integrable (fun v ↦ f (x-v)) μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using hμ.integrable_comp_of_integrable hf
  have hbound : ∀ᵐ v ∂μ, ‖(f (x+v)+f (x-v))-(f x+f x)‖ ≤ 2*(M*R^2) := by
    filter_upwards [hsupp] with v hv
    have hvR := hR (x+v) hv.1
    rw [show x+v-x=v by abel] at hvR
    have h := norm_midpoint_pair_le hS hx hv.1 hv.2 hd hM hR hD
    have hMR : 0 ≤ M*R := mul_nonneg hM (le_trans (norm_nonneg v) hvR)
    calc
      _ ≤ 2*(M*R*‖v‖) := h
      _ ≤ 2*(M*R*R) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvR hMR) (by norm_num)
      _ = _ := by ring
  have hest := norm_integral_le_of_norm_le_const hbound
  change ‖∫ v, ((fun v ↦ f (x+v))+(fun v ↦ f (x-v))) v-(f x+f x) ∂μ‖ ≤ _ at hest
  rw [integral_sub (hf.add hneg) (integrable_const _)] at hest
  simp only [Pi.add_apply] at hest
  rw [integral_add hf hneg, hreflect, integral_const, smul_add] at hest
  have htwice : ∀ z w : F, z+z-(w+w) = (2:ℝ) • (z-w) := by
    intro z w
    rw [two_smul]
    abel
  rw [htwice, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hest
  linarith

 

theorem square_midpoint {f : (ℝ×ℝ) → F} {D : (ℝ×ℝ) → (ℝ×ℝ) →L[ℝ] F}
    {x : ℝ×ℝ} {M R : ℝ} (hM : 0≤M) (hR : 0≤R)
    (hd : ∀ p ∈ Metric.closedBall x R, HasFDerivWithinAt f (D p) (Metric.closedBall x R) p)
    (hD : ∀ p ∈ Metric.closedBall x R, ‖D p-D x‖ ≤ M * ‖p-x‖) :
    ‖(∫ v in Metric.closedBall (0 : ℝ×ℝ) R, f (x+v)) - (2*R)^2 • f x‖
      ≤ M * R^2 * (2*R)^2 := by
  let C : Set (ℝ×ℝ) := Metric.closedBall 0 R
  let μ : Measure (ℝ×ℝ) := volume.restrict C
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ((isCompact_closedBall (0 : ℝ×ℝ) R).measure_ne_top)
  have hneg : (fun v : ℝ×ℝ ↦ -v) '' C = C := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [C, Metric.mem_closedBall,dist_zero_right] using hw
    · intro hv
      exact ⟨-v, by simpa [C, Metric.mem_closedBall,dist_zero_right] using hv, neg_neg v⟩
  have hμ : MeasurePreserving (fun v : ℝ×ℝ ↦ -v) μ μ := by
    have hreal := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hprod : MeasurePreserving (fun v : ℝ×ℝ ↦ -v) volume volume := hreal.prod hreal
    have h := hprod.restrict_image_emb (MeasurableEquiv.neg (ℝ×ℝ)).measurableEmbedding C
    simpa [hneg, μ] using h
  have hx : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self hR
  have hp (v : ℝ×ℝ) (hv : v∈C) : x+v ∈ Metric.closedBall x R := by
    simpa [C, Metric.mem_closedBall,dist_eq_norm,add_comm x v] using hv
  have hm (v : ℝ×ℝ) (hv : v∈C) : x-v ∈ Metric.closedBall x R := by
    rw [sub_eq_add_neg]
    exact hp _ (by simpa [C,Metric.mem_closedBall,dist_zero_right] using hv)
  have hf : Integrable (fun v ↦ f (x+v)) μ := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ×ℝ) R)
    have hcf : ContinuousOn f (Metric.closedBall x R) := fun p hp' ↦ (hd p hp').continuousWithinAt
    exact hcf.comp (show ContinuousOn (fun v ↦ x+v) C by fun_prop) hp
  have h := norm_integral_sub_midpoint_le hμ (convex_closedBall x R) hx hf hd hM
    (fun p hp' ↦ by simpa only [Metric.mem_closedBall,dist_eq_norm] using hp') hD
    ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun v hv ↦ ⟨hp v hv, hm v hv⟩)
  have hC : C = Icc (-R) R ×ˢ Icc (-R) R := by
    ext v
    rw [show v∈C ↔ ‖v‖ ≤ R by simp [C,Metric.mem_closedBall,dist_zero_right],
      Prod.norm_def,max_le_iff]
    simp only [Set.mem_prod, Set.mem_Icc, Real.norm_eq_abs, abs_le]
  have hvol : μ.real univ = (2*R)^2 := by
    rw [show μ.real univ = (volume C).toReal by simp [μ, measureReal_def],hC,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0≤R-(-R))]
    ring
  rwa [hvol] at h


end GoldbachDot.HinzMitsuiHeatCell

end

section
namespace GoldbachDot.HinzMitsuiHeatComparable
open Set HinzMitsuiHeatWeight HinzMitsuiHeatFactors HinzMitsuiHeatDerivativeBound HinzMitsuiHeatCell

 

theorem exp_poly_absorb {q A B C : ℝ} (hq : 0≤q) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) :
    Real.exp (-q)*(A+B*q+C*q^2) ≤ (A+2*B+16*C)*Real.exp (-q/2) := by
  have he : 1≤Real.exp (q/2) := Real.one_le_exp_iff.mpr (by positivity)
  have h₁ : q≤2*Real.exp (q/2) := by linarith [Real.add_one_le_exp (q/2)]
  have hq4 : q≤4*Real.exp (q/4) := by linarith [Real.add_one_le_exp (q/4)]
  have h₂ : q^2≤16*Real.exp (q/2) := by
    calc
      _ ≤ (4*Real.exp (q/4))^2 := (sq_le_sq₀ hq (by positivity)).mpr hq4
      _ = 16*(Real.exp (q/4)*Real.exp (q/4)) := by ring
      _ = _ := by rw [←Real.exp_add,show q/4+q/4=q/2 by ring]
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hA)
      (mul_le_mul_of_nonneg_left h₁ hB)) (mul_le_mul_of_nonneg_left h₂ hC)
  have h' : A+B*q+C*q^2≤(A+2*B+16*C)*Real.exp (q/2) := by linarith
  calc
    _ ≤ Real.exp (-q)*((A+2*B+16*C)*Real.exp (q/2)) :=
      mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
    _ = (A+2*B+16*C)*(Real.exp (-q)*Real.exp (q/2)) := by ring
    _ = _ := by rw [←Real.exp_add,show -q+q/2= -q/2 by ring]

noncomputable def heatConstant (P K : ℝ) : ℝ :=
  6*angularConstant P+12*(angularConstant P)^2 + 2*(6+24*angularConstant P*K) +192*K^2

theorem heatConstant_nonneg (P : ℝ) {K : ℝ} (hK : 0≤K) : 0≤heatConstant P K := by
  unfold heatConstant
  have := angularConstant_nonneg P
  positivity

 

theorem Dheat_sub_norm_comparable {P τ u K : ℝ} (hτ : 0≤τ) (hu : 0<u) (hK : 0≤K)
    {z w : ℝ×ℝ} (hz₁ : z.1∈Icc u (K*u)) (hz₂ : z.2∈Icc u (K*u))
    (hw₁ : w.1∈Icc u (K*u)) (hw₂ : w.2∈Icc u (K*u)) :
    ‖Dheat P τ z-Dheat P τ w‖ ≤
      heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖z-w‖ := by
  let L := angularConstant P
  let A := 6*L+12*L^2
  let B := 6+24*L*K
  let C := 12*K^2
  let q := τ*u^2
  have hL : 0≤L := angularConstant_nonneg P
  have habs := exp_poly_absorb (show 0≤q by dsimp [q]; positivity)
    (show 0≤A by dsimp [A]; positivity) (show 0≤B by dsimp [B]; positivity)
    (show 0≤C by dsimp [C]; positivity)
  refine (Dheat_sub_norm_rect hτ hu hz₁ hz₂ hw₁ hw₂).trans ?_
  calc
    _ = (Real.exp (-q)*(A+B*q+C*q^2))*((u^2)⁻¹*‖z-w‖) := by
      dsimp [q,A,B,C,L]
      rw [←neg_mul τ (u^2)]
      field_simp
    _ ≤ ((A+2*B+16*C)*Real.exp (-q/2))*((u^2)⁻¹*‖z-w‖) :=
      mul_le_mul_of_nonneg_right habs (by positivity)
    _ = _ := by
      dsimp [A,B,C,L,q,heatConstant]
      rw [←neg_mul τ (u^2)]
      ring

 



theorem heat_square_midpoint {P τ u K R : ℝ} (hτ : 0≤τ) (hu : 0<u) (hK : 0≤K)
    (hR : 0≤R) (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (x : ℝ×ℝ)
    (hcell : ∀ p ∈ Metric.closedBall x R, (A p).1∈Icc u (K*u) ∧ (A p).2∈Icc u (K*u)) :
    ‖(∫ v in Metric.closedBall (0:ℝ×ℝ) R, heatWeight P τ (A (x+v))) -
      (2*R)^2 • heatWeight P τ (A x)‖ ≤
      (heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖A‖^2)*R^2*(2*R)^2 := by
  let D := fun p ↦ (Dheat P τ (A p)).comp A
  let M := heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)
  have hM : 0≤M := by
    have := heatConstant_nonneg P hK
    dsimp [M]
    positivity
  have hx : x∈Metric.closedBall x R := Metric.mem_closedBall_self hR
  have hxf := hcell x hx
  have hdiff (p : ℝ×ℝ) (hp : p∈Metric.closedBall x R) :
      HasFDerivWithinAt (fun w ↦ heatWeight P τ (A w)) (D p) (Metric.closedBall x R) p := by
    have hh := hcell p hp
    exact ((heatWeight_hasFDerivAt ⟨hu.trans_le hh.1.1,hu.trans_le hh.2.1⟩).comp p
      A.hasFDerivAt).hasFDerivWithinAt
  have hdbound (p : ℝ×ℝ) (hp : p∈Metric.closedBall x R) :
      ‖D p-D x‖ ≤ (M*‖A‖^2)*‖p-x‖ := by
    have hh := hcell p hp
    have ha : ‖A p-A x‖ ≤ ‖A‖*‖p-x‖ := by
      rw [←A.map_sub]
      exact A.le_opNorm _
    have hc : ‖Dheat P τ (A p)-Dheat P τ (A x)‖ ≤ M*‖A p-A x‖ :=
      Dheat_sub_norm_comparable hτ hu hK hh.1 hh.2 hxf.1 hxf.2
    change ‖(Dheat P τ (A p)).comp A-(Dheat P τ (A x)).comp A‖ ≤ _
    rw [←ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖Dheat P τ (A p)-Dheat P τ (A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M*(‖A‖*‖p-x‖))*‖A‖ :=
        mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left ha hM)) (norm_nonneg _)
      _ = _ := by ring
  exact square_midpoint (by positivity) hR hdiff hdbound

end GoldbachDot.HinzMitsuiHeatComparable

end
