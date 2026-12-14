import Conjectures.Tfc.Tf153.Tf000Group1
import Conjectures.Tfc.Tf153.Tf000Group2
import Conjectures.Tfc.Tf153.Tf022Part01Group1
import Conjectures.Tfc.Tf153.Tf022Part01Group2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf022Part01 by team109 (f3a5992f2), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf022Part01.SphereKernelOrder
section
open TfcTf000 EuclideanGeometry
open scoped InnerProductSpace
namespace CriticalScale
theorem sphere_distance_gap {N : ℕ} (c x y : Space N) {R : ℝ} (hR : 0<R)
    (hx : R < dist x c) (hy : R < dist y c) :
    dist x y < (dist y c/R)*dist x (inversion c R y) := by
  let z := x-c
  let w := y-c
  let t := (R/‖w‖)^2
  have hw : R<‖w‖ := by simpa [w,dist_eq_norm] using hy
  have hz : R<‖z‖ := by simpa [z,dist_eq_norm] using hx
  have hwp := hR.trans hw
  have hI : x-inversion c R y = z-t • w := by
    change x-((R/dist y c)^2 • (y-c)+c) = (x-c)-t • (y-c)
    rw [dist_eq_norm]; dsimp [t,w]; abel
  have hxy : x-y=z-w := by dsimp [z,w]; abel
  have hid : ‖w‖^2*‖x-inversion c R y‖^2-R^2*‖x-y‖^2 =
      (‖w‖^2-R^2)*(‖z‖^2-R^2) := by
    rw [hI,hxy,norm_sub_sq_real z (t • w),norm_sub_sq_real z w,norm_smul,real_inner_smul_right,
      Real.norm_of_nonneg (sq_nonneg (R/‖w‖))]
    dsimp [t]; field_simp [hwp.ne'] <;> ring
  have hgap : 0 < (‖w‖^2-R^2)*(‖z‖^2-R^2) :=
    mul_pos (sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg w)).2 hw))
      (sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg z)).2 hz))
  rw [dist_eq_norm,dist_eq_norm y c,dist_eq_norm x (inversion c R y)]
  change ‖x-y‖ < (‖w‖/R)*‖x-inversion c R y‖
  rw [div_mul_eq_mul_div,lt_div_iff₀ hR]
  apply (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) hR.le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  nlinarith only [hid,hgap]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.StrictSphereKernel
section
open TfcTf000 EuclideanGeometry
namespace CriticalScale
theorem strict_sphere_kernel {N : ℕ} {α R : ℝ} (ha : 0<α) (han : α<N)
    (hR : 0<R) (c x y : Space N) (hx : R<dist x c) (hy : R<dist y c) (hxy : x≠y) :
    (R/dist y c)^((N:ℝ)-α)*rieszKernel N α (x-inversion c R y) <
    rieszKernel N α (x-y) := by
  have hd := sphere_distance_gap c x y hR hx hy
  have H := Real.rpow_lt_rpow_of_neg (dist_pos.mpr hxy) hd (sub_neg.mpr han)
  have hh : (dist y c/R)^(α-(N:ℝ))=(R/dist y c)^((N:ℝ)-α) := by
    rw [show α-(N:ℝ) = -((N:ℝ)-α) by ring,Real.rpow_neg (div_nonneg dist_nonneg hR.le),
      ←Real.inv_rpow (div_nonneg dist_nonneg hR.le),inv_div]
  rw [Real.mul_rpow (div_nonneg dist_nonneg hR.le) dist_nonneg,hh] at H
  simp only [rieszKernel_eq_norm_rpow han,←dist_eq_norm]
  simpa only [mul_left_comm] using mul_lt_mul_of_pos_left H (rieszConstant_pos ha han)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereCrossKernel
section
open TfcTf000 EuclideanGeometry
namespace CriticalScale
theorem cross_kernel_symm {N : ℕ} {α R : ℝ} (han : α<N) (hR : 0<R) (c x y : Space N)
    (hx : x≠c) (hy : y≠c) :
    (R/dist x c)^((N:ℝ)-α)*rieszKernel N α (inversion c R x-y) =
    (R/dist y c)^((N:ℝ)-α)*rieszKernel N α (x-inversion c R y) := by
  have hx0 := div_pos hR (dist_pos.mpr hx)
  have hy0 := div_pos hR (dist_pos.mpr hy)
  have hiy : inversion c R y≠c := fun h => hy ((inversion_eq_center hR.ne').mp h)
  have H := inversion_kernel han hR hx hiy
  rw [inversion_inversion c hR.ne',dist_inversion_center] at H
  have he : R/(R^2/dist y c)=(R/dist y c)⁻¹ := by field_simp
  have hc : (R/dist x c)^((N:ℝ)-α)*(R/dist x c)^(α-(N:ℝ))=1 := by
    rw [←Real.rpow_add hx0,show (N:ℝ)-α+(α-(N:ℝ))=0 by ring,Real.rpow_zero]
  have hd : ((R/dist y c)⁻¹)^(α-(N:ℝ))=(R/dist y c)^((N:ℝ)-α) := by
    rw [Real.inv_rpow hy0.le,←Real.rpow_neg hy0.le,neg_sub]
  rw [H,he,hd,←mul_assoc,←mul_assoc,hc,one_mul]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ExteriorPairIntegral
section
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
theorem exterior_pair_integral {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R)
    (F : Space N → Profile N) (hrows : ∀ x, Integrable (F x) volume)
    (hout : Integrable (fun x => ∫ y, F x y) volume) :
    let E := {x : Space N | R < dist x c}
    let I := inversion c R
    let J := fun x => ((R/dist x c)^2)^N
    (∫ x, ∫ y, F x y) = ∫ x in E, ∫ y in E,
      F x y + J x * F (I x) y + J y * (F x (I y) + J x * F (I x) (I y)) := by
  intro E I J
  rw [exterior_integral hn c hR _ hout]
  apply setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_id.dist measurable_const))
  intro x _
  let H := fun y => F x y + J x * F (I x) y
  have hH : Integrable H volume := (hrows x).add ((hrows (I x)).const_mul _)
  calc
    _ = ∫ y, H y := by
      change (∫ y, F x y) + J x * (∫ y, F (I x) y) = ∫ y, F x y + J x * F (I x) y
      rw [integral_add (hrows x) ((hrows (I x)).const_mul _),integral_const_mul]
    _ = _ := exterior_integral hn c hR H hH
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereQuartet
section
open TfcTf000 EuclideanGeometry PolarizationAlgebra
namespace CriticalScale
theorem sphere_quartet {N : ℕ} {α R : ℝ} (han : α<N) (hR : 0<R) (c : Space N)
    (f : Profile N) (x y : Space N) (hx : x≠c) (hy : y≠c) :
    let K := rieszKernel N α
    let I := inversion c R
    let F := fun a b => K (a-b)*f a*f b
    let J := fun z => ((R/dist z c)^2)^N
    F x y + J x * F (I x) y + J y * (F x (I y) + J x * F (I x) (I y)) =
      quartet (K (x-y)) ((R/dist y c)^((N:ℝ)-α)*K (x-I y))
        (f x) (kelvin ((N:ℝ)+α) c R f x) (f y) (kelvin ((N:ℝ)+α) c R f y) := by
  intro K I F J
  let a := fun z => (R/dist z c)^((N:ℝ)+α)
  let b := fun z => (R/dist z c)^((N:ℝ)-α)
  have hj (z : Space N) (hz : z≠c) : J z = a z*b z := by
    have h := div_pos hR (dist_pos.mpr hz)
    dsimp only [J,a,b]
    rw [←Real.rpow_add h,←Real.rpow_natCast ((R/dist z c)^2) N,←Real.rpow_two,←Real.rpow_mul h.le]
    congr 1; ring
  have hcan (z : Space N) (hz : z≠c) : b z * (R/dist z c)^(α-(N:ℝ))=1 := by
    dsimp only [b]
    rw [←Real.rpow_add (div_pos hR (dist_pos.mpr hz)),show (N:ℝ)-α+(α-(N:ℝ))=0 by ring,Real.rpow_zero]
  have hii : b x*b y*K (I x-I y)=K (x-y) := by
    change b x*b y*rieszKernel N α (inversion c R x-inversion c R y) = _
    rw [inversion_kernel han hR hx hy]
    calc
      _ = (b x*(R/dist x c)^(α-(N:ℝ)))*(b y*(R/dist y c)^(α-(N:ℝ)))*K (x-y) := by dsimp only [K]; ring
      _ = _ := by rw [hcan x hx,hcan y hy,one_mul,one_mul]
  have hc : b x*K (I x-y)=b y*K (x-I y) := cross_kernel_symm han hR c x y hx hy
  rw [hj x hx,hj y hy]
  change _ = quartet _ _ (f x) (a x * f (I x)) (f y) (a y * f (I y))
  unfold quartet
  dsimp only [F]
  linear_combination a x*f (I x)*f y*hc + a x*a y*f (I x)*f (I y)*hii
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereEnergyFormula
section
open TfcTf000 EuclideanGeometry MeasureTheory PolarizationAlgebra
namespace CriticalScale

noncomputable def sphereQuartet {N : ℕ} (α : ℝ) (c : Space N) (R : ℝ) (f : Profile N)
    (x y : Space N) : ℝ :=
  quartet (rieszKernel N α (x-y))
    ((R/dist y c)^((N:ℝ)-α)*rieszKernel N α (x-inversion c R y))
    (f x) (kelvin ((N:ℝ)+α) c R f x) (f y) (kelvin ((N:ℝ)+α) c R f y)

theorem sphere_energy_formula {N : ℕ} (hn : 1≤N) {α R : ℝ} (han : α<N)
    (hR : 0<R) (c : Space N) (f : Profile N)
    (hr : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*f x*f y) volume)
    (ho : Integrable (fun x => ∫ y, rieszKernel N α (x-y)*f x*f y) volume) :
    let E := {x : Space N | R < dist x c}
    (∫ x, ∫ y, rieszKernel N α (x-y)*f x*f y) =
      ∫ x in E, ∫ y in E, sphereQuartet α c R f x y := by
  intro E
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hne (z : Space N) (hz : z∈E) : z≠c := dist_pos.mp (hR.trans hz)
  rw [exterior_pair_integral hn c hR _ hr ho]
  apply setIntegral_congr_fun hE
  intro x hx
  apply setIntegral_congr_fun hE
  intro y hy
  exact sphere_quartet han hR c f x y (hne x hx) (hne y hy)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereQuartetGain
section
open TfcTf000 EuclideanGeometry PolarizationAlgebra
namespace CriticalScale
theorem sphere_quartet_gain {N : ℕ} {α R : ℝ} (ha : 0<α) (han : α<N) (hR : 0<R)
    (c : Space N) (f : Profile N) {x y : Space N} (hx : R < dist x c) (hy : R < dist y c)
    (hxy : x≠y) :
    let s := (N:ℝ)+α
    let P := spherePolar s c R f
    sphereQuartet α c R f x y ≤ sphereQuartet α c R P x y ∧
    (sphereQuartet α c R P x y = sphereQuartet α c R f x y ↔
      0 ≤ (f x-kelvin s c R f x)*(f y-kelvin s c R f y)) := by
  intro s P
  have hk := strict_sphere_kernel ha han hR c x y hx hy hxy
  have hx' := dist_pos.mp (hR.trans hx)
  have hy' := dist_pos.mp (hR.trans hy)
  dsimp only [sphereQuartet,P]
  rw [kelvin_spherePolar s c hR f hx',kelvin_spherePolar s c hR f hy']
  simp only [spherePolar,ite_eq_left hx.le,ite_eq_left hy.le]
  exact ⟨sortedQuartet_ge hk.le,sortedQuartet_eq_iff_orientation hk⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereEnergyIntegrable
section
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem sphere_quartet_integrable {N : ℕ} (hn : 1≤N) {α R : ℝ} (han : α<N)
    (hR : 0<R) (c : Space N) (f : Profile N)
    (hr : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*f x*f y) volume)
    (ho : Integrable (fun x => ∫ y, rieszKernel N α (x-y)*f x*f y) volume) :
    let E := {x : Space N | R < dist x c}
    (∀ᵐ x ∂volume.restrict E, IntegrableOn (sphereQuartet α c R f x) E volume) ∧
      IntegrableOn (fun x => ∫ y in E, sphereQuartet α c R f x y) E volume := by
  intro E
  let J := fun z => ((R/dist z c)^2)^N
  let I := inversion c R
  let F := fun x y => rieszKernel N α (x-y)*f x*f y
  let U := fun x => ∫ y, F x y
  let H := fun x y => F x y + J x * F (I x) y
  let Q := sphereQuartet α c R f
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hm := ae_restrict_mem (μ:=(volume : Measure (Space N))) hE
  have hH (x) : Integrable (H x) volume := (hr x).add ((hr (I x)).const_mul _)
  have hi (g : Profile N) : Integrable g volume → Integrable (fun y => J y*g (I y)) volume :=
    (inversion_integrable hn c hR.ne' g).mp
  have heq (x : Space N) (hx : x∈E) : (fun y => H x y + J y*H x (I y)) =ᵐ[volume.restrict E] Q x :=
    hm.mono fun y hy => sphere_quartet han hR c f x y (dist_pos.mp (hR.trans hx)) (dist_pos.mp (hR.trans hy))
  refine ⟨hm.mono fun x hx => (((hH x).add (hi _ (hH x))).integrableOn.congr_fun_ae (heq x hx)), ?_⟩
  have hu : Integrable (fun x => U x + J x * U (I x)) volume := ho.add (hi _ ho)
  apply hu.integrableOn.congr_fun_ae
  filter_upwards [hm] with x hx
  calc
    _ = ∫ y, H x y := by
      change U x + J x * U (I x) = ∫ y, F x y + J x * F (I x) y
      rw [integral_add (hr x) ((hr (I x)).const_mul _),integral_const_mul]
    _ = _ := (exterior_integral hn c hR (H x) (hH x)).trans (integral_congr_ae (heq x hx))
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.IteratedOrder
section
open MeasureTheory
namespace CriticalScale

theorem iterated_order {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : X → X → ℝ) (g : X → ℝ)
    (hA : ∀ᵐ x ∂μ, Integrable (A x) μ) (hB : ∀ᵐ x ∂μ, Integrable (B x) μ)
    (ha : Integrable (fun x => ∫ y, A x y ∂μ) μ) (hb : Integrable (fun x => ∫ y, B x y ∂μ) μ)
    (hgain : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, A x y ≤ B x y ∧ (B x y = A x y → 0≤g x*g y))
    (he : (∫ x, ∫ y, B x y ∂μ ∂μ) ≤ ∫ x, ∫ y, A x y ∂μ ∂μ) :
    (∀ᵐ x ∂μ, 0≤g x) ∨ (∀ᵐ x ∂μ, g x≤0) := by
  have hr : ∀ᵐ x ∂μ, (∫ y, A x y ∂μ) ≤ ∫ y, B x y ∂μ := by
    filter_upwards [hA,hB,hgain] with x h₁ h₂ h₃
    exact integral_mono_ae h₁ h₂ (h₃.mono fun _ h => h.1)
  have hdiff : (∫ x, ((∫ y, B x y ∂μ) - ∫ y, A x y ∂μ) ∂μ) = 0 := by
    rw [integral_sub hb ha,sub_eq_zero]
    exact le_antisymm he (integral_mono_ae ha hb hr)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hr.mono fun _ h => sub_nonneg.mpr h) (hb.sub ha)).mp hdiff
  have hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0≤g x*g y := by
    filter_upwards [hA,hB,hgain,hz] with x h₁ h₂ h₃ hx
    have hzero : (∫ y, B x y - A x y ∂μ)=0 := by rw [integral_sub h₂ h₁]; exact hx
    have hp := (integral_eq_zero_iff_of_nonneg_ae (h₃.mono fun _ h => sub_nonneg.mpr h.1) (h₂.sub h₁)).mp hzero
    filter_upwards [hp,h₃] with y hy h
    exact h.2 (sub_eq_zero.mp hy)
  by_cases h : ∀ᵐ x ∂μ, 0≤g x
  · exact Or.inl h
  right
  by_contra hh
  apply h
  filter_upwards [hpair] with x hx
  by_contra! hxneg
  apply hh
  filter_upwards [hx] with y hy
  by_contra! hypos
  exact (mul_neg_of_neg_of_pos hxneg hypos).not_ge hy
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SphereOrder
section
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale

theorem sphere_order_of_energy {N : ℕ} (hn : 1≤N) {α R : ℝ} (ha : 0<α) (han : α<N)
    (hR : 0<R) (c : Space N) (f : Profile N) :
    let s := (N:ℝ)+α
    let P := spherePolar s c R f
    let E := {x : Space N | R < dist x c}
    let F := fun (g : Profile N) x y => rieszKernel N α (x-y)*g x*g y
    (∀ x, Integrable (F f x) volume) →
    Integrable (fun x => ∫ y, F f x y) volume →
    (∀ x, Integrable (F P x) volume) →
    Integrable (fun x => ∫ y, F P x y) volume →
    (∫ x, ∫ y, F P x y) ≤ (∫ x, ∫ y, F f x y) →
    (∀ᵐ x ∂volume.restrict E, kelvin s c R f x ≤ f x) ∨
    (∀ᵐ x ∂volume.restrict E, f x ≤ kelvin s c R f x) := by
  intro s P E F hf ho hp hu he
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hm := ae_restrict_mem (μ:=(volume : Measure (Space N))) hE
  obtain ⟨hA,hao⟩ := sphere_quartet_integrable hn han hR c f hf ho
  obtain ⟨hB,hbo⟩ := sphere_quartet_integrable hn han hR c P hp hu
  have he' : (∫ x in E, ∫ y in E, sphereQuartet α c R P x y) ≤ ∫ x in E, ∫ y in E, sphereQuartet α c R f x y := by
    rw [←sphere_energy_formula hn han hR c P hp hu,←sphere_energy_formula hn han hR c f hf ho]
    exact he
  let g := fun x => f x - kelvin s c R f x
  have H := iterated_order (volume.restrict E) (sphereQuartet α c R f) (sphereQuartet α c R P) g hA hB hao hbo
  have hpair : ∀ᵐ x ∂volume.restrict E, ∀ᵐ y ∂volume.restrict E, sphereQuartet α c R f x y ≤ sphereQuartet α c R P x y ∧
      (sphereQuartet α c R P x y = sphereQuartet α c R f x y → 0≤g x*g y) := by
    filter_upwards [hm] with x hx
    filter_upwards [hm,ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
    have h := sphere_quartet_gain ha han hR c f hx hy (Ne.symm hyx)
    exact ⟨h.1,h.2.mp⟩
  rcases H hpair he' with h|h
  · exact Or.inl (h.mono fun _ hh => sub_nonneg.mp hh)
  · exact Or.inr (h.mono fun _ hh => sub_nonpos.mp hh)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CappedCriticalRows
section
open TfcTf000 SmallSetInteraction PotentialRegularity HardCap MeasureTheory
namespace CriticalScale
theorem capped_critical_rows {N : ℕ} (hn : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N)
    (f : Profile N) (hf : ∀ x, |f x|≤1)
    (hm : MemLp f (ENNReal.ofReal (2*(N:ℝ)/((N:ℝ)+α))) (lebesgue N)) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*f y) (lebesgue N) := by
  let t := 2*(N:ℝ)/((N:ℝ)-α)
  let r := 2*(N:ℝ)/((N:ℝ)+α)
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hminus := sub_pos.mpr han
  have hplus := add_pos hn' ha
  have ht : 1<t := by dsimp [t]; rw [lt_div_iff₀ hminus]; linarith
  have hr : 1<r := by dsimp [r]; rw [lt_div_iff₀ hplus]; linarith
  have hh : 1/t+1/r=1 := by dsimp [t,r]; field_simp; ring
  have hfar : (N:ℝ)<((N:ℝ)-α)*t := by dsimp [t]; field_simp; nlinarith
  have hF := (explicit_convolution_bound ht hr hh (rieszFarKernel_memLp hn ha han (zero_lt_one.trans ht) hfar) hm x).1
  have hnK : MemLp (rieszNearKernel N α) 1 (lebesgue N) := by
    simpa using rieszNearKernel_memLp hn ha han (show (0:ℝ)<1 by norm_num) (by simpa using sub_lt_self (N:ℝ) ha)
  have htrans := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hnear : Integrable (fun y => rieszNearKernel N α (x-y)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (hnK.comp_measurePreserving htrans)
  have hnear' : Integrable (fun y => rieszNearKernel N α (x-y)*f y) (lebesgue N) := by
    apply hnear.norm.mono' (hnear.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    apply ae_of_all
    intro y
    change ‖rieszNearKernel N α (x-y)*f y‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hf y)
  simp only [rieszKernel_eq_near_add_far,add_mul]
  exact hnear'.add hF
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.InversionMassTransfer
section
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
theorem inversion_mass_transfer {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R)
    (F G : Profile N) (hF : Integrable F volume) (hm : Measurable G) (hg : ∀ x, 0≤G x)
    (he : (fun x => G x + ((R/dist x c)^2)^N * G (inversion c R x)) =ᵐ[volume]
      fun x => F x + ((R/dist x c)^2)^N * F (inversion c R x)) :
    (∫ x, G x) = ∫ x, F x := by
  let A (f : Profile N) (x : Space N) := ((R/dist x c)^2)^N * f (inversion c R x)
  have hi (f : Profile N) : Integrable f volume → Integrable (A f) volume :=
    (inversion_integrable hn c hR.ne' f).mp
  have hs : Integrable (fun x => G x + A G x) volume := (hF.add (hi F hF)).congr he.symm
  have hG : Integrable G volume := by
    apply hs.mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (hg x)]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sq_nonneg _) _) (hg _))
  have h := integral_congr_ae he
  change (∫ x, G x + A G x) = ∫ x, F x + A F x at h
  rw [integral_add hG (hi G hG),integral_add hF (hi F hF)] at h
  have eqA (f : Profile N) : (∫ x, A f x) = ∫ x, f x := (inversion_integral hn c hR.ne' f).symm
  rw [eqA,eqA] at h
  linarith
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.PolarMassConservation
section
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
theorem spherePolar_mass {N : ℕ} (hn : 1≤N) {s t R : ℝ} (hs : 0 ≤ s)
    (hR : 0<R) (c : Space N) (f : Profile N) (hf : ∀ x, 0≤f x ∧ f x≤1)
    (hm : Measurable f) (hint : Integrable (fun x => (f x)^t) volume)
    (hst : s*t=2*(N:ℝ)) :
    (∫ x, (spherePolar s c R f x)^t) = ∫ x, (f x)^t := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let P := spherePolar s c R f
  have hp (x) : 0≤P x := (spherePolar_bounds hs hR c hf x).1
  apply inversion_mass_transfer hn c hR (fun x => (f x)^t) (fun x => (P x)^t) hint
    ((measurable_spherePolar s c R hm).pow_const t) (fun x => Real.rpow_nonneg (hp x) _)
  filter_upwards [volume.ae_ne c] with x hx
  change (P x)^t + _ = (f x)^t + _
  rw [←kelvin_power hR c P hp hst x,←kelvin_power hR c f (fun y => (hf y).1) hst x]
  exact spherePolar_pair_mass hR c f hx
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.PolarOuterIntegral
section
open TfcTf000 SmallSetInteraction MeasureTheory
namespace CriticalScale

theorem polar_outer_integrable {N : ℕ} {α θ : ℝ} (ha : 0<α) (han : α<N) (ht : 0≤θ)
    (f k P : Profile N) (hnf : ∀ x, 0≤f x) (hnk : ∀ x, 0≤k x) (hnP : ∀ x, 0≤P x)
    (hP : ∀ x, P x≤f x+k x) (hm : Measurable P)
    (hf : Integrable (fun x => (f x)^(θ+1)) volume)
    (hk : Integrable (fun x => (k x)^(θ+1)) volume)
    (hr : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*P y) volume)
    (hVf : ∀ᵐ x ∂volume, densityPotential N α f x=(f x)^θ ∧ 0<f x)
    (hVk : ∀ᵐ x ∂volume, densityPotential N α k x=(k x)^θ ∧ 0<k x) :
    Integrable (fun x => densityPotential N α P x * P x) volume := by
  apply ((hf.add hk).const_mul 4).mono' ((densityPotential_aestronglyMeasurable hm.aestronglyMeasurable).mul hm.aestronglyMeasurable)
  filter_upwards [hVf,hVk] with x hx hy
  let K := fun y : Space N => rieszKernel N α (x-y)
  have hnK y : 0≤K y := rieszKernel_nonneg ha han _
  have hif : Integrable (fun y => K y*f y) volume := by
    by_contra hh
    have hh' : densityPotential N α f x=0 := integral_undef hh
    linarith [hx.1,Real.rpow_pos_of_pos hx.2 θ]
  have hik : Integrable (fun y => K y*k y) volume := by
    by_contra hh
    have hh' : densityPotential N α k x=0 := integral_undef hh
    linarith [hy.1,Real.rpow_pos_of_pos hy.2 θ]
  have hV : densityPotential N α P x≤(f x)^θ+(k x)^θ := by
    rw [←hx.1,←hy.1]
    change (∫ y, K y*P y) ≤ (∫ y, K y*f y) + ∫ y, K y*k y
    rw [←integral_add hif hik]
    apply integral_mono (hr x) (hif.add hik)
    intro y
    change K y * P y ≤ K y * f y + K y * k y
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hP y) (hnK y)
  have hVp : 0≤densityPotential N α P x := integral_nonneg fun y => mul_nonneg (hnK y) (hnP y)
  change ‖densityPotential N α P x * P x‖ ≤ 4*((f x)^(θ+1)+(k x)^(θ+1))
  rw [Real.norm_of_nonneg (mul_nonneg hVp (hnP x)),Real.rpow_add_one hx.2.ne',Real.rpow_add_one hy.2.ne']
  apply (mul_le_mul hV (hP x) (hnP x) (hVp.trans hV)).trans
  rcases le_total (f x) (k x) with h|h
  · have hθ := Real.rpow_le_rpow (hnf x) h ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (hnk x),mul_nonneg (sub_nonneg.mpr h) (Real.rpow_nonneg (hnk x) θ),
      mul_nonneg (hnf x) (Real.rpow_nonneg (hnf x) θ)]
  · have hθ := Real.rpow_le_rpow (hnk x) h ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (hnf x),mul_nonneg (sub_nonneg.mpr h) (Real.rpow_nonneg (hnf x) θ),
      mul_nonneg (hnk x) (Real.rpow_nonneg (hnk x) θ)]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.KelvinCriticalEquation
section
open TfcTf000 EuclideanGeometry SmallSetInteraction
namespace CriticalScale

theorem critical_kelvin_equation {N : ℕ} (hn : 1≤N) {α R θ : ℝ} (han : α<N)
    (hR : 0<R) (ht : ((N:ℝ)+α)*θ=(N:ℝ)-α) (c : Space N) (f : Profile N) (hf : ∀ x, 0<f x)
    (he : ∀ x, densityPotential N α f x=(f x)^θ) {x : Space N} (hx : x≠c) :
    let k := kelvin ((N:ℝ)+α) c R f
    densityPotential N α k x=(k x)^θ ∧ 0<k x := by
  intro k
  have h := div_pos hR (dist_pos.mpr hx)
  refine ⟨?_,mul_pos (Real.rpow_pos_of_pos h _) (hf _)⟩
  rw [←kelvin_potential hn han hR c f hx]
  change (R/dist x c)^((N:ℝ)-α)*densityPotential N α f (inversion c R x) =
    ((R/dist x c)^((N:ℝ)+α)*f (inversion c R x))^θ
  rw [he,Real.mul_rpow (Real.rpow_nonneg h.le _) (hf _).le,←Real.rpow_mul h.le,ht]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.PolarAdmissibility
section
open TfcTf000 SmallSetInteraction EuclideanGeometry MeasureTheory
namespace CriticalScale

theorem polar_critical_admissible {N : ℕ} (hn : 1≤N) {α R : ℝ} (ha : 0<α)
    (han : α<N) (hR : 0<R) (c : Space N) (f : Profile N) (hm : Measurable f)
    (hf : ∀ x, 0<f x ∧ f x≤1) :
    let s := (N:ℝ)+α
    let t := 2*(N:ℝ)/s
    let θ := ((N:ℝ)-α)/s
    let P := spherePolar s c R f
    Integrable (fun x => (f x)^t) volume → 0 < (∫ x, (f x)^t) →
    (∀ x, densityPotential N α f x=(f x)^θ) →
    (∫ x, (P x)^t) = (∫ x, (f x)^t) ∧
    (∀ x, Integrable (fun y => rieszKernel N α (x-y)*P y) volume) ∧
    Integrable (fun x => densityPotential N α P x * P x) volume := by
  intro s t θ P hi hpos hEq
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := add_pos hn' ha
  have ht : 0<t := div_pos (mul_pos two_pos hn') hs
  have hθ : 0≤θ := div_nonneg (sub_pos.mpr han).le hs.le
  have hst : s*t=2*(N:ℝ) := by dsimp [t]; field_simp
  have hsθ : s*θ=(N:ℝ)-α := by dsimp [θ]; field_simp
  have he : θ+1=t := by dsimp [θ,t,s]; field_simp; ring
  have hb x := spherePolar_bounds hs.le hR c (fun z => ⟨(hf z).1.le,(hf z).2⟩) x
  have hmass := spherePolar_mass hn hs.le hR c f (fun z => ⟨(hf z).1.le,(hf z).2⟩) hm hi hst
  have hPm : Measurable P := measurable_spherePolar s c R hm
  have hInt : Integrable (fun x => (P x)^t) volume := by
    by_contra hh
    exact hpos.ne' (hmass.symm.trans (integral_undef hh))
  have hLp : MemLp P (ENNReal.ofReal t) volume := by
    apply (integrable_norm_rpow_iff hPm.aestronglyMeasurable (by simp [ht]) ENNReal.ofReal_ne_top).1
    have heq (x : Space N) : ‖P x‖ = P x := Real.norm_of_nonneg (hb x).1
    simpa only [ENNReal.toReal_ofReal ht.le,heq] using hInt
  have hrow := capped_critical_rows hn ha han P (fun x => (abs_of_nonneg (hb x).1) ▸ (hb x).2) hLp
  refine ⟨hmass,hrow,?_⟩
  let k := kelvin s c R f
  have hk x : 0≤k x := mul_nonneg (Real.rpow_nonneg (div_nonneg hR.le dist_nonneg) _) (hf _).1.le
  have hkI : Integrable (fun x => (k x)^t) volume := by
    have H := (inversion_integrable hn c hR.ne' (fun x => (f x)^t)).mp hi
    apply H.congr (ae_of_all _ fun x => (kelvin_power hR c f (fun z => (hf z).1.le) hst x).symm)
  apply polar_outer_integrable ha han hθ f k P (fun z => (hf z).1.le) hk (fun z => (hb z).1)
  · intro x
    change (if R≤dist x c then max (f x) (k x) else min (f x) (k x)) ≤ _
    split_ifs
    · exact max_le (le_add_of_nonneg_right (hk x)) (le_add_of_nonneg_left (hf x).1.le)
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (hk x))
  · exact hPm
  · simpa only [he] using hi
  · simpa only [he] using hkI
  · exact hrow
  · exact ae_of_all _ fun x => ⟨hEq x,(hf x).1⟩
  · exact (volume.ae_ne c).mono fun x hx => critical_kelvin_equation hn han hR hsθ c f (fun z => (hf z).1) hEq hx
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.EqualMassOptimal
section
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale

theorem interaction_le_of_equal_cost {N α p r B D e : ℝ}
    (hn : 0<N) (ha : 0<α) (hp : 0<p) (hb : 0<B) (hd : 0<D)
    (hr : r=2*N*p/(N+α)) (he : (2*p*N/α)*e=B)
    (h : e ≤ Restoration.restoredEnergy N α p (B/r) D) : D≤B := by
  have hna := add_pos hn ha
  have hr0 : 0<r := hr ▸ div_pos (by positivity) hna
  have hratio : Restoration.restoringRatio N α p (B/r) D = B/D := by
    unfold Restoration.restoringRatio
    rw [hr]
    field_simp <;> ring
  have hc : α/(N+α)*(B/r)=e := by
    rw [←he,hr]
    field_simp <;> ring
  have hepos : 0<e := by
    rw [←hc]
    positivity
  rw [Restoration.restoredEnergy, hratio, hc] at h
  by_contra! hlt
  have hpow := Real.rpow_lt_one (div_nonneg hb.le hd.le) ((div_lt_one hd).mpr hlt) (div_pos hn ha)
  nlinarith [mul_pos hepos (sub_pos.mpr hpow)]

theorem equal_mass_trial_optimal {N : ℕ} {α p r e J : ℝ}
    (hn : 1≤N) (ha : 0<α) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r))
    (hqr : ∀ n, r<q n) {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (hcost : (2*p*N/α)*e=J) (v : Profile N) (h2 : MemLp v 2 (lebesgue N))
    (hv : ∀ᵐ x ∂lebesgue N, |v x|≤1) (hnz : NonzeroAE v) (hJ : 0<J)
    (hm : localLq r v=J) : interaction ⟨N,α,p,0⟩ v ≤ J := by
  by_cases hd : 0 < interaction ⟨N,α,p,0⟩ v
  · have h := trial_comparison hn ha hp hr2 hr hq hqr hg he v h2 hv hnz (hm ▸ hJ) hd
    rw [hm] at h
    exact interaction_le_of_equal_cost (by exact_mod_cast (show 0<N by omega)) ha hp hJ hd hr hcost h
  · exact (le_of_not_gt hd).trans hJ.le
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BoundedProfileOptimal
section
open TfcTf000 SmallSetInteraction MeasureTheory Filter Topology HardCap
namespace CriticalScale
theorem bounded_profile_optimal {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N)) (hb : ∀ x, |b x|≤1)
    (hI : Integrable (absPow r b) (lebesgue N)) (hJ : 0<localLq r b)
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (houter : Integrable (fun x => densityPotential N α (absPow p b) x * absPow p b x) (lebesgue N))
    (hcost : (2*p*N/α)*e=localLq r b) :
    interaction ⟨N,α,p,0⟩ b ≤ localLq r b := by
  let J := localLq r b
  let E := interaction ⟨N,α,p,0⟩ b
  by_cases hE : 0<E
  swap
  · exact (le_of_not_gt hE).trans hJ.le
  let B := fun n => localLq r (ballCut n b)
  let D := fun n => interaction ⟨N,α,p,0⟩ (ballCut n b)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr0 : 0<r := by linarith
  have hBB : Tendsto B atTop (𝓝 J) := cutoff_cost hm hr0 hI
  have hDD : Tendsto D atTop (𝓝 E) := cutoff_interaction ha han hp b hm hrow houter
  let T := Restoration.restoringRatio N α p (J/r) E
  have hT : 0<T := Restoration.restoringRatio_pos hn0 ha hp (div_pos hJ hr0) hE
  have hratio : Tendsto (fun n => Restoration.restoringRatio N α p (B n/r) (D n)) atTop (𝓝 T) :=
    ((hBB.div_const r).const_mul _).div (hDD.const_mul _) (mul_pos (add_pos hn0 ha) hE).ne'
  have ht := ((hBB.div_const r).const_mul (α/((N:ℝ)+α))).mul (hratio.rpow_const (p:=(N:ℝ)/α) (Or.inl hT.ne'))
  apply interaction_le_of_equal_cost hn0 ha hp hJ hE hr hcost
  apply ge_of_tendsto ht
  filter_upwards [hBB.eventually (lt_mem_nhds hJ),hDD.eventually (lt_mem_nhds hE)] with n hnB hnD
  have hcap x : |ballCut n b x|≤1 := by
    by_cases h : x∈Metric.ball (0:Space N) (n:ℝ)
    · simpa [ballCut,h] using hb x
    · simp [ballCut,h]
  have hnz : NonzeroAE (ballCut n b) := by
    intro hh
    have hz : absPow r (ballCut n b) =ᵐ[lebesgue N] 0 := hh.mono fun x hx => by
      change |ballCut n b x|^r=0
      change ballCut n b x=0 at hx
      simp [hx,hr0.ne']
    have hzero := integral_congr_ae hz
    change 0<∫ x, absPow r (ballCut n b) x ∂lebesgue N at hnB
    simpa [hzero] using hnB
  exact trial_comparison hn ha hp hr2 hr hq hqr hg he _ (cutoff_mem_two hm hb n) (ae_of_all _ hcap) hnz hnB hnD
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CriticalDensityOptimal
section
open TfcTf000 SmallSetInteraction MeasureTheory Filter Topology
namespace CriticalScale
theorem critical_density_optimal {N : ℕ} {α p r e : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr2 : 2<r) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Measurable f) (hb : ∀ x, 0≤f x ∧ f x≤1) :
    let t := 2*(N:ℝ)/((N:ℝ)+α)
    let J := ∫ x, (f x)^t
    Integrable (fun x => (f x)^t) volume → 0<J → (2*p*N/α)*e=J →
    (∀ x, Integrable (fun y => rieszKernel N α (x-y)*f y) volume) →
    Integrable (fun x => densityPotential N α f x * f x) volume →
    (∫ x, densityPotential N α f x*f x) ≤ J := by
  intro t J hi hJ hc hrow hout
  let b := fun x => (f x)^p⁻¹
  have hpos x : 0≤b x := Real.rpow_nonneg (hb x).1 _
  have hcap x : |b x|≤1 := by
    rw [abs_of_nonneg (hpos x)]
    exact Real.rpow_le_one (hb x).1 (hb x).2 (inv_pos.mpr hp).le
  have hpr : p⁻¹*r=t := by dsimp [t]; rw [hr]; field_simp <;> ring
  have hbp : absPow p b=f := by
    funext x
    change |b x|^p=f x
    rw [abs_of_nonneg (hpos x)]
    exact Real.rpow_inv_rpow (hb x).1 hp.ne'
  have hbr : absPow r b=fun x => (f x)^t := by
    funext x
    change |b x|^r=_
    rw [abs_of_nonneg (hpos x)]
    exact (Real.rpow_mul (hb x).1 _ _).symm.trans (congrArg (fun z : ℝ => (f x)^z) hpr)
  have hmass : localLq r b=J := congrArg (fun z : Profile N => ∫ x, z x) hbr
  have hrows (x) : Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N) := hbp ▸ hrow x
  have hh := bounded_profile_optimal hn ha han hp hr2 hr hq hqr hg he
    (b:=b) (hm.pow_const _).aestronglyMeasurable hcap (hbr ▸ hi) (hmass ▸ hJ)
    hrows (hbp ▸ hout) (hmass ▸ hc)
  rw [hmass] at hh
  change (∫ x, densityPotential N α (absPow p b) x*absPow p b x) ≤ J at hh
  rwa [hbp] at hh
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.GroundSphereOrder
section
open TfcTf000 SmallSetInteraction EuclideanGeometry MeasureTheory Filter Topology
namespace CriticalScale

theorem ground_sphere_order {N : ℕ} {α p r e : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr2 : 2<r) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n) {u : ℕ → Profile N}
    (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Measurable f) (hf : ∀ x, 0<f x ∧ f x≤1)
    (c : Space N) {R : ℝ} (hR : 0<R) :
    let s := (N:ℝ)+α
    let t := 2*(N:ℝ)/s
    let θ := ((N:ℝ)-α)/s
    let J := ∫ x, (f x)^t
    let E := {x : Space N | R < dist x c}
    Integrable (fun x => (f x)^t) volume → 0<J → (2*p*N/α)*e=J →
    (∀ x, densityPotential N α f x=(f x)^θ) →
    (∀ᵐ x ∂volume.restrict E, kelvin s c R f x ≤ f x) ∨
    (∀ᵐ x ∂volume.restrict E, f x ≤ kelvin s c R f x) := by
  intro s t θ J E hi hJ hc hEq
  let P := spherePolar s c R f
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := add_pos hn' ha
  have hpow : θ+1=t := by dsimp [θ,t,s]; field_simp; ring
  obtain ⟨hM,hrow,hout⟩ := polar_critical_admissible hn ha han hR c f hm hf hi hJ hEq
  have hM' : (∫ x, (P x)^t)=J := hM
  have hPi : Integrable (fun x => (P x)^t) volume := by
    by_contra h
    exact hJ.ne' (hM'.symm.trans (integral_undef h))
  have hle := critical_density_optimal hn ha han hp hr2 hr hq hqr hg he P (measurable_spherePolar s c R hm)
    (spherePolar_bounds hs.le hR c (fun x => ⟨(hf x).1.le,(hf x).2⟩)) hPi (hM' ▸ hJ) (hM' ▸ hc) hrow hout
  have pair (g : Profile N) (x) : (∫ y, rieszKernel N α (x-y)*g x*g y) = densityPotential N α g x*g x := by
    unfold densityPotential lebesgue
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by ring
  have orig (x) : densityPotential N α f x*f x=(f x)^t := by
    rw [hEq,←Real.rpow_add_one (hf x).1.ne',hpow]
  apply sphere_order_of_energy hn ha han hR c f
  · intro x
    have hh : Integrable (fun y => rieszKernel N α (x-y)*f y) volume := by
      by_contra h
      exact (Real.rpow_pos_of_pos (hf x).1 θ).ne' ((hEq x).symm.trans (integral_undef h))
    simpa only [mul_right_comm] using hh.mul_const (f x)
  · simpa only [pair,orig] using hi
  · intro x
    simpa only [mul_right_comm] using (hrow x).mul_const (P x)
  · simpa only [pair] using hout
  · change (∫ x, densityPotential N α P x * P x) ≤ (∫ x, (P x)^t) at hle
    rw [hM'] at hle
    simpa only [pair,orig] using hle
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CriticalDensityShape
section
open TfcTf000 SmallSetInteraction MeasureTheory Filter Topology
namespace CriticalScale
theorem critical_density_shape {N : ℕ} {α p r e : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr2 : 2<r) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n) {u : ℕ → Profile N}
    (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Continuous f) (hf : ∀ x, 0<f x ∧ f x≤1)
    (h0 : f 0=1) (heven : ∀ x, f (-x)=f x) :
    let s := (N:ℝ)+α
    let t := 2*(N:ℝ)/s
    let θ := ((N:ℝ)-α)/s
    let J := ∫ x, (f x)^t
    Integrable (fun x => (f x)^t) volume → 0<J → (2*p*N/α)*e=J →
    (∀ x, densityPotential N α f x=(f x)^θ) →
    ∃ R : ℝ, 0<R ∧ ∀ x, f x=(1+‖x‖^2/R^2)^(-s/2) := by
  intro s t θ J hi hJ hc hEq
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := add_pos hn' ha
  have ht : 0<t := div_pos (mul_pos two_pos hn') hs
  have hst : s*t=2*(N:ℝ) := by dsimp [t]; field_simp
  obtain ⟨R,hR,hbal⟩ := conformal_balance hn hi hJ (fun x => congrArg (fun v : ℝ => v^t) (heven x))
  refine ⟨R,hR,normalized_shape_of_inversions h0 hR (fun c hcn => ?_)⟩
  let S := orthogonalRadius R c
  have hS : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have H := ground_sphere_order hn ha han hp hr2 hr hq hqr hg he f hm.measurable hf c hS hi hJ hc hEq
  exact balanced_pointwise hn hR ht hst c hcn f hm (fun x => (hf x).1.le) (hbal c).1 (hbal c).2 H
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.DoubleStrong
section
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem double_strong {N : ℕ} {r p t : ℝ} (hr : 1≤r) (ht : 1≤t) (hp : 0<p) (hpt : p*t=r)
    {w : ℕ → Profile N} {b : Profile N}
    (hm : ∀ n, AEStronglyMeasurable (w n) (lebesgue N)) (hb : AEStronglyMeasurable b (lebesgue N))
    (hi : ∀ n, Integrable (absPow r (w n)) (lebesgue N)) (hbi : Integrable (absPow r b) (lebesgue N))
    (hnn : ∀ n x, 0≤w n x) (hn : ∀ x, 0≤b x)
    (hpoint : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x)))
    (hM : Tendsto (fun n => localLq r (w n)) atTop (𝓝 (localLq r b))) :
    Tendsto (fun n => eLpNorm (fun x => w n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => (w n x)^p-(b x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) := by
  have mem {s : ℝ} (hs : 0<s) {f : Profile N} (hm' : AEStronglyMeasurable f (lebesgue N)) (hI : Integrable (absPow s f) (lebesgue N)) :
      MemLp f (ENNReal.ofReal s) (lebesgue N) := by
    apply (integrable_norm_rpow_iff hm' (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top).mp
    change Integrable (fun x => |f x|^s) (lebesgue N) at hI
    simpa only [absPow,Real.norm_eq_abs,ENNReal.toReal_ofReal hs.le] using hI
  have eqn (f : Profile N) (h : ∀ x, 0≤f x) : absPow t (fun x => f x^p)=absPow r f := by
    funext x
    change |f x^p|^t=|f x|^r
    rw [abs_of_nonneg (Real.rpow_nonneg (h x) _),abs_of_nonneg (h x),←Real.rpow_mul (h x),hpt]
  refine ⟨strong_of_power_moments hr (fun n => mem (zero_lt_one.trans_le hr) (hm n) (hi n))
    (mem (zero_lt_one.trans_le hr) hb hbi) hnn hn hpoint hM,?_⟩
  apply strong_of_power_moments ht
  · intro n
    apply mem (zero_lt_one.trans_le ht) ((hm n).aemeasurable.pow_const _).aestronglyMeasurable
    rw [eqn _ (hnn n)]; exact hi n
  · apply mem (zero_lt_one.trans_le ht) (hb.aemeasurable.pow_const _).aestronglyMeasurable
    rw [eqn _ hn]; exact hbi
  · exact fun n x => Real.rpow_nonneg (hnn n x) _
  · exact fun x => Real.rpow_nonneg (hn x) _
  · exact fun x => (hpoint x).rpow_const (Or.inr hp.le)
  · simpa only [localLq,eqn _ hn,eqn _ (hnn _)] using hM
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.SubsequenceCost
section
open TfcTf000 HardCap MeasureTheory Filter Topology Set
namespace CriticalScale
theorem subsequence_cost {N : ℕ} {α p : ℝ} {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hp : 1<p) (hq : ∀ n, 2≤q n) (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n)) :
    ∃ (e : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun n => energy ⟨N,α,p,q (ψ n)⟩ (u (ψ n))) atTop (𝓝 e) := by
  let E := fun n => energy ⟨N,α,p,q n⟩ (u n)
  have hmem (n : ℕ) : E n∈Icc 0 (trialBound N α p) := by
    have H := ground_mass_cost (hg n) hp (hq n)
    have HA := (hg n).isAdmissible
    have hfac : 0<2*p*N/α := div_pos (mul_pos (mul_pos two_pos HA.p_pos) HA.N_pos_real) HA.alpha_pos
    have hpos : 0 ≤ massL2 (u n)+localLq (q n) (u n) := by
      exact add_nonneg (integral_nonneg fun y => sq_nonneg _) (localLq_nonneg _ _)
    exact ⟨nonneg_of_mul_nonneg_right (H ▸ hpos) hfac,trial_energy_bound (hg n) (hq n)⟩
  obtain ⟨e,_,ψ,hψ,he⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨e,ψ,hψ,he⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FixedShapeCompact
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem fixed_shape_compact {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α);
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop ∧
        (∀ x, 0<W x) ∧
        Integrable (fun y => (W y)^(2*N/((N:ℝ)-α))) (lebesgue N) ∧
        (∀ x, W x=densityPotential N α (fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α))) x) ∧
        let r := 2*N*p/((N:ℝ)+α)
        let t := 2*N/((N:ℝ)+α)
        let b := fun x => (W x)^((r-p)⁻¹)
        let w := fun n x => v (φ n) (l (φ n) • x)/M (φ n)
        Tendsto (fun n => eLpNorm (fun x => w n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => (w n x)^p-(b x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) ∧
        Tendsto (fun n => (q (φ n)-r)*Real.log (M (φ n))) atTop (𝓝 0) ∧
        ∃ A : ℝ, 0<A ∧ ∀ x, W x=(1+‖x‖^2/A^2)^(-((N:ℝ)-α)/2) := by
  intro M l
  obtain ⟨hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw,hposW,hIW,hEq,hceil⟩ := fixed_energy_ceiling hn ha han hp hq hqr hg z v R hwit
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  let r := 2*N*p/((N:ℝ)+α)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hs := add_pos hn0 ha
  have hpr : p<r := by dsimp [r]; rw [lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  have hgs j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith [(div_lt_one hn0).mpr haN]) (hqr j) (hg j)
  have hvgs j : IsGroundState (a j) (v j) := by
    apply (isGroundState_congr_ae (params:=a j) (u:=v j) (v:=TfcTf000.translate (-(z j)) (u j)) ?_).2 ((isGroundState_translate_iff (a j) (-(z j)) (u j)).2 (hgs j))
    change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
    simpa only [sub_neg_eq_add] using (hv j).1

  obtain ⟨e,ψ,hψ,he⟩ := subsequence_cost (by linarith : 1<p) (fun n => ((hp.trans hpr).trans (hqr (φ n))).le) (fun n => hgs (φ n))
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hcost := hceil σ e hσ he
  have reindex {F : ℕ → Profile N} {f : Profile N} (h : TendstoLocallyUniformly F f atTop) :
      TendstoLocallyUniformly (fun n => F (ψ n)) f atTop := by
    intro U hU x
    obtain ⟨S,hS,h₁⟩ := h U hU x
    exact ⟨S,hS,hψ.tendsto_atTop.eventually h₁⟩
  refine ⟨hv,hMt,hlt,hμ,hRad,W,σ,hσ,h0,reindex hV,reindex hw,hposW,hIW,hEq,?_⟩
  let w := fun n x => v (σ n) (l (σ n) • x)/M (σ n)
  let b := fun x => (W x)^((r-p)⁻¹)
  have hM j : 0<M j := (peak_ae_bound (hgs j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  have hm j {x y : Space N} (h : ‖x‖≤‖y‖) : v j y≤v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he y,he x]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have hcap j x : v j x≤M j := (hm j (x:=0) (by simp)).trans (hv j).2.2.1.le
  have hnn j x : 0≤v j x := by
    obtain ⟨_,_,_,_,hi,ho⟩ := hv j
    by_cases h : ‖x‖<R j
    · exact (hi x h).le
    · rw [ho x (le_of_not_gt h)]
  have H n : Integrable (absPow p (w n)) (lebesgue N) :=
    (density_inputs (hvgs (σ n)) (hv (σ n)).2.2.2.1 (hv (σ n)).2.2.2.2.2 (hl (σ n)) (ae_of_all _ (hcap _)) (hM (σ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    (reindex hw).tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hσ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (σ n)) hp (hvgs (σ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩

  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := (limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl).1
  have hbpos x : 0<b x := Real.rpow_pos_of_pos (hposW x) _
  have Jpos : 0<localLq r b := by
    letI : (ae (lebesgue N)).NeBot := by unfold lebesgue; infer_instance
    have hpp x : 0<absPow r b x := Real.rpow_pos_of_pos (abs_pos.mpr (hbpos x).ne') _
    refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
    intro hh
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpp x).le) hbi).mp hh.symm).exists
    exact (hpp x).ne' hx
  have hm' n : AEStronglyMeasurable (w n) (lebesgue N) :=
    ((hvgs (σ n)).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl (σ n)).ne')).aemeasurable.div_const _ |>.aestronglyMeasurable
  have hi n : Integrable (absPow r (w n)) (lebesgue N) := by
    apply (H n).mono' ((hm' n).aemeasurable.abs.pow_const r).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖|w n x|^r‖≤|w n x|^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hbw n x).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hbw n x).1 (hbw n x).2 (by linarith) hpr.le
  have henergy j : energy (a j) (u j)=energy (a j) (v j) := by
    have htr : v j =ᵐ[lebesgue N] TfcTf000.translate (-(z j)) (u j) := by
      change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
      simpa only [sub_neg_eq_add] using (hv j).1
    exact ((energy_congr_ae (params:=a j) htr).trans (energy_translate _ _ _)).symm
  have hve : Tendsto (fun n => energy (a (σ n)) (v (σ n))) atTop (𝓝 e) :=
    he.congr' (Eventually.of_forall fun n => henergy (σ n))
  obtain ⟨hequal,hmom,hlog⟩ := scaled_energy_no_loss hn0 ha (by linarith : 1<p) (r:=r) rfl (hp.trans hpr)
    (fun n => hqr (σ n)) (fun n => hM (σ n)) (hMt.comp hσ.tendsto_atTop) (fun n => hvgs (σ n)) Jpos hbi hve hcost hi hwl
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  have ht : 1≤t := by dsimp [t]; rw [le_div_iff₀ hs]; linarith
  have hpt : p*t=r := by dsimp [t,r]; ring
  obtain ⟨h₁,h₂⟩ := double_strong (by linarith : 1≤r) ht (by linarith : 0<p) hpt hm' hbc.aestronglyMeasurable hi hbi
    (fun n x => (hbw n x).1) (fun x => (hbpos x).le) hwl hmom
  refine ⟨h₁,h₂,hlog,?_⟩
  let f := fun x => (b x)^p
  let θ := ((N:ℝ)-α)/((N:ℝ)+α)
  have he' : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp <;> ring
  have hex : (r-p)⁻¹*p=((N:ℝ)+α)/((N:ℝ)-α) := by
    rw [he']; field_simp [sub_ne_zero.mpr haN.ne',show p≠0 by linarith] <;> ring
  have hfW : f=fun x => (W x)^(((N:ℝ)+α)/((N:ℝ)-α)) := by
    funext x; dsimp [f,b]; rw [←Real.rpow_mul (hposW x).le,hex]
  have hfθ (x) : (f x)^θ=W x := by
    rw [hfW]; dsimp only [θ]
    rw [←Real.rpow_mul (hposW x).le,show (((N:ℝ)+α)/((N:ℝ)-α))*(((N:ℝ)-α)/((N:ℝ)+α))=1 by field_simp,Real.rpow_one]
  have hfEq (x) : densityPotential N α f x=(f x)^θ := by
    rw [hfθ,hfW]; exact (hEq x).symm
  have hbc1 (x) : b x≤1 := le_of_tendsto (hwl x) (Eventually.of_forall fun n => (hbw n x).2)
  have hfn (x) : 0<f x ∧ f x≤1 := ⟨Real.rpow_pos_of_pos (hbpos x) _,Real.rpow_le_one (hbpos x).le (hbc1 x) (by linarith)⟩
  have hbev (x) : b (-x)=b x := by
    apply tendsto_nhds_unique (hwl (-x))
    apply (hwl x).congr'
    apply Eventually.of_forall
    intro n
    obtain ⟨g,_,hgf⟩ := (hv (σ n)).2.1
    dsimp [w]
    rw [hgf,hgf,smul_neg,norm_neg]
  have hmass : (fun x => (f x)^t)=absPow r b := by
    funext x; change ((b x)^p)^t=|b x|^r
    rw [abs_of_nonneg (hbpos x).le,←Real.rpow_mul (hbpos x).le,hpt]
  have hfc : Continuous f := hbc.rpow_const fun x => Or.inl (hbpos x).ne'
  have hf0 : f 0=1 := by simp [f,b,h0]
  obtain ⟨A,hA,hshape⟩ := critical_density_shape hn ha haN (by linarith : 0<p) (hp.trans hpr)
    (r:=r) rfl (hq.comp hσ.tendsto_atTop) (fun n => hqr (σ n)) (fun n => hvgs (σ n)) hve
    f hfc hfn hf0 (fun x => congrArg (fun v : ℝ => v^p) (hbev x)) (hmass ▸ hbi)
    (show 0<∫ x, (f x)^t from hmass ▸ Jpos) (show (2*p*N/α)*e=∫ x, (f x)^t from hmass ▸ hequal) hfEq
  refine ⟨A,hA,fun x => ?_⟩
  rw [←hfθ,hshape,←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/A^2)]
  congr 1
  dsimp [θ]; field_simp <;> ring
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.RealBetaPrime
section
open MeasureTheory Set Real
namespace CriticalScale
theorem beta_unit {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x in Ioo (0:ℝ) 1, x^(a-1)*(1-x)^(b-1)) = ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num),← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex,← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx,hx'⟩ => ?_
    norm_cast
    rw [←Complex.ofReal_cpow,←Complex.ofReal_cpow,RCLike.re_to_complex,Complex.re_mul_ofReal,Complex.ofReal_re]
    all_goals linarith
  · convert Complex.betaIntegral_convergent (u:=a) (v:=b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),IntegrableOn]

theorem beta_prime {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x in Ioi (0:ℝ), x^(a-1)*(1+x)^(-(a+b))) = ProbabilityTheory.beta a b := by
  let F := fun x : ℝ => x/(1+x)
  let D := fun x : ℝ => 1/(1+x)^2
  have hder (x : ℝ) (hx : 0<x) : HasDerivAt F (D x) x := by
    have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)) (by simp; linarith)
    change HasDerivAt F ((1*(1+x)-x*(0+1))/(1+x)^2) x at h
    convert h using 1 <;> dsimp [D] <;> ring
  have him : F '' Ioi (0:ℝ)=Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : 0<x := hx
      exact ⟨div_pos hx' (by linarith), (div_lt_one (by linarith : 0<1+x)).2 (by linarith)⟩
    · rintro ⟨hy,hy'⟩
      have h : 0<1-y := by linarith
      refine ⟨y/(1-y),div_pos hy h,?_⟩
      dsimp [F]; field_simp; ring
  have hinj : InjOn F (Ioi 0) := by
    intro x hx y hy he
    have hx' : 0<x := hx
    have hy' : 0<y := hy
    change x/(1+x)=y/(1+y) at he
    have H := (div_eq_div_iff (by linarith : 1+x≠0) (by linarith : 1+y≠0)).mp he
    linarith
  have H := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a:=(0:ℝ)))
    (fun x hx => (hder x hx).hasDerivWithinAt) hinj (fun u : ℝ => u^(a-1)*(1-u)^(b-1))
  rw [him,beta_unit ha hb] at H
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0<x := hx
  have hp : 0<1+x := by linarith
  have h1 : 1-F x=1/(1+x) := by dsimp [F]; field_simp; ring
  change x^(a-1)*(1+x)^(-(a+b))=|D x| • ((F x)^(a-1)*(1-F x)^(b-1))
  rw [smul_eq_mul,abs_of_pos (show 0<D x from div_pos one_pos (sq_pos_of_pos hp)),h1]
  dsimp only [F,D]
  rw [Real.div_rpow hx'.le hp.le,Real.div_rpow zero_le_one hp.le,Real.one_rpow]
  have he : (1+x)^(a-1)*(1+x)^(b-1)*(1+x)^2=(1+x)^(a+b) := by
    rw [←Real.rpow_two,←Real.rpow_add hp,←Real.rpow_add hp]
    congr 1; ring
  rw [Real.rpow_neg hp.le,←he]
  field_simp
  <;> ring
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BubbleRadial
section
open MeasureTheory Set Real
namespace CriticalScale
theorem radial_beta_unit {α n : ℝ} (ha : 0<α) (hn : 0<n) :
    (∫ x in Ioi (0:ℝ), x^(α-1)*(1+x^2)^(-((n+α)/2))) =
    ProbabilityTheory.beta (α/2) (n/2)/2 := by
  let g := fun y : ℝ => y^(α/2-1)*(1+y)^(-(α/2+n/2))
  have hb : (∫ y in Ioi 0, g y)=ProbabilityTheory.beta (α/2) (n/2) := beta_prime (by linarith) (by linarith)
  have H := integral_comp_rpow_Ioi_of_pos (g:=g) (show (0:ℝ)<2 by norm_num)
  rw [←hb,←H,eq_div_iff (by norm_num : (2:ℝ)≠0),←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change x^(α-1)*(1+x^2)^(-((n+α)/2))*2 = (2*x^((2:ℝ)-1))*( (x^(2:ℝ))^(α/2-1)*(1+x^(2:ℝ))^(-(α/2+n/2)))
  rw [←Real.rpow_mul (le_of_lt hx),Real.rpow_two,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,
    show -(α/2+n/2) = -((n+α)/2) by ring]
  have he : x*x^(2*(α/2-1))=x^(α-1) := by
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx]; congr 1; ring
  linear_combination -2*(1+x^2)^(-((n+α)/2))*he

theorem radial_beta {α n A : ℝ} (ha : 0<α) (hn : 0<n) (hA : 0<A) :
    (∫ x in Ioi (0:ℝ), x^(α-1)*(1+x^2/A^2)^(-((n+α)/2))) =
    A^α * (ProbabilityTheory.beta (α/2) (n/2)/2) := by
  let g := fun x : ℝ => x^(α-1)*(1+x^2/A^2)^(-((n+α)/2))
  have H := integral_comp_mul_left_Ioi' g 0 hA
  rw [mul_zero,smul_eq_mul] at H
  rw [←H,←radial_beta_unit ha hn]
  have he : (∫ x in Ioi 0, g (A*x)) = A^(α-1)*(∫ x in Ioi (0:ℝ), x^(α-1)*(1+x^2)^(-((n+α)/2))) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [g]
    rw [Real.mul_rpow hA.le (le_of_lt hx),mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 hA.ne')]
    ring
  have hAexp : A*A^(α-1)=A^α := by rw [mul_comm,←Real.rpow_add_one hA.ne']; ring_nf
  rw [he,←mul_assoc,hAexp]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.UnitBallVolume
section
open TfcTf000 MeasureTheory Real
namespace CriticalScale
theorem unit_volume_real {N : ℕ} (hn : 1≤N) :
    volume.real (Metric.ball (0 : Space N) 1) =
    Real.pi^((N:ℝ)/2)/Real.Gamma ((N:ℝ)/2+1) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : (Real.sqrt Real.pi)^N=Real.pi^((N:ℝ)/2) := by
    rw [←Real.rpow_natCast,Real.sqrt_eq_rpow,←Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  unfold Measure.real
  rw [EuclideanSpace.volume_ball (Fin N),Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul,hp,
    ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le)]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BubbleOrigin
section
open TfcTf000 SmallSetInteraction MeasureTheory Set Real
namespace CriticalScale
theorem bubble_origin {N : ℕ} (hn : 1≤N) {α A : ℝ} (ha : 0<α) (han : α<N) (hA : 0<A) :
    densityPotential N α (fun x => (1+‖x‖^2/A^2)^(-((N:ℝ)+α)/2)) 0 =
    A^α*(Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2))) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let g := fun x : ℝ => x^(α-(N:ℝ))*(1+x^2/A^2)^(-((N:ℝ)+α)/2)
  have hdim : Module.finrank ℝ (Space N)=N := by simp [Space]
  have hnat : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by exact_mod_cast Nat.cast_sub hn (R:=ℝ)
  have hvol := integral_fun_norm_addHaar (volume : Measure (Space N)) g
  rw [hdim,nsmul_eq_mul,smul_eq_mul,unit_volume_real hn] at hvol
  have hrad : (∫ x in Ioi (0:ℝ), x^(N-1) • g x) =
      A^α*(ProbabilityTheory.beta (α/2) ((N:ℝ)/2)/2) := by
    rw [←radial_beta ha hn' hA]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change x^(N-1)* (x^(α-(N:ℝ))*(1+x^2/A^2)^(-((N:ℝ)+α)/2)) = _
    rw [←mul_assoc,←Real.rpow_natCast x (N-1),hnat,←Real.rpow_add hx]
    congr 2 <;> ring
  rw [hrad] at hvol
  have hrewrite : densityPotential N α (fun x => (1+‖x‖^2/A^2)^(-((N:ℝ)+α)/2)) 0 =
      rieszConstant N α * ∫ x : Space N, g ‖x‖ := by
    unfold densityPotential lebesgue
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [rieszKernel_eq_norm_rpow han,zero_sub,norm_neg,g,mul_assoc]
  rw [hrewrite,hvol,rieszConstant,ProbabilityTheory.beta,Real.Gamma_add_one (by positivity : 0<(N:ℝ)/2).ne',
    show α/2+(N:ℝ)/2=((N:ℝ)+α)/2 by ring]
  have hπ := (Real.rpow_pos_of_pos Real.pi_pos ((N:ℝ)/2)).ne'
  have h2 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) α).ne'
  have hG := (Real.Gamma_pos_of_pos (by positivity : 0<(N:ℝ)/2)).ne'
  have hGa := (Real.Gamma_pos_of_pos (by positivity : 0<α/2)).ne'
  field_simp
  <;> ring
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BubbleScale
section
open TfcTf000 SmallSetInteraction Real
namespace CriticalScale
noncomputable def bubbleScale (N : ℕ) (α : ℝ) :=
  (Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2)))^(-1/α)

theorem bubble_scale_unique {N : ℕ} (hn : 1≤N) {α A : ℝ} (ha : 0<α) (han : α<N)
    (hA : 0<A) (W : Profile N) (h0 : W 0=1)
    (hEq : W 0 = densityPotential N α (fun x => (W x)^(((N:ℝ)+α)/((N:ℝ)-α))) 0)
    (hshape : ∀ x, W x=(1+‖x‖^2/A^2)^(-((N:ℝ)-α)/2)) :
    A=bubbleScale N α := by
  let C := Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2))
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hc : 0<C := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith)))
  have he : (-((N:ℝ)-α)/2)*(((N:ℝ)+α)/((N:ℝ)-α)) = -((N:ℝ)+α)/2 := by
    field_simp [sub_ne_zero.mpr han.ne']
  have hf : (fun x => (W x)^(((N:ℝ)+α)/((N:ℝ)-α))) =
      fun x => (1+‖x‖^2/A^2)^(-((N:ℝ)+α)/2) := by
    funext x; rw [hshape,←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/A^2),he]
  rw [h0,hf,bubble_origin hn ha han hA] at hEq
  change 1=A^α*C at hEq
  have hpow : A^α=C⁻¹ := (eq_inv_of_mul_eq_one_left hEq.symm)
  change A=C^(-1/α)
  rw [show -1/α=-(α⁻¹) by ring,Real.rpow_neg hc.le,←Real.inv_rpow hc.le,←hpow,
    Real.rpow_rpow_inv hA.le ha.ne']
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FixedExplicitSubseq
section
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set
open scoped Topology
namespace CriticalScale
noncomputable def bubbleW (N : ℕ) (α p : ℝ) (x : Space N) :=
  (1+‖x‖^2/(bubbleScale N α)^2)^(-((N:ℝ)+α)/(2*p))
noncomputable def bubbleV (N : ℕ) (α : ℝ) (x : Space N) :=
  (1+‖x‖^2/(bubbleScale N α)^2)^(-((N:ℝ)-α)/2)

theorem fixed_explicit_subsequence {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α)
    let w := fun j x => v j (l j • x)/M j
    let r := 2*N*p/((N:ℝ)+α)
    let t := 2*N/((N:ℝ)+α)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => w (φ n)) (bubbleW N α p) atTop ∧
      TendstoLocallyUniformly (fun n => densityPotential N α (absPow p (w (φ n)))) (bubbleV N α) atTop ∧
      Tendsto (fun n => eLpNorm (fun x => (w (φ n) x)^p-(bubbleW N α p x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => w (φ n) x-bubbleW N α p x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) := by
  intro M l w r t
  obtain ⟨_,_,_,_,_,W,φ,hφ,h0,hV,hw,_,_,hEq,h₁,h₂,_,A,hA,hshape⟩ := fixed_shape_compact hn ha han hp hq hqr hg z v R hwit
  have hαN := han.trans_le (min_le_right _ _)
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hN ha
  have ha' := bubble_scale_unique hn ha hαN hA W h0 (hEq 0) hshape
  have hW : (W : Profile N) = bubbleV N α := by
    funext x; unfold bubbleV; rw [←ha']; exact hshape x
  have hex : (-((N:ℝ)-α)/2)*(r-p)⁻¹ = -((N:ℝ)+α)/(2*p) := by
    have hr : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp <;> ring
    rw [hr]; field_simp [sub_ne_zero.mpr hαN.ne',show p≠0 by linarith] <;> ring
  have hb : (fun x => (W x)^((r-p)⁻¹))=bubbleW N α p := by
    funext x
    rw [show W x=bubbleV N α x from congrFun hW x]
    unfold bubbleV bubbleW
    rw [←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/(bubbleScale N α)^2),hex]
  refine ⟨φ,hφ,?_,?_,?_,?_⟩
  · rw [←hb]; exact hw
  · rw [←hW]; exact hV
  · rw [←hb]; exact h₂
  · rw [←hb]; exact h₁
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ScaledNoLoss
section
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale
set_option maxHeartbeats 1000000 in
theorem scaled_no_loss {N : ℕ} {α p r : ℝ} (hn : 0<(N:ℝ)) (ha : 0<α) (hp : 1<p)
    (hr : r=2*N*p/((N:ℝ)+α)) (hr2 : 2<r)
    {q M : ℕ → ℝ} (hqr : ∀ n, r<q n) (hM : ∀ n, 0<M n) (hMt : Tendsto M atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (v n)) {b : Profile N}
    (hJ : 0<localLq r b) (hb : Integrable (absPow r b) (lebesgue N))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (v n)) atTop (𝓝 e))
    (hceil : e≤α/(2*N*p)*localLq r b) :
    let w := fun n x => v n ((M n)^((q n-2*p)/α) • x)/M n
    (∀ n, Integrable (absPow r (w n)) (lebesgue N)) →
    (∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) →
    Tendsto (fun n => localLq r (w n)) atTop (𝓝 (localLq r b)) ∧
    Tendsto (fun n => (q n-r)*Real.log (M n)) atTop (𝓝 0) := by
  intro w hi hl
  let S := fun n => massL2 (v n)+localLq (q n) (v n)
  let c := 2*p*N/α
  have hc : 0<c := div_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans hp)) hn) ha
  have hcost (n : ℕ) : S n = c*energy ⟨N,α,p,q n⟩ (v n) := ground_mass_cost (a:=⟨N,α,p,q n⟩) (v:=v n) (hg n) hp (hr2.trans (hqr n)).le
  have hS : Tendsto S atTop (𝓝 (c*e)) := by
    have eqS : S=fun n => c*energy ⟨N,α,p,q n⟩ (v n) := funext hcost
    rw [eqS]
    exact he.const_mul c
  have htop : c*e≤localLq r b := by
    have hinv : c*(α/(2*N*p))=1 := by change (2*p*(N:ℝ)/α)*(α/(2*(N:ℝ)*p))=1; field_simp [ha.ne',hn.ne',(zero_lt_one.trans hp).ne'] <;> ring
    calc
      _ ≤ c*(α/(2*N*p)*localLq r b) := mul_le_mul_of_nonneg_left hceil hc.le
      _ = _ := by rw [←mul_assoc,hinv,one_mul]
  obtain ⟨L,hL,hLt⟩ := moment_floor (zero_lt_two.trans hr2) hi hb hl
  have H := no_loss (a:=(N:ℝ)/α) (m:=fun n => localLq r (w n)) (U:=fun n => localLq r (v n))
    (div_pos hn ha) hJ htop hMt (fun n => (sub_pos.mpr (hqr n)).le) (Eventually.of_forall hL) hLt
    (fun n => ⟨localLq_nonneg _ _,intermediate_moment hr2 (hqr n) (hg n)⟩) hS
    (fun n => critical_moment_identity (q:=q n) ha hn hr (hM n) (v n))
  exact H.2
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FrozenStrongCompact
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem frozen_strong_compact {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α)
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ),
      (∀ j, (v j =ᵐ[lebesgue N] fun x => u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v j x=f ‖x‖) ∧ v j 0=M j ∧
      0<R j ∧ (∀ x, ‖x‖<R j → 0<v j x) ∧ (∀ x, R j≤‖x‖ → v j x=0)) ∧
      Tendsto M atTop atTop ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop ∧
      ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ W 0=1 ∧
        TendstoLocallyUniformly (fun n => densityPotential N α
          (absPow p (fun x => v (φ n) (l (φ n) • x)/M (φ n)))) W atTop ∧
        TendstoLocallyUniformly (fun n x => v (φ n) (l (φ n) • x)/M (φ n))
          (fun x => (W x)^((2*N*p/((N:ℝ)+α)-p)⁻¹)) atTop ∧
        (∀ x, 0<W x) ∧
        Integrable (fun y => (W y)^(2*N/((N:ℝ)-α))) (lebesgue N) ∧
        (∀ x, W x=densityPotential N α (fun y => (W y)^(((N:ℝ)+α)/((N:ℝ)-α))) x) ∧
        let r := 2*N*p/((N:ℝ)+α)
        let t := 2*N/((N:ℝ)+α)
        let b := fun x => (W x)^((r-p)⁻¹)
        let w := fun n x => v (φ n) (l (φ n) • x)/M (φ n)
        Tendsto (fun n => eLpNorm (fun x => w n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => (w n x)^p-(b x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) ∧
        Tendsto (fun n => (q (φ n)-r)*Real.log (M (φ n))) atTop (𝓝 0) := by
  intro M l
  obtain ⟨z,v,R,hv,hMt,hlt,hμ,hRad,W,φ,hφ,h0,hV,hw,hposW,hIW,hEq,hceil⟩ := frozen_energy_ceiling hn ha han hp hq hqr hg
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  let r := 2*N*p/((N:ℝ)+α)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hs := add_pos hn0 ha
  have hpr : p<r := by dsimp [r]; rw [lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  have hgs j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith [(div_lt_one hn0).mpr haN]) (hqr j) (hg j)
  have hvgs j : IsGroundState (a j) (v j) := by
    apply (isGroundState_congr_ae (params:=a j) (u:=v j) (v:=TfcTf000.translate (-(z j)) (u j)) ?_).2 ((isGroundState_translate_iff (a j) (-(z j)) (u j)).2 (hgs j))
    change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
    simpa only [sub_neg_eq_add] using (hv j).1

  obtain ⟨e,ψ,hψ,he⟩ := subsequence_cost (by linarith : 1<p) (fun n => ((hp.trans hpr).trans (hqr (φ n))).le) (fun n => hgs (φ n))
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hcost := hceil σ e hσ he
  have reindex {F : ℕ → Profile N} {f : Profile N} (h : TendstoLocallyUniformly F f atTop) :
      TendstoLocallyUniformly (fun n => F (ψ n)) f atTop := by
    intro U hU x
    obtain ⟨S,hS,h₁⟩ := h U hU x
    exact ⟨S,hS,hψ.tendsto_atTop.eventually h₁⟩
  refine ⟨z,v,R,hv,hMt,hlt,hμ,hRad,W,σ,hσ,h0,reindex hV,reindex hw,hposW,hIW,hEq,?_⟩
  let w := fun n x => v (σ n) (l (σ n) • x)/M (σ n)
  let b := fun x => (W x)^((r-p)⁻¹)
  have hM j : 0<M j := (peak_ae_bound (hgs j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  have hm j {x y : Space N} (h : ‖x‖≤‖y‖) : v j y≤v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he y,he x]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have hcap j x : v j x≤M j := (hm j (x:=0) (by simp)).trans (hv j).2.2.1.le
  have hnn j x : 0≤v j x := by
    obtain ⟨_,_,_,_,hi,ho⟩ := hv j
    by_cases h : ‖x‖<R j
    · exact (hi x h).le
    · rw [ho x (le_of_not_gt h)]
  have H n : Integrable (absPow p (w n)) (lebesgue N) :=
    (density_inputs (hvgs (σ n)) (hv (σ n)).2.2.2.1 (hv (σ n)).2.2.2.2.2 (hl (σ n)) (ae_of_all _ (hcap _)) (hM (σ n))).1
  have hwl x : Tendsto (fun n => w n x) atTop (𝓝 (b x)) :=
    (reindex hw).tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hB : ∀ᶠ n in atTop, localLq r (w n) ≤ momentBound N α p := by
    filter_upwards [(hMt.comp hσ.tendsto_atTop).eventually_ge_atTop 1] with n h
    exact critical_moment_bound hn ha rfl (hp.trans hpr) (hqr (σ n)) hp (hvgs (σ n)) h
  have hbw n y : 0≤w n y ∧ w n y≤1 :=
    ⟨div_nonneg (hnn _ _) (hM _).le,(div_le_one (hM _)).2 (hcap _ _)⟩

  have hbc : Continuous b := W.continuous.rpow_const fun _ => Or.inr (inv_nonneg.mpr (sub_pos.mpr hpr).le)
  have hbi := (limit_moment (by linarith : 0<p) hpr.le hbc hbw H hB hwl).1
  have hbpos x : 0<b x := Real.rpow_pos_of_pos (hposW x) _
  have Jpos : 0<localLq r b := by
    letI : (ae (lebesgue N)).NeBot := by unfold lebesgue; infer_instance
    have hpp x : 0<absPow r b x := Real.rpow_pos_of_pos (abs_pos.mpr (hbpos x).ne') _
    refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
    intro hh
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpp x).le) hbi).mp hh.symm).exists
    exact (hpp x).ne' hx
  have hm' n : AEStronglyMeasurable (w n) (lebesgue N) :=
    ((hvgs (σ n)).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl (σ n)).ne')).aemeasurable.div_const _ |>.aestronglyMeasurable
  have hi n : Integrable (absPow r (w n)) (lebesgue N) := by
    apply (H n).mono' ((hm' n).aemeasurable.abs.pow_const r).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖|w n x|^r‖≤|w n x|^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hbw n x).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hbw n x).1 (hbw n x).2 (by linarith) hpr.le
  have henergy j : energy (a j) (u j)=energy (a j) (v j) := by
    have htr : v j =ᵐ[lebesgue N] TfcTf000.translate (-(z j)) (u j) := by
      change v j =ᵐ[lebesgue N] fun x => u j (x - -(z j))
      simpa only [sub_neg_eq_add] using (hv j).1
    exact ((energy_congr_ae (params:=a j) htr).trans (energy_translate _ _ _)).symm
  have hve : Tendsto (fun n => energy (a (σ n)) (v (σ n))) atTop (𝓝 e) :=
    he.congr' (Eventually.of_forall fun n => henergy (σ n))
  obtain ⟨hmom,hlog⟩ := scaled_no_loss hn0 ha (by linarith : 1<p) (r:=r) rfl (hp.trans hpr)
    (fun n => hqr (σ n)) (fun n => hM (σ n)) (hMt.comp hσ.tendsto_atTop) (fun n => hvgs (σ n)) Jpos hbi hve hcost hi hwl
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  have ht : 1≤t := by dsimp [t]; rw [le_div_iff₀ hs]; linarith
  have hpt : p*t=r := by dsimp [t,r]; ring
  obtain ⟨h₁,h₂⟩ := double_strong (by linarith : 1≤r) ht (by linarith : 0<p) hpt hm' hbc.aestronglyMeasurable hi hbi
    (fun n x => (hbw n x).1) (fun x => (hbpos x).le) hwl hmom
  exact ⟨h₁,h₂,hlog⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FrozenLogLimit
section
open TfcTf000 MeasureTheory Filter Topology HardCap
namespace CriticalScale
theorem frozen_log_limit {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    Tendsto (fun j => (q j-2*N*p/((N:ℝ)+α))*Real.log (essSup (u j) (lebesgue N))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨_,_,_,_,_,_,_,_,_,φ,_,_,_,_,_,_,_,_,_,hlog⟩ :=
    frozen_strong_compact hn ha han hp (hq.comp hns) (fun n => hqr (ns n)) (fun n => hg (ns n))
  exact ⟨φ,hlog⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.LocalSubsequence
section
open Filter Set
namespace CriticalScale
theorem locallyUniform_of_subsequences {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [UniformSpace Y] {F : ℕ → X → Y} {f : X → Y}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ,
      TendstoLocallyUniformly (fun j => F (σ (ψ j))) f atTop) :
    TendstoLocallyUniformly F f atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK U hU
  by_contra hbad
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨ψ,hψ⟩ := h σ hσ
  obtain ⟨j,hj⟩ := ((tendstoLocallyUniformly_iff_forall_isCompact.mp hψ K hK) U hU).exists
  exact hs (ψ j) hj
end CriticalScale
end

end TF153Prior
