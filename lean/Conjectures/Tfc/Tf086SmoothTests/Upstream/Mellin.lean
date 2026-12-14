import Conjectures.Tfc.Tf086SmoothTests.Upstream.FullLine
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/Mellin.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
open MeasureTheory Set

namespace DotSpherical

noncomputable def angle (t : ℝ) : ℝ := 2*Real.arctan (Real.exp t)

theorem angle_mem (t : ℝ) : angle t ∈ Ioo (0:ℝ) Real.pi := by
  constructor
  · exact mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos t))
  · unfold angle
    linarith [Real.arctan_lt_pi_div_two (Real.exp t)]

theorem angle_range : range angle = Ioo (0:ℝ) Real.pi := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact angle_mem t
  · intro hx
    have hx' : 0 < x/2 := by linarith [hx.1]
    have hx'' : x/2 < Real.pi/2 := by linarith [hx.2]
    refine ⟨Real.log (Real.tan (x/2)), ?_⟩
    rw [angle, Real.exp_log (Real.tan_pos_of_pos_of_lt_pi_div_two hx' hx''),
      Real.arctan_tan (by linarith [Real.pi_pos]) hx'']
    ring

theorem angle_strictMono : StrictMono angle := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (Real.exp_strictMono hxy)) (by norm_num)

theorem angle_sin (t : ℝ) : Real.sin (angle t) = rim (Real.exp t) := by
  rw [angle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hs : 0 < Real.sqrt (1+Real.exp t^2) := by positivity
  unfold rim
  field_simp [hs.ne']
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1+Real.exp t^2 by positivity)]

theorem angle_cos (t : ℝ) : Real.cos (angle t) = pole (Real.exp t) := by
  rw [angle, Real.cos_two_mul, Real.cos_arctan]
  have hs : 0 < Real.sqrt (1+Real.exp t^2) := by positivity
  unfold pole
  field_simp [hs.ne']
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1+Real.exp t^2 by positivity)]

theorem angle_deriv (t : ℝ) : HasDerivAt angle (rim (Real.exp t)) t := by
  have h := ((Real.hasDerivAt_arctan (Real.exp t)).comp t (Real.hasDerivAt_exp t)).const_mul 2
  convert h using 1
  · rfl
  · unfold rim
    ring

/-- The weighted angular volume `sin² θ dθ` corresponds to
`(2 exp(t)/(1+exp(2t)))³ dt` with no integrability restriction on its test
function (the Bochner integrals use their usual convention). -/
theorem angle_transport (g : ℝ → ℝ) :
    (∫ θ in Ioo (0:ℝ) Real.pi, Real.sin θ ^ 2 * g θ) =
      ∫ t : ℝ, (rim (Real.exp t))^3 * g (angle t) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    (f := angle) (f' := fun t => rim (Real.exp t)) MeasurableSet.univ
    (fun t _ => (angle_deriv t).hasDerivWithinAt)
    angle_strictMono.injective.injOn (fun θ => Real.sin θ ^ 2 * g θ)
  rw [image_univ, angle_range, Measure.restrict_univ] at h
  calc
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [smul_eq_mul, angle_sin, abs_of_nonneg (show 0 ≤ rim (Real.exp t) by unfold rim; positivity)]
      ring

theorem exp_ratio_kernel {t u : ℝ} (htu : t < u) :
    (Real.sqrt (Real.exp t/Real.exp u))^3 /(1-(Real.exp t/Real.exp u)^2) =
      Real.exp (-(3/2:ℝ)*|t-u|)/(1-Real.exp (-2*|t-u|)) := by
  rw [← Real.exp_sub, ← Real.exp_half, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    abs_of_neg (sub_neg.mpr htu)]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    congr 1
    push_cast
    ring

end DotSpherical
end

section
open MeasureTheory Set

namespace DotSpherical

noncomputable def angularKernel (a b : ℝ) : ℝ :=
  (∫ v in (-1:ℝ)..1,
    (2*(1-Real.cos a*Real.cos b-Real.sin a*Real.sin b*v))^((-3:ℝ)/2)) / 2

noncomputable def cylinderKernel (t u : ℝ) : ℝ :=
  Real.exp (-(3/2:ℝ)*|t-u|)/(1-Real.exp (-2*|t-u|))

noncomputable def bubbleWeight (t : ℝ) : ℝ :=
  Real.sqrt (2/Real.pi) * polarWeight (Real.exp t)

lemma angularKernel_swap (a b : ℝ) : angularKernel a b = angularKernel b a := by
  unfold angularKernel
  rw [mul_comm (Real.cos a), mul_comm (Real.sin a)]

lemma cylinderKernel_swap (t u : ℝ) : cylinderKernel t u = cylinderKernel u t := by
  unfold cylinderKernel
  rw [abs_sub_comm]

private theorem kernel_pair_lt {t u : ℝ} (ht : t < u) :
    angularKernel (angle t) (angle u) *
        polarWeight (Real.exp t) * polarWeight (Real.exp u) = cylinderKernel t u := by
  unfold angularKernel cylinderKernel
  simp only [angle_cos,angle_sin]
  change ((∫ v in (-1:ℝ)..1, (angular (Real.exp t) (Real.exp u) v)^((-3:ℝ)/2)) / 2) *
      polarWeight (Real.exp t) * polarWeight (Real.exp u) = _
  rw [angular_to_cylinder (Real.exp_pos _) (Real.exp_lt_exp.2 ht), exp_ratio_kernel ht]

theorem kernel_pair {t u : ℝ} (hne : t ≠ u) :
    angularKernel (angle t) (angle u) *
        polarWeight (Real.exp t) * polarWeight (Real.exp u) = cylinderKernel t u := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact kernel_pair_lt h
  · rw [angularKernel_swap, mul_right_comm, cylinderKernel_swap]
    exact kernel_pair_lt h

theorem bubbleWeight_sq (t : ℝ) :
    (bubbleWeight t)^2 = (2/Real.pi)*(rim (Real.exp t))^3 := by
  unfold bubbleWeight polarWeight
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hr : 0 ≤ rim (Real.exp t) := by unfold rim; positivity
  rw [show (Real.sqrt (rim (Real.exp t))^3)^2 =
      ((Real.sqrt (rim (Real.exp t)))^2)^3 by ring,Real.sq_sqrt hr]

private theorem weighted_term (F : ℝ → ℝ) (t u : ℝ) :
    cylinderKernel t u * bubbleWeight t * bubbleWeight u *
        (F (angle t)-F (angle u))^2 =
      (2/Real.pi) * ((rim (Real.exp t))^3 * ((rim (Real.exp u))^3 *
        (angularKernel (angle t) (angle u) * (F (angle t)-F (angle u))^2))) := by
  by_cases h : t = u
  · simp [h]
  rw [← kernel_pair h]
  let c := Real.sqrt (2/Real.pi)
  have hp : c^2 = 2/Real.pi := Real.sq_sqrt (by positivity)
  have hW (v : ℝ) : polarWeight (Real.exp v) * bubbleWeight v =
      c * (rim (Real.exp v))^3 := by
    unfold bubbleWeight polarWeight
    change _ * (c * _) = _
    rw [show (Real.sqrt (rim (Real.exp v)))^3 * (c * (Real.sqrt (rim (Real.exp v)))^3)
      = c * ((Real.sqrt (rim (Real.exp v)))^2)^3 by ring,
      Real.sq_sqrt (show 0 ≤ rim (Real.exp v) by unfold rim; positivity)]
  calc
    _ = angularKernel (angle t) (angle u) *
        (polarWeight (Real.exp t) * bubbleWeight t) *
        (polarWeight (Real.exp u) * bubbleWeight u) * (F (angle t)-F (angle u))^2 := by ring
    _ = _ := by rw [hW t,hW u,← hp]; ring

/-- A double Mellin integral of weighted square increments is exactly the
two-angle spherical integral after transverse angular averaging.
The coefficient uses unnormalized polar measure `sin² θ dθ` on each angle. -/
theorem angle_energy (F : ℝ → ℝ) :
    (∫ t : ℝ, ∫ u : ℝ, cylinderKernel t u * bubbleWeight t * bubbleWeight u *
            (F (angle t)-F (angle u))^2) =
       (2/Real.pi)*(∫ a in Ioo (0:ℝ) Real.pi, (Real.sin a)^2 *
         (∫ b in Ioo (0:ℝ) Real.pi, (Real.sin b)^2 *
           (angularKernel a b * (F a-F b)^2))) := by
  let G := fun a : ℝ => ∫ b in Ioo (0:ℝ) Real.pi, (Real.sin b)^2 *
    (angularKernel a b * (F a-F b)^2)
  have hG (a : ℝ) : G a = ∫ u : ℝ, (rim (Real.exp u))^3 *
      (angularKernel a (angle u) * (F a-F (angle u))^2) :=
    angle_transport (fun b => angularKernel a b * (F a-F b)^2)
  have hT := angle_transport G
  calc
    _ = (2/Real.pi) * (∫ t : ℝ, (rim (Real.exp t))^3 * G (angle t)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      rw [hG, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (weighted_term F t))
    _ = _ := by rw [← hT]

end DotSpherical
end

section
open MeasureTheory Set

namespace DotSpherical

noncomputable def side (a : ℝ) : ℝ := Real.sqrt (1-a^2)
noncomputable def spanAt (a b : ℝ) : ℝ := side a * side b

lemma side_pos {a : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1) : 0 < side a := by
  unfold side
  apply Real.sqrt_pos.2
  nlinarith [mul_pos (by linarith [ha.1] : 0 < 1+a) (by linarith [ha.2] : 0 < 1-a)]

lemma side_sq {a : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1) : (side a)^2 = 1-a^2 :=
  Real.sq_sqrt (by
    have h₁ : 0 < 1+a := by linarith [ha.1]
    have h₂ : 0 < 1-a := by linarith [ha.2]
    nlinarith [mul_pos h₁ h₂])

lemma cos_image : Real.cos '' Ioo (0:ℝ) Real.pi = Ioo (-1:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h1 := Real.strictAntiOn_cos (show x ∈ Icc 0 Real.pi from ⟨hx.1.le,hx.2.le⟩)
      (show Real.pi ∈ Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hx.2
    have h2 := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show x ∈ Icc 0 Real.pi from ⟨hx.1.le,hx.2.le⟩) hx.1
    simpa using And.intro h1 h2
  · intro h
    refine ⟨Real.arccos y, ?_, Real.cos_arccos h.1.le h.2.le⟩
    exact ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

theorem cos_transport (g : ℝ → ℝ) :
    (∫ θ in Ioo (0:ℝ) Real.pi, (Real.sin θ)^2 * g (Real.cos θ)) =
      ∫ b in Ioo (-1:ℝ) 1, side b * g b := by
  have hs : Ioo (0:ℝ) Real.pi ⊆ Icc 0 Real.pi := Ioo_subset_Icc_self
  have hcos : InjOn Real.cos (Ioo 0 Real.pi) := Real.strictAntiOn_cos.injOn.mono hs
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) Real.pi)
    (f := Real.cos) (f' := fun t => -Real.sin t) measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt) hcos (fun b => side b * g b)
  rw [cos_image] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hR : side (Real.cos t) = Real.sin t := by
    unfold side
    rw [show 1-Real.cos t^2=Real.sin t^2 by linarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_sq hs.le]
  dsimp only
  rw [abs_neg, abs_of_pos hs, smul_eq_mul,hR]
  ring

theorem affine_transport (g : ℝ → ℝ) (p d : ℝ) (hd : 0 < d) :
    (∫ v in Ioo (-1:ℝ) 1, g (p+d*v)) =
      (∫ c in Ioo (p-d) (p+d), g c)/d := by
  let f := fun v : ℝ => p+d*v
  have hf : StrictMono f := by
    intro x y hxy
    dsimp [f]
    linarith [mul_lt_mul_of_pos_left hxy hd]
  have him : f '' Ioo (-1:ℝ) 1 = Ioo (p-d) (p+d) := by
    ext c
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨by dsimp [f]; linarith [mul_lt_mul_of_pos_left hv.1 hd],
        by dsimp [f]; linarith [mul_lt_mul_of_pos_left hv.2 hd]⟩
    · intro hc
      refine ⟨(c-p)/d, ⟨?_,?_⟩,?_⟩
      · exact (lt_div_iff₀ hd).2 (by linarith [hc.1])
      · exact (div_lt_iff₀ hd).2 (by linarith [hc.2])
      · dsimp [f]; field_simp; ring
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (-1:ℝ) 1)
    (f := f) (f' := fun _ => d) measurableSet_Ioo
    (fun v _ => (show HasDerivAt f d v by
      simpa [f] using ((hasDerivAt_id' v).const_mul d).const_add p).hasDerivWithinAt)
    hf.injective.injOn g
  rw [him] at h
  simp only [abs_of_pos hd, smul_eq_mul, integral_const_mul] at h
  rw [h, mul_div_cancel_left₀ _ hd.ne']

/-- The cone disintegration region obtained by replacing the axial direction
(v) with (c=ab+sqrt{(1-a²)(1-b²)}v). This describes the same region
after interchanging (b) and (c). -/
theorem fiber_symm_region {a b c : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1)
    (hb : b ∈ Ioo (-1:ℝ) 1) :
    c ∈ Ioo (a*b-spanAt a b) (a*b+spanAt a b) ↔
      c ∈ Ioo (-1:ℝ) 1 ∧ b^2+c^2-2*a*b*c < 1-a^2 := by
  let d := spanAt a b
  have hd : 0 < d := mul_pos (side_pos ha) (side_pos hb)
  have hd2 : d^2 = (1-a^2)*(1-b^2) := by
    unfold d spanAt
    rw [mul_pow, side_sq ha, side_sq hb]
  have ha' : |a| < 1 := abs_lt.mpr ⟨ha.1,ha.2⟩
  have hb' : |b| ≤ 1 := (abs_lt.mpr ⟨hb.1,hb.2⟩).le
  have hab : |a*b| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hb' (abs_nonneg a)).trans_lt (by simpa)
  have hp : 0 < 1-a*b := by linarith [(abs_lt.mp hab).2]
  have hm : 0 < 1+a*b := by linarith [(abs_lt.mp hab).1]
  have hdP : d ≤ 1-a*b := by
    by_contra! hn
    nlinarith [sq_nonneg (a-b),mul_pos (sub_pos.mpr hn) (add_pos hd hp)]
  have hdM : d ≤ 1+a*b := by
    by_contra! hn
    nlinarith [sq_nonneg (a+b),mul_pos (sub_pos.mpr hn) (add_pos hd hm)]
  constructor
  · intro h
    change a*b-d < c ∧ c < a*b+d at h
    refine ⟨⟨by linarith [h.1],by linarith [h.2]⟩, ?_⟩
    nlinarith [mul_pos (show 0 < d+(c-a*b) by linarith [h.1])
      (show 0 < d-(c-a*b) by linarith [h.2])]
  · rintro ⟨-,h⟩
    change a*b-d < c ∧ c < a*b+d
    constructor
    · by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ a*b-c-d by linarith)
        (show 0 ≤ a*b-c+d by linarith)]
    · by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ c-a*b-d by linarith)
        (show 0 ≤ c-a*b+d by linarith)]

def disk (a : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo (-1:ℝ) 1 ∧ z.2 ∈ Ioo (-1:ℝ) 1 ∧
    z.1^2+z.2^2-2*a*z.1*z.2 < 1-a^2}

noncomputable def coneRow (a : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ b in Ioo (-1:ℝ) 1, side b *
    ∫ v in Ioo (-1:ℝ) 1, F b (a*b+spanAt a b*v)

noncomputable def diskTest (a : ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (disk a).indicator (fun z => F z.1 z.2) z

theorem cone_disk {a : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1) (F : ℝ → ℝ → ℝ)
    (hi : Integrable (diskTest a F) ((volume : Measure ℝ).prod volume)) :
    coneRow a F = (∫ z, diskTest a F z ∂((volume : Measure ℝ).prod volume))/side a := by
  unfold coneRow
  rw [integral_prod _ hi, ← integral_div, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with b
  by_cases hb : b ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem hb]
    have he : (fun c => diskTest a F (b,c)) =
      (Ioo (a*b-spanAt a b) (a*b+spanAt a b)).indicator (F b) := by
      funext c
      have hf : (b,c) ∈ disk a ↔ c ∈ Ioo (a*b-spanAt a b) (a*b+spanAt a b) := by
        change (b ∈ Ioo (-1:ℝ) 1 ∧ _) ↔ _
        rw [and_iff_right hb, fiber_symm_region ha hb]
      by_cases hc : c ∈ Ioo (a*b-spanAt a b) (a*b+spanAt a b)
      · rw [diskTest, indicator_of_mem (hf.2 hc), indicator_of_mem hc]
      · rw [diskTest, indicator_of_notMem (fun hc' => hc (hf.1 hc')), indicator_of_notMem hc]
    simp only [he,integral_indicator measurableSet_Ioo]
    rw [affine_transport (F b) (a*b) (spanAt a b) (mul_pos (side_pos ha) (side_pos hb))]
    unfold spanAt
    field_simp [(side_pos ha).ne',(side_pos hb).ne']
  · rw [indicator_of_notMem hb]
    have he : (fun c => diskTest a F (b,c)) = fun _ => 0 := by
      funext c
      exact indicator_of_notMem (fun hc : (b,c) ∈ disk a => hb hc.1) _
    simp only [he, integral_zero, zero_div]

theorem disk_swap (a : ℝ) (b c : ℝ) : (b,c) ∈ disk a ↔ (c,b) ∈ disk a := by
  change (_ ∧ _ ∧ b^2+c^2-2*a*b*c < 1-a^2) ↔
    (_ ∧ _ ∧ c^2+b^2-2*a*c*b < 1-a^2)
  rw [show c^2+b^2-2*a*c*b=b^2+c^2-2*a*b*c by ring]
  tauto

theorem test_swap (a : ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :
    diskTest a F z.swap = diskTest a (fun b c => F c b) z := by
  rcases z with ⟨b,c⟩
  have h := disk_swap a b c
  by_cases hb : (b,c) ∈ disk a
  · rw [diskTest, diskTest, indicator_of_mem hb, Prod.swap_prod_mk, indicator_of_mem (h.1 hb)]
  · rw [diskTest, diskTest, indicator_of_notMem hb, Prod.swap_prod_mk,
      indicator_of_notMem (fun h' => hb (h.2 h'))]

theorem cone_swap {a : ℝ} (ha : a ∈ Ioo (-1:ℝ) 1) (F : ℝ → ℝ → ℝ)
    (hi : Integrable (diskTest a F) ((volume : Measure ℝ).prod volume))
    (his : Integrable (diskTest a (fun b c => F c b)) ((volume : Measure ℝ).prod volume)) :
    coneRow a F = coneRow a (fun b c => F c b) := by
  rw [cone_disk ha F hi, cone_disk ha _ his]
  congr 1
  simpa only [test_swap] using (integral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume)
    (diskTest a F)).symm

end DotSpherical
end

section
open MeasureTheory Set

namespace DotSpherical

lemma cos_mem {a : ℝ} (ha : a ∈ Ioo (0:ℝ) Real.pi) :
    Real.cos a ∈ Ioo (-1:ℝ) 1 := by
  rw [← cos_image]
  exact ⟨a,ha,rfl⟩

lemma side_cos {a : ℝ} (ha : a ∈ Ioo (0:ℝ) Real.pi) :
    side (Real.cos a) = Real.sin a := by
  unfold side
  rw [show 1-Real.cos a^2=Real.sin a^2 by linarith [Real.sin_sq_add_cos_sq a],
    Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).le]

noncomputable def coneCosine (a b v : ℝ) : ℝ :=
  Real.cos a * Real.cos b + Real.sin a * Real.sin b * v

theorem angle_cone_disk {a : ℝ} (ha : a ∈ Ioo (0:ℝ) Real.pi) (F : ℝ → ℝ → ℝ) :
    (∫ b in Ioo (0:ℝ) Real.pi, (Real.sin b)^2 *
      (∫ v in Ioo (-1:ℝ) 1, F (Real.cos b) (coneCosine a b v))) =
        coneRow (Real.cos a) F := by
  unfold coneRow
  let g := fun b : ℝ => ∫ v in Ioo (-1:ℝ) 1,
    F b (Real.cos a*b+spanAt (Real.cos a) b*v)
  change (∫ b in Ioo (0:ℝ) Real.pi, (Real.sin b)^2 *
      (∫ v in Ioo (-1:ℝ) 1, F (Real.cos b) (coneCosine a b v))) =
        (∫ b in Ioo (-1:ℝ) 1, side b * g b)
  rw [← cos_transport]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro b hb
  dsimp [g, coneCosine, spanAt]
  rw [side_cos ha, side_cos hb]

theorem angle_cone_swap {a : ℝ} (ha : a ∈ Ioo (0:ℝ) Real.pi) (F : ℝ → ℝ → ℝ)
    (hi : Integrable (diskTest (Real.cos a) F) ((volume : Measure ℝ).prod volume))
    (his : Integrable (diskTest (Real.cos a) (fun b c => F c b))
      ((volume : Measure ℝ).prod volume)) :
    (∫ b in Ioo (0:ℝ) Real.pi, (Real.sin b)^2 *
      (∫ v in (-1:ℝ)..1, F (Real.cos b) (coneCosine a b v))) =
    (∫ c in Ioo (0:ℝ) Real.pi, (Real.sin c)^2 *
      (∫ v in (-1:ℝ)..1, F (coneCosine a c v) (Real.cos c))) := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  rw [angle_cone_disk ha F, angle_cone_disk ha (fun b c => F c b)]
  exact cone_swap (cos_mem ha) F hi his

end DotSpherical
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical
def clippedChord (ε x : ℝ) :=
  if x < Real.cos ε then (2 * (1 - x)) ^ ((-3:ℝ)/2) else 0
def clipMax (ε : ℝ) := (2 * (1 - Real.cos ε)) ^ ((-3:ℝ)/2)
def clipKernel (ε a b : ℝ) :=
  (∫ v in Ioo (-1:ℝ) 1, clippedChord ε (coneCos a b v)) / 2

theorem chord_meas (ε : ℝ) : Measurable (clippedChord ε) := by
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const)
  · fun_prop
  · exact measurable_const

private theorem cos_lt_one {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) : Real.cos ε < 1 := by
  simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    (Ioo_subset_Icc_self he) he.1

theorem chord_bounds {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) (x : ℝ) :
    0 ≤ clippedChord ε x ∧ clippedChord ε x ≤ clipMax ε := by
  have hp : 0 < 2 * (1 - Real.cos ε) := by linarith [cos_lt_one he]
  unfold clippedChord clipMax
  split_ifs with hx
  · exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_rpow_of_nonpos hp
      (by linarith) (by norm_num)⟩
  · exact ⟨le_rfl, Real.rpow_nonneg hp.le _⟩

theorem chord_int {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) (a b : ℝ) :
    IntegrableOn (fun v => clippedChord ε (coneCos a b v)) (Ioo (-1:ℝ) 1) volume := by
  have hc : Continuous (coneCos a b) := by unfold coneCos; fun_prop
  apply (integrableOn_const (C := clipMax ε) measure_Ioo_lt_top.ne).mono'
    ((chord_meas ε).comp hc.measurable).aestronglyMeasurable
  exact .of_forall fun v => by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (chord_bounds he _).1]
    exact (chord_bounds he _).2

theorem clip_bounded {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) : BoundedKernel (clipKernel ε) := by
  constructor
  · have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => clippedChord ε (coneCos z.1.1 z.1.2 z.2)) :=
      (chord_meas ε).comp (by unfold coneCos; fun_prop)
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (-1:ℝ) 1))).measurable.div_const 2
  · exact .of_forall fun z => div_nonneg
      (integral_nonneg fun _ => (chord_bounds he _).1) (by norm_num)
  · refine ⟨clipMax ε, .of_forall fun z => ?_⟩
    have h := integral_mono (chord_int he z.1 z.2)
      (integrableOn_const (C := clipMax ε) (s := Ioo (-1:ℝ) 1) measure_Ioo_lt_top.ne)
      (fun _ => (chord_bounds he _).2)
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at h
    norm_num at h
    unfold clipKernel
    linarith
  · intro a b
    unfold clipKernel coneCos
    rw [mul_comm (Real.cos a), mul_comm (Real.sin a)]

theorem clip_eval {ε β : ℝ} (he : ε ∈ Ioo 0 Real.pi) (hb : β ∈ Ioo 0 Real.pi) :
    clippedChord ε (Real.cos β) =
      if ε < β then ((2 * Real.sin (β/2))^3)⁻¹ else 0 := by
  unfold clippedChord
  have hiff : Real.cos β < Real.cos ε ↔ ε < β :=
    ⟨fun h => lt_of_not_ge (fun hx => h.not_ge (Real.strictAntiOn_cos.antitoneOn
      (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self he) hx)),
      Real.strictAntiOn_cos (Ioo_subset_Icc_self he) (Ioo_subset_Icc_self hb)⟩
  simp only [hiff]
  split_ifs
  · have hsin : 0 < Real.sin (β/2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, Real.pi_pos])
    have h : 2 * (1 - Real.cos β) = (2 * Real.sin (β/2))^2 := by
      have hc := Real.cos_two_mul (β/2)
      rw [show 2*(β/2)=β by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (β/2)]
    rw [h, ← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ)*(-3/2) = -(↑(3:ℕ):ℝ)
      by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  · rfl

def testCone (ε : ℝ) (n : ℕ) (a b c : ℝ) :=
  clippedChord ε b * (uMode n a - (U ℝ n).eval c)

private theorem disk_int {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) (n : ℕ) (a : ℝ) :
    Integrable (diskTest (Real.cos a) (testCone ε n a))
      ((volume : Measure ℝ).prod volume) := by
  let s := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
  have hd : MeasurableSet (disk (Real.cos a)) := by
    have h : Measurable (fun z : ℝ × ℝ => z.1^2 + z.2^2 - 2*Real.cos a*z.1*z.2) := by fun_prop
    have eq : disk (Real.cos a) = s ∩ {z : ℝ × ℝ |
        z.1^2 + z.2^2 - 2*Real.cos a*z.1*z.2 < 1 - Real.cos a ^ 2} := by
      ext z; simp only [disk, s, mem_ofPred_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [eq]
    exact hs.inter (measurableSet_lt h measurable_const)
  have hs' : ((volume : Measure ℝ).prod volume) s ≠ ∞ := by
    unfold s
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have ht : disk (Real.cos a) ⊆ s := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hm : Measurable (fun z : ℝ × ℝ => testCone ε n a z.1 z.2) :=
    ((chord_meas ε).comp measurable_fst).mul
      (measurable_const.sub ((U ℝ n).continuous.measurable.comp measurable_snd))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (U ℝ n).continuous.continuousOn
  unfold diskTest
  apply (integrable_indicator_iff hd).mpr
  refine IntegrableOn.mono_set ?_ ht
  apply (integrableOn_const (C := clipMax ε * (‖uMode n a‖ + C)) hs').mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [testCone, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) ((chord_bounds he z.1).1.trans (chord_bounds he z.1).2)
  · rw [Real.norm_eq_abs, abs_of_nonneg (chord_bounds he _).1]
    exact (chord_bounds he _).2
  · exact (norm_sub_le _ _).trans
      (add_le_add_right (hC _ (Ioo_subset_Icc_self hz.2)) _)

private theorem cut_lhs {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) (n : ℕ) (a : ℝ) :
    (∫ b in Ioo (0:ℝ) Real.pi, Real.sin b ^ 2 *
      ∫ v in (-1:ℝ)..1, testCone ε n a (Real.cos b) (coneCosine a b v)) =
      uCut n ε a := by
  unfold uCut
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
  unfold testCone
  rw [intervalIntegral.integral_const_mul, clip_eval he hb]
  by_cases h : ε < b
  · rw [ite_eq_left h, indicator_of_mem (show b ∈ Ioi ε from h), uRow]
    unfold coneCosine coneCos
    ring
  · rw [ite_eq_right h, indicator_of_notMem (show b ∉ Ioi ε from h), zero_mul, mul_zero]

private theorem cut_rhs (ε : ℝ) (n : ℕ) (a : ℝ) :
    (∫ b in Ioo (0:ℝ) Real.pi, Real.sin b ^ 2 *
      ∫ v in (-1:ℝ)..1, testCone ε n a (coneCosine a b v) (Real.cos b)) =
      angularRow (clipKernel ε) n a := by
  rw [angularRow, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  unfold testCone clipKernel
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  unfold coneCosine coneCos uMode
  ring

theorem clip_row {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) (n : ℕ) :
    angularRow (clipKernel ε) n =ᵐ[angVol] uCut n ε := by
  have ha : ∀ᵐ a ∂angVol, a ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha] with a ha'
  have hi := disk_int he n a
  have his : Integrable (diskTest (Real.cos a) (fun b c => testCone ε n a c b))
      ((volume : Measure ℝ).prod volume) := by
    exact hi.swap.congr (.of_forall fun z => test_swap _ _ z)
  exact (cut_rhs ε n a).symm.trans ((angle_cone_swap ha' (testCone ε n a) hi his).symm.trans
    (cut_lhs he n a))

private theorem cone_lt_one {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi)
    (hb : b ∈ Ioo 0 Real.pi) (h : a ≠ b) {v : ℝ} (hv : v ≤ 1) :
    coneCos a b v < 1 := by
  have h1 : |a-b| ∈ Ioo 0 Real.pi := by
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr h), abs_lt.mpr ⟨?_,?_⟩⟩ <;>
      linarith [ha.1, ha.2, hb.1, hb.2]
  have h2 := cos_lt_one h1
  rw [Real.cos_abs, Real.cos_sub] at h2
  exact lt_of_le_of_lt (add_le_add_right (mul_le_of_le_one_right (mul_nonneg
    (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).le
    (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).le) hv) _) h2

theorem clip_le {ε a b : ℝ} (he : ε ∈ Ioo 0 Real.pi)
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (h : a ≠ b) :
    clipKernel ε a b ≤ angularKernel a b := by
  let F := fun v => (2 * (1 - coneCos a b v)) ^ ((-3:ℝ)/2)
  have hp (v : ℝ) (hv : v ≤ 1) : 0 < 2 * (1 - coneCos a b v) := by
    linarith [cone_lt_one ha hb h hv]
  have hc : ContinuousOn F (Icc (-1:ℝ) 1) :=
    (show Continuous (fun v => 2 * (1 - coneCos a b v)) by
      unfold coneCos; fun_prop).continuousOn.rpow_const (fun v hv => Or.inl (hp v hv.2).ne')
  have hi : IntegrableOn F (Ioo (-1:ℝ) 1) volume :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have heq : angularKernel a b = (∫ v in Ioo (-1:ℝ) 1, F v) / 2 := by
    rw [angularKernel, intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    simp only [F, coneCos, sub_add_eq_sub_sub]
  rw [heq, clipKernel]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply integral_mono_ae (chord_int he a b) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  unfold clippedChord F
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (hp v hv.2.le).le _

def angularIntegrand (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  Real.sin z.1 ^ 2 * (Real.sin z.2 ^ 2 * (k z.1 z.2 * (f z.1 - f z.2)^2))

theorem angularEnergy_eq {k : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hi : Integrable (angularIntegrand k f) pairVol) :
    angularEnergy k f = ∫ z, angularIntegrand k f z ∂pairVol := by
  rw [integral_prod _ hi, angularEnergy]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_const_mul]
  rfl

theorem angularInt_clip {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) :
    Integrable (angularIntegrand k f) pairVol := by
  refine (diffV_mem hk hf).integrable_sq.congr ?_
  filter_upwards [hk.nonneg] with z hz
  obtain ⟨a,b⟩ := z
  have hp : 0 ≤ k a b := hz
  rw [angularIntegrand, diffV_eq hk, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp]
  ring

theorem clip_energy_le {ε : ℝ} (he : ε ∈ Ioo 0 Real.pi) {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    (hi : Integrable (angularIntegrand angularKernel f) pairVol) :
    angularEnergy (clipKernel ε) f ≤ angularEnergy angularKernel f := by
  have hc := angularInt_clip (clip_bounded he) hf
  rw [angularEnergy_eq hc, angularEnergy_eq hi]
  apply integral_mono_ae hc hi
  have ha : ∀ᵐ a ∂angVol, a ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with z hz hz'
  unfold angularIntegrand
  by_cases h : z.1 = z.2
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (clip_le he hz hz' h) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)

/-- Sharp rigidity for the untruncated two-angle spherical energy. -/
theorem angular_rigidity {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) (h0 : uCoeff f 0 = 0)
    (hi : Integrable (angularIntegrand angularKernel f) pairVol)
    (hE : angularEnergy angularKernel f ≤ (4/3) * ∫ θ, (f θ * Real.sin θ)^2 ∂angVol) :
    ∃ b : ℝ, ∀ᵐ θ ∂angVol, f θ = b * Real.cos θ := by
  apply symmetric_rigidity hf h0
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)]
    with ε hp hl
  have he : ε ∈ Ioo 0 Real.pi := ⟨hp,hl⟩
  exact ⟨_, clip_bounded he, clip_row he, (clip_energy_le he hf hi).trans hE⟩
end DotSpherical
end
end

section
open MeasureTheory Set

namespace DotSpherical

noncomputable def invAngle (θ : ℝ) : ℝ := Real.log (Real.tan (θ/2))

theorem inv_angle (t : ℝ) : invAngle (angle t) = t := by
  rw [invAngle,angle,show 2*Real.arctan (Real.exp t)/2 = Real.arctan (Real.exp t) by ring,
    Real.tan_arctan, Real.log_exp]

theorem bubbleWeight_pos (t : ℝ) : 0 < bubbleWeight t := by
  unfold bubbleWeight polarWeight rim
  positivity

theorem angle_pairing (F : ℝ → ℝ) :
    (∫ t : ℝ, (bubbleWeight t)^2 * F (angle t)) =
      (2/Real.pi) * (∫ θ in Ioo (0:ℝ) Real.pi, (Real.sin θ)^2 * F θ) := by
  rw [angle_transport F, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [bubbleWeight_sq]
  ring

theorem angle_integrable_iff (F : ℝ → ℝ) :
    IntegrableOn (fun θ : ℝ => (Real.sin θ)^2 * F θ) (Ioo (0:ℝ) Real.pi) ↔
      Integrable (fun t : ℝ => (bubbleWeight t)^2 * F (angle t)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.univ)
    (f := angle) (f' := fun t => rim (Real.exp t)) MeasurableSet.univ
    (fun t _ => (angle_deriv t).hasDerivWithinAt) angle_strictMono.injective.injOn
    (fun θ => (Real.sin θ)^2 * F θ)
  rw [image_univ, angle_range] at h
  simp only [IntegrableOn, Measure.restrict_univ] at h ⊢
  rw [h]
  constructor
  · intro h0
    apply (h0.const_mul (2/Real.pi)).congr
    filter_upwards with t
    rw [abs_of_pos (show 0 < rim (Real.exp t) by unfold rim; positivity),
      smul_eq_mul,angle_sin,bubbleWeight_sq]
    ring
  · intro h0
    apply (h0.const_mul (Real.pi/2)).congr
    filter_upwards with t
    rw [abs_of_pos (show 0 < rim (Real.exp t) by unfold rim; positivity),
      smul_eq_mul,angle_sin,bubbleWeight_sq]
    field_simp [Real.pi_pos.ne']

noncomputable def angleRatio (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  h (invAngle θ) / bubbleWeight (invAngle θ)

theorem angle_ratio_eval (h : ℝ → ℝ) (t : ℝ) :
    bubbleWeight t * angleRatio h (angle t) = h t := by
  rw [angleRatio,inv_angle,mul_div_cancel₀ _ (bubbleWeight_pos t).ne']

theorem angle_ratio_norm (h : ℝ → ℝ) :
    (∫ t : ℝ, (h t)^2) =
      (2/Real.pi) * (∫ θ in Ioo (0:ℝ) Real.pi, (angleRatio h θ * Real.sin θ)^2) := by
  convert angle_pairing (fun θ => (angleRatio h θ)^2) using 1
  · apply integral_congr_ae
    filter_upwards with t
    rw [← angle_ratio_eval h t, mul_pow]
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    dsimp only
    ring

theorem angle_ratio_mass (h : ℝ → ℝ) :
    (∫ t : ℝ, bubbleWeight t * h t) =
      (2/Real.pi) * (∫ θ in Ioo (0:ℝ) Real.pi, (Real.sin θ)^2 * angleRatio h θ) := by
  convert angle_pairing (angleRatio h) using 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← angle_ratio_eval h t, pow_two, mul_assoc]

theorem angle_ratio_memLp {h : ℝ → ℝ} (hm : Measurable h) (hh : MemLp h 2 volume) :
    MemLp (fun θ => angleRatio h θ * Real.sin θ) 2
      (volume.restrict (Ioo (0:ℝ) Real.pi)) := by
  have hm' : Measurable (fun θ => angleRatio h θ * Real.sin θ) := by
    unfold angleRatio invAngle bubbleWeight polarWeight rim
    simp only [Real.tan_eq_sin_div_cos]
    fun_prop
  apply (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).2
  have H : Integrable (fun t : ℝ => (bubbleWeight t)^2 * ((angleRatio h (angle t))^2)) := by
    apply hh.integrable_sq.congr
    filter_upwards with t
    rw [← angle_ratio_eval h t, mul_pow]
  apply ((angle_integrable_iff (fun θ => (angleRatio h θ)^2)).2 H).congr
  filter_upwards with θ
  ring

end DotSpherical
end

section
open MeasureTheory

namespace DotSpherical

/-- Ground-state change of variables for the difference form. -/
theorem increment_ground {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (x-y)^2 - (a-b)*(x^2/a-y^2/b) = a*b*(x/a-y/b)^2 := by
  field_simp [ha,hb]
  ring

theorem ground_energy {A h V : ℝ → ℝ} (γ : ℝ) (hA : ∀ t, A t ≠ 0)
    (hK : Integrable (fun z : ℝ×ℝ => cylinderKernel z.1 z.2*(h z.1-h z.2)^2)
      ((volume : Measure ℝ).prod volume))
    (hC : Integrable (fun z : ℝ×ℝ => cylinderKernel z.1 z.2 *
      ((A z.1-A z.2)*((h z.1)^2/A z.1-(h z.2)^2/A z.2))) ((volume : Measure ℝ).prod volume))
    (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hh : Integrable (fun t : ℝ => (h t)^2) volume)
    (hGround :
      (∫ z : ℝ×ℝ, cylinderKernel z.1 z.2 *
        ((A z.1-A z.2)*((h z.1)^2/A z.1-(h z.2)^2/A z.2))
        ∂((volume : Measure ℝ).prod volume)) +
      (∫ t : ℝ, (V t+γ)*(h t)^2) = 0) :
    (∫ z : ℝ×ℝ, cylinderKernel z.1 z.2 *
      (A z.1*A z.2*(h z.1/A z.1-h z.2/A z.2)^2) ∂((volume : Measure ℝ).prod volume)) =
     (∫ z : ℝ×ℝ, cylinderKernel z.1 z.2*(h z.1-h z.2)^2 ∂((volume : Measure ℝ).prod volume)) +
       (∫ t : ℝ, V t*(h t)^2) + γ*(∫ t : ℝ, (h t)^2) := by
  have hp (z : ℝ×ℝ) : cylinderKernel z.1 z.2 *
      (A z.1*A z.2*(h z.1/A z.1-h z.2/A z.2)^2) =
        cylinderKernel z.1 z.2*(h z.1-h z.2)^2 -
          cylinderKernel z.1 z.2 *
            ((A z.1-A z.2)*((h z.1)^2/A z.1-(h z.2)^2/A z.2)) := by
    rw [← increment_ground (hA _) (hA _), mul_sub]
  rw [integral_congr_ae (Filter.Eventually.of_forall hp)]
  rw [integral_sub hK hC]
  simp_rw [add_mul] at hGround
  rw [integral_add hQ (hh.const_mul γ),integral_const_mul] at hGround
  linarith only [hGround]

end DotSpherical
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

theorem angle_lintegral (g : ℝ → ℝ≥0∞) :
    (∫⁻ a, g a ∂angVol) = ∫⁻ t, ‖rim (Real.exp t)‖ₑ * g (angle t) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.univ)
    (f := angle) (f' := fun t => rim (Real.exp t)) MeasurableSet.univ
    (fun t _ => (angle_deriv t).hasDerivWithinAt) angle_strictMono.injective.injOn g
  rw [image_univ, angle_range, Measure.restrict_univ] at h
  refine h.trans (lintegral_congr fun t => ?_)
  have hp : 0 ≤ rim (Real.exp t) := by unfold rim; positivity
  rw [abs_of_nonneg hp, Real.eNorm_of_nonneg hp]

theorem angle_integrable_pair {G : ℝ × ℝ → ℝ} (hm : Measurable G)
    (hi : Integrable (fun z : ℝ × ℝ => rim (Real.exp z.1) *
      (rim (Real.exp z.2) * G (angle z.1,angle z.2))) ((volume : Measure ℝ).prod volume)) :
    Integrable G pairVol := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hi' := hi.hasFiniteIntegral
  unfold HasFiniteIntegral at hi' ⊢
  rw [lintegral_prod _ (hi.aestronglyMeasurable.eNorm)] at hi'
  rw [lintegral_prod _ (hm.eNorm.aemeasurable), angle_lintegral]
  refine lt_of_eq_of_lt (lintegral_congr fun t => ?_) hi'
  rw [angle_lintegral, ← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_congr fun u => by simp only [eNorm_mul]

theorem angularKernel_measurable : Measurable (uncurry angularKernel) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (2 * (1 - Real.cos z.1.1 * Real.cos z.1.2 -
        Real.sin z.1.1 * Real.sin z.1.2 * z.2)) ^ ((-3:ℝ)/2)) := by fun_prop
  change Measurable (fun z : ℝ × ℝ => angularKernel z.1 z.2)
  simp only [angularKernel, intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num)]
  exact (h.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (-1:ℝ) 1))).measurable.div_const 2

theorem angularIntegrand_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (angularIntegrand angularKernel f) :=
  (measurable_fst.sin.pow_const 2).mul ((measurable_snd.sin.pow_const 2).mul
    (angularKernel_measurable.mul (((hf.comp measurable_fst).sub
      (hf.comp measurable_snd)).pow_const 2)))

theorem weighted_increment_angle (f : ℝ → ℝ) (t u : ℝ) :
    rim (Real.exp t) * (rim (Real.exp u) * angularIntegrand angularKernel f (angle t,angle u)) =
      (Real.pi/2) * (cylinderKernel t u * (bubbleWeight t * bubbleWeight u *
        (f (angle t)-f (angle u))^2)) := by
  simp only [angularIntegrand,angle_sin]
  by_cases h : t = u
  · simp [h]
  have hW (v : ℝ) : polarWeight (Real.exp v) * bubbleWeight v =
      Real.sqrt (2/Real.pi) * (rim (Real.exp v))^3 := by
    unfold bubbleWeight polarWeight
    rw [show (Real.sqrt (rim (Real.exp v)))^3 *
        (Real.sqrt (2/Real.pi) * (Real.sqrt (rim (Real.exp v)))^3)
        = Real.sqrt (2/Real.pi) * ((Real.sqrt (rim (Real.exp v)))^2)^3 by ring,
      Real.sq_sqrt (show 0 ≤ rim (Real.exp v) by unfold rim; positivity)]
  have hc : (Real.pi/2) * (Real.sqrt (2/Real.pi))^2 = 1 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  rw [← kernel_pair h]
  symm
  calc
    _ = (Real.pi/2) * angularKernel (angle t) (angle u) *
        (polarWeight (Real.exp t) * bubbleWeight t) *
        (polarWeight (Real.exp u) * bubbleWeight u) * (f (angle t)-f (angle u))^2 := by ring
    _ = _ := by
      rw [hW t,hW u]
      linear_combination (rim (Real.exp t)^3*rim (Real.exp u)^3*angularKernel (angle t) (angle u)*
        (f (angle t)-f (angle u))^2) * hc

theorem angle_ratio_measurable {h : ℝ → ℝ} (hm : Measurable h) :
    Measurable (angleRatio h) := by
  unfold angleRatio invAngle bubbleWeight polarWeight rim
  simp only [Real.tan_eq_sin_div_cos]
  fun_prop

def cylinderIncrement (h : ℝ → ℝ) (z : ℝ × ℝ) :=
  cylinderKernel z.1 z.2 * (bubbleWeight z.1 * bubbleWeight z.2 *
     (h z.1/bubbleWeight z.1-h z.2/bubbleWeight z.2)^2)

theorem angle_ratio_integrable {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Integrable (cylinderIncrement h) ((volume : Measure ℝ).prod volume)) :
    Integrable (angularIntegrand angularKernel (angleRatio h)) pairVol := by
  apply angle_integrable_pair (angularIntegrand_measurable (angle_ratio_measurable hm))
  apply (hi.const_mul (Real.pi/2)).congr
  filter_upwards with z
  rw [weighted_increment_angle]
  simp only [cylinderIncrement,angleRatio,inv_angle]

theorem angle_ratio_energy {h : ℝ → ℝ}
    (hi : Integrable (cylinderIncrement h) ((volume : Measure ℝ).prod volume)) :
    (∫ z, cylinderIncrement h z ∂((volume : Measure ℝ).prod volume)) =
      (2/Real.pi) * angularEnergy angularKernel (angleRatio h) := by
  rw [integral_prod _ hi]
  refine Eq.trans ?_ (angle_energy (angleRatio h))
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with u
  simp only [cylinderIncrement,angleRatio,inv_angle]
  ring

theorem angle_mass_zero {h : ℝ → ℝ} (h0 : (∫ t, bubbleWeight t * h t) = 0) :
    uCoeff (angleRatio h) 0 = 0 := by
  rw [angle_ratio_mass] at h0
  have hx := (mul_eq_zero.mp h0).resolve_left (show (2/Real.pi) ≠ 0 by positivity)
  simpa only [uCoeff, uMode, Nat.cast_zero, U_zero, Polynomial.eval_one, one_mul, angVol,
    mul_comm (angleRatio h _)] using hx

theorem mellin_increment_rigidity {h : ℝ → ℝ} (hm : Measurable h) (hh : MemLp h 2 volume)
    (h0 : (∫ t, bubbleWeight t * h t) = 0)
    (hi : Integrable (cylinderIncrement h) ((volume : Measure ℝ).prod volume))
    (hE : (∫ z, cylinderIncrement h z ∂((volume : Measure ℝ).prod volume)) ≤
      (4/3) * ∫ t, (h t)^2) :
    ∃ b : ℝ, ∀ᵐ θ ∂angVol, angleRatio h θ = b * Real.cos θ := by
  apply angular_rigidity (angle_ratio_memLp hm hh) (angle_mass_zero h0)
    (angle_ratio_integrable hm hi)
  rw [angle_ratio_energy hi, angle_ratio_norm h, mul_left_comm (4/3:ℝ)] at hE
  exact (mul_le_mul_iff_right₀ (show 0 < (2/Real.pi) by positivity)).mp hE

theorem mellin_angular_rigidity {h V : ℝ → ℝ} (hm : Measurable h) (hh : MemLp h 2 volume)
    (h0 : (∫ t, bubbleWeight t * h t) = 0)
    (hK : Integrable (fun z : ℝ×ℝ => cylinderKernel z.1 z.2*(h z.1-h z.2)^2)
      ((volume : Measure ℝ).prod volume))
    (hC : Integrable (fun z : ℝ×ℝ => cylinderKernel z.1 z.2 *
      ((bubbleWeight z.1-bubbleWeight z.2)*((h z.1)^2/bubbleWeight z.1-(h z.2)^2/bubbleWeight z.2)))
        ((volume : Measure ℝ).prod volume))
    (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hGround :
      (∫ z : ℝ×ℝ, cylinderKernel z.1 z.2 *
        ((bubbleWeight z.1-bubbleWeight z.2)*((h z.1)^2/bubbleWeight z.1-(h z.2)^2/bubbleWeight z.2))
        ∂((volume : Measure ℝ).prod volume)) +
      (∫ t : ℝ, (V t+4/3)*(h t)^2) = 0)
    (hEnergy :
      (∫ z : ℝ×ℝ, cylinderKernel z.1 z.2*(h z.1-h z.2)^2 ∂((volume : Measure ℝ).prod volume)) +
      (∫ t : ℝ, V t*(h t)^2) ≤ 0) :
    ∃ b : ℝ, ∀ᵐ θ ∂angVol, angleRatio h θ = b * Real.cos θ := by
  have hW : ∀ t, bubbleWeight t ≠ 0 := fun t => (bubbleWeight_pos t).ne'
  have hi : Integrable (cylinderIncrement h) ((volume : Measure ℝ).prod volume) := by
    apply (hK.sub hC).congr
    filter_upwards with z
    simp only [cylinderIncrement, ← increment_ground (hW _) (hW _), mul_sub, Pi.sub_apply]
  apply mellin_increment_rigidity hm hh h0 hi
  unfold cylinderIncrement
  rw [ground_energy (4/3) hW hK hC hQ hh.integrable_sq hGround]
  linarith only [hEnergy]

end DotSpherical
end
end

section
open MeasureTheory Set

namespace DotSpherical

/-- Pull an almost-everywhere angular degree-one mode back to the Mellin
coordinate. No measurable representative has to be chosen at the angle endpoints. -/
theorem angle_ratio_mode_pullback {h : ℝ → ℝ} (b : ℝ)
    (hmode : ∀ᵐ θ ∂volume.restrict (Ioo (0:ℝ) Real.pi),
      angleRatio h θ = b * Real.cos θ) :
    ∀ᵐ t ∂volume, h t = bubbleWeight t * (b * Real.cos (angle t)) := by
  let D : ℝ → ℝ := fun θ => (angleRatio h θ-b*Real.cos θ)^2
  have he : (fun θ => (Real.sin θ)^2 * D θ) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
    (fun _ => 0) := by
    filter_upwards [hmode] with θ hθ
    simp [D,hθ]
  have hi : IntegrableOn (fun θ => (Real.sin θ)^2 * D θ) (Ioo (0:ℝ) Real.pi) :=
    (integrable_zero _ _ _).congr he.symm
  have ht := (angle_integrable_iff D).mp hi
  have hz : (∫ t : ℝ, (bubbleWeight t)^2 * D (angle t)) = 0 := by
    rw [angle_pairing D, integral_congr_ae he, integral_zero, mul_zero]
  have hNN : ∀ᵐ t ∂volume, 0 ≤ (bubbleWeight t)^2 * D (angle t) := by
    exact Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hNN ht).1 hz
  filter_upwards [hae] with t hzer
  have hD : D (angle t) = 0 :=
    (mul_eq_zero.1 hzer).resolve_left (pow_ne_zero 2 (bubbleWeight_pos t).ne')
  have hf : angleRatio h (angle t) = b*Real.cos (angle t) := by
    unfold D at hD
    apply sub_eq_zero.mp
    by_contra hn
    exact (sq_pos_of_ne_zero hn).ne' hD
  rw [← angle_ratio_eval h t, hf]

end DotSpherical
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

open TF086compact

def groundRow (t u : ℝ) := cylinderKernel t u * (1 - bubbleWeight u / bubbleWeight t)

theorem groundRow_measurable : Measurable (uncurry groundRow) := by
  change Measurable (fun z : ℝ × ℝ => groundRow z.1 z.2)
  unfold groundRow cylinderKernel bubbleWeight polarWeight rim
  fun_prop

theorem rim_exp_bound (t u : ℝ) :
    Real.exp (-|t-u|) * rim (Real.exp t) ≤ rim (Real.exp u) := by
  have h₁ : Real.exp (-|t-u|) * Real.exp t ≤ Real.exp u := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [le_abs_self (t-u)]
  have h₂ : Real.exp (-|t-u|) * Real.exp u ≤ Real.exp t := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [neg_le_abs (t-u)]
  unfold rim
  field_simp
  nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ Real.exp t * Real.exp u by positivity)]

theorem bubbleWeight_le (t : ℝ) : bubbleWeight t ≤ Real.sqrt (2/Real.pi) := by
  have h : rim (Real.exp t) ≤ 1 := by
    rw [← angle_sin]
    exact Real.sin_le_one _
  unfold bubbleWeight polarWeight
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr h))

theorem bubbleWeight_ratio_lower (t u : ℝ) :
    Real.exp (-2*|t-u|) ≤ bubbleWeight u / bubbleWeight t := by
  rw [le_div_iff₀ (bubbleWeight_pos t)]
  apply le_of_sq_le_sq _ (bubbleWeight_pos u).le
  rw [mul_pow, bubbleWeight_sq, bubbleWeight_sq, mul_left_comm]
  gcongr
  calc
    _ ≤ (Real.exp (-|t-u|))^3 * (rim (Real.exp t))^3 := by
      apply mul_le_mul_of_nonneg_right _ (by unfold rim; positivity)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      linarith [abs_nonneg (t-u)]
    _ ≤ (rim (Real.exp u))^3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by unfold rim; positivity) (rim_exp_bound t u) _

theorem groundRow_upper (t u : ℝ) : groundRow t u ≤ ρ (t-u) := by
  have hk : 0 ≤ cylinderKernel t u := K_nonneg _
  unfold groundRow
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (bubbleWeight_ratio_lower t u) 1) hk).trans ?_
  by_cases h : t = u
  · subst u
    simp [ρ]
  have hp : 0 < 1-Real.exp (-2*|t-u|) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith [abs_pos.mpr (sub_ne_zero.mpr h)]
  rw [cylinderKernel, div_mul_cancel₀ _ hp.ne', ρ, Real.exp_le_exp]
  linarith [abs_nonneg (t-u)]

theorem groundRow_bound (t u : ℝ) :
    ‖groundRow t u‖ ≤ (Real.sqrt (2/Real.pi) / bubbleWeight t + 1) * ρ (t-u) := by
  let C := Real.sqrt (2/Real.pi) / bubbleWeight t
  have hp : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) (bubbleWeight_pos t).le
  rw [Real.norm_eq_abs]
  have hρ := ρ_pos (t-u)
  have h₁ : -groundRow t u = (bubbleWeight u / bubbleWeight t) * groundRow u t := by
    rw [groundRow,groundRow,cylinderKernel_swap u t]
    field_simp [(bubbleWeight_pos t).ne', (bubbleWeight_pos u).ne']
    ring
  have h₂ : -groundRow t u ≤ C * ρ (t-u) := by
    rw [h₁, show ρ (t-u) = ρ (u-t) by unfold ρ; rw [abs_sub_comm]]
    refine (mul_le_mul_of_nonneg_left (groundRow_upper u t)
      (div_nonneg (bubbleWeight_pos u).le (bubbleWeight_pos t).le)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (bubbleWeight_le u)
      (bubbleWeight_pos t).le) (ρ_pos _).le
  exact abs_le.mpr ⟨by linarith only [h₂,hρ], by linarith only [groundRow_upper t u, mul_nonneg hp hρ.le]⟩

theorem groundRow_meas (t : ℝ) : Measurable (groundRow t) := by
  unfold groundRow cylinderKernel bubbleWeight polarWeight rim
  fun_prop

theorem groundRow_int (t : ℝ) : Integrable (groundRow t) volume :=
  ((ρ_int.comp_sub_left t).const_mul (Real.sqrt (2/Real.pi) / bubbleWeight t + 1)).mono'
    (groundRow_meas t).aestronglyMeasurable (.of_forall (groundRow_bound t))

theorem groundRow_norm (t : ℝ) :
    (∫ u, ‖groundRow t u‖) ≤ 2 * (∫ u, ρ u) - (∫ u, groundRow t u) := by
  have hr := (ρ_int.comp_sub_left t).const_mul (2:ℝ)
  have hi := groundRow_int t
  have h := integral_mono hi.norm (hr.sub hi) (fun u => by
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [ρ_pos (t-u)], by linarith [groundRow_upper t u]⟩)
  simp only [Pi.sub_apply] at h
  rwa [integral_sub hr hi, integral_const_mul, integral_sub_left_eq_self] at h

def halfGround (h : ℝ → ℝ) (z : ℝ × ℝ) := (h z.1)^2 * groundRow z.1 z.2

theorem halfGround_meas {h : ℝ → ℝ} (hh : MemLp h 2 volume) :
    AEStronglyMeasurable (halfGround h) ν := by
  unfold halfGround
  exact hh.integrable_sq.aestronglyMeasurable.comp_fst.mul
    (show Measurable (fun z : ℝ × ℝ => groundRow z.1 z.2)
       from groundRow_measurable).aestronglyMeasurable

theorem halfGround_int {h V : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hPoint : ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(V t + 4/3)/2) :
    Integrable (halfGround h) ν := by
  have hm := halfGround_meas hh
  refine (integrable_prod_iff hm).mpr ⟨.of_forall (fun t => (groundRow_int t).const_mul ((h t)^2)), ?_⟩
  have hB := (hh.integrable_sq.const_mul (2 * (∫ u, ρ u) + 2/3)).add (hQ.div_const 2)
  refine hB.mono' (hm.norm.integral_prod_right') ?_
  filter_upwards [hPoint] with t ht
  have hi := groundRow_norm t
  rw [ht] at hi
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [halfGround, norm_mul, Real.norm_of_nonneg (sq_nonneg _), integral_const_mul,
    Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (h t))]

def crossGround (h : ℝ → ℝ) (z : ℝ × ℝ) :=
  cylinderKernel z.1 z.2 * ((bubbleWeight z.1-bubbleWeight z.2)*
      ((h z.1)^2/bubbleWeight z.1-(h z.2)^2/bubbleWeight z.2))

theorem crossGround_eq (h : ℝ → ℝ) :
    crossGround h = halfGround h + halfGround h ∘ Prod.swap := by
  ext z
  simp only [crossGround,halfGround,Pi.add_apply,comp_apply,Prod.fst_swap,Prod.snd_swap,groundRow]
  rw [cylinderKernel_swap z.2 z.1]
  field_simp [(bubbleWeight_pos _).ne']
  ring

theorem ground_from_point {h V : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hPoint : ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(V t + 4/3)/2) :
    Integrable (crossGround h) ν ∧
    (∫ z, crossGround h z ∂ν) + (∫ t : ℝ, (V t+4/3)*(h t)^2) = 0 := by
  have hi := halfGround_int hh hQ hPoint
  rw [crossGround_eq]
  refine ⟨hi.add hi.swap, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hi.swap]
  simp only [Function.comp_apply, ν, integral_prod_swap]
  have hI : (∫ z, halfGround h z ∂ν) = (-1/2)*(∫ t : ℝ, (V t+4/3)*(h t)^2) := by
    rw [integral_prod _ hi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hPoint] with t ht
    simp only [halfGround, integral_const_mul, ht]
    ring
  unfold ν at hI
  rw [hI]
  ring

theorem kinetic_eq (h : ℝ → ℝ) :
    E h = fun z : ℝ × ℝ => cylinderKernel z.1 z.2 * (h z.1-h z.2)^2 := by
  ext z
  rw [E, mul_assoc, ← sq]
  rfl

theorem mellin_spherical_mode {h V : ℝ → ℝ}
    (hh : MemLp h 2 volume)
    (h0 : (∫ t, bubbleWeight t * h t) = 0)
    (hK : Integrable (E h) ν)
    (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hPoint : ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(V t + 4/3)/2)
    (hEn : (∫ z, E h z ∂ν) + (∫ t : ℝ, V t*(h t)^2) ≤ 0) :
    ∃ b : ℝ, ∀ᵐ t ∂volume, h t = bubbleWeight t * (b * Real.cos (angle t)) := by
  let g := hh.aestronglyMeasurable.mk h
  have he : h =ᵐ[volume] g := hh.aestronglyMeasurable.ae_eq_mk
  have hg : MemLp g 2 volume := hh.ae_eq he
  have hm : Measurable g := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hE : E h =ᵐ[ν] E g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z hz hz'
    simp only [E,hz,hz']
  have hV : (fun t => V t*(h t)^2) =ᵐ[volume] (fun t => V t*(g t)^2) := by
    filter_upwards [he] with t ht
    rw [ht]
  have h₀ : (∫ t, bubbleWeight t * g t) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [he] with t ht
    rw [ht]
  have hK' := hK.congr hE
  have hQ' := hQ.congr hV
  obtain ⟨hi,hG⟩ := ground_from_point hg hQ' hPoint
  rw [integral_congr_ae hE, integral_congr_ae hV, kinetic_eq g] at hEn
  rw [kinetic_eq g] at hK'
  obtain ⟨b,hb⟩ := mellin_angular_rigidity hm hg h₀ hK' hi hQ' hG hEn
  exact ⟨b,he.trans (angle_ratio_mode_pullback b hb)⟩

theorem mellin_zero {h V ψ : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hψ : StrictAnti ψ)
    (hi : Integrable (fun t => bubbleWeight t * h t) volume)
    (hj : Integrable (fun t => bubbleWeight t * ψ t * h t) volume)
    (h0 : (∫ t, bubbleWeight t * h t) = 0)
    (h1 : (∫ t, bubbleWeight t * ψ t * h t) = 0)
    (hK : Integrable (E h) ν)
    (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hPoint : ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(V t + 4/3)/2)
    (hEn : (∫ z, E h z ∂ν) + (∫ t : ℝ, V t*(h t)^2) ≤ 0) :
    h =ᵐ[volume] (fun _ => 0) := by
  obtain ⟨b,hb⟩ := mellin_spherical_mode hh h0 hK hQ hPoint hEn
  have ha : Antitone (fun t => Real.cos (angle t)) :=
    fun s t hst => Real.strictAntiOn_cos.antitoneOn
      (Ioo_subset_Icc_self (angle_mem s)) (Ioo_subset_Icc_self (angle_mem t))
      (angle_strictMono.monotone hst)
  refine TF086c.exclude_mono bubbleWeight_pos hψ ?_ ?_ hb hi hj h0 h1
  · unfold angle
    fun_prop
  · rcases le_total b 0 with h | h
    · exact .inl fun s t hst => mul_le_mul_of_nonpos_left (ha hst) h
    · exact .inr fun s t hst => mul_le_mul_of_nonneg_left (ha hst) h

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

open TF086compact TF086c

theorem kinetic_shift {h : ℝ → ℝ} (d : ℝ) (hK : Integrable (E h) ν) :
    Integrable (E (fun t => h (t+d))) ν ∧
    (∫ z, E (fun t => h (t+d)) z ∂ν) = ∫ z, E h z ∂ν := by
  let p : ℝ → ℝ := fun t => t+d
  have hp : MeasurePreserving p volume volume := measurePreserving_add_right volume d
  have he : MeasurableEmbedding p := (MeasurableEquiv.addRight d).measurableEmbedding
  have eq : E (fun t => h (t+d)) = E h ∘ Prod.map p p := by
    ext z
    simp only [E,comp_apply,Prod.map_fst,Prod.map_snd,p,add_sub_add_right_eq_sub]
  rw [eq]
  exact ⟨(hp.prod hp).integrable_comp_of_integrable hK,
    (hp.prod hp).integral_comp (he.prodMap he) _⟩

theorem shifted_mellin_zero {h V a ℓ : ℝ → ℝ} {d : ℝ}
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hW : ∀ t, a (t+d) = bubbleWeight t) (hℓ : StrictAnti ℓ)
    (hh : MemLp h 2 volume) (hK : Integrable (E h) ν)
    (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hEn : (∫ z, E h z ∂ν) + (∫ t : ℝ, V t*(h t)^2) ≤ 0)
    (h0 : (∫ t, a t * h t) = 0)
    (h1 : (∫ t, a t * (2 * ℓ t + 1) * h t) = 0)
    (hPoint : ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(V (t+d) + 4/3)/2) :
    h =ᵐ[volume] (fun _ => 0) := by
  let ψ := fun t => 2 * ℓ (t+d) + 1
  have hψ : StrictAnti ψ := by
    intro s t hst
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hℓ (by linarith : s+d<t+d))
      (by norm_num : (0:ℝ)<2)) 1
  have hs : MemLp (fun t => h (t+d)) 2 volume :=
    hh.comp_measurePreserving (measurePreserving_add_right volume d)
  obtain ⟨hKi,hKe⟩ := kinetic_shift d hK
  have hz : (fun t => h (t+d)) =ᵐ[volume] (fun _ => 0) := by
    refine mellin_zero (V := fun t => V (t+d)) hs hψ ?_ ?_ ?_ ?_ hKi
      (hQ.comp_add_right d) hPoint ?_
    · simpa only [hW,Pi.mul_apply] using ((ha.integrable_mul hh).comp_add_right d)
    · simpa only [hW,tangent,ψ,Pi.mul_apply] using
        (((tangent_memLp ha haL).integrable_mul hh).comp_add_right d)
    · simpa only [hW,h0] using integral_add_right_eq_self
        (μ := volume) (fun t => a t * h t) d
    · simpa only [hW,h1,ψ] using integral_add_right_eq_self
        (μ := volume) (fun t => a t * (2 * ℓ t + 1) * h t) d
    · rw [hKe, integral_add_right_eq_self (fun t => V t * (h t)^2)]
      exact hEn
  filter_upwards [(measurePreserving_add_right (volume : Measure ℝ) (-d)).quasiMeasurePreserving.ae hz]
    with t ht
  simpa using ht

theorem shifted_log_eq {a ℓ : ℝ → ℝ} {d c : ℝ}
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t) (t : ℝ) :
    2*ℓ (t+d) = Real.log (2/Real.pi) + 3 * Real.log (rim (Real.exp t)) - 2*c - 3*(t+d) := by
  have h := congrArg Real.log ((congrArg (fun x : ℝ => x^2) (hW t)).trans (bubbleWeight_sq t))
  simp only [hae, Real.log_pow, Real.log_exp, Real.log_mul (show 2/Real.pi ≠ 0 by positivity)
    (show (rim (Real.exp t))^3 ≠ 0 by unfold rim; positivity)] at h
  push_cast at h
  linarith only [h]

theorem shifted_log_anti {a ℓ : ℝ → ℝ} {d c : ℝ}
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t) : StrictAnti ℓ := by
  have hlog (x : ℝ) : Real.log (rim (Real.exp x)) =
      Real.log 2 + x - Real.log (1 + Real.exp x ^ 2) := by
    rw [rim, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  intro s t hst
  have hs := shifted_log_eq hae hW (s-d)
  have ht := shifted_log_eq hae hW (t-d)
  rw [sub_add_cancel,hlog] at hs ht
  have hl : Real.log (1 + Real.exp (s-d)^2) < Real.log (1 + Real.exp (t-d)^2) := by
    apply Real.log_lt_log (by positivity)
    gcongr
  linarith only [hs,ht,hl]

theorem shifted_pot_eq {a ℓ : ℝ → ℝ} {d c : ℝ}
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t) (cM J₀ t : ℝ) :
    pot cM J₀ 0 ℓ (t+d) + 4/3 =
      cM + 2*J₀ + (4/3)*c - (2/3)*Real.log (2/Real.pi) -
        2 * Real.log (rim (Real.exp t)) := by
  unfold pot
  linarith only [shifted_log_eq hae hW t]

theorem shifted_point {a ℓ : ℝ → ℝ} {d c cM J₀ : ℝ}
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t)))
    (hCenter : (∫ u, groundRow 0 u) =
      -(cM + 2*J₀ + (4/3)*c - (2/3)*Real.log (2/Real.pi))/2) :
    ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(pot cM J₀ 0 ℓ (t+d) + 4/3)/2 := by
  filter_upwards [hRow] with t ht
  rw [ht,hCenter,shifted_pot_eq hae hW]
  ring

theorem no_mellin_obstruction {A L H : ℕ → ℝ → ℝ} {a ℓ : ℝ → ℝ}
    {F J τ : ℕ → ℝ} {c cM J₀ d : ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLm : ∀ n, Antitone (L n))
    (hLt : ∀ᵐ t ∂volume, Tendsto (fun n => L n t) atTop (𝓝 (ℓ t)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hF : ∀ n, F n = J n - τ n * (∫ t, (A n t * L n t)^2) / 2)
    (hsharp : ∀ n, J n ≤ J₀)
    (hmax : ∀ n, J₀ - τ n * (∫ t, (a t * ℓ t)^2) / 2 ≤ F n)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hK : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => pot cM (F n) (τ n) (L n) t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) +
      (∫ t, pot cM (F n) (τ n) (L n) t * (H n t)^2) = 0)
    (hm0 : ∀ n, (∫ t, A n t * H n t) = 0)
    (hm1 : ∀ n, (∫ t, A n t * (2 * L n t + 1) * H n t) = 0)
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t)))
    (hCenter : (∫ u, groundRow 0 u) =
      -(cM + 2*J₀ + (4/3)*c - (2/3)*Real.log (2/Real.pi))/2) : False := by
  obtain ⟨h, hh, hn, hi, hj, he, h0, h1⟩ := obstruction hτ ht hA hAL ha haL hAe hae hLm hLt
    hAn hEn han hen hF hsharp hmax hH hN hK hV hT hm0 hm1
  exact hn (shifted_mellin_zero ha haL hW (shifted_log_anti hae hW) hh hi hj he h0 h1
    (shifted_point hae hW hRow hCenter))

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

open TF086compact TF086c

theorem rim_exp_upper (t : ℝ) : rim (Real.exp t) ≤ 2 * Real.exp (-|t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht,Real.exp_neg, rim]
    field_simp
    linarith
  · rw [abs_of_nonpos ht,neg_neg,rim]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg (Real.exp t)])

theorem time_bubble_int : Integrable (fun t => t * (bubbleWeight t)^2) volume := by
  have hm : Measurable (fun t => t * (bubbleWeight t)^2) := by
    unfold bubbleWeight polarWeight rim
    fun_prop
  refine (ρ_int.const_mul ((2/Real.pi)*8)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (bubbleWeight t)), bubbleWeight_sq]
  have hl : |t| ≤ Real.exp (2*|t|) := by linarith [abs_nonneg t, Real.add_one_le_exp (2*|t|)]
  calc
    _ ≤ Real.exp (2*|t|) * ((2/Real.pi) * (2 * Real.exp (-|t|))^3) := by
      have hp : 0 ≤ rim (Real.exp t) := by unfold rim; positivity
      gcongr
      exact rim_exp_upper t
    _ = _ := by
      rw [ρ,mul_pow,← Real.exp_nat_mul]
      calc
        _ = (2/Real.pi) * 8 * (Real.exp (2*|t|) * Real.exp (↑(3:ℕ) * -|t|)) := by ring
        _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf

theorem time_trial_int {a : ℝ → ℝ} {d : ℝ} (ha : MemLp a 2 volume)
    (hW : ∀ t, a (t+d) = bubbleWeight t) :
    Integrable (fun t => t * (a t)^2) volume := by
  refine ((time_bubble_int.comp_sub_right d).add (ha.integrable_sq.const_mul d)).congr ?_
  filter_upwards with t
  simp only [Pi.add_apply, ← hW,sub_add_cancel]
  ring

def groundDefect (c cM J₀ : ℝ) :=
  2 * (∫ u, groundRow 0 u) + (cM + 2*J₀ + (4/3)*c - (2/3)*Real.log (2/Real.pi))

theorem crossGround_bubble : crossGround bubbleWeight = E bubbleWeight := by
  ext z
  rw [kinetic_eq]
  have hs (t : ℝ) : bubbleWeight t ^ 2 / bubbleWeight t = bubbleWeight t := by
    rw [sq, mul_div_cancel_right₀ _ (bubbleWeight_pos t).ne']
  simp only [crossGround, hs]
  ring

theorem row_defect {a ℓ : ℝ → ℝ} {d c : ℝ} (cM J₀ : ℝ)
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t))) :
    ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
       -(pot cM J₀ 0 ℓ (t+d) - groundDefect c cM J₀ + 4/3)/2 := by
  filter_upwards [hRow] with t ht
  rw [ht,groundDefect]
  linarith only [shifted_pot_eq hae hW cM J₀ t]

theorem trial_potential {a ℓ : ℝ → ℝ} {d : ℝ} (cM J₀ D : ℝ)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0) :
    Integrable (fun t => (pot cM J₀ 0 ℓ t - D + 4/3) * (a t)^2) volume ∧
    (∫ t, (pot cM J₀ 0 ℓ t - D + 4/3) * (a t)^2) =
      cM + 2*J₀ - D - 2 * (∫ t, t * (a t)^2) := by
  have he : Integrable (fun t => (a t)^2 * ℓ t) volume := by
    refine (ha.integrable_mul haL).congr ?_
    filter_upwards with t
    simp only [Pi.mul_apply]
    ring
  have h₁ := ha.integrable_sq.const_mul (cM+2*J₀-D)
  have h₂ := (time_trial_int ha hW).const_mul (2:ℝ)
  have h₃ := he.const_mul (4/3:ℝ)
  have h₄ : Integrable (fun t => (cM+2*J₀-D) * (a t)^2 - 2 * (t * (a t)^2)) volume :=
    h₁.sub h₂
  have heq (t : ℝ) : (pot cM J₀ 0 ℓ t - D + 4/3) * (a t)^2 =
      (cM+2*J₀-D) * (a t)^2 - 2 * (t * (a t)^2) - 4/3 * ((a t)^2 * ℓ t) := by
    unfold pot
    ring
  simp only [heq]
  refine ⟨h₄.sub h₃, ?_⟩
  rw [integral_sub h₄ h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
    integral_const_mul, han, hen]
  ring

theorem defect_identity {a ℓ : ℝ → ℝ} {d c : ℝ} (cM J₀ : ℝ)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t))) :
    Integrable (E a) ν ∧ groundDefect c cM J₀ = (∫ z, E a z ∂ν) +
      cM + 2*J₀ - 2 * (∫ t, t * (a t)^2) := by
  let D := groundDefect c cM J₀
  have ha' : MemLp bubbleWeight 2 volume := by
    rw [← funext hW]
    exact ha.comp_measurePreserving (measurePreserving_add_right volume d)
  obtain ⟨hi,he⟩ := trial_potential cM J₀ D ha haL hW han hen
  have hQ : Integrable (fun t => (pot cM J₀ 0 ℓ (t+d)-D) * bubbleWeight t ^ 2) volume := by
    refine ((hi.comp_add_right d).sub (ha'.integrable_sq.const_mul (4/3:ℝ))).congr ?_
    filter_upwards with t
    simp only [Pi.sub_apply,hW]
    ring
  obtain ⟨hk,hg⟩ := ground_from_point ha' hQ (row_defect cM J₀ hae hW hRow)
  rw [crossGround_bubble] at hk hg
  have heq : (fun t => bubbleWeight (t + -d)) = a := by
    ext t
    rw [← hW]
    simp
  obtain ⟨hki,hke⟩ := kinetic_shift (-d) hk
  rw [heq] at hki hke
  have hq := integral_add_right_eq_self (μ := volume)
    (fun t => (pot cM J₀ 0 ℓ t - D + 4/3) * (a t)^2) d
  simp only [hW] at hq
  rw [hq,he, ← hke] at hg
  exact ⟨hki, by change D = _; linarith only [hg]⟩

/-- For an entropy-zero unit Mellin profile, this is the physical trial energy
once the Mellin logarithmic kinetic identity is supplied. -/
def trialValue (cM : ℝ) (a : ℝ → ℝ) :=
  (∫ t, t * (a t)^2) - ((∫ z, E a z ∂ν) + cM)/2

theorem defect_bound {a ℓ : ℝ → ℝ} {d c cM J₀ : ℝ}
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t)))
    (hTrial : trialValue cM a ≤ J₀) :
    0 ≤ groundDefect c cM J₀ := by
  rw [(defect_identity cM J₀ ha haL hae hW han hen hRow).2]
  unfold trialValue at hTrial
  linarith only [hTrial]

theorem shifted_mellin_zero_of_bound {h V a ℓ : ℝ → ℝ} {d D : ℝ}
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hW : ∀ t, a (t+d) = bubbleWeight t) (hℓ : StrictAnti ℓ)
    (hh : MemLp h 2 volume) (hK : Integrable (E h) ν)
    (hQ : Integrable (fun t : ℝ => V t*(h t)^2) volume)
    (hEn : (∫ z, E h z ∂ν) + (∫ t : ℝ, V t*(h t)^2) ≤ 0)
    (h0 : (∫ t, a t * h t) = 0)
    (h1 : (∫ t, a t * (2 * ℓ t + 1) * h t) = 0)
    (hd : 0 ≤ D)
    (hPoint : ∀ᵐ t ∂volume, (∫ u, groundRow t u) = -(V (t+d) - D + 4/3)/2) :
    h =ᵐ[volume] (fun _ => 0) := by
  have hi : Integrable (fun t => (V t - D) * (h t)^2) volume := by
    refine (hQ.sub (hh.integrable_sq.const_mul D)).congr ?_
    filter_upwards with t
    simp only [Pi.sub_apply,sub_mul]
  refine shifted_mellin_zero (V := fun t => V t - D) ha haL hW hℓ hh hK hi ?_ h0 h1 hPoint
  refine le_trans (add_le_add_right (integral_mono hi hQ ?_) _) hEn
  exact fun t => mul_le_mul_of_nonneg_right (sub_le_self _ hd) (sq_nonneg _)


theorem no_mellin_sequence {A L H : ℕ → ℝ → ℝ} {a ℓ : ℝ → ℝ}
    {F J τ : ℕ → ℝ} {c cM J₀ d : ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLm : ∀ n, Antitone (L n))
    (hLt : ∀ᵐ t ∂volume, Tendsto (fun n => L n t) atTop (𝓝 (ℓ t)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hF : ∀ n, F n = J n - τ n * (∫ t, (A n t * L n t)^2) / 2)
    (hsharp : ∀ n, J n ≤ J₀)
    (hmax : ∀ n, J₀ - τ n * (∫ t, (a t * ℓ t)^2) / 2 ≤ F n)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hK : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => pot cM (F n) (τ n) (L n) t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) +
      (∫ t, pot cM (F n) (τ n) (L n) t * (H n t)^2) = 0)
    (hm0 : ∀ n, (∫ t, A n t * H n t) = 0)
    (hm1 : ∀ n, (∫ t, A n t * (2 * L n t + 1) * H n t) = 0)
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t)))
    (hTrial : trialValue cM a ≤ J₀) : False := by
  obtain ⟨h, hh, hn, hi, hj, he, h0, h1⟩ := obstruction hτ ht hA hAL ha haL hAe hae hLm hLt
    hAn hEn han hen hF hsharp hmax hH hN hK hV hT hm0 hm1
  exact hn (shifted_mellin_zero_of_bound ha haL hW (shifted_log_anti hae hW) hh hi hj he h0 h1
    (defect_bound ha haL hae hW han hen hRow hTrial) (row_defect cM J₀ hae hW hRow))

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

open TF086compact TF086c

theorem bubbleWeight_mass : (∫ t, bubbleWeight t ^ 2) = 1 := by
  have hi : (∫ θ, Real.sin θ ^ 2 ∂angVol) = Real.pi/2 := by
    simpa only [uCoeff,uMode,Nat.cast_zero,U_zero,Polynomial.eval_one,one_mul,
      ite_true] using uMode_orthogonal 0 0
  have h := angle_pairing (fun _ => 1)
  simp only [mul_one] at h
  rw [h,hi]
  field_simp [Real.pi_pos.ne']

theorem logBubble_shift {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (t : ℝ) :
    2 * logBubble C R (t + Real.log R) =
      2 * Real.log C - 3*(2*Real.log R + Real.log (1 + Real.exp t ^ 2)) := by
  have hx : R^2 + Real.exp (2 * (t + Real.log R)) = R^2 * (1 + Real.exp t ^ 2) := by
    rw [two_mul,Real.exp_add, Real.exp_add, Real.exp_log hR]
    ring
  unfold logBubble
  rw [hx, Real.log_div hC.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem log_bubbleWeight (t : ℝ) :
    2 * Real.log (bubbleWeight t) = Real.log (2/Real.pi) +
      3*(Real.log 2 + t - Real.log (1 + Real.exp t ^ 2)) := by
  have h := congrArg Real.log (bubbleWeight_sq t)
  rw [Real.log_pow, Real.log_mul (by positivity) (by unfold rim; positivity), Real.log_pow,
    rim,Real.log_div (show 2*Real.exp t ≠ 0 by positivity) (by positivity),Real.log_mul (by norm_num)
    (Real.exp_pos _).ne',Real.log_exp] at h
  norm_num at h
  exact h

theorem bubble_centered {a : ℝ → ℝ} {C R c : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + logBubble C R t))
    (han : (∫ t, (a t)^2) = 1) :
    ∀ t, a (t+Real.log R) = bubbleWeight t := by
  let k := c + Real.log C - 3/2*Real.log R - 1/2*Real.log (2/Real.pi) - 3/2*Real.log 2
  have hmul (t : ℝ) : a (t + Real.log R) = Real.exp k * bubbleWeight t := by
    have hln : c + 3/2*(t+Real.log R) + logBubble C R (t+Real.log R) =
        k + Real.log (bubbleWeight t) := by
      unfold k
      linarith only [logBubble_shift hC hR t, log_bubbleWeight t]
    rw [hae,hln,Real.exp_add,Real.exp_log (bubbleWeight_pos _)]
  have hmass := integral_add_right_eq_self (μ := volume) (fun t => a t ^ 2) (Real.log R)
  simp only [hmul, mul_pow, integral_const_mul, bubbleWeight_mass, mul_one, han] at hmass
  have he : Real.exp k = 1 := by nlinarith [Real.exp_pos k]
  intro t
  rw [hmul,he,one_mul]

private theorem integral_strict_box {f g : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hi : IntegrableOn f (Ioo s t)) (hj : IntegrableOn g (Ioo s t))
    (hlt : ∀ u ∈ Ioo s t, f u < g u) :
    (∫ u in Ioo s t, f u) < (∫ u in Ioo s t, g u) := by
  have h : 0 ≤ᵐ[volume.restrict (Ioo s t)] fun u => g u - f u :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => sub_nonneg.mpr (hlt u hu).le
  have hi' : 0 < ∫ u in Ioo s t, g u - f u := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae h (hj.sub hi)).mpr
    refine lt_of_lt_of_le ((volume.measure_Ioo_pos).mpr hst) (measure_mono ?_)
    intro u hu
    exact ⟨(sub_pos.mpr (hlt u hu)).ne',hu⟩
  rwa [integral_sub hj hi, sub_pos] at hi'

theorem log_limit_of_mass {A L : ℕ → ℝ → ℝ} {a ℓ : ℝ → ℝ} {c : ℝ}
    (hA : ∀ n, MemLp (A n) 2 volume) (ha : MemLp a 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLm : ∀ n, Antitone (L n)) (hℓ : Continuous ℓ)
    (hMass : ∀ s t : ℝ, s < t → Tendsto (fun n => ∫ u in Ioo s t, (A n u)^2)
      atTop (𝓝 (∫ u in Ioo s t, (a u)^2))) (t : ℝ) :
    Tendsto (fun n => L n t) atTop (𝓝 (ℓ t)) := by
  let B := fun b u : ℝ => (Real.exp (c + 3/2*u + b))^2
  have hi (b s t : ℝ) : IntegrableOn (B b) (Ioo s t) := by
    have h : Continuous (B b) := by unfold B; fun_prop
    exact (h.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hB (u : ℝ) : StrictMono (fun b => B b u) := by
    intro x y hxy
    unfold B
    exact pow_lt_pow_left₀ (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨s,v,ht,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hℓ.continuousAt.preimage_mem_nhds (lt_mem_nhds hb))
    have hl : (∫ u in Ioo t v, B b u) < (∫ u in Ioo t v, (a u)^2) := by
      refine integral_strict_box ht.2 (hi _ _ _) ha.integrable_sq.integrableOn ?_
      intro u hu
      rw [hae]
      exact hB u (show b < ℓ u from hv ⟨ht.1.trans hu.1,hu.2⟩)
    filter_upwards [(hMass t v ht.2).eventually (lt_mem_nhds hl)] with n hn
    by_contra! hn'
    exact not_le.mpr hn (setIntegral_mono_on (hA n).integrable_sq.integrableOn
      (hi _ _ _) measurableSet_Ioo (fun u hu => by
        rw [hAe]
        exact (hB u).monotone ((hLm n hu.1.le).trans hn')))
  · intro b hb
    obtain ⟨s,v,ht,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hℓ.continuousAt.preimage_mem_nhds (gt_mem_nhds hb))
    have hl : (∫ u in Ioo s t, (a u)^2) < (∫ u in Ioo s t, B b u) := by
      refine integral_strict_box ht.1 ha.integrable_sq.integrableOn (hi _ _ _) ?_
      intro u hu
      rw [hae]
      exact hB u (show ℓ u < b from hs ⟨hu.1,hu.2.trans ht.2⟩)
    filter_upwards [(hMass s t ht.1).eventually (gt_mem_nhds hl)] with n hn
    by_contra! hn'
    exact not_le.mpr hn (setIntegral_mono_on (hi _ _ _) (hA n).integrable_sq.integrableOn
      measurableSet_Ioo (fun u hu => by
        rw [hAe]
        exact (hB u).monotone (hn'.trans (hLm n hu.2.le))))
theorem no_mass_sequence {A L H : ℕ → ℝ → ℝ} {a ℓ : ℝ → ℝ}
    {F J τ : ℕ → ℝ} {c cM J₀ C R : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hb : ℓ = logBubble C R)
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLm : ∀ n, Antitone (L n))
    (hMass : ∀ s t : ℝ, s < t → Tendsto (fun n => ∫ u in Ioo s t, (A n u)^2)
      atTop (𝓝 (∫ u in Ioo s t, (a u)^2)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (han : (∫ t, (a t)^2) = 1) (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hF : ∀ n, F n = J n - τ n * (∫ t, (A n t * L n t)^2) / 2)
    (hsharp : ∀ n, J n ≤ J₀)
    (hmax : ∀ n, J₀ - τ n * (∫ t, (a t * ℓ t)^2) / 2 ≤ F n)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hK : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => pot cM (F n) (τ n) (L n) t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) +
      (∫ t, pot cM (F n) (τ n) (L n) t * (H n t)^2) = 0)
    (hm0 : ∀ n, (∫ t, A n t * H n t) = 0)
    (hm1 : ∀ n, (∫ t, A n t * (2 * L n t + 1) * H n t) = 0)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t)))
    (hTrial : trialValue cM a ≤ J₀) : False := by
  subst ℓ
  have hc : Continuous (logBubble C R) := by
    unfold logBubble
    fun_prop (disch := intros; positivity)
  have hLt := log_limit_of_mass hA ha hAe hae hLm hc hMass
  exact no_mellin_sequence hτ ht hA hAL ha haL hAe hae hLm (.of_forall hLt)
    hAn hEn han hen hF hsharp hmax hH hN hK hV hT hm0 hm1 (bubble_centered hC hR hae han)
    hRow hTrial

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

open TF082 TF086compact
open TF086transfer (μ near near_nn H_iff adm_iff)

/-- Upper semicontinuity of J itself on the radial M-bounded class. -/
theorem zero_upper {F : ℕ → X → ℝ} {f : X → ℝ} {C κ L : ℝ}
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n)) (hb : ∀ n, M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hg : valid f)
    (hv : Tendsto (fun n => J κ (F n)) atTop (𝓝 L)) : L ≤ J κ f := by
  by_contra! h
  let d := (L - J κ f)/3
  have hd : 0 < d := by unfold d; linarith only [h]
  have hs : 0 < σ := by unfold σ; positivity
  have he (n : ℕ) := ((adm_iff _).mpr (hf n)).1
  have he' := ((adm_iff _).mpr hg).1
  have hH : ∀ᶠ n in atTop, (H f).toReal/(2*σ) - d < (H (F n)).toReal/(2*σ) := by
    have ha : (∫ z, near f f z ∂μ) - d*(2*σ) < ∫ z, near f f z ∂μ :=
      sub_lt_self _ (by positivity)
    filter_upwards [lower_pass (fun n => (he n).2.1) he'.2.1
      (fun n => .of_forall (near_nn (F n))) (near_limit hl) ha] with n hn
    rw [TF086transfer.H_eq he',TF086transfer.H_eq (he n)] at hn
    rw [lt_div_iff₀ (by positivity : 0 < 2*σ),sub_mul,div_mul_cancel₀ _ (by positivity)]
    exact hn
  have hF := (far_limit hf hr hb hl hg).div_const σ
  obtain ⟨n,hn,ha,hb'⟩ := (hH.and
    ((hF.eventually_lt_const (lt_add_of_pos_right _ hd)).and
      (hv.eventually_const_lt (sub_lt_self _ hd)))).exists
  have hd' : d*3 = L - J κ f := by unfold d; ring
  unfold J at hb' hd'
  rw [(hf n).2.2.2.2.1] at hb'
  rw [hg.2.2.2.2.1] at hd'
  linarith only [hn,ha,hb',hd']

theorem sharp_subsequence {F : ℕ → X → ℝ} {τ : ℕ → ℝ} {κ J₀ B : ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hf : ∀ n, valid (F n)) (hr : ∀ n, decreasing (F n))
    (hu : ∀ f, valid f → decreasing f → J κ f ≤ J₀)
    (hl : ∀ n, J₀ - τ n * B/2 ≤ J κ (F n) - τ n * M (F n)/2) :
    ∃ j : ℕ → ℕ, ∃ f : X → ℝ, StrictMono j ∧ valid f ∧ decreasing f ∧ J κ f = J₀ ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => F (j n) x) atTop (𝓝 (f x)) := by
  have hM (n : ℕ) : M (F n) ≤ B :=
    TF086c.penalty_trial (hτ n).1 (hu _ (hf n) (hr n)) (hl n)
  have hMn (n : ℕ) : 0 ≤ M (F n) := integral_nonneg fun _ => sq_nonneg _
  have hB := (hMn 0).trans (hM 0)
  have hJ (n : ℕ) : J₀ - τ n * B/2 ≤ J κ (F n) :=
    (hl n).trans (sub_le_self _ (by have := (hτ n).1; have := hMn n; positivity))
  have hv : Tendsto (fun n => J κ (F n)) atTop (𝓝 J₀) := by
    have h0 := ((ht.mul_const B).div_const 2).const_sub J₀
    rw [zero_mul, zero_div, sub_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hJ
      (fun n => hu _ (hf n) (hr n))
  have hb (n : ℕ) := mass_budget (κ := κ) (L := J₀ - B) (hf n) (t := 1) zero_lt_one
    (by linarith only [hJ n, hM n, mul_le_of_le_one_left hB (hτ n).2])
  obtain ⟨j,f,hj,hg,hf'⟩ := radial_extract hf hr
  have hi := limit_valid (fun n => hf (j n)) (fun n => hr (j n)) (fun n => hM (j n))
    (fun n => (hb (j n)).2) hf' hg
  have he := zero_upper (fun n => hf (j n)) (fun n => hr (j n))
    (fun n => hM (j n)) hf' hi (hv.comp hj.tendsto_atTop)
  exact ⟨j,f,hj,hi,hg,le_antisymm (hu _ hi hg) he,hf'⟩

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical

open TF082 TF086compact

theorem radial_ae_exp {P : ℝ → Prop} (hP : ∀ᵐ x : X3 ∂volume, P ‖x‖) :
    ∀ᵐ t ∂volume, P (Real.exp t) := by
  classical
  let w (r : ℝ) := if P r then (0:ℝ) else 1
  have he : (fun x : X3 => w ‖x‖) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hP] with x hx
    simp [w,hx]
  have hi := (polar3 w).2 ((integrable_zero _ _ _).congr he.symm)
  have hz := (polar3 w).1
  rw [integral_congr_ae he,integral_zero] at hz
  have hw : ∀ t : ℝ, 0 ≤ 4 * Real.pi * Real.exp t ^ 3 * w (Real.exp t) := by
    intro t
    unfold w
    split <;> positivity
  have h := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hw) hi).mp hz.symm
  filter_upwards [h] with t ht
  by_contra hn
  change 4 * Real.pi * Real.exp t ^ 3 * w (Real.exp t) = 0 at ht
  rw [show w (Real.exp t) = 1 by simp [w,hn],mul_one] at ht
  exact (show 0 < 4 * Real.pi * Real.exp t ^ 3 by positivity).ne' ht

theorem radial_log_pass {F : ℕ → X3 → ℝ} {f : X3 → ℝ} {fr : ℕ → ℝ → ℝ}
    {g : ℝ → ℝ} (he : ∀ n, ∀ᵐ x ∂volume, F n x = fr n ‖x‖)
    (he' : ∀ᵐ x ∂volume, f x = g ‖x‖)
    (hp : ∀ r, 0 < r → 0 < g r)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∀ᵐ t ∂volume, Tendsto (fun n => logs (fr n) t) atTop (𝓝 (logs g t)) := by
  have ht : ∀ᵐ t ∂volume, Tendsto (fun n => fr n (Real.exp t)) atTop (𝓝 (g (Real.exp t))) := by
    apply radial_ae_exp (P := fun r => Tendsto (fun n => fr n r) atTop (𝓝 (g r)))
    filter_upwards [ae_all_iff.mpr he, he', hl] with x hx hx' ht
    simpa only [hx,hx'] using ht
  filter_upwards [ht] with t ht'
  exact (Real.continuousAt_log (hp _ (Real.exp_pos t)).ne').tendsto.comp ht'

end DotSpherical
end
end

end Tf086LocalProof
