import Conjectures.Tfc.Tf015.ScaledRows

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace Slide015
variable {a : Parameters} {N : ℕ} {U V : ℝ → ℝ} {r α p β : ℝ}

def quarter (N : ℕ) := volume.real (Metric.ball (0 : Space N) 1)

theorem quarter_pos (N : ℕ) : 0 < quarter N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:Space N) zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem quarter_at (N : ℕ) (hr : 0 < r) :
    volume.real (Metric.ball (0:Space N) r) = r^(N:ℝ) * quarter N := by
  have h := Measure.addHaar_ball_of_pos volume (0:Space N) hr
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _),Real.rpow_natCast,quarter]
    using congrArg ENNReal.toReal h

def seed (N : ℕ) (α r : ℝ) : Profile N := (Metric.ball 0 r).indicator (rieszKernel N α)

theorem seed_int (hN : 1 ≤ N) (hα : 0 < α) (ha : α < N) (r : ℝ) :
    Integrable (seed N α r) volume :=
  (integrable_indicator_iff measurableSet_ball).mpr (rieszKernel_integrableOn_ball hN hα ha r)

theorem seed_pos (hα : 0 < α) (ha : α < N) (r : ℝ) (x : Space N) : 0 ≤ seed N α r x :=
  Set.indicator_nonneg (fun y _ => rieszKernel_nonneg hα ha y) x

theorem seed_scale (ha : α < N) (hr : 0 < r) :
    (∫ y, seed N α r y) = r^α * (∫ y, seed N α 1 y) := by
  have he (y : Space N) : seed N α r y =
      r^(α-(N:ℝ)) * seed N α 1 (r⁻¹ • y) := by
    have hy : ‖r⁻¹ • y‖ = ‖y‖/r := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_eq_mul_inv,mul_comm]
    have hb : r⁻¹ • y ∈ Metric.ball (0:Space N) 1 ↔ y ∈ Metric.ball (0:Space N) r := by
      simp only [Metric.mem_ball,dist_zero_right,hy,div_lt_one hr]
    unfold seed
    by_cases h : y ∈ Metric.ball (0:Space N) r
    · rw [indicator_of_mem h,indicator_of_mem (hb.mpr h),rieszKernel_eq_norm_rpow ha]
      dsimp only
      rw [hy,mul_left_comm (r^_),
        ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']
    · rw [indicator_of_notMem h,indicator_of_notMem (mt hb.mp h),mul_zero]
  rw [show (∫ y, seed N α r y) = ∫ y, r^(α-(N:ℝ)) * seed N α 1 (r⁻¹ • y) from
      integral_congr_ae (Eventually.of_forall he),integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,finrank_euclideanSpace_fin,
    smul_eq_mul,← Real.rpow_natCast,← mul_assoc,← Real.rpow_add hr,sub_add_cancel]

def total (a : Parameters) (U : ℝ → ℝ) := ∫ y : Space a.N, U ‖y‖ ^ a.p

theorem total_bound (ha : a.IsAdmissible) (h : Full a U V) (hr : 0 < r) :
    (U r)^a.p * r^(a.N:ℝ) ≤ total a U / quarter a.N := by
  have hi : IntegrableOn (fun _ : Space a.N => (U r)^a.p) (Metric.ball 0 r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hm : (∫ _y in Metric.ball (0:Space a.N) r, U r ^ a.p) ≤ total a U := by
    refine le_trans (setIntegral_mono_on hi h.L1.integrableOn measurableSet_ball
      (fun y hy => ?_)) (setIntegral_le_integral h.L1 ?_)
    · have hy' : ‖y‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hy
      exact Real.rpow_le_rpow (h.pos r hr.le).le
        (h.anti (mem_Ici.mpr (norm_nonneg y)) hr.le hy').le ha.p_pos.le
    · exact Eventually.of_forall fun y => Real.rpow_nonneg (h.pos _ (norm_nonneg y)).le _
  rw [setIntegral_const,smul_eq_mul,quarter_at _ hr] at hm
  rw [le_div_iff₀ (quarter_pos _)]
  linarith only [hm]

theorem row_int (ha : a.IsAdmissible) (_hα : 2 < a.alpha) (_hp : a.p < 2)
    (h : Full a U V) (τ : ℝ) (x : Space a.N) :
    Integrable (fun y : Space a.N => rieszKernel a.N a.alpha (x-y) *
      (U (Real.exp τ*‖y‖))^a.p) volume := by
  have hτ := Real.exp_pos τ
  have hi : Integrable (fun y : Space a.N =>
      (U (Real.exp τ*‖y‖))^a.p) volume := by
    have hc := (integrable_comp_smul_iff volume _ hτ.ne').mpr h.L1
    simpa only [Function.comp_def,norm_smul,Real.norm_of_nonneg hτ.le] using hc
  apply PotentialRegularity.densityPotential_row_integrable ha.1 ha.alpha_pos ha.alpha_lt_N hi
  refine ⟨1,zero_lt_one,(U 0)^a.p,Real.rpow_nonneg (h.pos 0 (mem_Ici.mpr le_rfl)).le _,?_⟩
  filter_upwards [] with y _
  have hy := mul_nonneg hτ.le (norm_nonneg y)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.pos _ hy).le _)]
  exact Real.rpow_le_rpow (h.pos _ hy).le (h.anti.antitoneOn (mem_Ici.mpr le_rfl) hy hy) ha.p_pos.le

end Slide015
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace Slide015
variable {a : Parameters} {N : ℕ} {U V : ℝ → ℝ} {r α p β : ℝ}

theorem split_row (ha : a.IsAdmissible) (h : Full a U V) {x : Space a.N}
    (hr : 0 < r) (hx : ‖x‖=2*r) (y : Space a.N) :
    rieszKernel a.N a.alpha (x-y) * (U ‖y‖)^a.p ≤
      rieszConstant a.N a.alpha * r^(a.alpha-(a.N:ℝ)) * (U ‖y‖)^a.p +
      seed a.N a.alpha r (x-y) * (U r)^a.p := by
  have hu := (h.pos _ (norm_nonneg y)).le
  have hs := Real.rpow_nonneg hu a.p
  by_cases hxy : ‖x-y‖ < r
  · have hy : r ≤ ‖y‖ := by linarith only [hx,hxy,norm_sub_norm_le x y]
    have hk := h.anti.antitoneOn hr.le (norm_nonneg y) hy
    have hc := (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hr.le _)) hs) ?_
    rw [seed,indicator_of_mem (show x-y ∈ Metric.ball (0:Space a.N) r by
      simpa only [Metric.mem_ball,dist_zero_right] using hxy)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hk ha.p_pos.le)
      (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (seed_pos ha.alpha_pos ha.alpha_lt_N _ _)
      (Real.rpow_nonneg (h.pos _ hr.le).le _))
    rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (le_of_not_gt hxy) (sub_nonpos.mpr ha.alpha_lt_N.le))
      (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le) hs

def amplitude (a : Parameters) (U : ℝ → ℝ) : ℝ :=
  (rieszConstant a.N a.alpha * total a U +
    total a U / quarter a.N * (∫ y, seed a.N a.alpha 1 y))

set_option maxHeartbeats 650000 in
theorem potential_bound (ha : a.IsAdmissible) (h : Full a U V) {x : Space a.N}
    (hr : 0 < r) (hx : ‖x‖=2*r) : V ‖x‖ ≤ amplitude a U * r^(a.alpha-(a.N:ℝ)) := by
  have hi := h.L1.const_mul (rieszConstant a.N a.alpha * r^(a.alpha-(a.N:ℝ)))
  have hj : Integrable (fun y => seed a.N a.alpha r (x-y)) volume :=
    (seed_int ha.1 ha.alpha_pos ha.alpha_lt_N r).comp_sub_left x
  have hle := integral_mono (h.row x) (hi.add (hj.mul_const ((U r)^a.p)))
    (fun y => split_row ha h hr hx y)
  simp only [Pi.add_apply] at hle
  rw [integral_add hi (hj.mul_const _),integral_const_mul,integral_mul_const,
    integral_sub_left_eq_self _ volume x,seed_scale ha.alpha_lt_N hr] at hle
  have hs : 0 ≤ ∫ y, seed a.N a.alpha 1 y :=
    integral_nonneg (seed_pos ha.alpha_pos ha.alpha_lt_N _)
  rw [h.potential]
  refine hle.trans ?_
  change rieszConstant a.N a.alpha * r^(a.alpha-(a.N:ℝ)) * total a U +
    (r^a.alpha * (∫ y, seed a.N a.alpha 1 y))*U r^a.p ≤ _
  calc
    _ = (rieszConstant a.N a.alpha * total a U +
        (U r)^a.p * r^(a.N:ℝ) * (∫ y, seed a.N a.alpha 1 y))*r^(a.alpha-(a.N:ℝ)) := by
      rw [show r^a.alpha = r^(a.N:ℝ)*r^(a.alpha-(a.N:ℝ)) by
        rw [← Real.rpow_add hr,add_sub_cancel]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (total_bound ha h hr) hs))
      (Real.rpow_nonneg hr.le _)

theorem amplitude_nn (ha : a.IsAdmissible) (h : Full a U V) : 0 ≤ amplitude a U := by
  have ht : 0 ≤ total a U := integral_nonneg fun y =>
    Real.rpow_nonneg (h.pos _ (norm_nonneg y)).le _
  have hs : 0 ≤ ∫ y, seed a.N a.alpha 1 y :=
    integral_nonneg (seed_pos ha.alpha_pos ha.alpha_lt_N _)
  exact add_nonneg (mul_nonneg (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le ht)
    (mul_nonneg (div_nonneg ht (quarter_pos _).le) hs)

def exponent (a : Parameters) := ((a.N:ℝ)-a.alpha)* (a.p/(2-a.p))

theorem exponent_gain (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) :
    (a.N:ℝ)+2 < exponent a := by
  have hs := (div_lt_iff₀ ha.N_pos_real).mp ha.2.2.2.1
  have h : 0 < 2-a.p := sub_pos.mpr hp
  rw [exponent,← mul_div_assoc,lt_div_iff₀ h]
  nlinarith only [mul_pos (sub_pos.mpr hα) h,hs]

theorem density_bound (ha : a.IsAdmissible) (hp : a.p < 2) (h : Full a U V)
    (τ : ℝ) {x : Space a.N} (hx : 0 < ‖x‖) :
    (U (Real.exp τ * ‖x‖)) ^ a.p ≤
      (amplitude a U * (Real.exp τ/2)^(a.alpha-(a.N:ℝ)))^(a.p/(2-a.p)) *
        ‖x‖^(-exponent a) := by
  let r := Real.exp τ/2*‖x‖
  have hr : 0 < r := by unfold r;positivity
  have hτ := Real.exp_pos τ
  have hs := mul_pos hτ hx
  let y := Real.exp τ • x
  have hy : ‖y‖=Real.exp τ*‖x‖ := by unfold y;rw [norm_smul,
    Real.norm_of_nonneg hτ.le]
  have hi := potential_bound ha h (x:=y) hr (by rw [hy];unfold r;ring)
  rw [hy,h.law _ hs.le] at hi
  have hu := h.pos _ hs.le
  have hq := div_pos ha.p_pos (sub_pos.mpr hp)
  have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg hu.le _)
    ((le_add_of_nonneg_right (Real.rpow_nonneg hu.le (a.q-a.p))).trans hi) hq.le
  rw [← Real.rpow_mul hu.le,mul_div_cancel₀ _ (sub_pos.mpr hp).ne'] at h₁
  refine h₁.trans_eq ?_
  unfold r
  rw [Real.mul_rpow (half_pos hτ).le hx.le,← mul_assoc,
    Real.mul_rpow (mul_nonneg (amplitude_nn ha h) (Real.rpow_nonneg (half_pos hτ).le _))
      (Real.rpow_nonneg hx.le _),← Real.rpow_mul hx.le,exponent,← neg_mul,neg_sub]

end Slide015
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
open scoped ENNReal NNReal
noncomputable section
namespace Slide015
variable {a : Parameters} {N : ℕ} {U V : ℝ → ℝ} {r α p β : ℝ}

def outerCap (β : ℝ) (y : Space N) :=
  (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)) ‖y‖

theorem outerCap_int (hN : 1 ≤ N) (hb : (N:ℝ) < β) :
    Integrable (outerCap (N:=N) β) volume := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  apply (integrable_fun_norm_addHaar (f := (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)))
    (volume : Measure (Space N))).mpr
  rw [finrank_euclideanSpace_fin]
  have hi : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1-β)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hi' := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  refine hi'.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp only [smul_eq_mul]
  by_cases h : y ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,← Real.rpow_natCast,
      ← Real.rpow_add (mem_Ioi.mp hy), Nat.cast_sub hN,Nat.cast_one,sub_eq_add_neg _ β]
  · simp only [indicator_of_notMem h,mul_zero]

theorem moment_integrable (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2)
    (h : Full a U V) (τ : ℝ) :
    Integrable (fun y : Space a.N => (1+‖y‖^2)*(U (Real.exp τ*‖y‖))^a.p) volume := by
  let f := fun y : Space a.N => (U (Real.exp τ*‖y‖))^a.p
  let C := (amplitude a U * (Real.exp τ/2)^(a.alpha-(a.N:ℝ)))^(a.p/(2-a.p))
  let β := exponent a - 2
  have hc : 0 ≤ C := Real.rpow_nonneg (mul_nonneg (amplitude_nn ha h)
    (Real.rpow_nonneg (half_pos (Real.exp_pos τ)).le _)) _
  have hg : (a.N:ℝ) < β := lt_sub_iff_add_lt.mpr (exponent_gain ha hα hp)
  have hτ := Real.exp_pos τ
  have hi : Integrable f volume := by
    have h' := (integrable_comp_smul_iff volume _ hτ.ne').mpr h.L1
    simpa only [f,Function.comp_def,norm_smul,Real.norm_of_nonneg hτ.le] using h'
  have hm : Measurable (fun y : Space a.N => (1+‖y‖^2)*(U (Real.exp τ*‖y‖))^a.p) :=
    (measurable_const.add (measurable_norm.pow_const (2:ℕ))).mul
      ((h.bounded.comp (measurable_const.mul measurable_norm)).pow_const _)
  refine ((hi.const_mul 2).add ((outerCap_int ha.1 hg).const_mul (2*C))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [] with y
  have hf : 0 ≤ f y := Real.rpow_nonneg (h.pos _ (mul_nonneg hτ.le (norm_nonneg y))).le _
  change ‖(1+‖y‖^2)*f y‖ ≤ 2*f y + (2*C)*outerCap β y
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) hf)]
  rcases le_or_gt ‖y‖ 1 with hy|hy
  · rw [outerCap,indicator_of_notMem (not_lt.mpr hy : ‖y‖ ∉ Ioi (1:ℝ)),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg y]) hf
  · have hy0 := zero_lt_one.trans hy
    rw [outerCap,indicator_of_mem (mem_Ioi.mpr hy)]
    apply le_add_of_nonneg_of_le (mul_nonneg zero_le_two hf)
    calc
      _ ≤ 2*‖y‖^2 * (C*‖y‖^(-exponent a)) :=
        mul_le_mul (by nlinarith) (density_bound ha hp h τ hy0) hf (by positivity)
      _ = _ := by
        rw [show -β = (2:ℝ) + (-exponent a) by unfold β;ring,Real.rpow_add hy0,
          Real.rpow_two]
        ring

end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

variable {e : X N}

lemma cosine_second (hN : 1 ≤ N) (he : ‖e‖ = 1) :
    (∫ θ, cosine e θ ^ 2 ∂σ N) = (σ N).real univ / N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hi : Integrable (fun θ => cosine e θ ^ 2) (σ N) := integrable_sphere ((cosine_cont e).pow 2)
  have hpart := spherical_parts he (by norm_num : |(1:ℝ)/2| < 1) (-1)
  have heq : G e (-1) (1/2) = -(∫ θ, cosine e θ^2 ∂σ N) := by
    have h₁ : Integrable (cosine e) (σ N) := integrable_sphere (cosine_cont e)
    have h₀ : (∫ θ, cosine e θ ∂σ N) = 0 := by
      simpa [G,den] using G_zero e 1
    calc
      _ = ∫ θ, (5/4)*cosine e θ - cosine e θ^2 ∂σ N := by
        apply integral_congr_ae
        filter_upwards with θ
        simp only [den,neg_neg,Real.rpow_one]
        ring
      _ = _ := by rw [integral_sub (h₁.const_mul _) hi,integral_const_mul,h₀]; ring
  rw [heq] at hpart
  simp only [neg_neg,sub_self,Real.rpow_zero,mul_one] at hpart
  rw [integral_sub (integrable_const _) hi,integral_const,smul_eq_mul] at hpart
  rw [eq_div_iff hn.ne']
  linarith

lemma deriv_origin (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) :
    HasDerivAt (G e b) (2*b*((σ N).real univ/N)) 0 := by
  have hd := derive_weight he (by norm_num : |(0:ℝ)| < 1) (p:=fun z => z)
    continuous_id b
  have heq : moment e b 0 (fun z => z * (2*b*(z-0))) = 2*b*((σ N).real univ/N) := by
    rw [← cosine_second hN he,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    simp only [den,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero, add_zero,Real.one_rpow,mul_one]
    ring
  rw [heq] at hd
  exact hd

def deepCoeff (N : ℕ) (b : ℝ) := 2*b*((N:ℝ)-2-2*b)/N

lemma deep_pos (hN : 1 ≤ N) (hb : 0 < b) (hg : 2+2*b < (N:ℝ)) : 0 < deepCoeff N b :=
  div_pos (mul_pos (mul_pos (by norm_num) hb) (by linarith)) (Nat.cast_pos.mpr hN)

lemma deep_limit (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) :
    Tendsto (fun r : ℝ => depth N b (F e b) (G e b) r / r^2)
      (𝓝[≠] 0) (𝓝 (deepCoeff N b)) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hm := sphere_mass hN
  have hf : Tendsto (F e b) (𝓝[≠] 0) (𝓝 ((σ N).real univ)) := by
    obtain ⟨_,_,hf,_⟩ := actual_system he (by norm_num : |(0:ℝ)| < 1) b
    rw [← F_zero e b]
    exact hf.continuousAt.continuousWithinAt
  have hg : Tendsto (fun r => G e b r/r) (𝓝[≠] 0) (𝓝 (2*b*((σ N).real univ/N))) := by
    have hh := (deriv_origin hN he b).tendsto_slope
    apply hh.congr'
    filter_upwards with r
    rw [slope_def_field,G_zero,sub_zero,sub_zero]
  have hi : Tendsto (fun r : ℝ => 1-r^2) (𝓝[≠] 0) (𝓝 (1:ℝ)) := by
    have hc : Continuous (fun r : ℝ => 1-r^2) := by fun_prop
    simpa using hc.continuousWithinAt (x:=0) (s:={(0:ℝ)}ᶜ) |>.tendsto
  have ht := (((hg.div hf hm.ne').const_mul (2*((N:ℝ)-b-1))).sub_const (2*b)).div hi one_ne_zero
  rw [show (2*((N:ℝ)-b-1)*(2*b*((σ N).real univ/N)/(σ N).real univ)-2*b)/1 =
      deepCoeff N b by unfold deepCoeff;field_simp;ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := hr
  change (2*((N:ℝ)-b-1)*(G e b r/r / F e b r)-2*b)/(1-r^2) = _
  unfold depth ramp
  field_simp

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal RealInnerProductSpace
namespace TF016Angular
variable {N : ℕ} {b r s t : ℝ}

variable {e : X N}

def tip (W : ℝ → ℝ) (x : ℝ) := -(deriv W x)/(Real.exp x)^2

lemma wing_turn (e : X N) (b x : ℝ) :
    Real.exp (2*b*x) * wing e b x = wing e b (-x) := by
  rw [wing,wing,abs_neg,← Real.exp_add]
  congr 1
  ring

lemma tip_limit (hN : 1 ≤ N) (he : ‖e‖ = 1) (b : ℝ) :
    Tendsto (tip (wing e b)) atBot (𝓝 ((σ N).real univ * deepCoeff N b)) := by
  have ht : Tendsto Real.exp atBot (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot,Eventually.of_forall fun x => (Real.exp_pos x).ne'⟩
  apply ((wing_bot hN he b).1.mul ((deep_limit hN he b).comp ht)).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  simp only [Function.comp_apply,tip,(wing_deriv hN he b hx.ne).deriv,
    wingSlope,ite_eq_left hx]
  ring

lemma tip_bound {W : ℝ → ℝ} (H : Blade W) {m : ℝ}
    (ht : Tendsto (tip W) atBot (𝓝 m)) : ∃ C : ℝ, 0 < C ∧ ∀ x, |tip W x| ≤ C := by
  obtain ⟨T,hT⟩ := eventually_atBot.mp (ht.abs.eventually_lt_const
    (show |m| < |m|+1 by linarith))
  obtain ⟨M,hM,_,hL⟩ := H.size
  refine ⟨max (|m|+1) (M/(Real.exp T)^2),by positivity,?_⟩
  intro x
  rcases le_total x T with h|h
  · exact (hT x h).le.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hd := norm_deriv_le_of_lipschitz (x₀:=x) hL
  rw [Real.coe_nnabs,abs_of_pos hM,Real.norm_eq_abs] at hd
  rw [tip,abs_div,abs_neg,abs_pow,abs_of_pos (Real.exp_pos x)]
  exact (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left hM.le (sq_pos_of_pos (Real.exp_pos _))
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _))

end TF016Angular
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

def mass (N : ℕ) (f : Ray → ℝ) := ∫ r, f r ∂μ N
def quad (N : ℕ) (f : Ray → ℝ) := ∫ r, r.1^2*f r ∂μ N
def output (N : ℕ) (W : ℝ → ℝ) (f : Ray → ℝ) (x : ℝ) :=
  ∫ r, W (axis r-x)*f r ∂μ N

lemma output_limit {f : Ray → ℝ} (hi : Integrable f (μ N))
    {m : ℝ} (hW : Measurable W) (hL : Tendsto W atBot (𝓝 m))
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ x, |W x| ≤ C) :
    Tendsto (output N W f) atTop (𝓝 (m*mass N f)) := by
  obtain ⟨C,hC,hB⟩ := hB
  let H := fun x r => W (axis r-x)*f r
  have hm (x : ℝ) : AEStronglyMeasurable (H x) (μ N) := by
    have ha : Measurable axis := measurable_subtype_coe.log
    exact (hW.comp (ha.sub measurable_const)).aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hh (x : ℝ) : ∀ᵐ r ∂μ N, ‖H x r‖ ≤ C*‖f r‖ := by
    filter_upwards with r
    dsimp only [H]
    rw [norm_mul,Real.norm_eq_abs (W _)]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hlim : ∀ᵐ r ∂μ N, Tendsto (fun x => H x r) atTop (𝓝 (m*f r)) := by
    filter_upwards with r
    have ht : Tendsto (fun x => axis r-x) atTop atBot := by
      simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop (axis r)
        (tendsto_neg_atTop_atBot (G:=ℝ))
    exact (hL.comp ht).mul_const (f r)
  unfold mass
  rw [← integral_const_mul]
  exact tendsto_integral_filter_of_dominated_convergence
    (F:=H) (f:=fun r => m*f r) (l:=atTop) (fun r => C*‖f r‖)
    (Eventually.of_forall hm) (Eventually.of_forall hh) (hi.norm.const_mul C) hlim

lemma output_deriv {f : Ray → ℝ} (B : Blade W) (hf : Integrable f (μ N)) (x : ℝ) :
    HasDerivAt (output N W f) (∫ r, -(deriv W (axis r-x))*f r ∂μ N) x := by
  obtain ⟨M,hM,hB,hL⟩ := B.size
  let P := fun (x : ℝ) (r : Ray) => W (axis r-x)*f r
  let D := fun r => -(deriv W (axis r-x))*f r
  have hz : Measurable axis := measurable_subtype_coe.log
  have hm (x : ℝ) : AEStronglyMeasurable (P x) (μ N) :=
    (B.cts.measurable.comp (hz.sub measurable_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hd : AEStronglyMeasurable D (μ N) :=
    ((measurable_deriv W).comp (hz.sub measurable_const)).neg.aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hi : Integrable (P x) (μ N) := by
    apply (hf.norm.const_mul M).mono' (hm _)
    filter_upwards with r
    dsimp only [P]
    rw [norm_mul,Real.norm_eq_abs (W _),abs_of_pos (B.pos _)]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hlip (r : Ray) : LipschitzWith (Real.nnabs (M*‖f r‖)) (fun t => P t r) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have ha := hL.dist_le_mul (axis r-s) (axis r-t)
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm t s,
      Real.coe_nnabs,abs_of_pos hM] at ha
    change dist (W (axis r-s)*f r) (W (axis r-t)*f r) ≤ _
    rw [Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg hM.le (norm_nonneg (f r))),Real.norm_eq_abs,mul_right_comm M]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hdd : ∀ᵐ r ∂μ N, HasDerivAt (fun t => P t r) (D r) x := by
    filter_upwards [ray_ae N x] with r hr
    have h := (B.dif (axis r-x) (sub_ne_zero.mpr hr)).comp_of_eq x
      ((hasDerivAt_id' x).const_sub (axis r)) rfl
    rw [mul_neg_one] at h
    exact h.mul_const (f r)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (F:=P) (bound:=fun r => M*‖f r‖) univ_mem
    (Eventually.of_forall hm) hi hd
    (Eventually.of_forall fun r => (hlip r).lipschitzOnWith) (hf.norm.const_mul M) hdd).2

lemma output_rate {f : Ray → ℝ} (B : Blade W) (hf : Integrable f (μ N))
    (hq : Integrable (fun r => r.1^2*f r) (μ N))
    {m : ℝ} (ht : Tendsto (tip W) atBot (𝓝 m)) :
    Tendsto (fun x => (Real.exp x)^2 * deriv (output N W f) x) atTop (𝓝 (m*quad N f)) := by
  have hm : Measurable (tip W) :=
    (measurable_deriv W).neg.div (Real.continuous_exp.measurable.pow_const _)
  have hl := output_limit hq hm ht (tip_bound B ht)
  apply hl.congr
  intro x
  rw [(output_deriv B hf x).deriv,output,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [tip,Real.exp_sub,axis,Real.exp_log r.2.out]
  have hr := r.2.out
  field_simp

end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

namespace Full

variable (h : Full a U V)

include h

lemma nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ U r := (h.pos _ hr).le

lemma shift_int (τ : ℝ) (x : Space a.N) :
    Integrable (Slide016.row a.N a.alpha (srcU a.p U τ) x) volume := by
  have ht := Real.exp_pos τ
  let q := (Real.exp τ)^(a.alpha-(a.N:ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos ht _
  have hi := (h.row (Real.exp τ • x)).comp_smul ht.ne'
  refine (hi.const_mul q⁻¹).congr (Eventually.of_forall fun y => ?_)
  simp only [← smul_sub,rieszKernel_smul _ ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    Slide016.row,srcU,mul_assoc]
  exact inv_mul_cancel_left₀ hq.ne' _

lemma load_int (ha : a.IsAdmissible) (τ : ℝ) :
    Integrable (loadR a.N a.alpha (srcU a.p U τ)) (μ a.N) := by
  have hi := (polar ha.1 (h.shift_int τ 0)).1
  have he : ringInt a.N (Slide016.row a.N a.alpha (srcU a.p U τ) 0) =
      fun r => (σ a.N).real univ * loadR a.N a.alpha (srcU a.p U τ) r :=
    funext (ring_zero ha.alpha_lt_N _)
  rw [he] at hi
  exact (hi.const_mul ((σ a.N).real univ)⁻¹).congr (Eventually.of_forall fun _ =>
    inv_mul_cancel_left₀ (sphere_mass ha.1).ne' _)

lemma load_nn (ha : a.IsAdmissible) (τ : ℝ) (r : Ray) :
    0 ≤ loadR a.N a.alpha (srcU a.p U τ) r :=
  mul_nonneg (mul_nonneg (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
    (Real.rpow_nonneg r.2.out.le _))
    (Real.rpow_nonneg (h.nn _ (mul_nonneg (Real.exp_pos _).le r.2.out.le)) _)

lemma scaled {e : Space a.N} (he : ‖e‖ = 1) (τ x : ℝ) :
    (∫ y, Slide016.row a.N a.alpha (srcU a.p U τ) (Real.exp x • e) y) =
      Real.exp (-(a.alpha*τ)) * portal V (x+τ) := by
  let f := fun y : Space a.N => rieszKernel a.N a.alpha (Real.exp τ • (Real.exp x • e) - y)
    * (U ‖y‖)^a.p
  have ht := Real.exp_pos τ
  have heq (y : Space a.N) :
      f (Real.exp τ • y) =
        (Real.exp τ)^(a.alpha-(a.N:ℝ))*Slide016.row a.N a.alpha (srcU a.p U τ) (Real.exp x • e) y := by
    unfold f srcU Slide016.row
    rw [← smul_sub,rieszKernel_smul _ ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_assoc]
  have hz : (∫ y, f y) = portal V (x+τ) := by
    have h' := h.potential (Real.exp τ • (Real.exp x • e))
    rw [norm_smul,norm_smul,he,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,
      abs_of_pos (Real.exp_pos _),← Real.exp_add,add_comm τ x] at h'
    exact h'.symm
  have hi := Measure.integral_comp_smul volume f (Real.exp τ)
  simp_rw [heq] at hi
  rw [finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos ht _)),smul_eq_mul,hz,
    integral_const_mul] at hi
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos ht (a.alpha-(a.N:ℝ))).ne'
  rw [hi,← mul_assoc,Real.rpow_sub ht,Real.rpow_natCast,← Real.exp_mul,Real.exp_neg,
    mul_comm a.alpha τ]
  field_simp

lemma integral_repr (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1) (τ x : ℝ) :
    let H := fun r => wing e (((a.N:ℝ)-a.alpha)/2) (x-axis r) *
      loadR a.N a.alpha (srcU a.p U τ) r
    Integrable H (μ a.N) ∧ (∫ r, H r ∂μ a.N) =
      Real.exp (-(a.alpha*τ)) * portal V (x+τ) := by
  obtain ⟨hi,heq⟩ := polar ha.1 (h.shift_int τ (Real.exp x • e))
  have he' := (ray_ae a.N x).mono
    (fun r hr => ring_mean ha.1 ha.alpha_lt_N he (srcU a.p U τ) x r hr)
  exact ⟨hi.congr he', (integral_congr_ae he').symm.trans (heq.symm.trans (h.scaled he τ x))⟩


lemma portal_pos (x : ℝ) : 0 < portal V x := h.vpos _ (Real.exp_pos x).le

lemma portal_bot : Tendsto (portal V) atBot (𝓝 (V 0)) :=
  (h.cts 0 (mem_Ici.mpr le_rfl)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot,Eventually.of_forall fun x => (Real.exp_pos x).le⟩)

lemma trace_bot : Tendsto (traceV V) atBot (𝓝 (Real.log (V 0))) :=
  h.portal_bot.log (h.vpos 0 (mem_Ici.mpr le_rfl)).ne'

lemma trace_top (x : ℝ) : traceV V x ≤ Real.log (V 0) :=
  Real.log_le_log (h.portal_pos x) (h.vanti.antitoneOn (mem_Ici.mpr le_rfl) (Real.exp_pos x).le (Real.exp_pos x).le)

lemma trace_reg (ha : a.IsAdmissible) (hα : 2 < a.alpha) : SmoothDown (traceV V) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have hb := blade hN he (by linarith [ha.alpha_lt_N] : 0 < ((a.N:ℝ)-a.alpha)/2) (by linarith)
  refine SmoothDown.log ?_ h.portal_pos (h.vpos 0 (mem_Ici.mpr le_rfl)) h.portal_bot
  apply blade_regularity hb (h.load_int ha 0) (h.load_nn ha 0)
    (fun x => (h.integral_repr ha he 0 x).1) _ h.portal_pos
  intro x
  simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul,add_zero] using (h.integral_repr ha he 0 x).2


end Full

lemma diff_sign {τ c x : ℝ} (h : Full a U V) (g : Full a G W) :
    let H := Real.exp (-(a.alpha*τ))*portal W (x+τ) - Real.exp (c-a.alpha*τ)*portal V x
    (diff V W τ x < c → H < 0) ∧ (c < diff V W τ x → 0 < H) := by
  dsimp only
  have he : Real.exp (diff V W τ x) = portal W (x+τ)/portal V x :=
    log_diff _ _ (g.portal_pos _) (h.portal_pos _)
  rw [Real.exp_sub,Real.exp_neg]
  constructor
  · intro hi
    have ht := Real.exp_lt_exp.mpr hi
    rw [he,div_lt_iff₀ (h.portal_pos x)] at ht
    apply sub_neg.mpr
    field_simp
    exact ht
  · intro hi
    have ht := Real.exp_lt_exp.mpr hi
    rw [he,lt_div_iff₀ (h.portal_pos x)] at ht
    apply sub_pos.mpr
    field_simp
    exact ht

lemma bad_input (ha : a.IsAdmissible) (hα : 2 < a.alpha)
    (h : Full a U V) (g : Full a G W) {τ : ℝ} (hs : ¬ Steady V W τ) :
    ∃ d x y : ℝ, 0 < d ∧ d < Real.exp (-(a.alpha*τ)/a.p) ∧ x < y ∧
      G (Real.exp (x+τ)) < d*U (Real.exp x) ∧ d*U (Real.exp y) < G (Real.exp (y+τ)) := by
  unfold Steady at hs
  push Not at hs
  obtain ⟨x,y,hxy,hx,hy⟩ := hs
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hx hy)
  obtain ⟨hc₀,hcy⟩ := lt_min_iff.mp hc'
  let d := Real.exp ((c-a.alpha*τ)/a.p)
  have hd : 0 < d := Real.exp_pos _
  have hd' : d < Real.exp (-(a.alpha*τ)/a.p) := Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (by linarith) ha.p_pos)
  have heq : d^a.p = Real.exp (c-a.alpha*τ) := by
    unfold d
    rw [← Real.exp_mul,div_mul_cancel₀ _ ha.p_pos.ne']
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  let B := wing e (((a.N:ℝ)-a.alpha)/2)
  have hb : Blade B := blade hN he (by linarith [ha.alpha_lt_N]) (by linarith)
  let f := fun r => loadR a.N a.alpha (srcU a.p G τ) r -
    d^a.p * loadR a.N a.alpha (srcU a.p U 0) r
  have hi (z : ℝ) : Integrable (fun r => B (z-axis r)*f r) (μ a.N) ∧
      (∫ r, B (z-axis r)*f r ∂μ a.N) =
        Real.exp (-(a.alpha*τ))*portal W (z+τ) - Real.exp (c-a.alpha*τ)*portal V z := by
    obtain ⟨hu,hu'⟩ := h.integral_repr ha he 0 z
    obtain ⟨hv,hv'⟩ := g.integral_repr ha he τ z
    have he' : (fun r => B (z-axis r)*f r) =
        fun r => B (z-axis r)*loadR a.N a.alpha (srcU a.p G τ) r -
           d^a.p*(B (z-axis r)*loadR a.N a.alpha (srcU a.p U 0) r) := by
      funext
      unfold f
      ring
    rw [he']
    refine ⟨hv.sub (hu.const_mul _),?_⟩
    unfold B
    rw [integral_sub hv (hu.const_mul _),integral_const_mul,hu',hv',heq]
    simp
  have hp (r : Ray) : 0 < rieszConstant a.N a.alpha * r.1^(a.alpha-(a.N:ℝ)) :=
    mul_pos (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N) (Real.rpow_pos_of_pos r.2.out _)
  have hf (r : Ray) : f r =
      (rieszConstant a.N a.alpha * r.1^(a.alpha-(a.N:ℝ))) *
      (G (Real.exp (axis r+τ))^a.p - (d*U (Real.exp (axis r)))^a.p) := by
    unfold f axis loadR srcU
    rw [add_comm (Real.log r.1),Real.exp_add,Real.exp_log r.2.out,
      Real.exp_zero,one_mul,Real.mul_rpow hd.le (h.nn _ r.2.out.le)]
    ring
  have hsep : ¬ (∀ s ∈ (univ : Set Ray), ∀ t ∈ (univ : Set Ray),
      0 < f s → f t < 0 → axis s ≤ axis t) := by
    intro hsep
    obtain ⟨hx₁,hx₂⟩ := hi x
    obtain ⟨hy₁,hy₂⟩ := hi y
    have hx' := (diff_sign (c:=c) h g).1 hc
    have hy' := (diff_sign (c:=c) h g).2 hcy
    rw [← hx₂] at hx'
    rw [← hy₂] at hy'
    exact (not_le.mpr hy') (hb.preserve (Eventually.of_forall (fun _ => mem_univ _)) hsep hxy hx₁ hy₁ hx')
  push Not at hsep
  obtain ⟨s,_,t,_,hs,ht,hst⟩ := hsep
  rw [hf s] at hs
  rw [hf t] at ht
  refine ⟨d,axis t,axis s,hd,hd',hst,?_,?_⟩
  · by_contra! hh
    exact (not_le.mpr (sub_neg.mp (neg_of_mul_neg_right ht (hp t).le)))
      (Real.rpow_le_rpow (mul_nonneg hd.le (h.nn _ (Real.exp_pos _).le)) hh ha.p_pos.le)
  · by_contra! hh
    exact (not_le.mpr (sub_pos.mp (pos_of_mul_pos_right hs (hp s).le)))
      (Real.rpow_le_rpow (g.nn _ (Real.exp_pos _).le) hh ha.p_pos.le)


end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

def feed (a : Parameters) (U : ℝ → ℝ) (τ : ℝ) (r : Ray) :=
  rieszConstant a.N a.alpha * srcU a.p U τ r.1

def rate (a : Parameters) := (a.N:ℝ)-a.alpha

def liftV (a : Parameters) (V : ℝ → ℝ) (τ x : ℝ) :=
  Real.exp (rate a*x)*Real.exp (-(a.alpha*τ))*portal V (x+τ)

lemma rescaled (a : Parameters) (e : Space a.N) (U : ℝ → ℝ) (τ x : ℝ) (r : Ray) :
    wing e (rate a/2) (axis r-x) * feed a U τ r =
    Real.exp (rate a*x) * (wing e (rate a/2) (x-axis r) * loadR a.N a.alpha (srcU a.p U τ) r) := by
  rw [← neg_sub x (axis r),← wing_turn,
    show 2*(rate a/2)=rate a by ring,mul_sub,Real.exp_sub,feed,loadR,
    Real.rpow_def_of_pos r.2.out,
    show Real.log r.1 * (a.alpha-(a.N:ℝ)) = -(rate a * axis r) by unfold rate axis;ring,
    Real.exp_neg]
  ring

lemma feed_int_of (ha : a.IsAdmissible) (U : ℝ → ℝ) (τ : ℝ)
    (hi : Integrable (fun y : Space a.N => (1+‖y‖^2)*(U (Real.exp τ*‖y‖))^a.p) volume)
    (hn : ∀ r ∈ Ici 0, 0 < U r) :
    Integrable (feed a U τ) (μ a.N) ∧ Integrable (fun r => r.1^2*feed a U τ r) (μ a.N) := by
  let f := fun y : Space a.N => (1+‖y‖^2)*(U (Real.exp τ*‖y‖))^a.p
  have he (r : Ray) :
      (rieszConstant a.N a.alpha/(σ a.N).real univ)*ringInt a.N f r =
      (1+r.1^2)*feed a U τ r := by
    unfold ringInt f feed srcU
    simp only [norm_smul,unit,Real.norm_eq_abs,abs_of_pos r.2.out,mul_one,
      integral_const,smul_eq_mul]
    have hh := sphere_mass ha.1
    field_simp
  have hh : Integrable (fun r : Ray => (1+r.1^2)*feed a U τ r) (μ a.N) :=
    ((polar ha.1 hi).1.const_mul _).congr (Eventually.of_forall he)
  have hp : Integrable (feed a U τ) (μ a.N) := by
    have ht : 0 < rieszConstant a.N a.alpha := rieszConstant_pos ha.alpha_pos ha.alpha_lt_N
    have hm : AEStronglyMeasurable (feed a U τ) (μ a.N) := by
      have hu : (fun r : Ray => (1+r.1^2)⁻¹)* (fun r : Ray => (1+r.1^2)*feed a U τ r) =
          feed a U τ := by
        funext r
        exact inv_mul_cancel_left₀ (by positivity : 1+r.1^2 ≠ 0) _
      rw [← hu]
      have hz : Measurable (fun r : Ray => (1+r.1^2)⁻¹) := by fun_prop
      exact hz.aestronglyMeasurable.mul hh.aestronglyMeasurable
    apply hh.mono' hm
    filter_upwards with r
    have hpos : 0 < feed a U τ r :=
      mul_pos ht (Real.rpow_pos_of_pos (hn _ (mul_pos (Real.exp_pos τ) r.2.out).le) _)
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    exact le_mul_of_one_le_left hpos.le (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨hp,(hh.sub hp).congr (Eventually.of_forall fun r => ?_)⟩
  simp only [Pi.sub_apply]
  ring

namespace Full
variable (h : Full a U V)
include h

lemma feed_pos (ha : a.IsAdmissible) (τ : ℝ) (r : Ray) : 0 < feed a U τ r :=
  mul_pos (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N)
    (Real.rpow_pos_of_pos (h.pos _ (mul_pos (Real.exp_pos τ) r.2.out).le) _)

lemma lift_eq (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1) (τ : ℝ) :
    liftV a V τ = output a.N (wing e (rate a/2)) (feed a U τ) := by
  funext x
  unfold output
  simp_rw [rescaled]
  unfold rate
  rw [integral_const_mul,(h.integral_repr ha he τ x).2,liftV,mul_assoc]
  rfl

lemma lift_pos (τ x : ℝ) : 0 < liftV a V τ x :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (h.portal_pos _)

lemma mass_pos (ha : a.IsAdmissible) (τ : ℝ) (hf : Integrable (feed a U τ) (μ a.N)) :
    0 < mass a.N (feed a U τ) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have hn : 0 ≤ᵐ[μ a.N] feed a U τ := Eventually.of_forall fun r => (h.feed_pos ha τ r).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp hz.symm
  have h₀ := h.lift_pos τ 0
  rw [h.lift_eq ha he,output] at h₀
  apply h₀.ne'
  calc
    _ = ∫ _ : Ray, (0:ℝ) ∂μ a.N := by
      apply integral_congr_ae
      filter_upwards [hh] with r hr
      rw [hr,Pi.zero_apply,mul_zero]
    _ = 0 := integral_zero _ _

end Full
end Slide015
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TF016Angular Slide016
open scoped ENNReal RealInnerProductSpace
namespace Slide015
variable {N : ℕ} {α p q R S : ℝ} {a : Parameters} {U V G W : ℝ → ℝ}

lemma ray_integral_pos {f : Ray → ℝ} (hm : (ae (μ N)).NeBot)
    (hi : Integrable f (μ N)) (hp : ∀ᵐ r ∂μ N, 0 < f r) :
    0 < ∫ r, f r ∂μ N := by
  have hnn : 0 ≤ᵐ[μ N] f := hp.mono (fun _ h => h.le)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm
  obtain ⟨r,hr,hr'⟩ := (hp.and he).exists
  exact hr.ne' hr'

lemma output_rising {f : Ray → ℝ} (B : Blade W) (hm : (ae (μ N)).NeBot)
    (hf : Integrable f (μ N)) (hn : ∀ r, 0 < f r) (x : ℝ) :
    0 < deriv (output N W f) x := by
  obtain ⟨M,hM,_,hL⟩ := B.size
  rw [(output_deriv B hf x).deriv]
  refine ray_integral_pos hm ?_ ?_
  · have hz : Measurable axis := measurable_subtype_coe.log
    refine (hf.norm.const_mul M).mono'
      (((measurable_deriv W).comp (hz.sub measurable_const)).neg.aestronglyMeasurable.mul
        hf.aestronglyMeasurable) ?_
    filter_upwards with r
    have hd := norm_deriv_le_of_lipschitz (x₀:=axis r-x) hL
    rw [Real.coe_nnabs,abs_of_pos hM] at hd
    rw [norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  · filter_upwards [ray_ae N x] with r hr
    exact mul_pos (neg_pos.mpr (B.neg _ (sub_ne_zero.mpr hr))) (hn _)

lemma base_pos (ha : a.IsAdmissible) : 0 < rate a := sub_pos.mpr ha.alpha_lt_N

lemma coeff_pos (ha : a.IsAdmissible) (hα : 2 < a.alpha) :
    0 < deepCoeff a.N (rate a/2) :=
  deep_pos ha.1 (half_pos (base_pos ha)) (by unfold rate; linarith)

lemma base_blade (ha : a.IsAdmissible) (hα : 2 < a.alpha)
    {e : Space a.N} (he : ‖e‖ = 1) : Blade (wing e (rate a/2)) :=
  blade ha.1 he (half_pos (base_pos ha)) (by unfold rate;linarith)

def speed (a : Parameters) (U : ℝ → ℝ) (τ : ℝ) :=
  deepCoeff a.N (rate a/2) * quad a.N (feed a U τ) / mass a.N (feed a U τ)

namespace Full
variable (h : Full a U V)
include h

lemma feeds (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ : ℝ) :
    Integrable (feed a U τ) (μ a.N) ∧ Integrable (fun r => r.1^2*feed a U τ r) (μ a.N) :=
  feed_int_of ha U τ (moment_integrable ha hα hp h τ) h.pos

lemma mass_gt (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ : ℝ) :
    0 < mass a.N (feed a U τ) := h.mass_pos ha τ (h.feeds ha hα hp τ).1

lemma ray_ne (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) :
    (ae (μ a.N)).NeBot := by
  apply ae_neBot.mpr
  intro hm
  have ht := h.mass_gt ha hα hp 0
  rw [mass,hm,integral_zero_measure] at ht
  exact (lt_irrefl _ ht)

lemma speed_pos (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ : ℝ) :
    0 < speed a U τ := by
  refine div_pos (mul_pos (coeff_pos ha hα) ?_) (h.mass_gt ha hα hp τ)
  exact ray_integral_pos (h.ray_ne ha hα hp) (h.feeds ha hα hp τ).2
    (Eventually.of_forall fun r => mul_pos (sq_pos_of_pos r.2.out) (h.feed_pos ha τ r))

lemma lift_lim (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ : ℝ) :
    Tendsto (liftV a V τ) atTop (𝓝 ((σ a.N).real univ * mass a.N (feed a U τ))) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have B := base_blade ha hα he
  obtain ⟨M,hM,hB,_⟩ := B.size
  rw [h.lift_eq ha he]
  refine output_limit (h.feeds ha hα hp τ).1 B.cts.measurable (wing_bot hN he _).1
    ⟨M,hM,fun x => ?_⟩
  rw [abs_of_pos (B.pos x)]
  exact hB x

lemma lift_log (τ x : ℝ) : Real.log (liftV a V τ x) =
    rate a*x - a.alpha*τ + traceV V (x+τ) := by
  rw [liftV,Real.log_mul (by positivity) (h.portal_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,sub_eq_add_neg,traceV]

lemma lift_rate (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ x : ℝ) :
    deriv (liftV a V τ) x / liftV a V τ x = deriv (traceV V) (x+τ) + rate a := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have hl : HasDerivAt (liftV a V τ) (deriv (liftV a V τ) x) x := by
    rw [h.lift_eq ha he]
    exact (output_deriv (base_blade ha hα he) (h.feeds ha hα hp τ).1 x).differentiableAt.hasDerivAt
  have hd := hl.log (h.lift_pos _ _).ne'
  have hz := ((h.trace_reg ha hα).d (x+τ)).comp_of_eq x ((hasDerivAt_id' x).add_const τ) rfl
  have h₁ := (((hasDerivAt_id' x).const_mul (rate a)).sub_const (a.alpha*τ)).add hz
  have h₂ : HasDerivAt (fun z => Real.log (liftV a V τ z))
      (deriv (traceV V) (x+τ)+rate a) x := by
    rw [show deriv (traceV V) (x+τ)+rate a=rate a*1+deriv (traceV V) (x+τ)*1 by ring]
    apply h₁.congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => h.lift_log τ z)
  exact hd.unique h₂

lemma trace_bottom (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (x : ℝ) :
    -rate a < deriv (traceV V) x := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  have hh := h.lift_rate ha hα hp 0 x
  rw [add_zero] at hh
  have hd : 0 < deriv (liftV a V 0) x := by
    rw [h.lift_eq ha he]
    exact output_rising (base_blade ha hα he) (h.ray_ne ha hα hp)
      (h.feeds ha hα hp 0).1 (h.feed_pos ha 0) x
  linarith only [hh,div_pos hd (h.lift_pos 0 x)]

lemma rate_lim (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ : ℝ) :
    Tendsto (fun x => (Real.exp x)^2*(deriv (traceV V) (x+τ) + rate a))
      atTop (𝓝 (speed a U τ)) := by
  have hN := ha.1
  let : Nonempty (Fin a.N) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨hi,hj⟩ := h.feeds ha hα hp τ
  have hd := output_rate (base_blade ha hα he) hi hj (tip_limit hN he _)
  rw [← h.lift_eq ha he] at hd
  have hl := hd.div (h.lift_lim ha hα hp τ)
    (mul_pos (sphere_mass hN) (h.mass_gt ha hα hp τ)).ne'
  rw [mul_assoc ((σ a.N).real univ),mul_div_mul_left _ _ (sphere_mass hN).ne'] at hl
  apply hl.congr
  intro x
  rw [Pi.div_apply,← h.lift_rate ha hα hp,← mul_div_assoc]

lemma speed_eq (ha : a.IsAdmissible) (hα : 2 < a.alpha) (hp : a.p < 2) (τ : ℝ) :
    speed a U 0 = (Real.exp τ)^2 * speed a U τ := by
  have h₁ := h.rate_lim ha hα hp 0
  simp only [add_zero] at h₁
  have hh : Tendsto (fun x : ℝ => x+τ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  apply tendsto_nhds_unique (h₁.comp hh)
  apply ((h.rate_lim ha hα hp τ).const_mul ((Real.exp τ)^2)).congr
  intro x
  simp only [Function.comp_apply,Real.exp_add,mul_pow]
  ring

end Full
end Slide015
end
end
