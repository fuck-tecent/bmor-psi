import Conjectures.Tfc.Tf042.Obstruction

-- Variation
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f w : Profile N}

def dPower (m x : ℝ) := if 0 ≤ x then x^(m-1) else -((-x)^(m-1))

theorem power_deriv (hm : 1 < m) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y|^m) (m * dPower m x) x := by
  have h0 := sub_pos.mpr hm
  unfold dPower
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [ite_eq_right hx.not_ge]
    have hd := ((hasDerivAt_id' x).neg).rpow_const (p:=m) (Or.inr hm.le)
    simp only [neg_mul,one_mul,mul_neg] at hd ⊢
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [abs_of_neg hy]; rfl
  · subst x
    have hm' := zero_lt_one.trans hm
    simp only [le_refl,ite_true,zero_rpow h0.ne',mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,abs_zero,zero_rpow hm'.ne',sub_zero,smul_eq_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ => |y|^(m-1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero,zero_rpow h0.ne'] using
        ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).abs.rpow_const
          (Or.inr (show 0 ≤ m-1 from h0.le))).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
      rpow_sub_one (abs_ne_zero.mpr hy'),div_eq_inv_mul]
  · rw [ite_eq_left hx.le]
    apply (Real.hasDerivAt_rpow_const (Or.inr hm.le)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [abs_of_pos hy]

theorem power_bound (hm : 1 < m) (a b t : ℝ) (ht : |t| ≤ 1) :
    ‖m * dPower m (a+t*b) * b‖ ≤ m*(|a|+|b|)^m := by
  have hm0 := zero_lt_one.trans hm
  have hq := sub_pos.mpr hm
  have he (x) : |dPower m x| = |x|^(m-1) := by
    unfold dPower
    split_ifs with h
    · rw [abs_of_nonneg h,abs_of_nonneg (rpow_nonneg h _)]
    · have hx := not_le.mp h
      rw [abs_of_neg hx,abs_neg,abs_of_nonneg (rpow_nonneg (neg_nonneg.mpr hx.le) _)]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hm0,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm0.le
  have h : |a+t*b| ≤ |a|+|b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht)
  rcases (add_nonneg (abs_nonneg a) (abs_nonneg b)).eq_or_lt with hz|hz
  · have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a,abs_nonneg b])
    rw [hb,abs_zero,mul_zero]
    positivity
  refine (mul_le_mul (rpow_le_rpow (abs_nonneg _) h hq.le) (le_add_of_nonneg_left (abs_nonneg a))
    (abs_nonneg b) (by positivity)).trans_eq ?_
  rw [←rpow_add_one hz.ne',sub_add_cancel]

def perturb (f w : Profile N) (t : ℝ) := f + P2Mass.amplitude t w
def testPair (m : ℝ) (f w : Profile N) := ∫ x, (f x)^(m-1) * w x

theorem power_variation (hm : 1 < m) (hf : Domain m f) (hw : Domain m w)
    (hn : NonnegativeAE f) :
    HasDerivAt (fun t => localLq m (perturb f w t)) (m * testPair m f w) 0 := by
  have hm0 := zero_lt_one.trans hm
  let F := fun t => absPow m (perturb f w t)
  let D := fun t x => m * dPower m (f x+t*w x) * w x
  let C := fun x => m*(|f x|+|w x|)^m
  have hi (t) : Integrable (F t) := finite_power_integrable hm0 (hf.lm.add (hw.lm.const_mul t))
  have hc : Integrable C := by
    apply ((finite_power_integrable hm0 (hf.lm.abs.add hw.lm.abs)).const_mul m).congr
    filter_upwards with x
    simp only [C,absPow,Pi.add_apply,Pi.abs_apply,abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (w x)))]
  have he : D 0 =ᵐ[volume] fun x => m * ((f x)^(m-1) * w x) := by
    filter_upwards [hn] with x hx
    simp [D,dPower,hx,mul_assoc]
  have hmeas : AEStronglyMeasurable (D 0) volume :=
    (aemeasurable_const.mul ((hf.l2.aemeasurable.pow_const _).mul
      hw.l2.aemeasurable)).aestronglyMeasurable.congr he.symm
  have hd : HasDerivAt (fun t => ∫ x, F t x) (∫ x, D 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
      (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
      (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0)
      hmeas ?_ hc ?_).2
    · exact Eventually.of_forall fun x t ht => power_bound hm _ _ _ (abs_le.mpr ht)
    · refine Eventually.of_forall fun x t _ => ?_
      have h := (((hasDerivAt_id' t).mul_const (w x)).const_add (f x))
      rw [one_mul] at h
      exact (power_deriv hm _).comp t h
  rw [integral_congr_ae he,integral_const_mul] at hd
  exact hd
end Dot042
end
end

-- Mixed
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m p : ℝ} {f w : Profile N}

def mixed (f w : Profile N) := (criticalForm (f+w) - criticalForm f - criticalForm w)/2
def dot (f w : Profile N) := ∫ x, f x*w x

def mixedSlope (α : ℝ) (f w : Profile N) :=
  (pairEnergy (rieszKernel N α) f w - dot f w)/α

theorem slope_expand (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) (t : ℝ) :
    ∀ᶠ α in 𝓝[>] 0, slopeQ α (perturb f w t) =
      slopeQ α f + 2*t*mixedSlope α f w + t^2*slopeQ α w := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with α ha hwin
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hwin.le
  rw [←show 2/(2/m) = m by field_simp] at hf hw
  let K := rieszKernel N α
  have hff := hf.pair_int hf ha hpar.alpha_lt_N hpar
  have hfg := hf.pair_int hw ha hpar.alpha_lt_N hpar
  have hgf := hw.pair_int hf ha hpar.alpha_lt_N hpar
  have hgg := hw.pair_int hw ha hpar.alpha_lt_N hpar
  have he : pairEnergy K (perturb f w t) (perturb f w t) =
      pairEnergy K f f + 2*t*pairEnergy K f w + t^2*pairEnergy K w w := by
    have hexp : pairIntegrand K (perturb f w t) (perturb f w t) =
        fun z => pairIntegrand K f f z + t * pairIntegrand K f w z +
          t * pairIntegrand K w f z + t ^ 2 * pairIntegrand K w w z := by
      funext z
      simp only [perturb,pairIntegrand, Pi.add_apply, P2Mass.amplitude]
      ring
    have hsum1 : Integrable (fun z => pairIntegrand K f f z + t * pairIntegrand K f w z)
        (pairs N) := hff.add (hfg.const_mul t)
    have hsum2 : Integrable (fun z => pairIntegrand K f f z + t * pairIntegrand K f w z +
        t * pairIntegrand K w f z) (pairs N) := hsum1.add (hgf.const_mul t)
    have heven (z) : K (-z) = K z := by
      simp only [K,rieszKernel_eq_norm_rpow (show α < N from hpar.alpha_lt_N),norm_neg]
    rw [pairEnergy_even_swap heven w f]
    unfold pairEnergy lebesgue
    rw [hexp,integral_add hsum2 (hgg.const_mul (t ^ 2)),integral_add hsum1 (hgf.const_mul t),
      integral_add hff (hfg.const_mul t),integral_const_mul,integral_const_mul,integral_const_mul]
    have hsym := pairEnergy_even_swap heven f w
    unfold pairEnergy lebesgue at hsym
    rw [hsym]
    ring
  unfold slopeQ mixedSlope rieszDensityEnergy dot
  unfold K at he
  rw [he,show massL2 (perturb f w t) = _ from massL2_add_amplitude_quadratic hf.l2 hw.l2 t]
  unfold lebesgue
  ring

theorem mixed_limit (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) :
    Tendsto (fun α => mixedSlope α f w) (𝓝[>] 0) (𝓝 (mixed f w)) := by
  apply ((((slope_tendsto hn hm hu (hf.add hw)).sub (slope_tendsto hn hm hu hf)).sub
    (slope_tendsto hn hm hu hw)).div_const 2).congr'
  have h := slope_expand hn hm hu hf hw 1
  have he : perturb f w 1 = f+w := by ext x; simp [perturb,P2Mass.amplitude]
  rw [he] at h
  filter_upwards [h] with α ha
  rw [ha]
  ring

theorem energy_expand (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) (t : ℝ) :
    criticalForm (perturb f w t) =
      criticalForm f + 2*t*mixed f w + t^2*criticalForm w := by
  have h : Domain m (perturb f w t) := hf.add (hw.scale t)
  have ht := ((slope_tendsto hn hm hu hf).add
    ((mixed_limit hn hm hu hf hw).const_mul (2*t))).add
    ((slope_tendsto hn hm hu hw).const_mul (t^2))
  exact tendsto_nhds_unique ((slope_tendsto hn hm hu h).congr'
    (slope_expand hn hm hu hf hw t)) ht
end Dot042
end
end

-- Euler
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f w : Profile N}

theorem quadratic_deriv (A B C : ℝ) :
    HasDerivAt (fun t : ℝ => A + 2*t*B + t^2*C) (2*B) 0 := by
  have hd := hasDerivAt_id' (0:ℝ)
  have hx := ((((hd.const_mul 2).mul_const B).const_add A).add ((hd.pow 2).mul_const C))
  simp at hx
  exact hx

theorem mass_deriv (hf : MemLp f 2 volume) (hw : MemLp w 2 volume) :
    HasDerivAt (fun t => massL2 (perturb f w t)) (2*dot f w) 0 := by
  apply (quadratic_deriv (massL2 f) (dot f w) (massL2 w)).congr_of_eventuallyEq
  exact Eventually.of_forall (massL2_add_amplitude_quadratic hf hw)

theorem energy_deriv (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) :
    HasDerivAt (fun t => criticalForm (perturb f w t)) (2*mixed f w) 0 := by
  apply (quadratic_deriv (criticalForm f) (mixed f w) (criticalForm w)).congr_of_eventuallyEq
  exact Eventually.of_forall (energy_expand hn hm hu hf hw)

theorem euler (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (h : maxer (offset N) m f) (hw : Domain m w) :
    (N:ℝ)*(mixed f w - criticalForm f * dot f w) =
      m/(2-m) * (testPair m f w - dot f w) := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hg,hf⟩ := domain_max hn hm0 hu h
  have h0 : perturb f w 0 = f := by ext x; simp [perturb,P2Mass.amplitude]
  let A := fun t => massL2 (perturb f w t)
  let B := fun t => localLq m (perturb f w t)
  let E := fun t => criticalForm (perturb f w t)
  let M := criticalForm f
  have ha : A 0 = 1 := by unfold A; rw [h0,hg.1.moment_two]
  have hb : B 0 = 1 := by unfold B; rw [h0,hg.1.moment_m]
  have he : E 0 = M := by unfold E; rw [h0]
  have hA : HasDerivAt A (2*dot f w) 0 := mass_deriv hf.l2 hw.l2
  have hB : HasDerivAt B (m*testPair m f w) 0 := power_variation hm hf hw hg.1.nonnegative
  have hE : HasDerivAt E (2*mixed f w) 0 := energy_deriv hn hm0 hu hf hw
  have hpos : 0 < A 0 := ha.symm ▸ zero_lt_one
  let L := fun t => (N:ℝ)*(2-m)*(E t - A t*M) -
    (2*(B t-A t)+(2-m)*A t*log (A t))
  have hmax : IsLocalMax L 0 := by
    have hl : L 0 = 0 := by simp [L,ha,hb,he]
    filter_upwards [hA.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
    rw [hl]
    exact sub_nonpos.mpr (gauge_bound hn hm0 hu hg (hf.add (hw.scale t)) ht)
  have hd := ((hE.sub (hA.mul_const M)).const_mul ((N:ℝ)*(2-m))).sub
    (((hB.sub hA).const_mul 2).add ((hA.const_mul (2-m)).mul (hA.log hpos.ne')))
  have hz := hmax.hasDerivAt_eq_zero hd
  rw [ha,log_one] at hz
  unfold M at hz
  rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hu).ne']
  linarith only [hz]
end Dot042
end
end

-- NearCut
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m L : ℝ} {f w : Profile N}

def tile (c : Space N) : Profile N := TfcTf000.translate c (ballTrial N)

theorem tile_value (c x : Space N) : tile c x = if ‖x-c‖ < unitRadius N then 1 else 0 := by
  simp [tile,TfcTf000.translate,ballTrial,ballIndicator,indicator,Metric.mem_ball]

theorem tile_binary (c x : Space N) : tile c x = 0 ∨ tile c x = 1 := by
  rw [tile_value]; split <;> simp

theorem tile_int (hn : 1 ≤ N) (c : Space N) : Integrable (tile c) ∧ (∫ x, tile c x) = 1 := by
  have he : (fun x => |tile c x|^2) = tile c := by
    funext x
    rcases tile_binary c x with hx|hx <;> simp [hx]
  have h : (∫ x, tile c x) = 1 := by
    have h1 : massL2 (tile c) = 1 := (massL2_translate c _).trans (ballTrial_massL2 hn)
    unfold massL2 lebesgue at h1
    rwa [he] at h1
  exact ⟨by by_contra hn'; exact zero_ne_one ((integral_undef hn').symm.trans h),h⟩

theorem tile_translation (c : Space N) : translationError (tile c) = translationError (ballTrial N) := by
  funext z
  have h : tile c - TfcTf000.translate z (tile c) =
      TfcTf000.translate c (ballTrial N - TfcTf000.translate z (ballTrial N)) := by
    funext x
    simp only [tile,TfcTf000.translate,Pi.sub_apply,sub_right_comm x z c]
  unfold translationError
  rw [h,massL2_translate]

theorem tile_dom (hn : 1 ≤ N) (c : Space N) : Domain m (tile c) := by
  have ht (s) : MemLp (tile c) s (lebesgue N) := memLp_translate (ballIndicator_memLp N s (unitRadius N)) c
  refine ⟨ht _,ht _,?_⟩
  unfold FiniteNearForm nearIntegrand
  rw [tile_translation]
  exact ballTrial_zero_near_integrable hn

theorem edge_diff {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (h1 : u = 1 → a ≤ L) (h2 : v = 1 → b ≤ L) :
    |(a+u)-(b+v)|^2 ≤ |a-b|^2 + (1+2*L)*|u-v|^2 := by
  simp only [sq_abs]
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num at * <;> linarith

theorem edge_near (hf : Domain m f) (hw : Domain m w)
    (hp : NonnegativeAE f) (hb : ∀ x, w x = 0 ∨ w x = 1)
    (hL : ∀ᵐ x, w x = 1 → f x ≤ L) :
    nearTranslationIntegral 0 (f+w) ≤ nearTranslationIntegral 0 f +
      (1+2*L)*nearTranslationIntegral 0 w := by
  have h (z) : translationError (f+w) z ≤ translationError f z + (1+2*L)*translationError w z := by
    have hi (g : Profile N) (hg : Domain m g) :
        Integrable (fun x => |g x-g (x-z)|^2) (lebesgue N) :=
      sq_int (hg.l2.sub (memLp_translate hg.l2 z))
    change (∫ x, |(f+w) x-(f+w) (x-z)|^2 ∂lebesgue N) ≤
      (∫ x, |f x-f (x-z)|^2 ∂lebesgue N) + (1+2*L)*(∫ x, |w x-w (x-z)|^2 ∂lebesgue N)
    rw [←integral_const_mul,←integral_add (hi f hf) ((hi w hw).const_mul _)]
    apply integral_mono_ae (hi _ (hf.add hw)) ((hi f hf).add ((hi w hw).const_mul _))
    have hm := (measurePreserving_sub_right (volume : Measure (Space N)) z).quasiMeasurePreserving
    filter_upwards [hp,hL,hm.ae hp,hm.ae hL] with x hx hx' hy hy'
    exact edge_diff hx hy (hb x) (hb (x-z)) hx' hy'
  have hi (g : Profile N) (hg : Domain m g) :
      Integrable (fun x => criticalNearKernel N 0 x * translationError g x) (lebesgue N) := hg.near
  unfold nearTranslationIntegral
  rw [←integral_const_mul,←integral_add (hi f hf) ((hi w hw).const_mul _)]
  apply integral_mono_ae (hi _ (hf.add hw)) ((hi f hf).add ((hi w hw).const_mul _))
  filter_upwards with z
  exact (mul_le_mul_of_nonneg_left (h z) (nearK_nn N z)).trans_eq (by simp only [Pi.add_apply]; ring)
end Dot042
end
end

-- FarCut
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f w : Profile N}

theorem far_nn (N : ℕ) (x : Space N) : 0 ≤ criticalFarKernel N 0 x :=
  indicator_nonneg (fun _ _ => rpow_nonneg (norm_nonneg _) _) x

theorem Domain.far_int (hf : Domain m f) (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hp : NonnegativeAE f) :
    Integrable (pairIntegrand (criticalFarKernel N 0) f f) (pairs N) := by
  have h : 1 < 2/m := (one_lt_div hm).mpr hu
  rw [←show 2/(2/m) = m by field_simp] at hf
  let α := alphaZeroWindow N (2/m)
  have ha : 0 < α := alphaZeroWindow_pos hn h
  have han : α < N := alphaZeroWindow_lt_N hn h
  have hpar := zeroParameters_isAdmissible hn h le_rfl ha le_rfl
  have hi := hf.pair_int hf ha han hpar
  have hk := rieszConstant_pos ha han
  have hmeas : AEMeasurable (pairIntegrand (criticalFarKernel N 0) f f) (pairs N) :=
    ((hf.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((criticalFarKernel_measurable N 0).comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      (hf.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hK (x) : criticalFarKernel N 0 x ≤ (rieszConstant N α)⁻¹ * rieszKernel N α x := by
    by_cases hx : x ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hx' : 1 ≤ ‖x‖ := by simpa using hx
      simp only [criticalFarKernel,indicator_of_mem hx,rieszKernel_eq_norm_rpow han,
        inv_mul_cancel_left₀ hk.ne']
      exact rpow_le_rpow_of_exponent_le hx' (by linarith)
    · rw [criticalFarKernel,indicator_of_notMem hx]
      exact mul_nonneg (by positivity) (rieszKernel_nonneg ha han _)
  apply (hi.const_mul (rieszConstant N α)⁻¹).mono' hmeas.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hp] with z hx hy
  unfold pairIntegrand
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx (far_nn N _)) hy)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK _) hx) hy).trans_eq (by ring)

theorem edge_far (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) (hp : NonnegativeAE f) (hq : NonnegativeAE w)
    (hw1 : Integrable w) (hw2 : (∫ x, w x) = 1)
    {k : ℝ} (hK : ∀ x y, ballTrial N x = 1 → w y ≠ 0 → k ≤ criticalFarKernel N 0 (x-y)) :
    k * dot f (ballTrial N) ≤ farCorrelationIntegral 0 (f+w) -
      farCorrelationIntegral 0 f - farCorrelationIntegral 0 w := by
  let K := criticalFarKernel N 0
  have h1 := hf.far_int hn hm hu hp
  have h2 := hw.far_int hn hm hu hq
  have h3 := (hf.add hw).far_int hn hm hu
    ((hp.and hq).mono fun _ h => add_nonneg h.1 h.2)
  have he (v : Profile N) (hv : Integrable (pairIntegrand K v v) (pairs N)) :
      farCorrelationIntegral 0 v = ∫ z, pairIntegrand K v v z ∂pairs N :=
    (pairEnergy_eq_correlation hv).symm
  rw [he _ h3,he _ h1,he _ h2]
  have h4 : Integrable (fun x => f x * ballTrial N x) volume :=
    hf.l2.integrable_mul (ballIndicator_memLp N 2 (unitRadius N))
  have h5 : Integrable (fun z => pairIntegrand K (f+w) (f+w) z - pairIntegrand K f f z) (pairs N) :=
    h3.sub h1
  have hEq : dot f (ballTrial N) = ∫ z, (f z.1 * ballTrial N z.1)*w z.2 ∂pairs N := by
    rw [integral_prod_mul (fun x => f x * ballTrial N x) w,hw2,mul_one]; rfl
  rw [hEq,←integral_const_mul,←integral_sub h3 h1,←integral_sub h5 h2]
  apply integral_mono_ae ((h4.mul_prod hw1).const_mul _) (h5.sub h2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.and hq),
    Measure.quasiMeasurePreserving_snd.ae (hp.and hq)] with z hx hy
  have hk : 0 ≤ K (z.1-z.2) := far_nn _ _
  have hb : ballTrial N z.1 = 0 ∨ ballTrial N z.1 = 1 := by
    simpa only [tile,TfcTf000.translate,sub_zero] using tile_binary (0:Space N) z.1
  have haux : k*(f z.1*ballTrial N z.1)*w z.2 ≤ f z.1 * K (z.1-z.2)*w z.2 := by
    by_cases hy' : w z.2 = 0
    · simp [hy']
    rcases hb with hb|hb
    · rw [hb,mul_zero,mul_zero,zero_mul]
      exact mul_nonneg (mul_nonneg hx.1 hk) hy.2
    rw [hb,mul_one,mul_comm k]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK _ _ hb hy') hx.1) hy.2
  simp only [Pi.sub_apply,pairIntegrand,Pi.add_apply]
  linarith only [haux,mul_nonneg (mul_nonneg hx.2 hk) hy.1]
end Dot042
end
end

-- Flux
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m L k : ℝ} {f : Profile N}

theorem small_residue {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hm : 7/4 ≤ m) (hu : m < 2) :
    x^(m-1) - x ≤ (2-m)*4*√x := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_rpow (by linarith : m-1 ≠ 0),sqrt_zero]; simp
  have hd := sub_pos.mpr hu
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp ((2-m)*log x)) (rpow_pos_of_pos h (m-1)).le
  rw [mul_comm (2-m),←rpow_def_of_pos h,←rpow_add h,
    show 2-m+(m-1) = 1 by ring,rpow_one] at h1
  have hl := log_le_rpow_div (inv_nonneg.mpr hx) (by norm_num : (0:ℝ)<1/4)
  rw [log_inv,inv_rpow hx,←rpow_neg hx] at hl
  have h2 := mul_le_mul_of_nonneg_right hl (rpow_pos_of_pos h (m-1)).le
  rw [div_mul_eq_mul_div,←rpow_add h] at h2
  have h3 := rpow_le_rpow_of_exponent_ge h hx1 (by linarith : 1/2 ≤ -(1/4)+(m-1))
  rw [sqrt_eq_rpow]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hd.le,mul_le_mul_of_nonneg_left h3 hd.le]

theorem flux_low (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hf : Domain m f)
    (hp : NonnegativeAE f) (c : Space N) (hL : ∀ᵐ x, tile c x = 1 → f x ≤ L)
    (hK : ∀ x y, ballTrial N x = 1 → tile c y ≠ 0 → k ≤ criticalFarKernel N 0 (x-y)) :
    k * dot f (ballTrial N) ≤
      2*sphereCoefficient N*(mixed f (tile c) - firstCoefficient N * dot f (tile c)) +
      L*nearTranslationIntegral 0 (ballTrial N) := by
  have hw : Domain m (tile c) := tile_dom hn c
  have hq : NonnegativeAE (tile c) := Eventually.of_forall fun x => by rw [tile_value]; split <;> norm_num
  have hl := edge_near hf hw hp (tile_binary c) hL
  have hr := edge_far hn hm hu hf hw hp hq (tile_int hn c).1 (tile_int hn c).2 hK
  have he : nearTranslationIntegral 0 (tile c) = nearTranslationIntegral 0 (ballTrial N) := by
    unfold nearTranslationIntegral
    rw [tile_translation]
  have hsum : massL2 (f+tile c) = massL2 f + 2 * dot f (tile c) + massL2 (tile c) := by
    have hh := massL2_add_amplitude_quadratic hf.l2 hw.l2 1
    rw [show P2Mass.amplitude 1 (tile c) = tile c by ext x; simp [P2Mass.amplitude],
      mul_one,one_pow,one_mul] at hh
    exact hh
  have hc := sphereCoefficient_pos hn
  have heq : 2*sphereCoefficient N*(mixed f (tile c) - firstCoefficient N * dot f (tile c)) =
      farCorrelationIntegral 0 (f+tile c) - farCorrelationIntegral 0 f - farCorrelationIntegral 0 (tile c)
      - (nearTranslationIntegral 0 (f+tile c) - nearTranslationIntegral 0 f -
        nearTranslationIntegral 0 (tile c))/2 := by
    unfold mixed criticalForm
    rw [hsum]
    field_simp
    ring
  rw [heq,←he]
  linarith only [hl,hr]

theorem flux_up (hn : 1 ≤ N) (hm : 7/4 ≤ m) (hu : m < 2) (hf : Domain m f)
    (hp : NonnegativeAE f) (c : Space N) (h1 : L ≤ 1)
    (hL : ∀ᵐ x, tile c x = 1 → f x ≤ L) :
    0 ≤ dot f (tile c) ∧ dot f (tile c) ≤ L ∧
      m/(2-m)*(testPair m f (tile c) - dot f (tile c)) ≤ 8*√L := by
  have hw : Domain m (tile c) := tile_dom hn c
  have hi : Integrable (fun x => f x * tile c x) := hf.l2.integrable_mul hw.l2
  have hj : Integrable (fun x => f x ^ (m-1) * tile c x) := by
    apply (tile_int hn c).1.mono' (((hf.l2.aemeasurable.pow_const _).mul hw.l2.aemeasurable).aestronglyMeasurable)
    filter_upwards [hp,hL] with x hx he
    rcases tile_binary c x with h|h
    · simp [h]
    rw [Pi.mul_apply,h,mul_one,Real.norm_of_nonneg (rpow_nonneg hx _)]
    exact rpow_le_one hx ((he h).trans h1) (by linarith)
  have hdot : 0 ≤ dot f (tile c) := by
    apply integral_nonneg_of_ae
    filter_upwards [hp] with x hx
    rcases tile_binary c x with h|h <;> simp [h,hx]
  have hle : dot f (tile c) ≤ L := by
    apply le_trans _ (show (∫ x, L * tile c x) ≤ L by rw [integral_const_mul,(tile_int hn c).2,mul_one])
    apply integral_mono_ae hi ((tile_int hn c).1.const_mul L)
    filter_upwards [hL] with x hx
    rcases tile_binary c x with h|h
    · simp [h]
    simpa only [h,mul_one] using (show f x*tile c x ≤ L*tile c x by rw [h,mul_one,mul_one]; exact hx h)
  refine ⟨hdot,hle,?_⟩
  have hdiff : testPair m f (tile c) - dot f (tile c) ≤ (2-m)*4*√L := by
    unfold testPair dot
    rw [←integral_sub hj hi]
    refine le_trans (integral_mono_ae (hj.sub hi) ((tile_int hn c).1.const_mul ((2-m)*4*√L)) ?_) ?_
    · filter_upwards [hp,hL] with x hx he
      rcases tile_binary c x with h|h
      · simp [h]
      simp only [h,mul_one]
      exact (small_residue hx ((he h).trans h1) hm hu).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (he h)) (by linarith))
    · rw [integral_const_mul,(tile_int hn c).2,mul_one]
  have hδ := sub_pos.mpr hu
  refine (mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) hδ.le)).trans ?_
  rw [←mul_assoc,←mul_assoc,div_mul_cancel₀ _ hδ.ne']
  exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
end Dot042
end
end

-- Floor
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f : Profile N}

def skirt (N : ℕ) (x : Space N) := (‖x‖+4*unitRadius N+2)^(-(N:ℝ))
def floorCost (N : ℕ) :=
  2*sphereCoefficient N * (8+|threshold N-firstCoefficient N|) +
    |nearTranslationIntegral 0 (ballTrial N)| + 1

theorem skirt_pos (N : ℕ) (x : Space N) : 0 < skirt N x := by
  have := unitRadius_pos N
  unfold skirt
  positivity

theorem skirt_le (N : ℕ) (x : Space N) : skirt N x ≤ 1 := by
  have := unitRadius_pos N
  unfold skirt
  exact rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by simp)

theorem far_tile (hn : 1 ≤ N) (x : Space N) :
    ∃ c : Space N, (∀ y, tile c y = 1 → ‖x‖ ≤ ‖y‖) ∧
      ∀ z y, ballTrial N z = 1 → tile c y ≠ 0 → skirt N x ≤ criticalFarKernel N 0 (z-y) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hr := unitRadius_pos N
  obtain ⟨c,hc⟩ := (NormedSpace.sphere_nonempty (x:=(0:Space N))
    (r:=‖x‖+2*unitRadius N+2)).mpr (by positivity)
  rw [Metric.mem_sphere,dist_zero_right] at hc
  have hy (y) (h : tile c y ≠ 0) : ‖x‖+unitRadius N+2 ≤ ‖y‖ ∧ ‖y‖ ≤ ‖x‖+3*unitRadius N+2 := by
    have h1 : ‖y-c‖ < unitRadius N := by
      by_contra hh
      exact h (by rw [tile_value,ite_eq_right hh])
    have h2 := abs_le.mp (abs_norm_sub_norm_le y c)
    constructor <;> linarith [h2.1,h2.2]
  refine ⟨c,fun y h => by linarith [(hy y (by rw [h]; norm_num)).1],?_⟩
  intro z y hz hy'
  have hz' : ‖z‖ < unitRadius N := by
    by_contra hh
    simp [ballTrial,ballIndicator,Metric.mem_ball,hh] at hz
  have hd : 1 ≤ ‖z-y‖ := by
    linarith [(hy y hy').1,(abs_le.mp (abs_norm_sub_norm_le z y)).1,norm_nonneg x]
  have hu : ‖z-y‖ ≤ ‖x‖+4*unitRadius N+2 := by linarith [norm_sub_le z y,(hy y hy').2]
  have hmem : z-y ∈ (Metric.ball (0:Space N) 1)ᶜ := by simpa using hd
  simp only [criticalFarKernel,indicator_of_mem hmem,zero_sub]
  exact rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hd) hu (by simp)

theorem floorCost_pos (hn : 1 ≤ N) : 0 < floorCost N := by
  have := sphereCoefficient_pos hn
  unfold floorCost
  positivity

theorem radial_floor (hn : 1 ≤ N) (hm : 7/4 ≤ m) (hu : m < 2) (hf : maxer (offset N) m f) :
    ∀ᵐ x, f x ≤ 1 → skirt N x * dot f (ballTrial N) ≤ floorCost N * √(f x) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 1 < m := by linarith
  obtain ⟨hg,hd⟩ := domain_max hn hm0 hu hf
  have hp := hg.1.nonnegative
  obtain ⟨u,hanti,he⟩ := hf.2.1
  filter_upwards [hp,he] with x hx hx' hL
  obtain ⟨c,hc,hK⟩ := far_tile hn x
  have hbound : ∀ᵐ y, tile c y = 1 → f y ≤ f x := by
    filter_upwards [he] with y hy h
    rw [hy,hx']
    exact hanti (norm_nonneg _) (norm_nonneg _) (hc y h)
  have hlow := flux_low hn hm0 hu hd hp c hbound hK
  obtain ⟨ha,hb,hu'⟩ := flux_up hn hm hu hd hp c hL hbound
  have hel := euler hn hm1 hu hf (tile_dom hn c)
  have hM := value_upper hn hm0 hu hf
  rw [literalJ_eq hn _ hg.2.1 hg.1.moment_two,offset_eq hn,sub_self,add_zero] at hM
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hs : f x ≤ √(f x) := le_sqrt_of_sq_le (by nlinarith)
  have hJ : mixed f (tile c) - criticalForm f * dot f (tile c) ≤ 8*√(f x) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn1)
    rw [hel]
    exact hu'.trans (le_mul_of_one_le_left (by positivity) hn1)
  have h1 : mixed f (tile c) - firstCoefficient N * dot f (tile c) ≤
      (8+|threshold N-firstCoefficient N|)*√(f x) := by
    have hh := mul_le_mul (show criticalForm f - firstCoefficient N ≤ |threshold N-firstCoefficient N| by
      linarith [le_abs_self (threshold N-firstCoefficient N)]) (hb.trans hs) ha (abs_nonneg _)
    linarith only [hh,hJ]
  have h2 := mul_le_mul (le_abs_self (nearTranslationIntegral 0 (ballTrial N))) hs hx (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le (sphereCoefficient_pos hn).le)
  unfold floorCost
  linarith only [hlow,h2,h3,sqrt_nonneg (f x)]
end Dot042
end
end

-- Uniform
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f : ℕ → Profile N}

theorem dot_symm (v w : Profile N) : dot v w = dot w v := by simp only [dot,mul_comm]

theorem dot_sub {v w h : Profile N} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hh : MemLp h 2 volume) : dot (v-w) h = dot v h - dot w h := by
  have h1 : Integrable (fun x => v x*h x) := hv.integrable_mul hh
  have h2 : Integrable (fun x => w x*h x) := hw.integrable_mul hh
  unfold dot
  rw [← integral_sub h1 h2]
  simp only [Pi.sub_apply,sub_mul]

theorem tendsto_sq {a : ℕ → ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ᶠ i in atTop, (a i)^2 ≤ b i) : Tendsto a atTop (𝓝 0) := by
  have hs : Tendsto (fun i => √(b i)) atTop (𝓝 0) := by simpa using hb.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
    (fun i => -√(b i)) atTop (𝓝 0) by simpa using hs.neg) hs
  · exact hle.mono fun i hi => neg_le.mp (le_sqrt_of_sq_le (by rw [neg_sq]; exact hi))
  · exact hle.mono fun i hi => le_sqrt_of_sq_le hi

theorem mass_error (hn : 1 ≤ N) (hf : Family m f)
    (hp : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    Tendsto (fun i => massL2 (f i - bubble N)) atTop (𝓝 0) := by
  have ht := moving_ae (m:=fun _ => 2) (f:=f) hn tendsto_const_nhds (fun _ => by norm_num)
    (fun i => (class_two hn hf i).1.nonnegative) (fun i => (class_two hn hf i).1.moment_m) hp
  simp only [rpow_two] at ht
  exact ht

theorem weak_bubble (hn : 1 ≤ N) (hf : Family m f)
    (hp : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    WeakTo f (bubble N) := by
  intro w hw
  have h : Tendsto (fun i => dot (f i - bubble N) w) atTop (𝓝 0) := by
    have ht := (mass_error hn hf hp).mul_const (massL2 w)
    rw [zero_mul] at ht
    apply tendsto_sq ht
    exact Eventually.of_forall fun i => square_pair_bound
      (((class_two hn hf i).1.memLp_two).sub (bubble_l2 N hn)) hw
  have hh := h.add_const (dot (bubble N) w)
  rw [zero_add,dot_symm (bubble N)] at hh
  apply hh.congr
  intro i
  rw [dot_sub (class_two hn hf i).1.memLp_two (bubble_l2 N hn) hw,dot_symm (bubble N),
    sub_add_cancel,dot_symm]
  rfl

theorem core_pos (hn : 1 ≤ N) : 0 < dot (ballTrial N) (bubble N) := by
  have ht : MemLp (ballTrial N) 2 volume := ballIndicator_memLp _ _ _
  have hi : Integrable (fun x => ballTrial N x * bubble N x) := ht.integrable_mul (bubble_l2 N hn)
  have hn' : ∀ᵐ x, 0 ≤ ballTrial N x * bubble N x :=
    Eventually.of_forall fun x => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
      (bubble_pos N x).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn') ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn' hi).mp hz.symm
  have h0 : (fun x => |ballTrial N x|^2) =ᵐ[volume] 0 := by
    filter_upwards [he] with x hx
    simp [(mul_eq_zero.mp hx).resolve_right (bubble_pos N x).ne']
  have h1 := ballTrial_massL2 hn
  unfold massL2 lebesgue at h1
  rw [integral_congr_ae h0] at h1
  simp at h1

def core (N : ℕ) := min 1 (dot (ballTrial N) (bubble N)/2) / floorCost N

theorem core_const (hn : 1 ≤ N) : 0 < core N ∧ core N ≤ 1 := by
  have ha := core_pos hn
  have hb := floorCost_pos hn
  unfold core
  refine ⟨by positivity,(div_le_one hb).mpr ((min_le_left _ _).trans ?_)⟩
  have := sphereCoefficient_pos hn
  unfold floorCost
  exact le_add_of_nonneg_left (by positivity)

theorem uniform_floor (hn : 1 ≤ N) (hf : Family m f) (hl : ∀ i, 7/4 < m i)
    (hp : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))) :
    ∀ᶠ i in atTop, ∀ᵐ x, (core N * skirt N x)^2 ≤ f i x := by
  have hlim := weak_bubble hn hf hp (ballTrial N) (ballIndicator_memLp N 2 (unitRadius N))
  filter_upwards [hlim.eventually_const_lt (half_lt_self (core_pos hn))] with i hi
  change dot (ballTrial N) (bubble N) / 2 < dot (ballTrial N) (f i) at hi
  rw [dot_symm (ballTrial N) (f i)] at hi
  filter_upwards [radial_floor hn (hl i).le (hf i).2.1 (hf i).2.2,(hf i).2.2.1.2.1] with x hx hx'
  have hc := core_const hn
  have hs := skirt_pos N x
  have h : core N * skirt N x ≤ √(f i x) := by
    rcases le_total (f i x) 1 with h|h
    · unfold core
      rw [div_mul_eq_mul_div,div_le_iff₀ (floorCost_pos hn),mul_comm _ (floorCost N),mul_comm _ (skirt N x)]
      exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hi.le) hs.le).trans (hx h)
    · exact ((mul_le_of_le_one_left hs.le hc.2).trans (skirt_le _ _)).trans
        (by simpa using sqrt_le_sqrt h)
  exact (pow_le_pow_left₀ (mul_pos hc.1 hs).le h 2).trans_eq (sq_sqrt hx')
end Dot042
end
end

-- Difference
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m t : ℝ} {f g d w : Profile N}

theorem dot_diff (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hw : MemLp w 2 volume) (he : ∀ x, t*d x = f x-g x) :
    t*dot d w = dot f w-dot g w := by
  rw [← dot_sub hf hg hw]
  unfold dot
  rw [← integral_const_mul]
  simp only [←mul_assoc,he,Pi.sub_apply]

theorem mixed_diff (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) (hd : Domain m d) (hw : Domain m w)
    (he : ∀ x, t*d x = f x-g x) : t*mixed d w = mixed f w-mixed g w := by
  apply tendsto_nhds_unique _ ((mixed_limit hn hm hu hf hw).sub (mixed_limit hn hm hu hg hw))
  apply ((mixed_limit hn hm hu hd hw).const_mul t).congr'
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with α ha hwin
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hwin.le
  have hdw := dot_diff hf.l2 hg.l2 hw.l2 he
  rw [←show 2/(2/m) = m by field_simp] at hf hg hw
  have h1 := hf.pair_int hw ha hpar.alpha_lt_N hpar
  have h2 := hg.pair_int hw ha hpar.alpha_lt_N hpar
  let K := rieszKernel N α
  have h : t*pairEnergy K d w = pairEnergy K f w - pairEnergy K g w := by
    unfold pairEnergy lebesgue
    rw [←integral_const_mul,←integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards with z
    simp only [pairIntegrand]
    linear_combination K (z.1-z.2)*w z.2*he z.1
  unfold K at h
  unfold mixedSlope
  rw [mul_div_assoc',mul_sub,h,hdw]
  ring

theorem test_int (hm : 1 < m) (hf : Domain m f) (hw : Domain m w)
    (hn : NonnegativeAE f) : Integrable (fun x => (f x)^(m-1)*w x) := by
  have hm0 := zero_lt_one.trans hm
  apply (finite_power_integrable hm0 (hf.lm.abs.add hw.lm.abs)).mono'
    ((hf.l2.aemeasurable.pow_const _).mul hw.l2.aemeasurable).aestronglyMeasurable
  filter_upwards [hn] with x hx
  have h := power_bound hm (f x) (w x) 0 (by simp)
  rw [zero_mul,add_zero,dPower,ite_eq_left hx,mul_assoc,norm_mul,Real.norm_eq_abs m,abs_of_pos hm0] at h
  simp only [absPow,Pi.add_apply,Pi.abs_apply,abs_of_nonneg
    (add_nonneg (abs_nonneg (f x)) (abs_nonneg (w x)))]
  exact le_of_mul_le_mul_left h hm0

def secPower (p a b : ℝ) := if a=b then p*a^(p-1) else (a^p-b^p)/(a-b)
def coef (m a b : ℝ) := m/(2-m)*(secPower (m-1) a b-1)

theorem secPower_mul (p a b : ℝ) : secPower p a b * (a-b) = a^p-b^p := by
  unfold secPower
  split_ifs with h
  · simp [h]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem linear_eq (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : maxer (offset N) m g)
    (hd : Domain m d) (hw : Domain m w) (ht : 0 < t) (he : ∀ x, t*d x = f x-g x) :
    (N:ℝ)*(mixed d w-criticalForm f*dot d w) =
      dot (fun x => coef m (f x) (g x)*w x) d := by
  have hm0 := zero_lt_one.trans hm
  obtain ⟨hF,hf'⟩ := domain_max hn hm0 hu hf
  obtain ⟨hG,hg'⟩ := domain_max hn hm0 hu hg
  have h1 := test_int hm hf' hw hF.1.nonnegative
  have h2 := test_int hm hg' hw hG.1.nonnegative
  have h3 : Integrable (fun x => d x*w x) := hd.l2.integrable_mul hw.l2
  have h12 : Integrable (fun x => (f x)^(m-1)*w x - (g x)^(m-1)*w x) := h1.sub h2
  have hr : t*dot (fun x => coef m (f x) (g x)*w x) d =
      m/(2-m)*(testPair m f w-testPair m g w-t*dot d w) := by
    unfold dot testPair
    rw [←integral_const_mul,←integral_sub h1 h2,←integral_const_mul,
      ←integral_sub h12 (h3.const_mul _),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold coef
    have hh := secPower_mul (m-1) (f x) (g x)
    rw [←he x] at hh
    linear_combination m/(2-m)*w x*hh
  apply mul_left_cancel₀ ht.ne'
  rw [hr,mul_left_comm t,mul_sub,mixed_diff hn hm0 hu hf' hg' hd hw he,
    mul_left_comm t,dot_diff hf'.l2 hg'.l2 hw.l2 he]
  have hge := euler hn hm hu hg hw
  rw [←max_equal hF hG] at hge
  linear_combination euler hn hm hu hf hw - hge
end Dot042
end
end

-- Secant
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

theorem power_between {a b : ℝ} (p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x ∈ Icc (min a b) (max a b), secPower p a b = p*x^(p-1) := by
  have h {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ x ∈ Ioo a b, p*x^(p-1) = (b^p-a^p)/(b-a) := by
    have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => y^p) (p*x^(p-1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    exact exists_hasDerivAt_eq_slope _ _ hab
      (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (ha.trans hx.1))
  rcases lt_trichotomy a b with h'|rfl|h'
  · obtain ⟨x,hx,he⟩ := h ha h'
    refine ⟨x,by rw [min_eq_left h'.le,max_eq_right h'.le]; exact Ioo_subset_Icc_self hx,?_⟩
    rw [secPower,ite_eq_right h'.ne,he,←neg_div_neg_eq,neg_sub,neg_sub]
  · exact ⟨a,by simp,by simp [secPower]⟩
  obtain ⟨x,hx,he⟩ := h hb h'
  refine ⟨x,by rw [min_eq_right h'.le,max_eq_left h'.le]; exact Ioo_subset_Icc_self hx,?_⟩
  rw [secPower,ite_eq_right h'.ne',he]

def slopeCoef (m x : ℝ) := m/(2-m)*((m-1)*x^(m-2)-1)

theorem coef_between {a b : ℝ} (m : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x ∈ Icc (min a b) (max a b), coef m a b = slopeCoef m x := by
  obtain ⟨x,hx,he⟩ := power_between (m-1) ha hb
  exact ⟨x,hx,by rw [coef,he,show m-1-1=m-2 by ring,slopeCoef]⟩

theorem slope_limit {m x : ℕ → ℝ} {b : ℝ} (hm : Tendsto m atTop (𝓝 2))
    (hu : ∀ i, m i < 2) (hx : Tendsto x atTop (𝓝 b)) (hb : 0 < b) :
    Tendsto (fun i => slopeCoef (m i) (x i)) atTop (𝓝 (-2*(1+log b))) := by
  have hlog := hx.log hb.ne'
  let u := fun i => (m i-2)*log (x i)
  have hz : Tendsto u atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using (hm.sub_const 2).mul hlog
  have hd := (continuousAt_dslope_same.mpr (hasDerivAt_exp 0).differentiableAt).tendsto.comp hz
  rw [dslope_same, (hasDerivAt_exp 0).deriv,exp_zero] at hd
  have h := hm.neg.mul (((hm.sub_const 1).mul (hlog.mul hd)).const_add 1)
  rw [mul_one,show (2:ℝ)-1=1 by norm_num,one_mul] at h
  apply h.congr'
  filter_upwards [hx.eventually_const_lt hb] with i hi
  have he := exp_delta (u i)
  unfold slopeCoef
  rw [rpow_def_of_pos hi,mul_comm (log (x i)) (m i-2),div_mul_eq_mul_div,
    eq_div_iff (sub_pos.mpr (hu i)).ne']
  simp only [Function.comp_apply,u] at he ⊢
  linear_combination m i*(m i-1)*he

theorem coef_limit {m a c : ℕ → ℝ} {b : ℝ} (hm : Tendsto m atTop (𝓝 2))
    (hu : ∀ i, m i < 2) (ha : Tendsto a atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 b))
    (hb : 0 < b) :
    Tendsto (fun i => coef (m i) (a i) (c i)) atTop (𝓝 (-2*(1+log b))) := by
  have h (i) : ∃ x ∈ Icc (min (a i) (c i)) (max (a i) (c i)),
      0 < a i → 0 < c i → coef (m i) (a i) (c i) = slopeCoef (m i) x := by
    by_cases h : 0 < a i ∧ 0 < c i
    · obtain ⟨x,hx,he⟩ := coef_between (m i) h.1 h.2
      exact ⟨x,hx,fun _ _ => he⟩
    exact ⟨a i,⟨min_le_left _ _,le_max_left _ _⟩,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose x hx he using h
  have hx' : Tendsto x atTop (𝓝 b) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ha.min hc)
      (by simpa using ha.max hc) (fun i => (hx i).1) (fun i => (hx i).2)
  apply (slope_limit hm hu hx' hb).congr'
  filter_upwards [ha.eventually_const_lt hb,hc.eventually_const_lt hb] with i h1 h2
  exact (he i h1 h2).symm
end Dot042
end
end

-- CoefBound
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

theorem slope_bound {m x : ℝ} (hm : 31/16 ≤ m) (hu : m < 2) (hx : 0 < x) :
    |slopeCoef m x| ≤ 34*(x + x^(-(1:ℝ)/8)) := by
  have hd := sub_pos.mpr hu
  have hm0 : 0 < m := by linarith
  have hp := rpow_pos_of_pos hx (m-2)
  have hn := rpow_pos_of_pos hx (-(1:ℝ)/8)
  have h : |x^(m-2)-1|/(2-m) + x^(m-2) ≤ 17*(x + x^(-(1:ℝ)/8)) := by
    rcases le_total 1 x with h|h
    · have h1 := rpow_le_one_of_one_le_of_nonpos h (by linarith : m-2 ≤ 0)
      have he := add_one_le_exp (log x*(m-2))
      rw [←rpow_def_of_pos hx] at he
      have hl := log_le_sub_one_of_pos hx
      rw [abs_of_nonpos (sub_nonpos.mpr h1),←le_sub_iff_add_le,div_le_iff₀ hd]
      linarith only [he,mul_le_mul_of_nonneg_left hl hd.le,
        mul_le_mul_of_nonneg_left h1 hd.le,mul_pos hd hx,mul_pos hd hn,hd]
    · have h1 := one_le_rpow_of_pos_of_le_one_of_nonpos hx h (by linarith : m-2 ≤ 0)
      have he := mul_le_mul_of_nonneg_right (add_one_le_exp (log x*(2-m))) hp.le
      rw [←rpow_def_of_pos hx,←rpow_add hx,show 2-m+(m-2)=0 by ring,rpow_zero] at he
      have hl := log_le_rpow_div (inv_nonneg.mpr hx.le) (by norm_num : (0:ℝ)<1/16)
      rw [log_inv,inv_rpow hx.le,←rpow_neg hx.le] at hl
      have h2 := mul_le_mul_of_nonneg_right hl hp.le
      rw [div_mul_eq_mul_div,←rpow_add hx] at h2
      have h3 := rpow_le_rpow_of_exponent_ge hx h (by linarith : -(1:ℝ)/8 ≤ -(1/16)+(m-2))
      have h4 := rpow_le_rpow_of_exponent_ge hx h (by linarith : -(1:ℝ)/8 ≤ m-2)
      rw [abs_of_nonneg (sub_nonneg.mpr h1),←le_sub_iff_add_le,div_le_iff₀ hd]
      linarith only [he,mul_le_mul_of_nonneg_left h2 hd.le,mul_le_mul_of_nonneg_left h3 hd.le,
        mul_le_mul_of_nonneg_left h4 hd.le,mul_pos hd hx]
  have he : slopeCoef m x = m*((x^(m-2)-1)/(2-m)-x^(m-2)) := by
    unfold slopeCoef; field_simp; ring
  rw [he,abs_mul,abs_of_pos hm0]
  refine (mul_le_mul hu.le ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (show (2:ℝ)*(17*(x+x^(-(1:ℝ)/8))) = _ by ring)
  rw [abs_div,abs_of_pos hd,abs_of_pos hp]
  exact h

theorem coef_bound {m a b z : ℝ} (hm : 31/16 ≤ m) (hu : m < 2)
    (hz : 0 < z) (ha : z^2 ≤ a) (hb : z^2 ≤ b) :
    |coef m a b| ≤ 34*(a+b+z^(-(1:ℝ)/4)) := by
  have hz2 := pow_pos hz 2
  obtain ⟨x,hx,he⟩ := coef_between m (hz2.trans_le ha) (hz2.trans_le hb)
  have hlo := (le_min ha hb).trans hx.1
  have hhi := hx.2.trans (max_le (le_add_of_nonneg_right (hz2.le.trans hb))
    (le_add_of_nonneg_left (hz2.le.trans ha)))
  rw [he]
  apply (slope_bound hm hu (hz2.trans_le hlo)).trans
  apply mul_le_mul_of_nonneg_left (add_le_add hhi _) (by norm_num)
  refine (rpow_le_rpow_of_nonpos hz2 hlo (by norm_num : -(1:ℝ)/8 ≤ 0)).trans_eq ?_
  rw [←rpow_two,←rpow_mul hz.le]; norm_num
end Dot042
end
end

-- MovingCap
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {F G : ℕ → Profile N} {g : Profile N}

theorem move_zero (hg : Integrable g) (hn : ∀ᵐ x, 0 ≤ g x)
    (hG : ∀ᶠ i in atTop, Integrable (G i))
    (hl : ∀ᵐ x, Tendsto (fun i => G i x) atTop (𝓝 (g x)))
    (ht : Tendsto (fun i => ∫ x, G i x) atTop (𝓝 (∫ x, g x)))
    (hF : ∀ᶠ i in atTop, AEMeasurable (F i) volume)
    (hb : ∀ᶠ i in atTop, ∀ᵐ x, 0 ≤ F i x ∧ F i x ≤ G i x)
    (hz : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x) atTop (𝓝 0) := by
  let H := fun i x => min (G i x - F i x) (g x)
  have hi : ∀ᶠ i in atTop, Integrable (F i) := by
    filter_upwards [hF,hG,hb] with i hi hi' h
    apply hi'.mono' hi.aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hI : ∀ᶠ i in atTop, Integrable (H i) := by
    filter_upwards [hi,hG] with i h1 h2
    exact (h2.sub h1).inf hg
  have hH : Tendsto (fun i => ∫ x, H i x) atTop (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
      (hI.mono fun _ h => h.aestronglyMeasurable) _ hg
    · filter_upwards [hl,hz] with x h1 h2
      simpa only [sub_zero,min_self] using
        (h1.sub h2).min (tendsto_const_nhds (x:=g x))
    · filter_upwards [hb] with i h
      filter_upwards [h,hn] with x hx hx'
      rw [Real.norm_of_nonneg (show 0 ≤ H i x from le_min (sub_nonneg.mpr hx.2) hx')]
      exact min_le_right _ _
  have he := ht.sub hH
  rw [sub_self] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact hb.mono fun _ h => integral_nonneg_of_ae (h.mono fun _ hx => hx.1)
  filter_upwards [hi,hI,hG] with i h1 h2 h3
  rw [le_sub_comm,←integral_sub h3 h1]
  exact integral_mono h2 (h3.sub h1) fun _ => min_le_left _ _

theorem moving_pair {d : ℕ → Profile N} {v w : Profile N}
    (hd : ∀ i, MemLp (d i) 2 volume) (hm : ∀ i, massL2 (d i) = 1)
    (hv : WeakTo d v) (hw : MemLp w 2 volume)
    (hF : ∀ᶠ i in atTop, MemLp (F i) 2 volume)
    (hz : Tendsto (fun i => massL2 (F i-w)) atTop (𝓝 0)) :
    Tendsto (fun i => dot (F i) (d i)) atTop (𝓝 (dot w v)) := by
  have h : Tendsto (fun i => dot (F i-w) (d i)) atTop (𝓝 0) := by
    apply tendsto_sq hz
    filter_upwards [hF] with i hi
    simpa only [dot,hm,mul_one] using square_pair_bound (hi.sub hw) (hd i)
  have hh := h.add (hv w hw)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hF] with i hi
  rw [dot_sub hi hw (hd i)]
  exact sub_add_cancel _ _
end Dot042
end
end

-- SquareCap
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {F G : ℕ → Profile N} {w g : Profile N}

theorem interchange_ae {P : ℕ → Space N → Prop}
    (h : ∀ᶠ i in atTop, ∀ᵐ x, P i x) : ∀ᵐ x, ∀ᶠ i in atTop, P i x := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 h
  have hh : ∀ᵐ x, ∀ i, j ≤ i → P i x := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    exact hj i
  exact hh.mono fun _ hx => eventually_atTop.2 ⟨j,hx⟩

theorem square_cap (hg : Integrable g)
    (hG : ∀ᶠ i in atTop, Integrable (G i))
    (hl : ∀ᵐ x, Tendsto (fun i => G i x) atTop (𝓝 (g x)))
    (ht : Tendsto (fun i => ∫ x, G i x) atTop (𝓝 (∫ x, g x)))
    (hF : ∀ᶠ i in atTop, AEMeasurable (F i) volume)
    (hb : ∀ᶠ i in atTop, ∀ᵐ x, (F i x)^2 ≤ G i x)
    (hw : AEMeasurable w volume)
    (hz : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (w x))) :
    MemLp w 2 volume ∧ (∀ᶠ i in atTop, MemLp (F i) 2 volume) ∧
      Tendsto (fun i => massL2 (F i-w)) atTop (𝓝 0) := by
  have he : ∀ᵐ x, (w x)^2 ≤ g x := by
    filter_upwards [interchange_ae hb,hl,hz] with x hx h1 h2
    exact le_of_tendsto_of_tendsto (h2.pow 2) h1 hx
  have hp : ∀ᵐ x, 0 ≤ g x := he.mono fun _ hx => (sq_nonneg _).trans hx
  have h2 {f u : Profile N} (hf : AEMeasurable f volume)
      (hu : Integrable u) (h : ∀ᵐ x, (f x)^2 ≤ u x) : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    apply hu.mono' (hf.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨h2 hw hg he,?_,?_⟩
  · filter_upwards [hF,hG,hb] with i hi hi' h
    exact h2 hi hi' h
  have hlim : Tendsto (fun i => ∫ x, 2*(G i x+g x)) atTop (𝓝 (∫ x, 2*(g x+g x))) := by
    rw [integral_const_mul,integral_add hg hg]
    apply ((ht.add_const (∫ x, g x)).const_mul 2).congr'
    filter_upwards [hG] with i hi
    rw [integral_const_mul,integral_add hi hg]
  simp only [massL2,lebesgue,Pi.sub_apply,sq_abs]
  apply move_zero (G:=fun i x => 2*(G i x+g x)) (g:=fun x => 2*(g x+g x))
    ((hg.add hg).const_mul _) (hp.mono fun _ hx => by positivity)
    (hG.mono fun _ h => (h.add hg).const_mul _) _ hlim
  · filter_upwards [hF] with i hi
    exact (hi.sub hw).pow_const (2:ℕ)
  · filter_upwards [hb] with i hi
    filter_upwards [hi,he] with x hx hx'
    exact ⟨sq_nonneg _,by nlinarith [sq_nonneg (F i x+w x)]⟩
  · filter_upwards [hz] with x hx
    simpa using (hx.sub_const (w x)).pow 2
  · exact hl.mono fun x hx => (hx.add_const (g x)).const_mul 2
end Dot042
end
end

-- Guard
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ}
def guardFn (N : ℕ) (x : Space N) := core N * skirt N x

theorem guard_range (hn : 1 ≤ N) (x : Space N) : 0 < guardFn N x ∧ guardFn N x ≤ 1 :=
  ⟨mul_pos (core_const hn).1 (skirt_pos N x),
    (mul_le_of_le_one_left (skirt_pos N x).le (core_const hn).2).trans (skirt_le N x)⟩

theorem guard_int (hn : 1 ≤ N) : Integrable (fun x => guardFn N x ^ ((3:ℝ)/2)) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hi : Integrable (fun x : Space N => (1+‖x‖^2)^(-((N:ℝ)* (3/2))/2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    rw [finrank_euclideanSpace_fin]
    linarith
  apply hi.mono' (by apply Measurable.aestronglyMeasurable; unfold guardFn skirt; fun_prop)
  filter_upwards with x
  have hr := unitRadius_pos N
  have hx := norm_nonneg x
  have hp : 0 < ‖x‖+4*unitRadius N+2 := by positivity
  rw [Real.norm_of_nonneg (rpow_nonneg (guard_range hn x).1.le _)]
  refine (rpow_le_rpow (guard_range hn x).1.le
    (mul_le_of_le_one_left (skirt_pos N x).le (core_const hn).2) (by norm_num : (0:ℝ)≤3/2)).trans ?_
  have h : 1+‖x‖^2 ≤ (‖x‖+4*unitRadius N+2)^2 := by nlinarith
  refine le_trans ?_ (rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -((N:ℝ)*(3/2))/2 ≤ 0))
  rw [skirt,←rpow_mul hp.le,←rpow_two,←rpow_mul hp.le]
  exact le_of_eq (by congr 1; ring)

theorem coef_meas (m : ℝ) : Measurable (fun r : ℝ × ℝ => coef m r.1 r.2) := by
  have h : Measurable (fun r : ℝ × ℝ => secPower (m-1) r.1 r.2) := by
    unfold secPower
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop) (by fun_prop)
  exact measurable_const.mul (h.sub measurable_const)

theorem product_bound {m a b z C w : ℝ} (hm : 31/16 ≤ m) (hu : m < 2)
    (hz : 0 < z) (hz' : z ≤ 1) (ha : z^2 ≤ a) (hb : z^2 ≤ b)
    (hc : 0 < C) (hw : |w| ≤ C*z) :
    (coef m a b*w)^2 ≤ (34*C)^2*4*(|a|^2+|b|^2+z^((3:ℝ)/2)) := by
  have hp := add_nonneg ((sq_nonneg _).trans ha) ((sq_nonneg _).trans hb)
  have h : |coef m a b*w| ≤ 34*C*(a+b+z^((3:ℝ)/4)) := by
    rw [abs_mul]
    refine (mul_le_mul (coef_bound hm hu hz ha hb) hw (abs_nonneg _) (by positivity)).trans ?_
    rw [show 34*(a+b+z^(-(1:ℝ)/4))*(C*z) = 34*C*((a+b)*z + z^(-(1:ℝ)/4)*z) by ring,
      ←rpow_add_one hz.ne',show -(1:ℝ)/4+1 = 3/4 by norm_num]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_of_le_one_right hp hz') _) (by positivity)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow (34*C)] at h2
  refine h2.trans ?_
  rw [mul_assoc,sq_abs,sq_abs,show z^((3:ℝ)/2) = (z^((3:ℝ)/4))^2 by
    rw [←rpow_two,←rpow_mul hz.le]; norm_num]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [add_sq_le (a:=a+b) (b:=z^((3:ℝ)/4)),add_sq_le (a:=a) (b:=b),
    sq_nonneg (z^((3:ℝ)/4))]
end Dot042
end
end

-- Product
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f g d : ℕ → Profile N} {w v : Profile N}

def linWeight (w : Profile N) (x : Space N) := -2*(1+log (bubble N x))*w x

def protectedWeight (w : Profile N) : Prop :=
  AEMeasurable w volume ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, |w x| ≤ C*guardFn N x

theorem product_limit (hn : 1 ≤ N) (h : Normalized m f g d) (hw : protectedWeight w) :
    MemLp (linWeight w) 2 volume ∧
    ∀ {v : Profile N}, WeakTo d v →
    Tendsto (fun i => dot (fun x => coef (m i) (f i x) (g i x)*w x) (d i))
      atTop (𝓝 (dot (linWeight w) v)) := by
  obtain ⟨hw,C,hC,hmax⟩ := hw
  let F := fun i x => coef (m i) (f i x) (g i x)*w x
  let K := (34*C)^2*4
  let u := fun x => guardFn N x ^ ((3:ℝ)/2)
  let H := fun (a b : Profile N) x => K*(|a x|^2+|b x|^2+u x)
  have hi : Integrable u := guard_int hn
  have hH {a b : Profile N} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) : Integrable (H a b) :=
    (((sq_int ha).add (sq_int hb)).add hi).const_mul _
  have hI {a b : Profile N} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
      (ha' : massL2 a = 1) (hb' : massL2 b = 1) :
      (∫ x, H a b x) = K*(1+1+∫ x, u x) := by
    have hab : Integrable (fun x => |a x|^2+|b x|^2) := (sq_int ha).add (sq_int hb)
    unfold H
    rw [integral_const_mul,integral_add hab hi]
    have h1 : Integrable (fun x => |a x|^2) := sq_int ha
    have h2 : Integrable (fun x => |b x|^2) := sq_int hb
    rw [integral_add h1 h2]
    unfold massL2 lebesgue at ha' hb'
    rw [ha',hb']
  have hf := fun i => (class_two hn h.left i).1
  have hg := fun i => (class_two hn h.right i).1
  have hB := bubble_l2 N hn
  have hm : massL2 (bubble N) = 1 := by simp only [massL2,sq_abs,lebesgue,bubble_mass N hn]
  have hG : Tendsto (fun i => ∫ x, H (f i) (g i) x) atTop
      (𝓝 (∫ x, H (bubble N) (bubble N) x)) := by
    rw [hI hB hB hm hm]
    apply tendsto_const_nhds.congr
    exact fun i => (hI (hf i).memLp_two (hg i).memLp_two (hf i).moment_two (hg i).moment_two).symm
  have hL : ∀ᵐ x, Tendsto (fun i => H (f i) (g i) x) atTop (𝓝 (H (bubble N) (bubble N) x)) := by
    filter_upwards [h.pointL,h.pointR] with x hl hr
    exact ((((hl.abs.pow 2).add (hr.abs.pow 2)).add_const (u x)).const_mul K)
  have hF : ∀ i, AEMeasurable (F i) volume := fun i =>
    ((coef_meas _).comp_aemeasurable ((hf i).memLp_two.aemeasurable.prodMk
      (hg i).memLp_two.aemeasurable)).mul hw
  have hb : ∀ᶠ i in atTop, ∀ᵐ x, (F i x)^2 ≤ H (f i) (g i) x := by
    filter_upwards [uniform_floor hn h.left h.lower h.pointL,uniform_floor hn h.right h.lower h.pointR,
      h.approach.eventually_const_lt (by norm_num : (31:ℝ)/16 < 2)] with i ha hb hl
    filter_upwards [ha,hb] with x hx hy
    exact product_bound hl.le (h.left i).2.1 (guard_range hn x).1 (guard_range hn x).2 hx hy hC (hmax x)
  have hw' : AEMeasurable (linWeight w) volume :=
    (aemeasurable_const.mul (aemeasurable_const.add (bubble_meas N).aemeasurable.log)).mul hw
  have hz : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (linWeight w x)) := by
    filter_upwards [h.pointL,h.pointR] with x hl hr
    exact (coef_limit h.approach (fun i => (h.left i).2.1) hl hr (bubble_pos N x)).mul_const (w x)
  obtain ⟨h1,h2,h3⟩ := square_cap (hH hB hB) (Eventually.of_forall fun i =>
    hH (hf i).memLp_two (hg i).memLp_two) hL hG (Eventually.of_forall hF) hb hw' hz
  exact ⟨h1,fun {_} hv => moving_pair (fun i => (h.dom i).l2) h.mass hv h1 h2 h3⟩
end Dot042
end
end
