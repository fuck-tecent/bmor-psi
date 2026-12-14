import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.Measures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowFailures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.FrameGeometry

section PartOuterBaryEndpoint

open MeasureTheory Filter Finset Real
open scoped ENNReal

namespace Tri.Bary

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_finsetSum_real (I : Finset ι) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ I, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ I, f i x ∂μ) = ∑ i ∈ I, ∫ x, f i x ∂μ := by
  exact integral_finsetSum I h

variable [IsProbabilityMeasure μ]

theorem integral_finsetSum_sq_le (I : Finset ι) (d : Ω → ι → ℝ) (σ : ι → ℝ)
    (hd : ∀ i ∈ I, MemLp (fun x => d x i) 2 μ) (hσ : ∀ i ∈ I, 0 ≤ σ i)
    (hvar : ∀ i ∈ I, expectation μ (fun x => (d x i)^2) ≤ (σ i)^2) :
    expectation μ (fun x => (∑ i ∈ I, |d x i|)^2) ≤ (∑ i ∈ I, σ i)^2 := by
  have hi (i j : ι) (hi : i ∈ I) (hj : j ∈ I) : Integrable (fun x => |d x i| * |d x j|) μ := by
    have h := (hd i hi).integrable_mul (hd j hj)
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul] using h.norm
  have hSq (x : Ω) : (∑ i ∈ I, |d x i|)^2 = ∑ i ∈ I, ∑ j ∈ I, |d x i| * |d x j| := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  unfold expectation
  simp_rw [hSq]
  have hi' (i : ι) (hi' : i ∈ I) : Integrable (fun x => ∑ j ∈ I, |d x i| * |d x j|) μ :=
    integrable_finsetSum I (fun j hj => hi i j hi' hj)
  rw [integral_finsetSum_real I _ hi']
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∫ x, |d x i| * |d x j| ∂μ :=
      sum_congr rfl fun i hI => integral_finsetSum_real I _ (fun j hJ => hi i j hI hJ)
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, σ i*σ j := by
      apply sum_le_sum
      intro i hI
      apply sum_le_sum
      intro j hJ
      refine (integral_abs_product_cauchy (hd i hI) (hd j hJ)).trans ?_
      have hs (k : ι) (hk : k ∈ I) : sqrt (∫ x, (d x k)^2 ∂μ) ≤ σ k :=
        (sqrt_le_sqrt (hvar k hk)).trans_eq (Real.sqrt_sq (hσ k hk))
      exact mul_le_mul (hs i hI) (hs j hJ) (sqrt_nonneg _) (hσ i hI)
    _ = _ := by
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

theorem integral_finsetSum_sq_le_weighted (I : Finset ι) (d : Ω → ι → ℝ) (σ c : ι → ℝ)
    (hd : ∀ i ∈ I, MemLp (fun x => d x i) 2 μ) (hσ : ∀ i ∈ I, 0 ≤ σ i)
    (hc : ∀ i ∈ I, 0 ≤ c i)
    (hvar : ∀ i ∈ I, expectation μ (fun x => (d x i)^2) ≤ (σ i)^2) :
    expectation μ (fun x => (∑ i ∈ I, c i * |d x i|)^2) ≤ (∑ i ∈ I, c i*σ i)^2 := by
  have hvar' (i : ι) (hi : i ∈ I) : expectation μ (fun x => (c i*d x i)^2) ≤ (c i*σ i)^2 := by
    unfold expectation
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hvar i hi) (sq_nonneg _)
  have h := integral_finsetSum_sq_le I (fun x i => c i*d x i) (fun i => c i*σ i)
    (fun i hi => (hd i hi).const_mul _) (fun i hi => mul_nonneg (hc i hi) (hσ i hi)) hvar'
  refine le_trans ?_ h
  apply le_of_eq
  unfold expectation
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [abs_mul,abs_of_nonneg (hc i hi)]

theorem integral_mean_of_endpoint_bounds (I : Finset ι) (d : Ω → ι → ℝ) (σ slope : ι → ℝ)
    (A : Ω → ℝ) {base C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : Integrable A μ)
    (hd : ∀ i ∈ I, MemLp (fun x => d x i) 2 μ) (hσ : ∀ i ∈ I, 0 ≤ σ i)
    (hmean : ∀ i ∈ I, expectation μ (fun x => d x i) = 0)
    (hvar : ∀ i ∈ I, expectation μ (fun x => (d x i)^2) ≤ (σ i)^2)
    (hTaylor : ∀ᵐ x ∂μ, A x-base-(∑ i ∈ I, slope i*d x i) ≤
      C*(∑ i ∈ I, |d x i|)^2+D*(∑ i ∈ I, (d x i)^2)) :
    expectation μ A ≤ base+C*(∑ i ∈ I, σ i)^2+D*(∑ i ∈ I, (σ i)^2) := by
  let lin := fun x => ∑ i ∈ I, slope i*d x i
  let absSum := fun x => ∑ i ∈ I, |d x i|
  let sqSum := fun x => ∑ i ∈ I, (d x i)^2
  have hli (i : ι) (hi : i ∈ I) : Integrable (fun x => slope i*d x i) μ :=
    ((hd i hi).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul _
  have hlin : Integrable lin μ := integrable_finsetSum I hli
  have hsq : Integrable sqSum μ := integrable_finsetSum I (fun i hi => (hd i hi).integrable_sq)
  have hlp : MemLp absSum 2 μ := by
    unfold absSum
    exact memLp_finsetSum I (fun i hi => by simpa only [Real.norm_eq_abs] using (hd i hi).norm)
  have hlin₀ : (∫ x, lin x ∂μ) = 0 := by
    unfold lin
    rw [integral_finsetSum_real I _ hli]
    apply sum_eq_zero
    intro i hi
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (hmean i hi)
  have hsq₀ : (∫ x, sqSum x ∂μ) ≤ ∑ i ∈ I, (σ i)^2 := by
    unfold sqSum
    rw [integral_finsetSum_real I _ (fun i hi => (hd i hi).integrable_sq)]
    exact sum_le_sum hvar
  have ht := integral_mono_ae (f := fun x => A x-base-lin x)
    (g := fun x => C*(absSum x)^2+D*sqSum x)
    ((hA.sub (integrable_const _)).sub hlin) ((hlp.integrable_sq.const_mul _).add (hsq.const_mul _)) hTaylor
  rw [integral_sub (f := fun x => A x-base) (g := lin) (hA.sub (integrable_const _)) hlin,
    integral_sub (f := A) (g := fun _ => base) hA (integrable_const _),
    integral_const,probReal_univ,one_smul,hlin₀,sub_zero,
    integral_add (f := fun x => C*(absSum x)^2) (g := fun x => D*sqSum x)
      (hlp.integrable_sq.const_mul _) (hsq.const_mul _),integral_const_mul,integral_const_mul] at ht
  have hr := add_le_add (mul_le_mul_of_nonneg_left (integral_finsetSum_sq_le I d σ hd hσ hvar) hC)
    (mul_le_mul_of_nonneg_left hsq₀ hD)
  change C*(∫ x, (absSum x)^2 ∂μ)+D*(∫ x, sqSum x ∂μ) ≤ _ at hr
  have h := ht.trans hr
  unfold expectation
  linarith only [h]

theorem integral_rms_of_endpoint_bounds (I : Finset ι) (d : Ω → ι → ℝ) (σ c : ι → ℝ)
    (A : Ω → ℝ) (base : ℝ) (hA : MemLp A 2 μ) (hd : ∀ i ∈ I, MemLp (fun x => d x i) 2 μ)
    (hσ : ∀ i ∈ I, 0 ≤ σ i) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hvar : ∀ i ∈ I, expectation μ (fun x => (d x i)^2) ≤ (σ i)^2)
    (hLip : ∀ᵐ x ∂μ, |A x-base| ≤ ∑ i ∈ I, c i * |d x i|) :
    sqrt (expectation μ (fun x => (A x-base)^2)) ≤ ∑ i ∈ I, c i*σ i := by
  have hp : MemLp (fun x => A x-base) 2 μ := hA.sub (memLp_const _)
  have hq : MemLp (fun x => ∑ i ∈ I, c i * |d x i|) 2 μ := by
    apply memLp_finsetSum I
    intro i hi
    have h : MemLp (fun x => |d x i|) 2 μ := by simpa only [Real.norm_eq_abs] using (hd i hi).norm
    exact h.const_mul _
  have h := integral_mono_ae hp.integrable_sq hq.integrable_sq (show
      (fun x => (A x-base)^2) ≤ᵐ[μ] (fun x => (∑ i ∈ I, c i * |d x i|)^2) by
    filter_upwards [hLip] with x hx
    rw [← sq_abs (A x-base)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hBound := h.trans (integral_finsetSum_sq_le_weighted I d σ c hd hσ hc hvar)
  exact (sqrt_le_sqrt hBound).trans_eq (Real.sqrt_sq (sum_nonneg fun i hi => mul_nonneg (hc i hi) (hσ i hi)))

theorem integral_rms_sum_bounds (I : Finset ι) (F : ι → Ω → ℝ) (r : ι → ℝ)
    (hF : ∀ i ∈ I, MemLp (F i) 2 μ) (hr : ∀ i ∈ I, 0 ≤ r i)
    (hR : ∀ i ∈ I, expectation μ (fun x => (F i x)^2) ≤ (r i)^2) :
    sqrt (expectation μ (fun x => (∑ i ∈ I, F i x)^2)) ≤ ∑ i ∈ I, r i := by
  let A := fun x => ∑ i ∈ I, F i x
  have hA : MemLp A 2 μ := memLp_finsetSum I hF
  have h := integral_rms_of_endpoint_bounds I (fun x i => F i x) r (fun _ => 1) A 0 hA hF hr
    (fun _ _ => zero_le_one) hR (Eventually.of_forall (fun x => by
      simp only [A,sub_zero,one_mul]
      exact abs_sum_le_sum_abs _ _))
  simpa only [sub_zero,one_mul,A] using h

end
end Tri.Bary

end PartOuterBaryEndpoint

section PartStripTaylor

open MeasureTheory Real Set intervalIntegral

namespace Tri

noncomputable section

private theorem denominator_pos {p x : ℝ} (hx : 0 ≤ x) (hp : x < p/2) :
    0 < (p/2)^2-x^2 := by
  rw [show (p/2)^2-x^2 = (p/2-x)*(p/2+x) by ring]
  exact mul_pos (by linarith) (by linarith)

theorem stripKernel_mono {p : ℝ} : MonotoneOn (stripKernel p) (Ico 0 (p/2)) := by
  intro x hx y hy hxy
  unfold stripKernel
  apply one_div_le_one_div_of_le (denominator_pos hy.1 hy.2)
  linarith only [pow_le_pow_left₀ hx.1 hxy 2]

theorem stripKernel_diff_le {p U x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ U) (hp : U < p/2) :
    stripKernel p y-stripKernel p x ≤ (2*U/((p/2)^2-U^2)^2)*(y-x) := by
  have hy₀ : 0 ≤ y := hx.trans hxy
  have hU₀ : 0 ≤ U := hy₀.trans hy
  let A := (p/2)^2-x^2
  let B := (p/2)^2-y^2
  let D := (p/2)^2-U^2
  have hA : 0 < A := denominator_pos hx (hxy.trans_lt (hy.trans_lt hp))
  have hB : 0 < B := denominator_pos hy₀ (hy.trans_lt hp)
  have hD : 0 < D := denominator_pos hU₀ hp
  have hDA : D ≤ A := by dsimp [A,D]; linarith only [pow_le_pow_left₀ hx (hxy.trans hy) 2]
  have hDB : D ≤ B := by dsimp [B,D]; linarith only [pow_le_pow_left₀ hy₀ hy 2]
  change 1/B - 1/A ≤ (2*U/D^2)*(y-x)
  rw [div_sub_div _ _ hB.ne' hA.ne']
  simp only [one_mul,mul_one]
  rw [show A-B = (y-x)*(y+x) by dsimp [A,B]; ring]
  have hnum : (y-x)*(y+x) ≤ 2*U*(y-x) := by
    rw [mul_comm (2*U)]
    exact mul_le_mul_of_nonneg_left (by linarith : y+x ≤ 2*U) (sub_nonneg.mpr hxy)
  have hden : D^2 ≤ B*A := by rw [pow_two]; exact mul_le_mul hDB hDA hD.le hB.le
  calc
    _ ≤ (2*U*(y-x))/D^2 := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by ring


private theorem integral_affine_difference (a b c : ℝ) :
    (∫ x in a..b, x-c) = (b-a)*((a+b)/2-c) := by
  change (∫ x in a..b, id x-c) = _
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable (μ:=volume) a b) intervalIntegrable_const]
  simp only [id_eq,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem harmonicStrip_taylor {p U m x : ℝ} (hm₀ : 0 ≤ m) (hx₀ : 0 ≤ x)
    (hm : m ≤ U) (hx : x ≤ U) (hp : U < p/2) :
    0 ≤ harmonicStrip p x-harmonicStrip p m-stripKernel p m*(x-m) ∧
    harmonicStrip p x-harmonicStrip p m-stripKernel p m*(x-m) ≤
      U/((p/2)^2-U^2)^2*(x-m)^2 := by
  let K := 2*U/((p/2)^2-U^2)^2
  have hm' : m < p/2 := hm.trans_lt hp
  have hx' : x < p/2 := hx.trans_lt hp
  rcases le_total m x with h|h
  · have hi : IntervalIntegrable (stripKernel p) volume m x :=
      (stripKernel_continuousOn hm₀ hx').intervalIntegrable_of_Icc h
    have hc := intervalIntegrable_const (c:=stripKernel p m) (a:=m) (b:=x) (μ:=volume)
    have he : harmonicStrip p x-harmonicStrip p m-stripKernel p m*(x-m) =
        ∫ y in m..x, (stripKernel p y-stripKernel p m) := by
      rw [intervalIntegral.integral_sub hi hc,harmonicStrip_integral hm₀ h hx',
        intervalIntegral.integral_const,smul_eq_mul,mul_comm (x-m)]
    rw [he]
    constructor
    · apply intervalIntegral.integral_nonneg h
      exact fun y hy => sub_nonneg.mpr
        (stripKernel_mono ⟨hm₀,hm'⟩ ⟨hm₀.trans hy.1,hy.2.trans_lt hx'⟩ hy.1)
    · have hb := intervalIntegral.integral_mono_on h (hi.sub hc)
        ((((continuous_id.sub continuous_const).const_mul K).intervalIntegrable m x))
        (fun y hy => stripKernel_diff_le hm₀ hy.1 (hy.2.trans hx) hp)
      refine hb.trans_eq ?_
      rw [intervalIntegral.integral_const_mul]
      change K*(∫ d in m..x, d-m) = _
      rw [integral_affine_difference]
      dsimp only [K]
      ring
  · have hi : IntervalIntegrable (stripKernel p) volume x m :=
      (stripKernel_continuousOn hx₀ hm').intervalIntegrable_of_Icc h
    have hc := intervalIntegrable_const (c:=stripKernel p m) (a:=x) (b:=m) (μ:=volume)
    have he : harmonicStrip p x-harmonicStrip p m-stripKernel p m*(x-m) =
        ∫ y in x..m, (stripKernel p m-stripKernel p y) := by
      rw [intervalIntegral.integral_sub hc hi,harmonicStrip_integral hx₀ h hm',
        intervalIntegral.integral_const,smul_eq_mul]
      ring
    rw [he]
    constructor
    · apply intervalIntegral.integral_nonneg h
      exact fun y hy => sub_nonneg.mpr
        (stripKernel_mono ⟨hx₀.trans hy.1,hy.2.trans_lt hm'⟩ ⟨hm₀,hm'⟩ hy.2)
    · have hcont : Continuous (fun y : ℝ => m-y) := continuous_const.sub continuous_id
      have hb := intervalIntegral.integral_mono_on h (hc.sub hi)
        ((hcont.const_mul K).intervalIntegrable x m)
        (fun y hy => stripKernel_diff_le (hx₀.trans hy.1) hy.2 hm hp)
      refine hb.trans_eq ?_
      rw [intervalIntegral.integral_const_mul]
      have hf : (∫ y in x..m, m-y) = -(∫ y in x..m, y-m) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro y _
        ring
      rw [hf,integral_affine_difference]
      dsimp only [K]
      ring

theorem harmonicStrip_lip {p U x m : ℝ} (hx₀ : 0 ≤ x) (hm₀ : 0 ≤ m)
    (hx : x ≤ U) (hm : m ≤ U) (hU : U < p/2) :
    |harmonicStrip p x-harmonicStrip p m| ≤ stripKernel p U*|x-m| := by
  have hU₀ := hx₀.trans hx
  have helper {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ U) :
      0 ≤ harmonicStrip p b-harmonicStrip p a ∧
      harmonicStrip p b-harmonicStrip p a ≤ stripKernel p U*(b-a) := by
    rw [← harmonicStrip_integral ha hab (hb.trans_lt hU)]
    refine ⟨intervalIntegral.integral_nonneg hab (fun y hy => one_div_nonneg.mpr
      (denominator_pos (ha.trans hy.1) (hy.2.trans_lt (hb.trans_lt hU))).le),?_⟩
    have h := intervalIntegral.integral_mono_on hab
      ((stripKernel_continuousOn ha (hb.trans_lt hU)).intervalIntegrable_of_Icc hab)
      (intervalIntegrable_const (μ:=volume))
      (fun y hy => stripKernel_mono ⟨ha.trans hy.1,hy.2.trans_lt (hb.trans_lt hU)⟩
        ⟨hU₀,hU⟩ (hy.2.trans hb))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)] using h
  rcases le_total m x with h|h
  · obtain ⟨h₁,h₂⟩ := helper hm₀ h hx
    simpa only [abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h)] using h₂
  · obtain ⟨h₁,h₂⟩ := helper hx₀ h hm
    rw [abs_sub_comm (harmonicStrip p x),abs_sub_comm x,
      abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₂

end

end Tri

end PartStripTaylor

section PartOuterBaryStrip

open MeasureTheory Filter Finset Real Tri.Bary
open scoped ENNReal

namespace Tri

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem strip_endpoint_integral_bounds {p U m σ : ℝ} (f : Ω → ℝ) (hU : U < p/2)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ U) (hLp : MemLp f 2 μ)
    (hHLp : MemLp (fun x => harmonicStrip p (f x)) 2 μ)
    (hm : expectation μ f = m) (hvar : expectation μ (fun x => (f x-m)^2) ≤ σ^2) :
    harmonicStrip p m ≤ expectation μ (fun x => harmonicStrip p (f x)) ∧
    expectation μ (fun x => harmonicStrip p (f x)) ≤ harmonicStrip p m+U/((p/2)^2-U^2)^2*σ^2 := by
  let K := U/((p/2)^2-U^2)^2
  let H := fun x => harmonicStrip p (f x)
  let d := fun x => f x-m
  have hfi := hLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hHi := hHLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hdi : Integrable d μ := hfi.sub (integrable_const _)
  have hd2 : MemLp d 2 μ := hLp.sub (memLp_const _)
  have hm₀ : 0 ≤ m := hm ▸ integral_nonneg_of_ae (hf.mono fun _ h => h.1)
  have hmU : m ≤ U := by
    rw [← hm,← expectation_const (μ := μ) U]
    exact integral_mono_ae hfi (integrable_const _) (hf.mono fun _ h => h.2)
  have hK : 0 ≤ K := div_nonneg (hm₀.trans hmU) (sq_nonneg _)
  let e := fun x => H x-harmonicStrip p m-stripKernel p m*d x
  have he : ∀ᵐ x ∂μ, 0 ≤ e x ∧ e x ≤ K*(d x)^2 := by
    filter_upwards [hf] with x hx
    exact harmonicStrip_taylor hm₀ hx.1 hmU hx.2 hU
  have hlin : (∫ x, d x ∂μ) = 0 := by
    unfold d
    rw [integral_sub (f := f) (g := fun _ => m) hfi (integrable_const _),
      integral_const,probReal_univ,one_smul]
    change expectation μ f-m = 0
    rw [hm,sub_self]
  have heq : (∫ x, e x ∂μ) = (∫ x, H x ∂μ)-harmonicStrip p m := by
    unfold e
    rw [integral_sub (f := fun x => H x-harmonicStrip p m) (g := fun x => stripKernel p m*d x)
      (hHi.sub (integrable_const _)) (hdi.const_mul _),
      integral_sub (f := H) (g := fun _ => harmonicStrip p m) hHi (integrable_const _),
      integral_const,probReal_univ,one_smul,integral_const_mul,hlin,mul_zero,sub_zero]
  have ht₀ := integral_nonneg_of_ae (he.mono fun _ h => h.1)
  have ht₁ := integral_mono_ae (f := e) (g := fun x => K*(d x)^2)
    ((hHi.sub (integrable_const _)).sub (hdi.const_mul _)) (hd2.integrable_sq.const_mul _)
    (he.mono fun _ h => h.2)
  rw [heq,integral_const_mul] at ht₁
  rw [heq] at ht₀
  have ht := ht₁.trans (mul_le_mul_of_nonneg_left hvar hK)
  exact ⟨sub_nonneg.mp ht₀,by unfold expectation; linarith only [ht]⟩

theorem strip_integral_mean (I : Finset ι) (left right : Ω → ι → ℝ) (a b L U σa σb : ι → ℝ) {p : ℝ}
    (hL : ∀ i ∈ I, L i < p/2) (hU : ∀ i ∈ I, U i < p/2)
    (hl : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ left x i ∧ left x i ≤ L i)
    (hr : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ right x i ∧ right x i ≤ U i)
    (hLlp : ∀ i ∈ I, MemLp (fun x => left x i) 2 μ) (hRlp : ∀ i ∈ I, MemLp (fun x => right x i) 2 μ)
    (hLLp : ∀ i ∈ I, MemLp (fun x => harmonicStrip p (left x i)) 2 μ)
    (hRLp : ∀ i ∈ I, MemLp (fun x => harmonicStrip p (right x i)) 2 μ)
    (ha : ∀ i ∈ I, expectation μ (fun x => left x i) = a i)
    (hb : ∀ i ∈ I, expectation μ (fun x => right x i) = b i)
    (hva : ∀ i ∈ I, expectation μ (fun x => (left x i-a i)^2) ≤ (σa i)^2)
    (hvb : ∀ i ∈ I, expectation μ (fun x => (right x i-b i)^2) ≤ (σb i)^2) :
    expectation μ (fun x => ∑ i ∈ I, (harmonicStrip p (right x i)-harmonicStrip p (left x i))) ≤
      (∑ i ∈ I, (harmonicStrip p (b i)-harmonicStrip p (a i)))+
        ∑ i ∈ I, (U i/((p/2)^2-(U i)^2)^2)*(σb i)^2 := by
  let Fl := fun i x => harmonicStrip p (left x i)
  let Fr := fun i x => harmonicStrip p (right x i)
  have hfL (i : ι) (hi : i ∈ I) : Integrable (Fl i) μ := (hLLp i hi).integrable (by norm_num)
  have hfR (i : ι) (hi : i ∈ I) : Integrable (Fr i) μ := (hRLp i hi).integrable (by norm_num)
  unfold expectation
  rw [integral_finsetSum_real I (fun i x => Fr i x-Fl i x) (fun i hi => (hfR i hi).sub (hfL i hi)),
    ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [integral_sub (hfR i hi) (hfL i hi)]
  have h1 := (strip_endpoint_integral_bounds (fun x => left x i) (hL i hi)
    (hl.mono fun _ h => h i hi) (hLlp i hi) (hLLp i hi) (ha i hi) (hva i hi)).1
  have h2 := (strip_endpoint_integral_bounds (fun x => right x i) (hU i hi)
    (hr.mono fun _ h => h i hi) (hRlp i hi) (hRLp i hi) (hb i hi) (hvb i hi)).2
  change harmonicStrip p (a i) ≤ ∫ x, Fl i x ∂μ at h1
  change (∫ x, Fr i x ∂μ) ≤ _ at h2
  linarith only [h1,h2]

theorem strip_integral_rms (I : Finset ι) (left right : Ω → ι → ℝ) (a b L U σa σb : ι → ℝ) {p : ℝ}
    (hL : ∀ i ∈ I, L i < p/2) (hU : ∀ i ∈ I, U i < p/2)
    (hLa : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ L i) (hRb : ∀ i ∈ I, 0 ≤ b i ∧ b i ≤ U i)
    (hl : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ left x i ∧ left x i ≤ L i)
    (hr : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ right x i ∧ right x i ≤ U i)
    (hLlp : ∀ i ∈ I, MemLp (fun x => left x i) 2 μ) (hRlp : ∀ i ∈ I, MemLp (fun x => right x i) 2 μ)
    (hLLp : ∀ i ∈ I, MemLp (fun x => harmonicStrip p (left x i)) 2 μ)
    (hRLp : ∀ i ∈ I, MemLp (fun x => harmonicStrip p (right x i)) 2 μ)
    (hσa : ∀ i ∈ I, 0 ≤ σa i) (hσb : ∀ i ∈ I, 0 ≤ σb i)
    (hva : ∀ i ∈ I, expectation μ (fun x => (left x i-a i)^2) ≤ (σa i)^2)
    (hvb : ∀ i ∈ I, expectation μ (fun x => (right x i-b i)^2) ≤ (σb i)^2) :
    sqrt (expectation μ (fun x => ((∑ i ∈ I, (harmonicStrip p (right x i)-harmonicStrip p (left x i)))-
      (∑ i ∈ I, (harmonicStrip p (b i)-harmonicStrip p (a i))))^2)) ≤
      ∑ i ∈ I, (stripKernel p (L i)*σa i+stripKernel p (U i)*σb i) := by
  let H := harmonicStrip p
  let dl := fun i x => H (left x i)-H (a i)
  let dr := fun i x => H (right x i)-H (b i)
  let F := fun i x => dr i x-dl i x
  let ca := fun i => stripKernel p (L i)*σa i
  let cb := fun i => stripKernel p (U i)*σb i
  have nonnegKernel {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < p/2) : 0 ≤ stripKernel p x := by
    unfold stripKernel
    apply one_div_nonneg.mpr
    rw [show (p/2)^2-x^2 = (p/2-x)*(p/2+x) by ring]
    exact mul_nonneg (by linarith only [h₁]) (by linarith only [h₀,h₁])
  have hca (i : ι) (hi : i ∈ I) : 0 ≤ ca i :=
    mul_nonneg (nonnegKernel ((hLa i hi).1.trans (hLa i hi).2) (hL i hi)) (hσa i hi)
  have hcb (i : ι) (hi : i ∈ I) : 0 ≤ cb i :=
    mul_nonneg (nonnegKernel ((hRb i hi).1.trans (hRb i hi).2) (hU i hi)) (hσb i hi)
  have hdl (i : ι) (hi : i ∈ I) : MemLp (dl i) 2 μ := (hLLp i hi).sub (memLp_const _)
  have hdr (i : ι) (hi : i ∈ I) : MemLp (dr i) 2 μ := (hRLp i hi).sub (memLp_const _)
  have hF (i : ι) (hi : i ∈ I) : MemLp (F i) 2 μ := (hdr i hi).sub (hdl i hi)
  have moment (f : Ω → ℝ) {z W s : ℝ} (hF : MemLp f 2 μ) (hH : MemLp (fun x => H (f x)) 2 μ)
      (hz : 0 ≤ z ∧ z ≤ W) (hW : W < p/2) (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ W)
      (hvar : expectation μ (fun x => (f x-z)^2) ≤ s^2) :
      expectation μ (fun x => (H (f x)-H z)^2) ≤ (stripKernel p W*s)^2 := by
    have hs := nonnegKernel (hz.1.trans hz.2) hW
    have hk : MemLp (fun x => f x-z) 2 μ := hF.sub (memLp_const _)
    have hH' : MemLp (fun x => H (f x)-H z) 2 μ := hH.sub (memLp_const _)
    have hx : ∀ᵐ x ∂μ, (H (f x)-H z)^2 ≤ stripKernel p W ^ 2 * (f x-z)^2 := by
      filter_upwards [hf] with x hx
      rw [← sq_abs (H (f x)-H z),← sq_abs (f x-z),← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (harmonicStrip_lip hx.1 hz.1 hx.2 hz.2 hW) 2
    unfold expectation
    refine (integral_mono_ae hH'.integrable_sq (hk.integrable_sq.const_mul _) hx).trans ?_
    rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
  have hvar (i : ι) (hi : i ∈ I) : expectation μ (fun x => (F i x)^2) ≤ (ca i+cb i)^2 := by
    classical
    let q : Bool → Ω → ℝ := fun j x => if j then dr i x else -dl i x
    let v : Bool → ℝ := fun j => if j then cb i else ca i
    have hq (j : Bool) (_ : j ∈ (univ : Finset Bool)) : MemLp (q j) 2 μ := by
      cases j
      · exact (hdl i hi).neg
      · exact hdr i hi
    have hv (j : Bool) (_ : j ∈ (univ : Finset Bool)) : 0 ≤ v j := by cases j; exact hca i hi; exact hcb i hi
    have hqv (j : Bool) (_ : j ∈ (univ : Finset Bool)) :
        expectation μ (fun x => (q j x)^2) ≤ (v j)^2 := by
      cases j
      · change expectation μ (fun x => (-dl i x)^2) ≤ (ca i)^2
        simp only [neg_sq]
        exact moment (fun x => left x i) (hLlp i hi) (hLLp i hi) (hLa i hi) (hL i hi)
          (hl.mono fun _ h => h i hi) (hva i hi)
      · exact moment (fun x => right x i) (hRlp i hi) (hRLp i hi) (hRb i hi) (hU i hi)
          (hr.mono fun _ h => h i hi) (hvb i hi)
    have hg := integral_rms_sum_bounds (μ := μ) univ q v hq hv hqv
    have hge : (fun x => (∑ j : Bool, q j x)^2) = (fun x => (F i x)^2) := by
      funext x
      rw [Fintype.sum_bool]
      change (dr i x + -dl i x)^2 = (dr i x-dl i x)^2
      ring
    have hve : (∑ j : Bool, v j) = ca i+cb i := by rw [Fintype.sum_bool]; exact add_comm _ _
    rw [hge,hve] at hg
    exact (Real.sqrt_le_iff.mp hg).2
  have h := integral_rms_sum_bounds I F (fun i => ca i+cb i) hF (fun i hi => add_nonneg (hca i hi) (hcb i hi)) hvar
  have he : (fun x => ((∑ i ∈ I, (H (right x i)-H (left x i)))-(∑ i ∈ I, (H (b i)-H (a i))))^2) =
      (fun x => (∑ i ∈ I, F i x)^2) := by
    funext x
    congr 1
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold F dl dr
    ring
  change sqrt (expectation μ (fun x => ((∑ i ∈ I, (H (right x i)-H (left x i)))-
    (∑ i ∈ I, (H (b i)-H (a i))))^2)) ≤ _
  rw [he]
  exact h

end
end Tri

end PartOuterBaryStrip

section PartPriceStripMoments

namespace Tri.Price

open MeasureTheory Filter Finset Real Tri.Bary LayerBox

noncomputable section

def stripValue {ι : Type*} (I : Finset ι) (l r : ι → LayerBox.Vertex → ℝ) (p : ℝ)
    (x : EndpointCoordinate) : ℝ :=
  ∑ i ∈ I, (harmonicStrip p (endpointFn (r i) x)-harmonicStrip p (endpointFn (l i) x))

private theorem harmonicStrip_continuousOn {p U : ℝ} (hU : U < p/2) :
    ContinuousOn (harmonicStrip p) (Set.Icc 0 U) := by
  unfold harmonicStrip
  refine ((ContinuousOn.log (continuousOn_const.add continuous_id.continuousOn) ?_).sub
    (ContinuousOn.log (continuousOn_const.sub continuous_id.continuousOn) ?_)).div_const p
  · intro x hx
    change p/2+x ≠ 0
    have := hx.1
    have := hx.2
    linarith
  · intro x hx
    change p/2-x ≠ 0
    have := hx.2
    linarith

private theorem boundedEndpoint_memLp (box : VarianceBox) {p U : ℝ} (hU : U < p/2)
    (e : LayerBox.Vertex → ℝ) (he : ∀ i, e i ∈ Set.Icc 0 U) :
    MemLp (fun x => harmonicStrip p (endpointFn e x)) 2 box.law.measure := by
  apply box.law.memLp_two_of_continuousOn
  apply (harmonicStrip_continuousOn hU).comp (endpointFn_continuous e).continuousOn
  intro x hx
  have hu : UnitPoint (pointOfCoordinate x) := ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩
  unfold endpointFn
  constructor
  · rw [← interp_const 0 (pointOfCoordinate x)]
    exact interp_mono hu (fun i => (he i).1)
  · rw [← interp_const U (pointOfCoordinate x)]
    exact interp_mono hu (fun i => (he i).2)

theorem stripValue_moments {ι : Type*} (box : VarianceBox) (I : Finset ι)
    (l r : ι → LayerBox.Vertex → ℝ) (a b σa σb : ι → ℝ) {p U : ℝ}
    (hU : U < p/2) (hRange : ∀ i ∈ I, ∀ j, 0 ≤ l i j ∧ l i j ≤ r i j ∧ r i j ≤ U)
    (ha : ∀ i ∈ I, box.endpointMean (l i) = a i)
    (hb : ∀ i ∈ I, box.endpointMean (r i) = b i)
    (hσa : ∀ i ∈ I, 0 ≤ σa i) (hσb : ∀ i ∈ I, 0 ≤ σb i)
    (hVa : ∀ i ∈ I, box.endpointVarianceUpper (l i) ≤ (σa i)^2)
    (hVb : ∀ i ∈ I, box.endpointVarianceUpper (r i) ≤ (σb i)^2) :
    let μ := box.law.measure
    let A := stripValue I l r p
    let c := ∑ i ∈ I, (harmonicStrip p (b i)-harmonicStrip p (a i))
    MemLp A 2 μ ∧ 0 ≤ᵐ[μ] A ∧
    expectation μ A ≤ c+U/((p/2)^2-U^2)^2*(∑ i ∈ I, (σb i)^2) ∧
    sqrt (expectation μ (fun x => (A x-c)^2)) ≤ stripKernel p U*(∑ i ∈ I, (σa i+σb i)) := by
  intro μ A c
  let hProb : IsProbabilityMeasure μ := box.law.probability
  let left := fun x i => endpointFn (l i) x
  let right := fun x i => endpointFn (r i) x
  have hl (i : ι) (hi : i ∈ I) (j : LayerBox.Vertex) : l i j ∈ Set.Icc 0 U :=
    ⟨(hRange i hi j).1,(hRange i hi j).2.1.trans (hRange i hi j).2.2⟩
  have hr (i : ι) (hi : i ∈ I) (j : LayerBox.Vertex) : r i j ∈ Set.Icc 0 U :=
    ⟨(hRange i hi j).1.trans (hRange i hi j).2.1,(hRange i hi j).2.2⟩
  have hlp (i : ι) (_ : i ∈ I) : MemLp (fun x => left x i) 2 μ := box.endpoint_memLp (l i)
  have hrp (i : ι) (_ : i ∈ I) : MemLp (fun x => right x i) 2 μ := box.endpoint_memLp (r i)
  have hhl (i : ι) (hi : i ∈ I) : MemLp (fun x => harmonicStrip p (left x i)) 2 μ :=
    boundedEndpoint_memLp box hU (l i) (hl i hi)
  have hhr (i : ι) (hi : i ∈ I) : MemLp (fun x => harmonicStrip p (right x i)) 2 μ :=
    boundedEndpoint_memLp box hU (r i) (hr i hi)
  have hla : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ left x i ∧ left x i ≤ U :=
    (eventually_all_finset I).mpr fun i hi => box.endpoint_in_ae (l i) (hl i hi)
  have hra : ∀ᵐ x ∂μ, ∀ i ∈ I, 0 ≤ right x i ∧ right x i ≤ U :=
    (eventually_all_finset I).mpr fun i hi => box.endpoint_in_ae (r i) (hr i hi)
  have ham (i : ι) (hi : i ∈ I) : expectation μ (fun x => left x i) = a i :=
    (box.endpoint_mean (l i)).trans (ha i hi)
  have hbm (i : ι) (hi : i ∈ I) : expectation μ (fun x => right x i) = b i :=
    (box.endpoint_mean (r i)).trans (hb i hi)
  have haU (i : ι) (hi : i ∈ I) : 0 ≤ a i ∧ a i ≤ U :=
    ha i hi ▸ box.endpoint_mean_in (l i) (hl i hi)
  have hbU (i : ι) (hi : i ∈ I) : 0 ≤ b i ∧ b i ≤ U :=
    hb i hi ▸ box.endpoint_mean_in (r i) (hr i hi)
  have hv₁ (i : ι) (hi : i ∈ I) : expectation μ (fun x => (left x i-a i)^2) ≤ (σa i)^2 := by
    rw [← ha i hi]
    exact (box.endpoint_variance (l i)).trans (hVa i hi)
  have hv₂ (i : ι) (hi : i ∈ I) : expectation μ (fun x => (right x i-b i)^2) ≤ (σb i)^2 := by
    rw [← hb i hi]
    exact (box.endpoint_variance (r i)).trans (hVb i hi)
  refine ⟨memLp_finsetSum I (fun i hi => (hhr i hi).sub (hhl i hi)),?_,?_,?_⟩
  · filter_upwards [hla,hra, layerLaw_unit box.kLaw box.pLaw box.uLaw box.vLaw] with x hx hy hu
    apply sum_nonneg
    intro i hi
    have horder : left x i ≤ right x i := interp_mono hu (fun j => (hRange i hi j).2.1)
    rw [← harmonicStrip_integral (hx i hi).1 horder ((hy i hi).2.trans_lt hU)]
    apply intervalIntegral.integral_nonneg horder
    intro t ht
    unfold stripKernel
    refine one_div_nonneg.mpr ?_
    rw [show (p/2)^2-t^2 = (p/2-t)*(p/2+t) by ring]
    have ht₀ := (hx i hi).1.trans ht.1
    have htU := ht.2.trans (hy i hi).2
    exact mul_nonneg (by linarith) (by linarith)
  · rw [mul_sum]
    have hm := strip_integral_mean (μ := μ) I left right a b (fun _ => U) (fun _ => U) σa σb
      (fun _ _ => hU) (fun _ _ => hU) hla hra hlp hrp hhl hhr ham hbm hv₁ hv₂
    change expectation μ (fun x => ∑ i ∈ I, (harmonicStrip p (right x i)-harmonicStrip p (left x i))) ≤ _
    exact hm
  · rw [mul_sum]
    simpa only [A,c,stripValue,left,right,mul_add] using
      strip_integral_rms (μ := μ) I left right a b (fun _ => U) (fun _ => U) σa σb
      (fun _ _ => hU) (fun _ _ => hU) haU hbU hla hra hlp hrp hhl hhr hσa hσb hv₁ hv₂

end
end Tri.Price

end PartPriceStripMoments

section PartStripInteger

namespace Tri.Price

private theorem strip_fold (N R : ℕ) (ds : Estimates) (m v s : ℕ) :
    ds.foldl (fun (acc : ℕ × ℕ × ℕ) ab =>
      (acc.1+stripNominal N R ab.1.mean ab.2.mean,
        acc.2.1+ab.2.sigma^2,acc.2.2+(ab.1.sigma+ab.2.sigma))) (m,v,s) =
    (m+(ds.map fun ab => stripNominal N R ab.1.mean ab.2.mean).sum,
      v+(ds.map fun ab => ab.2.sigma^2).sum,
      s+(ds.map fun ab => ab.1.sigma+ab.2.sigma).sum) := by
  induction ds generalizing m v s with
  | nil => simp
  | cons ab ds ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem strip_nominal_sum {N R U : ℕ} (ds : Estimates) (hN : 0 < N) (hUR : U < R)
    (hd : ∀ ab ∈ ds, ab.1.mean ≤ ab.2.mean ∧ ab.2.mean ≤ U) :
    (unit:ℝ)*(ds.map fun ab => harmonicStrip (2*((R:ℝ)/N)) ((ab.2.mean:ℝ)/N) -
      harmonicStrip (2*((R:ℝ)/N)) ((ab.1.mean:ℝ)/N)).sum ≤
      ((ds.map fun ab => stripNominal N R ab.1.mean ab.2.mean).sum:ℝ) := by
  induction ds with
  | nil => simp
  | cons ab ds ih =>
    obtain ⟨ha,hb⟩ := hd ab (by simp)
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add (stripNominal_upper hN ha (hb.trans_lt hUR))
      (ih (fun ab hab => hd ab (List.mem_cons_of_mem _ hab)))

private theorem strip_square_sum (N : ℕ) (ds : Estimates) :
    (ds.map fun ab => ((ab.2.sigma:ℝ)/N)^2).sum =
      ((ds.map fun ab => (ab.2.sigma^2:ℕ)).sum : ℝ)/(N:ℝ)^2 := by
  induction ds with
  | nil => simp
  | cons ab ds ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [Nat.cast_add,Nat.cast_pow,div_pow,add_div]

private theorem strip_sigma_sum (N : ℕ) (ds : Estimates) :
    (ds.map fun ab => (ab.1.sigma:ℝ)/N + (ab.2.sigma:ℝ)/N).sum =
      ((ds.map fun ab => (ab.1.sigma+ab.2.sigma:ℕ)).sum:ℝ)/N := by
  induction ds with
  | nil => simp
  | cons ab ds ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add,add_div]

/-- Both integer prices are directed at the common unit. The first sums
the central strip price and its variance correction. The second pays the
root-mean-square contribution of every endpoint. -/
theorem strips_upper {N R U : ℕ} (ds : Estimates) (hN : 0 < N) (hUR : U < R)
    (hd : ∀ ab ∈ ds, ab.1.mean ≤ ab.2.mean ∧ ab.2.mean ≤ U) :
    let r := (R:ℝ)/N
    let u := (U:ℝ)/N
    (unit:ℝ)*((ds.map fun ab => harmonicStrip (2*r) ((ab.2.mean:ℝ)/N) -
        harmonicStrip (2*r) ((ab.1.mean:ℝ)/N)).sum +
      u/(r^2-u^2)^2*(ds.map fun ab => ((ab.2.sigma:ℝ)/N)^2).sum) ≤
        ((strips N R U ds).1:ℝ) ∧
    (unit:ℝ)*stripKernel (2*r) u*
      (ds.map fun ab => (ab.1.sigma:ℝ)/N + (ab.2.sigma:ℝ)/N).sum ≤
        ((strips N R U ds).2:ℝ) := by
  intro r u
  let d := R^2-U^2
  let V := (ds.map fun ab => ab.2.sigma^2).sum
  let S := (ds.map fun ab => ab.1.sigma+ab.2.sigma).sum
  have hN₀ : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsq : U^2 < R^2 := Nat.pow_lt_pow_left hUR (by decide)
  have hd₀ : 0 < d := Nat.sub_pos_of_lt hsq
  have hd₁ : (d:ℝ) ≠ 0 := by exact_mod_cast hd₀.ne'
  have he : r^2-u^2 = (d:ℝ)/(N:ℝ)^2 := by
    dsimp only [r,u,d]
    rw [div_pow,div_pow,←sub_div,Nat.cast_sub hsq.le,Nat.cast_pow,Nat.cast_pow]
  have hKernel : stripKernel (2*r) u = (N:ℝ)^2/(d:ℝ) := by
    rw [stripKernel,show 2*r/2 = r by ring,he,one_div_div]
  have hM := strip_nominal_sum ds hN hUR hd
  have hV : (unit:ℝ)*(u/(r^2-u^2)^2*((V:ℝ)/(N:ℝ)^2)) ≤
      (ceilRatio (unit*N*U*V) (d^2):ℝ) := by
    refine le_trans ?_ (ceilRatio_ge (pow_pos hd₀ 2))
    apply le_of_eq
    rw [he]
    dsimp only [u]
    simp only [Nat.cast_mul,Nat.cast_pow]
    field_simp [hN₀,hd₁]
  have hS : (unit:ℝ)*stripKernel (2*r) u*((S:ℝ)/N) ≤
      (ceilRatio (unit*N*S) d:ℝ) := by
    refine le_trans ?_ (ceilRatio_ge hd₀)
    apply le_of_eq
    rw [hKernel]
    simp only [Nat.cast_mul]
    field_simp [hN₀,hd₁]
  unfold strips
  rw [strip_fold]
  simp only [zero_add,Nat.cast_add]
  constructor
  · rw [mul_add,strip_square_sum]
    exact add_le_add hM hV
  · rw [strip_sigma_sum]
    exact hS

end Tri.Price

end PartStripInteger

section PartSimdResults

namespace Tri.Price

open LayerBox

theorem BandBound.get {b : Box} {es : Estimates} {ws : List Span}
    (h : List.Forall₂ (BandBound b) es ws) (i : Fin ws.length) :
    BandBound b (es.get (i.cast h.length_eq.symm)) (ws.get i) :=
  h.get (i.cast h.length_eq.symm).isLt i.isLt

theorem frame_weight (b : Box) : (frame b).weight = b.weight := rfl
theorem frame_scale (b : Box) : (frame b).scale = b.scale := rfl

theorem fin_sum_get {α : Type*} (ws : List α) (f : α → ℝ) :
    (∑ i : Fin ws.length, f (ws.get i)) = (ws.map f).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Fin.sum_univ_succ]
    rw [← ih]
    congr 1

namespace Valid

variable {b : Box} (hb : Valid b) (hc : b.row.center ≤ 65536)
include hb hc

theorem t_estimates :
    ∃ ws : List Span, Chain angleLow angleHigh ws ∧
      (∀ I ∈ ws, TGood b.lo b.hi b.L b.W b.late I) ∧
      List.Forall₂ (BandBound b) (estimates (frame b) b.variance (tBands (frame b)))
        (liveGaps angleLow angleHigh ws) ∧
      (∀ i : Vertex, ((liveGaps angleLow angleHigh ws).map (fun I => I.b i-I.a i)).sum ≤
        ((vmax (lengthWord (tBands (frame b))) * b.weight : ℕ):ℝ) / b.full) := by
  obtain ⟨ws,hw,hg,hr⟩ := hb.tBands_ok
  have hu (I : Span) (hI : I ∈ liveGaps angleLow angleHigh ws) :
      I.a ≤ I.b ∧ ∀ i, I.b i ≤ 1 :=
    ⟨(hw.bounds.1 I hI).2.1,fun i => ((hw.bounds.1 I hI).2.2 i).trans (by norm_num [angleHigh])⟩
  refine ⟨ws,hw,hg,hr.estimates hb hc ?_,hr.width_bound hb hu hw.bounds.2⟩
  intro I hI i
  exact ⟨((hu I hI).1 i).trans ((hu I hI).2 i),(hu I hI).2 i⟩

theorem d_estimates :
    ∃ (j : DBound) (high : Values) (ws : List Span),
      high = (fun i => let r := corner b.lo b.hi i; max 0 (j.raw (b.L r) r.p (third r))) ∧
      Chain 0 high ws ∧ (∀ I ∈ ws, DGood b.lo b.hi b.L b.W b.late I) ∧
      List.Forall₂ (BandBound b) (estimates (frame b) b.variance (dBands (frame b)).2)
        (liveGaps 0 high ws) ∧
      (∀ i, high i ≤ ((vmax (dBands (frame b)).1 * b.weight : ℕ):ℝ) / b.full) := by
  obtain ⟨j,high,he,hh,hu,ws,hw,hg,hr⟩ := hb.dBands_ok
  refine ⟨j,high,ws,he,hw,hg,hr.estimates hb hc ?_,hh.high hb hu⟩
  intro I hI i
  obtain ⟨_,h₁,h₂⟩ := hw.bounds.1 I hI
  exact ⟨(h₁ i).trans ((h₂ i).trans (hu i)),(h₂ i).trans (hu i)⟩

end Valid
end Tri.Price

end PartSimdResults

section PartPriceStripWindows

namespace Tri.Price

open MeasureTheory Filter Finset Real Tri.Bary LayerBox

noncomputable section

theorem EndBound.endpoint_mean {b : Box} {q : End} {f : Values} (h : EndBound b q f)
    (law : VarianceBox) (hcenter : law.center = b.mean) :
    law.endpointMean f = (q.mean:ℝ)/b.full := by
  rw [VarianceBox.endpointMean,hcenter]
  exact h.1.symm

theorem EndBound.endpoint_variance {b : Box} {q : End} {f : Values} (h : EndBound b q f)
    (law : VarianceBox) (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000) :
    law.endpointVarianceUpper f ≤ ((q.sigma:ℝ)/b.full)^2 := by
  rw [VarianceBox.endpointVarianceUpper,VarianceBox.endpointMean,hcenter,hfactor,div_pow]
  exact h.2

private theorem sum_cast_get {α β : Type*} {es : List α} {ws : List β}
    (h : es.length = ws.length) (f : α → ℝ) :
    (∑ i : Fin ws.length, f (es.get (i.cast h.symm))) = (es.map f).sum := by
  rw [← fin_sum_get]
  exact Fintype.sum_equiv (finCongr h.symm) _ _ (fun _ => rfl)

def stripWindow (b : Box) (D : List Span) : EndpointCoordinate → ℝ :=
  stripValue univ (fun i : Fin D.length => (D.get i).a) (fun i => (D.get i).b)
    (2*((b.rNumer:ℝ)/b.full))

set_option maxHeartbeats 1000000 in
theorem stripWindow_moments {b : Box} (hb : Valid b) (law : VarianceBox)
    (hcenter : law.center = b.mean) (hfactor : law.factor = (b.variance:ℝ)/1000)
    {high : Values} {D T : List Span} (g : Geometric b high D T)
    (hc : b.row.center ≤ 65536) (hR : b.dTop < b.lo.p/2) :
    let S := strips b.full b.rNumer (vmax (dBands (frame b)).1*b.weight)
      (estimates (frame b) b.variance (dBands (frame b)).2)
    JointMoments law.law.measure (stripWindow b D) S.1 S.2 := by
  intro S
  let es := estimates (frame b) b.variance (dBands (frame b)).2
  let U := vmax (dBands (frame b)).1*b.weight
  let p := 2*((b.rNumer:ℝ)/b.full)
  let u := (U:ℝ)/b.full
  have hp : p/2 = b.lo.p/2 := by dsimp [p]; rw [show 2*((b.rNumer:ℝ)/b.full)/2 = (b.rNumer:ℝ)/b.full by ring, hb.radius]
  have hu : u < p/2 := by rw [hp]; exact hR
  have hUR : U < b.rNumer := by
    have h := hR
    rw [← hb.radius] at h
    exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hb.full_pos)).mp h
  have hE : List.Forall₂ (BandBound b) es D := g.dRead.estimates hb hc (by
    intro I hI i
    obtain ⟨_,ha,hb'⟩ := g.dBounds I hI
    exact ⟨(ha i).trans ((hb' i).trans (g.highLe i)), (hb' i).trans (g.highLe i)⟩)
  let e (i : Fin D.length) := es.get (i.cast hE.length_eq.symm)
  let l (i : Fin D.length) := (D.get i).a
  let r (i : Fin D.length) := (D.get i).b
  let m₁ (i : Fin D.length) := ((e i).1.mean:ℝ)/b.full
  let m₂ (i : Fin D.length) := ((e i).2.mean:ℝ)/b.full
  let s₁ (i : Fin D.length) := ((e i).1.sigma:ℝ)/b.full
  let s₂ (i : Fin D.length) := ((e i).2.sigma:ℝ)/b.full
  have hBound (i : Fin D.length) (j : LayerBox.Vertex) : 0 ≤ l i j ∧ l i j ≤ r i j ∧ r i j ≤ u :=
    g.d_bound hb (D.get i) (List.get_mem _ i) j
  have hm₁ (i : Fin D.length) : law.endpointMean (l i) = m₁ i :=
    (BandBound.get hE i).1.endpoint_mean law hcenter
  have hm₂ (i : Fin D.length) : law.endpointMean (r i) = m₂ i :=
    (BandBound.get hE i).2.endpoint_mean law hcenter
  have hs₁ (i : Fin D.length) : law.endpointVarianceUpper (l i) ≤ (s₁ i)^2 :=
    (BandBound.get hE i).1.endpoint_variance law hcenter hfactor
  have hs₂ (i : Fin D.length) : law.endpointVarianceUpper (r i) ≤ (s₂ i)^2 :=
    (BandBound.get hE i).2.endpoint_variance law hcenter hfactor
  obtain ⟨hLp,hpos,hAvg,hRms⟩ := stripValue_moments law univ l r m₁ m₂ s₁ s₂ hu
    (fun i _ => hBound i) (fun i _ => hm₁ i) (fun i _ => hm₂ i)
    (fun i _ => by dsimp [s₁]; positivity) (fun i _ => by dsimp [s₂]; positivity)
    (fun i _ => hs₁ i) (fun i _ => hs₂ i)
  have hOrder : ∀ ab ∈ es, ab.1.mean ≤ ab.2.mean ∧ ab.2.mean ≤ U := by
    intro ab hab
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hab
    let j := i.cast hE.length_eq
    have hcj : j.cast hE.length_eq.symm = i := Fin.ext rfl
    have he : e j = es.get i := congrArg es.get hcj
    have hPos := layerLawMean_unit law.kLaw law.pLaw law.uLaw law.vLaw
    change UnitPoint law.center at hPos
    have hOrd : law.endpointMean (l j) ≤ law.endpointMean (r j) :=
      interp_mono hPos (fun k => (hBound j k).2.1)
    have hHi : law.endpointMean (r j) ≤ u :=
      (law.endpoint_mean_in (r j) (fun k => ⟨(hBound j k).1.trans (hBound j k).2.1,(hBound j k).2.2⟩)).2
    rw [hm₁ j,hm₂ j] at hOrd
    rw [hm₂ j] at hHi
    have hFull : 0 < (b.full:ℝ) := Nat.cast_pos.mpr hb.full_pos
    constructor
    · dsimp only [m₁,m₂] at hOrd
      rw [he] at hOrd
      exact_mod_cast (div_le_div_iff_of_pos_right hFull).mp hOrd
    · dsimp only [m₂,u] at hHi
      rw [he] at hHi
      exact_mod_cast (div_le_div_iff_of_pos_right hFull).mp hHi
  obtain ⟨hAvgNat,hRmsNat⟩ := strips_upper es hb.full_pos hUR hOrder
  have hunit : 0 < (unit:ℝ) := by norm_num [unit]
  have hcenterSum :
      (∑ i : Fin D.length, (harmonicStrip p (m₂ i)-harmonicStrip p (m₁ i))) =
        (es.map fun ab => harmonicStrip p ((ab.2.mean:ℝ)/b.full)-
          harmonicStrip p ((ab.1.mean:ℝ)/b.full)).sum :=
    sum_cast_get hE.length_eq (fun ab => harmonicStrip p ((ab.2.mean:ℝ)/b.full)-harmonicStrip p ((ab.1.mean:ℝ)/b.full))
  have hvarSum : (∑ i : Fin D.length, (s₂ i)^2) =
      (es.map fun ab => ((ab.2.sigma:ℝ)/b.full)^2).sum :=
    sum_cast_get hE.length_eq (fun ab => ((ab.2.sigma:ℝ)/b.full)^2)
  have hrmsSum : (∑ i : Fin D.length, (s₁ i+s₂ i)) =
      (es.map fun ab => (ab.1.sigma:ℝ)/b.full+(ab.2.sigma:ℝ)/b.full).sum :=
    sum_cast_get hE.length_eq (fun ab => (ab.1.sigma:ℝ)/b.full+(ab.2.sigma:ℝ)/b.full)
  refine ⟨hLp,hpos,hAvg.trans ?_,⟨_,hRms.trans ?_⟩⟩
  · rw [hcenterSum,hvarSum,show p/2 = (b.rNumer:ℝ)/b.full by dsimp [p]; ring]
    apply (le_div_iff₀ hunit).mpr
    rw [mul_comm]
    exact hAvgNat
  · rw [hrmsSum]
    apply (le_div_iff₀ hunit).mpr
    convert hRmsNat using 1 <;> ring

end
end Tri.Price

end PartPriceStripWindows
