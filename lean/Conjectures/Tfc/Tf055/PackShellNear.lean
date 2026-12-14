import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf039.CriticalProfileExterior

-- Conjectures.Tfc.Tf055.ShellRows
section UnitConjecturesTfcTf055ShellRows
noncomputable section
open MeasureTheory Set Metric Filter TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
namespace TF55
variable {N : ℕ} {m q B : ℝ} {f : Profile N}

def twiceShell (x : Space N) := shell ((2:ℝ)⁻¹ • x)

theorem twiceShellNonneg (x : Space N) : 0 ≤ twiceShell x := (shellBound _).1

theorem twiceShellSupp {x : Space N} (hx : 0 < twiceShell x) : ‖x‖ < 4 := by
  have he := ((shellPos _).mp hx).2
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)] at he
  linarith

theorem twiceShellInt (N : ℕ) : Integrable (twiceShell (N:=N)) volume := by
  have hm : Continuous (twiceShell (N:=N)) := (shellLip N).continuous.comp
    (by fun_prop)
  apply hm.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space N) 4)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (twiceShellSupp ((twiceShellNonneg x).lt_of_ne (Ne.symm hx))).le

theorem shellRowPos (hp : NonnegativeAE f) (z : Space N) :
    0 ≤ᵐ[volume] fun x=>f (x+z)*twiceShell x := by
  filter_upwards [(measurePreserving_add_right (volume : Measure (Space N)) z).quasiMeasurePreserving.ae hp]
    with x hx using mul_nonneg hx (twiceShellNonneg x)

private theorem shellLocal (hf : MemLp f 2 volume) :
    Integrable ((ball (0:Space N) 1).indicator f) volume := by
  let U := ball (0:Space N) 1
  have hu : MemLp (U.indicator (fun _=> (1:ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1:ℝ) (Or.inr measure_ball_lt_top.ne)
  refine (hf.integrable_mul hu).congr ?_
  filter_upwards with x
  change f x * U.indicator (fun _=> (1:ℝ)) x = U.indicator f x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,indicator_of_mem hx,mul_one]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

private theorem shellCompare {k h : Profile N} (ik : Integrable k volume)
    (ih : Integrable h volume) (hp : NonnegativeAE f) (z : Space N)
    (hdom : ∀ᵐ x ∂volume, f (x+z)*twiceShell x ≤ k (x+z)+B*h x) :
    (∫ x, f (x+z)*twiceShell x) ≤ (∫ x,k x)+B*(∫ x,h x) := by
  have ia : Integrable (fun x=>k (x+z)) volume :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable ik
  refine (integral_mono_of_nonneg (shellRowPos hp z) (ia.add (ih.const_mul B)) hdom).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add ia (ih.const_mul B),integral_add_right_eq_self,integral_const_mul]

theorem shellRowNear (hq : 0 < q) (hf : Dot042.Domain m f) (hp : NonnegativeAE f)
    (hb : 0 ≤ B) (he : ∀ᵐ x ∂volume, 1 ≤ ‖x‖ → f x ≤ B*‖x‖^(-q)) (z : Space N) :
    (∫ x, f (x+z)*twiceShell x) ≤
      (∫ x in ball (0:Space N) 1, f x)+B*(∫ x : Space N, twiceShell x) := by
  let U := ball (0:Space N) 1
  have hz := measurePreserving_add_right (volume : Measure (Space N)) z
  rw [← integral_indicator measurableSet_ball]
  refine shellCompare (shellLocal hf.l2) (twiceShellInt N) hp z ?_
  filter_upwards [hz.quasiMeasurePreserving.ae hp,hz.quasiMeasurePreserving.ae he] with x hx hx'
  change f (x+z)*twiceShell x ≤ U.indicator f (x+z)+B*twiceShell x
  by_cases hu : x+z ∈ U
  · rw [indicator_of_mem hu]
    exact (mul_le_of_le_one_right hx (shellBound _).2).trans
      (le_add_of_nonneg_right (mul_nonneg hb (twiceShellNonneg x)))
  rw [indicator_of_notMem hu,zero_add]
  have h : 1 ≤ ‖x+z‖ := by simpa [U] using hu
  have hi' := (hx' h).trans (mul_le_of_le_one_right hb
    (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hq.le)))
  exact mul_le_mul_of_nonneg_right hi' (twiceShellNonneg x)

theorem shellRowFar (hq : 0 < q) (hp : NonnegativeAE f)
    (hb : 0 ≤ B) (he : ∀ᵐ x ∂volume, 1 ≤ ‖x‖ → f x ≤ B*‖x‖^(-q)) {z : Space N} (hz : 8 < ‖z‖) :
    (∫ x, f (x+z)*twiceShell x) ≤
      B*(‖z‖/2)^(-q)*(∫ x : Space N, twiceShell x) := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (shellRowPos hp _) ((twiceShellInt N).const_mul _)
  filter_upwards [(measurePreserving_add_right (volume : Measure (Space N)) z).quasiMeasurePreserving.ae he]
    with x hx
  rcases (twiceShellNonneg x).eq_or_lt with hu|hu
  · rw [←hu,mul_zero,mul_zero]
  have hx' := twiceShellSupp hu
  have h : ‖z‖/2 ≤ ‖x+z‖ := by
    have := norm_sub_le (x+z) x
    rw [add_sub_cancel_left] at this
    linarith
  exact mul_le_mul_of_nonneg_right ((hx (by linarith : 1 ≤ ‖x+z‖)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) h
      (neg_nonpos.mpr hq.le)) hb)) hu.le
end TF55
end
end UnitConjecturesTfcTf055ShellRows

-- Conjectures.Tfc.Tf055.ShellNear
section UnitConjecturesTfcTf055ShellNear
open MeasureTheory Filter Set TfcTf000 TfcTf000.AlphaZero
namespace TF55

variable {N : ℕ} {f : Profile N} {B : ℝ}

private theorem shellSupport {x : Space N} (hx : shell ((2:ℝ)⁻¹ • x) ≠ 0) :
    2 < ‖x‖ ∧ ‖x‖ < 4 := by
  have h := (shellPos _).mp ((shellBound _).1.lt_of_ne hx.symm)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (two_pos : (0:ℝ)<2))] at h
  constructor <;> linarith

private theorem shellChange (x z : Space N) :
    |shell ((2:ℝ)⁻¹ • (x+z))-shell ((2:ℝ)⁻¹ • x)| ≤ ‖z‖ := by
  have h := (shellLip N).dist_le_mul ((2:ℝ)⁻¹ • (x+z)) ((2:ℝ)⁻¹ • x)
  rw [Real.dist_eq,NNReal.coe_ofNat,dist_eq_norm,← smul_sub,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (two_pos : (0:ℝ)<2))] at h
  linarith only [h]

private theorem shellNearLocal (hb : 0 ≤ B)
    (hf : ∀ᵐ x ∂volume, 1 ≤ ‖x‖ → 0 ≤ f x ∧ f x ≤ B)
    {z : Space N} (hz : ‖z‖ < 1) :
    |∫ x, (f (x+z)-f x)*(shell ((2:ℝ)⁻¹ • (x+z))-shell ((2:ℝ)⁻¹ • x))| ≤
      volume.real (Metric.ball (0 : Space N) 5) * (B * ‖z‖) := by
  let S := Metric.ball (0 : Space N) 5
  have hi : IntegrableOn (fun _ : Space N => B * ‖z‖) S volume :=
    integrableOn_const measure_ball_lt_top.ne
  have he : (∫ x, S.indicator (fun _ => B * ‖z‖) x) = volume.real S * (B * ‖z‖) := by
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  rw [← Real.norm_eq_abs,← he]
  apply norm_integral_le_of_norm_le (hi.integrable_indicator measurableSet_ball)
  filter_upwards [hf,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae hf] with x hx hy
  change 1 ≤ ‖x+z‖ → 0 ≤ f (x+z) ∧ f (x+z) ≤ B at hy
  by_cases h : shell ((2:ℝ)⁻¹ • (x+z)) = shell ((2:ℝ)⁻¹ • x)
  · rw [h,sub_self,mul_zero,norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  have h₁ := norm_add_le x z
  have h₂ : ‖x‖ ≤ ‖x+z‖ + ‖z‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x+z) z
  have hh : 1 ≤ ‖x‖ ∧ 1 ≤ ‖x+z‖ ∧ ‖x‖ < 5 := by
    by_cases hn : shell ((2:ℝ)⁻¹ • x) = 0
    · have h' := shellSupport (x:=x+z) (fun e => h (e.trans hn.symm))
      exact ⟨by linarith,by linarith,by linarith⟩
    have h' := shellSupport hn
    exact ⟨by linarith,by linarith,by linarith⟩
  have hxS : x ∈ S := by simpa only [S,Metric.mem_ball,dist_zero_right] using hh.2.2
  rw [indicator_of_mem hxS,Real.norm_eq_abs,abs_mul]
  apply mul_le_mul _ (shellChange x z) (abs_nonneg _) hb
  exact abs_le.mpr ⟨by linarith [hx hh.1,hy hh.2.1],by linarith [hx hh.1,hy hh.2.1]⟩

theorem shellNear (hn : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Profile N) (B : ℝ), 0 ≤ B →
      (∀ᵐ x ∂volume, 1 ≤ ‖x‖ → 0 ≤ f x ∧ f x ≤ B) →
      |∫ z, nearPair f (fun x => shell ((2:ℝ)⁻¹ • x)) z| ≤ C*B := by
  let _ : NeZero N := ⟨by omega⟩
  have hn' : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  let V := volume.real (Metric.ball (0 : Space N) 5)
  let K := criticalNearKernel N 1
  have hi : Integrable K volume := criticalNearKernel_integrable (by omega) one_pos hn'
  refine ⟨|(∫ z, K z)*V|+1,by positivity,?_⟩
  intro f B hb hf
  have he : (∫ z, K z * (V*B)) ≤ (|(∫ z, K z)*V|+1)*B := by
    rw [integral_mul_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hb
  rw [←Real.norm_eq_abs]
  apply le_trans _ he
  apply norm_integral_le_of_norm_le (hi.mul_const (V*B))
  filter_upwards [volume.ae_ne (0 : Space N)] with z hz
  by_cases h : z ∈ Metric.ball (0 : Space N) 1
  · have h' : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using h
    unfold nearPair K criticalNearKernel
    rw [Real.norm_eq_abs,abs_mul,indicator_of_mem h,indicator_of_mem h,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply (mul_le_mul_of_nonneg_left (shellNearLocal hb hf h')
      (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
    rw [show 1-(N:ℝ)=0-(N:ℝ)+1 by ring, Real.rpow_add_one (norm_pos_iff.mpr hz).ne']
    unfold V
    ring
  · simp only [nearPair,K,criticalNearKernel,indicator_of_notMem h,zero_mul,norm_zero,le_refl]

end TF55
end UnitConjecturesTfcTf055ShellNear

-- Conjectures.Tfc.Tf055.ShellLower
section UnitConjecturesTfcTf055ShellLower
open MeasureTheory TfcTf000 AlphaZero Set
namespace TF55
variable {N : ℕ}

private lemma kernelOnShell (x z : Space N) (hx : 0 < shell ((2:ℝ)⁻¹ • x))
    (hz : x + z ∈ Metric.ball (0:Space N) 1) :
    (5:ℝ)^(0-(N:ℝ)) ≤ criticalFarKernel N 0 z := by
  have he := (shellPos _).mp hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at he
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hl : 1 ≤ ‖z‖ := by
    have h := norm_sub_le (x+z) z
    rw [add_sub_cancel_right] at h
    linarith
  have hu : ‖z‖ ≤ 5 := by
    have h := norm_sub_le (x+z) x
    rw [add_sub_cancel_left] at h
    linarith
  have hn : z ∈ (Metric.ball (0:Space N) 1)ᶜ := by
    simpa only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] using hl
  rw [criticalFarKernel,indicator_of_mem hn]
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hl) hu (by simp)

private theorem rowLower {f : Profile N} (hnn : ∀ᵐ x ∂volume, 0 ≤ f x) (x : Space N)
    (hx : Integrable (fun z => criticalFarKernel N 0 z * (f (x+z)*shell ((2:ℝ)⁻¹ • x))) volume) :
    (5:ℝ)^(0-(N:ℝ))*shell ((2:ℝ)⁻¹ • x)*(∫ y in Metric.ball (0:Space N) 1, f y) ≤
      ∫ z, criticalFarKernel N 0 z * (f (x+z)*shell ((2:ℝ)⁻¹ • x)) := by
  let h : Profile N := fun x => shell ((2:ℝ)⁻¹ • x)
  let k := (5:ℝ)^(0-(N:ℝ))
  let B := Metric.ball (0:Space N) 1
  have hk : 0 < k := by unfold k; positivity
  have hpos (x) : 0 ≤ h x := (shellBound _).1
  let F := fun x z : Space N => criticalFarKernel N 0 z * (f (x+z)*h x)
  change k*h x*(∫ y in B, f y) ≤ ∫ z, F x z
  have he : k*h x*(∫ y in B, f y) = ∫ z, k*h x*B.indicator f (x+z) := by
    rw [integral_const_mul, integral_add_left_eq_self, integral_indicator measurableSet_ball]
  rw [he]
  have hn' := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae hnn
  change ∀ᵐ z ∂volume, 0 ≤ f (x+z) at hn'
  change Integrable (F x) volume at hx
  refine integral_mono_of_nonneg (f := fun z => k*h x*B.indicator f (x+z)) (g := F x) ?_ hx ?_
  · filter_upwards [hn'] with z hz
    change 0 ≤ k*h x*B.indicator f (x+z)
    apply mul_nonneg (mul_nonneg hk.le (hpos x))
    by_cases hb : x+z ∈ B
    · rw [indicator_of_mem hb]; exact hz
    rw [indicator_of_notMem hb]
  · filter_upwards [hn'] with z hz
    change k*h x*B.indicator f (x+z) ≤ F x z
    by_cases h0 : h x = 0
    · simp [h0,F]
    by_cases hb : x+z ∈ B
    · rw [indicator_of_mem hb]
      exact (show k*h x*f (x+z) = k*(f (x+z)*h x) by ring).trans_le
        (mul_le_mul_of_nonneg_right (kernelOnShell x z ((hpos x).lt_of_ne (Ne.symm h0)) hb)
          (mul_nonneg hz (hpos x)))
    rw [indicator_of_notMem hb,mul_zero]
    unfold F
    refine mul_nonneg ?_ (mul_nonneg hz (hpos x))
    unfold criticalFarKernel
    by_cases h : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · rw [indicator_of_mem h]; positivity
    rw [indicator_of_notMem h]

theorem shellLower (hn : 2 ≤ N) {m : ℝ} (hm : 1 < m) (hu : m < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Profile N, Dot042.Domain m f →
      (∀ᵐ x ∂volume, 0 ≤ f x) →
      c*(∫ x in Metric.ball (0:Space N) 1, f x) ≤
        ∫ z, farPair f (fun x => shell ((2:ℝ)⁻¹ • x)) z := by
  let h : Profile N := fun x => shell ((2:ℝ)⁻¹ • x)
  let k := (5:ℝ)^(0-(N:ℝ))
  let B := Metric.ball (0:Space N) 1
  have hk : 0 < k := by unfold k; positivity
  have hpos (x) : 0 ≤ h x := (shellBound _).1
  have hp : 0 < ∫ x, h x := by
    unfold h
    rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N)) shell two_pos.le,
      smul_eq_mul]
    exact mul_pos (by positivity) (shellInt hn)
  refine ⟨k * (∫ x, h x),mul_pos hk hp,?_⟩
  intro f hf hnn
  have hh : Dot042.Domain m h := domainScale (N:=N) (R:=(2:ℝ)⁻¹) (shellDomain hn hm hu) (by positivity)
  let F := fun x z : Space N => criticalFarKernel N 0 z * (f (x+z)*h x)
  have hi := farPair_prod_int hn hm hu hf hh
  have hB : 0 ≤ ∫ x in B, f x := integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  calc
    _ = ∫ x, k*h x*(∫ y in B, f y) := by rw [integral_mul_const,integral_const_mul]
    _ ≤ ∫ x, ∫ z, F x z := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
        mul_nonneg (mul_nonneg hk.le (hpos x)) hB) hi.integral_prod_left
      filter_upwards [hi.prod_right_ae] with x hx
      change Integrable (F x) volume at hx
      exact rowLower hnn x hx
    _ = ∫ z, ∫ x, F x z := integral_integral_swap (f:=F) hi
    _ = _ := by simp only [F,integral_const_mul,farPair,h]

end TF55
end UnitConjecturesTfcTf055ShellLower

-- Conjectures.Tfc.Tf055.ShellUpper
section UnitConjecturesTfcTf055ShellUpper
noncomputable section
open MeasureTheory Set Metric Filter TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
namespace TF55
variable {N : ℕ} {m q B : ℝ} {f : Profile N}

private def shellMajorant (N : ℕ) (q : ℝ) (z : Space N) :=
  let S := ∫ x : Space N, twiceShell x
  (ball (0:Space N) 9).indicator (fun _ => 1+S) z +
    S/(2:ℝ)^(-q)*exteriorPower N 8 (-(N:ℝ)-q) z

private lemma shellMassNN (N : ℕ) : 0 ≤ ∫ x : Space N, twiceShell x :=
  integral_nonneg twiceShellNonneg

private lemma farShell (hq : 0 < q) (hf : Dot042.Domain m f) (hp : NonnegativeAE f)
    (hb : 0 ≤ B) (he : ∀ᵐ x ∂volume, 1 ≤ ‖x‖ → f x ≤ B*‖x‖^(-q)) (z : Space N) :
    farPair f twiceShell z ≤ shellMajorant N q z*((∫ x in ball (0:Space N) 1,f x)+B) := by
  let M := ∫ x in ball (0:Space N) 1, f x
  let S := ∫ x : Space N, twiceShell x
  have hm : 0 ≤ M := integral_nonneg_of_ae (ae_restrict_of_ae hp)
  have hs : 0 ≤ S := shellMassNN N
  have hsum := add_nonneg hm hb
  have hc : 0 ≤ S/(2:ℝ)^(-q) := by positivity
  have hp' : 0 ≤ exteriorPower N 8 (-(N:ℝ)-q) z :=
    indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have hr : 0 ≤ (ball (0:Space N) 9).indicator (fun _ => 1+S) z :=
    indicator_nonneg (fun _ _=>add_nonneg zero_le_one hs) _
  have hk := Dot042.far_nn N z
  unfold farPair
  by_cases hz : 8 < ‖z‖
  · have hz' : 0 < ‖z‖ := by linarith
    have hz₀ : z ∈ (ball (0:Space N) 1)ᶜ := by simp; linarith
    have hz₁ : z ∈ exteriorSet N 8 := hz
    refine (mul_le_mul_of_nonneg_left (shellRowFar hq hp hb he hz) hk).trans ?_
    refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left hr)
      (le_add_of_nonneg_left hm) hb (add_nonneg hr (mul_nonneg hc hp')))
    unfold criticalFarKernel exteriorPower
    rw [indicator_of_mem hz₀,indicator_of_mem hz₁,zero_sub,Real.div_rpow hz'.le two_pos.le,
      sub_eq_add_neg (-(N:ℝ)) q,Real.rpow_add hz']
    exact le_of_eq (by ring)
  have hlt : z ∈ ball (0:Space N) 9 := by simp; linarith
  have hku : criticalFarKernel N 0 z ≤ 1 := by
    unfold criticalFarKernel
    by_cases hx : z ∈ (ball (0:Space N) 1)ᶜ
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hx) (by simp)
    rw [indicator_of_notMem hx]; exact zero_le_one
  refine (mul_le_mul_of_nonneg_left (shellRowNear hq hf hp hb he z) hk).trans ?_
  refine (mul_le_of_le_one_left (add_nonneg hm (mul_nonneg hb hs)) hku).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hc hp')) hsum)
  rw [indicator_of_mem hlt]
  change M+B*S ≤ (1+S)*(M+B)
  nlinarith

theorem shellUpper (hn : 2 ≤ N) (_hm : 1 < m) (_hu : m < 2) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Profile N) (B : ℝ), Dot042.Domain m f → NonnegativeAE f → 0 ≤ B →
      (∀ᵐ x ∂volume, 1 ≤ ‖x‖ → f x ≤ B*‖x‖^(-q)) →
      (∫ z, farPair f (fun x => shell ((2:ℝ)⁻¹ • x)) z) ≤
        C*((∫ x in ball (0:Space N) 1, f x)+B) := by
  have htail := exteriorPower_integrable (N:=N) (by omega) (by norm_num : (0:ℝ)<8)
    (sub_lt_self (-(N:ℝ)) hq)
  have hi : Integrable (shellMajorant N q) volume :=
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball).add
      (htail.const_mul _)
  let C := ∫ z, shellMajorant N q z
  refine ⟨|C|+1,by positivity,?_⟩
  intro f B hf hp hb he
  have hm : 0 ≤ ∫ x in ball (0:Space N) 1, f x := integral_nonneg_of_ae (ae_restrict_of_ae hp)
  have hv : 0 ≤ᵐ[volume] farPair f twiceShell := Eventually.of_forall fun z =>
    mul_nonneg (Dot042.far_nn _ _) (integral_nonneg_of_ae (shellRowPos hp z))
  refine (integral_mono_of_nonneg hv (hi.mul_const _)
    (Eventually.of_forall (farShell hq hf hp hb he))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (add_nonneg hm hb)
end TF55
end
end UnitConjecturesTfcTf055ShellUpper
