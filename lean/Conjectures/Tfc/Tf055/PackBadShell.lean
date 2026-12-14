import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf055.PackShellFull
import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.PackNegative

-- Conjectures.Tfc.Tf055.CutDomain
section UnitConjecturesTfcTf055CutDomain
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Set
namespace TF55
variable {N : ℕ} {m R : ℝ} {h : Profile N}

private theorem err {a b x y t : ℝ} (ha : |a-b| ≤ 2*t)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |a*x-b*y|^2 ≤ 2*|x-y|^2+8*t*|x|^2 := by
  have e1 : (b*(x-y))^2 ≤ (x-y)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have e2 : ((a-b)*x)^2 ≤ 4*t*x^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_abs (a-b),pow_le_pow_left₀ (abs_nonneg _) ha 2]
  simp only [sq_abs]
  linarith only [e1,e2,sq_nonneg (b*(x-y)-(a-b)*x)]

private theorem incBound (hh : Dot042.Domain m h) (z : Space N) (hz : ‖z‖ < 1) :
    translationError (fun x=>shell x*h x) z ≤
      2*translationError h z+8*‖z‖*massL2 h := by
  have hi : Integrable (fun x => |h x-h (x-z)|^2) volume := by
    simp only [sq_abs]
    exact (hh.l2.sub (memLp_translate hh.l2 z)).integrable_sq
  have hj : Integrable (fun x => |h x|^2) volume := by
    simp only [sq_abs]
    exact hh.l2.integrable_sq
  unfold translationError massL2 lebesgue
  simp only [Pi.sub_apply,TfcTf000.translate]
  rw [← integral_const_mul,← integral_const_mul (8*‖z‖),
    ← integral_add (hi.const_mul 2) (hj.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.const_mul 2).add (hj.const_mul _)) ?_
  filter_upwards with x
  have hl := (shellLip N).dist_le_mul x (x-z)
  rw [Real.dist_eq,NNReal.coe_ofNat,dist_eq_norm,sub_sub_cancel] at hl
  exact err hl (shellBound _).1 (shellBound _).2 (norm_nonneg _) hz.le

private theorem cutBase (hn : 2 ≤ N) (hh : Dot042.Domain m h) :
    Dot042.Domain m (fun x=>shell x*h x) := by
  have hm : ∀ᵐ x ∂volume, ‖shell x*h x‖ ≤ ‖h x‖ := by
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (shellBound _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (shellBound x).2
  have c := (shellLip N).continuous.aestronglyMeasurable (μ:=volume)
  have hi : MemLp (fun x=>shell x*h x) 2 volume := hh.l2.mono (c.mul hh.l2.aestronglyMeasurable) hm
  refine ⟨hh.lm.mono (c.mul hh.lm.aestronglyMeasurable) hm,hi,?_⟩
  have hm' : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have hh' : Integrable (nearIntegrand h) volume := hh.near
  have hk : Integrable (criticalNearKernel N 1) volume :=
    criticalNearKernel_integrable (by omega) one_pos (by exact_mod_cast (show 1<N by omega))
  refine ((hh'.const_mul 2).add (hk.mul_const (8*massL2 h))).mono'
    (hm'.mul (continuous_translationError hi).measurable).aestronglyMeasurable ?_
  let _ : NeZero N := ⟨by omega⟩
  filter_upwards [volume.ae_ne (0 : Space N)] with z hz
  change ‖criticalNearKernel N 0 z * translationError (fun x=>shell x*h x) z‖ ≤
    2*(criticalNearKernel N 0 z * translationError h z)+criticalNearKernel N 1 z*(8*massL2 h)
  by_cases h0 : z ∈ Metric.ball (0:Space N) 1
  · have h1 : ‖z‖ < 1 := by simpa using h0
    rw [criticalNearKernel,criticalNearKernel,indicator_of_mem h0,indicator_of_mem h0,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (show 0 ≤ translationError (fun x=>shell x*h x) z from massL2_nonneg _))]
    apply (mul_le_mul_of_nonneg_left (incBound hh z h1) (by positivity : 0 ≤ ‖z‖^(0-(N:ℝ)))).trans_eq
    rw [show (1:ℝ)-N=0-(N:ℝ)+1 by ring,Real.rpow_add_one (norm_pos_iff.mpr hz).ne']
    ring
  simp only [criticalNearKernel,indicator_of_notMem h0,zero_mul,mul_zero,add_zero,norm_zero,le_refl]

theorem cutDomain (hn : 2 ≤ N) (hr : 0 < R) (hh : Dot042.Domain m h) :
    Dot042.Domain m (fun x=>shell (R⁻¹ • x)*h x) ∧
    Dot042.Domain m (fun x=>shell (R⁻¹ • x)^2*h x) := by
  have cut (f : Profile N) (hf : Dot042.Domain m f) :
      Dot042.Domain m (fun x=>shell (R⁻¹ • x)*f x) := by
    simpa only [smul_inv_smul₀ hr.ne'] using domainScale (cutBase hn (domainScale hf hr)) (inv_pos.mpr hr)
  exact ⟨cut h hh,by simpa only [sq,mul_assoc] using cut _ (cut h hh)⟩

end TF55
end UnitConjecturesTfcTf055CutDomain

-- Conjectures.Tfc.Tf055.CutEnergy
section UnitConjecturesTfcTf055CutEnergy
open MeasureTheory Metric TfcTf000 AlphaZero Set
open Dot042 (mixed dot Domain)
namespace TF55
variable {N : ℕ} {m : ℝ} {g : Profile N}

private lemma dotSelf (g : Profile N) : dot g g = massL2 g := by
  simp only [dot,massL2,lebesgue,←sq,sq_abs]

private lemma mixedSelf (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hg : Domain m g) :
    mixed g g = criticalForm g := by
  have h : g+g = fun x => 2*g x := by ext; simp [two_mul]
  rw [mixed,h,Dot042.energy_scale hn hm hu hg]
  ring

private lemma ballFar (hg : MemLp g 2 volume) (hs : ∀ᵐ x ∂volume, 2 < ‖x‖ → g x = 0) :
    farCorrelationIntegral 0 g ≤ volume.real (ball (0:Space N) 5) * massL2 g := by
  let U := ball (0:Space N) 5
  let F := U.indicator (fun _ => massL2 g)
  have hi : Integrable F volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have he : (∫ z,F z) = volume.real U * massL2 g := by
    rw [show F = _ from rfl,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs,←he]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with z
  by_cases hz : z ∈ U
  · rw [show F z = massL2 g from indicator_of_mem hz _,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (criticalFarKernel_abs_le_one
      (Nat.cast_nonneg N) z)).trans (correlation_abs_le hg z)
  have hnorm : 5 ≤ ‖z‖ := by simpa [U] using hz
  have ec : correlation g z = 0 := by
    have ee : (fun x => g x * g (x-z)) =ᵐ[volume] 0 := by
      filter_upwards [hs,(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae hs]
        with x hx hy
      by_cases h : 2 < ‖x‖
      · simp [hx h]
      have hy' : 2 < ‖x-z‖ := by
        have ht := norm_sub_le x (x-z)
        rw [sub_sub_cancel] at ht
        linarith
      change 2 < ‖x + (-z)‖ → g (x + (-z)) = 0 at hy
      rw [← sub_eq_add_neg] at hy
      simp [hy hy']
    rw [correlation,lebesgue,integral_congr_ae ee]; simp
  rw [ec,mul_zero,norm_zero,show F z = 0 from indicator_of_notMem hz _]

theorem cutEnergy (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Profile N) (R : ℝ), 1 ≤ R → Domain m g →
      (∀ᵐ x ∂volume, 2*R < ‖x‖ → g x=0) →
      criticalForm g ≤ (C+Real.log R)*massL2 g := by
  have hn' : 1 ≤ N := by omega
  have hm' := zero_lt_one.trans hm
  have hp := sphereCoefficient_pos hn'
  let B := volume.real (ball (0:Space N) 5)
  let C := |firstCoefficient N|+1+B/sphereCoefficient N
  have hb : 0 ≤ B := measureReal_nonneg
  have cp : 0 < C := by unfold C;positivity
  have bound (f : Profile N) (hf : Domain m f) (hs : ∀ᵐ x ∂volume, 2 < ‖x‖ → f x = 0) :
      criticalForm f ≤ C*massL2 f := by
    have hh : 0 ≤ nearTranslationIntegral 0 f := integral_nonneg (criticalNearIntegrand_nonneg _ _)
    have h1 := div_nonneg hh (mul_pos two_pos hp).le
    have h2 := div_le_div_of_nonneg_right (ballFar hf.l2 hs) hp.le
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self (firstCoefficient N)) (massL2_nonneg f)
    unfold criticalForm C B
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith only [h1,h2,h3,massL2_nonneg f]
  refine ⟨C,cp,?_⟩
  intro g R hr hg hs
  have hr' := zero_lt_one.trans_le hr
  let f := fun x => g (R • x)
  have hf := domainScale hg hr'
  have hs' : ∀ᵐ x ∂volume, 2 < ‖x‖ → f x = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr'.ne').ae hs]
      with x hx ht
    apply hx
    rw [norm_smul,Real.norm_of_nonneg hr'.le,mul_comm]
    exact mul_lt_mul_of_pos_left ht hr'
  have he := mixedScale hn' hm' hu hg hg hr'
  rw [mixedSelf hn' hm' hu hf,mixedSelf hn' hm' hu hg,dotSelf] at he
  have hd := dotScale g g hr'
  rw [dotSelf,dotSelf] at hd
  have ht := bound f hf hs'
  unfold f at ht
  rw [he,hd] at ht
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr' (-(N:ℝ)))
  linarith only [ht]
end TF55
end UnitConjecturesTfcTf055CutEnergy

-- Conjectures.Tfc.Tf055.BadShell
section UnitConjecturesTfcTf055BadShell
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Set Topology Tf051Proof
namespace TF55
variable {N : ℕ} {p t q m : ℝ} {f h : Profile N}

private theorem region {R : ℝ} (hr : 0<R) (x : Space N) (hx : 0 < shell (R⁻¹ • x)) :
    R < ‖x‖ ∧ ‖x‖ < 2*R := by
  have h := (shellPos _).mp hx
  simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div,
    lt_div_iff₀ hr,div_lt_iff₀ hr,one_mul] using h

private theorem shellDiff (hn : 2 ≤ N) (hm : 1 < m) (hu : m<2)
    (hh : Dot042.Domain m h) (hq : (N:ℝ)<q) {C : ℝ} (hc : 0<C)
    (hb : ∀ᵐ x ∂volume, |h x| ≤ C*wt q x) (hz : (∫ x,h x)=0)
    (δ : ℝ) (hd : 0 < δ) : ∀ᶠ R : ℝ in atTop,
    Dot042.mixed h (fun x => shell (R⁻¹ • x)^2*h x) -
      criticalForm (fun x => shell (R⁻¹ • x)*h x) ≤ δ * R^(-q) := by
  have hi := ((wtInt hq).const_mul C).mono' hh.l2.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb) (f:=h)
  let I := ∫ x : Space N, shell x
  have ip : 0<I := shellInt hn
  have sp := sphereCoefficient_pos (show 1 ≤ N by omega)
  let e := δ*sphereCoefficient N/(C*I)
  have ep : 0 < e := by unfold e; positivity
  filter_upwards [shellFull hn hi hq hc hb ep,eventually_gt_atTop 0] with R hR hr
  let χ := fun x : Space N => shell (R⁻¹ • x)
  let v := fun x : Space N => ∫ y, ((χ x-χ y)/‖x-y‖^N)*h y
  obtain ⟨ha,hd'⟩ := cutDomain hn hr hh
  obtain ⟨hj,eq⟩ := commute (χ:=χ) hn hm hu ((shellLip N).comp (lipschitzWith_smul R⁻¹)) hh ha hd'
  have hs : Integrable χ volume :=
    ((shellLip N).continuous.integrable_of_hasCompactSupport (shellCompact N)).comp_smul
      (inv_ne_zero hr.ne')
  have hs' : (∫ x, χ x) = R^N * I := by
    unfold χ
    rw [Measure.integral_comp_inv_smul_of_nonneg volume shell hr.le,finrank_euclideanSpace_fin,
      smul_eq_mul]
  have hv (x : Space N) (hx : 0 < χ x) : |v x| ≤ e/R^N := by
    obtain ⟨h1,h2⟩ := (shellPos _).mp hx
    have b := hR _ h1.le h2.le
    rw [smul_inv_smul₀ hr.ne',hz,zero_div,mul_zero,sub_zero] at b
    have i : (∫ y,R^N/‖x-y‖^N*(χ x-χ y)*h y) = R^N*v x := by
      unfold v
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    change |∫ y,R^N/‖x-y‖^N*(χ x-χ y)*h y| ≤ e at b
    rwa [i,abs_mul,abs_of_pos (pow_pos hr N),mul_comm,←le_div_iff₀ (pow_pos hr N)] at b
  have j : (∫ x, χ x*h x*v x) ≤ (∫ x, χ x * (C*R^(-q)*(e/R^N))) := by
    apply integral_mono_ae hj (hs.mul_const _)
    filter_upwards [hb] with x hx
    have hn0 : 0 ≤ χ x := (shellBound _).1
    rcases hn0.eq_or_lt with z|hp
    · simp [←z]
    have hq0 : 0<q := lt_of_le_of_lt (Nat.cast_nonneg _) hq
    have hw : wt q x ≤ R^(-q) := Real.rpow_le_rpow_of_nonpos hr
      (by linarith [(region hr x hp).1]) (by linarith)
    have hh' := hx.trans (mul_le_mul_of_nonneg_left hw hc.le)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn0
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul hh' (hv _ hp) (abs_nonneg _) (by positivity)))
  rw [integral_mul_const,hs'] at j
  rw [eq]
  exact (mul_le_mul_of_nonneg_left j (inv_pos.mpr sp).le).trans_eq (by unfold e;field_simp)

private lemma costCut (hk : KernelEq p t f h) (hh : Mode p t f h) (hn : 2 ≤ N)
    {R : ℝ} (hr : 0 < R) {c : ℝ} (hc : ∀ᵐ x ∂volume, R < ‖x‖ → c ≤ pot p t f x) :
    c * massL2 (fun x => shell (R⁻¹ • x)*h x) ≤
    Dot042.mixed h (fun x=> shell (R⁻¹ • x)^2*h x) := by
  let χ := fun x : Space N => shell (R⁻¹ • x)
  have cont : Continuous χ := ((shellLip N).comp (lipschitzWith_smul R⁻¹)).continuous
  have hi (n : ℕ) : Integrable (fun x => pot p t f x*h x^2*χ x^n) volume := by
    apply hh.cost.mul_bdd (c:=1) (cont.pow n).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.pow_apply,norm_pow,Real.norm_of_nonneg (show 0 ≤ χ x from (shellBound _).1)]
    exact pow_le_one₀ (shellBound _).1 (shellBound _).2
  obtain ⟨ha,hb⟩ := cutDomain hn hr hh.dom
  have ih : Integrable (fun x => pot p t f x*(χ x^2*h x)^2) volume := by
    apply (hi 4).congr
    filter_upwards with x
    ring
  have ij : Integrable (fun x => pot p t f x*h x*(χ x^2*h x)) volume := by
    apply (hi 2).congr
    filter_upwards with x
    ring
  rw [←hk _ hb ih]
  simp only [massL2,lebesgue,sq_abs,← integral_const_mul]
  apply integral_mono_ae (ha.l2.integrable_sq.const_mul _) ij
  filter_upwards [hc] with x hx
  change c * (χ x*h x)^2 ≤ pot p t f x*h x*(χ x^2*h x)
  rcases (show 0 ≤ χ x from (shellBound _).1).eq_or_lt with e|e
  · simp [←e]
  exact (mul_le_mul_of_nonneg_right (hx (region hr x e).1) (sq_nonneg _)).trans_eq (by ring)

private lemma absorb {γ c : ℝ} (hg : 0<γ) (hc : 0<c) (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, c/2*R^γ + (A+Real.log R) ≤ c*R^γ-B := by
  filter_upwards [(isLittleO_log_rpow_atTop hg).bound (show 0 < c/4 by positivity),
    (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop ((A+B)/(c/4))),
    eventually_ge_atTop 1] with R hl hb hr
  have rp := zero_lt_one.trans_le hr
  rw [Real.norm_of_nonneg (Real.log_nonneg hr),Real.norm_of_nonneg (Real.rpow_nonneg rp.le _)] at hl
  have bb := (div_le_iff₀ (by positivity : 0 < c/4)).mp hb
  linarith

theorem badShell (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Model p t f h) (hk : KernelEq p t f h) (hz : (∫ x,h x)=0)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ R : ℝ in atTop,
    massL2 (fun x=>shell (R⁻¹ • x)*h x) ≤ ε*R^((N:ℝ)-2*((N:ℝ)/(2/p-1))) := by
  obtain ⟨hm,hmu⟩ := indices hp hu
  obtain ⟨md,_,C,hC,hd⟩ := hh
  obtain ⟨c,B,hc,_,hb⟩ := potGrowth hn hp hu ht hf
  obtain ⟨A,_,ha⟩ := cutEnergy hn hm hmu
  let q := (N:ℝ)/(2/p-1)
  have hq : (N:ℝ) < q := (lt_div_iff₀ (sub_pos.mpr hm)).mpr
    (by nlinarith [show 0 < (N:ℝ) by exact_mod_cast (by omega : 0<N)])
  have hg := sub_pos.mpr hq
  filter_upwards [absorb hg hc A B,shellDiff hn hm hmu md.dom hq hC hd hz
    (c/2*ε) (by positivity),eventually_ge_atTop 1] with R hR hs hr
  have rp := zero_lt_one.trans_le hr
  let g := fun x : Space N => shell (R⁻¹ • x)*h x
  have lo : ∀ᵐ x ∂volume, R < ‖x‖ → c * R^(q-(N:ℝ)) - B ≤ pot p t f x := by
    filter_upwards [hb] with x hx hx'
    apply le_trans _ hx.1
    exact sub_le_sub (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      rp.le (by linarith) hg.le) hc.le) le_rfl
  have up := ha g R hr (cutDomain hn rp md.dom).1 (.of_forall fun x hx => by
    have e : shell (R⁻¹ • x) = 0 := le_antisymm
      (le_of_not_gt fun h => hx.not_ge (region rp x h).2.le) (shellBound _).1
    simp only [g,e,zero_mul])
  have le := costCut hk md hn rp lo
  have lower := mul_le_mul_of_nonneg_right hR (massL2_nonneg g)
  have step : c/2 * R^(q-(N:ℝ)) * massL2 g ≤ c/2*ε * R^(-q) := by
    change _ ≤ Dot042.mixed h _ at le
    unfold g at *
    linarith only [lower,up,le,hs]
  apply le_of_mul_le_mul_left _ (show 0 < c/2 * R^(q-(N:ℝ)) by positivity)
  apply step.trans_eq
  change c/2*ε * R^(-q) = c/2 * R^(q-(N:ℝ)) * (ε * R^((N:ℝ)-2*q))
  rw [show -q = q-(N:ℝ)+((N:ℝ)-2*q) by ring,Real.rpow_add rp]
  ring

end TF55
end UnitConjecturesTfcTf055BadShell
