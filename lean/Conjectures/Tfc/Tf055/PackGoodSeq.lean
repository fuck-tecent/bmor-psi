import Conjectures.Tfc.Tf055.PackBadShell
import Conjectures.Tfc.Tf055.PackNullEL
import Conjectures.Tfc.Tf055.PackMassDim
import Conjectures.Tfc.Tf055.Prior45Low

-- Conjectures.Tfc.Tf055.GoodTest
section UnitConjecturesTfcTf055GoodTest
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

variable {R m : ℝ}

theorem shellSqDom (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hr : 0<R) :
    Domain m (fun x:Space N=>shell (R⁻¹ • x)^2) := by
  simpa only [sq] using
    (cutDomain hn hr (domainScale (shellDomain hn hm hu) (inv_pos.mpr hr))).1

theorem goodRegion (hr : 0<R) (x : Space N) (hx : 0 < shell (R⁻¹ • x)) :
    R < ‖x‖ ∧ ‖x‖ < 2*R := by
  have h := (shellPos _).mp hx
  simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div,
    lt_div_iff₀ hr,div_lt_iff₀ hr,one_mul] using h

theorem goodPotMeas (hf : Champion p t f) : AEStronglyMeasurable (pot p t f) volume := by
  have hm : AEMeasurable f volume := hf.l2.aestronglyMeasurable.aemeasurable
  unfold pot
  exact ((aemeasurable_const.add (aemeasurable_const.mul (hm.pow_const _))).add
    (aemeasurable_const.mul hm.log)).aestronglyMeasurable

end TF55
end
end UnitConjecturesTfcTf055GoodTest

-- Conjectures.Tfc.Tf055.GoodLeft
section UnitConjecturesTfcTf055GoodLeft
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

variable {R q K : ℝ}

theorem goodPotBound (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hq : (N:ℝ)<q) (eq : q=(N:ℝ)/(2/p-1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 1 ≤ R → ∀ᵐ x ∂volume, 0 < shell (R⁻¹ • x) →
      |pot p t f x| ≤ A*R^(q-N) := by
  obtain ⟨c,C,hc,hC,h⟩ := potGrowth hn hp hu ht hf
  rw [←eq] at h
  refine ⟨C*3^(q-N)+C, by positivity, ?_⟩
  intro R hr
  have hr' := zero_lt_one.trans_le hr
  filter_upwards [h] with x hx
  intro hx'
  have hw := (goodRegion hr' x hx').2
  have hd := sub_nonneg.mpr hq.le
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ 1+‖x‖) (by linarith : 1+‖x‖ ≤ 3*R) hd
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr'.le] at he
  have h1 := mul_le_mul_of_nonneg_left he hC.le
  have h2 := mul_le_mul_of_nonneg_left (Real.one_le_rpow hr hd) hC.le
  have hp' : 0 ≤ c*(1+‖x‖)^(q-N) := by positivity
  have hp'' : 0 ≤ C*3^(q-N)*R^(q-N) := by positivity
  exact abs_le.mpr ⟨by linarith only [hp',hp'',hx.1,h2],by linarith only [h1,h2,hx.2]⟩

theorem goodLeft (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (hr : 0 < R)
    (hb : ∀ᵐ x ∂volume, 0 < shell (R⁻¹ • x) → |pot p t f x| ≤ K) :
    (mixed h (fun x=>shell (R⁻¹ • x)^2))^2 ≤
      K^2*(R^(N:ℝ)*massL2 (shell (N:=N)))*massL2 (fun x=>shell (R⁻¹ • x)*h x) := by
  let χ := fun x : Space N => shell (R⁻¹ • x)
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hd := shellSqDom hn hm hm' hr
  have hχ : MemLp χ 2 volume := (domainScale (shellDomain hn hm hm') (inv_pos.mpr hr)).l2
  have hv := goodPotMeas hf
  have hi : Integrable (fun x=>pot p t f x*(χ x^2)^2) volume := by
    refine (hd.l2.integrable_sq.const_mul K).mono' (hv.mul (hd.l2.integrable_sq.aestronglyMeasurable)) ?_
    filter_upwards [hb] with x hx
    change ‖pot p t f x*(χ x^2)^2‖ ≤ K*(χ x^2)^2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (χ x^2))]
    rcases (shellBound (R⁻¹ • x)).1.eq_or_lt with he|he
    · simp [χ,←he]
    exact mul_le_mul_of_nonneg_right (hx he) (sq_nonneg _)
  let g := fun x => pot p t f x*χ x
  have hbound : ∀ᵐ x ∂volume, ‖g x‖ ≤ K*χ x := by
    filter_upwards [hb] with x hx
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shellBound (R⁻¹ • x)).1]
    rcases (shellBound (R⁻¹ • x)).1.eq_or_lt with he|he
    · simp [χ,←he]
    exact mul_le_mul_of_nonneg_right (hx he) he.le
  have hg : MemLp g 2 volume := (hχ.const_mul K).mono' (hv.mul hχ.aestronglyMeasurable) hbound
  have hmass : massL2 g ≤ K^2 * massL2 χ := by
    rw [←P2Mass.massL2_amplitude]
    simp only [massL2,lebesgue,sq_abs]
    apply integral_mono_ae hg.integrable_sq (hχ.const_mul K).integrable_sq
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs] at hx
    exact sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hs : massL2 χ = R^(N:ℝ)*massL2 (shell (N:=N)) := by
    unfold massL2 lebesgue χ
    rw [Real.rpow_natCast]
    simpa only [finrank_euclideanSpace_fin,smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x:Space N=> |shell x|^2) hr.le
  rw [hs] at hmass
  have he := (modeKernel hn hp hu ht hf hh) _ hd hi
  have eq : (∫ x,pot p t f x*h x*(χ x)^2) = ∫ x,g x*(χ x*h x) := by
    apply integral_congr_ae
    filter_upwards with x
    unfold g
    ring
  change mixed h (fun x=>χ x^2) ^ 2 ≤ _
  rw [←he,eq]
  exact (Dot042.square_pair_bound hg (cutDomain hn hr hh.dom).1.l2).trans
    (mul_le_mul_of_nonneg_right hmass (massL2_nonneg _))

end TF55
end
end UnitConjecturesTfcTf055GoodLeft

-- Conjectures.Tfc.Tf055.GoodLimit
section UnitConjecturesTfcTf055GoodLimit
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

private theorem powerShell {R : ℝ} (hr : 0 < R) (q A B D : ℝ) :
    (A*R^(q-N))^2*(R^(N:ℝ)*B)*D = (A^2*B)*(D/R^((N:ℝ)-2*q)) := by
  have h : (R^(q-N))^2 * R^(N:ℝ) = (R^((N:ℝ)-2*q))⁻¹ := by
    rw [sq,←Real.rpow_add hr,←Real.rpow_add hr,←Real.rpow_neg hr.le]
    congr 1
    ring
  rw [mul_pow,div_eq_mul_inv,←h]
  ring

theorem goodLimit {h : ℕ → Profile N} {R : ℕ → ℝ}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hh : ∀ i, Mode p t f (h i)) (tr : Tendsto R atTop atTop)
    (tm : Tendsto (fun i => massL2 (fun x => shell ((R i)⁻¹ • x)*h i x) /
      (R i)^((N:ℝ)-2*((N:ℝ)/(2/p-1)))) atTop (𝓝 0)) :
    Tendsto (fun i => mixed (h i) (fun x=>shell ((R i)⁻¹ • x)^2)) atTop (𝓝 0) := by
  let q := (N:ℝ)/(2/p-1)
  obtain ⟨hm,hm'⟩ := indices hp hu
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq : (N:ℝ)<q := by
    apply (lt_div_iff₀ (sub_pos.mpr hm)).mpr
    nlinarith
  obtain ⟨A,_,ha⟩ := goodPotBound hn hp hu ht hf hq rfl
  have tlim := tm.const_mul (A^2*massL2 (shell (N:=N)))
  rw [mul_zero] at tlim
  have ts : Tendsto (fun i => (mixed (h i) (fun x=>shell ((R i)⁻¹ • x)^2))^2) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => sq_nonneg _) _ tlim
    filter_upwards [tr.eventually (eventually_ge_atTop 1)] with i hi
    have hr := zero_lt_one.trans_le hi
    have he := goodLeft hn hp hu ht hf (hh i) hr (ha _ hi)
    rw [powerShell hr q] at he
    exact he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using ts.sqrt

end TF55
end
end UnitConjecturesTfcTf055GoodLimit

-- Conjectures.Tfc.Tf055.GoodSeq
section UnitConjecturesTfcTf055GoodSeq
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

theorem goodSeq {h : ℕ → Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hh : ∀ i, Mode p t f (h i)) (ho : ∀ i, S.One (h i))
    (hs : TF45.Strong h v) (hv : Mode p t f v) (hv' : S.One v) :
    ∃ r a : ℝ, 0<r ∧ 0<a ∧ ∀ᶠ i in atTop, (∀ᵐ x ∂volume, r ≤ ‖x‖ → h i x ≤ 0) ∧
      (∫ x in Metric.ball (0 : Space N) r, h i x) ≤ -a := by
  obtain ⟨r,hr,hi,htp⟩ := (goodMass hn hp hu ht hf hv hv').2
  let U := Metric.ball (0:Space N) r
  let b := ∫ x in U, v x
  have hb : b < 0 := hi
  refine ⟨r,-b/2,hr,by linarith,?_⟩
  have hu' : MemLp (U.indicator (fun _=> (1:ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1:ℝ) (Or.inr measure_ball_lt_top.ne)
  have hc := TF45.strongPair hu' (fun i=>(hh i).dom.l2) hs
  have he (g : Profile N) :
      (∫ x, U.indicator (fun _=> (1:ℝ)) x*g x) = ∫ x in U, g x := by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈U
    · rw [indicator_of_mem hx,indicator_of_mem hx,one_mul]
    rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  simp only [he] at hc
  unfold S.One at ho
  choose T hT hnp using ho
  let A := {x : Space N | (∀ i, x ∈ T i) ∧ Tendsto (fun i=>h i x) atTop (𝓝 (v x))}
  have ha : ∀ᵐ x ∂volume, x∈A := (ae_all_iff.mpr hT).and hs.point
  obtain ⟨_,_,y,hy,z,hz,_,hyz,hzr,_,py,nz⟩ := htp A ha
  filter_upwards [hc.eventually (gt_mem_nhds (show b < -(-b/2) by linarith)),
    hy.2.eventually (lt_mem_nhds py),hz.2.eventually (gt_mem_nhds nz)] with i hi' py' nz'
  refine ⟨?_,hi'.le⟩
  filter_upwards [hT i] with x hx
  intro hxr
  exact le_of_not_gt fun px => hnp i y (hy.1 i) z (hz.1 i) x hx hyz
    (hzr.trans_le hxr) py' nz' px

end TF55
end
end UnitConjecturesTfcTf055GoodSeq
