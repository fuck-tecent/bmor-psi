import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part018
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part019
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017
import Mathlib.NumberTheory.LSeries.SumCoeff

section
namespace GoldbachDot.HinzHorizontalZeroBound
open Complex Set Metric MeromorphicOn HinzGoodCircle HinzLocalZeroSum
open scoped Classical BigOperators

noncomputable def diskConstant : ℝ := 260 + 5 / Real.log (14/13)

theorem diskConstant_pos : 0<diskConstant := by
  unfold diskConstant
  have hp : 0<Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
  positivity

theorem horizontal_logderiv_data {f : ℂ → ℂ} {B : ℝ}
    (hB : 1≤B) (hf : AnalyticOnNhd ℂ f (closedBall 0 (7/5)))
    (hM : ∀ z∈closedBall (0:ℂ) (7/5), ‖f z‖≤B) (h0 : f 0≠0)
    (hNo : ∀ z∈closedBall (0:ℂ) (7/5), -1<z.re → f z≠0) :
    ∃ S : Finset ℂ, (∀ a∈S, a.re≤ -1 ∧ 0 ≤ divisor f (ball (0:ℂ) (7/5)) a) ∧
      ∃ d : ℂ → ℤ,
      (∀ a∈S, 1≤d a) ∧
      (∀ β : ℝ, -(11/10:ℝ)≤β → β≤ -1 → f (β:ℂ)=0 → (β:ℂ)∈S) ∧
      ∀ x : ℝ, |x|≤1 → -1<x →
        -(logDeriv f (x:ℂ)).re ≤ diskConstant*(Real.log (B/‖f 0‖)+1) -
          ∑ a ∈ S, (d a:ℝ)*(((x:ℂ)-a)⁻¹).re := by
  obtain ⟨R,hRl,hRu,hn⟩ := exists_radius_avoiding_zeros
    (a:=6/5) (b:=13/10) (by norm_num) (by norm_num) (by norm_num) hf h0
  have hfR := hf.mono (closedBall_subset_closedBall (by linarith : R≤(7/5:ℝ)))
  obtain ⟨S,hs,he⟩ := local_log_deriv_decomposition
    (r:=1) (R:=R) (R':=7/5) (by norm_num) (by linarith) (by linarith) hB hf hM h0 hn
  let d := divisor f (ball (0:ℂ) R)
  have hs_ball (a : ℂ) (ha : a∈S) : a∈ball (0:ℂ) R := d.supportWithinDomain ((hs a).mp ha)
  have hsball' (a : ℂ) (ha : a∈S) : a∈closedBall (0:ℂ) (7/5) := by
    exact closedBall_subset_closedBall (by linarith : R≤(7/5:ℝ))
      (ball_subset_closedBall (hs_ball a ha))
  have hzle (a : ℂ) (ha : a∈S) : a.re ≤ -1 := by
    by_contra! h
    have hza := hNo a (hsball' a ha) h
    have hnf := (hfR a (ball_subset_closedBall (hs_ball a ha))).meromorphicNFAt
    have hh := hnf.meromorphicOrderAt_eq_zero_iff.mpr hza
    exact (hs a).mp ha (by
      rw [divisor_apply (hfR.meromorphicOn.mono_set ball_subset_closedBall) (hs_ball a ha),hh]
      simp)
  have hpos (a : ℂ) (ha : a∈S) : 1≤d a := by
    have hn' : d a≠0 := (hs a).mp ha
    have hp : 0≤d a := (hfR.mono ball_subset_closedBall).divisor_nonneg a
    omega
  refine ⟨S,(fun a ha => ⟨hzle a ha,(hf.mono ball_subset_closedBall).divisor_nonneg a⟩),
    d,hpos,?_,?_⟩
  · intro β hβ hβu hzero
    have hab : (β:ℂ)∈ball 0 R := by
      apply mem_ball_zero_iff.mpr
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : β≤0)]
      linarith
    have ho0 : meromorphicOrderAt f 0 = 0 :=
      (hfR 0 (mem_closedBall_self (by linarith))).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
    have hzB := ball_subset_closedBall hab
    have hb := (mem_closedBall_self (by linarith) : (0:ℂ)∈closedBall 0 R)
    have hh := (hfR.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      ⟨⟨0,hb⟩,(convex_closedBall (0:ℂ) R).isPreconnected⟩).mp ⟨0,hb,by simp [ho0]⟩
    apply (hs _).mpr
    rw [divisor_apply (hfR.meromorphicOn.mono_set ball_subset_closedBall) hab]
    intro h
    rw [WithTop.untop₀_eq_zero] at h
    exact ((hfR _ hzB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      (h.resolve_right (hh _ hzB))) hzero
  · intro x hx hxp
    have hz : ‖(x:ℂ)‖≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hx
    have hxin : (x:ℂ)∈closedBall 0 (7/5) := mem_closedBall_zero_iff.mpr (hz.trans (by norm_num))
    have hxn := hNo _ hxin (by simpa using hxp)
    have h := he (x:ℂ) hz hxn
    let A := Real.log (B/‖f 0‖)
    have hA : 0≤A := Real.log_nonneg ((le_div_iff₀ (norm_pos_iff.mpr h0)).mpr
      (by simpa using hM 0 (mem_closedBall_self (by norm_num))))
    have hJ : Real.log (14/13:ℝ) ≤ Real.log ((7/5)/R) := by
      apply Real.log_le_log (by norm_num)
      apply (le_div_iff₀ (by linarith : 0<R)).mpr
      linarith
    have hJpos : 0<Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
    have hδ : (1/5:ℝ) ≤ R-1 := by linarith
    have hn1 : 8*(A+1)*R/(R-1)^2 ≤ 260*(A+1) := by
      have hδ2 : (1/5:ℝ)^2 ≤ (R-1)^2 := pow_le_pow_left₀ (by norm_num) hδ _
      calc
        _ ≤ 8*(A+1)*(13/10)/(1/5:ℝ)^2 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRu.le (by positivity)) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hδ2)
        _ = _ := by ring
    have hn2 : A/Real.log ((7/5)/R)/(R-1) ≤ 5/Real.log (14/13)*(A+1) := by
      have ha1 : A/Real.log ((7/5)/R) ≤ A/Real.log (14/13) :=
        div_le_div_of_nonneg_left hA hJpos hJ
      calc
        _ ≤ (A/Real.log (14/13:ℝ))/(1/5) :=
          (div_le_div_of_nonneg_right ha1 (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hδ)
        _ ≤ ((A+1)/Real.log (14/13:ℝ))/(1/5) := by gcongr; linarith
        _ = _ := by ring
    have ho := h.trans (add_le_add hn1 hn2)
    have hc : 260*(A+1)+5/Real.log (14/13:ℝ)*(A+1)=diskConstant*(A+1) := by
      unfold diskConstant
      ring
    rw [hc] at ho
    have hre := (neg_le_abs ((logDeriv f (x:ℂ) - ∑ a ∈ S, (d a:ℂ)*((x:ℂ)-a)⁻¹).re)).trans
      ((abs_re_le_norm _).trans ho)
    simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero] at hre
    linarith only [hre]

end GoldbachDot.HinzHorizontalZeroBound

end

section
namespace GoldbachDot.HinzAngularDiskData
open Complex Metric Set HinzGoldenSlope HinzGoldenEulerBoundary HinzGoldenEuler
open HinzMitsuiAngularContinuation HinzMitsuiAngularSeries HinzMitsuiNormGrouping HinzAbelContinuation
open HinzEulerDerivative HinzEulerLower
noncomputable section

theorem angular_euler_center_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {z : ℂ} (hz : 1<z.re) :
    Real.exp (-(∑' p : PS, (N p)^(-z.re))) ≤ ‖angularL ht hn hr k z‖ := by
  rw [angularL_logEuler_eq ht hn hr k hz]
  let u (p : PS) := localPower (N p) (W ht hn hr k p) z
  have huv (p : PS) : ‖u p‖ = (N p)^(-z.re) := by
    rw [show u p=localPower (N p) (W ht hn hr k p) z from rfl,
      norm_localPower (by linarith [N_ge_two p]),Wnorm,one_mul]
  have hsum : Summable (fun p : PS => ‖u p‖) := by
    simpa only [huv] using N_summable ht hn hr z.re hz
  have h := euler_norm_lower u hsum (fun p =>
    (localPower_small (N_ge_two p) (Wnorm ht hn hr k p).le hz.le).trans_lt (by norm_num))
  simpa only [huv, u, HinzEulerPositivity.factorL,localLog] using h

theorem angularL_ne_zero_right {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {z : ℂ} (hz : 1<z.re) : angularL ht hn hr k z ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le (angular_euler_center_lower ht hn hr k hz))

noncomputable def onDisk {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (y : ℝ) (w : ℂ) : ℂ :=
  continued (centeredCoeff ht hn hr k) (w+(2+I*(y:ℂ)))

noncomputable def diskMajorant (k : ℤ) (y : ℝ) : ℝ :=
  170*(1+2*Real.pi*|(k:ℝ)|)*(4+|y|)

theorem onDisk_majorant_ge_one (k : ℤ) (y : ℝ) : 1≤diskMajorant k y := by
  unfold diskMajorant
  have h1 : (1:ℝ)≤1+2*Real.pi*|(k:ℝ)| := by
    linarith [show 0 ≤ 2*Real.pi*|(k:ℝ)| by positivity]
  have h2 : (4:ℝ)≤4+|y| := by linarith [abs_nonneg y]
  have h := mul_le_mul h1 h2 (by norm_num) (by positivity)
  nlinarith [Real.pi_pos]

theorem onDisk_analytic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (y : ℝ) : AnalyticOnNhd ℂ (onDisk ht hn hr k y) (closedBall 0 (7/5)) := by
  have hcmp (w : ℂ) (hw : ‖w‖ < 3/2) : (1:ℝ)/2 < (w+(2+I*(y:ℂ))).re := by
    have hle := (neg_le_abs w.re).trans (abs_re_le_norm w)
    simp [Complex.mul_re]
    linarith
  have hdf : DifferentiableOn ℂ (onDisk ht hn hr k y) (ball 0 (3/2)) := by
    unfold onDisk
    apply (angular_centered_holomorphic ht hn hr k).comp ((differentiable_id).add_const _).differentiableOn
    intro w hw
    exact hcmp w (mem_ball_zero_iff.mp hw)
  exact (hdf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by norm_num))

theorem onDisk_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (y : ℝ) {w : ℂ} (hw : w∈closedBall 0 (7/5)) :
    ‖onDisk ht hn hr k y w‖ ≤ diskMajorant k y := by
  let z : ℂ := w+(2+I*(y:ℂ))
  have hwN : ‖w‖≤7/5 := mem_closedBall_zero_iff.mp hw
  have hzr : z.re = w.re+2 := by simp [z,Complex.mul_re]
  have hre : (1:ℝ)/10 ≤ z.re-1/2 := by
    have hle := (neg_le_abs w.re).trans (abs_re_le_norm w)
    linarith
  have hz : ‖z‖≤4+|y| := by
    have h1 : ‖2+I*(y:ℂ)‖ ≤ 2+|y| := by
      simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (2:ℂ) (I*(y:ℂ))
    have h := (norm_add_le w (2+I*(y:ℂ))).trans (add_le_add hwN h1)
    dsimp [z]
    linarith
  have hb := angular_centered_bound ht hn hr k (z:=z) (by linarith)
  have hG : growthConstant r s k=17*(1+2*Real.pi*|(k:ℝ)|) := by simp [growthConstant,modeDensity,hk]
  rw [hG] at hb
  calc
    _ ≤ ‖z‖ *(17*(1+2*Real.pi*|(k:ℝ)|)/(z.re-1/2)) := hb
    _ ≤ (4+|y|)*(17*(1+2*Real.pi*|(k:ℝ)|)/(1/10:ℝ)) := by
      apply mul_le_mul hz (div_le_div_of_nonneg_left (by positivity) (by norm_num) hre)
      · positivity
      · positivity
    _ = _ := by unfold diskMajorant; ring

theorem onDisk_agrees_right {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (y : ℝ) {w : ℂ} (hw : -1<w.re) :
    onDisk ht hn hr k y w = angularL ht hn hr k (w+(2+I*(y:ℂ))) := by
  have hz : 1<(w+(2+I*(y:ℂ))).re := by simp [Complex.mul_re]; linarith
  rw [onDisk,nonzero_mode_agrees ht hn hr k hk hz,angularL,angularCoeff_tsum_eq ht hn hr k _ hz]

theorem onDisk_nonzero_right {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (y : ℝ) {w : ℂ} (hw : -1<w.re) :
    onDisk ht hn hr k y w≠0 := by
  rw [onDisk_agrees_right ht hn hr hk y hw]
  apply angularL_ne_zero_right
  simp [Complex.mul_re]
  linarith

theorem onDisk_center_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {k : ℤ} (hk : k≠0) (y : ℝ) :
    Real.exp (-(∑' p : PS, (N p)^(-2:ℝ))) ≤ ‖onDisk ht hn hr k y 0‖ := by
  rw [onDisk_agrees_right ht hn hr hk y (by norm_num : -1<(0:ℂ).re),zero_add]
  have h := angular_euler_center_lower ht hn hr k (z:=2+I*(y:ℂ)) (by norm_num [Complex.mul_re])
  simpa [Complex.mul_re] using h

end
end GoldbachDot.HinzAngularDiskData

end

section
namespace GoldbachDot.HinzPrincipalTauberianBoundary
open Complex Metric Set Filter HinzPrincipalPole HinzPrincipalLine HinzMitsuiZeroAnglePrincipal
open HinzGoldenSlope HinzGoldenEulerBoundary HinzAngularDiskData
open scoped Topology

theorem regularPrincipal_nonzero_closed {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1≤z.re) : regularPrincipal ht hn hr z ≠ 0 := by
  by_cases hzr : 1<z.re
  · have h1 : z≠1 := by rintro rfl; norm_num at hzr
    rw [regularPrincipal_agrees ht hn hr hzr]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (angularL_ne_zero_right ht hn hr 0 hzr)
  have hre : z.re=1 := hz.antisymm' (le_of_not_gt hzr)
  by_cases h1 : z=1
  · subst z
    exact regularPrincipal_one ht hn hr
  have h0 : z≠0 := by rintro rfl; norm_num at hz
  have hi : z.im≠0 := by
    intro he
    apply h1
    exact Complex.ext (by simp [hre]) (by simp [he])
  have hrepr : z=1+I*(z.im:ℂ) := by apply Complex.ext <;> simp [hre,Complex.mul_re,Complex.mul_im]
  have hp : principalUnit ht hn hr z≠0 := by
    rw [hrepr]
    exact principal_ne_zero_off_pole ht hn hr hi
  have he : regularPrincipal ht hn hr z=(z-1)*principalUnit ht hn hr z := by
    rw [regularPrincipal,regularZeta_eq h0 h1,principalUnit]
    ring
  rw [he]
  exact mul_ne_zero (sub_ne_zero.mpr h1) hp

theorem regularPrincipal_logderiv_continuous {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ContinuousOn (fun z => -logDeriv (regularPrincipal ht hn hr) z) {z : ℂ | 1≤z.re} := by
  let F := regularPrincipal ht hn hr
  have hop : IsOpen {z : ℂ | (1:ℝ)/2<z.re} := isOpen_lt continuous_const Complex.continuous_re
  intro z hz
  have hloc : z∈{u : ℂ | (1:ℝ)/2<u.re} := by change (1:ℝ)/2<z.re; linarith [show 1≤z.re from hz]
  have ha := (regularPrincipal_holomorphic ht hn hr).analyticOnNhd hop z hloc
  have hc : ContinuousAt (logDeriv F) z := by
    rw [show logDeriv F = fun z => deriv F z / F z from rfl]
    exact ha.deriv.continuousAt.div ha.continuousAt (regularPrincipal_nonzero_closed ht hn hr hz)
  exact hc.neg.continuousWithinAt

theorem regularPrincipal_logderiv_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) :
    -logDeriv (regularPrincipal ht hn hr) z = -logDeriv (angularL ht hn hr 0) z - 1/(z-1) := by
  let F := regularPrincipal ht hn hr
  have hopen : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hzz : z∈{u : ℂ | 1<u.re} := hz
  have he : angularL ht hn hr 0 =ᶠ[𝓝 z] fun w => F w/(w-1) := by
    filter_upwards [hopen.mem_nhds hzz] with w hw
    have hw1 : w-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hw)
    simp only [F,regularPrincipal_agrees ht hn hr hw]
    field_simp
  have hdF : DifferentiableAt ℂ F z := by
    have hloc : z∈{u : ℂ | (1:ℝ)/2<u.re} := by change (1:ℝ)/2<z.re; linarith
    exact (regularPrincipal_holomorphic ht hn hr).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hloc)
  have hF : F z≠0 := regularPrincipal_nonzero_closed ht hn hr hz.le
  have hv : z-1≠0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hz)
  have hdX : DifferentiableAt ℂ (fun w : ℂ => w-1) z := differentiableAt_id.sub_const _
  have heq : logDeriv (angularL ht hn hr 0) z = logDeriv F z - (z-1)⁻¹ := by
    rw [(logDeriv_congr_nhds he).eq_of_nhds]
    change logDeriv (F / fun w : ℂ => w-1) z = _
    rw [logDeriv_div z hF hv hdF hdX]
    have hdx : HasDerivAt (fun w : ℂ => w-1) 1 z := (hasDerivAt_id _).sub_const _
    have hdl : logDeriv (fun w : ℂ => w-1) z = (z-1)⁻¹ := by
      rw [logDeriv_apply,hdx.deriv,one_div]
    rw [hdl]
  rw [heq,one_div]
  change -logDeriv F z = - (logDeriv F z - (z-1)⁻¹) - (z-1)⁻¹
  ring

end GoldbachDot.HinzPrincipalTauberianBoundary

end

section
namespace GoldbachDot.HinzEulerPrimePowers
open Complex HinzEulerDerivative

noncomputable def powerTerm (n : ℝ) (w z : ℂ) (j : ℕ) : ℂ :=
  (Real.log n:ℂ)*(localPower n w z)^(j+1)

theorem powerTerm_hasSum {n : ℝ} (hn : 2≤n) {w z : ℂ} (hw : ‖w‖≤1) (hz : 1≤z.re) :
    HasSum (powerTerm n w z) (-localSlope n w z) := by
  let u := localPower n w z
  have hu : ‖u‖ < 1 := (localPower_small hn hw hz).trans_lt (by norm_num)
  have hg : HasSum (fun j : ℕ => u^(j+1)) (u/(1-u)) := by
    simpa only [pow_succ',div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hu).mul_left u
  convert hg.mul_left (Real.log n:ℂ) using 1
  · rfl
  · simp only [localSlope,div_eq_mul_inv,neg_mul,neg_neg]
    ring

theorem powerTerm_norm_sum {n : ℝ} (hn : 2≤n) {w z : ℂ} (hw : ‖w‖≤1) (hz : 1≤z.re) :
    (∑' j : ℕ, ‖powerTerm n w z j‖) ≤ 2*Real.log n*n^(-z.re) := by
  let u := localPower n w z
  have hu0 : 0≤‖u‖ := norm_nonneg _
  have hu : ‖u‖≤1/2 := localPower_small hn hw hz
  have hu1 : ‖u‖<1 := hu.trans_lt (by norm_num)
  have hlog : 0≤Real.log n := Real.log_nonneg (by linarith)
  have hn0 : 0<n := by linarith
  have hs (j : ℕ) : ‖powerTerm n w z j‖=Real.log n*‖u‖^(j+1) := by
    simp only [powerTerm,norm_mul,Complex.norm_of_nonneg hlog,norm_pow,u]
  simp_rw [hs,pow_succ']
  rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_norm_lt_one
      (show ‖‖u‖‖<1 by simpa [Real.norm_eq_abs,abs_of_nonneg hu0] using hu1)]
  have hb : ‖u‖≤n^(-z.re) := by
    dsimp [u]
    rw [norm_localPower hn0]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _) hw
  have hden : ‖u‖*(1-‖u‖)⁻¹ ≤ n^(-z.re)*2 := by
    apply mul_le_mul hb _ (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hn0.le _)
    rw [← one_div,div_le_iff₀ (by linarith : 0<1-‖u‖)]
    linarith
  calc
    _ ≤ Real.log n * (n^(-z.re)*2) := mul_le_mul_of_nonneg_left hden hlog
    _ = _ := by ring

theorem powerTerm_summable_sigma {ι : Type*} (N : ι → ℝ) (W : ι → ℂ)
    (hN : ∀ j, 2≤N j) (hW : ∀ j, ‖W j‖≤1)
    (hS : ∀ σ : ℝ, 1<σ → Summable fun j => (N j)^(-σ))
    {z : ℂ} (hz : 1<z.re) :
    Summable (fun p : Σ _ : ι, ℕ => ‖powerTerm (N p.1) (W p.1) z p.2‖) := by
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun j => (powerTerm_hasSum (hN j) (hW j) hz.le).summable.norm,?_⟩
  let ε := (z.re-1)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hσ : 1<z.re-ε := by dsimp [ε]; linarith
  apply Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun _ => norm_nonneg _)) _
    ((hS _ hσ).mul_left (2/ε))
  intro j
  have hNj : 0<N j := by linarith [hN j]
  calc
    _ ≤ 2*Real.log (N j)*(N j)^(-z.re) := powerTerm_norm_sum (hN j) (hW j) hz.le
    _ ≤ 2*((N j)^ε / ε)*(N j)^(-z.re) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hNj.le hε) (by norm_num))
        (Real.rpow_nonneg hNj.le _)
    _ = (2/ε)*((N j)^ε*(N j)^(-z.re)) := by ring
    _ = _ := by rw [← Real.rpow_add hNj,show ε + -z.re = -(z.re-ε) by ring]

theorem negative_logDeriv_eq_prime_powers {ι : Type*} (N : ι → ℝ) (W : ι → ℂ)
    (hN : ∀ j, 2≤N j) (hW : ∀ j, ‖W j‖≤1)
    (hS : ∀ σ : ℝ, 1<σ → Summable fun j => (N j)^(-σ))
    {z : ℂ} (hz : 1<z.re) :
    -logDeriv (fun s => exp (∑' j, localLog (N j) (W j) s)) z =
      ∑' p : Σ _ : ι, ℕ, powerTerm (N p.1) (W p.1) z p.2 := by
  rw [logDeriv_euler N W hN hW hS hz]
  have hsum := (powerTerm_summable_sigma N W hN hW hS hz).of_norm
  rw [hsum.tsum_sigma' (fun j => (powerTerm_hasSum (hN j) (hW j) hz.le).summable),←tsum_neg]
  exact tsum_congr (fun j => (powerTerm_hasSum (hN j) (hW j) hz.le).tsum_eq.symm)

end GoldbachDot.HinzEulerPrimePowers

end

section
namespace GoldbachDot.HinzDirichletGrouping
open Complex

noncomputable def grouped {ι : Type*} (ν : ι → ℕ) (a : ι → ℂ) (n : ℕ) : ℂ :=
  ∑' p : {p // ν p=n}, a p.1

 

theorem group_tsum_eq_LSeries {ι : Type*} (ν : ι → ℕ) (a : ι → ℂ) (hν : ∀ j, ν j≠0)
    (z : ℂ) (hS : Summable (fun j => ‖a j*(ν j:ℂ)^(-z)‖)) :
    (∑' j, a j*(ν j:ℂ)^(-z)) = LSeries (grouped ν a) z := by
  let e := Equiv.sigmaFiberEquiv ν
  let q (j : ι) := a j*(ν j:ℂ)^(-z)
  have hs : Summable q := hS.of_norm
  have hσ : Summable (fun x : Σ n, {j : ι // ν j = n} => q x.2.1) :=
    hs.comp_injective e.injective
  rw [← e.tsum_eq]
  change (∑' x : Σ n, {j : ι // ν j=n}, q x.2.1)=_
  rw [hσ.tsum_sigma' (fun _ => hs.comp_injective Subtype.val_injective)]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · subst n
    have : IsEmpty {j : ι // ν j=0} := ⟨fun ⟨j,hj⟩ => hν j hj⟩
    simp
  · rw [LSeries.term_of_ne_zero hn,grouped]
    have he (j : {j : ι // ν j=n}) : q j.1 = a j.1*(n:ℂ)^(-z) := by
      dsimp [q]
      rw [j.2]
    simp_rw [he]
    rw [tsum_mul_right,div_eq_mul_inv,Complex.cpow_neg]

end GoldbachDot.HinzDirichletGrouping

end
