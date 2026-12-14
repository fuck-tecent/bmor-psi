import Conjectures.Tfc.Tf153.Tf000Group1
import Conjectures.Tfc.Tf153.Tf000Group3
import Conjectures.Tfc.Tf153.Tf001Group1
import Conjectures.Tfc.Tf153.Tf001Group2
import Conjectures.Tfc.Tf153.Tf004Group1
import Conjectures.Tfc.Tf153.Tf039Group1
import Mathlib
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf022Part01 by team109 (f3a5992f2), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf022Part01.CriticalScale
section
open Filter
open scoped Topology
namespace CriticalScale

theorem peak_diverges {n α p r : ℝ} (hn : 0<n) (ha : 0<α) (han : α<n) (hp : 2<p)
    (hr : r=2*n*p/(n+α)) {q M : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r))
    (hqr : ∀ j, r<q j) (hM : ∀ j, 0≤M j)
    (hineq : ∀ j, (n*(p-1)-α)/(n+α-2*n*p/q j) ≤ (M j)^(q j-2)) :
    Tendsto M atTop atTop := by
  have hsum := add_pos hn ha
  have hpr : p<r := by rw [hr,lt_div_iff₀ hsum]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr han)]
  have hr0 : 0<r := by linarith
  have hnum : 0<n*(p-1)-α := by nlinarith [mul_pos hn (sub_pos.mpr hp)]
  have he : 2*n*p/r=n+α := by
    apply (div_eq_iff hr0.ne').2; rw [hr]; field_simp [hsum.ne']
  have hden : Tendsto (fun j => n+α-2*n*p/q j) atTop (𝓝 0) := by
    simpa only [he,sub_self,Pi.div_apply] using (tendsto_const_nhds (x:=n+α)).sub ((tendsto_const_nhds (x:=2*n*p)).div hq hr0.ne')
  apply tendsto_atTop.2
  intro B
  let K := max 1 B
  have hK : 1≤K := le_max_left _ _
  have hKpos := zero_lt_one.trans_le hK
  have hz : Tendsto (fun j => K^(r+1)*(n+α-2*n*p/q j)) atTop (𝓝 0) := by simpa using hden.const_mul (K^(r+1))
  filter_upwards [hz.eventually_lt_const hnum,hq.eventually_lt_const (by linarith : r<r+1)] with j hj hjq
  by_contra! hsmall
  have hqj := hqr j
  have hq0 : 0<q j := hr0.trans hqj
  have hd : 0<n+α-2*n*p/q j := by
    apply sub_pos.mpr; rw [div_lt_iff₀ hq0]
    rw [hr,div_lt_iff₀ hsum] at hqj
    linarith
  have h1 := Real.rpow_le_rpow (hM j) (hsmall.le.trans (le_max_right 1 B)) (by linarith : 0≤q j-2)
  have h2 := Real.rpow_le_rpow_of_exponent_le hK (by linarith : q j-2≤r+1)
  exact (not_lt_of_ge ((div_le_iff₀ hd).mp ((hineq j).trans (h1.trans h2)))) hj

theorem shrinking_power {M a : ℕ → ℝ} {b : ℝ} (hM : Tendsto M atTop atTop)
    (ha : Tendsto a atTop (𝓝 b)) (hb : b<0) :
    Tendsto (fun j => (M j)^(a j)) atTop (𝓝 0) := by
  have hl := (tendsto_rpow_neg_atTop (by linarith : 0< -(b/2))).comp hM
  apply squeeze_zero' _ _ (by simpa only [neg_neg,Function.comp_def] using hl)
  · exact (hM.eventually_ge_atTop 0).mono fun j hj => Real.rpow_nonneg hj _
  · filter_upwards [hM.eventually_ge_atTop 1,ha.eventually_lt_const (by linarith : b<b/2)] with j hj hj'
    exact Real.rpow_le_rpow_of_exponent_le hj hj'.le
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.MomentBalance
section
open Filter
open scoped Topology
namespace HardCap
theorem finite_balance {n a p q A B D : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hgap : 2*n*p < (n+a)*q)
    (hE : D = A+B) (hP : n*(A/2+B/q)=(n+a)*D/(2*p)) :
    B = (n*(p-1)-a)/(n+a-2*n*p/q)*A := by
  have hn : n+a-2*n*p/q ≠ 0 := by
    have hh := (div_lt_iff₀ hq).2 hgap
    linarith
  field_simp [hq.ne',hp.ne'] at hP
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  field_simp [hq.ne']
  rw [hE] at hP
  linear_combination -hP
theorem balance_limit {n a p : ℝ} (hna : 0 < n+a) {q A B : ℕ → ℝ} {v : ℝ}
    (hq : Tendsto q atTop atTop) (hA : Tendsto A atTop (𝓝 v))
    (h : ∀ j, B j = (n*(p-1)-a)/(n+a-2*n*p/q j)*A j) :
    Tendsto B atTop (𝓝 ((n*(p-1)-a)/(n+a)*v)) := by
  have hz : Tendsto (fun j => 2*n*p/q j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  simp_rw [funext h]
  convert ((tendsto_const_nhds (x := n*(p-1)-a)).div
    ((tendsto_const_nhds (x := n+a)).sub hz) (by simpa using hna.ne')).mul hA using 1 <;> simp
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.EulerTest
section
open MeasureTheory
namespace HardCap
theorem mul_pred_pow {x r : ℝ} (hx : 0 ≤ x) (hr : 1 < r) : x * x ^ (r-1) = x ^ r := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add h]
    congr 1
    ring
theorem integral_euler {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u V : X → ℝ}
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (h2 : Integrable (fun x => |u x|^2) μ) (hb : Integrable (fun x => |u x|^q) μ)
    (he : ∀ᵐ x ∂μ, u x+(u x)^(q-1)=V x*(u x)^(p-1)) :
    (∫ x, V x*|u x|^p ∂μ)=(∫ x, |u x|^2 ∂μ)+(∫ x, |u x|^q ∂μ) := by
  rw [← integral_add h2 hb]
  apply integral_congr_ae
  filter_upwards [hn,he] with x hx heq
  simp only [abs_of_nonneg hx]
  have hz := congrArg (fun z : ℝ => u x*z) heq
  rw [mul_add,mul_left_comm (u x) (V x),mul_pred_pow hx hp,mul_pred_pow hx hq] at hz
  simpa only [pow_two] using hz.symm
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.EnergyUpper
section
namespace HardCap
theorem bound_mass_energy {n a p q A B D e : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hB : 0 ≤ B)
    (hP : n*(A/2+B/q)=(n+a)*D/(2*p))
    (hE : A/2+B/q-D/(2*p) ≤ e) :
    A ≤ 2*(n+a)/a*e := by
  have hcost : a*(A/2+B/q) ≤ (n+a)*e := by
    have h := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n+a)
    rw [mul_sub,mul_div_assoc',← hP] at h
    linarith
  have : 0 ≤ a*(B/q) := mul_nonneg ha.le (div_nonneg hB hq.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.GroundBalance
section
namespace HardCap
open TfcTf000 MeasureTheory
theorem ground_moment_eq {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1 < a.p) (hq : 1 < a.q) :
    interaction a u = massL2 u + localLq a.q u := by
  have hs := h.isSolution
  apply integral_euler hp hq hs.2.1 _ _ hs.2.2.2
  · simpa only [Real.norm_eq_abs] using hs.1.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  · have hq0 : 0 < a.q := by linarith
    have hh := hs.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hh
theorem ground_moment_ratio {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1 < a.p) (hq : 1 < a.q) :
    localLq a.q u = ((a.N:ℝ)*(a.p-1)-a.alpha)/((a.N:ℝ)+a.alpha-2*a.N*a.p/a.q)*massL2 u := by
  have hna : 0 < (a.N:ℝ)+a.alpha := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h.1.2.1
  have gap := (div_lt_iff₀ hna).mp h.1.2.2.2.2
  apply finite_balance (by linarith) (by linarith) (by simpa only [mul_comm a.q] using gap)
    (ground_moment_eq h hp hq)
  have pp := sub_eq_zero.mp h.2.2.1.2.2
  change (a.N:ℝ)*massL2 u/2+(a.N:ℝ)*localLq a.q u/a.q = _ at pp
  simpa only [mul_add, ← mul_div_assoc] using pp
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.PeakMoment
section
open MeasureTheory
namespace HardCap
theorem peak_dominates_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {q M : ℝ} (hq : 2 < q) (hm : ∀ᵐ x ∂μ, |u x| ≤ M)
    (hA : Integrable (fun x => |u x| ^ (2:ℕ)) μ) (hB : Integrable (fun x => |u x| ^ q) μ) :
    (∫ x, |u x|^q ∂μ) ≤ M^(q-2)*(∫ x, |u x|^2 ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae hB (hA.const_mul _)
  filter_upwards [hm] with x hx
  calc
    |u x|^q = |u x|^(q-2)*|u x|^(2:ℕ) := by
      rw [← Real.rpow_natCast]
      rcases (abs_nonneg (u x)).eq_or_lt with he|he
      · rw [←he,Real.zero_rpow (by linarith : q ≠ 0),Real.zero_rpow (by linarith : q-2 ≠ 0),zero_mul]
      · rw [← Real.rpow_add he]; congr 1; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)) (sq_nonneg _)
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.FrozenGround
section
open TfcTf000 MeasureTheory
namespace HardCap
noncomputable def frozenGround := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground
set_option maxHeartbeats 800000 in
theorem from_frozen {N : ℕ} {α p q : ℝ} (hn : 2≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hq : 2*N*p/((N:ℝ)+α)<q) {g : Profile N} (h : frozenGround N α p q g) :
    IsGroundState ⟨N,α,p,q⟩ g := by
  let a : Parameters := ⟨N,α,p,q⟩
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have har : a.IsAdmissible := ⟨by dsimp [a]; omega,ha,lt_of_lt_of_le han (min_le_right _ _),
    by change ((N:ℝ)+α)/N<p; simpa [add_div,hn0.ne'] using hp,hq⟩
  obtain ⟨⟨h2,hq',hnz,hP⟩,hnn,he,hmin⟩ := h
  refine ⟨har,⟨⟨h2,hq'⟩,hnn,hnz,he⟩,⟨⟨h2,hq'⟩,hnz,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]; exact hP
  · intro w hw
    apply hmin w
    exact ⟨hw.1.1,hw.1.2,hw.2.1,(pohozaev_eq_localEnergy a w).symm.trans hw.2.2⟩
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.CriticalGround
section
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace CriticalScale

theorem ground_peak_bound {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 2<a.p) :
    (a.N*(a.p-1)-a.alpha)/(a.N+a.alpha-2*a.N*a.p/a.q) ≤
      (essSup u (lebesgue a.N))^(a.q-2) ∧ 0≤essSup u (lebesgue a.N) := by
  have htop := h.isSolution.memLp_top h.isAdmissible
  have hh : IsBoundedUnder (· ≤ ·) (ae (lebesgue a.N)) u := by
    obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (show eLpNormEssSup u (lebesgue a.N)<⊤ by simpa only [MemLp,eLpNorm_exponent_top h.isSolution.1.1.aestronglyMeasurable] using htop)
    refine ⟨(C:ℝ),eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hC] with x hx
    exact (le_abs_self _).trans (show ‖u x‖≤(C:ℝ) from hx)
  have hmax := ae_le_essSup hh
  have qgt := h.isAdmissible.q_gt_p
  have hq : 2<a.q := hp.trans qgt
  have hq0 := h.isAdmissible.q_pos
  have hnn := h.isSolution.2.1
  have hh' := HardCap.peak_dominates_moment (u:=u) hq (hmax.and hnn |>.mono fun x hx =>
    by simpa only [abs_of_nonneg hx.2] using hx.1)
    (by simpa only [Real.norm_eq_abs] using h.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    (by simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using h.isSolution.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top)
  change localLq a.q u ≤ _ * massL2 u at hh'
  rw [HardCap.ground_moment_ratio h (by linarith) (by linarith)] at hh'
  refine ⟨le_of_mul_le_mul_right hh' (h.isSolution.1.massL2_pos h.isSolution.2.2.1),?_⟩
  have he : ∀ᵐ x ∂(volume : Measure (Space a.N)), 0≤essSup u (lebesgue a.N) := hnn.and hmax |>.mono fun _ hx => hx.1.trans hx.2
  exact eventually_const.mp he

theorem critical_three_limits {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ j, r<q j)
    (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    Tendsto M atTop atTop ∧ Tendsto (fun j => (M j)^((q j-2*p)/α)) atTop (𝓝 0) ∧
    Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) := by
  intro M
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hb j := ground_peak_bound (a:=⟨N,α,p,q j⟩) (hg j) hp
  have hM := peak_diverges hn0 ha han hp hr hq hqr (M:=M) (fun j => (hb j).2) (fun j => (hb j).1)
  have hs := add_pos hn0 ha
  have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr han)]
  have hrp : r<2*p := by rw [hr,div_lt_iff₀ hs]; nlinarith [mul_pos ha (by linarith : 0<p)]
  exact ⟨hM,shrinking_power hM ((hq.sub_const _).div_const _) (div_neg_of_neg_of_pos (sub_neg.mpr hrp) ha),
    shrinking_power hM (hq.const_sub _) (by linarith)⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FrozenScale
section
open MeasureTheory Filter TfcTf000 HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem from_frozen_one {N : ℕ} {α p q : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hq : 2*N*p/((N:ℝ)+α)<q) {g : Profile N} (h : frozenGround N α p q g) :
    IsGroundState ⟨N,α,p,q⟩ g := by
  let a : Parameters := ⟨N,α,p,q⟩
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have har : a.IsAdmissible := ⟨by dsimp [a]; omega,ha,lt_of_lt_of_le han (min_le_right _ _),
    by change ((N:ℝ)+α)/N<p; simpa [add_div,hn0.ne'] using hp,hq⟩
  obtain ⟨⟨h2,hq',hnz,hP⟩,hnn,he,hmin⟩ := h
  refine ⟨har,⟨⟨h2,hq'⟩,hnn,hnz,he⟩,⟨⟨h2,hq'⟩,hnz,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]; exact hP
  · intro w hw
    apply hmin w
    exact ⟨hw.1.1,hw.1.2,hw.2.1,(pohozaev_eq_localEnergy a w).symm.trans hw.2.2⟩


theorem frozen_three_limits {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    Tendsto M atTop atTop ∧ Tendsto (fun j => (M j)^((q j-2*p)/α)) atTop (𝓝 0) ∧
    Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  apply critical_three_limits hn ha haN hp rfl hq hqr
  exact fun j => from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CenteredBall
section
open MeasureTheory Filter Set TfcTf000 RadialBoundary
namespace CriticalScale

theorem peak_ae_bound {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) :
    (∀ᵐ x ∂lebesgue a.N, u x≤essSup u (lebesgue a.N)) ∧ 0<essSup u (lebesgue a.N) := by
  have htop := h.isSolution.memLp_top h.isAdmissible
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (show eLpNormEssSup u (lebesgue a.N)<⊤ by
    simpa only [MemLp,eLpNorm_exponent_top h.isSolution.1.1.aestronglyMeasurable] using htop)
  have hh : IsBoundedUnder (· ≤ ·) (ae (lebesgue a.N)) u :=
    ⟨(C:ℝ),eventually_map.mpr ((eventually_map.mp hC).mono fun x hx => (le_abs_self _).trans (show ‖u x‖≤(C:ℝ) from hx))⟩
  refine ⟨ae_le_essSup hh,?_⟩
  by_contra! hn
  exact h.isSolution.2.2.1 ((ae_le_essSup hh).and h.isSolution.2.1 |>.mono fun x hx => le_antisymm (hx.1.trans hn) hx.2)

theorem centered_ball {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ (z : Space a.N) (v : Profile a.N) (R : ℝ), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) := by
  obtain ⟨w,hw,⟨z,hz⟩,⟨W⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  have hm : MeasurePreserving (fun x : Space a.N => x+z) (lebesgue a.N) (lebesgue a.N) := measurePreserving_add_right volume z
  have hshift : w =ᵐ[lebesgue a.N] fun x => g (x+z) := (hm.quasiMeasurePreserving.ae hz).mono fun x hx => by
    change g (x+z)=w (x+z-z) at hx
    simpa using hx.symm
  let M := essSup g (lebesgue a.N)
  obtain ⟨hb,hM⟩ := peak_ae_bound h
  have hbw : ∀ᵐ x ∂lebesgue a.N, w x≤M := (hm.quasiMeasurePreserving.ae hb).and hshift |>.mono fun x hx => hx.2 ▸ hx.1
  let R := W.supportRadius
  have hR : 0<R := W.supportRadius_pos hw.isAdmissible hw.isSolution hp
  let f := fun r : ℝ => if r=0 then M else if r<R then min M (W.radial r) else 0
  have cap r : f r≤M := by
    dsimp only [f]; split <;> first | exact le_rfl | split <;> first | exact min_le_left _ _ | exact hM.le
  have pos r (hr : 0<r) (hrR : r<R) : 0<f r := by
    simp only [f,if_neg hr.ne',if_pos hrR]
    exact lt_min hM (W.radial_positive_inside hw.isAdmissible hw.isSolution hp hr hrR)
  have tail r (hr : R≤r) : f r=0 := by simp [f,(hR.trans_le hr).ne',not_lt.mpr hr]
  have hanti : AntitoneOn f (Ici 0) := by
    intro r hr s hs hrs
    by_cases h : r=0
    · subst r; simpa [f] using cap s
    have hr0 : 0<r := lt_of_le_of_ne hr (Ne.symm h)
    have hs0 := hr0.trans_le hrs
    by_cases hsR : s<R
    · simp only [f,if_neg hr0.ne',if_neg hs0.ne',if_pos hsR,if_pos (hrs.trans_lt hsR)]
      exact min_le_min le_rfl (W.antitone hr0 hs0 hrs)
    rw [tail s (le_of_not_gt hsR)]
    by_cases hrR : r<R
    · exact (pos r hr0 hrR).le
    · rw [tail r (le_of_not_gt hrR)]
  refine ⟨z,fun x => f ‖x‖,R,?_,⟨f,hanti,fun _ => rfl⟩,by simp [f,M],hR,?_,fun x hx => tail _ hx⟩
  · letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ x ∂lebesgue a.N, x≠(0:Space a.N) := volume.ae_ne _
    filter_upwards [W.ae_eq,hshift,hbw,hnz,W.ae_zero_outside_ball hw.isAdmissible hw.isSolution hp] with x hx hs hb' hnz' ho
    change f ‖x‖=g (x+z)
    rw [←hs]
    by_cases hi : ‖x‖<R
    · simp only [f,if_neg (norm_ne_zero_iff.mpr hnz'),if_pos hi,←hx,min_eq_right hb']
    · rw [tail _ (le_of_not_gt hi),ho (le_of_not_gt hi)]
  · intro x hx
    by_cases hz : x=0
    · simpa [hz,f,M] using hM
    exact pos _ (norm_pos_iff.mpr hz) hx
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CenteredFloor
section
open MeasureTheory Filter Set TfcTf000 RadialBoundary
namespace CriticalScale

theorem centered_ball_floor {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ (z : Space a.N) (v : Profile a.N) (R : ℝ), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) ∧ IsGroundState a v ∧ essSup v (lebesgue a.N)=essSup g (lebesgue a.N) ∧
    (∀ x, ‖x‖=R → potential a v x=BoundaryScalar.boundaryNonlinearity a.p a.q (BoundaryScalar.jumpValue a.p a.q)) ∧
    (∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q ≤ v x) := by
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨w,hw,⟨z,hz⟩,⟨W⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  have hm : MeasurePreserving (fun x : Space a.N => x+z) (lebesgue a.N) (lebesgue a.N) := measurePreserving_add_right volume z
  have hshift : w =ᵐ[lebesgue a.N] fun x => g (x+z) := (hm.quasiMeasurePreserving.ae hz).mono fun x hx => by
    change g (x+z)=w (x+z-z) at hx
    simpa using hx.symm
  let M := essSup g (lebesgue a.N)
  obtain ⟨hb,hM⟩ := peak_ae_bound h
  have hbw : ∀ᵐ x ∂lebesgue a.N, w x≤M := (hm.quasiMeasurePreserving.ae hb).and hshift |>.mono fun x hx => hx.2 ▸ hx.1
  let R := W.supportRadius
  have hR : 0<R := W.supportRadius_pos hw.isAdmissible hw.isSolution hp
  let f := fun r : ℝ => if r=0 then M else if r<R then min M (W.radial r) else 0
  have cap r : f r≤M := by
    dsimp only [f]; split <;> first | exact le_rfl | split <;> first | exact min_le_left _ _ | exact hM.le
  have pos r (hr : 0<r) (hrR : r<R) : 0<f r := by
    simp only [f,if_neg hr.ne',if_pos hrR]
    exact lt_min hM (W.radial_positive_inside hw.isAdmissible hw.isSolution hp hr hrR)
  have tail r (hr : R≤r) : f r=0 := by simp [f,(hR.trans_le hr).ne',not_lt.mpr hr]
  have hanti : AntitoneOn f (Ici 0) := by
    intro r hr s hs hrs
    by_cases h : r=0
    · subst r; simpa [f] using cap s
    have hr0 : 0<r := lt_of_le_of_ne hr (Ne.symm h)
    have hs0 := hr0.trans_le hrs
    by_cases hsR : s<R
    · simp only [f,if_neg hr0.ne',if_neg hs0.ne',if_pos hsR,if_pos (hrs.trans_lt hsR)]
      exact min_le_min le_rfl (W.antitone hr0 hs0 hrs)
    rw [tail s (le_of_not_gt hsR)]
    by_cases hrR : r<R
    · exact (pos r hr0 hrR).le
    · rw [tail r (le_of_not_gt hrR)]
  let v := fun x : Space a.N => f ‖x‖
  have hvw : v =ᵐ[lebesgue a.N] w := by
    letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ x ∂lebesgue a.N, x≠(0:Space a.N) := volume.ae_ne _
    filter_upwards [W.ae_eq,hbw,hnz,W.ae_zero_outside_ball hw.isAdmissible hw.isSolution hp] with x hx hb' hnz' ho
    change f ‖x‖=w x
    by_cases hi : ‖x‖<R
    · simp only [f,if_neg (norm_ne_zero_iff.mpr hnz'),if_pos hi,←hx,min_eq_right hb']
    · rw [tail _ (le_of_not_gt hi),ho (le_of_not_gt hi)]
  have hv := (isGroundState_congr_ae hvw).2 hw
  have hMvw := essSup_congr_ae hvw
  have hmw := peak_ae_bound hw
  have hgw : ∀ᵐ x ∂lebesgue a.N, g x≤essSup w (lebesgue a.N) := by
    have ht := (measurePreserving_add_right (volume : Measure (Space a.N)) (-z)).quasiMeasurePreserving.ae hmw.1
    filter_upwards [ht,hz] with x hx he
    change g x=w (x-z) at he
    rw [he]; simpa only [sub_eq_add_neg] using hx
  have heq : essSup w (lebesgue a.N)=M := le_antisymm
    (essSup_le_of_ae_le M hbw (isCoboundedUnder_le_of_eventually_le _ hw.isSolution.2.1))
    (essSup_le_of_ae_le _ hgw (isCoboundedUnder_le_of_eventually_le _ h.isSolution.2.1))
  refine ⟨z,v,R,hvw.trans hshift,⟨f,hanti,fun _ => rfl⟩,by simp [v,f,M],hR,?_,
    fun x hx => tail _ hx,hv,hMvw.trans heq,?_,?_⟩
  · intro x hx
    by_cases hz : x=0
    · simpa [hz,v,f,M] using hM
    exact pos _ (norm_pos_iff.mpr hz) hx
  · intro x hx
    rw [potential_congr_ae hvw x,W.potential_eq_on_support_sphere hw.isAdmissible hw.isSolution hp x hx,
      (W.jump_law_of_groundState hw hp).2.1]
  · let J := BoundaryScalar.jumpValue a.p a.q
    have hlow {r : ℝ} (hr : 0<r) (hrR : r<R) : J≤W.radial r := by
      rw [show J=W.innerTrace W.supportRadius from (W.jump_law_of_groundState hw hp).2.1.symm]
      exact W.innerTrace_le_radial hR hr hrR
    letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ y ∂lebesgue a.N, y≠0 := volume.ae_ne _
    have hall : ∀ᵐ y ∂lebesgue a.N, y≠0 ∧ w y=W.radial ‖y‖ ∧ w y≤M := hnz.and (W.ae_eq.and hbw)
    obtain ⟨y,hy,hyR⟩ := ((volume : Measure (Space a.N)).dense_of_ae hall).exists_mem_open
      (U:=Metric.ball 0 R) Metric.isOpen_ball ⟨0,Metric.mem_ball_self hR⟩
    have hmax : J≤M := (hlow (norm_pos_iff.mpr hy.1) (by simpa using hyR)).trans (hy.2.1 ▸ hy.2.2)
    intro x hx
    change J≤f ‖x‖
    by_cases hz : ‖x‖=0
    · simpa only [f,hz,if_pos] using hmax
    · simpa only [f,if_neg hz,if_pos hx] using le_min hmax (hlow (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hx)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CenteredWitness
section
open TfcTf000 MeasureTheory Set
namespace CriticalScale
def CenteredWitness (a : Parameters) (g : Profile a.N) (z : Space a.N) (v : Profile a.N) (R : ℝ) : Prop :=
  (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) ∧ IsGroundState a v ∧ essSup v (lebesgue a.N)=essSup g (lebesgue a.N) ∧
    (∀ x, ‖x‖=R → potential a v x=BoundaryScalar.boundaryNonlinearity a.p a.q (BoundaryScalar.jumpValue a.p a.q)) ∧
    (∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q ≤ v x)
theorem exists_centeredWitness {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ z v R, CenteredWitness a g z v R := centered_ball_floor h hp
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ScaleField
section
open TfcTf000 MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
namespace CriticalScale
theorem scaled_potential (a : Parameters) (u : Profile a.N) {M l : ℝ} (hM : 0<M) (hl : 0<l)
    (x : Space a.N) :
    potential a (fun y => u (l • y)/M) x = M^(-a.p)*l^(-a.alpha)*potential a u (l • x) := by
  have he : potential a (fun y => u (l • y)/M) x = M^(-a.p)*potential a (dilate l⁻¹ u) x := by
    unfold potential
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only [absPow,dilate,inv_inv,abs_div,abs_of_pos hM,
      Real.div_rpow (abs_nonneg _) hM.le,Real.rpow_neg hM.le]
    simp only [div_eq_mul_inv]
    ring
  rw [he,potential_dilate a u (inv_pos.mpr hl),inv_inv,Real.inv_rpow hl.le,Real.rpow_neg hl.le]
  ring
theorem peak_scale_field (a : Parameters) (u : Profile a.N) {M : ℝ} (hM : 0<M) (ha : 0<a.alpha) :
    let l := M^((a.q-2*a.p)/a.alpha)
    ∀ x, potential a (fun y => u (l • y)/M) x=M^(a.p-a.q)*potential a u (l • x) := by
  intro l x
  rw [scaled_potential a u hM (Real.rpow_pos_of_pos hM _)]
  have h : l^(-a.alpha)=M^(2*a.p-a.q) := by
    dsimp [l]; rw [←Real.rpow_mul hM.le]; congr 1; field_simp [ha.ne']; ring
  rw [h,←Real.rpow_add hM]
  congr 2; ring

theorem normalized_equation_scalar {p q M t V : ℝ} (hM : 0<M) (ht : 0≤t)
    (he : t+t^(q-1)=V*t^(p-1)) :
    M^(2-q)*(t/M)+(t/M)^(q-1)=(M^(p-q)*V)*(t/M)^(p-1) := by
  have h1 : M^(2-q)/M=M^(1-q) := by
    calc
      M^(2-q)/M=M^(2-q)/M^(1:ℝ) := by rw [Real.rpow_one]
      _ = M^(1-q) := by rw [←Real.rpow_sub hM]; congr 1; ring
  have h2 : (M^(q-1))⁻¹=M^(1-q) := by rw [←Real.rpow_neg hM.le]; congr 1; ring
  have h3 : M^(p-q)*(M^(p-1))⁻¹=M^(1-q) := by rw [←Real.rpow_neg hM.le,←Real.rpow_add hM]; congr 1; ring
  rw [Real.div_rpow ht hM.le,Real.div_rpow ht hM.le]
  calc
    _ = (M^(2-q)/M)*t+(M^(q-1))⁻¹*t^(q-1) := by ring
    _ = M^(1-q)*(t+t^(q-1)) := by rw [h1,h2]; ring
    _ = (M^(p-q)*(M^(p-1))⁻¹)*(V*t^(p-1)) := by rw [h3,he]
    _ = _ := by ring

theorem peak_scale_equation {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u) {M : ℝ} (hM : 0<M) :
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => u (l • x)/M
    ∀ᵐ x ∂lebesgue a.N, M^(2-a.q)*w x+(w x)^(a.q-1)=potential a w x*(w x)^(a.p-1) := by
  intro l w
  have hl : 0<l := Real.rpow_pos_of_pos hM _
  have hm := quasiMeasurePreserving_smul (volume : Measure (Space a.N)) hl.ne'
  have hs := hu.isSolution
  filter_upwards [hm.ae hs.2.2.2,hm.ae hs.2.1] with x hx hn
  rw [peak_scale_field a u hM hu.isAdmissible.alpha_pos x]
  exact normalized_equation_scalar hM hn hx
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.EdgeLimit
section
open TfcTf000 Filter
open scoped Topology
namespace CriticalScale
theorem edge_field_tends_zero {p r : ℝ} (hp : 2<p) (hpr : p<r)
    {q M : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => (M j)^(p-q j)*BoundaryScalar.boundaryNonlinearity p (q j) (BoundaryScalar.jumpValue p (q j))) atTop (𝓝 0) := by
  have hr2 := hp.trans hpr
  have hr0 : 0<r := by linarith
  have hn : 0<r*(p-2)/(2*(r-p)) := div_pos (mul_pos hr0 (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpr))
  have hJ : Tendsto (fun j => BoundaryScalar.jumpValue p (q j)) atTop (𝓝 (BoundaryScalar.jumpValue p r)) := by
    unfold BoundaryScalar.jumpValue
    apply Filter.Tendsto.rpow _ _ (Or.inl hn.ne')
    · exact (hq.mul_const _).div ((hq.sub_const _).const_mul _) (mul_pos two_pos (sub_pos.mpr hpr)).ne'
    · exact tendsto_const_nhds.div (hq.sub_const _) (sub_pos.mpr hr2).ne'
  have hJ0 : 0<BoundaryScalar.jumpValue p r := Real.rpow_pos_of_pos hn _
  have he := (hJ.rpow_const (p:=2-p) (Or.inl hJ0.ne')).add (hJ.rpow (hq.sub_const p) (Or.inl hJ0.ne'))
  have hz := shrinking_power hM (hq.const_sub p) (sub_neg.mpr hpr)
  simpa only [zero_mul,BoundaryScalar.boundaryNonlinearity] using hz.mul he
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.InteriorError
section
open TfcTf000 MeasureTheory Filter Set Topology
namespace CriticalScale
noncomputable def interiorError (M p q : ℝ) : ℝ :=
  M^(p-q)*(BoundaryScalar.jumpValue p q)^(2-p)
theorem error_tendsto {p r : ℝ} (hp : 2<p) (hpr : p<r)
    {q M : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => interiorError (M j) p (q j)) atTop (𝓝 0) := by
  have hr2 := hp.trans hpr
  have hr0 : 0<r := by linarith
  have hn : 0<r*(p-2)/(2*(r-p)) := div_pos (mul_pos hr0 (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpr))
  have hJ : Tendsto (fun j => BoundaryScalar.jumpValue p (q j)) atTop (𝓝 (BoundaryScalar.jumpValue p r)) := by
    unfold BoundaryScalar.jumpValue
    apply Filter.Tendsto.rpow _ _ (Or.inl hn.ne')
    · exact (hq.mul_const _).div ((hq.sub_const _).const_mul _) (mul_pos two_pos (sub_pos.mpr hpr)).ne'
    · exact tendsto_const_nhds.div (hq.sub_const _) (sub_pos.mpr hr2).ne'
  have hJ0 : 0<BoundaryScalar.jumpValue p r := Real.rpow_pos_of_pos hn _
  have hz := shrinking_power hM (hq.const_sub p) (sub_neg.mpr hpr)
  simpa only [interiorError,zero_mul] using hz.mul (hJ.rpow_const (p:=2-p) (Or.inl hJ0.ne'))
theorem interior_error_ae {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v)
    (hp : 2<a.p) {R M : ℝ} (hM : 0<M)
    (hfloor : ∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q≤v x) :
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => v (l • x)/M
    ∀ᵐ x ∂lebesgue a.N, ‖x‖<R/l → 0≤potential a w x-(w x)^(a.q-a.p) ∧
      potential a w x-(w x)^(a.q-a.p) ≤ interiorError M a.p a.q := by
  intro l w
  have hl : 0<l := Real.rpow_pos_of_pos hM _
  have hqp := hv.isAdmissible.q_gt_p
  have hJ : 0<BoundaryScalar.jumpValue a.p a.q := Real.rpow_pos_of_pos
    (div_pos (mul_pos (by linarith) (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hqp))) _
  have hm := MeasureTheory.Measure.quasiMeasurePreserving_smul (volume : Measure (Space a.N)) hl.ne'
  filter_upwards [hm.ae hv.isSolution.2.2.2] with x hx
  intro hin
  let t := v (l • x)
  have hfloor' : BoundaryScalar.jumpValue a.p a.q≤t := hfloor _ (by
    rw [norm_smul,Real.norm_of_nonneg hl.le,mul_comm]; exact (lt_div_iff₀ hl).1 hin)
  have ht := hJ.trans_le hfloor'
  have eq : t+t^(a.q-1)=potential a v (l • x)*t^(a.p-1) := hx
  have hV : potential a v (l • x)=t^(2-a.p)+t^(a.q-a.p) := by
    apply (mul_left_inj' (Real.rpow_pos_of_pos ht (a.p-1)).ne').mp
    rw [←eq,add_mul,←Real.rpow_add ht,←Real.rpow_add ht]
    rw [show 2-a.p+(a.p-1)=1 by ring,show a.q-a.p+(a.p-1)=a.q-1 by ring]
    simp
  have hpow : (w x)^(a.q-a.p)=M^(a.p-a.q)*t^(a.q-a.p) := by
    change (t/M)^_=_
    rw [Real.div_rpow ht.le hM.le,div_eq_mul_inv,←Real.rpow_neg hM.le,neg_sub,mul_comm]
  have hdiff : potential a w x-(w x)^(a.q-a.p)=M^(a.p-a.q)*t^(2-a.p) := by
    rw [hpow,peak_scale_field a v hM hv.isAdmissible.alpha_pos,hV]; ring
  rw [hdiff]
  exact ⟨mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg ht.le _),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hJ hfloor' (sub_nonpos.mpr hp.le)) (Real.rpow_nonneg hM.le _)⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CenteredEdge
section
open MeasureTheory Filter Set TfcTf000 RadialBoundary
namespace CriticalScale

theorem centered_ball_edge {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ (z : Space a.N) (v : Profile a.N) (R : ℝ), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) ∧ IsGroundState a v ∧ essSup v (lebesgue a.N)=essSup g (lebesgue a.N) ∧
    (∀ x, ‖x‖=R → potential a v x=BoundaryScalar.boundaryNonlinearity a.p a.q (BoundaryScalar.jumpValue a.p a.q)) := by
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨w,hw,⟨z,hz⟩,⟨W⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  have hm : MeasurePreserving (fun x : Space a.N => x+z) (lebesgue a.N) (lebesgue a.N) := measurePreserving_add_right volume z
  have hshift : w =ᵐ[lebesgue a.N] fun x => g (x+z) := (hm.quasiMeasurePreserving.ae hz).mono fun x hx => by
    change g (x+z)=w (x+z-z) at hx
    simpa using hx.symm
  let M := essSup g (lebesgue a.N)
  obtain ⟨hb,hM⟩ := peak_ae_bound h
  have hbw : ∀ᵐ x ∂lebesgue a.N, w x≤M := (hm.quasiMeasurePreserving.ae hb).and hshift |>.mono fun x hx => hx.2 ▸ hx.1
  let R := W.supportRadius
  have hR : 0<R := W.supportRadius_pos hw.isAdmissible hw.isSolution hp
  let f := fun r : ℝ => if r=0 then M else if r<R then min M (W.radial r) else 0
  have cap r : f r≤M := by
    dsimp only [f]; split <;> first | exact le_rfl | split <;> first | exact min_le_left _ _ | exact hM.le
  have pos r (hr : 0<r) (hrR : r<R) : 0<f r := by
    simp only [f,if_neg hr.ne',if_pos hrR]
    exact lt_min hM (W.radial_positive_inside hw.isAdmissible hw.isSolution hp hr hrR)
  have tail r (hr : R≤r) : f r=0 := by simp [f,(hR.trans_le hr).ne',not_lt.mpr hr]
  have hanti : AntitoneOn f (Ici 0) := by
    intro r hr s hs hrs
    by_cases h : r=0
    · subst r; simpa [f] using cap s
    have hr0 : 0<r := lt_of_le_of_ne hr (Ne.symm h)
    have hs0 := hr0.trans_le hrs
    by_cases hsR : s<R
    · simp only [f,if_neg hr0.ne',if_neg hs0.ne',if_pos hsR,if_pos (hrs.trans_lt hsR)]
      exact min_le_min le_rfl (W.antitone hr0 hs0 hrs)
    rw [tail s (le_of_not_gt hsR)]
    by_cases hrR : r<R
    · exact (pos r hr0 hrR).le
    · rw [tail r (le_of_not_gt hrR)]
  let v := fun x : Space a.N => f ‖x‖
  have hvw : v =ᵐ[lebesgue a.N] w := by
    letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ x ∂lebesgue a.N, x≠(0:Space a.N) := volume.ae_ne _
    filter_upwards [W.ae_eq,hbw,hnz,W.ae_zero_outside_ball hw.isAdmissible hw.isSolution hp] with x hx hb' hnz' ho
    change f ‖x‖=w x
    by_cases hi : ‖x‖<R
    · simp only [f,if_neg (norm_ne_zero_iff.mpr hnz'),if_pos hi,←hx,min_eq_right hb']
    · rw [tail _ (le_of_not_gt hi),ho (le_of_not_gt hi)]
  have hv := (isGroundState_congr_ae hvw).2 hw
  have hMvw := essSup_congr_ae hvw
  have hmw := peak_ae_bound hw
  have hgw : ∀ᵐ x ∂lebesgue a.N, g x≤essSup w (lebesgue a.N) := by
    have ht := (measurePreserving_add_right (volume : Measure (Space a.N)) (-z)).quasiMeasurePreserving.ae hmw.1
    filter_upwards [ht,hz] with x hx he
    change g x=w (x-z) at he
    rw [he]; simpa only [sub_eq_add_neg] using hx
  have heq : essSup w (lebesgue a.N)=M := le_antisymm
    (essSup_le_of_ae_le M hbw (isCoboundedUnder_le_of_eventually_le _ hw.isSolution.2.1))
    (essSup_le_of_ae_le _ hgw (isCoboundedUnder_le_of_eventually_le _ h.isSolution.2.1))
  refine ⟨z,v,R,hvw.trans hshift,⟨f,hanti,fun _ => rfl⟩,by simp [v,f,M],hR,?_,
    fun x hx => tail _ hx,hv,hMvw.trans heq,?_⟩
  · intro x hx
    by_cases hz : x=0
    · simpa [hz,v,f,M] using hM
    exact pos _ (norm_pos_iff.mpr hz) hx
  · intro x hx
    rw [potential_congr_ae hvw x,W.potential_eq_on_support_sphere hw.isAdmissible hw.isSolution hp x hx,
      (W.jump_law_of_groundState hw hp).2.1]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CenterContinuity
section
open MeasureTheory TfcTf000 Filter Set Topology
namespace CriticalScale
theorem center_continuity {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hcenter : u 0=essSup u (lebesgue a.N))
    (hrad : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, u x=f ‖x‖) : ContinuousAt u 0 := by
  letI : Nonempty (Fin a.N) := ⟨⟨0,hu.isAdmissible.N_pos⟩⟩
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨f,hf,huv⟩ := hrad
  have hmono {x y : Space a.N} (h : ‖x‖≤‖y‖) : u y≤u x := by
    rw [huv x,huv y]; exact hf (norm_nonneg _) (norm_nonneg _) h
  apply Metric.continuousAt_iff.mpr
  intro ε he
  have hex : ∃ y : Space a.N, y≠0 ∧ u 0-ε<u y := by
    by_contra! hbad
    have hn : ∀ᵐ y ∂lebesgue a.N, y≠0 := volume.ae_ne _
    have hle := essSup_le_of_ae_le _ (hn.mono fun y hy => hbad y hy)
      (isCoboundedUnder_le_of_eventually_le (ae (lebesgue a.N)) (x:=0) hu.isSolution.2.1)
    linarith [hcenter]
  obtain ⟨y,hy,hy'⟩ := hex
  refine ⟨‖y‖,norm_pos_iff.mpr hy,?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  have htop : u x≤u 0 := hmono (by simp)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr htop)]
  linarith [hmono hx.le]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.RadialSandwich
section
open TfcTf000 MeasureTheory Filter Set Topology Metric
namespace CriticalScale
theorem radial_sandwich {N : ℕ} {F G : Profile N} {R e : ℝ}
    (hm : ∀ {x y}, ‖x‖≤‖y‖ → F y≤F x) (h0 : ContinuousAt F 0)
    (hc : Continuous G) (h : ∀ᵐ y ∂lebesgue N, ‖y‖<R → F y≤G y ∧ G y≤F y+e)
    (x : Space N) (hx : ‖x‖<R) : F x≤G x ∧ G x≤F x+e := by
  let S := {y : Space N | ‖y‖<R → F y≤G y ∧ G y≤F y+e}
  have hd : Dense S := (volume : Measure (Space N)).dense_of_ae h
  have hev {u : ℕ → Space N} (hu : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, ‖u n‖<R :=
    (continuous_norm.continuousAt.tendsto.comp hu).eventually_lt_const hx
  by_cases hz : x=0
  · subst x
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd 0)
    have hfu := h0.tendsto.comp ht
    have hgu := hc.continuousAt.tendsto.comp ht
    exact ⟨le_of_tendsto_of_tendsto hfu hgu ((hev ht).mono fun n hn => (hu n hn).1),
      le_of_tendsto_of_tendsto hgu (hfu.add_const e) ((hev ht).mono fun n hn => (hu n hn).2)⟩
  have hseq {U : Set (Space N)} (ho : IsOpen U) (hm : x∈closure U) :
      ∃ u : ℕ → Space N, (∀ n, u n∈U ∩ S) ∧ Tendsto u atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp (closure_minimal (hd.open_subset_closure_inter ho) isClosed_closure hm)
  constructor
  · obtain ⟨u,hu,ht⟩ := hseq (U:=ball 0 ‖x‖) isOpen_ball (by
      rw [closure_ball _ (norm_ne_zero_iff.mpr hz)]; simp)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hc.continuousAt.tendsto.comp ht)
    filter_upwards [hev ht] with n hn
    exact (hm (le_of_lt (by simpa using (hu n).1 : ‖u n‖<‖x‖))).trans ((hu n).2 hn).1
  · obtain ⟨u,hu,ht⟩ := hseq (U:=(closedBall 0 ‖x‖)ᶜ) isClosed_closedBall.isOpen_compl (by
      rw [closure_compl,interior_closedBall _ (norm_ne_zero_iff.mpr hz)]; simp)
    apply le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp ht) tendsto_const_nhds
    filter_upwards [hev ht] with n hn
    exact ((hu n).2 hn).2.trans (add_le_add_left (hm (le_of_lt (by simpa using (hu n).1 : ‖x‖<‖u n‖))) e)
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.PointwiseInterior
section
open TfcTf000 MeasureTheory Filter Set Topology
namespace CriticalScale
theorem interior_error {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v)
    (hp : 2<a.p) {R : ℝ} (hR : 0<R)
    (hcenter : v 0=essSup v (lebesgue a.N))
    (hrad : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖)
    (hpos : ∀ x, ‖x‖<R → 0<v x) (hzero : ∀ x, R≤‖x‖ → v x=0)
    (hfloor : ∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q≤v x) :
    let M := essSup v (lebesgue a.N)
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => v (l • x)/M
    Continuous (potential a w) → ∀ x, ‖x‖<R/l → (w x)^(a.q-a.p)≤potential a w x ∧
      potential a w x≤(w x)^(a.q-a.p)+interiorError M a.p a.q := by
  intro M l w hV
  have hM : 0<M := (peak_ae_bound hv).2
  have hl : 0<l := Real.rpow_pos_of_pos hM _
  have hnn x : 0≤v x := by
    by_cases h : ‖x‖<R
    · exact (hpos x h).le
    · rw [hzero x (le_of_not_gt h)]
  have hm {x y : Space a.N} (h : ‖x‖≤‖y‖) : v y≤v x := by
    obtain ⟨f,hf,hv'⟩ := hrad
    rw [hv' x,hv' y]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have ha := hv.isAdmissible.q_gt_p
  refine radial_sandwich ?_ ?_ hV ?_
  · intro x y h
    apply Real.rpow_le_rpow (div_nonneg (hnn _) hM.le) _ (sub_nonneg.mpr ha.le)
    apply div_le_div_of_nonneg_right _ hM.le
    apply hm
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left h (norm_nonneg l)
  · have hvc := center_continuity hv hcenter hrad
    have hwc : ContinuousAt w 0 := by
      apply ContinuousAt.div_const
      apply ContinuousAt.comp (g:=v) (by simpa only [smul_zero] using hvc)
      exact (continuous_const_smul l).continuousAt
    exact hwc.rpow_const (Or.inr (sub_nonneg.mpr ha.le))
  · filter_upwards [interior_error_ae hv hp hM hfloor] with x hx
    intro hi
    obtain ⟨h₁,h₂⟩ := hx hi
    exact ⟨sub_nonneg.mp h₁,by linarith⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FieldAscoli
section
open TfcTf000 Set Filter Topology
namespace CriticalScale
theorem field_subsequence {N : ℕ} (F : ℕ → Profile N)
    (he : Equicontinuous F) (hb : ∀ x, ∃ B : ℝ, ∀ n, |F n x|≤B) :
    ∃ (v : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoLocallyUniformly (F ∘ φ) v atTop := by
  let G (n : ℕ) : C(Space N,ℝ) := ⟨F n,he.continuous n⟩
  let S := range G
  have hE : Equicontinuous (fun g : S => (g.val : Space N → ℝ)) := by
    let j (g : S) := g.property.choose
    have h (g : S) : G (j g)=g.val := g.property.choose_spec
    convert he.comp j using 1
    funext g x
    exact (congrArg (fun f : C(Space N,ℝ) => f x) (h g)).symm
  haveI : T2Space (UniformOnFun (Space N) ℝ {K | IsCompact K}) := UniformOnFun.t2Space_of_covering (eq_univ_of_forall fun x => mem_sUnion.mpr ⟨{x},isCompact_singleton,mem_singleton x⟩)
  have hc : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F:=fun g : C(Space N,ℝ) => (g : Space N → ℝ))
      (𝔖:={K | IsCompact K}) (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · exact fun K _ => hE.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨B,hB⟩ := hb x
      refine ⟨Icc (-B) B,isCompact_Icc,?_⟩
      rintro g ⟨n,rfl⟩
      exact abs_le.mp (hB n)
  obtain ⟨v,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨v,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht⟩
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ProfileRecovery
section
open TfcTf000 Filter Topology
namespace CriticalScale
theorem recover_profile {N : ℕ} {w V : ℕ → Profile N} {W : Profile N} {R e b : ℕ → ℝ} {b₀ : ℝ}
    (hW : Continuous W) (hV : TendstoLocallyUniformly V W atTop) (hw : ∀ n x, 0≤w n x)
    (hb : Tendsto b atTop (𝓝 b₀)) (hb₀ : 0<b₀) (hbpos : ∀ n, 0<b n)
    (hR : Tendsto R atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n x, ‖x‖<R n → w n x^(b n)≤V n x ∧ V n x≤w n x^(b n)+e n) :
    TendstoLocallyUniformly w (fun x => (W x)^(b₀⁻¹)) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have ht₁ : Tendsto Prod.fst L atTop := tendsto_fst
  have ht₂ : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have hwlim := hW.continuousAt.tendsto.comp ht₂
  have hvlim : Tendsto (fun a : ℕ × Space N => V a.1 a.2) L (𝓝 (W x)) :=
    hwlim.congr_uniformity (tendstoLocallyUniformly_iff_forall_tendsto.mp hV x)
  have helim := he.comp ht₁
  have hr₁ := (hR.comp ht₁).eventually_gt_atTop (‖x‖+1)
  have hr₂ := (continuous_norm.continuousAt.tendsto.comp ht₂).eventually_lt_const (by linarith : ‖x‖<‖x‖+1)
  have hs : ∀ᶠ a : ℕ × Space N in L, w a.1 a.2^(b a.1)≤V a.1 a.2 ∧ V a.1 a.2≤w a.1 a.2^(b a.1)+e a.1 := by
    filter_upwards [hr₁,hr₂] with a h₁ h₂
    exact h _ _ (h₂.trans h₁)
  have hpow : Tendsto (fun a : ℕ × Space N => w a.1 a.2^(b a.1)) L (𝓝 (W x)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun a : ℕ × Space N => V a.1 a.2-e a.1)
      (h:=fun a : ℕ × Space N => V a.1 a.2)
    · simpa only [sub_zero,Function.comp_apply] using hvlim.sub helim
    · exact hvlim
    · exact hs.mono fun a ha => by linarith [ha.2]
    · exact hs.mono fun a ha => ha.1
  have hwl := hpow.rpow ((hb.comp ht₁).inv₀ hb₀.ne') (Or.inr (inv_pos.mpr hb₀))
  have hw' : Tendsto (fun a : ℕ × Space N => w a.1 a.2) L (𝓝 ((W x)^b₀⁻¹)) := by
    simpa only [Function.comp_apply,←Real.rpow_mul (hw _ _),mul_inv_cancel₀ (hbpos _).ne',Real.rpow_one] using hwl
  have hw₀ := hwlim.rpow_const (Or.inr (inv_nonneg.mpr hb₀.le))
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self,Function.comp_apply,L] using hw₀.dist hw'
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.CenterFieldValue
section
open TfcTf000 MeasureTheory Filter Set Topology
namespace CriticalScale
theorem center_field_value {a : Parameters} {u : Profile a.N} (hg : IsGroundState a u)
    (hcenter : u 0=essSup u (lebesgue a.N))
    (hrad : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, u x=f ‖x‖) :
    let M := essSup u (lebesgue a.N)
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => u (l • x)/M
    ContinuousAt (potential a w) 0 → potential a w 0=M^(2-a.q)+1 := by
  intro M l w hV
  have hM : 0<M := (peak_ae_bound hg).2
  have hw : w 0=1 := by simp only [w,smul_zero,hcenter,M,div_self hM.ne']
  have huc := center_continuity hg hcenter hrad
  have hwc : ContinuousAt w 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.comp (g:=u) (by simpa only [smul_zero] using huc)
    exact (continuous_const_smul l).continuousAt
  have he := peak_scale_equation hg hM
  let E := {x : Space a.N | M^(2-a.q)*w x+(w x)^(a.q-1)=potential a w x*(w x)^(a.p-1)}
  have hd : Dense E := (volume : Measure (Space a.N)).dense_of_ae he
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (hd (0 : Space a.N))
  have hw1 : Tendsto (fun n => w (x n)) atTop (𝓝 1) := hw ▸ hwc.tendsto.comp ht
  have hv1 := hV.tendsto.comp ht
  have hq := hw1.rpow_const (p:=a.q-1) (Or.inl one_ne_zero)
  have hp := hw1.rpow_const (p:=a.p-1) (Or.inl one_ne_zero)
  have hleft := (hw1.const_mul (M^(2-a.q))).add hq
  have hright := hv1.mul hp
  have heq := tendsto_nhds_unique (hleft.congr (fun n => hx n)) hright
  simpa only [Real.one_rpow,mul_one] using heq.symm
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.UniformRows
section
open MeasureTheory TfcTf000
open scoped ENNReal Topology
namespace HardCap
theorem uniform_kernel_rows {ι : Type*} {N : ℕ} {s t : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s t] (hs : s≠∞) {K : Profile N} (f : ι → Profile N)
    (hK : MemLp K s volume) (hf : ∀ i, MemLp (f i) t volume)
    {B : ℝ} (hB : ∀ i, ‖(hf i).toLp (f i)‖≤B) (x₀ : Space N) {ε : ℝ} (he : 0<ε) :
    ∃ δ>0, ∀ x, dist x x₀<δ → ∀ i, dist (∫ y, K (x-y)*f i y) (∫ y, K (x₀-y)*f i y)<ε := by
  let g (x : Space N) : C(Space N,Space N) := ⟨fun y => x-y,continuous_const.sub continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (continuous_fst.sub continuous_snd)
  have hmp (x : Space N) : MeasurePreserving (g x) volume volume := Measure.measurePreserving_sub_left _ _
  let k (x : Space N) := Lp.compMeasurePreserving (g x) (hmp x) (hK.toLp K)
  have hk : Continuous k := continuous_const.compMeasurePreservingLp hg hmp hs
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure (Space N)) s t
  have eqrow (i : ι) (x : Space N) : P (k x) ((hf i).toLp (f i)) = ∫ y, K (x-y)*f i y := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ _ _ _ _ = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    have hrow := (hmp x).quasiMeasurePreserving.ae hK.coeFn_toLp
    filter_upwards [Lp.coeFn_compMeasurePreserving (hK.toLp K) (hmp x),hrow,(hf i).coeFn_toLp] with y h1 h2 h3
    change (k x y)*((hf i).toLp (f i) y)=_
    change k x y = hK.toLp K (x-y) at h1
    change hK.toLp K (x-y)=K (x-y) at h2
    rw [h1,h2,h3]
  let C := ‖P‖*(|B|+1)+1
  have hc : 0<C := by dsimp [C]; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hk.continuousAt (x:=x₀)) (ε/C) (div_pos he hc)
  refine ⟨δ,hδ,?_⟩
  intro x hx i
  rw [←eqrow i x,←eqrow i x₀,dist_eq_norm,←ContinuousLinearMap.sub_apply,←map_sub]
  have h1 := (P (k x-k x₀)).le_opNorm ((hf i).toLp (f i))
  have h2 := P.le_opNorm (k x-k x₀)
  have h3 := hd hx
  rw [dist_eq_norm] at h3
  have hb : ‖(hf i).toLp (f i)‖ ≤ |B|+1 := by linarith [hB i,le_abs_self B]
  calc
    _ ≤ (‖P‖*‖k x-k x₀‖)*(|B|+1) := h1.trans (mul_le_mul h2 hb (norm_nonneg _) (by positivity))
    _ ≤ ‖k x-k x₀‖*C := by dsimp [C]; nlinarith [norm_nonneg (k x-k x₀)]
    _ < ε := (lt_div_iff₀ hc).1 h3
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.FieldDifference
section
open TfcTf000 PotentialRegularity SmallSetInteraction MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem clipped_diff_bound {N : ℕ} {α δ : ℝ} (ha : 0<α) (han : α<N) (hd : 0<δ)
    {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N)) (x : Space N) :
    ‖clippedPotential N α δ f x-clippedPotential N α δ g x‖ ≤
      (rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  let K := rieszConstant N α*δ^(α-(N:ℝ))
  unfold clippedPotential
  rw [←integral_sub (clippedPotential_row_integrable ha han hd hf x)
    (clippedPotential_row_integrable ha han hd hg x), ←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => norm_nonneg _
  · exact (hf.sub hg).norm.const_mul K
  · apply ae_of_all
    intro y
    dsimp only
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (clippedKernel_norm_le ha han hd _) (norm_nonneg _)
theorem field_diff_bound {N : ℕ} (hn : 1≤N) {α δ M : ℝ} (ha : 0<α) (han : α<N)
    (hd : 0<δ) (hM : 0≤M) {f g : Profile N} (hf : Integrable f (lebesgue N)) (hg : Integrable g (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, ‖f y‖≤M ∧ ‖g y‖≤M) (x : Space N) :
    ‖densityPotential N α f x-densityPotential N α g x‖ ≤
      2*(M*δ^α*kernelMassOne N α)+(rieszConstant N α*δ^(α-(N:ℝ)))*(∫ y, |f y-g y| ∂lebesgue N) := by
  have he {r : Profile N} (hr : Integrable r (lebesgue N)) (hb' : ∀ᵐ y ∂lebesgue N, ‖r y‖≤M) :=
    (densityPotential_clipped_error hn ha han hr (x0:=x) (R:=2*δ) (by positivity) hM
      (hb'.mono fun _ hy _ => hy) hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
  have h1 := he hf (hb.mono fun _ h => h.1)
  have h2 := he hg (hb.mono fun _ h => h.2)
  have h3 := clipped_diff_bound ha han hd hf hg x
  rw [←dist_eq_norm] at h1 h2 h3 ⊢
  linarith [dist_triangle (densityPotential N α f x) (clippedPotential N α δ f x) (densityPotential N α g x),
    dist_triangle_right (clippedPotential N α δ f x) (densityPotential N α g x) (clippedPotential N α δ g x)]
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.BoundaryRows
section
open TfcTf000 MeasureTheory SmallSetInteraction PotentialRegularity Set Filter
open scoped Topology
namespace CriticalScale
theorem supported_row_lower {N : ℕ} (hn : 1≤N) {α K : ℝ} (ha : 0<α) (han : α<N)
    (hK : 0<K) {ρ : Profile N} (hi : Integrable ρ (lebesgue N))
    (hb : ∀ᵐ y ∂lebesgue N, 0≤ρ y ∧ ρ y≤1)
    (hs : ∀ᵐ y ∂lebesgue N, K<‖y‖ → ρ y=0) {x : Space N} (hx : ‖x‖≤K) :
    rieszConstant N α*(2*K)^(α-(N:ℝ))*(∫ y, ρ y ∂lebesgue N)≤densityPotential N α ρ x := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hrow := (densityPotential_clipped_error hn ha han hi (x0:=x) (R:=2) (by norm_num) zero_le_one
    (hb.mono fun y hy _ => by simpa [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2)
    (δ:=1) zero_lt_one (by norm_num) (x:=x) (by simp)).1
  rw [←integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hrow
  have hnz : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
  filter_upwards [hs,hb,hnz] with y hy hb' hyx
  by_cases h : K<‖y‖
  · simp [hy h]
  apply mul_le_mul_of_nonneg_right _ hb'.1
  rw [rieszKernel_eq_of_ne_zero N α (sub_ne_zero.mpr hyx.symm)]
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha han).le
  apply Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) _ (sub_nonpos.mpr han.le)
  linarith [norm_sub_le x y,le_of_not_gt h]

theorem peak_mass_floor {N : ℕ} (hn : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N) :
    ∃ c : ℝ, 0<c ∧ ∀ (ρ : Profile N), Integrable ρ (lebesgue N) →
      (∀ᵐ y ∂lebesgue N, 0≤ρ y ∧ ρ y≤1) →
      (∃ x, 1/2 ≤ densityPotential N α ρ x) → c ≤ ∫ y, ρ y ∂lebesgue N := by
  let A := kernelMassOne N α
  let d := (1/(8*(A+1)))^(1/α)
  have hA : 0≤A := kernelMassOne_nonneg ha han
  have hden : 0<8*(A+1) := by positivity
  have hd : 0<d := Real.rpow_pos_of_pos (one_div_pos.mpr hden) _
  have hdα : d^α=1/(8*(A+1)) := by
    dsimp [d]; rw [←Real.rpow_mul (one_div_pos.mpr hden).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  let B := rieszConstant N α*d^(α-(N:ℝ))
  have hB : 0<B := mul_pos (rieszConstant_pos ha han) (Real.rpow_pos_of_pos hd _)
  refine ⟨(1/4)/B,div_pos (by norm_num) hB,?_⟩
  intro ρ hi hb hp
  obtain ⟨x,hx⟩ := hp
  have hnorm : ∀ᵐ y ∂lebesgue N, ‖ρ y‖≤1 ∧ ‖(0:ℝ)‖≤1 :=
    hb.mono fun y hy => by simpa [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2
  have h := HardCap.field_diff_bound hn ha han hd zero_le_one hi (integrable_zero _ _ _) hnorm x
  have haz : (∫ y, |ρ y| ∂lebesgue N) = ∫ y, ρ y ∂lebesgue N :=
    integral_congr_ae (hb.mono fun y hy => abs_of_nonneg hy.1)
  simp only [Pi.zero_apply,sub_zero,densityPotential,mul_zero,integral_zero,Real.norm_eq_abs,hdα] at h
  have hs : 2*(1*(1/(8*(A+1)))*A)≤1/4 := by
    field_simp [hden.ne',show A+1≠0 by positivity]; linarith
  rw [haz] at h
  apply (div_le_iff₀ hB).2
  change 1/4 ≤ (∫ y, ρ y ∂lebesgue N)*B
  change |densityPotential N α ρ x|≤2*(1*(1/(8*(A+1)))*A)+B*(∫ y, ρ y ∂lebesgue N) at h
  nlinarith only [hs,h,hx,le_abs_self (densityPotential N α ρ x)]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ClippedHolder
section
open TfcTf000 SmallSetInteraction PotentialRegularity MeasureTheory Filter Set
namespace CriticalScale
theorem clipped_memLp {N : ℕ} (hn : 1≤N) {α d s : ℝ} (ha : 0<α) (han : α<N) (hd : 0<d) (hs : 0<s)
    (hfar : (N:ℝ)<((N:ℝ)-α)*s) : MemLp (clippedKernel N α d) (ENNReal.ofReal s) (lebesgue N) := by
  let B := Metric.ball (0 : Space N) 1
  let C := rieszConstant N α*d^(α-(N:ℝ))
  have hI : MemLp (B.indicator (fun _ : Space N => C)) (ENNReal.ofReal s) (volume : Measure (Space N)) :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet C (Or.inr measure_ball_lt_top.ne)
  have hF := rieszFarKernel_memLp hn ha han hs hfar
  apply (hI.add hF).mono' (clippedKernel_continuous hd).aestronglyMeasurable
  apply ae_of_all
  intro y
  by_cases hy : y∈B
  · simpa [B,rieszFarKernel,hy,show y∈Metric.ball (0:Space N) 1 from hy,Pi.add_apply] using clippedKernel_norm_le ha han hd y
  · have hnorm : 0<‖y‖ := zero_lt_one.trans_le (show 1≤‖y‖ by simpa [B] using hy)
    change ‖clippedKernel N α d y‖≤B.indicator (fun _ => C) y+rieszFarKernel N α y
    rw [indicator_of_notMem hy,zero_add,rieszFarKernel,indicator_of_mem (show y∈(Metric.ball (0:Space N) 1)ᶜ from hy),
      Real.norm_of_nonneg (clippedKernel_nonneg ha han hd y),rieszKernel_eq_of_ne_zero N α (norm_pos_iff.mp hnorm)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hnorm (le_max_right _ _) (sub_nonpos.mpr han.le)) (rieszConstant_pos ha han).le

theorem clipped_holder {N : ℕ} (hn : 1≤N) {α d s t : ℝ} (ha : 0<α) (han : α<N) (hd : 0<d)
    (hs : 0<s) (hfar : (N:ℝ)<((N:ℝ)-α)*s) (hst : s.HolderConjugate t) {ρ : Profile N}
    (hρ : MemLp ρ (ENNReal.ofReal t) (lebesgue N)) (hnn : ∀ᵐ x ∂lebesgue N, 0≤ρ x) (x : Space N) :
    clippedPotential N α d ρ x≤(∫ y, (clippedKernel N α d y)^s ∂lebesgue N)^(1/s)*
      (∫ y, (ρ y)^t ∂lebesgue N)^(1/t) := by
  let K := clippedKernel N α d
  have hK := clipped_memLp hn ha han hd hs hfar
  have hm := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hst (ae_of_all _ fun y => clippedKernel_nonneg ha han hd (x-y))
    hnn (hK.comp_measurePreserving hm) hρ
  have htrans : (∫ y, (K (x-y))^s ∂lebesgue N)=∫ y, (K y)^s ∂lebesgue N :=
    integral_sub_left_eq_self (fun y => (K y)^s) (volume : Measure (Space N)) x
  simpa only [clippedPotential,one_div,Function.comp_apply,htrans,K] using hi
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.UniformField
section
open MeasureTheory TfcTf000 SmallSetInteraction PotentialRegularity
namespace CriticalScale
theorem uniform_field_rows {ι : Type*} {N : ℕ} (hn : 1≤N) {α s t : ℝ}
    (ha : 0<α) (han : α<N) (hs : 1<s) (ht : 1<t) (hpair : 1/s+1/t=1)
    (hfar : (N:ℝ)<((N:ℝ)-α)*s) (f : ι → Profile N)
    (hi : ∀ i, Integrable (f i) (lebesgue N)) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal t) (lebesgue N))
    (hb : ∀ i, ∀ᵐ y ∂lebesgue N, ‖f i y‖≤1) {B : ℝ}
    (hB : ∀ i, (eLpNorm (f i) (ENNReal.ofReal t) (lebesgue N)).toReal≤B)
    (x₀ : Space N) {ε : ℝ} (he : 0<ε) :
    ∃ δ>0, ∀ x, dist x x₀<δ → ∀ i, dist (densityPotential N α (f i) x) (densityPotential N α (f i) x₀)<ε := by
  have hs0 := zero_lt_one.trans hs
  have ht0 := zero_lt_one.trans ht
  haveI : Fact (1≤ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs.le⟩
  haveI : Fact (1≤ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht.le⟩
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal t) := by
    apply ENNReal.holderConjugate_iff.mpr
    rw [← ENNReal.ofReal_inv_of_pos hs0,← ENNReal.ofReal_inv_of_pos ht0,← ENNReal.ofReal_add (inv_nonneg.mpr hs0.le) (inv_nonneg.mpr ht0.le)]
    simpa [one_div] using congrArg ENNReal.ofReal hpair
  let A := kernelMassOne N α
  have hA : 0≤A := kernelMassOne_nonneg ha han
  let d := (ε/(4*(A+1)))^(1/α)
  have hden : 0<4*(A+1) := by positivity
  have hd : 0<d := Real.rpow_pos_of_pos (div_pos he hden) _
  have hdα : d^α=ε/(4*(A+1)) := by
    dsimp [d]; rw [←Real.rpow_mul (div_pos he hden).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  have herr (i : ι) (x : Space N) : dist (densityPotential N α (f i) x) (clippedPotential N α d (f i) x) ≤ ε/4 := by
    have hlocal : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x (2*d) → ‖f i y‖≤1 := (hb i).mono fun y h _ => h
    have h := (densityPotential_clipped_error hn ha han (hi i) (by positivity : 0<2*d) zero_le_one hlocal hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
    rw [←dist_eq_norm,one_mul,hdα] at h
    apply h.trans
    change ε/(4*(A+1))*A≤ε/4
    rw [div_mul_eq_mul_div,div_le_iff₀ hden]
    nlinarith
  have hfV (i : ι) : MemLp (f i) (ENNReal.ofReal t) (volume : Measure (Space N)) := hf i
  obtain ⟨δ,hδ,hrow⟩ := HardCap.uniform_kernel_rows ENNReal.ofReal_ne_top f (clipped_memLp hn ha han hd hs0 hfar) hfV
    (B:=B) (fun i => (Lp.norm_toLp (f i) (hfV i)).le.trans (hB i)) x₀ (show 0<ε/2 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x hx i
  have h := hrow x hx i
  change dist (clippedPotential N α d (f i) x) (clippedPotential N α d (f i) x₀)<ε/2 at h
  linarith [dist_triangle (densityPotential N α (f i) x) (clippedPotential N α d (f i) x) (densityPotential N α (f i) x₀),
    dist_triangle_right (clippedPotential N α d (f i) x) (densityPotential N α (f i) x₀) (clippedPotential N α d (f i) x₀),herr i x,herr i x₀]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.BallComparison
section
namespace HardCap
open TfcTf000 AlphaZero Restoration
noncomputable def trialBound (N : ℕ) (a p : ℝ) := restoredEnergy N a p 1
  (interaction ⟨N,a,p,2⟩ (ballTrial N))
theorem trial_energy_bound {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hq : 2 ≤ a.q) : energy a u ≤ trialBound a.N a.alpha a.p := by
  have ha := hu.isAdmissible
  have hn : 0 < (a.N:ℝ) := by exact_mod_cast ha.N_pos
  have hα := ha.alpha_pos
  have hp := ha.p_pos
  have hq0 : 0 < a.q := by linarith
  let w := ballTrial a.N
  have hD : 0 < interaction a w := (ballTrial_admissible a).interaction_pos ha (ballTrial_nonzero ha.1)
  have hcost : localEnergy a w = 1/2+1/a.q := by
    simp [w,localEnergy,ballTrial_massL2 ha.1,ballTrial_localLq ha.1 hq0]
  have hC : 0 < localEnergy a w := by rw [hcost]; positivity
  have hC1 : localEnergy a w ≤ 1 := by
    rw [hcost]; have hh := (div_le_iff₀ hq0).2 (show 1 ≤ (1/2:ℝ)*a.q by linarith); linarith
  apply (ground_le_restored_energy hu w (ballTrial_admissible a) (ballTrial_nonzero ha.1) hC hD).trans
  change restoredEnergy _ _ _ _ (interaction a w) ≤ restoredEnergy _ _ _ 1 (interaction a w)
  have hbase := restoringRatio_pos hn hα hp hC hD
  have hscale : restoringRatio a.N a.alpha a.p (localEnergy a w) (interaction a w) ≤
      restoringRatio a.N a.alpha a.p 1 (interaction a w) := by
    unfold restoringRatio
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by positivity)) (by positivity)
  unfold restoredEnergy
  apply mul_le_mul _ (Real.rpow_le_rpow hbase.le hscale (by positivity)) (Real.rpow_nonneg hbase.le _) (by positivity)
  exact mul_le_mul_of_nonneg_left hC1 (by positivity)
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.UniformMoments
section
namespace HardCap
open TfcTf000
noncomputable def momentBound (N : ℕ) (α p : ℝ) := (2*p*N/α)*trialBound N α p
theorem ground_uniform_moments {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hp : 1<a.p) (hq : 2≤a.q) :
    massL2 u+localLq a.q u ≤ momentBound a.N a.alpha a.p := by
  have ha := hu.isAdmissible.alpha_pos
  have hp0 : 0<a.p := by linarith
  have pp := hu.2.2.1.2.2
  rw [pohozaev_eq_localEnergy] at pp
  have id : interaction a u = (2*a.p*a.N/a.alpha)*energy a u := by
    rw [energy_eq_localEnergy,div_mul_eq_mul_div,eq_div_iff ha.ne']
    field_simp [hp0.ne'] at pp ⊢
    linear_combination -pp
  rw [← ground_moment_eq hu hp (by linarith),id]
  exact mul_le_mul_of_nonneg_left (trial_energy_bound hu hq) (by positivity)
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.CriticalMass
section
open MeasureTheory Filter TfcTf000 HardCap
open scoped Topology
namespace CriticalScale
theorem scaled_moment {N : ℕ} (u : Profile N) (s : ℝ) {M l : ℝ} (hM : 0<M) (hl : 0<l) :
    localLq s (fun x => u (l • x)/M)=M^(-s)*l^(-(N:ℝ))*localLq s u := by
  have h : localLq s (fun x => u (l • x)/M)=M^(-s)*localLq s (dilate l⁻¹ u) := by
    unfold localLq
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only [absPow,dilate,inv_inv,abs_div,abs_of_pos hM,Real.div_rpow (abs_nonneg _) hM.le,Real.rpow_neg hM.le]
    ring
  rw [h,localLq_dilate s u (inv_pos.mpr hl),Real.rpow_neg hl.le,Real.rpow_natCast,inv_pow]
  ring

theorem critical_moment_identity {N : ℕ} {α p r q M : ℝ} (ha : 0<α) (hn : 0<(N:ℝ))
    (hr : r=2*N*p/((N:ℝ)+α)) (hM : 0<M) (u : Profile N) :
    let l := M^((q-2*p)/α)
    localLq r (fun x => u (l • x)/M)=M^(-((N:ℝ)/α)*(q-r))*localLq r u := by
  intro l
  rw [scaled_moment u r hM (Real.rpow_pos_of_pos hM _)]
  congr 1
  rw [←Real.rpow_mul hM.le,←Real.rpow_add hM]
  congr 1; rw [hr]; field_simp [ha.ne',(add_pos hn ha).ne']; ring
theorem critical_moment_bound {N : ℕ} {α p r q : ℝ} (hn : 1≤N) (ha : 0<α) (hr : r=2*N*p/((N:ℝ)+α))
    (hr2 : 2<r) (hrq : r<q) (hp : 2<p) {v : Profile N} (hg : IsGroundState ⟨N,α,p,q⟩ v)
    {M : ℝ} (hM : 1≤M) :
    let l := M^((q-2*p)/α)
    localLq r (fun x => v (l • x)/M) ≤ momentBound N α p := by
  intro l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hA := hg.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hq0 : 0<q := by linarith
  have hB := hg.isSolution.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hB' : Integrable (fun x => |v x|^q) (lebesgue N) := by simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hB
  have hA' : Integrable (fun x => |v x|^2) (lebesgue N) := hA
  have hbound : localLq r v ≤ massL2 v+localLq q v := by
    unfold massL2 localLq absPow
    rw [←integral_add hA' hB']
    apply integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hA'.add hB')
    apply ae_of_all
    intro x
    change |v x|^r≤|v x|^2+|v x|^q
    rcases le_total |v x| 1 with hv|hv
    · have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (v x)) hv (by norm_num : (0:ℝ)≤2) hr2.le
      rw [Real.rpow_two] at hh
      exact hh.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le hv hrq.le).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hpos := zero_lt_one.trans_le hM
  rw [critical_moment_identity ha hn0 hr hpos]
  have he : M^(-((N:ℝ)/α)*(q-r))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hM
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hn0.le ha.le)) (sub_nonneg.mpr hrq.le))
  exact (mul_le_of_le_one_left (localLq_nonneg r v) he).trans
    (hbound.trans (ground_uniform_moments (a:=⟨N,α,p,q⟩) hg (by linarith) (by change 2≤q; linarith)))
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.DensityNormFloor
section
open MeasureTheory TfcTf000 SmallSetInteraction PotentialRegularity Filter
namespace CriticalScale
theorem density_norm_floor {N : ℕ} (hn : 1≤N) {α s t : ℝ} (ha : 0<α) (han : α<N)
    (hs : 0<s) (hfar : (N:ℝ)<((N:ℝ)-α)*s) (hst : s.HolderConjugate t) :
    ∃ c : ℝ, 0<c ∧ ∀ ρ : Profile N, Integrable ρ (lebesgue N) →
    MemLp ρ (ENNReal.ofReal t) (lebesgue N) → (∀ᵐ y ∂lebesgue N, 0≤ρ y ∧ ρ y≤1) →
    (∃ x, 1/2 ≤ densityPotential N α ρ x) → c≤(∫ y, (ρ y)^t ∂lebesgue N)^(1/t) := by
  let A := kernelMassOne N α
  have hA : 0≤A := kernelMassOne_nonneg ha han
  let d := (1/(4*(A+1)))^(1/α)
  have hden : 0<4*(A+1) := by positivity
  have hd : 0<d := Real.rpow_pos_of_pos (one_div_pos.mpr hden) _
  have hdα : d^α=1/(4*(A+1)) := by
    dsimp [d]; rw [←Real.rpow_mul (one_div_pos.mpr hden).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  have herr : 1*d^α*A ≤ 1/4 := by
    rw [hdα]; field_simp [hden.ne',show A+1≠0 by positivity]; linarith
  let K := (∫ y, (clippedKernel N α d y)^s ∂lebesgue N)^(1/s)
  have hK : 0≤K := Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (clippedKernel_nonneg ha han hd y) _) _
  refine ⟨(1/4)/(K+1),div_pos (by norm_num) (by positivity),?_⟩
  intro ρ hi hL hb hpeak
  obtain ⟨x,hx⟩ := hpeak
  have hlocal : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x (2*d) → ‖ρ y‖≤1 :=
    hb.mono fun y h _ => by simpa only [Real.norm_of_nonneg h.1] using h.2
  have hclip := (densityPotential_clipped_error hn ha han hi (by positivity : 0<2*d) zero_le_one hlocal hd (by linarith) (x:=x) (by rw [dist_self]; linarith)).2
  have hc := clipped_holder hn ha han hd hs hfar hst hL (hb.mono fun _ h => h.1) x
  let Z := (∫ y, (ρ y)^t ∂lebesgue N)^(1/t)
  have hZ : 0≤Z := Real.rpow_nonneg (integral_nonneg_of_ae (hb.mono fun _ h => Real.rpow_nonneg h.1 t)) _
  change clippedPotential N α d ρ x ≤ K*Z at hc
  rw [Real.norm_eq_abs] at hclip
  apply (div_le_iff₀ (by positivity : 0<K+1)).2
  change 1/4≤Z*(K+1)
  linarith [le_abs_self (densityPotential N α ρ x-clippedPotential N α d ρ x),hclip.trans herr,show Z*(K+1)=K*Z+Z by ring]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ScaledDensity
section
open TfcTf000 MeasureTheory MeasureTheory.Measure Filter Set
namespace CriticalScale
theorem density_inputs {a : Parameters} {v : Profile a.N} (hg : IsGroundState a v) {R : ℝ}
    (hR : 0<R) (htail : ∀ x, R≤‖x‖ → v x=0) {M l : ℝ} (hl : 0<l)
    (hcap : ∀ᵐ x ∂lebesgue a.N, v x≤M) (hM : 0<M) :
    let w := fun y => v (l • y)/M
    let ρ := absPow a.p w
    Integrable ρ (lebesgue a.N) ∧ (∀ᵐ y ∂lebesgue a.N, 0≤ρ y ∧ ρ y≤1) ∧
    (∀ y, R/l≤‖y‖ → ρ y=0) := by
  intro w ρ
  have hm := quasiMeasurePreserving_smul (volume : Measure (Space a.N)) hl.ne'
  have hmeas : AEStronglyMeasurable ρ (lebesgue a.N) :=
    (((hg.isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving hm).aemeasurable.div_const M).abs.pow_const a.p).aestronglyMeasurable
  have hnn y : 0≤ρ y := Real.rpow_nonneg (abs_nonneg _) _
  have hsmall : ∀ᵐ y ∂lebesgue a.N, 0≤ρ y ∧ ρ y≤1 := by
    filter_upwards [hm.ae hcap,hm.ae hg.isSolution.2.1] with y hy hy0
    refine ⟨hnn y,?_⟩
    change |v (l • y)/M|^a.p≤1
    rw [abs_of_nonneg (div_nonneg hy0 hM.le)]
    exact Real.rpow_le_one (div_nonneg hy0 hM.le) ((div_le_one hM).2 hy) hg.isAdmissible.p_pos.le
  have hsupport y (hy : R/l≤‖y‖) : ρ y=0 := by
    have hpos : R≤‖l • y‖ := by
      rw [norm_smul,Real.norm_of_nonneg hl.le]
      linarith [(div_le_iff₀ hl).1 hy]
    simp only [ρ,w,absPow,htail _ hpos,zero_div,abs_zero,Real.zero_rpow hg.isAdmissible.p_pos.ne']
  refine ⟨?_,hsmall,hsupport⟩
  let B := Metric.ball (0 : Space a.N) (R/l)
  have hi : Integrable (B.indicator (fun _ : Space a.N => (1:ℝ))) (volume : Measure (Space a.N)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply hi.mono' hmeas
  filter_upwards [hsmall] with y hy
  rw [Real.norm_of_nonneg hy.1]
  by_cases h : y∈B
  · simpa only [indicator_of_mem h] using hy.2
  · have hz : R/l≤‖y‖ := by simpa [B] using h
    rw [hsupport y hz,indicator_of_notMem h]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.ExponentPair
section
namespace HardCap
theorem fixed_kernel_exponents {n a p : ℝ} (hn : 0<n) (ha : 0<a) (han : a<n)
    (hpa : 1+a/n<p) (hp2 : p<2) :
    ∃ r s t v : ℝ, 1<r ∧ 1<s ∧ 1<t ∧ 1<v ∧
      1/t+1/r=1 ∧ 1/v+1/s=1 ∧ (n-a)*t<n ∧ n<(n-a)*v ∧ 2≤p*r ∧ 2≤p*s := by
  have hp1 : 1 < p := by linarith [div_pos ha hn]
  have hp : 0<p := by linarith
  have hanp : 2*a<n*p := by
    have hh : a < (p-1)*n := (div_lt_iff₀ hn).1 (by linarith)
    nlinarith
  let r := 2+n/a
  have hr : 2<r := by dsimp [r]; linarith [div_pos hn ha]
  have hr1 : 0<r-1 := by linarith
  have hr0 : 0<r := by linarith
  have har : n<a*r := by dsimp [r]; field_simp [ha.ne']; nlinarith
  have h2p : 0<2-p := by linarith
  refine ⟨r,2/p,r/(r-1),2/(2-p),by linarith,(lt_div_iff₀ hp).2 (by linarith),
    (lt_div_iff₀ hr1).2 (by linarith),(lt_div_iff₀ h2p).2 (by linarith),?_,?_,?_,?_,?_,?_⟩
  · field_simp [hr1.ne',hr0.ne']; ring
  · field_simp [hp.ne',h2p.ne']; ring
  · rw [← mul_div_assoc,div_lt_iff₀ hr1]; nlinarith
  · rw [← mul_div_assoc,lt_div_iff₀ h2p]; nlinarith
  · nlinarith [mul_pos (sub_pos.mpr hp1) hr0]
  · rw [mul_div_cancel₀ _ hp.ne']
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.UniformConvolution
section
open MeasureTheory TfcTf000
open scoped ENNReal
namespace HardCap
-- The explicit majorant in the public SolutionRegularityYoung convolution proof.
theorem explicit_convolution_bound {N : ℕ} {K rho : Profile N} {t r : ℝ}
    (ht : 1 < t) (hr : 1 < r) (hb : 1 / t + 1 / r = 1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    ∀ x : Space N,
      Integrable (fun y => K (x - y) * rho y) (lebesgue N) ∧
      |∫ y, K (x - y) * rho y ∂lebesgue N| ≤ (∫ y, |K y|^t ∂lebesgue N)/t+(∫ y, |rho y|^r ∂lebesgue N)/r := by
  dsimp only [lebesgue] at hK hrho ⊢
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconj : t.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hb⟩
  have hKP : Integrable (fun y => |K y| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hrP : Integrable (fun y => |rho y| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  let C : ℝ := (∫ y, |K y| ^ t) / t + (∫ y, |rho y| ^ r) / r
  intro x
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hkx : Integrable (fun y => |K (x - y)| ^ t) volume :=
    hmp.integrable_comp_of_integrable (g := fun y : Space N => |K y| ^ t) hKP
  have hmajorant : Integrable (fun y => |K (x - y)| ^ t / t + |rho y| ^ r / r) volume :=
    (hkx.div_const t).add (hrP.div_const r)
  have hprodMeas : AEStronglyMeasurable (fun y => K (x - y) * rho y) volume :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mul
      hrho.aestronglyMeasurable
  have hyoung : ∀ y, ‖K (x - y) * rho y‖ ≤ |K (x - y)| ^ t / t + |rho y| ^ r / r := by
    intro y
    simpa only [Real.norm_eq_abs, abs_mul] using
      Real.young_inequality_of_nonneg (abs_nonneg (K (x - y))) (abs_nonneg (rho y)) hconj
  have hi : Integrable (fun y => K (x - y) * rho y) volume :=
    hmajorant.mono' hprodMeas (Filter.Eventually.of_forall hyoung)
  refine ⟨hi, ?_⟩
  calc
    |∫ y, K (x - y) * rho y| ≤ ∫ y, ‖K (x - y) * rho y‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (x - y) * rho y)
    _ ≤ ∫ y, |K (x - y)| ^ t / t + |rho y| ^ r / r :=
      integral_mono hi.norm hmajorant hyoung
    _ = C := by
      rw [integral_add (hkx.div_const t) (hrP.div_const r), integral_div, integral_div,
        integral_sub_left_eq_self (fun y => |K y| ^ t) volume x]

end HardCap
end

-- Conjectures.Tfc.Tf022Part01.FixedPower
section
open MeasureTheory
namespace HardCap
theorem intermediate_integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {q s : ℝ} (hs : 2 ≤ s) (hsq : s ≤ q)
    (h₂ : Integrable (fun x => |f x|^2) μ) (hq : Integrable (fun x => |f x|^q) μ)
    (hm : AEStronglyMeasurable f μ) :
    Integrable (fun x => |f x|^s) μ ∧
    (∫ x, |f x|^s ∂μ) ≤ (∫ x, |f x|^2 ∂μ)+(∫ x, |f x|^q ∂μ) := by
  have hbound (x : X) : |f x|^s ≤ |f x|^2+|f x|^q := by
    rcases le_total |f x| 1 with h|h
    · have hh := Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg (f x)) h hs
      have hsq' : |f x| ^ s ≤ |f x| ^ (2:ℝ) := by apply hh; intro _ he; linarith
      rw [Real.rpow_two] at hsq'
      linarith [Real.rpow_nonneg (abs_nonneg (f x)) q]
    · linarith [Real.rpow_le_rpow_of_exponent_le h hsq, sq_nonneg |f x|]
  have hI : Integrable (fun x => |f x|^s) μ := (h₂.add hq).mono'
    (hm.aemeasurable.abs.pow_const s).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) s)] using hbound x)
  exact ⟨hI,by rw [← integral_add h₂ hq]; exact integral_mono_ae hI (h₂.add hq) (ae_of_all _ hbound)⟩
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.OriginalPotential
section
namespace HardCap
open MeasureTheory TfcTf000 SolutionRegularity
noncomputable def kernelCost {N : ℕ} (K : Profile N) (t : ℝ) := (∫ y, |K y|^t ∂lebesgue N)/t
theorem row_from_moments {a : Parameters} {u K : Profile a.N}
    (ha : a.IsAdmissible) (hu : AdmissibleFunction a u)
    {r t B : ℝ} (hr : 1 < r) (ht : 1 < t) (hb : 1/t+1/r=1)
    (hlo : 2 ≤ a.p*r) (hhi : a.p*r ≤ a.q) (hk : MemLp K (ENNReal.ofReal t) (lebesgue a.N))
    (hB : massL2 u+localLq a.q u ≤ B) (x : Space a.N) :
    Integrable (fun y => K (x-y)*absPow a.p u y) (lebesgue a.N) ∧
    |kernelPotential K (absPow a.p u) x| ≤ kernelCost K t+B/r := by
  have hr0 := zero_lt_one.trans hr
  have hq0 : 0 < a.q := by linarith
  have h2 := hu.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hq := hu.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hmid := intermediate_integral_bound hlo hhi (by simpa only [Real.norm_eq_abs] using h2)
    (by simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hq) hu.1.aestronglyMeasurable
  have he (y : Space a.N) : |absPow a.p u y|^r = |u y|^(a.p*r) := by
    simp only [absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),Real.rpow_mul (abs_nonneg _)]
  obtain ⟨hi,hn⟩ := explicit_convolution_bound ht hr hb hk (hu.density_memLp ha hr0 hlo hhi) x
  refine ⟨hi,hn.trans ?_⟩
  simp_rw [he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (hmid.2.trans hB) hr0.le)
theorem original_two_rows {a : Parameters} {u : Profile a.N} (ha : a.IsAdmissible)
    (hu : AdmissibleFunction a u) {r s t v B : ℝ} (hr : 1<r) (hs : 1<s) (ht : 1<t) (hv : 1<v)
    (h1 : 1/t+1/r=1) (h2 : 1/v+1/s=1)
    (hn : ((a.N:ℝ)-a.alpha)*t<a.N) (hf : (a.N:ℝ)<((a.N:ℝ)-a.alpha)*v)
    (hrlo : 2≤a.p*r) (hrhi : a.p*r≤a.q) (hslo : 2≤a.p*s) (hshi : a.p*s≤a.q)
    (hB : massL2 u+localLq a.q u≤B) (x : Space a.N) :
    |potential a u x| ≤ (kernelCost (rieszNearKernel a.N a.alpha) t+B/r)+
      (kernelCost (rieszFarKernel a.N a.alpha) v+B/s) := by
  obtain ⟨ni,nb⟩ := row_from_moments ha hu hr ht h1 hrlo hrhi
    (rieszNearKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans ht) hn) hB x
  obtain ⟨fi,fb⟩ := row_from_moments ha hu hs hv h2 hslo hshi
    (rieszFarKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans hv) hf) hB x
  rw [potential_eq_split ni fi]
  exact (abs_add_le _ _).trans (add_le_add nb fb)
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.PrevUniformField
section
open TfcTf000
namespace HardCap
theorem field_uniform {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) :
    ∃ Q C : ℝ, ∀ q : ℝ, Q≤q → ∀ u : Profile N,
      IsGroundState ⟨N,α,p,q⟩ u → ∀ x, |potential ⟨N,α,p,q⟩ u x|≤C := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  obtain ⟨r,s,t,v,hr,hs,ht,hv,h1,h2,hnear,hfar,hlo,slo⟩ := fixed_kernel_exponents hn0 ha han hp hp2
  let B := momentBound N α p
  refine ⟨max 2 (max (p*r) (p*s)), (kernelCost (rieszNearKernel N α) t+B/r)+
    (kernelCost (rieszFarKernel N α) v+B/s),?_⟩
  intro q hq u hu x
  have h2q := (le_max_left _ _).trans hq
  have hq' := (le_max_right _ _).trans hq
  exact original_two_rows hu.isAdmissible hu.isSolution.1 hr hs ht hv h1 h2 hnear hfar hlo
    ((le_max_left _ _).trans hq') slo ((le_max_right _ _).trans hq') (ground_uniform_moments hu hp1 h2q) x
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.PointwiseCap
section
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem pow_sub_le_field {u V p q : ℝ} (hu : 0<u)
    (he : u+u^(q-1)=V*u^(p-1)) : u^(q-p) ≤ V := by
  have hmul : u^(q-p)*u^(p-1)=u^(q-1) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu (p-1)) : u^(q-p) ≤ V)
  rw [hmul]
  linarith
theorem eventual_cap {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, u j x≤1+ε := by
  obtain ⟨Q,C,hC⟩ := field_uniform hn ha han hp hp2
  intro ε hε
  have he : Tendsto (fun j => (1+ε)^(q j-p)) atTop atTop := by
    apply (tendsto_rpow_atTop_of_base_gt_one (1+ε) (by linarith : 1<1+ε)).comp
    exact tendsto_atTop.2 fun z => (hq.eventually_ge_atTop (z+p)).mono fun j hj => by linarith
  filter_upwards [hq.eventually_ge_atTop Q,hq.eventually_gt_atTop p,he.eventually_gt_atTop C] with j hj hqj hjC
  filter_upwards [(hg j).isSolution.2.2.2] with x hx
  by_contra! hgt
  have hpos : 0<u j x := by linarith
  have hb := (pow_sub_le_field hpos hx).trans ((le_abs_self _).trans (hC _ hj _ (hg j) x))
  have hh := Real.rpow_le_rpow (by linarith : 0≤1+ε) hgt.le (sub_nonneg.mpr hqj.le)
  linarith
end HardCap
end

-- Conjectures.Tfc.Tf022Part01.FieldPeak
section
open TfcTf000 MeasureTheory Filter Set
namespace CriticalScale
theorem peak_field_floor {a : Parameters} {u : Profile a.N} (hg : IsGroundState a u) :
    let M := essSup u (lebesgue a.N)
    let l := M^((a.q-2*a.p)/a.alpha)
    ∃ x, 1/2 ≤ potential a (fun y => u (l • y)/M) x := by
  intro M l
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨_,hM⟩ := peak_ae_bound hg
  have hM' : 0<M := hM
  have hl : 0<l := Real.rpow_pos_of_pos hM' _
  have hd := sub_pos.mpr hg.isAdmissible.q_gt_p
  let b := (1/2:ℝ)^((a.q-a.p)⁻¹)
  have hb0 : 0<b := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : b<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hd)
  have he : b^(a.q-a.p)=1/2 := Real.rpow_inv_rpow (by norm_num) hd.ne'
  have hpeak : ∃ y, M*b<u y ∧ u y+u y^(a.q-1)=potential a u y*u y^(a.p-1) := by
    by_contra! hbad
    have hx : ∀ᵐ y ∂lebesgue a.N, u y≤M*b := hg.isSolution.2.2.2.mono fun y hy =>
      le_of_not_gt fun hy' => hbad y hy' hy
    have hcb := isCoboundedUnder_le_of_eventually_le (ae (lebesgue a.N)) (x:=0) hg.isSolution.2.1
    have hle : M≤M*b := essSup_le_of_ae_le _ hx hcb
    nlinarith [mul_pos hM' (sub_pos.mpr hb1)]
  obtain ⟨y,hy,hy'⟩ := hpeak
  refine ⟨l⁻¹ • y,?_⟩
  rw [peak_scale_field a u hM' hg.isAdmissible.alpha_pos]
  change 1/2≤M^(a.p-a.q)*potential a u (l • (l⁻¹ • y))
  rw [smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
  have h1 := Real.rpow_le_rpow (mul_nonneg hM'.le hb0.le) hy.le hd.le
  rw [Real.mul_rpow hM'.le hb0.le,he] at h1
  have h2 := HardCap.pow_sub_le_field ((mul_pos hM' hb0).trans hy) hy'
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hM'.le (a.p-a.q))
  rwa [←mul_assoc,←Real.rpow_add hM',show a.p-a.q+(a.q-a.p)=0 by ring,Real.rpow_zero,one_mul] at h3
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.LogBound
section
open MeasureTheory TfcTf000 SmallSetInteraction Filter HardCap
namespace CriticalScale
theorem log_bound {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) :
    ∃ C : ℝ, ∀ {q : ℝ} {v : Profile N}, r<q → IsGroundState ⟨N,α,p,q⟩ v →
    (∃ R : ℝ, 0<R ∧ ∀ x, R≤‖x‖ → v x=0) →
    let M := essSup v (lebesgue N)
    1≤M → (q-r)*Real.log M≤C := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hm := sub_pos.mpr han
  have hp0 : 0<p := by linarith
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let s := 2*(N:ℝ)/((N:ℝ)-α)
  have ht1 : 1<t := by dsimp [t]; rw [lt_div_iff₀ hs]; linarith
  have hs1 : 1<s := by dsimp [s]; rw [lt_div_iff₀ hm]; linarith
  have ht0 := zero_lt_one.trans ht1
  have hs0 := zero_lt_one.trans hs1
  have hconj : s.HolderConjugate t := Real.holderConjugate_iff.mpr ⟨hs1,by dsimp [s,t]; field_simp [hn0.ne',hs.ne',hm.ne']; ring⟩
  have hfar : (N:ℝ)<((N:ℝ)-α)*s := by dsimp [s]; rw [mul_comm, div_mul_cancel₀ _ hm.ne']; linarith
  obtain ⟨c,hc,hfloor⟩ := density_norm_floor hn ha han hs0 hfar hconj
  let B := momentBound N α p
  let D := (|B|+1)/(c^t)
  have hD : 0<D := div_pos (by positivity) (Real.rpow_pos_of_pos hc _)
  refine ⟨Real.log D/((N:ℝ)/α),?_⟩
  intro q v hqr hg hsupport M hM
  obtain ⟨R,hR,htail⟩ := hsupport
  let l := M^((q-2*p)/α)
  let w := fun x => v (l • x)/M
  let ρ := absPow p w
  have hMp := zero_lt_one.trans_le hM
  have hl : 0<l := Real.rpow_pos_of_pos hMp _
  obtain ⟨hI,hb,_⟩ := density_inputs (a:=⟨N,α,p,q⟩) hg hR htail hl (peak_ae_bound hg).1 hMp
  have hI' : Integrable ρ (lebesgue N) := hI
  have hLp : MemLp ρ (ENNReal.ofReal t) (lebesgue N) := by
    apply (integrable_norm_rpow_iff hI'.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal ht0.le]
    apply hI'.mono' (hI'.aestronglyMeasurable.norm.aemeasurable.pow_const t).aestronglyMeasurable
    filter_upwards [hb] with x hx
    change ‖‖ρ x‖^t‖≤ρ x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg hx.1]
    simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ht1.le
  have hpeak := peak_field_floor (a:=⟨N,α,p,q⟩) hg
  have hf := hfloor ρ hI' hLp hb hpeak
  have hpt : p*t=r := by dsimp [t]; rw [hr]; ring
  have he x : (ρ x)^t=|w x|^r := by
    change (|w x|^p)^t=|w x|^r
    rw [←Real.rpow_mul (abs_nonneg _),hpt]
  simp_rw [he] at hf
  change c≤(localLq r w)^(1/t) at hf
  have hh := Real.rpow_le_rpow hc.le hf ht0.le
  rw [←Real.rpow_mul (localLq_nonneg r w),one_div_mul_cancel ht0.ne',Real.rpow_one] at hh
  have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos hp0 hm]
  have hmoment : localLq r v≤B := by
    simpa only [Real.one_rpow,one_smul,div_one] using (critical_moment_bound hn ha hr (hp.trans hpr) hqr hp hg (M:=1) le_rfl)
  have hscale := critical_moment_identity (q:=q) ha hn0 hr hMp v
  change localLq r w=_ at hscale
  rw [hscale] at hh
  have hx : M^(((N:ℝ)/α)*(q-r))≤D := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hc t)).2
    rw [neg_mul,Real.rpow_neg hMp.le,inv_mul_eq_div] at hh
    have H := (le_div_iff₀ (Real.rpow_pos_of_pos hMp _)).1 hh
    nlinarith only [H,hmoment,le_abs_self B]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hMp _) hx
  rw [Real.log_rpow hMp] at hlog
  exact (le_div_iff₀ (div_pos hn0 ha)).2 (by linarith only [hlog])
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.GroundFieldRows
section
open MeasureTheory TfcTf000 SmallSetInteraction Filter HardCap
namespace CriticalScale
noncomputable def scaledSource {N : ℕ} (α p q : ℝ) (v : Profile N) : Profile N :=
  let M := essSup v (lebesgue N)
  absPow p (fun x => v ((M^((q-2*p)/α)) • x)/M)
theorem ground_field_rows {ι : Type*} {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) (q : ι → ℝ) (v : ι → Profile N)
    (hqr : ∀ i, r<q i) (hg : ∀ i, IsGroundState ⟨N,α,p,q i⟩ (v i))
    (hR : ∀ i, ∃ R : ℝ, 0<R ∧ ∀ x, R≤‖x‖ → v i x=0)
    (hcap : ∀ i, 1≤essSup (v i) (lebesgue N)) (x₀ : Space N) {ε : ℝ} (heps : 0<ε) :
    let V := fun i => densityPotential N α (scaledSource α p (q i) (v i))
    ∃ δ>0, ∀ x, dist x x₀<δ → ∀ i, dist (V i x) (V i x₀)<ε := by
  intro V
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hm := sub_pos.mpr han
  have hp0 : 0<p := by linarith
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let s := 2*(N:ℝ)/((N:ℝ)-α)
  have ht1 : 1<t := by dsimp [t]; rw [lt_div_iff₀ hs]; linarith
  have hs1 : 1<s := by dsimp [s]; rw [lt_div_iff₀ hm]; linarith
  have ht0 := zero_lt_one.trans ht1
  have hs0 := zero_lt_one.trans hs1
  have hconj : s.HolderConjugate t := Real.holderConjugate_iff.mpr ⟨hs1,by dsimp [s,t]; field_simp [hn0.ne',hs.ne',hm.ne']; ring⟩
  have hfar : (N:ℝ)<((N:ℝ)-α)*s := by dsimp [s]; rw [mul_comm, div_mul_cancel₀ _ hm.ne']; linarith
  let f := fun i => scaledSource α p (q i) (v i)
  let B := (momentBound N α p)^(1/t)
  have H (i : ι) : Integrable (f i) (lebesgue N) ∧ MemLp (f i) (ENNReal.ofReal t) (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, ‖f i x‖≤1) ∧ (eLpNorm (f i) (ENNReal.ofReal t) (lebesgue N)).toReal≤B := by
    let M := essSup (v i) (lebesgue N)
    have hM : 1≤M := hcap i
    obtain ⟨R,hR,htail⟩ := hR i
    let l := M^((q i-2*p)/α)
    let w := fun x => v i (l • x)/M
    let ρ := absPow p w
    have hMp := zero_lt_one.trans_le hM
    have hl : 0<l := Real.rpow_pos_of_pos hMp _
    obtain ⟨hI,hb,_⟩ := density_inputs (a:=⟨N,α,p,q i⟩) (hg i) hR htail hl (peak_ae_bound (hg i)).1 hMp
    have hI' : Integrable ρ (lebesgue N) := hI
    have hLp : MemLp ρ (ENNReal.ofReal t) (lebesgue N) := by
      apply (integrable_norm_rpow_iff hI'.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal ht0.le]
      apply hI'.mono' (hI'.aestronglyMeasurable.norm.aemeasurable.pow_const t).aestronglyMeasurable
      filter_upwards [hb] with x hx
      change ‖‖ρ x‖^t‖≤ρ x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg hx.1]
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ht1.le
    have hpt : p*t=r := by dsimp [t]; rw [hr]; ring
    have he x : (ρ x)^t=|w x|^r := by
      change (|w x|^p)^t=|w x|^r
      rw [←Real.rpow_mul (abs_nonneg _),hpt]
    change Integrable ρ _ ∧ MemLp ρ _ _ ∧ (∀ᵐ x ∂lebesgue N, ‖ρ x‖≤1) ∧ (eLpNorm ρ _ _).toReal≤B
    refine ⟨hI',hLp,hb.mono (fun x h => by rw [Real.norm_of_nonneg (show 0≤ρ x from h.1)]; exact h.2),?_⟩
    have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos hp0 hm]
    have hmom := critical_moment_bound hn ha hr (hp.trans hpr) (hqr i) hp (hg i) hM
    change localLq r w ≤ momentBound N α p at hmom
    have hpos x : 0≤ρ x := Real.rpow_nonneg (abs_nonneg _) _
    rw [hLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht0.le]
    simp_rw [Real.norm_of_nonneg (hpos _),he]
    change (ENNReal.ofReal ((localLq r w)^t⁻¹)).toReal ≤ B
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg r w) _)]
    simpa only [B,one_div] using Real.rpow_le_rpow (localLq_nonneg r w) hmom (inv_nonneg.mpr ht0.le)
  exact uniform_field_rows hn ha han hs1 ht1 (by simpa only [one_div] using (Real.holderConjugate_iff.mp hconj).2) hfar f
    (fun i => (H i).1) (fun i => (H i).2.1) (fun i => (H i).2.2.1) (fun i => (H i).2.2.2) x₀ heps
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.GroundFieldCompact
section
open MeasureTheory TfcTf000 SmallSetInteraction PotentialRegularity Filter HardCap
namespace CriticalScale
theorem ground_field_compact {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) (q : ℕ → ℝ) (v : ℕ → Profile N)
    (hqr : ∀ i, r<q i) (hg : ∀ i, IsGroundState ⟨N,α,p,q i⟩ (v i))
    (hR : ∀ i, ∃ R : ℝ, 0<R ∧ ∀ x, R≤‖x‖ → v i x=0)
    (hcap : ∀ i, 1≤essSup (v i) (lebesgue N)) :
    let V := fun i => densityPotential N α (scaledSource α p (q i) (v i))
    ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoLocallyUniformly (V ∘ φ) W atTop := by
  intro V
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hm := sub_pos.mpr han
  have hp0 : 0<p := by linarith
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let s := 2*(N:ℝ)/((N:ℝ)-α)
  have ht1 : 1<t := by dsimp [t]; rw [lt_div_iff₀ hs]; linarith
  have hs1 : 1<s := by dsimp [s]; rw [lt_div_iff₀ hm]; linarith
  have ht0 := zero_lt_one.trans ht1
  have hs0 := zero_lt_one.trans hs1
  have hconj : s.HolderConjugate t := Real.holderConjugate_iff.mpr ⟨hs1,by dsimp [s,t]; field_simp [hn0.ne',hs.ne',hm.ne']; ring⟩
  have hfar : (N:ℝ)<((N:ℝ)-α)*s := by dsimp [s]; rw [mul_comm, div_mul_cancel₀ _ hm.ne']; linarith
  let f := fun i => scaledSource α p (q i) (v i)
  let B := (momentBound N α p)^(1/t)
  have H (i : ℕ) : Integrable (f i) (lebesgue N) ∧ MemLp (f i) (ENNReal.ofReal t) (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, ‖f i x‖≤1) ∧ (eLpNorm (f i) (ENNReal.ofReal t) (lebesgue N)).toReal≤B := by
    let M := essSup (v i) (lebesgue N)
    have hM : 1≤M := hcap i
    obtain ⟨R,hR,htail⟩ := hR i
    let l := M^((q i-2*p)/α)
    let w := fun x => v i (l • x)/M
    let ρ := absPow p w
    have hMp := zero_lt_one.trans_le hM
    have hl : 0<l := Real.rpow_pos_of_pos hMp _
    obtain ⟨hI,hb,_⟩ := density_inputs (a:=⟨N,α,p,q i⟩) (hg i) hR htail hl (peak_ae_bound (hg i)).1 hMp
    have hI' : Integrable ρ (lebesgue N) := hI
    have hLp : MemLp ρ (ENNReal.ofReal t) (lebesgue N) := by
      apply (integrable_norm_rpow_iff hI'.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal ht0.le]
      apply hI'.mono' (hI'.aestronglyMeasurable.norm.aemeasurable.pow_const t).aestronglyMeasurable
      filter_upwards [hb] with x hx
      change ‖‖ρ x‖^t‖≤ρ x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg hx.1]
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ht1.le
    have hpt : p*t=r := by dsimp [t]; rw [hr]; ring
    have he x : (ρ x)^t=|w x|^r := by
      change (|w x|^p)^t=|w x|^r
      rw [←Real.rpow_mul (abs_nonneg _),hpt]
    change Integrable ρ _ ∧ MemLp ρ _ _ ∧ (∀ᵐ x ∂lebesgue N, ‖ρ x‖≤1) ∧ (eLpNorm ρ _ _).toReal≤B
    refine ⟨hI',hLp,hb.mono (fun x h => by rw [Real.norm_of_nonneg (show 0≤ρ x from h.1)]; exact h.2),?_⟩
    have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos hp0 hm]
    have hmom := critical_moment_bound hn ha hr (hp.trans hpr) (hqr i) hp (hg i) hM
    change localLq r w ≤ momentBound N α p at hmom
    have hpos x : 0≤ρ x := Real.rpow_nonneg (abs_nonneg _) _
    rw [hLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht0.le]
    simp_rw [Real.norm_of_nonneg (hpos _),he]
    change (ENNReal.ofReal ((localLq r w)^t⁻¹)).toReal ≤ B
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg r w) _)]
    simpa only [B,one_div] using Real.rpow_le_rpow (localLq_nonneg r w) hmom (inv_nonneg.mpr ht0.le)

  apply field_subsequence V
  · intro x₀
    apply Metric.equicontinuousAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,h⟩ := ground_field_rows hn ha han hp hr q v hqr hg hR hcap x₀ he
    exact ⟨δ,hδ,fun x hx i => (dist_comm (V i x₀) (V i x)).trans_lt (h x hx i)⟩
  · intro x
    let K := (∫ y, (clippedKernel N α 1 y)^s ∂lebesgue N)^(1/s)
    have hK : 0≤K := Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (clippedKernel_nonneg ha han zero_lt_one y) _) _
    refine ⟨K*B+kernelMassOne N α,?_⟩
    intro i
    have hnni (y : Space N) : 0≤f i y := Real.rpow_nonneg (abs_nonneg _) _
    have hV : 0≤V i x := integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg ha han _) (hnni y)
    rw [abs_of_nonneg hV]
    have hlocal : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x 2 → ‖f i y‖≤1 := (H i).2.2.1.mono fun y h _ => h
    have hd := (densityPotential_clipped_error hn ha han (H i).1 (by norm_num : (0:ℝ)<2) zero_le_one
      hlocal (δ:=1) zero_lt_one (by norm_num) (x:=x) (by simp)).2
    simp only [Real.norm_eq_abs,Real.one_rpow,one_mul] at hd
    have hc := clipped_holder hn ha han zero_lt_one hs0 hfar hconj (H i).2.1 (ae_of_all _ hnni) x
    have hL := (H i).2.2.2
    rw [(H i).2.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht0.le] at hL
    simp_rw [Real.norm_of_nonneg (hnni _)] at hL
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hnni y) _) _)] at hL
    change clippedPotential N α 1 (f i) x ≤ K*(∫ y, (f i y)^t ∂lebesgue N)^(1/t) at hc
    rw [one_div] at hc
    have hu := hc.trans (mul_le_mul_of_nonneg_left hL hK)
    change |V i x-clippedPotential N α 1 (f i) x| ≤ kernelMassOne N α at hd
    linarith [(abs_le.mp hd).2]
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.RadiusDivergence
section
open TfcTf000 MeasureTheory SmallSetInteraction Filter
open scoped Topology
namespace CriticalScale
theorem radius_diverges_of_edge {N : ℕ} (hn : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N)
    {ρ : ℕ → Profile N} (hi : ∀ j, Integrable (ρ j) (lebesgue N))
    (hb : ∀ j, ∀ᵐ y ∂lebesgue N, 0≤ρ j y ∧ ρ j y≤1)
    (hp : ∀ j, ∃ x, 1/2 ≤ densityPotential N α (ρ j) x)
    {R : ℕ → ℝ} (hs : ∀ j, ∀ᵐ y ∂lebesgue N, R j≤‖y‖ → ρ j y=0)
    {x : ℕ → Space N} (hx : ∀ j, ‖x j‖=R j)
    (hedge : Tendsto (fun j => densityPotential N α (ρ j) (x j)) atTop (𝓝 0)) :
    Tendsto R atTop atTop := by
  obtain ⟨c,hc,H⟩ := peak_mass_floor hn ha han
  apply tendsto_atTop.2
  intro A
  let K := max 1 A
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  let b := rieszConstant N α*(2*K)^(α-(N:ℝ))
  have hpos : 0<b := mul_pos (rieszConstant_pos ha han) (Real.rpow_pos_of_pos (mul_pos two_pos hK) _)
  filter_upwards [hedge.eventually_lt_const (mul_pos hpos hc)] with j hj
  by_contra! hsmall
  have hle : R j≤K := hsmall.le.trans (le_max_right _ _)
  have he := supported_row_lower hn ha han hK (hi j) (hb j)
    ((hs j).mono fun y hy hKy => hy (hle.trans hKy.le)) (x:=x j) ((hx j).le.trans hle)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (H _ (hi j) (hb j) (hp j)) hpos.le).trans he)) hj
end CriticalScale
end

-- Conjectures.Tfc.Tf022Part01.FrozenRadius
section
open TfcTf000 MeasureTheory Filter Set HardCap
open scoped Topology
namespace CriticalScale
set_option maxHeartbeats 800000 in
theorem frozen_radius {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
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
      Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) ∧ Tendsto (fun j => R j/l j) atTop atTop := by
  intro M l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn0).mpr haN
  let a := fun j => (⟨N,α,p,q j⟩ : Parameters)
  have hg' j : IsGroundState (a j) (u j) := from_frozen_one hn ha han (by linarith) (hqr j) (hg j)
  choose z v R ht hr hc hR hpos htail hgs hM' hbd using fun j => centered_ball_edge (hg' j) hp
  obtain ⟨hMt,hlt,hμ⟩ := frozen_three_limits hn ha han hp hq hqr hg
  refine ⟨z,v,R,fun j => ⟨ht j,hr j,hc j,hR j,hpos j,htail j⟩,hMt,hlt,hμ,?_⟩
  have hM j : 0<M j := (peak_ae_bound (hg' j)).2
  have hl j : 0<l j := Real.rpow_pos_of_pos (hM j) _
  let w := fun j (x : Space N) => v j (l j • x)/M j
  let ρ := fun j => absPow p (w j)
  have hcap j : ∀ᵐ x ∂lebesgue N, v j x≤M j := by
    rw [show M j=essSup (v j) (lebesgue N) from (hM' j).symm]
    exact (peak_ae_bound (hgs j)).1
  have hdata j := density_inputs (a:=a j) (hgs j) (hR j) (htail j) (hl j) (hcap j) (hM j)
  have hpeak j : ∃ x, 1/2≤potential (a j) (w j) x := by
    have H := peak_field_floor (a:=a j) (hgs j)
    dsimp only at H
    rw [hM' j] at H; exact H
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  choose y hy using fun j => exists_norm_eq (Space N) (hR j).le
  let x := fun j => (l j)⁻¹ • y j
  have hx j : ‖x j‖=R j/l j := by
    simp only [x,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hl j)).le,hy,div_eq_mul_inv,mul_comm]
  apply radius_diverges_of_edge hn ha haN (ρ:=ρ) (fun j => (hdata j).1) (fun j => (hdata j).2.1)
    hpeak (fun j => ae_of_all _ (hdata j).2.2) hx
  have hpr : p<2*N*p/((N:ℝ)+α) := by
    rw [lt_div_iff₀ (add_pos hn0 ha)]
    nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr haN)]
  apply (edge_field_tends_zero hp hpr hq hMt).congr'
  refine Eventually.of_forall fun j => ?_
  change _=potential (a j) (w j) (x j)
  rw [show potential (a j) (w j) (x j)=(M j)^(p-q j)*potential (a j) (v j) (l j • x j) from
    peak_scale_field (a j) (v j) (hM j) ha (x j)]
  have hxy : l j • x j=y j := by dsimp only [x]; rw [smul_smul,mul_inv_cancel₀ (hl j).ne',one_smul]
  rw [hxy,hbd j (y j) (hy j)]
end CriticalScale
end

end TF153Prior
