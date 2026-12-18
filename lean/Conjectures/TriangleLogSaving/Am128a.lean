import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaTranslatedPartialFractions
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis

namespace SincPrime128a
open Filter
open scoped Topology

noncomputable def shift (a b : ℕ) : ℝ := Real.log ((a:ℝ)/(b:ℝ))

theorem log_step (a : ℕ) (ha : 0 < a) :
    1/((a:ℝ)+1) ≤ Real.log ((a:ℝ)+1)-Real.log (a:ℝ) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < (a:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at h
  have he : (a:ℝ)/((a:ℝ)+1)-1 = -(1/((a:ℝ)+1)) := by field_simp; ring
  rw [he] at h
  linarith

theorem log_sep {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (hne : k ≠ a) :
    1/((a:ℝ)+1) ≤ |Real.log (k:ℝ)-Real.log (a:ℝ)| := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have h1 : (k:ℝ)+1 ≤ a := by exact_mod_cast (show k+1 ≤ a by omega)
    have h := Real.log_le_log (show 0 < (k:ℝ)+1 by positivity) h1
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hk' (by linarith)))]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith : (k:ℝ)+1 ≤ (a:ℝ)+1)).trans
      ((log_step k hk).trans (by linarith))
  · have h1 : (a:ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
    have h := Real.log_le_log (show 0 < (a:ℝ)+1 by positivity) h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha' (by linarith)))]
    exact (log_step a ha).trans (by linarith)

theorem shift_pos {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    1/((a:ℝ)+1) ≤ shift a b := by
  have ha : 0 < a := hb.trans hba
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h' : (b:ℝ) ≤ a := by exact_mod_cast hba.le
  have h := log_sep ha hb hba.ne
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hb' h'))] at h
  unfold shift
  rw [Real.log_div ha'.ne' hb'.ne']
  linarith

theorem dilation_sep {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hne : n*b ≠ a) :
    1/((a:ℝ)+1) ≤ |Real.log (n:ℝ)-shift a b| := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := log_sep ha (Nat.mul_pos hn hb) hne
  rw [Nat.cast_mul,Real.log_mul hn'.ne' hb'.ne'] at h
  unfold shift
  rw [Real.log_div ha'.ne' hb'.ne',show
    Real.log (n:ℝ)-(Real.log (a:ℝ)-Real.log (b:ℝ)) =
      Real.log (n:ℝ)+Real.log (b:ℝ)-Real.log (a:ℝ) by ring]
  exact h

theorem reduced_nonintegral {a b n : ℕ} (hb : 1 < b) (hcop : Nat.Coprime a b) :
    n*b ≠ a := by
  intro he
  have hd : b ∣ a := ⟨n,he.symm.trans (Nat.mul_comm _ _)⟩
  exact (ne_of_gt hb) (Nat.dvd_one.mp (hcop.symm.dvd_of_dvd_mul_right (show b ∣ 1*a by simpa)))

theorem polylog_to_zero {A : ℝ} (_hA : 0 < A) :
    Tendsto (fun T : ℝ => ((Real.log T)^A+1)/T) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (r:=A) (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have h' := tendsto_inv_atTop_zero (𝕜:=ℝ)
  convert h.add h' using 1
  · funext T
    simp only [Real.rpow_one,add_div,one_div]
  · simp

theorem uniform_isolation {A : ℝ} (hA : 0 < A) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T → ∀ a : ℕ, (a:ℝ) ≤ (Real.log T)^A →
      2/T < 1/((a:ℝ)+1) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (polylog_to_zero hA) (1/2) (by norm_num))
  refine ⟨max U 3,le_max_right _ _,?_⟩
  intro T hT a ha
  have hT0 : 0 < T := by linarith [(le_max_right U 3).trans hT]
  have h1 := hU T ((le_max_left U 3).trans hT)
  rw [Real.dist_eq,sub_zero] at h1
  have h2 := (div_lt_iff₀ hT0).mp ((le_abs_self _).trans_lt h1)
  apply (div_lt_div_iff₀ hT0 (by positivity : 0 < (a:ℝ)+1)).mpr
  linarith

end SincPrime128a

namespace SincPrime128a
open MeasureTheory Set
open scoped Interval
noncomputable section

def positiveCube (a x : ℝ) : ℝ := max 0 (x-a)^3

def spline (x : ℝ) : ℝ :=
  (positiveCube (-2) x - 4*positiveCube (-1) x +
    6*positiveCube 0 x - 4*positiveCube 1 x + positiveCube 2 x)/6

theorem spline_continuous : Continuous spline := by unfold spline positiveCube; fun_prop

theorem spline_abs (x : ℝ) : spline x =
    if |x| ≤ 1 then 2/3-|x|^2+|x|^3/2
    else if |x| ≤ 2 then (2-|x|)^3/6 else 0 := by
  by_cases h0 : 0 ≤ x
  · rw [abs_of_nonneg h0]
    by_cases h1 : x ≤ 1
    · rw [ite_eq_left h1]
      unfold spline positiveCube
      rw [max_eq_right (by linarith : 0 ≤ x-(-2)),max_eq_right (by linarith : 0 ≤ x-(-1)),
        max_eq_right (by linarith : 0 ≤ x-0),max_eq_left (by linarith : x-1 ≤ 0),
        max_eq_left (by linarith : x-2 ≤ 0)]
      ring
    · rw [ite_eq_right h1]
      by_cases h2 : x ≤ 2
      · rw [ite_eq_left h2]
        unfold spline positiveCube
        rw [max_eq_right (by linarith : 0 ≤ x-(-2)),max_eq_right (by linarith : 0 ≤ x-(-1)),
          max_eq_right (by linarith : 0 ≤ x-0),max_eq_right (by linarith : 0 ≤ x-1),
          max_eq_left (by linarith : x-2 ≤ 0)]
        ring
      · rw [ite_eq_right h2]
        unfold spline positiveCube
        rw [max_eq_right (by linarith : 0 ≤ x-(-2)),max_eq_right (by linarith : 0 ≤ x-(-1)),
          max_eq_right (by linarith : 0 ≤ x-0),max_eq_right (by linarith : 0 ≤ x-1),
          max_eq_right (by linarith : 0 ≤ x-2)]
        ring
  · rw [abs_of_nonpos (le_of_not_ge h0)]
    by_cases h1 : -x ≤ 1
    · rw [ite_eq_left h1]
      unfold spline positiveCube
      rw [max_eq_right (by linarith : 0 ≤ x-(-2)),max_eq_right (by linarith : 0 ≤ x-(-1)),
        max_eq_left (by linarith : x-0 ≤ 0),max_eq_left (by linarith : x-1 ≤ 0),
        max_eq_left (by linarith : x-2 ≤ 0)]
      ring
    · rw [ite_eq_right h1]
      by_cases h2 : -x ≤ 2
      · rw [ite_eq_left h2]
        unfold spline positiveCube
        rw [max_eq_right (by linarith : 0 ≤ x-(-2)),max_eq_left (by linarith : x-(-1) ≤ 0),
          max_eq_left (by linarith : x-0 ≤ 0),max_eq_left (by linarith : x-1 ≤ 0),
          max_eq_left (by linarith : x-2 ≤ 0)]
        ring
      · rw [ite_eq_right h2]
        unfold spline positiveCube
        rw [max_eq_left (by linarith : x-(-2) ≤ 0),max_eq_left (by linarith : x-(-1) ≤ 0),
          max_eq_left (by linarith : x-0 ≤ 0),max_eq_left (by linarith : x-1 ≤ 0),
          max_eq_left (by linarith : x-2 ≤ 0)]
        norm_num

theorem spline_even (x : ℝ) : spline (-x) = spline x := by
  rw [spline_abs,spline_abs x,abs_neg]

theorem spline_zero {x : ℝ} (h : 2 ≤ |x|) : spline x = 0 := by
  rw [spline_abs,ite_eq_right (by linarith : ¬ |x| ≤ 1)]
  rcases eq_or_lt_of_le h with he|hl
  · simp [←he]
  · exact ite_eq_right (fun hv => not_lt_of_ge hv hl)

theorem spline_bounds (x : ℝ) : 0 ≤ spline x ∧ spline x ≤ 2/3 := by
  rw [spline_abs]
  let y := |x|
  have hy : 0 ≤ y := abs_nonneg _
  by_cases h1 : y ≤ 1
  · rw [ite_eq_left h1]
    change 0 ≤ 2/3-y^2+y^3/2 ∧ 2/3-y^2+y^3/2 ≤ 2/3
    have hp : 0 ≤ 1+y-y^2 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr h1)]
    have hn := mul_nonneg hp (sub_nonneg.mpr h1)
    have hs := mul_nonneg (sq_nonneg y) (show 0 ≤ 1-y/2 by linarith)
    constructor <;> nlinarith
  · rw [ite_eq_right h1]
    by_cases h2 : y ≤ 2
    · rw [ite_eq_left h2]
      have h := pow_le_pow_left₀ (show 0 ≤ 2-y by linarith) (show 2-y ≤ 1 by linarith) 3
      change 0 ≤ (2-y)^3/6 ∧ (2-y)^3/6 ≤ 2/3
      constructor
      · exact div_nonneg (pow_nonneg (by linarith) _) (by norm_num)
      · norm_num at h; linarith
    · rw [ite_eq_right h2]
      norm_num

theorem spline_zero_value : spline 0 = 2/3 := by rw [spline_abs]; norm_num

def cubicPrimitive (z a : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z*(x:ℂ)) * (((x:ℂ)-a)^3/z - 3*((x:ℂ)-a)^2/z^2 +
    6*((x:ℂ)-a)/z^3 - 6/z^4)

set_option maxHeartbeats 1200000 in
theorem cubicPrimitive_deriv {z : ℂ} (hz : z ≠ 0) (a : ℂ) (x : ℝ) :
    HasDerivAt (cubicPrimitive z a)
      (Complex.exp (z*(x:ℂ))*((x:ℂ)-a)^3) x := by
  have hX : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hD : HasDerivAt (fun y : ℝ => (y:ℂ)-a) 1 x := hX.sub_const a
  have hE : HasDerivAt (fun y : ℝ => Complex.exp (z*(y:ℂ)))
      (Complex.exp (z*(x:ℂ))*z) x := by
    have hh := (hX.const_mul z).cexp
    simpa only [mul_one,one_mul] using hh
  have h3 := (hD.pow 3).div_const z
  have h2 := ((hD.pow 2).const_mul (3:ℂ)).div_const (z^2)
  have h1 := (hD.const_mul (6:ℂ)).div_const (z^3)
  have h := hE.mul (((h3.sub h2).add h1).sub_const (6/z^4))
  unfold cubicPrimitive
  convert h using 1
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Nat.reduceSub,pow_one,
    Nat.cast_ofNat,mul_one]
  field_simp
  ring

theorem int_cubic {z : ℂ} (hz : z ≠ 0) (a : ℝ) (ha : -2 ≤ a) (ha2 : a ≤ 2) :
    (∫ x in (-2:ℝ)..2, (positiveCube a x : ℂ)*Complex.exp (z*(x:ℂ))) =
      cubicPrimitive z a 2 - cubicPrimitive z a a := by
  let f := fun x : ℝ => (positiveCube a x : ℂ)*Complex.exp (z*(x:ℂ))
  have hf : Continuous f := by unfold f positiveCube; fun_prop
  have hA : (∫ x in (-2:ℝ)..a, f x) = 0 := by
    rw [←intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    unfold f positiveCube
    rw [max_eq_left (sub_nonpos.mpr hx.2)]
    norm_num
  have hB : (∫ x in a..(2:ℝ), f x) =
      ∫ x in a..(2:ℝ), Complex.exp (z*(x:ℂ))*((x:ℂ)-(a:ℂ))^3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha2] at hx
    unfold f positiveCube
    rw [max_eq_right (sub_nonneg.mpr hx.1)]
    push_cast
    ring
  change (∫ x in (-2:ℝ)..2, f x) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-2) a)
    (hf.intervalIntegrable a 2),hA,zero_add,hB]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => cubicPrimitive_deriv hz a x)
    ((show Continuous (fun x : ℝ => Complex.exp (z*(x:ℂ))*((x:ℂ)-(a:ℂ))^3) by
      fun_prop).intervalIntegrable _ _)

theorem cubicPrimitive_diag (z : ℂ) (a : ℝ) :
    cubicPrimitive z a a = Complex.exp (z*(a:ℂ))*(-6/z^4) := by
  unfold cubicPrimitive
  simp [neg_div,mul_neg]

theorem spline_exp {z : ℂ} (hz : z ≠ 0) :
    (∫ x in (-2:ℝ)..2, (spline x:ℂ)*Complex.exp (z*(x:ℂ))) =
      ((Complex.exp (z/2)-Complex.exp (-z/2))/z)^4 := by
  let E := fun x : ℝ => Complex.exp (z*(x:ℂ))
  let f := fun a x : ℝ => (positiveCube a x:ℂ)*E x
  have hF (a : ℝ) : Continuous (f a) := by unfold f E positiveCube; fun_prop
  have he (x : ℝ) : (spline x:ℂ)*Complex.exp (z*(x:ℂ)) =
      (1/6:ℂ)*(f (-2) x - 4*f (-1) x + 6*f 0 x - 4*f 1 x + f 2 x) := by
    unfold spline f E
    push_cast
    ring
  have hfI (a : ℝ) : IntervalIntegrable (f a) volume (-2) 2 :=
    (hF a).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (((hfI (-2)).sub ((hfI (-1)).const_mul 4)).add ((hfI 0).const_mul 6) |>.sub ((hfI 1).const_mul 4))
    (hfI 2)]
  rw [intervalIntegral.integral_sub
    (((hfI (-2)).sub ((hfI (-1)).const_mul 4)).add ((hfI 0).const_mul 6)) ((hfI 1).const_mul 4),
    intervalIntegral.integral_add ((hfI (-2)).sub ((hfI (-1)).const_mul 4)) ((hfI 0).const_mul 6),
    intervalIntegral.integral_sub (hfI (-2)) ((hfI (-1)).const_mul 4)]
  simp_rw [intervalIntegral.integral_const_mul]
  have hterm (a : ℝ) (h1 : -2 ≤ a) (h2 : a ≤ 2) :
      (∫ x in (-2:ℝ)..2, f a x) = cubicPrimitive z a 2 - cubicPrimitive z a a :=
    int_cubic hz a h1 h2
  rw [hterm (-2) (by norm_num) (by norm_num), hterm (-1) (by norm_num) (by norm_num),
    hterm 0 (by norm_num) (by norm_num), hterm 1 (by norm_num) (by norm_num),
    hterm 2 (by norm_num) (by norm_num)]
  simp only [cubicPrimitive_diag]
  unfold cubicPrimitive
  let u := Complex.exp (z/2)
  let v := Complex.exp (-(z/2))
  have hpow1 : Complex.exp z = u^2 := by unfold u; rw [←Complex.exp_nat_mul]; congr 1; ring
  have hpow2 : Complex.exp (2*z) = u^4 := by unfold u; rw [←Complex.exp_nat_mul]; congr 1; ring
  have hpow3 : Complex.exp (-z) = v^2 := by unfold v; rw [←Complex.exp_nat_mul]; congr 1; ring
  have hpow4 : Complex.exp (-(2*z)) = v^4 := by unfold v; rw [←Complex.exp_nat_mul]; congr 1; ring
  have hpair : u*v=1 := by
    unfold u v
    rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  change _ = ((u-Complex.exp (-z/2))/z)^4
  simp only [Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_zero,Complex.ofReal_one,mul_zero,
    Complex.exp_zero,mul_one,mul_neg,mul_comm z (2:ℂ),hpow1,hpow2,hpow3,hpow4,
    neg_div,show Complex.exp (-(z/2)) = v by rfl]
  field_simp
  linear_combination (24*u^2+24*v^2-36*(u*v+1))*hpair

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section

def scaledSpline (T u : ℝ) : ℝ := T*spline (T*u)

def window (T L u : ℝ) : ℝ := (scaledSpline T (u-L)+scaledSpline T (u+L))/2

def lap (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u:ℂ)*Complex.exp (z*(u:ℂ))

def amp (T : ℝ) (z : ℂ) : ℂ :=
  ((Complex.exp (z/(2*(T:ℂ)))-Complex.exp (-z/(2*(T:ℂ))))/(z/(T:ℂ)))^4

theorem scaledSpline_continuous (T : ℝ) : Continuous (scaledSpline T) := by
  unfold scaledSpline
  exact continuous_const.mul (spline_continuous.comp (continuous_const.mul continuous_id))

theorem window_cont (T L : ℝ) : Continuous (window T L) :=
  (((scaledSpline_continuous T).comp (continuous_id.sub continuous_const)).add
    ((scaledSpline_continuous T).comp (continuous_id.add continuous_const))).div_const 2

theorem scaledSpline_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : 0 ≤ scaledSpline T u :=
  mul_nonneg hT (spline_bounds _).1

theorem window_nonneg {T : ℝ} (hT : 0 ≤ T) (L u : ℝ) : 0 ≤ window T L u :=
  div_nonneg (add_nonneg (scaledSpline_nonneg hT _) (scaledSpline_nonneg hT _)) (by norm_num)

theorem scaledSpline_zero {T u : ℝ} (hT : 0 < T) (h : 2/T ≤ |u|) :
    scaledSpline T u = 0 := by
  unfold scaledSpline
  rw [spline_zero,mul_zero]
  rw [abs_mul,abs_of_pos hT]
  exact (div_le_iff₀ hT).mp h |>.trans_eq (by ring)

theorem window_even (T L u : ℝ) : window T L (-u) = window T L u := by
  have hS (x : ℝ) : scaledSpline T (-x) = scaledSpline T x := by
    unfold scaledSpline
    rw [mul_neg,spline_even]
  unfold window
  rw [show -u-L = -(u+L) by ring,show -u+L = -(u-L) by ring,hS,hS,add_comm]

theorem window_zero {T L u : ℝ} (hT : 0 < T) (hu : |L|+2/T ≤ |u|) :
    window T L u = 0 := by
  unfold window
  have hl := (abs_sub_abs_le_abs_sub u L)
  have hr := (abs_sub_abs_le_abs_sub u (-L))
  rw [abs_neg,sub_neg_eq_add] at hr
  rw [scaledSpline_zero hT (by linarith : 2/T ≤ |u-L|),
      scaledSpline_zero hT (by linarith : 2/T ≤ |u+L|),zero_add,zero_div]

theorem window_zero_at_zero {T L : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) :
    window T L 0 = 0 := by
  have hp : 0 ≤ L := (div_nonneg (by norm_num) hT.le).trans hL
  unfold window
  rw [zero_sub,zero_add,scaledSpline_zero hT (by rwa [abs_neg,abs_of_nonneg hp]),
    scaledSpline_zero hT (by rwa [abs_of_nonneg hp]),zero_add,zero_div]

theorem scaledSpline_lap_integrable {T : ℝ} (hT : 0 < T) (z : ℂ) :
    Integrable (fun u => ((scaledSpline T u:ℝ):ℂ)*Complex.exp (z*(u:ℂ))) := by
  have hCont : Continuous (fun u => ((scaledSpline T u:ℝ):ℂ)*Complex.exp (z*(u:ℂ))) :=
    (Complex.continuous_ofReal.comp (scaledSpline_continuous T)).mul (by fun_prop)
  apply hCont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-(2/T)) (2/T)) isCompact_Icc
  intro u hu
  by_contra h
  have h' : 2/T ≤ |u| := by
    rw [mem_Icc,not_and_or] at h
    rcases h with h|h
    · exact (show 2/T ≤ -u by linarith).trans (neg_le_abs _)
    · exact (show 2/T ≤ u by linarith).trans (le_abs_self _)
  exact hu (by change ((scaledSpline T u:ℂ)*Complex.exp (z*(u:ℂ))) = 0; rw [scaledSpline_zero hT h',Complex.ofReal_zero,zero_mul])

theorem window_lap_integrable {T : ℝ} (hT : 0 < T) (L : ℝ) (z : ℂ) :
    Integrable (fun u => (window T L u:ℂ)*Complex.exp (z*(u:ℂ))) := by
  have hCont : Continuous (fun u => (window T L u:ℂ)*Complex.exp (z*(u:ℂ))) :=
    (Complex.continuous_ofReal.comp (window_cont T L)).mul (by fun_prop)
  apply hCont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (K:=Icc (-(|L|+2/T)) (|L|+2/T)) isCompact_Icc
  intro u hu
  by_contra h
  have h' : |L|+2/T ≤ |u| := by
    rw [mem_Icc,not_and_or] at h
    rcases h with h|h
    · exact (show |L|+2/T ≤ -u by linarith).trans (neg_le_abs _)
    · exact (show |L|+2/T ≤ u by linarith).trans (le_abs_self _)
  exact hu (by change ((window T L u:ℂ)*Complex.exp (z*(u:ℂ))) = 0; rw [window_zero hT h',Complex.ofReal_zero,zero_mul])

theorem scaledSpline_lap {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    lap (scaledSpline T) z = amp T z := by
  let F := fun x : ℝ => (spline x:ℂ)*Complex.exp ((z/(T:ℂ))*(x:ℂ))
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have he (u : ℝ) : (scaledSpline T u:ℂ)*Complex.exp (z*(u:ℂ)) = (T:ℂ)*F (T*u) := by
    unfold F scaledSpline
    push_cast
    rw [mul_assoc]
    congr 2
    field_simp
  unfold lap
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left,
      abs_of_nonneg (inv_nonneg.mpr hT.le),Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
      mul_inv_cancel₀ hT.ne',Complex.ofReal_one,one_mul]
  have hS : Function.support F ⊆ Icc (-2:ℝ) 2 := by
    intro x hx
    by_contra hn
    have hn' : 2 ≤ |x| := by
      rw [mem_Icc,not_and_or] at hn
      rcases hn with h|h
      · exact (show 2 ≤ -x by linarith).trans (neg_le_abs _)
      · exact (show 2 ≤ x by linarith).trans (le_abs_self _)
    exact hx (by unfold F; rw [spline_zero hn',Complex.ofReal_zero,zero_mul])
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by by_contra he; exact hx (hS he)),integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2)]
  have h := spline_exp (div_ne_zero hz hT')
  have h1 : z/(T:ℂ)/2 = z/(2*(T:ℂ)) := by ring
  have h2 : -(z/(T:ℂ))/2 = -z/(2*(T:ℂ)) := by ring
  unfold amp
  simpa only [h1,h2] using h

theorem lap_translate (f : ℝ → ℝ) (z : ℂ) (d : ℝ) :
    lap (fun u => f (u-d)) z = Complex.exp (z*(d:ℂ))*lap f z := by
  let F := fun x : ℝ => (f x:ℂ)*Complex.exp (z*(x:ℂ))
  have hF (x : ℝ) :
      (f (x-d):ℂ)*Complex.exp (z*(x:ℂ)) = Complex.exp (z*(d:ℂ))*F (x-d) := by
    unfold F
    rw [mul_left_comm (Complex.exp (z*(d:ℂ))),←Complex.exp_add]
    congr 2
    push_cast
    ring
  unfold lap
  simp_rw [hF]
  rw [integral_const_mul]
  have hInt : (∫ x : ℝ, F (x-d)) = ∫ x : ℝ, F x := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self F (-d)
  exact congrArg (fun v => Complex.exp (z*(d:ℂ))*v) hInt

theorem window_lap {T L : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    lap (window T L) z = Complex.cosh (z*(L:ℂ))*amp T z := by
  have hL (d : ℝ) : Integrable (fun u => (scaledSpline T (u-d):ℂ)*Complex.exp (z*(u:ℂ))) := by
    have hCont : Continuous (fun u : ℝ => (scaledSpline T (u-d):ℂ)*Complex.exp (z*(u:ℂ))) :=
      (Complex.continuous_ofReal.comp ((scaledSpline_continuous T).comp
        (continuous_id.sub continuous_const))).mul (by fun_prop)
    apply hCont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (K:=Icc (-(|d|+2/T)) (|d|+2/T)) isCompact_Icc
    intro u hu
    by_contra h
    have hu' : |d|+2/T ≤ |u| := by
      rw [mem_Icc,not_and_or] at h
      rcases h with h|h
      · exact (show |d|+2/T ≤ -u by linarith).trans (neg_le_abs _)
      · exact (show |d|+2/T ≤ u by linarith).trans (le_abs_self _)
    have hd : 2/T ≤ |u-d| := by linarith [abs_sub_abs_le_abs_sub u d]
    exact hu (by
      change (scaledSpline T (u-d):ℂ)*Complex.exp (z*(u:ℂ)) = 0
      rw [scaledSpline_zero hT hd,Complex.ofReal_zero,zero_mul])
  have hf (u : ℝ) : (window T L u:ℂ)*Complex.exp (z*(u:ℂ)) =
      (1/2:ℂ)*((scaledSpline T (u-L):ℂ)*Complex.exp (z*(u:ℂ))+
        (scaledSpline T (u-(-L)):ℂ)*Complex.exp (z*(u:ℂ))) := by
    unfold window
    push_cast
    rw [sub_neg_eq_add]
    ring
  unfold lap
  simp_rw [hf]
  rw [integral_const_mul,integral_add (hL L) (hL (-L))]
  change (1/2:ℂ)*(lap (fun u => scaledSpline T (u-L)) z+
    lap (fun u => scaledSpline T (u-(-L))) z) = _
  rw [lap_translate,lap_translate,scaledSpline_lap hT hz,Complex.cosh,
    Complex.ofReal_neg,mul_neg]
  ring

def line (t : ℝ) : ℂ := (3/2:ℂ) + (2*Real.pi*t:ℝ)*Complex.I

def linefun (f : ℝ → ℝ) (t : ℝ) : ℂ := lap f (line t)

def lineWeight (f : ℝ → ℝ) (u : ℝ) : ℂ := (f u:ℂ)*Complex.exp ((3/2:ℂ)*(u:ℂ))

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Interval Topology FourierTransform
noncomputable section
theorem linefun_eq (f : ℝ → ℝ) (t : ℝ) :
    linefun f t = (𝓕⁻ (lineWeight f)) t := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  unfold linefun lap lineWeight line
  apply integral_congr_ae
  filter_upwards [] with u
  rw [smul_eq_mul,mul_left_comm (Complex.exp _),←Complex.exp_add]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 450000 in
theorem lineWeight_inv {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (u : ℝ) :
    (∫ t : ℝ, linefun f t*Complex.exp (-(2*Real.pi*t*u:ℝ)*Complex.I)) = lineWeight f u := by
  let g : ℝ → ℂ := 𝓕⁻ (lineWeight f)
  have hg : linefun f = g := funext (linefun_eq f)
  have hgi : Integrable g := hg ▸ hq
  have hfwd : (𝓕 (lineWeight f)) = fun t : ℝ => g (-t) := by
    funext t
    unfold g
    rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  have hgi' : Integrable (𝓕 (lineWeight f)) := by
    rw [hfwd]
    exact hgi.comp_neg
  have h : (𝓕 g) u = lineWeight f u :=
    MeasureTheory.Integrable.fourier_fourierInv_eq
      (V:=ℝ) (E:=ℂ) (f:=lineWeight f) hi hgi' hC.continuousAt
  refine Eq.trans ?_ h
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [hg,smul_eq_mul]
  have he : (-(2*Real.pi*t*u:ℝ):ℂ)*Complex.I =
      ((-2*Real.pi*t*u:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,mul_comm]

end
end SincPrime128a

namespace SincPrime128a
open MeasureTheory Set
noncomputable section

def sLine (t : ℝ) : ℂ := 1/2 + line t

def physicalPole (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0:ℝ), (f u:ℂ)*Complex.exp ((w-1/2)*(u:ℂ))

theorem sLine_cont : Continuous sLine := by
  have h : Continuous (fun t : ℝ => 2*Real.pi*t) := continuous_const.mul continuous_id
  exact continuous_const.add (continuous_const.add
    ((Complex.continuous_ofReal.comp h).mul continuous_const))

theorem sLine_re (t : ℝ) : (sLine t).re = 2 := by norm_num [sLine,line,Complex.mul_re]

theorem sLine_sub_ne (t : ℝ) {w : ℂ} (hw : w.re < 2) : sLine t-w ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [Complex.sub_re,sLine_re,Complex.zero_re] at h'
  linarith

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

theorem line_re (t : ℝ) : (line t).re = 3/2 := by norm_num [line,Complex.mul_re]
theorem line_im (t : ℝ) : (line t).im = 2*Real.pi*t := by norm_num [line,Complex.mul_im]

theorem line_ne (t : ℝ) : line t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [line_re,Complex.zero_re] at h'
  norm_num at h'

theorem line_norm_lower (t : ℝ) : 1+t^2 ≤ ‖line t‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,line_re,line_im]
  have h := Real.pi_gt_three
  have h' : t^2 ≤ (2*Real.pi*t)^2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (show 0 ≤ (2*Real.pi)^2-1 by nlinarith) (sq_nonneg t)]
  linarith

theorem sLine_norm_upper_raw (t : ℝ) : (1+‖(1/2:ℂ)+line t‖)^2 ≤
    (3+2*Real.pi)^2*(1+t^2) := by
  have he : (1/2:ℂ)+line t = 2+(2*Real.pi*t:ℝ)*Complex.I := by unfold line; ring
  have hS : ‖(1/2:ℂ)+line t‖ ≤ 2+2*Real.pi*|t| := by
    rw [he]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),Complex.norm_ofNat]
  refine (pow_le_pow_left₀ (by positivity) ((by linarith only [hS] : 1+‖(1/2:ℂ)+line t‖ ≤ 3+2*Real.pi*|t|)) 2).trans ?_
  have hg : 3+2*Real.pi*|t| ≤ (3+2*Real.pi)*max 1 |t| := by
    have h1 : (3:ℝ) ≤ 3*max 1 |t| := by linarith [le_max_left (1:ℝ) |t|]
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) |t|) (by positivity : 0 ≤ 2*Real.pi)
    linarith
  refine (pow_le_pow_left₀ (by positivity) hg 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total |t| 1 with h|h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h,sq_abs]
    linarith

theorem cosh_line_bound (L t : ℝ) :
    ‖Complex.cosh (line t*(L:ℂ))‖ ≤ Real.exp ((3/2:ℝ)*|L|) := by
  have he : (line t*(L:ℂ)).re = (3/2:ℝ)*L := by
    rw [Complex.mul_re,line_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [Complex.cosh,norm_div,Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans
  simp only [Complex.norm_exp,Complex.neg_re,he]
  have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self L) (by norm_num : 0 ≤ (3/2:ℝ)))
  have h2 := Real.exp_le_exp.mpr (by nlinarith only [neg_le_abs L] : -((3/2:ℝ)*L) ≤ (3/2:ℝ)*|L|)
  linarith

theorem amp_line_bound {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖amp T (line t)‖ ≤ (2*T*Real.exp (3/(4*T)))^4/(1+t^2)^2 := by
  have hT' : (0:ℂ) ≠ (T:ℂ) := (Complex.ofReal_ne_zero.mpr hT.ne').symm
  have he : (line t/(2*(T:ℂ))).re = 3/(4*T) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.div_ofReal_re,line_re]
    ring
  have he' : (-line t/(2*(T:ℂ))).re = -(3/(4*T)) := by
    rw [neg_div,Complex.neg_re,he]
  have ha : ‖Complex.exp (line t/(2*(T:ℂ)))-Complex.exp (-line t/(2*(T:ℂ)))‖ ≤
      2*Real.exp (3/(4*T)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp,Complex.norm_exp,he,he']
    have h := Real.exp_le_exp.mpr (show -(3/(4*T)) ≤ 3/(4*T) from
      neg_le_self (by positivity))
    linarith
  unfold amp
  rw [norm_pow,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  have hz : 0 < ‖line t‖ := norm_pos_iff.mpr (line_ne t)
  calc
    _ ≤ (2*Real.exp (3/(4*T))/(‖line t‖/T))^4 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha (by positivity)) 4
    _ = (2*T*Real.exp (3/(4*T)))^4/(‖line t‖^2)^2 := by
      rw [show (‖line t‖^2)^2 = ‖line t‖^4 by ring]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (line_norm_lower t) 2)

theorem linefun_cont {T : ℝ} (hT : 0 < T) (L : ℝ) :
    Continuous (linefun (window T L)) := by
  have he : linefun (window T L) =
      fun t => Complex.cosh (line t*(L:ℂ))*amp T (line t) :=
    funext fun t => window_lap hT (line_ne t)
  rw [he]
  have hline : Continuous line := by unfold line; fun_prop
  have hcosh : Continuous (fun t => Complex.cosh (line t*(L:ℂ))) := Complex.continuous_cosh.comp
    (hline.mul continuous_const)
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hnum : Continuous (fun t =>
      Complex.exp (line t/(2*(T:ℂ)))-Complex.exp (-line t/(2*(T:ℂ)))) :=
    (Complex.continuous_exp.comp (hline.div_const _)).sub
      (Complex.continuous_exp.comp (hline.neg.div_const _))
  have hden : Continuous (fun t => line t/(T:ℂ)) := hline.div_const _
  exact hcosh.mul ((hnum.div hden (fun t => div_ne_zero (line_ne t) hT')).pow 4)

theorem linefun_bound {T : ℝ} (hT : 0 < T) (L t : ℝ) :
    ‖linefun (window T L) t‖ ≤
      (Real.exp ((3/2:ℝ)*|L|)*(2*T*Real.exp (3/(4*T)))^4)/(1+t^2)^2 := by
  rw [linefun,window_lap hT (line_ne t),norm_mul]
  exact (mul_le_mul (cosh_line_bound L t) (amp_line_bound hT t)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem line_moment_integrable {T : ℝ} (hT : 0 < T) (L : ℝ) :
    Integrable (fun t : ℝ => ‖linefun (window T L) t‖*(1+‖(1/2:ℂ)+line t‖)^2) := by
  let C : ℝ := Real.exp ((3/2:ℝ)*|L|)*(2*T*Real.exp (3/(4*T)))^4
  let D : ℝ := (3+2*Real.pi)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hdom := integrable_inv_one_add_sq.const_mul (C*D)
  apply hdom.mono'
  · have hl : Continuous line := by unfold line; fun_prop
    exact ((linefun_cont hT L).norm.mul
      ((continuous_const.add (continuous_const.add hl).norm).pow 2)).measurable.aestronglyMeasurable
  · filter_upwards [] with t
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (linefun_bound hT L t) (sLine_norm_upper_raw t) (by positivity)
      (by change 0 ≤ C/(1+t^2)^2; positivity)).trans_eq ?_
    change C/(1+t^2)^2*(D*(1+t^2)) = C*D*(1+t^2)⁻¹
    field_simp

theorem linefun_integrable {T : ℝ} (hT : 0 < T) (L : ℝ) :
    Integrable (linefun (window T L)) := by
  apply (line_moment_integrable hT L).mono' (linefun_cont hT L).measurable.aestronglyMeasurable
  filter_upwards [] with t
  have hp : 1 ≤ (1+‖(1/2:ℂ)+line t‖)^2 := by nlinarith [norm_nonneg ((1/2:ℂ)+line t)]
  exact le_mul_of_one_le_right (norm_nonneg _) hp

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section

theorem line_norm_exp (t : ℝ) (w : ℂ) (u : ℝ) :
    ‖Complex.exp ((w-sLine t)*(u:ℂ))‖ = Real.exp ((w.re-2)*u) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.sub_re,sLine_re]

theorem integrable_resolvent {f : ℝ → ℝ} (hq : Integrable (linefun f))
    {w : ℂ} (hw : w.re < 2) :
    Integrable (fun t => linefun f t/(sLine t-w)) := by
  have hc : 0 < 2-w.re := by linarith
  let g : ℝ → ℂ := fun t => (sLine t-w)⁻¹
  have hg : Continuous g :=
    (sLine_cont.sub continuous_const).inv₀ (fun t => sLine_sub_ne t hw)
  have hb : ∀ t : ℝ, ‖g t‖ ≤ (2-w.re)⁻¹ := by
    intro t
    have hr := Complex.abs_re_le_norm (sLine t-w)
    rw [Complex.sub_re,sLine_re,abs_of_pos hc] at hr
    exact (norm_inv _).trans_le (inv_anti₀ hc hr)
  simpa only [g,div_eq_mul_inv] using
    hq.mul_bdd hg.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hb)

set_option maxHeartbeats 1200000 in
theorem resolvent_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f))
    {w : ℂ} (hw : w.re < 2) :
    (∫ t : ℝ, linefun f t/(sLine t-w)) = physicalPole f w := by
  let F := fun t u : ℝ => linefun f t * Complex.exp ((w-sLine t)*(u:ℂ))
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hExp : Integrable (fun u : ℝ => Real.exp ((w.re-2)*u)) ν :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hP : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hq' : AEStronglyMeasurable (fun p : ℝ×ℝ => linefun f p.1) (volume.prod ν) :=
      hq.aestronglyMeasurable.comp_fst
    have he : Measurable (fun p : ℝ×ℝ => Complex.exp ((w-sLine p.1)*(p.2:ℂ))) :=
      (Complex.continuous_exp.comp
        ((continuous_const.sub (sLine_cont.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd))).measurable
    apply (hq.norm.mul_prod hExp).mono' (hq'.mul he.aestronglyMeasurable)
    filter_upwards [] with p
    change ‖linefun f p.1*Complex.exp ((w-sLine p.1)*(p.2:ℂ))‖ ≤ _
    rw [norm_mul,line_norm_exp]
  have hLeft (t : ℝ) : (∫ u, F t u ∂ν) = linefun f t/(sLine t-w) := by
    have hRe : (w-sLine t).re < 0 := by rw [Complex.sub_re,sLine_re]; linarith
    unfold F ν
    rw [integral_const_mul,integral_exp_mul_complex_Ioi hRe 0]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    have hn : w-sLine t ≠ 0 := by rw [←neg_sub]; exact neg_ne_zero.mpr (sLine_sub_ne t hw)
    field_simp [hn,sLine_sub_ne t hw]
    ring
  have hRight (u : ℝ) : (∫ t, F t u) = (f u:ℂ)*Complex.exp ((w-1/2)*(u:ℂ)) := by
    have he (t : ℝ) : F t u =
        Complex.exp ((w-2)*(u:ℂ))*(linefun f t*Complex.exp (-(2*Real.pi*t*u:ℝ)*Complex.I)) := by
      unfold F sLine line
      rw [mul_left_comm (Complex.exp ((w-2)*(u:ℂ))),←Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he]
    rw [integral_const_mul,lineWeight_inv hC hi hq]
    unfold lineWeight
    rw [mul_left_comm (Complex.exp ((w-2)*(u:ℂ))),←Complex.exp_add]
    congr 2
    ring
  simp_rw [←hLeft]
  rw [integral_integral_swap hP]
  unfold physicalPole
  simp_rw [hRight]
  rfl

theorem constant_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) :
    (∫ t : ℝ, linefun f t) = (f 0:ℂ) := by
  simpa only [Complex.ofReal_zero,mul_zero,zero_mul,neg_zero,Complex.exp_zero,mul_one,lineWeight] using
    lineWeight_inv hC hi hq 0

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

theorem window_pos_formula {T L u : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) (hu : 0 ≤ u) :
    window T L u = scaledSpline T (u-L)/2 := by
  unfold window
  rw [scaledSpline_zero hT (show 2/T ≤ |u+L| from (show 2/T ≤ u+L by linarith).trans
    (le_abs_self _)),add_zero]

theorem window_nonzero_pos_band {T L u : ℝ} (hT : 0 < T) (hL : 2/T ≤ L)
    (hu : 0 ≤ u) (hf : window T L u ≠ 0) :
    u ∈ Icc (L-2/T) (L+2/T) := by
  have h : |u-L| < 2/T := by
    apply lt_of_not_ge
    intro hall
    apply hf
    rw [window_pos_formula hT hL hu,scaledSpline_zero hT hall,zero_div]
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  exact ⟨by linarith,by linarith⟩

theorem window_pos_le {T L u : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) (hu : 0 ≤ u) :
    window T L u ≤ T/3 := by
  rw [window_pos_formula hT hL hu,scaledSpline]
  have h := mul_le_mul_of_nonneg_left (spline_bounds (T*(u-L))).2 hT.le
  linarith

theorem physicalPole_bound {T L : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) (w : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hExp : ∀ u ∈ Icc (L-2/T) (L+2/T), Real.exp ((w.re-1/2)*u) ≤ C) :
    ‖physicalPole (window T L) w‖ ≤ (4/3)*C := by
  let I := Icc (L-2/T) (L+2/T)
  let W := fun u : ℝ => (window T L u:ℂ)*Complex.exp ((w-1/2)*(u:ℂ))
  have he : (Ioi (0:ℝ)).indicator W = I.indicator ((Ioi (0:ℝ)).indicator W) := by
    apply (indicator_eq_self.mpr ?_).symm
    intro u hu
    by_cases h : u ∈ Ioi (0:ℝ)
    · rw [Function.mem_support,indicator_of_mem h] at hu
      exact window_nonzero_pos_band hT hL (le_of_lt h) (fun e => by
        apply hu
        unfold W
        rw [e,Complex.ofReal_zero,zero_mul])
    · exact False.elim (hu (indicator_of_notMem h _))
  have hvol : volume I = ENNReal.ofReal (4/T) := by
    dsimp [I]
    rw [Real.volume_Icc]
    congr 1
    ring
  unfold physicalPole
  change ‖∫ u in Ioi (0:ℝ), W u‖ ≤ _
  rw [←integral_indicator measurableSet_Ioi,he,integral_indicator measurableSet_Icc]
  calc
    _ ≤ (T/3*C)*(volume : Measure ℝ).real I := by
      refine norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.ofReal_lt_top) ?_
      intro u hu
      by_cases hh : u ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hh]
        unfold W
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (window_nonneg hT.le L u),
          Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
          Complex.sub_re,Complex.div_re]
        norm_num
        exact mul_le_mul (window_pos_le hT hL (le_of_lt hh)) (hExp u hu) (by positivity) (by positivity)
      · rw [indicator_of_notMem hh,norm_zero]
        positivity
    _ = _ := by
      rw [measureReal_def,hvol,ENNReal.toReal_ofReal (by positivity)]
      field_simp

theorem physical_one_bound {T L : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) :
    ‖physicalPole (window T L) 1‖ ≤ (4/3)*Real.exp ((L+2/T)/2) := by
  apply physicalPole_bound hT hL _ _ (by positivity)
  intro u hu
  norm_num
  linarith [hu.2]

theorem physical_negative_bound {T L : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) {w : ℂ}
    (hw : w.re ≤ 1/2) :
    ‖physicalPole (window T L) w‖ ≤ (4/3)*Real.exp ((w.re-1/2)*(L-2/T)) := by
  apply physicalPole_bound hT hL _ _ (by positivity)
  intro u hu
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.1 (by linarith))

theorem physical_half_bound {T L : ℝ} (hT : 0 < T) (hL : 2/T ≤ L) {w : ℂ}
    (hw : w.re = 1/2) :
    ‖physicalPole (window T L) w‖ ≤ 4/3 := by
  simpa [hw] using physical_negative_bound hT hL hw.le

theorem shifted_window_no_primes {T : ℝ} {a b n : ℕ} (hT : 0 < T)
    (hL : 2/T ≤ shift a b) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hne : n*b ≠ a) (hsep : 2/T ≤ 1/((a:ℝ)+1)) :
    window T (shift a b) (Real.log n) = 0 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [window_pos_formula hT hL (Real.log_nonneg hn'),
      scaledSpline_zero hT (hsep.trans (dilation_sep ha hb hn hne)),zero_div]

theorem shifted_window_main {T : ℝ} {a : ℕ} (hT : 0 < T) (ha : 0 < a)
    (hsep : 2/T ≤ shift a 1) :
    window T (shift a 1) (Real.log a) = T/3 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  rw [window_pos_formula hT hsep (Real.log_nonneg ha')]
  simp [shift,scaledSpline,spline_zero_value]
  ring

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def critPt (y : ℝ) : ℂ := 1/2+(y:ℂ)*Complex.I

def oscWeight (T L y : ℝ) : ℝ := (Real.sin (y/(2*T))/(y/(2*T)))^4 * Real.cos (y*L)

theorem critPt_re (y : ℝ) : (critPt y).re = 1/2 := by norm_num [critPt,Complex.mul_re]
theorem critPt_im (y : ℝ) : (critPt y).im = y := by norm_num [critPt,Complex.mul_im]
theorem critPt_inj : Function.Injective critPt := fun _ _ h => by
  simpa only [critPt_im] using congrArg Complex.im h

theorem critPt_eta {w : ℂ} (hw : w.re = 1/2) : critPt w.im = w := by
  apply Complex.ext <;> simp [critPt_re,critPt_im,hw]

theorem oscWeight_even (T L y : ℝ) : oscWeight T L (-y) = oscWeight T L y := by
  unfold oscWeight
  rw [neg_div,Real.sin_neg,neg_div_neg_eq,neg_mul,Real.cos_neg]

theorem lap_critical {T : ℝ} (hT : 0 < T) (L : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lap (window T L) ((y:ℂ)*Complex.I) = (oscWeight T L y:ℂ) := by
  have hT' : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [window_lap hT (mul_ne_zero hy' Complex.I_ne_zero),show
    (y:ℂ)*Complex.I*(L:ℂ) = ((y*L:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.cosh_mul_I,←Complex.ofReal_cos]
  unfold amp oscWeight
  have hs : ((y:ℂ)*Complex.I/(2*(T:ℂ))) = ((y/(2*T):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [neg_div,hs,show Complex.exp (((y/(2*T):ℝ):ℂ)*Complex.I) -
    Complex.exp (-(((y/(2*T):ℝ):ℂ)*Complex.I)) =
      2*Complex.sinh (((y/(2*T):ℝ):ℂ)*Complex.I) by unfold Complex.sinh; ring,
    Complex.sinh_mul_I,←Complex.ofReal_sin]
  push_cast
  field_simp [Complex.I_ne_zero]

theorem physicalPole_re_half {T : ℝ} (hT : 0 < T) (L y : ℝ) :
    2*(physicalPole (window T L) (critPt y)).re =
      (lap (window T L) ((y:ℂ)*Complex.I)).re := by
  let F : ℝ → ℂ := fun x => (window T L x:ℂ)*Complex.exp (((y:ℂ)*Complex.I)*(x:ℂ))
  let V : ℝ → ℝ := Complex.re ∘ F
  have hi : Integrable F := window_lap_integrable hT L _
  have hvi : Integrable V := hi.re
  have hv (x : ℝ) : V x = window T L x * Real.cos (y*x) := by
    unfold V F
    simp only [Function.comp_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [show ((y:ℂ)*Complex.I)*(x:ℂ) = ((y*x:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,zero_mul,sub_zero,mul_zero,add_zero]
  have hEven : ∀ x : ℝ, V (-x) = V x := fun x => by
    rw [hv,hv,window_even,mul_neg,Real.cos_neg]
  have h := integral_comp_neg_Ioi (0:ℝ) V
  simp_rw [hEven,neg_zero] at h
  have hs := intervalIntegral.integral_Iic_add_Ioi hvi.integrableOn hvi.integrableOn (b:=(0:ℝ))
  rw [←h] at hs
  have hR : physicalPole (window T L) (critPt y) = ∫ x in Ioi (0:ℝ), F x := by
    unfold physicalPole F critPt
    simp only [add_sub_cancel_left]
  have hF1 : (physicalPole (window T L) (critPt y)).re = ∫ x in Ioi (0:ℝ), V x := by
    rw [hR]
    exact (integral_re hi.integrableOn).symm
  have hF2 : (lap (window T L) ((y:ℂ)*Complex.I)).re = ∫ x : ℝ, V x := by
    change (∫ x : ℝ, F x).re = _
    exact (integral_re hi).symm
  rw [hF1,hF2,←hs]
  ring

theorem physicalPole_osc {T y : ℝ} (hT : 0 < T) (L : ℝ) (hy : y ≠ 0) :
    2*(physicalPole (window T L) (critPt y)).re = oscWeight T L y := by
  rw [physicalPole_re_half hT L,lap_critical hT L hy,Complex.ofReal_re]

theorem oscWeight_tail {T : ℝ} (hT : 1 ≤ T) (L y : ℝ) (hy : T^2 < |y|) :
    |oscWeight T L y| ≤ 32*(‖critPt y‖^2)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hY : 1 ≤ |y| := (by nlinarith : (1:ℝ) ≤ T^2).trans hy.le
  have hy0 : 0 < |y| := by linarith
  have he : |Real.sin (y/(2*T))/(y/(2*T))| ≤ 2*T/|y| := by
    rw [abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*T)]
    refine (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_eq ?_
    field_simp
  have hn : ‖critPt y‖^2 = 1/4+y^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,critPt_re,critPt_im]
    ring
  have hYY : T^4 ≤ |y|^2 := by
    rw [show T^4 = (T^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg T) hy.le _
  have hn' : 0 < 1/4+y^2 := by positivity
  unfold oscWeight
  rw [abs_mul,abs_pow,hn,←div_eq_mul_inv]
  calc
    _ ≤ (2*T/|y|)^4 * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 4)
      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = 16*T^4/|y|^4 := by ring
    _ ≤ 16/|y|^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hYY (sq_nonneg |y|)]
    _ ≤ 32/(1/4+y^2) := by
      apply (div_le_div_iff₀ (by positivity) hn').mpr
      rw [sq_abs]
      nlinarith [sq_abs y,one_le_pow₀ hY (n:=2)]

end
end SincPrime128a

namespace SincPrime128a
open MeasureTheory Filter Set
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def mangTerm (t : ℝ) (n : ℕ) : ℂ := LSeries.term (fun n => (Λ n:ℂ)) (sLine t) n

def primeTerm (f : ℝ → ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Λ n * f (Real.log n)/(Real.sqrt n):ℝ):ℂ)

theorem mangTerm_norm (t : ℝ) (n : ℕ) : ‖mangTerm t n‖ = ‖mangTerm 0 n‖ := by
  unfold mangTerm
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq,sLine_re,sLine_re]

theorem mangTerm_norm_summable : Summable fun n : ℕ => ‖mangTerm 0 n‖ := by
  apply summable_norm_iff.mpr
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := sLine 0)
    (by rw [sLine_re]; norm_num)
  exact h

theorem mangTerm_cont (n : ℕ) : Continuous (fun t => mangTerm t n) := by
  unfold mangTerm LSeries.term
  by_cases hn : n = 0
  · simpa only [hn,ite_true] using (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
  · simp only [ite_eq_right hn]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp_rw [Complex.cpow_def_of_ne_zero hn']
    have hC : Continuous (fun t : ℝ => Complex.exp (Complex.log (n:ℂ)*sLine t)) :=
      Complex.continuous_exp.comp (continuous_const.mul sLine_cont)
    exact continuous_const.div hC (fun t => Complex.exp_ne_zero _)

theorem mangTerm_factor {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    mangTerm t n = ((Λ n/((n:ℝ)^2):ℝ):ℂ) *
      Complex.exp (-(2*Real.pi*t*Real.log n:ℝ)*Complex.I) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn'' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  unfold mangTerm LSeries.term
  rw [ite_eq_right hn,Complex.cpow_def_of_ne_zero hn'',←Complex.ofReal_natCast,
      ←Complex.ofReal_log hn'.le]
  have he : (Real.log (n:ℝ):ℂ)*sLine t =
      (((2*Real.log (n:ℝ):ℝ):ℂ)) + (2*Real.pi*t*Real.log (n:ℝ):ℝ)*Complex.I := by
    unfold sLine line
    push_cast
    ring
  have h2 : Real.exp (2*Real.log (n:ℝ)) = (n:ℝ)^2 := by
    calc
      _ = Real.exp (Real.log (n:ℝ))^2 := Real.exp_nat_mul _ 2
      _ = _ := by rw [Real.exp_log hn']
  rw [he,Complex.exp_add,←Complex.ofReal_exp,h2,Complex.ofReal_div,neg_mul,Complex.exp_neg]
  field_simp

theorem primeTerm_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (n : ℕ) :
    (∫ t : ℝ, linefun f t*mangTerm t n) = primeTerm f n := by
  by_cases hn : n=0
  · subst n
    simp [mangTerm,LSeries.term,primeTerm]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp_rw [mangTerm_factor hn]
  have he (t : ℝ) : linefun f t *
      (((Λ n/(n:ℝ)^2:ℝ):ℂ)*Complex.exp (-(2*Real.pi*t*Real.log n:ℝ)*Complex.I)) =
      ((Λ n/(n:ℝ)^2:ℝ):ℂ)*(linefun f t*Complex.exp (-(2*Real.pi*t*Real.log n:ℝ)*Complex.I)) := by
    ring
  simp_rw [he]
  rw [integral_const_mul,lineWeight_inv hC hi hq,primeTerm,ite_eq_right hn,lineWeight]
  have he' : Complex.exp ((3/2:ℂ)*((Real.log (n:ℝ):ℝ):ℂ)) =
      ((n:ℝ)*Real.sqrt n:ℝ) := by
    have h : (3/2:ℂ)*((Real.log (n:ℝ):ℝ):ℂ) = ((Real.log (n:ℝ)*(1+1/2):ℝ):ℂ) := by
      push_cast
      ring
    rw [h,←Complex.ofReal_exp,mul_add,mul_one,Real.exp_add,Real.exp_log hn',
        show Real.log (n:ℝ)*(1/2) = Real.log (Real.sqrt n) by rw [Real.log_sqrt hn'.le]; ring,
        Real.exp_log (Real.sqrt_pos.mpr hn')]
  rw [he',←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 1
  rw [show (n:ℝ)^2 = (n:ℝ)*(Real.sqrt n)^2 by rw [Real.sq_sqrt hn'.le]; ring]
  field_simp

theorem primeSide {f : ℝ → ℝ} (hC : Continuous (lineWeight f)) (hi : Integrable (lineWeight f))
    (hq : Integrable (linefun f)) :
    HasSum (primeTerm f) (∫ t : ℝ, linefun f t*(-deriv riemannZeta (sLine t)/riemannZeta (sLine t))) := by
  let U := fun n t => linefun f t*mangTerm t n
  have hU (n : ℕ) : Integrable (U n) := by
    have hi' := hq.norm.mul_const ‖mangTerm 0 n‖
    apply hi'.mono' (hq.aestronglyMeasurable.mul (mangTerm_cont n).measurable.aestronglyMeasurable)
    filter_upwards [] with t
    change ‖linefun f t*mangTerm t n‖ ≤ _
    rw [norm_mul,mangTerm_norm]
  have hS : Summable fun n => ∫ t : ℝ, ‖U n t‖ := by
    have he (n : ℕ) : (∫ t : ℝ, ‖U n t‖) = (∫ t : ℝ, ‖linefun f t‖)*‖mangTerm 0 n‖ := by
      unfold U
      simp_rw [norm_mul,mangTerm_norm]
      rw [integral_mul_const]
    simp_rw [he]
    exact mangTerm_norm_summable.mul_left _
  have h := hasSum_integral_of_summable_integral_norm hU hS
  have hEq (t : ℝ) : (∑' n, U n t) = linefun f t*(-deriv riemannZeta (sLine t)/riemannZeta (sLine t)) := by
    unfold U
    rw [tsum_mul_left]
    congr 1
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by rw [sLine_re]; norm_num)
  simp_rw [hEq,show (fun n => ∫ t : ℝ, U n t) = primeTerm f from
    funext (primeTerm_integral hC hi hq)] at h
  exact h

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.EntireFunctions AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem centeredPole_norm_bound {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1) (t : ℝ) :
    ‖centeredPole w (sLine t)‖ ≤ (1+‖sLine t‖)^2*(‖w‖^2)⁻¹ := by
  have hw' := norm_pos_iff.mpr hw0
  have hh := Complex.abs_re_le_norm (sLine t-w)
  rw [Complex.sub_re,sLine_re,abs_of_nonneg (by linarith : 0 ≤ 2-w.re)] at hh
  have hx : 1 ≤ ‖sLine t-w‖ := (by linarith : 1 ≤ 2-w.re).trans hh
  have hp : 0 < ‖sLine t-w‖ := zero_lt_one.trans_le hx
  have hW : ‖w‖ ≤ (1+‖sLine t‖)*‖sLine t-w‖ := by
    calc
      _ = ‖sLine t-(sLine t-w)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖sLine t‖+‖sLine t-w‖ := norm_sub_le _ _
      _ ≤ _ := by
        have hy := mul_le_mul_of_nonneg_left hx (norm_nonneg (sLine t))
        nlinarith only [hy]
  unfold centeredPole
  rw [norm_div,norm_mul,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 : ‖sLine t‖*‖w‖ ≤ (1+‖sLine t‖)^2*‖sLine t-w‖ := by
    refine (mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans ?_
    refine (le_of_eq (by ring :
      ‖sLine t‖*((1+‖sLine t‖)*‖sLine t-w‖) =
        ‖sLine t‖*(1+‖sLine t‖)*‖sLine t-w‖)).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (sLine t)]) hp.le
  simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_right h1 hw'.le

def centeredTerm (f : ℝ → ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  linefun f t*centeredPole w (sLine t)

theorem centeredTerm_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1) :
    (∫ t : ℝ, centeredTerm f w t) = physicalPole f w := by
  have hr : w.re < 2 := by linarith
  have hF (t : ℝ) : centeredTerm f w t =
      linefun f t/(sLine t-w) + linefun f t*w⁻¹ := by
    rw [centeredTerm,centeredPole_eq hw0 (sub_ne_zero.mp (sLine_sub_ne t hr))]
    ring
  simp_rw [hF]
  rw [integral_add (integrable_resolvent hq hr) (hq.mul_const _),integral_mul_const,
      resolvent_integral hC hi hq hr,constant_integral hC hi hq,hf0,Complex.ofReal_zero,zero_mul,add_zero]

theorem centeredTerm_meas {f : ℝ → ℝ} (hq : Integrable (linefun f))
    {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1) :
    AEStronglyMeasurable (centeredTerm f w) volume := by
  unfold centeredTerm centeredPole
  have hl : Continuous sLine := sLine_cont
  have hd : Continuous (fun t => w*(sLine t-w)) :=
    continuous_const.mul (hl.sub continuous_const)
  have hc := hl.div hd (fun t => mul_ne_zero hw0 (sLine_sub_ne t (by linarith)))
  exact hq.aestronglyMeasurable.mul hc.measurable.aestronglyMeasurable

theorem centeredTerm_bound {f : ℝ → ℝ} {w : ℂ} (hw0 : w ≠ 0) (hw : w.re ≤ 1) (t : ℝ) :
    ‖centeredTerm f w t‖ ≤ (‖linefun f t‖*(1+‖sLine t‖)^2)*(‖w‖^2)⁻¹ := by
  rw [centeredTerm,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (centeredPole_norm_bound hw0 hw t) (norm_nonneg _)

theorem centeredTerm_sums_integral {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    (hm : Integrable (fun t : ℝ => ‖linefun f t‖*(1+‖sLine t‖)^2))
    (w : ℕ → ℂ) (hw0 : ∀ n, w n ≠ 0) (hw : ∀ n, (w n).re ≤ 1)
    (hws : Summable fun n => (‖w n‖^2)⁻¹) :
    HasSum (fun n => physicalPole f (w n))
      (∫ t : ℝ, linefun f t*(∑' n, centeredPole (w n) (sLine t))) ∧
    Integrable (fun t : ℝ => linefun f t*(∑' n, centeredPole (w n) (sLine t))) := by
  let U := fun n => centeredTerm f (w n)
  let J := fun t => ‖linefun f t‖*(1+‖sLine t‖)^2
  let b := fun n => (‖w n‖^2)⁻¹
  have hU (n : ℕ) : Integrable (U n) :=
    (hm.mul_const (b n)).mono' (centeredTerm_meas hq (hw0 n) (hw n))
      (by filter_upwards [] with t; exact centeredTerm_bound (hw0 n) (hw n) t)
  have hbound (n : ℕ) (t : ℝ) : ‖U n t‖ ≤ J t*b n :=
    centeredTerm_bound (hw0 n) (hw n) t
  have hS : Summable fun n => ∫ t : ℝ, ‖U n t‖ := by
    apply (hws.mul_left (∫ t : ℝ, J t)).of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    rw [←integral_mul_const]
    exact integral_mono (hU n).norm (hm.mul_const (b n)) (hbound n)
  have h := hasSum_integral_of_summable_integral_norm hU hS
  have hEq (t : ℝ) : (∑' n, U n t) =
      linefun f t*(∑' n, centeredPole (w n) (sLine t)) := by unfold U centeredTerm; rw [tsum_mul_left]
  have hsN (t : ℝ) : Summable (fun n => ‖U n t‖) :=
    (hws.mul_left (J t)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound n t)
  have hI : Integrable (fun t : ℝ => ∑' n, U n t) := by
    apply (hm.mul_const (∑' n, b n)).mono'
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun k t => ∑ n ∈ Finset.range k, U n t) ?_ ?_
      · intro k
        exact (integrable_finsetSum _ (fun n _ => hU n)).aestronglyMeasurable
      · filter_upwards [] with t
        exact ((hsN t).of_norm).hasSum.tendsto_sum_nat
    · filter_upwards [] with t
      have hs := hws.mul_left (J t)
      change ‖∑' n, U n t‖ ≤ _
      rw [←tsum_mul_left]
      exact (norm_tsum_le_tsum_norm (hsN t)).trans
        (Summable.tsum_le_tsum (fun n => hbound n t) (hsN t) hs)
  refine ⟨?_,?_⟩
  · simp_rw [hEq,show (fun n => ∫ t : ℝ, U n t) = (fun n => physicalPole f (w n)) from
      funext (fun n => centeredTerm_integral hC hi hq hf0 (hw0 n) (hw n))] at h
    exact h
  · simpa only [hEq] using hI

theorem compare_sides (Z : ZetaZeroEnumeration) {f : ℝ → ℝ} (hC : Continuous (lineWeight f))
    (hi : Integrable (lineWeight f)) (hq : Integrable (linefun f)) (hf0 : f 0 = 0)
    (hm : Integrable (fun t : ℝ => ‖linefun f t‖*(1+‖sLine t‖)^2)) :
    Summable (fun n => physicalPole f (Z.zero n)) ∧
      Summable (fun n => physicalPole f (trivialZetaZero n)) ∧
      (∑' n, primeTerm f n) = physicalPole f 1 -
        (∑' n, physicalPole f (Z.zero n)) - ∑' n, physicalPole f (trivialZetaZero n) := by
  have h1 (n : ℕ) := (mem_criticalStripZeros.mp (Z.mem_strip n)).2.2
  have hZ1 : ∀ n, (Z.zero n).re ≤ 1 := fun n => (h1 n).le
  have hT1 : ∀ n, (trivialZetaZero n).re ≤ 1 := by
    intro n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    simp [trivialZetaZero,Complex.mul_re]
    linarith
  obtain ⟨hS,hSi⟩ := centeredTerm_sums_integral hC hi hq hf0 hm Z.zero
    Z.zero_ne_zero hZ1 Z.summable_inv_sq
  obtain ⟨hT,hTi⟩ := centeredTerm_sums_integral hC hi hq hf0 hm trivialZetaZero
    trivialZetaZero_ne_zero hT1 summable_trivialZetaZero_inv_sq
  have hP := (primeSide hC hi hq).tsum_eq
  refine ⟨hS.summable,hT.summable,hP.trans ?_⟩
  have hP1 := (integrable_resolvent (w:=1) hq (by norm_num)).add (hq.mul_const ((1:ℂ)⁻¹))
  have hP2 : Integrable (centeredTerm f 1) := by
    convert hP1 using 1
    funext t
    dsimp [centeredTerm]
    rw [centeredPole_eq one_ne_zero (sub_ne_zero.mp (sLine_sub_ne t (w:=1) (by norm_num)))]
    ring
  have hA (t : ℝ) :
      linefun f t*(-deriv riemannZeta (sLine t)/riemannZeta (sLine t)) =
        linefun f t*(-Complex.log (2*(Real.pi:ℂ))) + centeredTerm f 1 t -
        linefun f t*(∑' n, centeredPole (Z.zero n) (sLine t)) -
        linefun f t*(∑' n, centeredPole (trivialZetaZero n) (sLine t)) := by
    rw [Z.neg_logDeriv_eq_centered (sub_ne_zero.mp (sLine_sub_ne t (w:=1) (by norm_num)))
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re
        (by rw [sLine_re]; norm_num)),centeredTerm]
    ring
  simp_rw [hA]
  let A : ℝ → ℂ := fun t => linefun f t*(-Complex.log (2*(Real.pi:ℂ)))
  let B : ℝ → ℂ := centeredTerm f 1
  let C : ℝ → ℂ := fun t => linefun f t*(∑' n, centeredPole (Z.zero n) (sLine t))
  let D : ℝ → ℂ := fun t => linefun f t*(∑' n, centeredPole (trivialZetaZero n) (sLine t))
  have hAi : Integrable A := hq.mul_const _
  have hBi : Integrable B := hP2
  have hCi : Integrable C := hSi
  have hDi : Integrable D := hTi
  change (∫ t : ℝ, (A+B-C-D) t) = _
  rw [integral_sub' ((hAi.add hBi).sub hCi) hDi,integral_sub' (hAi.add hBi) hCi,
      integral_add' hAi hBi]
  dsimp only [A,B,C,D]
  rw [integral_mul_const,constant_integral hC hi hq,hf0,Complex.ofReal_zero,zero_mul,zero_add,
      centeredTerm_integral hC hi hq hf0 one_ne_zero (by norm_num),←hS.tsum_eq,←hT.tsum_eq]

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem prime_side_vanish {T : ℝ} (hT : 0 < T) {a b : ℕ} (hb : 1 < b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hL : 2/T ≤ shift a b) (hsep : 2/T ≤ 1/((a:ℝ)+1)) :
    ∑' n, primeTerm (window T (shift a b)) n = 0 := by
  have hb0 : 0 < b := by omega
  have ha0 : 0 < a := hb0.trans hba
  have he (n : ℕ) : primeTerm (window T (shift a b)) n = 0 := by
    by_cases hn : n=0
    · simp [primeTerm,hn]
    · rw [primeTerm,ite_eq_right hn,shifted_window_no_primes hT hL ha0 hb0
        (Nat.pos_of_ne_zero hn) (reduced_nonintegral hb hcop) hsep]
      simp
  simp_rw [he,tsum_zero]

theorem prime_side_integer {T : ℝ} (hT : 0 < T) {a : ℕ} (ha : 1 < a)
    (hL : 2/T ≤ shift a 1) (hsep : 2/T ≤ 1/((a:ℝ)+1)) :
    (∑' n, primeTerm (window T (shift a 1)) n) = ((T/3)*Λ a/Real.sqrt a:ℝ) := by
  have ha0 : 0 < a := by omega
  have he (n : ℕ) (hn : n ≠ a) : primeTerm (window T (shift a 1)) n = 0 := by
    by_cases hn0 : n=0
    · simp [primeTerm,hn0]
    · rw [primeTerm,ite_eq_right hn0,shifted_window_no_primes hT hL ha0 (by decide)
        (Nat.pos_of_ne_zero hn0) (by simpa using hn) hsep]
      simp
  rw [tsum_eq_single a he,primeTerm,ite_eq_right ha0.ne',shifted_window_main hT ha0 hL]
  push_cast
  ring

theorem physical_one_ab {T : ℝ} (hT : 3 ≤ T) {a b : ℕ} (hb : 0 < b)
    (hL : 2/T ≤ shift a b) (ha : 0 < a) :
    ‖physicalPole (window T (shift a b)) 1‖ ≤ 4*(a:ℝ) := by
  let L := shift a b
  have hT0 : 0 < T := by linarith
  have hr : 2/T ≤ 1 := (div_le_iff₀ hT0).mpr (by linarith)
  have hL0 : 0 ≤ L := (div_nonneg (by norm_num) hT0.le).trans hL
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine (physical_one_bound hT0 hL).trans ?_
  have he : Real.exp (L+1) ≤ 3*(a:ℝ) := by
    rw [Real.exp_add,show Real.exp L = (a:ℝ)/b from Real.exp_log (by positivity)]
    exact mul_le_mul ((div_le_self ha'.le hb')) Real.exp_one_lt_three.le
      (Real.exp_pos _).le ha'.le |>.trans_eq (by ring)
  have hh := (Real.exp_le_exp.mpr (show (L+2/T)/2 ≤ L+1 by linarith)).trans he
  nlinarith only [hh]

theorem physical_trivial_geometric {T L : ℝ} (hT : 0 < T) (hd : 0 < L-2/T) :
    ‖∑' n, physicalPole (window T L) (trivialZetaZero n)‖ ≤
      (4/3)*(1+1/(2*(L-2/T))) := by
  let d := L-2/T
  let r := Real.exp (-2*d)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by change 0 < d at hd; linarith)
  have hL : 2/T ≤ L := by linarith
  have hTz (n : ℕ) : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
    norm_num [trivialZetaZero,Complex.mul_re]
  have hbd (n : ℕ) : ‖physicalPole (window T L) (trivialZetaZero n)‖ ≤ (4/3)*r^n := by
    have hn (n : ℕ) : (trivialZetaZero n).re ≤ 1/2 := by rw [hTz]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine (physical_negative_bound hT hL (hn n)).trans ?_
    dsimp only [r]
    rw [←Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    change ((trivialZetaZero n).re-1/2)*d ≤ (n:ℝ)*(-2*d)
    rw [hTz]
    nlinarith only [show 0 ≤ d by linarith]
  have hs : Summable (fun n : ℕ => (4/3)*r^n) := (summable_geometric_of_lt_one hr.le hr1).mul_left _
  have hsNorm := hs.of_nonneg_of_le (fun n => norm_nonneg (physicalPole (window T L) (trivialZetaZero n))) hbd
  refine (norm_tsum_le_tsum_norm hsNorm).trans ?_
  refine (Summable.tsum_le_tsum hbd hsNorm hs).trans ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hr1]
  have hd' : 0 < d := hd
  have he : 1+2*d ≤ Real.exp (2*d) := by linarith [Real.add_one_le_exp (2*d)]
  have he' : r ≤ (1+2*d)⁻¹ := by
    unfold r
    rw [show -2*d = -(2*d) by ring,Real.exp_neg]
    exact inv_anti₀ (by positivity) he
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←one_div]
  apply (div_le_iff₀ (sub_pos.mpr hr1)).mpr
  have hf : (1+1/(2*d))*(1-(1+2*d)⁻¹) = 1 := by field_simp; ring
  calc
    1 = (1+1/(2*d))*(1-(1+2*d)⁻¹) := hf.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left he' 1)
      (show 0 ≤ 1+1/(2*d) by positivity)

theorem physical_trivial_ab {T : ℝ} (hT : 3 ≤ T) {a b : ℕ}
    (hb : 0 < b) (hba : b < a) (hsep : 4/T ≤ 1/((a:ℝ)+1)) :
    ‖∑' n, physicalPole (window T (shift a b)) (trivialZetaZero n)‖ ≤ (4/3)*((a:ℝ)+2) := by
  have hT0 : 0 < T := by linarith
  have hL := shift_pos hb hba
  have h2 : 2/T ≤ 1/(2*((a:ℝ)+1)) := by
    have hh := (div_le_div_iff₀ hT0 (by positivity : 0 < (a:ℝ)+1)).mp hsep
    apply (div_le_div_iff₀ hT0 (by positivity)).mpr
    linarith
  have hd : 1/(2*((a:ℝ)+1)) ≤ shift a b-2/T := by
    have h' : 1/((a:ℝ)+1) = 2*(1/(2*((a:ℝ)+1))) := by field_simp
    rw [h'] at hL
    linarith
  have hd' : 0 < shift a b-2/T := (by positivity : 0 < 1/(2*((a:ℝ)+1))).trans_le hd
  refine (physical_trivial_geometric hT0 hd').trans ?_
  have hInv : 1/(2*(shift a b-2/T)) ≤ (a:ℝ)+1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < 2*((a:ℝ)+1))).mp hd
    nlinarith only [hh]
  linarith only [hInv]

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
noncomputable section

def ord (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (critPt y)

theorem ord_pos_iff (y : ℝ) : 0 < ord y ↔ critPt y ∈ CriticalStripZeros := by
  rw [mem_criticalStripZeros,critPt_re]
  simp only [show 0 < (1/2:ℝ) by norm_num,show (1/2:ℝ) < 1 by norm_num,and_true]
  constructor
  · exact fun h => apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  intro h
  have hx : xi ≠ 0 := by
    intro he
    have hv := congrFun he 0
    rw [xi_zero] at hv
    norm_num at hv
  have htop := analyticOrderAt_ne_top_of_differentiable_ne_zero differentiable_xi hx (critPt y)
  have ha : AnalyticAt ℂ xi (critPt y) := analyticOnNhd_xi _ trivial
  have h0 : xi (critPt y) = 0 := by
    have hh : critPt y ∈ CriticalStripZeros := ⟨h,by rw [critPt_re]; norm_num,
      by rw [critPt_re]; norm_num⟩
    rw [criticalStripZeros_eq_xi_zeros] at hh
    exact hh
  have hn := ha.analyticOrderAt_ne_zero.mpr h0
  rw [←Nat.cast_analyticOrderNatAt htop] at hn
  have hN : 0 < analyticOrderNatAt xi (critPt y) := by
    exact Nat.pos_of_ne_zero (fun he => hn (by simp [he]))
  unfold ord
  rw [analyticOrderNatAt_riemannZeta_eq_xi (by rw [critPt_re]; norm_num)
    (by rw [critPt_re]; norm_num)]
  exact hN

theorem root_re {ρ : ℂ} (hRH : RiemannHypothesis) (hρ : ρ ∈ CriticalStripZeros) :
    ρ.re = 1/2 := riemannHypothesisProp_iff_criticalStripZeros.mp
      (riemannHypothesisProp_iff_mathlib.mpr hRH) ρ hρ

theorem finite_complex_window (H : ℝ) :
    {ρ : CriticalStripZeros | |(ρ:ℂ).im| ≤ H}.Finite := by
  have hs : {ρ : ℂ | ρ ∈ CriticalStripZeros ∧ |ρ.im| ≤ H}.Finite :=
    (criticalStripZeros_strip_finite (-H) H).subset (fun ρ h =>
      ⟨h.1,(abs_le.mp h.2).1,(abs_le.mp h.2).2⟩)
  exact (hs.preimage Subtype.val_injective.injOn).subset (fun ρ h => ⟨ρ.property,h⟩)

def complexWindow (H : ℝ) : Finset CriticalStripZeros := (finite_complex_window H).toFinset

def posPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => 0 < (ρ:ℂ).im)

def negPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ:ℂ).im < 0)

def centerPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ:ℂ).im = 0)

noncomputable def imEmbedding (hRH : RiemannHypothesis) : CriticalStripZeros ↪ ℝ :=
  ⟨fun ρ => (ρ:ℂ).im,fun a b h => by
    apply Subtype.ext
    exact Complex.ext ((root_re hRH a.property).trans (root_re hRH b.property).symm) h⟩

def positiveOrdinates (hRH : RiemannHypothesis) (H : ℝ) : Finset ℝ :=
  (posPart H).map (imEmbedding hRH)

theorem positiveOrdinates_spec (hRH : RiemannHypothesis) (H y : ℝ) :
    y ∈ positiveOrdinates hRH H ↔ y ∈ Ioc 0 H ∧ 0 < ord y := by
  unfold positiveOrdinates
  rw [Finset.mem_map]
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    have hp := (Finset.mem_filter.mp hρ).2
    have hw : |(ρ:ℂ).im| ≤ H := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
    change ((ρ:ℂ).im ∈ Ioc 0 H) ∧ 0 < ord (ρ:ℂ).im
    refine ⟨⟨hp,(le_abs_self _).trans hw⟩,(ord_pos_iff _).mpr ?_⟩
    rw [critPt_eta (root_re hRH ρ.property)]
    exact ρ.property
  · rintro ⟨hy,ho⟩
    have hρ := (ord_pos_iff y).mp ho
    let ρ : CriticalStripZeros := ⟨critPt y,hρ⟩
    have hi : (ρ:ℂ).im = y := critPt_im y
    refine ⟨ρ,Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_,?_⟩,hi⟩
    · change |(ρ:ℂ).im| ≤ H
      rw [hi,abs_of_pos hy.1]
      exact hy.2
    · exact hi.symm ▸ hy.1

def conjugateRoot (ρ : CriticalStripZeros) : CriticalStripZeros :=
  ⟨star (ρ:ℂ),star_mem_criticalStripZeros ρ.property⟩

theorem conjugateRoot_involutive : Function.Involutive conjugateRoot := by
  intro ρ
  apply Subtype.ext
  exact star_star (ρ:ℂ)

theorem conjugateRoot_im (ρ : CriticalStripZeros) :
    (conjugateRoot ρ:ℂ).im = -(ρ:ℂ).im := Complex.conj_im _

theorem conjugateRoot_mem_neg {H : ℝ} {ρ : CriticalStripZeros} :
    conjugateRoot ρ ∈ negPart H ↔ ρ ∈ posPart H := by
  unfold posPart negPart complexWindow
  rw [Finset.mem_filter,Finset.mem_filter,(finite_complex_window H).mem_toFinset,
    (finite_complex_window H).mem_toFinset]
  change (|(conjugateRoot ρ:ℂ).im| ≤ H ∧ (conjugateRoot ρ:ℂ).im < 0) ↔
    (|(ρ:ℂ).im| ≤ H ∧ 0 < (ρ:ℂ).im)
  rw [conjugateRoot_im,abs_neg,neg_lt_zero]

def mult (ρ : CriticalStripZeros) : ℕ := analyticOrderNatAt riemannZeta (ρ:ℂ)

theorem conjugateRoot_mult (ρ : CriticalStripZeros) : mult (conjugateRoot ρ) = mult ρ :=
  analyticOrderNatAt_riemannZeta_star ρ.property.2.1 ρ.property.2.2

theorem complexWindow_split (H : ℝ) (F : CriticalStripZeros → ℝ) :
    ∑ ρ ∈ complexWindow H, F ρ =
      (∑ ρ ∈ posPart H, F ρ)+(∑ ρ ∈ negPart H, F ρ)+(∑ ρ ∈ centerPart H, F ρ) := by
  classical
  have hP := Finset.sum_filter_add_sum_filter_not (complexWindow H) (fun ρ : CriticalStripZeros =>
    0 < (ρ:ℂ).im) F
  have hN := Finset.sum_filter_add_sum_filter_not
    ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im))
    (fun ρ => (ρ:ℂ).im < 0) F
  have eN : ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im)).filter
      (fun ρ : CriticalStripZeros => (ρ:ℂ).im < 0) = negPart H := by
    ext ρ
    simp only [negPart,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,_⟩,hn⟩; exact ⟨h,hn⟩
    · rintro ⟨h,hn⟩; exact ⟨⟨h,by linarith⟩,hn⟩
  have eC : ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im)).filter
      (fun ρ : CriticalStripZeros => ¬ (ρ:ℂ).im < 0) = centerPart H := by
    ext ρ
    simp only [centerPart,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,h1⟩,h2⟩; exact ⟨h,by linarith⟩
    · rintro ⟨h,h1⟩; exact ⟨⟨h,by rw [h1]; norm_num⟩,by rw [h1]; norm_num⟩
  rw [eN,eC] at hN
  change (∑ i ∈ posPart H, F i) + _ = _ at hP
  linarith only [hP,hN]

theorem complexWindow_center_bound (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    {L : ℝ} (hL : 2/T ≤ L) (H : ℝ) :
    |∑ ρ ∈ centerPart H, (mult ρ:ℝ)*(physicalPole (window T L) ρ).re| ≤
      (4/3)*(ord 0:ℝ) := by
  have he : ∀ ρ ∈ centerPart H, (ρ:ℂ) = critPt 0 := by
    intro ρ hρ
    have hz := (Finset.mem_filter.mp hρ).2
    rw [←critPt_eta (root_re hRH ρ.property),hz]
  by_cases hc : critPt 0 ∈ CriticalStripZeros
  · let ρ0 : CriticalStripZeros := ⟨critPt 0,hc⟩
    have hsub : centerPart H ⊆ {ρ0} := by
      intro ρ hρ
      exact Finset.mem_singleton.mpr (Subtype.ext (he ρ hρ))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
    rw [Finset.sum_singleton,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    change (ord 0:ℝ)*|(physicalPole (window T L) (critPt 0)).re| ≤ _
    have hh := (Complex.abs_re_le_norm (physicalPole (window T L) (critPt 0))).trans
      (physical_half_bound hT hL (critPt_re 0))
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring)
  · have he' : centerPart H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun ρ hρ => hc (he ρ hρ ▸ ρ.property))
    rw [he',Finset.sum_empty,abs_zero]
    positivity

theorem complexWindow_osc (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 < T)
    (L H : ℝ) :
    ∑ ρ ∈ complexWindow H, (mult ρ:ℝ)*(physicalPole (window T L) ρ).re =
      (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)*oscWeight T L y) +
        (∑ ρ ∈ centerPart H, (mult ρ:ℝ)*(physicalPole (window T L) ρ).re) := by
  let F := fun ρ : CriticalStripZeros => (mult ρ:ℝ)*(physicalPole (window T L) ρ).re
  have hf (ρ : CriticalStripZeros) (hρ : (ρ:ℂ).im ≠ 0) :
      2*F ρ = (ord (ρ:ℂ).im:ℝ)*oscWeight T L (ρ:ℂ).im := by
    have h := physicalPole_osc hT L hρ
    dsimp [F]
    rw [critPt_eta (root_re hRH ρ.property)] at h
    have hm : (ord (ρ:ℂ).im:ℝ) = (mult ρ:ℝ) := by unfold ord mult; rw [critPt_eta (root_re hRH ρ.property)]
    rw [hm,←h]
    ring
  have hN : ∑ ρ ∈ negPart H, F ρ = ∑ ρ ∈ posPart H, F ρ := by
    symm
    refine Finset.sum_bij (fun ρ _ => conjugateRoot ρ)
      (fun ρ hρ => conjugateRoot_mem_neg.mpr hρ)
      (fun a _ b _ h => conjugateRoot_involutive.injective h) ?_ ?_
    · intro ρ hρ
      refine ⟨conjugateRoot ρ,conjugateRoot_mem_neg.mp ?_,conjugateRoot_involutive ρ⟩
      rwa [conjugateRoot_involutive]
    intro ρ hρ
    have hp : 0 < (ρ:ℂ).im := (Finset.mem_filter.mp hρ).2
    have hn : (conjugateRoot ρ:ℂ).im ≠ 0 := by rw [conjugateRoot_im]; exact neg_ne_zero.mpr hp.ne'
    have he (r : CriticalStripZeros) : (ord (r:ℂ).im:ℝ) = (mult r:ℝ) := by
      unfold ord mult; rw [critPt_eta (root_re hRH r.property)]
    have h1 := hf ρ hp.ne'
    have h2 := hf (conjugateRoot ρ) hn
    rw [he,conjugateRoot_mult,conjugateRoot_im,oscWeight_even] at h2
    rw [he] at h1
    linarith
  have hP : (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)*oscWeight T L y) =
      2*(∑ ρ ∈ posPart H, F ρ) := by
    rw [positiveOrdinates,Finset.sum_map,Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ hρ => (hf ρ (Finset.mem_filter.mp hρ).2.ne').symm
  change (∑ ρ ∈ complexWindow H, F ρ) =
    (∑ y ∈ positiveOrdinates hRH H, (ord y:ℝ)*oscWeight T L y)+(∑ ρ ∈ centerPart H, F ρ)
  rw [complexWindow_split,hN,hP]
  ring

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem finite_num_window (Z : ZetaZeroEnumeration) (H : ℝ) :
    {n | |(Z.zero n).im| ≤ H}.Finite := by
  apply (Z.finite_norm_le (H+1)).subset
  intro n hn
  have hr := (mem_criticalStripZeros.mp (Z.mem_strip n)).2
  have hh := Complex.norm_le_abs_re_add_abs_im (Z.zero n)
  rw [abs_of_pos hr.1] at hh
  change |(Z.zero n).im| ≤ H at hn
  exact hh.trans (by linarith [hr.2])

theorem spectralError (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {T L : ℝ} (hT : 1 ≤ T) (hL : 2/T ≤ L)
    (hSummable : Summable fun n => physicalPole (window T L) (Z.zero n)) :
    |(∑ y ∈ positiveOrdinates hRH (T^2), (ord y:ℝ)*oscWeight T L y) -
      (∑' n, physicalPole (window T L) (Z.zero n)).re| ≤
      (4/3)*(ord 0:ℝ)+16*(∑' n, (‖Z.zero n‖^2)⁻¹) := by
  classical
  let p := fun w : ℂ => physicalPole (window T L) w
  let g := fun w : ℂ => if |w.im| ≤ T^2 then p w else 0
  let K := (finite_num_window Z (T^2)).toFinset
  let B := complexWindow (T^2)
  let e := fun n : ℕ => if |(Z.zero n).im| ≤ T^2 then 0 else p (Z.zero n)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) :=
    hasSum_sum_of_ne_finset_zero (s:=K) (fun n hn =>
      ite_eq_right (fun hm => hn ((finite_num_window Z (T^2)).mem_toFinset.mpr hm)))
  have hBg : (∑ ρ ∈ B, (mult ρ:ℂ)*p ρ) = ∑ n ∈ K, g (Z.zero n) := by
    have hs := (Z.hasSum_distinct hg).tsum_eq
    rw [tsum_eq_sum (s:=B) (fun ρ hρ => by
      have hc : ¬ |(ρ:ℂ).im| ≤ T^2 := fun ht => hρ ((finite_complex_window (T^2)).mem_toFinset.mpr ht)
      simp [g,hc])] at hs
    rw [←hs]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hc : |(ρ:ℂ).im| ≤ T^2 := (finite_complex_window (T^2)).mem_toFinset.mp hρ
    simp [g,hc,mult]
  have hge (n : ℕ) : g (Z.zero n)+e n = p (Z.zero n) := by
    unfold g e
    split_ifs <;> simp
  have heS : Summable e := by
    refine (hSummable.sub hg.summable).congr ?_
    intro n
    change p (Z.zero n)-g (Z.zero n)=e n
    rw [←hge n]
    ring
  have hS : (∑' n, p (Z.zero n)) = (∑ ρ ∈ B, (mult ρ:ℂ)*p ρ)+∑' n, e n := by
    rw [hBg,←hg.tsum_eq,←hg.summable.tsum_add heS]
    exact tsum_congr (fun n => (hge n).symm)
  have htail' : |(∑' n, e n).re| ≤ 16*(∑' n, (‖Z.zero n‖^2)⁻¹) := by
    have hRe : (∑' n, e n).re = ∑' n, (e n).re := by
      exact Complex.reCLM.map_tsum heS
    have hB (n : ℕ) : |(e n).re| ≤ 16*(‖Z.zero n‖^2)⁻¹ := by
      by_cases h : |(Z.zero n).im| ≤ T^2
      · simp [e,h]
      · have hi' := lt_of_not_ge h
        have hy : (Z.zero n).im ≠ 0 := by
          intro he
          rw [he,abs_zero] at hi'
          exact (not_lt_of_ge (sq_nonneg T)) hi'
        have hr := root_re hRH (Z.mem_strip n)
        have hge' := critPt_eta hr
        have ho := physicalPole_osc hT0 L hy
        have hb := oscWeight_tail hT L (Z.zero n).im hi'
        rw [hge'] at ho hb
        dsimp only [e]
        rw [ite_eq_right h]
        change |(physicalPole (window T L) (Z.zero n)).re| ≤ _
        rw [←ho,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hb
        linarith only [hb]
    have hmer := Z.summable_inv_sq.mul_left (16:ℝ)
    rw [hRe,←tsum_mul_left]
    have habs := hmer.of_nonneg_of_le (fun n => abs_nonneg (e n).re) hB
    have hh := norm_tsum_le_tsum_norm (f:=fun n => (e n).re)
      (by simpa only [Real.norm_eq_abs] using habs)
    rw [Real.norm_eq_abs] at hh
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans (Summable.tsum_le_tsum hB habs hmer)
  let C := ∑ ρ ∈ centerPart (T^2), (mult ρ:ℝ)*(p ρ).re
  let A := ∑ y ∈ positiveOrdinates hRH (T^2), (ord y:ℝ)*oscWeight T L y
  have hB : (∑ ρ ∈ B, (mult ρ:ℂ)*p ρ).re = A+C := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact complexWindow_osc hRH hT0 L (T^2)
  rw [hS,Complex.add_re,hB]
  change |A-(A+C+(∑' n, e n).re)| ≤ _
  rw [show A-(A+C+(∑' n, e n).re)=-(C+(∑' n, e n).re) by ring,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (complexWindow_center_bound hRH hT0 hL (T^2)) htail')

end
end SincPrime128a

namespace SincPrime128a
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open scoped Topology ArithmeticFunction.vonMangoldt
noncomputable section

def spectralC (Z : ZetaZeroEnumeration) : ℝ :=
  (4/3)*(ord 0:ℝ)+16*(∑' n, (‖Z.zero n‖^2)⁻¹)

theorem spectralC_nonneg (Z : ZetaZeroEnumeration) : 0 ≤ spectralC Z := by
  unfold spectralC
  have h : 0 ≤ ∑' n, (‖Z.zero n‖^2)⁻¹ := tsum_nonneg (fun _ => by positivity)
  positivity

theorem main_comparison (hRH : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {T : ℝ} (hT : 3 ≤ T) {a b : ℕ} (hb : 0 < b) (hba : b < a)
    (hsep : 4/T ≤ 1/((a:ℝ)+1)) :
    |(∑ y ∈ positiveOrdinates hRH (T^2), (ord y:ℝ)*oscWeight T (shift a b) y) +
      (∑' n, primeTerm (window T (shift a b)) n).re| ≤
        spectralC Z + 6*((a:ℝ)+2) := by
  let L := shift a b
  let f := window T L
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have ha0 : 0 < a := hb.trans hba
  have hsep' : 2/T ≤ 1/((a:ℝ)+1) :=
    (div_le_div_of_nonneg_right (by norm_num) hT0.le).trans hsep
  have hL : 2/T ≤ L := hsep'.trans (shift_pos hb hba)
  have hC : Continuous (lineWeight f) :=
    (Complex.continuous_ofReal.comp (window_cont T L)).mul (by fun_prop)
  have hI : Integrable (lineWeight f) := window_lap_integrable hT0 L (3/2)
  have hQ : Integrable (linefun f) := linefun_integrable hT0 L
  have hM : Integrable (fun t : ℝ => ‖linefun f t‖*(1+‖sLine t‖)^2) :=
    line_moment_integrable hT0 L
  have h0 : f 0 = 0 := window_zero_at_zero hT0 hL
  obtain ⟨hZ,_,hEq⟩ := compare_sides Z hC hI hQ h0 hM
  let A := ∑ y ∈ positiveOrdinates hRH (T^2), (ord y:ℝ)*oscWeight T L y
  let Zs := (∑' n, physicalPole f (Z.zero n)).re
  let P := (physicalPole f 1).re
  let Q := (∑' n, physicalPole f (trivialZetaZero n)).re
  have hspec : |A-Zs| ≤ spectralC Z := spectralError hRH Z hT1 hL hZ
  have hp : |P| ≤ 4*(a:ℝ) := (Complex.abs_re_le_norm _).trans
    (physical_one_ab hT hb hL ha0)
  have hq : |Q| ≤ (4/3)*((a:ℝ)+2) := (Complex.abs_re_le_norm _).trans
    (physical_trivial_ab hT hb hba hsep)
  have he := congrArg Complex.re hEq
  rw [Complex.sub_re,Complex.sub_re] at he
  change (∑' n, primeTerm f n).re = P-Zs-Q at he
  change |A+(∑' n, primeTerm f n).re| ≤ _
  rw [he,show A+(P-Zs-Q)=(A-Zs)+P+(-Q) by ring]
  rw [←abs_neg Q] at hq
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hspec hp)) hq)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) a])

theorem uniform_error {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (Z : ZetaZeroEnumeration) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T → ∀ a : ℕ, (a:ℝ) ≤ (Real.log T)^A →
      4/T ≤ 1/((a:ℝ)+1) ∧
      (3/2)*(spectralC Z+6*((a:ℝ)+2))/T ≤ ε := by
  let D := (3/2)*(spectralC Z+12)
  have hD : 0 < D := by unfold D; linarith [spectralC_nonneg Z]
  have hmin : 0 < min (1/4:ℝ) (ε/D) := lt_min (by norm_num) (by positivity)
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (polylog_to_zero hA) _ hmin)
  refine ⟨max U 3,le_max_right _ _,?_⟩
  intro T hT a ha
  have ht : 0 < T := by linarith [(le_max_right U 3).trans hT]
  have hh := hU T ((le_max_left U 3).trans hT)
  rw [Real.dist_eq,sub_zero] at hh
  have hh' := (le_abs_self _).trans_lt hh
  have h1 := (div_lt_iff₀ ht).mp (hh'.trans_le (min_le_left _ _))
  have hm := hh'.trans_le (min_le_right _ _)
  constructor
  · apply (div_le_div_iff₀ ht (by positivity)).mpr
    linarith
  have hA0 : 0 ≤ (a:ℝ) := Nat.cast_nonneg a
  have hg : (3/2)*(spectralC Z+6*((a:ℝ)+2)) ≤ D*((Real.log T)^A+1) := by
    calc
      _ ≤ D*((a:ℝ)+1) := by
        unfold D
        nlinarith only [mul_nonneg (spectralC_nonneg Z) hA0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) hD.le
  refine (div_le_div_of_nonneg_right hg ht.le).trans ?_
  rw [mul_div_assoc]
  exact ((mul_lt_mul_of_pos_left hm hD).trans_eq (mul_div_cancel₀ _ hD.ne')).le

theorem noninteger_whole (hRH : RiemannHypothesis) (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Ioc 0 (T^2) ∧ 0 < ord y) ∧
    ∀ a b : ℕ, 1 < b → b < a → Nat.Coprime a b → (a:ℝ) ≤ (Real.log T)^A →
      |(3/2:ℝ)*(∑ y ∈ Γ, (ord y:ℝ)*oscWeight T (shift a b) y)/T| ≤ ε := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨U,hU,h⟩ := uniform_error hA hε Z
  refine ⟨U,hU,fun T hT => ⟨positiveOrdinates hRH (T^2),positiveOrdinates_spec hRH (T^2),?_⟩⟩
  intro a b hb hba hc ha
  have hT3 := hU.trans hT
  have hT0 : 0 < T := by linarith
  have hb0 : 0 < b := by omega
  obtain ⟨hs,hE⟩ := h T hT a ha
  have hs' : 2/T ≤ 1/((a:ℝ)+1) :=
    (div_le_div_of_nonneg_right (by norm_num) hT0.le).trans hs
  have hL := hs'.trans (shift_pos hb0 hba)
  have hM := main_comparison hRH Z hT3 hb0 hba hs
  rw [prime_side_vanish hT0 hb hba hc hL hs',Complex.zero_re,add_zero] at hM
  rw [abs_div,abs_mul,abs_of_pos hT0,abs_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ))]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) hT0.le).trans hE

theorem integer_whole (hRH : RiemannHypothesis) (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Ioc 0 (T^2) ∧ 0 < ord y) ∧
    ∀ a : ℕ, 1 < a → (a:ℝ) ≤ (Real.log T)^A →
      |(3/2:ℝ)*(∑ y ∈ Γ, (ord y:ℝ)*oscWeight T (shift a 1) y)/T +
        Λ a/(2*Real.sqrt a)| ≤ ε := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨U,hU,h⟩ := uniform_error hA hε Z
  refine ⟨U,hU,fun T hT => ⟨positiveOrdinates hRH (T^2),positiveOrdinates_spec hRH (T^2),?_⟩⟩
  intro a ha' ha
  have hT3 := hU.trans hT
  have hT0 : 0 < T := by linarith
  have ha0 : 0 < a := by omega
  obtain ⟨hs,hE⟩ := h T hT a ha
  have hs' : 2/T ≤ 1/((a:ℝ)+1) :=
    (div_le_div_of_nonneg_right (by norm_num) hT0.le).trans hs
  have hL := hs'.trans (shift_pos Nat.zero_lt_one ha')
  have hM := main_comparison hRH Z hT3 Nat.zero_lt_one ha' hs
  rw [prime_side_integer hT0 ha' hL hs',Complex.ofReal_re] at hM
  let K := ∑ y ∈ positiveOrdinates hRH (T^2), (ord y:ℝ)*oscWeight T (shift a 1) y
  change |(3/2:ℝ)*K/T+Λ a/(2*Real.sqrt a)| ≤ ε
  rw [show (3/2:ℝ)*K/T+Λ a/(2*Real.sqrt a) =
      (3/2:ℝ)*(K+(T/3)*Λ a/Real.sqrt a)/T by field_simp]
  rw [abs_div,abs_mul,abs_of_pos hT0,abs_of_nonneg (by norm_num : 0 ≤ (3/2:ℝ))]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) hT0.le).trans hE

end
end SincPrime128a
/-!
  AM128a: integer dilations for the compact sinc-fourth window.
  Uses the checked centered pole-fraction identity and zeta zero enumeration
  of the lixiang90 AnalyticNumberTheory development, registered in
  Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.
  Source problem: ShueiTsuki, centered.triangle.log.saving v1, AM128a.
  https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1
-/
theorem Conjectures.TriangleLogSaving.Am128a : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let W := fun T y : ℝ => (Real.sin (y/(2*T))/(y/(2*T)))^2
let D := fun (Γ : Finset ℝ) (T : ℝ) (a b : ℕ) =>
 (3/2:ℝ) * ∑ y ∈ Γ, (m y:ℝ)*(W T y)^2 * Real.cos (y*Real.log ((a:ℝ)/b))

∀ A ε : ℝ, 0 < A → 0 < ε → ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 (T^2)) ∧
 ∀ a : ℕ, 1 < a → (a:ℝ) ≤ (Real.log T)^A →
 |D Γ T a 1/T + ArithmeticFunction.vonMangoldt a/(2*Real.sqrt a)| ≤ ε
) := by
  intro hRH
  dsimp only
  intro A ε hA hε
  obtain ⟨U,hU,h⟩ := SincPrime128a.integer_whole hRH A ε hA hε
  refine ⟨U,hU,fun T hT => ?_⟩
  obtain ⟨Γ,hΓ,hB⟩ := h T hT
  refine ⟨Γ,?_,fun a ha' ha => ?_⟩
  · intro y
    simpa [SincPrime128a.ord,SincPrime128a.critPt,mul_comm (y:ℂ) Complex.I] using hΓ y
  · have he := hB a ha' ha
    unfold SincPrime128a.oscWeight SincPrime128a.shift SincPrime128a.ord SincPrime128a.critPt at he
    have hK :
        (∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I):ℝ) *
          ((Real.sin (y/(2*T))/(y/(2*T)))^4 * Real.cos (y*Real.log ((a:ℝ)/((1:ℕ):ℝ))))) =
        ∑ y ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*(y:ℂ)):ℝ) *
          ((Real.sin (y/(2*T))/(y/(2*T)))^2)^2 * Real.cos (y*Real.log ((a:ℝ)/((1:ℕ):ℝ))) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_comm (y:ℂ) Complex.I]
      ring
    rwa [hK] at he
