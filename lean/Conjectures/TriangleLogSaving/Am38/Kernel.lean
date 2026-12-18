import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Gamma.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace GramSum
open Finset MeasureTheory Filter intervalIntegral
open scoped Topology

def w (x : ℝ) := Real.sin (Real.pi*(x-1))^4

def dw (x : ℝ) := 4*Real.sin (Real.pi*(x-1))^3*Real.cos (Real.pi*(x-1))*Real.pi

lemma dw_has (x : ℝ) : HasDerivAt w (dw x) x := by
  have h := (((hasDerivAt_id' x).sub_const 1).const_mul Real.pi).sin.pow 4
  convert h using 1
  · rfl
  · simp only [dw]; ring

lemma dw_cts : Continuous dw := by unfold dw; fun_prop
lemma w_one : w 1 = 0 := by simp [w]
lemma w_two : w 2 = 0 := by norm_num [w,Real.sin_pi]
lemma w_bound (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
  exact ⟨by unfold w; positivity,
    by
      unfold w
      rw [← abs_of_nonneg (show 0 ≤ Real.sin (Real.pi*(x-1))^4 by positivity),abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)⟩

def V (f : ℕ → ℝ) (X : ℝ) := ∑ n ∈ Icc (0:ℕ) ⌊X⌋₊, f n

def avg (f : ℕ → ℝ) (U : ℝ) :=
  (∑ n ∈ Icc (0:ℕ) ⌊2*U⌋₊, f n*w (max 1 ((n:ℝ)/U)))/U

lemma max_ceil {U : ℝ} (hU : 0 < U) {n : ℕ} (hn : n ∈ Icc (0:ℕ) ⌊2*U⌋₊) :
    max 1 ((n:ℝ)/U) ≤ 2 := by
  refine max_le (by norm_num) ((div_le_iff₀ hU).mpr ?_)
  exact (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))

lemma dw_int (u : ℝ) (hu : u ≤ 2) :
    (∫ x in Set.Icc u 2, dw x) = -w u := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dw_has x)
    (dw_cts.intervalIntegrable _ _),w_two,zero_sub]

lemma w_moment :
    (∫ x in Set.Icc (1:ℝ) 2, x*dw x) = -∫ x in Set.Icc (1:ℝ) 2, w x := by
  have h(x : ℝ) : HasDerivAt (fun y => y*w y) (w x+x*dw x) x := by
    simpa only [one_mul] using! (hasDerivAt_id' x).mul (dw_has x)
  have hw : Continuous w := by unfold w; fun_prop
  have ho : Continuous (fun x => x*dw x) := continuous_id.mul dw_cts
  have hc : Continuous (fun x => w x+x*dw x) := hw.add ho
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=1) (b:=2)
    (fun x _ => h x) (hc.intervalIntegrable 1 2)
  rw [intervalIntegral.integral_add (hw.intervalIntegrable 1 2)
         (ho.intervalIntegrable 1 2),w_one,w_two,mul_zero,mul_zero,sub_self] at he
  simp_rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  linarith

lemma w_moment_value : (∫ x in Set.Icc (1:ℝ) 2, w x) = 3/8 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  unfold w
  simp_rw [mul_sub, mul_one,sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_mul_add (fun t => Real.sin t^4) Real.pi_pos.ne']
  ring_nf
  have h := integral_sin_pow_even 2
  norm_num [Finset.prod_range_succ] at h
  rw [h]
  field_simp [Real.pi_pos.ne']

variable {f : ℕ → ℝ} {U x : ℝ}

def row (f : ℕ → ℝ) (U : ℝ) (n : ℕ) (x : ℝ) :=
  (if (n:ℝ)/U ≤ x then (f n/U)*dw x else 0)

lemma row_integrable (f : ℕ → ℝ) (U : ℝ) (n : ℕ) :
    IntegrableOn (row f U n) (Set.Icc (1:ℝ) 2) := by
  change Integrable (row f U n) (volume.restrict (Set.Icc 1 2))
  rw [show row f U n = (Set.Ici ((n:ℝ)/U)).indicator (fun x => (f n/U)*dw x) by
    ext x; rfl]
  apply Integrable.indicator _ measurableSet_Ici
  exact ((continuous_const.mul dw_cts).continuousOn.integrableOn_compact isCompact_Icc)

lemma row_identity (f : ℕ → ℝ) {U : ℝ} (hU : 0 < U) {n : ℕ}
    (hn : n ∈ Icc (0:ℕ) ⌊2*U⌋₊) :
    (∫ x in Set.Icc (1:ℝ) 2, row f U n x) = -(f n/U)*w (max 1 ((n:ℝ)/U)) := by
  rw [show row f U n = (Set.Ici ((n:ℝ)/U)).indicator (fun x => (f n/U)*dw x) by ext x; rfl,
    setIntegral_indicator measurableSet_Ici,
    show Set.Icc (1:ℝ) 2 ∩ Set.Ici ((n:ℝ)/U) = Set.Icc (max 1 ((n:ℝ)/U)) 2 by
      ext x; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici,max_le_iff]; tauto,
    MeasureTheory.integral_const_mul,dw_int _ (max_ceil hU hn)]
  ring

lemma mass_row (hU : 0 < U) (hx : x ∈ Set.Icc (1:ℝ) 2) :
    V f (U*x)/U*dw x = ∑ n ∈ Icc (0:ℕ) ⌊2*U⌋₊, row f U n x := by
  have hUx : 0 ≤ U*x := mul_nonneg hU.le (zero_le_one.trans hx.1)
  have he : (Icc (0:ℕ) ⌊2*U⌋₊).filter (fun n : ℕ => (n:ℝ)/U ≤ x) = Icc 0 ⌊U*x⌋₊ := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,zero_le,true_and,div_le_iff₀ hU,
      Nat.le_floor_iff hUx,mul_comm x U]
    exact ⟨fun h => h.2,fun h => ⟨Nat.le_floor (h.trans (by rw [mul_comm 2 U]; exact mul_le_mul_of_nonneg_left hx.2 hU.le)),h⟩⟩
  rw [V,sum_div,sum_mul,← he]
  simp only [sum_filter,row]

lemma mass_integrable (hU : 0 < U) :
    IntegrableOn (fun x => V f (U*x)/U*dw x) (Set.Icc (1:ℝ) 2) := by
  apply (integrable_finsetSum _ (fun n _ => row_integrable f U n)).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (mass_row hU hx).symm

lemma avg_int (hU : 0 < U) :
    avg f U = -(∫ x in Set.Icc (1:ℝ) 2, V f (U*x)/U*dw x) := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => mass_row hU hx),
    integral_finsetSum _ (fun n _ => row_integrable f U n)]
  unfold avg
  rw [sum_div,← sum_neg_distrib]
  exact sum_congr rfl fun n hn => by rw [row_identity f hU hn]; ring

end GramSum
end

noncomputable section
namespace GramSum
open Finset Filter MeasureTheory
open scoped Topology

variable {f : ℕ → ℝ} {d U : ℝ}

def cw := ∫ x in Set.Icc (1:ℝ) 2, |dw x|

lemma cw_nn : 0 ≤ cw := integral_nonneg (fun _ => abs_nonneg _)

lemma target_line (d : ℝ) :
    (∫ x in Set.Icc (1:ℝ) 2, d*x*dw x) = -(d*(3/8)) := by
  simp_rw [mul_assoc]
  rw [integral_const_mul,w_moment,w_moment_value,mul_neg]

lemma point_err (hU : 0 < U) {x η : ℝ} (hx : x ∈ Set.Icc (1:ℝ) 2)
    (he : |V f (U*x)/(U*x)-d| ≤ η) :
    |(V f (U*x)/U-d*x)*dw x| ≤ 2*η*|dw x| := by
  have hxp : 0 < x := zero_lt_one.trans_le hx.1
  rw [show V f (U*x)/U-d*x = x*(V f (U*x)/(U*x)-d) by field_simp,
    abs_mul,abs_mul,abs_of_pos hxp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx.2 he (abs_nonneg _) (by norm_num))
    (abs_nonneg _)

lemma avg_err (hU : 0 < U) {η : ℝ}
    (he : ∀ x ∈ Set.Icc (1:ℝ) 2, |V f (U*x)/(U*x)-d| ≤ η) :
    |avg f U-d*(3/8)| ≤ 2*η*cw := by
  let s := Set.Icc (1:ℝ) 2
  have hi : IntegrableOn (fun x => V f (U*x)/U*dw x) s :=
    mass_integrable hU
  have hj : IntegrableOn (fun x => d*x*dw x) s :=
    ((continuous_const.mul continuous_id).mul dw_cts).continuousOn.integrableOn_compact isCompact_Icc
  have hd : IntegrableOn (fun x => (V f (U*x)/U-d*x)*dw x) s := by
    convert (hi.sub hj) using 1
    ext x
    simp only [Pi.sub_apply,sub_mul]
  have hb : IntegrableOn (fun x => 2*η*|dw x|) s :=
    (continuous_const.mul dw_cts.abs).continuousOn.integrableOn_compact isCompact_Icc
  have hE : avg f U-d*(3/8) = -(∫ x in s, (V f (U*x)/U-d*x)*dw x) := by
    simp_rw [sub_mul]
    rw [integral_sub hi hj,avg_int hU]
    unfold s
    rw [target_line]
    ring
  rw [hE,abs_neg,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [Real.norm_eq_abs]
  apply (integral_mono_ae hd.abs hb ?_).trans
  · rw [integral_const_mul]; rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact point_err hU hx (he x hx)

lemma weighted_limit (h : Tendsto (fun U : ℝ => V f U/U) atTop (𝓝 d)) :
    Tendsto (avg f) atTop (𝓝 (d*(3/8))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(4*(1+cw))
  have hp := cw_nn
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h η hη)
  refine eventually_atTop.mpr ⟨max 1 N,fun U hU => ?_⟩
  obtain ⟨h1,hN'⟩ := max_le_iff.mp hU
  have hUp := zero_lt_one.trans_le h1
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) :
      |V f (U*x)/(U*x)-d| ≤ η := by
    have hh := hN (U*x) (hN'.trans (le_mul_of_one_le_right hUp.le hx.1))
    simpa only [Real.dist_eq] using hh.le
  rw [Real.dist_eq]
  apply (avg_err hUp hpoint).trans_lt
  have he : η*(4*(1+cw)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg hp hη.le]

def ap (q : ℕ) (a : ZMod q) (n : ℕ) := ArithmeticFunction.vonMangoldt.residueClass a n

lemma ap_window {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (avg (ap q a)) atTop (𝓝 (3/(8*(q.totient:ℝ)))) := by
  have hh := weighted_limit (ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop ha)
  have he : ((q.totient:ℝ)⁻¹)*(3/8) = 3/(8*(q.totient:ℝ)) := by ring
  rw [he] at hh
  exact hh

end GramSum
end

noncomputable section
namespace GramSum
open MeasureTheory Finset Filter ArithmeticFunction
open scoped Topology Classical

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma ap_eq (a : ZMod q) (n : ℕ) : ap q a n =
    if (n:ZMod q) = a then vonMangoldt n else 0 := by
  simp only [ap,vonMangoldt.residueClass,Set.indicator_apply,Set.mem_ofPred_eq]

lemma avg_left {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (U : ℝ) (hU : 0 ≤ U) :
    avg f U ≤ avg g U := by
  rw [avg,avg]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun n _ =>
    mul_le_mul_of_nonneg_right (h n) (w_bound _).1)) hU

lemma avg_sub (f g : ℕ → ℝ) (U : ℝ) : avg (fun n => f n-g n) U = avg f U-avg g U := by
  simp only [avg,sub_mul,sum_sub_distrib,sub_div]

lemma avg_sum {α : Type*} (S : Finset α) (f : α → ℕ → ℝ) (U : ℝ) :
    avg (fun n => ∑ r ∈ S, f r n) U = ∑ r ∈ S, avg (f r) U := by
  simp only [avg,sum_mul,sum_div]
  exact sum_comm

def unitsIn (q : ℕ) (n : ℕ) :=
  if IsUnit (n:ZMod q) then vonMangoldt n else 0

lemma units_sum (n : ℕ) :
    unitsIn q n = ∑ r : (ZMod q)ˣ, ap q r n := by
  classical
  simp_rw [unitsIn,ap_eq]
  by_cases h : IsUnit (n:ZMod q)
  · rw [ite_eq_left h, sum_eq_single h.unit]
    · rw [ite_eq_left h.unit_spec.symm]
    · intro r hr hr'
      rw [ite_eq_right]
      exact fun he => hr' (Units.ext (he.symm.trans h.unit_spec.symm))
    · simp
  · rw [ite_eq_right h,sum_eq_zero]
    intro r hr
    have hne : (n:ZMod q) ≠ (r:ZMod q) := by
      intro he
      apply h
      rw [he]
      exact r.isUnit
    exact ite_eq_right hne

lemma avg_unit :
    Tendsto (avg (unitsIn q)) atTop (𝓝 (3/8)) := by
  have hh := tendsto_finsetSum Finset.univ (fun r (_ : r ∈ Finset.univ) =>
    ap_window (r:(ZMod q)ˣ).isUnit)
  simp only [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient] at hh
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [show (q.totient:ℝ)*(3/(8*(q.totient:ℝ))) = 3/8 by field_simp] at hh
  exact hh.congr (fun U => by
    rw [← avg_sum]
    exact congrArg (fun f => avg f U) (funext (fun n => (units_sum n).symm)))

lemma avg_all : Tendsto (avg vonMangoldt) atTop (𝓝 (3/8)) := by
  have h := Chebyshev.tendsto_psi_div_atTop
  simp_rw [Chebyshev.psi_eq_sum_Icc] at h
  simpa only [one_mul] using weighted_limit h

lemma ap_nonunit (a : ZMod q) (ha : ¬ IsUnit a) :
    Tendsto (avg (ap q a)) atTop (𝓝 0) := by
  have hh := avg_all.sub (avg_unit (q:=q))
  rw [sub_self] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with U hU
    apply div_nonneg _ hU
    exact sum_nonneg (fun n _ => mul_nonneg (vonMangoldt.residueClass_nonneg _ _) (w_bound _).1)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with U hU
    rw [← avg_sub]
    exact avg_left (fun n => by
      rw [ap_eq,unitsIn]
      by_cases hn : (n:ZMod q) = a
      · rw [ite_eq_left hn,ite_eq_right (by simpa only [hn] using ha),sub_zero]
      · rw [ite_eq_right hn]
        split_ifs <;> simp [vonMangoldt_nonneg]) U hU

lemma ap_all (a : ZMod q) :
    Tendsto (avg (ap q a)) atTop (𝓝 (if IsUnit a then 3/(8*(q.totient:ℝ)) else 0)) := by
  by_cases ha : IsUnit a
  · rw [ite_eq_left ha]
    exact ap_window ha
  · rw [ite_eq_right ha]
    exact ap_nonunit a ha

end GramSum
end

noncomputable section
namespace GramSum
open Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def root (a q : ℕ) : ℂ := (exp (2*Real.pi*I/q)^a)⁻¹

lemma root_prim {a q : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) :
    IsPrimitiveRoot (root a q) q :=
  IsPrimitiveRoot.inv_iff.mpr ((Complex.isPrimitiveRoot_exp q hq).pow_of_coprime a ha)

lemma pow_image_root {q : ℕ} [NeZero q] {z : ℂ} (h : IsPrimitiveRoot z q) :
    (range q).image (z^·) = Polynomial.nthRootsFinset q (1:ℂ) := by
  ext x
  rw [mem_image,Polynomial.mem_nthRootsFinset (NeZero.pos q)]
  constructor
  · rintro ⟨j,_,rfl⟩
    rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  · intro hx
    obtain ⟨j,hj,he⟩ := h.eq_pow_of_pow_eq_one hx
    exact ⟨j,mem_range.mpr hj,he⟩

def rootTotal (q : ℕ) : ℂ := ∑ z ∈ Polynomial.nthRootsFinset q (1:ℂ), z

lemma rootTotal_zero (q : ℕ) (hq : 1 < q) : rootTotal q = 0 := by
  have h0 : NeZero q := ⟨by omega⟩
  let z := exp (2*Real.pi*I/q)
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  rw [rootTotal,← pow_image_root hz,sum_image (fun i hi j hj he => hz.pow_inj
    (mem_range.mp hi) (mem_range.mp hj) he)]
  have h := geom_sum_mul z q
  rw [hz.pow_eq_one,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (hz.sub_one_ne_zero hq)

lemma rootTotal_one : rootTotal 1 = 1 := by
  have h : IsPrimitiveRoot (1:ℂ) 1 := IsPrimitiveRoot.one_right_iff.mpr rfl
  rw [rootTotal,← pow_image_root h]
  simp

def primSum : ArithmeticFunction ℂ :=
  ⟨fun q => ∑ z ∈ primitiveRoots q ℂ, z, by simp⟩

lemma primSum_mul : primSum * ζ = (1:ArithmeticFunction ℂ) := by
  ext q
  rw [coe_mul_zeta_apply]
  have he : (∑ d ∈ q.divisors, primSum d) = rootTotal q := by
    rw [rootTotal,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,sum_biUnion]
    · rfl
    · exact fun x hx y hy hxy => IsPrimitiveRoot.disjoint hxy
  rw [he,ArithmeticFunction.one_apply]
  rcases q.eq_zero_or_pos with hq|hq
  · simp [hq,rootTotal]
  rcases eq_or_lt_of_le (show 1 ≤ q from hq) with h|h
  · rw [← h,rootTotal_one,ite_eq_left rfl]
  · rw [rootTotal_zero q h,ite_eq_right h.ne']

lemma primSum_eq : primSum = (μ:ArithmeticFunction ℂ) := by
  calc
    primSum = primSum*1 := by simp
    _ = primSum*(ζ*μ) := by rw [coe_zeta_mul_coe_moebius]
    _ = μ := by rw [← mul_assoc,primSum_mul,one_mul]

lemma primitive_total (q : ℕ) : ∑ z ∈ primitiveRoots q ℂ, z = (moebius q:ℂ) :=
  congrArg (fun f : ArithmeticFunction ℂ => f q) primSum_eq

end GramSum
end

noncomputable section
namespace GramSum
open Finset Complex Filter ArithmeticFunction
open scoped Topology Classical

def chirp (a q n : ℕ) : ℂ := exp (I*↑(-2*Real.pi*((a:ℝ)/q)*n))

def addPhase (a : ℕ) {q : ℕ} [NeZero q] (b : ZMod q) : ℂ := ZMod.stdAddChar (-((a:ZMod q)*b))

variable {q : ℕ} [NeZero q]

lemma addPhase_nat (a n : ℕ) :
    addPhase a (n:ZMod q) = chirp a q n := by
  calc
    addPhase a (n:ZMod q) = ZMod.stdAddChar (-(↑(a*n):ZMod q)) := by
      unfold addPhase
      push_cast
      rfl
    _ = exp (2 * Real.pi * I * (-(↑(a*n):ℂ)) / q) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using
        (ZMod.stdAddChar_coe (N:=q) (-(↑(a*n):ℤ)))
    _ = _ := by
      rw [chirp]
      congr 1
      push_cast
      ring

omit [NeZero q] in
lemma root_pow (a n : ℕ) : root a q ^ n = chirp a q n := by
  rw [root,inv_pow,← pow_mul,← exp_nat_mul,← exp_neg,chirp]
  congr 1
  push_cast
  ring

lemma addPhase_pow (a : ℕ) (r : ZMod q) : addPhase a r = root a q ^ r.val := by
  rw [root_pow,← addPhase_nat a r.val,ZMod.natCast_zmod_val]

lemma addPhase_image {a : ℕ} (ha : a.Coprime q) :
    (univ.filter (IsUnit : ZMod q → Prop)).image (addPhase a) = primitiveRoots q ℂ := by
  have hp := root_prim (NeZero.ne q) ha
  ext x
  rw [mem_image,mem_primitiveRoots (NeZero.pos q)]
  constructor
  · rintro ⟨r,hr,rfl⟩
    rw [addPhase_pow]
    have hh : IsUnit (r.val:ZMod q) := by rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hr).2
    exact hp.pow_of_coprime r.val ((ZMod.isUnit_iff_coprime r.val q).mp hh)
  · intro hx
    obtain ⟨s,hs,rfl⟩ := hp.eq_pow_of_pow_eq_one hx.pow_eq_one
    have hu := (ZMod.isUnit_iff_coprime s q).mpr ((hp.pow_iff_coprime (NeZero.pos q) s).mp hx)
    exact ⟨(s:ZMod q),mem_filter.mpr ⟨mem_univ _,hu⟩,by rw [addPhase_pow,ZMod.val_natCast_of_lt hs]⟩

lemma unit_phase_sum {a : ℕ} (ha : a.Coprime q) :
    ∑ r ∈ univ.filter (IsUnit : ZMod q → Prop), addPhase a r = (moebius q:ℂ) := by
  have hi : Set.InjOn (addPhase a) (univ.filter (IsUnit : ZMod q → Prop) : Set (ZMod q)) := by
    intro x hx y hy he
    rw [addPhase_pow,addPhase_pow] at he
    exact ZMod.val_injective q ((root_prim (NeZero.ne q) ha).pow_inj x.val_lt y.val_lt he)
  calc
    _ = ∑ z ∈ (univ.filter (IsUnit : ZMod q → Prop)).image (addPhase a), z :=
      (sum_image (f:=fun z : ℂ => z) hi).symm
    _ = _ := by rw [addPhase_image ha]; exact primitive_total q

def twisted (a q : ℕ) (U : ℝ) : ℂ :=
  (∑ n ∈ Icc (0:ℕ) ⌊2*U⌋₊, (vonMangoldt n*w (max 1 (n/U)):ℂ)*chirp a q n)/U

lemma twisted_aps (a : ℕ) (U : ℝ) :
    twisted a q U = ∑ r : ZMod q, addPhase a r*(avg (ap q r) U:ℂ) := by
  simp_rw [avg,ofReal_div,Complex.ofReal_sum,sum_div,mul_sum]
  rw [sum_comm,twisted,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [← addPhase_nat, sum_eq_single (n:ZMod q)]
  · rw [ap_eq,ite_eq_left rfl]
    push_cast
    ring
  · intro r hr hr'
    rw [ap_eq,ite_eq_right (Ne.symm hr'),zero_mul,ofReal_zero,zero_div,mul_zero]
  · simp

lemma twisted_limit {a : ℕ} (ha : a.Coprime q) :
    Tendsto (twisted a q) atTop (𝓝 ((moebius q:ℂ)*(3/(8*(q.totient:ℂ))))) := by
  have ht (r : ZMod q) := (Complex.continuous_ofReal.tendsto _).comp (ap_all r)
  have h := tendsto_finsetSum univ (fun r (_ : r ∈ univ) => (ht r).const_mul (addPhase a r))
  have he : (∑ r : ZMod q, addPhase a r*
        Complex.ofReal (if IsUnit r then 3/(8*(q.totient:ℝ)) else 0)) =
      (moebius q:ℂ)*(3/(8*(q.totient:ℂ))) := by
    calc
      _ = ∑ r ∈ univ.filter (IsUnit : ZMod q → Prop),
          addPhase a r*(3/(8*(q.totient:ℂ))) := by
        rw [sum_filter]
        refine sum_congr rfl fun r _ => ?_
        by_cases hr : IsUnit r
        · rw [ite_eq_left hr,ite_eq_left hr]
          push_cast
          rfl
        · rw [ite_eq_right hr,ite_eq_right hr,ofReal_zero,mul_zero]
      _ = _ := by rw [← sum_mul,unit_phase_sum ha]
  rw [he] at h
  exact h.congr (fun U => (twisted_aps a U).symm)

end GramSum
end

noncomputable section
namespace GramSum
open Complex Set

def phase (b x : ℝ) := x*Real.log (x/b)-x+b

def vel (b x : ℝ) := Real.log x-Real.log b

def par (b x : ℝ) := (x-b)^2/(2*b)

def osc (x : ℝ) := exp ((x:ℂ)*I)

lemma phase_center (b : ℝ) (hb : 0 < b) : phase b b = 0 := by simp [phase,hb.ne']

lemma vel_center (b : ℝ) : vel b b = 0 := sub_self _

lemma phase_der (xb : ℝ) (hb : 0 < xb) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase xb) (vel xb x) x := by
  have h := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).div_const xb).log (div_pos hx hb).ne')
  have hh := (h.sub (hasDerivAt_id' x)).add_const xb
  convert hh using 1
  · rfl
  · simp only [vel,Real.log_div hx.ne' hb.ne',one_mul]
    field_simp
    ring

lemma vel_der (b : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (vel b) x⁻¹ x :=
  (Real.hasDerivAt_log hx.ne').sub_const _

lemma par_der (b : ℝ) (x : ℝ) : HasDerivAt (par b) ((x-b)/b) x := by
  convert (((hasDerivAt_id' x).sub_const b).pow 2).div_const (2*b) using 1
  · rfl
  · ring

lemma mvt {f f' : ℝ → ℝ} {x y C : ℝ}
    (h : ∀ z ∈ uIcc x y, HasDerivAt f (f' z) z)
    (hb : ∀ z ∈ uIcc x y, |f' z| ≤ C) : |f x-f y| ≤ C*|x-y| := by
  have he := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (h z hz).hasDerivWithinAt) (fun z hz => by simpa only [Real.norm_eq_abs] using hb z hz)
    (left_mem_uIcc) (right_mem_uIcc)
  simpa only [Real.norm_eq_abs,abs_sub_comm] using he

lemma interval_close {x y z : ℝ} (hz : z ∈ uIcc x y) : |z-y| ≤ |x-y| := by
  rcases mem_uIcc.mp hz with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith

lemma vel_err {b x : ℝ} (hb : 1/4 ≤ b) (hx : 1/4 ≤ x) :
    |vel b x-(x-b)/b| ≤ 16*|x-b|^2 := by
  have hb' : 0 < b := by linarith
  let f := fun u : ℝ => vel b u-(u-b)/b
  have hh := mvt (f:=f) (f':=fun z => z⁻¹-1/b) (x:=x) (y:=b) (C:=16*|x-b|)
    (fun z hz => by
      have h : 0 < z := by have := (le_min hx hb).trans hz.1; linarith
      exact (vel_der b h).sub (((hasDerivAt_id' z).sub_const b).div_const b)) (fun z hz => by
        have hq := (le_min hx hb).trans hz.1
        have hp : 0 < z := by linarith
        have he : z⁻¹-1/b = (b-z)/(z*b) := by field_simp
        rw [he,abs_div,abs_of_pos (mul_pos hp hb'),abs_sub_comm]
        have hk : (1/16:ℝ) ≤ z*b := by
          have hh := mul_le_mul hq hb (by norm_num : (0:ℝ) ≤ 1/4) hp.le
          norm_num at hh
          exact hh
        calc
          _ ≤ |z-b|/(1/16:ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hk
          _ ≤ _ := (div_le_div_of_nonneg_right (interval_close hz) (by norm_num)).trans
            (le_of_eq (by ring)))
  unfold f at hh
  rw [vel_center,sub_self,zero_div,sub_zero,sub_zero,mul_assoc,← sq] at hh
  exact hh

lemma phase_err {b x : ℝ} (hb : 1/4 ≤ b) (hx : 1/4 ≤ x) :
    |phase b x-par b x| ≤ 16*|x-b|^3 := by
  have hb' : 0 < b := by linarith
  have hh := mvt (f:=fun z => phase b z-par b z) (f':=fun z => vel b z-(z-b)/b)
    (x:=x) (y:=b) (C:=16*|x-b|^2)
    (fun z hz => by
      have h : 0 < z := by have := (le_min hx hb).trans hz.1; linarith
      exact (phase_der b hb' h).sub (par_der b z))
    (fun z hz => (vel_err hb ((le_min hx hb).trans hz.1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (interval_close hz) _) (by norm_num)))
  rw [phase_center b hb',show par b b=0 by simp [par],sub_self,sub_zero] at hh
  exact hh.trans (le_of_eq (by ring))

lemma osc_der (x : ℝ) : HasDerivAt osc (I*osc x) x := by
  have he := ((Complex.ofRealCLM.hasDerivAt (x:=x)).mul_const I).cexp
  convert he using 1
  · rfl
  · change I*exp ((x:ℂ)*I) = exp ((x:ℂ)*I)*(1*I)
    ring

lemma osc_norm (x : ℝ) : ‖osc x‖ = 1 := norm_exp_ofReal_mul_I _

lemma osc_lipschitz (x y : ℝ) : ‖osc x-osc y‖ ≤ |x-y| := by
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=osc) (f':=fun z => I*osc z) (C:=1)
    (fun z _ => (osc_der z).hasDerivWithinAt) (fun z _ => by rw [norm_mul,norm_I,osc_norm,one_mul])
    left_mem_uIcc right_mem_uIcc
  simpa only [norm_sub_rev,Real.norm_eq_abs,abs_sub_comm,one_mul] using h

end GramSum
end

noncomputable section
namespace GramSum
open Set Filter Asymptotics
open scoped Topology

def A (x : ℝ) := x^(3/4:ℝ)*w x
def Ad (x : ℝ) :=
    (3/4:ℝ)*x^(-(1/4:ℝ))*w x + x^(3/4:ℝ)*dw x

lemma A_der {x : ℝ} (hx : 0 < x) : HasDerivAt A (Ad x) x := by
  have h := (Real.hasDerivAt_rpow_const (p:=(3/4:ℝ)) (.inl hx.ne')).mul (dw_has x)
  simpa only [A,Ad,show (3/4:ℝ)-1= -(1/4:ℝ) by norm_num] using! h

lemma Ad_cts : ContinuousOn Ad (Ioi (0:ℝ)) := by
  have hw : Continuous w := by unfold w; fun_prop
  have hp (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (Ioi 0) :=
    fun x hx => (Real.hasDerivAt_rpow_const (p:=p) (Or.inl (show (0:ℝ) < x from hx).ne')).continuousAt.continuousWithinAt
  unfold Ad
  exact ((continuousOn_const.mul (hp _)).mul hw.continuousOn).add ((hp _).mul dw_cts.continuousOn)

def clip (x : ℝ) := max 1 (min x 2)
def amp (x : ℝ) := A (clip x)
def damp (x : ℝ) := Ad (clip x)
def ampD : ℝ := 1+8*Real.pi

lemma clip_lip : LipschitzWith 1 clip :=
  (LipschitzWith.id.min_const 2).const_max 1

lemma clip_range (x : ℝ) : clip x ∈ Icc (1:ℝ) 2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

lemma clip_eq {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : clip x=x := by
  rw [clip,min_eq_left hx.2,max_eq_right hx.1]

lemma clip_ends {x : ℝ} (hx : x ∉ Ioo (1:ℝ) 2) : clip x=1 ∨ clip x=2 := by
  rcases le_or_gt x 1 with h|h
  · left; rw [clip,min_eq_left (h.trans (by norm_num)),max_eq_left h]
  · right
    have hh : 2 ≤ x := le_of_not_gt fun hh => hx ⟨h,hh⟩
    rw [clip,min_eq_right hh,max_eq_right (by norm_num)]

lemma Ad_one : Ad 1 = 0 := by simp [Ad,w,dw]
lemma Ad_two : Ad 2 = 0 := by norm_num [Ad,w,dw,Real.sin_pi]

lemma A_one : A 1=0 := by simp [A,w_one]
lemma A_two : A 2=0 := by rw [A,w_two,mul_zero]

lemma amp_support {x : ℝ} (hx : x ∉ Ioo (1:ℝ) 2) : amp x = 0 := by
  rcases clip_ends hx with h|h <;> simp [amp,h,A_one,A_two]

lemma amp_eq {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : amp x = A x := by rw [amp,clip_eq hx]

lemma comp_zero {f g : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f 0 (g x)) (hg : LipschitzWith 1 g) :
    HasDerivAt (fun y => f (g y)) 0 x := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_zero,sub_zero]
  have hf' : (fun y => f y-f (g x)) =o[𝓝 (g x)] (fun y => y-g x) := by
    simpa only [smul_zero,sub_zero] using hf.isLittleO
  have hh : (fun y => f (g y)-f (g x)) =o[𝓝 x] (fun y => g y-g x) :=
    hf'.comp_tendsto (hg.continuous.tendsto x)
  have he : (fun y : ℝ => g y-g x) =O[𝓝 x] (fun y => y-x) := by
    apply isBigO_of_le
    intro y
    have h := hg.dist_le_mul y x
    simpa only [dist_eq_norm_sub,NNReal.coe_one,one_mul] using h
  exact hh.trans_isBigO he

lemma amp_der (x : ℝ) : HasDerivAt amp (damp x) x := by
  by_cases hx : x ∈ Ioo (1:ℝ) 2
  · have h := (A_der (x:=x) (by linarith [hx.1]))
    rw [damp,clip_eq ⟨hx.1.le,hx.2.le⟩]
    have he : amp =ᶠ[𝓝 x] A := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact amp_eq (Ioo_subset_Icc_self hy)
    exact h.congr_of_eventuallyEq he
  · have h0 : damp x = 0 := by
      rcases clip_ends hx with hh|hh <;> simp [damp,hh,Ad_one,Ad_two]
    rw [h0]
    have h := A_der (x:=clip x) (zero_lt_one.trans_le (clip_range x).1)
    change HasDerivAt (fun y => A (clip y)) 0 x
    apply comp_zero _ clip_lip
    simpa only [← show damp x=Ad (clip x) by rfl,h0] using h

lemma damp_cts : Continuous damp :=
  Ad_cts.comp_continuous clip_lip.continuous (fun x =>
    zero_lt_one.trans_le (clip_range x).1)

lemma amp_bd (x : ℝ) : |amp x| ≤ 2 := by
  obtain ⟨hl,hh⟩ := clip_range x
  have he : (clip x)^(3/4:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (3/4:ℝ) ≤ 1)).trans
        (show (clip x)^(1:ℝ) ≤ 2 by simpa)
  rw [amp,A,abs_mul,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) _),
    abs_of_nonneg (w_bound _).1]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hl) _) (w_bound _).2).trans he

lemma dw_bd (x : ℝ) : |dw x| ≤ 4*Real.pi := by
  rw [dw,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos Real.pi_pos]
  have hb := pow_le_one₀ (abs_nonneg (Real.sin (Real.pi*(x-1)))) (Real.abs_sin_le_one _) (n:=3)
  have h := mul_le_mul hb (Real.abs_cos_le_one (Real.pi*(x-1))) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]

lemma damp_bd (x : ℝ) : |damp x| ≤ ampD := by
  obtain ⟨hl,hh⟩ := clip_range x
  have hp : 0 ≤ clip x := zero_le_one.trans hl
  have h1 : (clip x)^(-(1/4:ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num : -(1/4:ℝ) ≤ 0)
  have h2 : (clip x)^(3/4:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (3/4:ℝ) ≤ 1)).trans
        (show (clip x)^(1:ℝ) ≤ 2 by simpa)
  unfold damp Ad ampD
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/4),
    abs_of_nonneg (Real.rpow_nonneg hp _),abs_of_nonneg (Real.rpow_nonneg hp _),
    abs_of_nonneg (w_bound _).1]
  have h3 := mul_le_of_le_one_right (by positivity : 0 ≤ (3/4:ℝ)*(clip x)^(-(1/4:ℝ)))
    (w_bound (clip x)).2
  have h4 := mul_le_mul h2 (dw_bd (clip x)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 3/4)]

end GramSum
end

noncomputable section
namespace GramSum
open Complex Set MeasureTheory intervalIntegral

variable {l r b T μ B D : ℝ} {A A' : ℝ → ℝ}

def wav (b T x : ℝ) := osc (T*phase b x)

lemma wav_der (hb : 0 < b) (T : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (wav b T) (((T*vel b x:ℝ):ℂ)*I*wav b T x) x := by
  have h := (osc_der (T*phase b x)).scomp x ((phase_der b hb hx).const_mul T)
  convert h using 1
  · rfl
  · simp only [wav,Complex.real_smul]
    ring

def intg (A : ℝ → ℝ) (b T x : ℝ) := (A x:ℂ)*wav b T x
def scaleInv (b x : ℝ) := (vel b x)⁻¹
def vd (b x : ℝ) := x⁻¹/(vel b x)^2

def prim (A : ℝ → ℝ) (b T x : ℝ) :=
  ((A x*scaleInv b x:ℝ):ℂ)/((T:ℂ)*I)*wav b T x

def rem (A A' : ℝ → ℝ) (b T x : ℝ) :=
  ((A' x*scaleInv b x-A x*vd b x:ℝ):ℂ)/((T:ℂ)*I)*wav b T x

lemma scaleInv_der (b : ℝ) {x : ℝ} (hx : 0 < x) (hn : vel b x ≠ 0) :
    HasDerivAt (scaleInv b) (-vd b x) x := by
  simpa only [scaleInv,vd,neg_div] using! (vel_der b hx).inv hn

lemma prim_der (hT : 0 < T) (hb : 0 < b) {x : ℝ} (hx : 0 < x)
    (hn : vel b x ≠ 0) (hf : HasDerivAt A (A' x) x) :
    HasDerivAt (prim A b T) (rem A A' b T x+intg A b T x) x := by
  have h := ((hf.mul (scaleInv_der b hx hn)).ofReal_comp).div_const ((T:ℂ)*I)
  have he := h.mul (wav_der hb T hx)
  convert he using 1
  · rfl
  · simp only [rem,intg,Pi.mul_apply,scaleInv,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_inv,add_comm]
    have hz : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hv : (vel b x:ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp [Complex.I_ne_zero]
    ring

lemma CBounds (hT : 0 < T) (hμ : 0 < μ) {x : ℝ} (ha : |A x| ≤ B) (hv : μ ≤ |vel b x|) :
    ‖prim A b T x‖ ≤ B/(T*μ) := by
  have hB := (abs_nonneg _).trans ha
  rw [prim,norm_mul,wav,osc_norm,mul_one,norm_div,norm_mul,norm_I,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hT,abs_mul,scaleInv,abs_inv]
  calc
    _ ≤ (B*μ⁻¹)/T := div_le_div_of_nonneg_right
      (mul_le_mul ha ((inv_le_inv₀ (hμ.trans_le hv) hμ).mpr hv)
        (by positivity) hB) hT.le
    _ = _ := by ring
  
lemma rem_bd (hT : 0 < T) (hμ : 0 < μ) {x : ℝ} (hx : 0 < x)
    (ha : |A x| ≤ B) (ha' : |A' x| ≤ D) (hv : μ ≤ |vel b x|) :
    ‖rem A A' b T x‖ ≤ (D/μ+B*vd b x)/T := by
  have hB := (abs_nonneg _).trans ha
  have hD := (abs_nonneg _).trans ha'
  have hp : 0 ≤ vd b x := by unfold vd; positivity
  rw [rem,norm_mul,wav,osc_norm,mul_one,norm_div,norm_mul,norm_I,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg hp,scaleInv,abs_inv,div_eq_mul_inv]
  exact add_le_add (mul_le_mul ha' ((inv_le_inv₀ (hμ.trans_le hv) hμ).mpr hv)
    (by positivity) hD) (mul_le_mul_of_nonneg_right ha hp)

lemma vd_int (hl : 0 < l) (hr : l ≤ r) (hμ : 0 < μ)
    (hv : ∀ x ∈ Icc l r, μ ≤ |vel b x|) :
    (∫ x in l..r, vd b x) ≤ 2/μ := by
  have hn (x : ℝ) (hx : x ∈ uIcc l r) : vel b x ≠ 0 :=
    abs_pos.mp (hμ.trans_le (hv x (by simpa only [uIcc_of_le hr] using hx)))
  have hA (x : ℝ) (hx : x ∈ uIcc l r) : HasDerivAt (fun x => -scaleInv b x) (vd b x) x := by
    simpa only [neg_neg] using! (scaleInv_der b
      (hl.trans_le (show l ≤ x from (by simpa only [uIcc_of_le hr] using hx : x ∈ Icc l r).1))
      (hn x hx)).neg
  have hxpos (x : ℝ) (hx : x ∈ uIcc l r) : 0 < x :=
    hl.trans_le (show l ≤ x from (by simpa only [uIcc_of_le hr] using hx : x ∈ Icc l r).1)
  have hvcts : ContinuousOn (vel b) (uIcc l r) :=
    (Real.continuousOn_log.mono (fun x hx => (hxpos x hx).ne')).sub continuousOn_const
  have hc : ContinuousOn (vd b) (uIcc l r) := by
    unfold vd
    exact (continuousOn_id.inv₀ (fun x hx => (hxpos x hx).ne')).div
      (hvcts.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))
  rw [integral_eq_sub_of_hasDerivAt hA (hc.intervalIntegrable)]
  have ha (x : ℝ) (hx : x ∈ Icc l r) : |scaleInv b x| ≤ 1/μ := by
    rw [scaleInv,abs_inv,one_div]
    exact (inv_le_inv₀ (hμ.trans_le (hv x hx)) hμ).mpr (hv x hx)
  have h1 := ha l ⟨le_rfl,hr⟩
  have h2 := ha r ⟨hr,le_rfl⟩
  rw [abs_le] at h1 h2
  linarith [h1.2,h2.1, show 2/μ=2*(1/μ) by ring]

lemma nonstat (hb : 0 < b) (hl : 0 < l) (hlr : l ≤ r) (hT : 0 < T) (hμ : 0 < μ)
    (hA : ∀ x ∈ Icc l r, HasDerivAt A (A' x) x) (hA' : ContinuousOn A' (Icc l r))
    (hB : ∀ x ∈ Icc l r, |A x| ≤ B) (hD : ∀ x ∈ Icc l r, |A' x| ≤ D)
    (hv : ∀ x ∈ Icc l r, μ ≤ |vel b x|) :
    ‖∫ x in l..r, intg A b T x‖ ≤ (4*B+(r-l)*D)/(T*μ) := by
  have hpos (x : ℝ) (hx : x ∈ Icc l r) : 0 < x := hl.trans_le hx.1
  have hn (x : ℝ) (hx : x ∈ Icc l r) : vel b x ≠ 0 :=
    abs_pos.mp (hμ.trans_le (hv x hx))
  have hB0 := (abs_nonneg _).trans (hB l ⟨le_rfl,hlr⟩)
  have hD0 := (abs_nonneg _).trans (hD l ⟨le_rfl,hlr⟩)
  have hAc : ContinuousOn A (Icc l r) :=
    fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hW : ContinuousOn (wav b T) (Icc l r) :=
    fun x hx => (wav_der hb T (hpos x hx)).continuousAt.continuousWithinAt
  have hV : ContinuousOn (vel b) (Icc l r) :=
    (Real.continuousOn_log.mono (fun x hx => (hpos x hx).ne')).sub continuousOn_const
  have hVd : ContinuousOn (vd b) (Icc l r) :=
    (continuousOn_id.inv₀ (fun x hx => (hpos x hx).ne')).div (hV.pow 2)
      (fun x hx => pow_ne_zero _ (hn x hx))
  have hGc : ContinuousOn (intg A b T) (Icc l r) :=
    (continuous_ofReal.comp_continuousOn hAc).mul hW
  have hRc : ContinuousOn (rem A A' b T) (Icc l r) :=
    (((continuous_ofReal.comp_continuousOn
      ((hA'.mul (hV.inv₀ hn)).sub (hAc.mul hVd))).div_const _).mul hW)
  have hiG : IntervalIntegrable (intg A b T) volume l r :=
    hGc.intervalIntegrable_of_Icc hlr
  have hiR : IntervalIntegrable (rem A A' b T) volume l r :=
    hRc.intervalIntegrable_of_Icc hlr
  have hmain := integral_eq_sub_of_hasDerivAt (a:=l) (b:=r)
    (f:=prim A b T) (f':=fun x => rem A A' b T x+intg A b T x)
    (fun x hx => by
      have he : x ∈ Icc l r := by simpa only [uIcc_of_le hlr] using hx
      exact prim_der hT hb (hpos x he) (hn x he) (hA x he)) (hiR.add hiG)
  rw [intervalIntegral.integral_add hiR hiG] at hmain
  have hI : (∫ x in l..r, intg A b T x) =
      prim A b T r-prim A b T l-(∫ x in l..r, rem A A' b T x) := by rw [← hmain]; ring
  have henv : IntervalIntegrable (fun x : ℝ => (D/μ+B*vd b x)/T) volume l r :=
    ((continuousOn_const.add (continuousOn_const.mul hVd)).div_const _).intervalIntegrable_of_Icc hlr
  have hrem : ‖∫ x in l..r, rem A A' b T x‖ ≤ ((r-l)*(D/μ)+B*(2/μ))/T := by
    apply (intervalIntegral.norm_integral_le_integral_norm hlr).trans
    apply (intervalIntegral.integral_mono_on hlr hiR.norm henv
      (fun x hx => rem_bd hT hμ (hpos x hx) (hB x hx) (hD x hx) (hv x hx))).trans
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      (intervalIntegrable_const) ((hVd.intervalIntegrable_of_Icc hlr).const_mul B),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (vd_int hl hlr hμ hv) hB0)) hT.le
  rw [hI]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  exact (add_le_add (add_le_add
    (CBounds hT hμ (hB r ⟨hlr,le_rfl⟩) (hv r ⟨hlr,le_rfl⟩))
    (CBounds hT hμ (hB l ⟨le_rfl,hlr⟩) (hv l ⟨le_rfl,hlr⟩))) hrem).trans (le_of_eq (by ring))

end GramSum
end

/- Fresnel normalization developed for the team's AM127 proof. -/
namespace GramFresnel
open Complex Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section

def gauss (b : ℂ) (x : ℝ) : ℂ := Complex.exp (-b*(x:ℂ)^2)
def gaussPrim (b : ℂ) (x : ℝ) : ℂ := gauss b x / (-2*b*(x:ℂ))
def gaussErr (b : ℂ) (x : ℝ) : ℂ := gauss b x / (2*b*(x:ℂ)^2)

theorem gauss_deriv (b : ℂ) (x : ℝ) :
    HasDerivAt (gauss b) ((-b*(2*(x:ℂ)))*gauss b x) x := by
  have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hh := ((hx.pow 2).const_mul (-b)).cexp
  convert hh using 1
  · rfl
  · simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,gauss]
    ring

theorem gaussPrim_deriv {b : ℂ} (hb : b ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (gaussPrim b) (gauss b x + gaussErr b x) x := by
  have hX : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hX' := hX.const_mul (-2*b)
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hD : -2*b*(x:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hx'
  have hd := (gauss_deriv b x).div hX' hD
  convert hd using 1
  · rfl
  · unfold gaussErr
    field_simp [hb,hx']
    ring

theorem gauss_cont (b : ℂ) : Continuous (gauss b) := by
  unfold gauss
  fun_prop

theorem gauss_norm_le_one {b : ℂ} (h : 0 ≤ b.re) (x : ℝ) : ‖gauss b x‖ ≤ 1 := by
  rw [gauss,Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.neg_re,←Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _)

theorem gaussPrim_norm {b : ℂ} (hb : 1/4 ≤ ‖b‖) (h : 0 ≤ b.re) {x : ℝ}
    (hx : 0 < x) : ‖gaussPrim b x‖ ≤ 2/x := by
  have hb0 : 0 < ‖b‖ := by linarith
  rw [gaussPrim,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx]
  calc
    _ ≤ 1/(2*‖b‖*x) := div_le_div_of_nonneg_right (gauss_norm_le_one h x) (by positivity)
    _ ≤ 2/x := by
      apply (div_le_div_iff₀ (show 0 < 2*‖b‖*x by positivity) hx).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hb hx.le]

theorem gaussErr_norm {b : ℂ} (hb : 1/4 ≤ ‖b‖) (h : 0 ≤ b.re) {x : ℝ}
    (hx : 0 < x) : ‖gaussErr b x‖ ≤ 2/x^2 := by
  have hb0 : 0 < ‖b‖ := by linarith
  rw [gaussErr,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx]
  calc
    _ ≤ 1/(2*‖b‖*x^2) := div_le_div_of_nonneg_right (gauss_norm_le_one h x) (by positivity)
    _ ≤ 2/x^2 := by
      apply (div_le_div_iff₀ (show 0 < 2*‖b‖*x^2 by positivity) (sq_pos_of_pos hx)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg x)]

theorem tail_integral {b : ℂ} (hb : 1/4 ≤ ‖b‖) (h : 0 ≤ b.re) {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) :
    ‖∫ x in a..c, gauss b x‖ ≤ 6/a := by
  have hb0 : b ≠ 0 := by
    intro hz
    simp [hz] at hb
    linarith
  have hc : 0 < c := ha.trans_le hac
  have hcont : ContinuousOn (gaussErr b) (uIcc a c) := by
    apply (gauss_cont b).continuousOn.div
    · exact (continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousOn
    · intro x hx
      rw [uIcc_of_le hac] at hx
      exact mul_ne_zero (mul_ne_zero (by norm_num) hb0)
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ha.trans_le hx.1).ne'))
  have hInt : IntervalIntegrable (gaussErr b) volume a c := hcont.intervalIntegrable
  have hG : IntervalIntegrable (gauss b) volume a c := (gauss_cont b).intervalIntegrable a c
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => by rw [uIcc_of_le hac] at hx; exact gaussPrim_deriv hb0 (ha.trans_le hx.1).ne') (hG.add hInt)
  rw [intervalIntegral.integral_add hG hInt] at he
  have hrepr : (∫ x in a..c, gauss b x) = gaussPrim b c - gaussPrim b a - ∫ x in a..c, gaussErr b x :=
    eq_sub_of_add_eq he
  have hInv : IntervalIntegrable (fun x : ℝ => 2/x^2) volume a c := by
    have hg : ContinuousOn (fun x : ℝ => x^2) (uIcc a c) :=
      (continuous_id.pow 2).continuousOn
    exact (continuousOn_const.div hg (fun x hx =>
      pow_ne_zero _ (ha.trans_le (mem_Icc.mp (uIcc_of_le hac ▸ hx)).1).ne')).intervalIntegrable
  have hv : (∫ x in a..c, (2:ℝ)/x^2) = 2/a-2/c := by
    have hder (x : ℝ) (hx : x ∈ uIcc a c) :
        HasDerivAt (fun y : ℝ => -2/y) (2/x^2) x := by
      rw [uIcc_of_le hac] at hx
      have hx0 := (ha.trans_le hx.1).ne'
      simpa only [div_eq_mul_inv,neg_mul_neg] using (hasDerivAt_inv hx0).const_mul (-2:ℝ)
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInv using 1
    ring
  have hE : ‖∫ x in a..c, gaussErr b x‖ ≤ 2/a-2/c := by
    rw [←hv]
    apply intervalIntegral.norm_integral_le_of_norm_le hac _ hInv
    filter_upwards [] with x hx
    exact gaussErr_norm hb h (ha.trans_le hx.1.le)
  rw [hrepr]
  calc
    _ ≤ ‖gaussPrim b c‖ + ‖gaussPrim b a‖ + ‖∫ x in a..c, gaussErr b x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
    _ ≤ 2/c + 2/a + (2/a-2/c) :=
      by exact add_le_add (add_le_add (gaussPrim_norm hb h hc) (gaussPrim_norm hb h ha)) hE
    _ = 4/a := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) ha.le

end
end GramFresnel

namespace GramFresnel
open Complex Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section

def damp (a : ℝ) : ℂ := (a:ℂ) - Complex.I/4

def gaussianValue (a : ℝ) : ℂ := ((Real.pi:ℂ)/damp a)^(1/2:ℂ)/2

def fresnelValue : ℂ := (Real.sqrt Real.pi:ℂ)*Complex.exp (Complex.I*(Real.pi/4:ℝ))

theorem damp_re (a : ℝ) : (damp a).re = a := by norm_num [damp,Complex.div_re]

theorem damp_im (a : ℝ) : (damp a).im = -1/4 := by norm_num [damp,Complex.div_im]

theorem damp_norm (a : ℝ) : 1/4 ≤ ‖damp a‖ := by
  have h := Complex.abs_im_le_norm (damp a)
  simpa only [damp_im,show |(-1:ℝ)/4|=1/4 by norm_num] using h

theorem damp_diff {a x : ℝ} (ha : 0 ≤ a) :
    ‖gauss (damp 0) x - gauss (damp a) x‖ ≤ a*x^2 := by
  have he : gauss (damp a) x = gauss (damp 0) x * Complex.exp ((-a*x^2:ℝ):ℂ) := by
    unfold gauss
    rw [←Complex.exp_add]
    congr 1
    unfold damp
    push_cast
    ring
  have h1 : ‖gauss (damp 0) x‖ = 1 := by
    rw [gauss,Complex.norm_exp,←Complex.ofReal_pow,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,damp_re,neg_zero,zero_mul,Real.exp_zero]
  rw [he]
  have hf : gauss (damp 0) x - gauss (damp 0) x * Complex.exp ((-a*x^2:ℝ):ℂ) =
      gauss (damp 0) x * (1-Complex.exp ((-a*x^2:ℝ):ℂ)) := by ring
  rw [hf,norm_mul,h1,one_mul,←Complex.ofReal_exp,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h2 : 0 ≤ 1 - Real.exp (-a*x^2) := by
    have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg x))
    linarith
  rw [abs_of_nonneg h2]
  linarith only [Real.add_one_le_exp (-a*x^2)]

theorem damp_diff_int {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    ‖(∫ x in (0:ℝ)..R, gauss (damp 0) x) -
       (∫ x in (0:ℝ)..R, gauss (damp a) x)‖ ≤ a*R^3 := by
  rw [←intervalIntegral.integral_sub ((gauss_cont _).intervalIntegrable _ _) ((gauss_cont _).intervalIntegrable _ _)]
  have he : ‖∫ x in (0:ℝ)..R, gauss (damp 0) x - gauss (damp a) x‖ ≤
      ∫ x in (0:ℝ)..R, a*R^2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hR ?_ intervalIntegrable_const
    filter_upwards [] with x hx
    exact (damp_diff ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 _) ha)
  rw [intervalIntegral.integral_const] at he
  convert he using 1
  simp
  ring

theorem tail_to_infty {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖∫ x in Ioi R, gauss (damp a) x‖ ≤ 6/R := by
  have hi : Integrable (gauss (damp a)) := integrable_cexp_neg_mul_sq (by rwa [damp_re])
  have ht := (intervalIntegral_tendsto_integral_Ioi R hi.integrableOn tendsto_id).norm
  apply le_of_tendsto ht
  exact eventually_atTop.mpr ⟨R,fun c hc => tail_integral (damp_norm _) (by rw [damp_re]; exact ha.le) hR hc⟩

theorem gaussianValue_close {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖(∫ x in (0:ℝ)..R, gauss (damp a) x) - gaussianValue a‖ ≤ 6/R := by
  have hd : 0 < (damp a).re := by rwa [damp_re]
  have hi : Integrable (gauss (damp a)) := integrable_cexp_neg_mul_sq hd
  have he : (∫ x in Ioi (0:ℝ), gauss (damp a) x) =
      (∫ x in (0:ℝ)..R, gauss (damp a) x) + ∫ x in Ioi R, gauss (damp a) x := by
    rw [intervalIntegral.integral_of_le hR.le,←Set.Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have hf : (∫ x in Ioi (0:ℝ), gauss (damp a) x) = gaussianValue a :=
    integral_gaussian_complex_Ioi hd
  rw [←hf,he]
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  exact tail_to_infty ha hR

theorem right_gaussianValue : ContinuousAt gaussianValue 0 := by
  have hc : Continuous (fun a : ℝ => damp a) := by unfold damp; fun_prop
  have hn : damp 0 ≠ 0 := by
    intro hz
    have hi := damp_im 0
    rw [hz,Complex.zero_im] at hi
    norm_num at hi
  have hquot : ContinuousAt (fun a : ℝ => (Real.pi:ℂ)/damp a) 0 :=
    continuousAt_const.div hc.continuousAt hn
  have he : (Real.pi:ℂ)/damp 0 = ((4*Real.pi:ℝ):ℂ)*Complex.I := by
    unfold damp
    push_cast
    field_simp
    simp
  have hs : (Real.pi:ℂ)/damp 0 ∈ Complex.slitPlane := by
    rw [he,Complex.mem_slitPlane_iff]
    simp
  have hcip : ContinuousAt (fun z : ℂ => z ^ (1/2:ℂ)) ((Real.pi:ℂ)/damp 0) :=
    continuousAt_cpow_const hs
  have hc2 : ContinuousAt ((fun z : ℂ => z^(1/2:ℂ)) ∘
      (fun a : ℝ => (Real.pi:ℂ)/damp a)) 0 := ContinuousAt.comp hcip hquot
  change ContinuousAt (fun a : ℝ => ((Real.pi:ℂ)/damp a)^(1/2:ℂ)) 0 at hc2
  exact hc2.div_const 2

theorem gaussianValue_zero : gaussianValue 0 = fresnelValue := by
  have he : (Real.pi:ℂ)/damp 0 = ((4*Real.pi:ℝ):ℂ)*Complex.I := by
    unfold damp
    push_cast
    field_simp
    simp
  have h0 : 0 < 4*Real.pi := by positivity
  have hN : (((4*Real.pi:ℝ):ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne') Complex.I_ne_zero
  rw [gaussianValue,fresnelValue,he,Complex.cpow_def_of_ne_zero hN,
    mul_comm (((4*Real.pi:ℝ):ℂ)) Complex.I,Complex.log_mul_ofReal _ h0 Complex.I Complex.I_ne_zero,
    Complex.log_I]
  have hmul : ((Real.log (4*Real.pi):ℝ):ℂ) / 2 = (Real.log (Real.sqrt (4*Real.pi)):ℝ) := by
    rw [Real.log_sqrt h0.le]
    push_cast
    ring
  have hh : (((Real.log (4*Real.pi):ℝ):ℂ) + (Real.pi:ℂ)/2*Complex.I)*(1/2:ℂ) =
      ((Real.log (Real.sqrt (4*Real.pi)):ℝ):ℂ) + Complex.I*(Real.pi/4:ℝ) := by
    rw [←hmul]
    push_cast
    ring
  rw [hh,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (Real.sqrt_pos.mpr h0)]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), (show Real.sqrt 4=2 by
    rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)])]
  push_cast
  ring

theorem fresnel_half :
    Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, gauss (damp 0) x) atTop (𝓝 fresnelValue) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R : ℝ := max 1 (48/ε)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have htail : 6/R ≤ ε/8 := by
    apply (div_le_iff₀ hR).mpr
    have hq := (div_le_iff₀ hε).mp (le_max_right (1:ℝ) (48/ε))
    change 48 ≤ R*ε at hq
    nlinarith only [hq]
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧
      ‖gaussianValue a-fresnelValue‖ < ε/4 ∧ a*R^3 < ε/4 := by
    have ht : Tendsto gaussianValue (𝓝[>] (0:ℝ)) (𝓝 (gaussianValue 0)) :=
      right_gaussianValue.mono_left nhdsWithin_le_nhds
    rw [gaussianValue_zero] at ht
    have h1 := (Metric.tendsto_nhds.mp ht) (ε/4) (by positivity)
    have hc0 : ContinuousAt (fun a : ℝ => a*R^3) 0 := continuousAt_id.mul_const _
    have hc : Tendsto (fun a : ℝ => a*R^3) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
      simpa using hc0.mono_left nhdsWithin_le_nhds
    have h2 := hc.eventually (Iio_mem_nhds (show 0 < ε/4 by positivity))
    filter_upwards [self_mem_nhdsWithin,h1,h2] with a ha h1a h2a
    exact ⟨ha,by simpa only [dist_eq_norm] using h1a,h2a⟩
  obtain ⟨a,ha,h1,h2⟩ := hsmall.exists
  apply eventually_atTop.mpr
  refine ⟨R,fun S hS => ?_⟩
  have hAdd := (intervalIntegral.integral_add_adjacent_intervals
    ((gauss_cont (damp 0)).intervalIntegrable 0 R) ((gauss_cont (damp 0)).intervalIntegrable R S) :
    (∫ t in (0:ℝ)..R, gauss (damp 0) t) + (∫ t in R..S, gauss (damp 0) t) =
      ∫ t in (0:ℝ)..S, gauss (damp 0) t)
  let a₀ := ∫ t in (0:ℝ)..R, gauss (damp 0) t
  let a₁ := ∫ t in (0:ℝ)..R, gauss (damp a) t
  let b := ∫ t in R..S, gauss (damp 0) t
  have ht1 : ‖b‖ ≤ 6/R := tail_integral (damp_norm _) (by norm_num [damp_re]) hR hS
  have ht2 : ‖a₀-a₁‖ ≤ a*R^3 := damp_diff_int ha.le hR.le
  have ht3 : ‖a₁-gaussianValue a‖ ≤ 6/R := gaussianValue_close ha hR
  rw [dist_eq_norm,←hAdd]
  change ‖a₀+b-fresnelValue‖ < ε
  rw [show a₀+b-fresnelValue = b+(a₀-a₁)+(a₁-gaussianValue a)+(gaussianValue a-fresnelValue) by ring]
  have h4 := (norm_add_le (b+(a₀-a₁)+(a₁-gaussianValue a)) (gaussianValue a-fresnelValue)).trans
    (add_le_add (norm_add_le _ _) (le_refl _))
  have h3 := add_le_add (norm_add_le b (a₀-a₁)) (le_refl ‖a₁-gaussianValue a‖)
  refine lt_of_le_of_lt (h4.trans (add_le_add h3 (le_refl _))) ?_
  calc
    _ ≤ ε/8 + ε/4 + ε/8 + ε/4 :=
      by exact add_le_add (add_le_add (add_le_add (ht1.trans htail) (ht2.trans h2.le)) (ht3.trans htail)) h1.le
    _ < ε := by linarith

end
end GramFresnel

noncomputable section
namespace GramSum
open Complex Filter MeasureTheory Set
open scoped Topology

def quadr (b x : ℝ) := osc (x^2/(2*b))
def rate (b : ℝ) := Real.sqrt (2/b)
def fmain (b : ℝ) := (2/(rate b:ℂ))*GramFresnel.fresnelValue

lemma rate_pos {b : ℝ} (hb : 0 < b) : 0 < rate b := Real.sqrt_pos.mpr (by positivity)

lemma sqrtfour : Real.sqrt (4:ℝ)=2 := by
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]

lemma rate_low {b : ℝ} (hb : 0 < b) (h4 : b ≤ 4) : 1/2 ≤ rate b := by
  calc (1/2:ℝ) = Real.sqrt (1/4) := by norm_num [Real.sqrt_div,sqrtfour]
    _ ≤ _ := Real.sqrt_le_sqrt ((le_div_iff₀ hb).mpr (by linarith))

lemma quadr_gauss {b : ℝ} (hb : 0 < b) (x : ℝ) :
    quadr b x = GramFresnel.gauss (GramFresnel.damp 0) (rate b*x) := by
  have h2 : rate b^2 = 2/b := Real.sq_sqrt (by positivity)
  have he : (rate b:ℂ)^2 = 2/(b:ℂ) := by exact_mod_cast h2
  rw [quadr,osc,GramFresnel.gauss,GramFresnel.damp]
  congr 1
  push_cast
  rw [zero_sub,neg_neg,mul_pow,he]
  ring

lemma half_error {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0:ℝ)..R, GramFresnel.gauss (GramFresnel.damp 0) x)-GramFresnel.fresnelValue‖ ≤ 6/R := by
  have hT := ((tendsto_const_nhds (x:=∫ x in (0:ℝ)..R, GramFresnel.gauss (GramFresnel.damp 0) x)).sub
    GramFresnel.fresnel_half).norm
  apply le_of_tendsto hT
  filter_upwards [eventually_ge_atTop R] with S hS
  have ha := GramFresnel.gauss_cont (GramFresnel.damp 0)
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (ha.intervalIntegrable (μ:=volume) 0 R) (ha.intervalIntegrable (μ:=volume) R S)
  have he : (∫ x in (0:ℝ)..R, GramFresnel.gauss (GramFresnel.damp 0) x) -
      (∫ x in (0:ℝ)..S, GramFresnel.gauss (GramFresnel.damp 0) x) =
      -(∫ x in R..S, GramFresnel.gauss (GramFresnel.damp 0) x) := by rw [← hh]; ring
  rw [he,norm_neg]
  exact GramFresnel.tail_integral (GramFresnel.damp_norm 0) (by rw [GramFresnel.damp_re]) hR hS

lemma quadr_cts (b : ℝ) : Continuous (quadr b) := by unfold quadr osc; fun_prop

lemma quadr_int {b R : ℝ} (hb : 0 < b) :
    (∫ x in -R..R, quadr b x) = (2/(rate b:ℂ)) *
      (∫ x in 0..(rate b*R), GramFresnel.gauss (GramFresnel.damp 0) x) := by
  have he (x : ℝ) : quadr b (-x) = quadr b x := by simp [quadr]
  have hh : (∫ x in -R..0, quadr b x) = ∫ x in 0..R, quadr b x := by
    have hg := intervalIntegral.integral_comp_neg (quadr b) (a:=0) (b:=R)
    simpa only [he,neg_zero] using hg.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals ((quadr_cts b).intervalIntegrable (-R) 0)
    ((quadr_cts b).intervalIntegrable 0 R),hh]
  simp_rw [quadr_gauss hb]
  rw [intervalIntegral.integral_comp_mul_left _ (rate_pos hb).ne',mul_zero]
  simp only [real_smul,ofReal_inv]
  ring

lemma quadr_err {b R : ℝ} (hb : 0 < b) (h4 : b ≤ 4) (hR : 0 < R) :
    ‖(∫ x in -R..R, quadr b x)-fmain b‖ ≤ 48/R := by
  have hp := rate_pos hb
  have hh := half_error (mul_pos hp hR)
  rw [quadr_int hb,fmain,← mul_sub,norm_mul,norm_div,norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  have he : (1/4:ℝ) ≤ (rate b)^2 := by nlinarith [rate_low hb h4]
  rw [show 2/rate b*(6/(rate b*R)) = 12/(rate b^2*R) by ring]
  rw [div_le_div_iff₀ (by positivity) hR]
  nlinarith only [mul_le_mul_of_nonneg_right he hR.le]

lemma fmain_eq {b : ℝ} (hb : 0 < b) :
    fmain b = (Real.sqrt (2*Real.pi*b):ℂ)*osc (Real.pi/4) := by
  have hp := rate_pos hb
  have hh : Real.sqrt (2*b)*rate b = 2 := by
    unfold rate
    rw [← Real.sqrt_mul (by positivity),show 2*b*(2/b)=4 by field_simp; ring,sqrtfour]
  have he : 2/rate b = Real.sqrt (2*b) := (div_eq_iff hp.ne').mpr hh.symm
  rw [fmain,GramFresnel.fresnelValue,← ofReal_ofNat,← ofReal_div,he,osc,mul_comm I,
    ← mul_assoc,← ofReal_mul,← Real.sqrt_mul (by positivity)]
  congr 2
  ring

end GramSum
end

noncomputable section
namespace GramSum
open Complex MeasureTheory Set intervalIntegral

def scale (T : ℝ) := Real.sqrt T
def radius (T R : ℝ) := R/scale T
def step (b T s : ℝ) := b+s/scale T
def ncost (R : ℝ) := ampD*R+32*R^3

lemma scale_pos {T : ℝ} (hT : 0 < T) : 0 < scale T := Real.sqrt_pos.mpr hT
lemma scale_sq {T : ℝ} (hT : 0 ≤ T) : scale T^2=T := Real.sq_sqrt hT

lemma scale_int (f : ℝ → ℂ) {b T R : ℝ} (hT : 0 < T) :
    (scale T:ℂ)*(∫ x in b-radius T R..b+radius T R, f x) =
      ∫ s in -R..R, f (step b T s) := by
  have hp := scale_pos hT
  simp only [step,div_eq_mul_inv,add_comm b,mul_comm _ (scale T)⁻¹]
  rw [intervalIntegral.integral_comp_mul_add f (inv_ne_zero hp.ne') b,inv_inv,
    Complex.real_smul]
  congr 1
  unfold radius
  congr 2 <;> ring

lemma amp_lip (x y : ℝ) : |amp x-amp y| ≤ ampD*|x-y| :=
  mvt (f':=damp) (fun z _ => amp_der z) (fun z _ => damp_bd z)

lemma near_scale {b T R s : ℝ} (hT : 0 < T)
    (hb : 1/2 ≤ b) (hh : radius T R ≤ 1/4) (hs : s ∈ Icc (-R) R) :
    ‖intg amp b T (step b T s)-(amp b:ℂ)*quadr b s‖ ≤ ncost R/scale T := by
  have hp := scale_pos hT
  have hbp : 0 < b := by linarith
  have hx : |step b T s-b| ≤ radius T R := by
    rw [step,add_sub_cancel_left,abs_div,abs_of_pos hp,radius]
    exact div_le_div_of_nonneg_right (abs_le.mpr hs) hp.le
  have hx0 : 1/4 ≤ step b T s := by
    linarith [(abs_le.mp hx).1]
  have he : T*par b (step b T s) = s^2/(2*b) := by
    rw [par,step,add_sub_cancel_left,div_pow,scale_sq hT.le]
    field_simp
  have herr : |T*phase b (step b T s)-s^2/(2*b)| ≤ 16*R^3/scale T := by
    rw [← he,← mul_sub,abs_mul,abs_of_pos hT]
    have h := mul_le_mul_of_nonneg_left (phase_err (by linarith : 1/4 ≤ b) hx0) hT.le
    apply h.trans
    calc
      _ ≤ T*(16*radius T R^3) := by gcongr
      _ = _ := by
        rw [radius,div_pow,show scale T^3=T*scale T by rw [pow_succ,scale_sq hT.le]]
        field_simp
  rw [intg,wav,quadr]
  rw [show (amp (step b T s):ℂ)*osc (T*phase b (step b T s)) -
      (amp b:ℂ)*osc (s^2/(2*b)) =
      ((amp (step b T s):ℂ)-amp b)*osc (T*phase b (step b T s)) +
        (amp b:ℂ)*(osc (T*phase b (step b T s))-osc (s^2/(2*b))) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,osc_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have h1 := (amp_lip _ _).trans (mul_le_mul_of_nonneg_left hx (by unfold ampD; positivity))
  have h2 := (osc_lipschitz (T*phase b (step b T s)) (s^2/(2*b))).trans herr
  apply (add_le_add h1 (mul_le_mul (amp_bd b) h2 (norm_nonneg _) (by norm_num))).trans
  exact le_of_eq (by unfold radius ncost; ring)

lemma near_int {b T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hb : 1/2 ≤ b)
    (hh : radius T R ≤ 1/4) :
    ‖(scale T:ℂ)*(∫ x in b-radius T R..b+radius T R, intg amp b T x) -
      (amp b:ℂ)*(∫ s in -R..R, quadr b s)‖ ≤ 2*R*(ncost R/scale T) := by
  have h₀ : (-R:ℝ) ≤ R := by linarith
  have hp := scale_pos hT
  have hb0 : 0 < b := by linarith
  have hpos (s : ℝ) (hs : s ∈ Icc (-R) R) : 0 < step b T s := by
    have hd : -radius T R ≤ s/scale T := by
      rw [radius,← neg_div]
      exact div_le_div_of_nonneg_right hs.1 hp.le
    unfold step
    linarith
  have hstep : Continuous (step b T) := by unfold step; fun_prop
  have hc : Continuous amp := continuous_iff_continuousAt.mpr (fun x => (amp_der x).continuousAt)
  have hw : ContinuousOn (fun s => wav b T (step b T s)) (Icc (-R) R) :=
    fun s hs => ((wav_der hb0 T (hpos s hs)).continuousAt.comp hstep.continuousAt).continuousWithinAt
  have hA : ContinuousOn (fun s => intg amp b T (step b T s)) (Icc (-R) R) :=
    (continuous_ofReal.comp (hc.comp hstep)).continuousOn.mul hw
  have hB : Continuous (fun s => (amp b:ℂ)*quadr b s) := continuous_const.mul (quadr_cts b)
  rw [scale_int _ hT,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hA.intervalIntegrable_of_Icc h₀) (hB.intervalIntegrable _ _)]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=-R) (b:=R)
    (f:=fun x => intg amp b T (step b T x) - (amp b:ℂ)*quadr b x)
    (C:=ncost R/scale T) (fun x hx => near_scale hT hb hh
      (Ioc_subset_Icc_self (by simpa only [uIoc_of_le h₀] using hx)))
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at he
  exact he.trans (le_of_eq (by ring))

end GramSum
end

noncomputable section
namespace GramSum
open Set Complex MeasureTheory Filter intervalIntegral
open scoped Topology

variable {T b R l r μ : ℝ}

def stationary (b T : ℝ) := ∫ x in (1:ℝ)..2, intg amp b T x
def farD := 5*(8+5*ampD)

lemma ampD_pos : 0 < ampD := by unfold ampD; positivity
lemma farD_pos : 0 < farD := by unfold farD; positivity [ampD_pos]

lemma amp_cont : Continuous amp :=
  continuous_iff_continuousAt.mpr (fun x => (amp_der x).continuousAt)

lemma waved_cont (hb : 0 < b) (hl : 0 < l) :
    ContinuousOn (intg amp b T) (Icc l r) := by
  have h : ContinuousOn (wav b T) (Icc l r) :=
    fun x hx => (wav_der hb T (hl.trans_le hx.1)).continuousAt.continuousWithinAt
  exact (continuous_ofReal.comp amp_cont).continuousOn.mul h

lemma waveInt (hb : 0 < b) (hl : 0 < l) (hr : l ≤ r) :
    IntervalIntegrable (intg amp b T) volume l r :=
  (waved_cont hb hl).intervalIntegrable_of_Icc hr

lemma stationary_eq (hb : 0 < b) :
    stationary b T = ∫ x in (1/4:ℝ)..5, intg amp b T x := by
  have hleft : (∫ x in (1/4:ℝ)..1, intg amp b T x) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) (fun x hx => by
      have hh := (by simpa only [uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1)] using hx : x ∈ Icc (1/4:ℝ) 1).2
      rw [intg,amp_support (fun h => not_lt_of_ge hh h.1),ofReal_zero,zero_mul])]
    exact intervalIntegral.integral_zero
  have hright : (∫ x in (2:ℝ)..5, intg amp b T x) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) (fun x hx => by
      have hh := (by simpa only [uIcc_of_le (by norm_num : (2:ℝ) ≤ 5)] using hx : x ∈ Icc (2:ℝ) 5).1
      rw [intg,amp_support (fun h => not_lt_of_ge hh h.2),ofReal_zero,zero_mul])]
    exact intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (waveInt hb (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) ≤ 2))
    (waveInt hb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤5)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (waveInt hb (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)≤1))
      (waveInt hb (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤2)),
    hleft,hright,zero_add,add_zero,stationary]

lemma vel_lower {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (h5 : y ≤ 5) :
    (y-x)/5 ≤ Real.log y-Real.log x := by
  have hyp := hx.trans_le hy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hyp)
  rw [Real.log_div hx.ne' hyp.ne'] at h
  calc
    _ ≤ (y-x)/y := div_le_div_of_nonneg_left (sub_nonneg.mpr hy) hyp h5
    _ = 1-x/y := by rw [sub_div,div_self hyp.ne']
    _ ≤ _ := by linarith

lemma far_vel {x b : ℝ} (hx : x ∈ Icc (1/4:ℝ) 5) (hb : b ∈ Icc (1/2:ℝ) 4) :
    |x-b|/5 ≤ |vel b x| := by
  have hxp : 0 < x := by linarith [hx.1]
  have hbp : 0 < b := by linarith [hb.1]
  rcases le_or_gt b x with h|h
  · rw [vel,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hbp h))]
    exact vel_lower hbp h hx.2
  · rw [vel,abs_of_nonpos (sub_nonpos.mpr h.le),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxp h.le)),neg_sub,neg_sub]
    exact vel_lower hxp h.le (by linarith [hb.2])

lemma far_bound (hb : 0 < b) (hT : 0 < T) (hR : 0 < R) (hl : 0 < l) (hlr : l ≤ r)
    (hlen : r-l ≤ 5) (hv : ∀ x ∈ Icc l r, radius T R/5 ≤ |vel b x|) :
    ‖(scale T:ℂ)*(∫ x in l..r, intg amp b T x)‖ ≤ farD/R := by
  have hp := scale_pos hT
  have hrad : 0 < radius T R := by unfold radius; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (nonstat hb hl hlr hT (by positivity) (fun x _ => amp_der x)
    damp_cts.continuousOn (fun x _ => amp_bd x) (fun x _ => damp_bd x) hv) hp.le).trans
  calc
    _ ≤ scale T*((8+5*ampD)/(T*(radius T R/5))) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hlen ampD_pos.le]
    _ = _ := by
      rw [farD,radius]
      field_simp
      rw [scale_sq hT.le]
      ring

lemma stationary_est (hT : 0 < T) (hR : 0 < R) (hb : b ∈ Icc (1/2:ℝ) 4)
    (hh : radius T R ≤ 1/4) :
    ‖(scale T:ℂ)*stationary b T-(amp b:ℂ)*fmain b‖ ≤
      2*R*(ncost R/scale T)+(2*farD+96)/R := by
  have hp := scale_pos hT
  have hb0 : 0 < b := by linarith [hb.1]
  have hr : 0 < radius T R := by unfold radius; positivity
  have h1 : 1/4 ≤ b-radius T R := by linarith [hb.1]
  have h2 : b-radius T R ≤ b+radius T R := by linarith
  have h3 : b+radius T R ≤ 5 := by linarith [hb.2]
  have hl (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) (b-radius T R)) :
      radius T R/5 ≤ |vel b x| := by
    apply le_trans _ (far_vel ⟨hx.1,hx.2.trans (h2.trans h3)⟩ hb)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_of_nonpos (sub_nonpos.mpr (by linarith [hx.2] : x ≤ b))]
    linarith [hx.2]
  have hr' (x : ℝ) (hx : x ∈ Icc (b+radius T R) (5:ℝ)) :
      radius T R/5 ≤ |vel b x| := by
    apply le_trans _ (far_vel ⟨(h1.trans h2).trans hx.1,hx.2⟩ hb)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr (by linarith [hx.1] : b ≤ x))]
    linarith [hx.1]
  have hleft := far_bound hb0 hT hR (by norm_num : (0:ℝ)<1/4) h1
    (show b-radius T R-1/4 ≤ 5 by linarith [hb.2]) hl
  have hright := far_bound hb0 hT hR (show 0 < b+radius T R by positivity) h3
    (show 5-(b+radius T R) ≤ 5 by linarith) hr'
  let u := (scale T:ℂ)*(∫ x in (1/4:ℝ)..(b-radius T R), intg amp b T x)
  let v := (scale T:ℂ)*(∫ x in (b-radius T R)..(b+radius T R), intg amp b T x)
  let w' := (scale T:ℂ)*(∫ x in (b+radius T R)..5, intg amp b T x)
  let m := (amp b:ℂ)*(∫ x in -R..R, quadr b x)
  let n := (amp b:ℂ)*fmain b
  have hv : ‖v-m‖ ≤ 2*R*(ncost R/scale T) := near_int hT hR.le hb.1 hh
  have hn : ‖m-n‖ ≤ 96/R := by
    unfold m n
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (amp_bd b) (quadr_err hb0 hb.2 hR) (norm_nonneg _) (by norm_num)).trans
    exact le_of_eq (by ring)
  have hsplit : (scale T:ℂ)*stationary b T = u+v+w' := by
    rw [stationary_eq hb0,← intervalIntegral.integral_add_adjacent_intervals
      (waveInt hb0 (by norm_num : (0:ℝ)<1/4) (h1.trans h2))
      (waveInt hb0 (by positivity) h3),
      ← intervalIntegral.integral_add_adjacent_intervals
        (waveInt hb0 (by norm_num : (0:ℝ)<1/4) h1)
        (waveInt hb0 (by linarith) h2)]
    unfold u v w'
    ring
  rw [hsplit]
  change ‖u+v+w'-n‖ ≤ _
  rw [show u+v+w'-n = ((v-m)+(m-n))+(u+w') by ring]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hv hn))
    ((norm_add_le _ _).trans (add_le_add hleft hright)))).trans (le_of_eq (by ring))

end GramSum
end

noncomputable section
namespace GramSum
open Complex Set MeasureTheory Filter
open scoped Topology

def outsideC := (8+ampD)/Real.log 2

lemma outside_bd {b T : ℝ} (hb : 0 < b) (hT : 0 < T) (hb0 : b ∉ Icc (1/2:ℝ) 4) :
    ‖stationary b T‖ ≤ outsideC/T := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : Real.log 2 ≤ |vel b x| := by
    have hp : 0 < x := zero_lt_one.trans_le hx.1
    rcases le_or_gt (1/2:ℝ) b with h|h
    · have h4 : 4 < b := lt_of_not_ge fun h' => hb0 ⟨h,h'⟩
      have he : (2:ℝ) ≤ b/x := (le_div_iff₀ hp).mpr (by linarith [hx.2])
      have hd := Real.log_le_log (by norm_num : (0:ℝ)<2) he
      rw [Real.log_div hb.ne' hp.ne'] at hd
      exact hd.trans (by unfold vel; linarith [neg_abs_le (Real.log x-Real.log b)])
    · have he : (2:ℝ) ≤ x/b := (le_div_iff₀ hb).mpr (by linarith [hx.1])
      have hd := Real.log_le_log (by norm_num : (0:ℝ)<2) he
      rw [Real.log_div hp.ne' hb.ne'] at hd
      exact hd.trans (le_abs_self _)
  unfold stationary
  exact (nonstat hb zero_lt_one (by norm_num : (1:ℝ) ≤ 2) hT hl (fun x _ => amp_der x)
    damp_cts.continuousOn (fun x _ => amp_bd x) (fun x _ => damp_bd x) hv).trans
    (le_of_eq (by unfold outsideC; ring))

lemma stationary_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ T ≥ U, ∀ b ∈ Icc (1/2:ℝ) 4,
      ‖(scale T:ℂ)*stationary b T-(amp b:ℂ)*fmain b‖ ≤ ε := by
  let R := 1+2*(2*farD+96)/ε
  let Q := max 1 (max (4*R) (4*R*ncost R/ε))
  have hR : 0 < R := by unfold R; positivity [farD_pos]
  have hQ : 1 ≤ Q := le_max_left _ _
  refine ⟨Q^2,by nlinarith,fun T hT b hb => ?_⟩
  have hTp : 0 < T := by nlinarith
  have hs : Q ≤ scale T := (Real.le_sqrt (by linarith) hTp.le).mpr hT
  have hh : radius T R ≤ 1/4 := by
    rw [radius,div_le_iff₀ (scale_pos hTp)]
    have h := (le_max_left (4*R) (4*R*ncost R/ε)).trans ((le_max_right (1:ℝ) _).trans hs)
    linarith
  have hnear : 2*R*(ncost R/scale T) ≤ ε/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (scale_pos hTp)]
    have he := (le_max_right (4*R) (4*R*ncost R/ε)).trans ((le_max_right (1:ℝ) _).trans hs)
    have hf := (div_le_iff₀ hε).mp he
    linarith
  have hfar : (2*farD+96)/R ≤ ε/2 := by
    rw [div_le_iff₀ hR]
    have he : R*ε = ε+2*(2*farD+96) := by unfold R; field_simp
    nlinarith
  exact (stationary_est hTp hR hb hh).trans (by linarith)

end GramSum
end

noncomputable section
namespace GramSum
open Complex AnalyticNumberTheory.AnalyticTools.Gamma

def pt (s t : ℝ) : ℂ := (s:ℂ) + (t:ℂ)*Complex.I

def stExp (s t : ℝ) : ℂ :=
  let z := pt s t
  Complex.log z * (z-1/2) - z + stirlingRemainder z

theorem gamma_exp (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.Gamma (pt s t) = (Real.sqrt (2*Real.pi):ℂ) * Complex.exp (stExp s t) := by
  have hs := add_mul_I_mem_slitPlane s ht.ne'
  change pt s t ∈ Complex.slitPlane at hs
  rw [complex_gamma_eq_stirling hs,Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs),
      mul_assoc,←Complex.exp_add]
  congr 2
  unfold stExp
  ring

theorem log_norm_bounds (s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log ‖pt s t‖ - Real.log t ∧
    Real.log ‖pt s t‖ - Real.log t ≤ (s/t)^2/2 := by
  have hp : t ≤ ‖pt s t‖ := by
    simpa [pt,abs_of_pos ht] using (Complex.abs_im_le_norm (pt s t))
  have hps : 0 < ‖pt s t‖ := ht.trans_le hp
  have hnorm : ‖pt s t‖ ^ 2 = s^2+t^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [pt,pow_two]
  have hsq : (‖pt s t‖/t)^2 = 1+(s/t)^2 := by
    rw [div_pow,hnorm,div_pow]
    field_simp
    ring
  have he := Real.log_le_sub_one_of_pos (show 0 < (‖pt s t‖/t)^2 by positivity)
  rw [Real.log_pow,Real.log_div hps.ne' ht.ne',hsq] at he
  refine ⟨?_,by linarith⟩
  exact sub_nonneg.mpr (Real.log_le_log ht hp)

def mainRe (s t : ℝ) : ℝ :=
  -(Real.pi/2)*t + (s-1/2)*Real.log t

def mainIm (s t : ℝ) : ℝ :=
  (t*Real.log t-t) + (s-1/2)*(Real.pi/2)

def mainExp (s t : ℝ) : ℂ := (mainRe s t:ℂ) + Complex.I*(mainIm s t:ℂ)

def stErr (s t : ℝ) : ℂ := stExp s t - mainExp s t

theorem st_re_bound {s t : ℝ} (hs : s ∈ Set.Icc (-2:ℝ) 2) (ht : 1 ≤ t) :
    |(stExp s t).re - mainRe s t| ≤ 15/t := by
  have ht0 : 0 < t := by linarith
  have hsqrt : 0 < Real.sqrt (2*Real.pi) := by positivity
  obtain ⟨r,hR,hr⟩ := norm_complex_gamma_strip_log_error_le hs (by rwa [abs_of_pos ht0])
  change ‖Complex.Gamma (pt s t)‖ = _ at hR
  have hm := congrArg (fun z : ℂ => ‖z‖) (gamma_exp s ht0)
  simp only [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsqrt] at hm
  rw [abs_of_pos ht0, Real.rpow_def_of_pos ht0] at hR
  have he : (stExp s t).re = mainRe s t + r := by
    apply Real.exp_injective
    apply mul_left_cancel₀ hsqrt.ne'
    rw [←hm,hR,mainRe, Real.exp_add,Real.exp_add,mul_comm (s-1/2),mul_assoc,mul_assoc]
    ring
  rw [he,add_sub_cancel_left]
  apply hr.trans
  rw [abs_of_pos ht0]
  apply (div_le_div_iff_of_pos_right ht0).mpr
  norm_num [stirlingStripErrorConst]

lemma pt_re (s t : ℝ) : (pt s t).re=s := by simp [pt]
lemma pt_im (s t : ℝ) : (pt s t).im=t := by simp [pt]

lemma im_formula (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (stExp s t).im-mainIm s t =
      t*(Real.log ‖pt s t‖-Real.log t) -
        (s-1/2)*Real.arctan (s/t) + (stirlingRemainder (pt s t)).im := by
  unfold stExp mainIm
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.log_re,Complex.log_im]
  have ha : (pt s t).arg = Real.pi/2 - Real.arctan (s/t) := arg_add_mul_I_of_pos ht
  rw [show (pt s t-(1/2:ℂ)).re=s-1/2 by simp [pt],show (1/2:ℂ).im=0 by norm_num,pt_im,ha]
  ring

lemma abs_atan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr h),abs_of_nonneg h]
    exact Real.arctan_le_self h
  · have h' : 0 ≤ -x := neg_nonneg.mpr h.le
    rw [← abs_neg (Real.arctan x),← Real.arctan_neg,abs_of_nonneg (Real.arctan_nonneg.mpr h'),
      abs_of_nonpos h.le]
    exact Real.arctan_le_self h'

lemma st_im_bound {s t : ℝ} (hs : s ∈ Set.Icc (-2:ℝ) 2) (ht : 1 ≤ t) :
    |(stExp s t).im-mainIm s t| ≤ 9/t := by
  have hp : 0 < t := by linarith
  have hs0 : |s| ≤ 2 := abs_le.mpr hs
  have hs1 : |s-1/2| ≤ 5/2 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨h0,h1⟩ := log_norm_bounds s hp
  rw [im_formula s hp]
  have ha : |t*(Real.log ‖pt s t‖-Real.log t)| ≤ 2/t := by
    rw [abs_of_nonneg (mul_nonneg hp.le h0)]
    calc
      _ ≤ t*((s/t)^2/2) := mul_le_mul_of_nonneg_left h1 hp.le
      _ = (s^2/2)/t := by field_simp
      _ ≤ _ := by
        have hsSq : s^2 ≤ 4 := by
          have hh := pow_le_pow_left₀ (abs_nonneg s) hs0 2
          rw [sq_abs] at hh
          norm_num at hh
          exact hh
        exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hb : |(s-1/2)*Real.arctan (s/t)| ≤ 5/t := by
    rw [abs_mul]
    have hb := abs_atan_le (s/t)
    rw [abs_div,abs_of_pos hp] at hb
    exact (mul_le_mul hs1 (hb.trans (div_le_div_of_nonneg_right hs0 hp.le)) (abs_nonneg _)
      (by norm_num)).trans (le_of_eq (by ring))
  have hc : |(stirlingRemainder (pt s t)).im| ≤ 2/t := by
    apply (abs_im_le_norm _).trans
    have h := norm_stirlingRemainder_strip_le hs (by rwa [abs_of_pos hp])
    change ‖stirlingRemainder (pt s t)‖ ≤ _ at h
    apply h.trans
    rw [abs_of_pos hp]
    norm_num
    exact (div_le_div_iff₀ (by positivity : 0 < 12*t) hp).mpr (by linarith)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc).trans
    (le_of_eq (by ring)))

lemma stErr_bd {s t : ℝ} (hs : s ∈ Set.Icc (-2:ℝ) 2) (ht : 1 ≤ t) :
    ‖stErr s t‖ ≤ 24/t := by
  have hr : |(stErr s t).re| ≤ 15/t := by simpa [stErr,mainExp] using st_re_bound hs ht
  have hi : |(stErr s t).im| ≤ 9/t := by simpa [stErr,mainExp] using st_im_bound hs ht
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans (le_of_eq (by ring)))

end GramSum
end

noncomputable section
namespace GramSum
open Complex
open scoped ComplexConjugate

variable {σ y t : ℝ}

def multiplier (y : ℝ) (z : ℂ) :=
  Gamma (z/2)/Gamma ((1-z)/2)*exp ((1/2-z)*(Real.log (Real.pi*y):ℂ))

def modelAmp (σ y t : ℝ) := (t/(2*Real.pi*y))^(σ-1/2)

def modelArg (y t : ℝ) := t*Real.log (t/(2*Real.pi*y))-t-Real.pi/4

def modelExp (σ y t : ℝ) : ℂ :=
  ↑((σ-1/2)*Real.log (t/(2*Real.pi*y)))+I*(modelArg y t:ℂ)

def model (σ y t : ℝ) : ℂ := (modelAmp σ y t:ℂ)*osc (modelArg y t)

def ratiosErr (σ t : ℝ) := stErr (σ/2) (t/2)-conj (stErr ((1-σ)/2) (t/2))

lemma model_eq (hy : 0 < y) (ht : 0 < t) : exp (modelExp σ y t) = model σ y t := by
  rw [modelExp,model,modelAmp,exp_add,← ofReal_exp,
    mul_comm (σ-1/2),← Real.rpow_def_of_pos (by positivity),
    osc,mul_comm I]

lemma gamma_ratio (σ : ℝ) (ht : 0 < t) :
    Gamma (pt σ t/2)/Gamma ((1-pt σ t)/2) =
      exp (stExp (σ/2) (t/2)-conj (stExp ((1-σ)/2) (t/2))) := by
  have hp : 0 < t/2 := by positivity
  have h1 : pt σ t/2 = pt (σ/2) (t/2) := by unfold pt; push_cast; ring
  have h2 : (1-pt σ t)/2 = conj (pt ((1-σ)/2) (t/2)) := by
    rw [pt,pt,map_add,map_mul,conj_ofReal,conj_ofReal,conj_I]
    push_cast
    ring
  have hn : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne' 
  rw [h1,h2,Gamma_conj,gamma_exp _ hp,gamma_exp _ hp,map_mul,conj_ofReal,← exp_conj,exp_sub]
  field_simp [hn,exp_ne_zero]

lemma main_gamma (hy : 0 < y) (ht : 0 < t) :
    mainExp (σ/2) (t/2)-conj (mainExp ((1-σ)/2) (t/2))+
       (1/2-pt σ t)*(Real.log (Real.pi*y):ℂ) = modelExp σ y t := by
  have ht2 : 0 < t/2 := by positivity
  have hy2 : 0 < Real.pi*y := by positivity
  have hl : Real.log (t/(2*Real.pi*y)) = Real.log (t/2)-Real.log (Real.pi*y) := by
    rw [← Real.log_div ht2.ne' hy2.ne']
    congr 1
    ring
  rw [modelExp,modelArg,hl,mainExp,mainExp,map_add,map_mul,conj_ofReal,conj_ofReal,conj_I]
  unfold mainRe mainIm pt
  push_cast
  ring

lemma multiplier_eq (hy : 0 < y) (ht : 0 < t) :
    multiplier y (pt σ t) = model σ y t*exp (ratiosErr σ t) := by
  rw [multiplier,gamma_ratio σ ht,← model_eq hy ht,← exp_add,← exp_add]
  congr 1
  rw [← main_gamma hy ht]
  unfold ratiosErr stErr
  rw [map_sub]
  ring

lemma ratiosErr_bd (ht : 2 ≤ t) (hs : σ ∈ Set.Icc (-(3/2):ℝ) (5/4)) :
    ‖ratiosErr σ t‖ ≤ 96/t := by
  have ha : (σ/2) ∈ Set.Icc (-2:ℝ) 2 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hb : ((1-σ)/2) ∈ Set.Icc (-2:ℝ) 2 := ⟨by linarith [hs.1,hs.2],by linarith [hs.1,hs.2]⟩
  unfold ratiosErr
  apply (norm_sub_le _ _).trans
  rw [norm_conj]
  exact (add_le_add (stErr_bd ha (by linarith)) (stErr_bd hb (by linarith))).trans (le_of_eq (by ring))

lemma model_norm (hy : 0 < y) (ht : 0 < t) : ‖model σ y t‖ = modelAmp σ y t := by
  rw [model,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold modelAmp
  positivity

lemma model_err (ht : 96 ≤ t) (hy : 0 < y) (hs : σ ∈ Set.Icc (-(3/2):ℝ) (5/4)) :
    ‖multiplier y (pt σ t)-model σ y t‖ ≤ modelAmp σ y t*(192/t) := by
  have ht0 : 0 < t := by linarith
  have he := ratiosErr_bd (t:=t) (by linarith) hs
  have h1 : ‖ratiosErr σ t‖ ≤ 1 := he.trans ((div_le_one ht0).mpr ht)
  rw [multiplier_eq hy ht0,show model σ y t*exp (ratiosErr σ t)-model σ y t =
    model σ y t*(exp (ratiosErr σ t)-1) by ring,norm_mul,model_norm hy ht0]
  exact mul_le_mul_of_nonneg_left ((norm_exp_sub_one_le h1).trans (by linarith [show (192:ℝ)/t=2*(96/t) by ring])) (by unfold modelAmp; positivity)

end GramSum
end

noncomputable section
namespace GramSum
open Complex Set

variable {σ x y T t : ℝ}

def swArg (T : ℝ) (z : ℂ) := (Real.pi:ℂ)*((z-(1/2:ℂ))/((T:ℂ)*I)-1)
def sinWin (T : ℝ) (z : ℂ) := sin (swArg T z)^4
def CW (y T : ℝ) (z : ℂ) := multiplier y z*sinWin T z

lemma gamma_on : AnalyticOnNhd ℂ Gamma Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  refine (Complex.differentiableAt_Gamma z (fun n hn => ?_)).differentiableWithinAt
  rw [hn,Complex.mem_slitPlane_iff,neg_re,natCast_re,neg_im,natCast_im,neg_zero] at hz
  exact hz.elim (by intro h; linarith [show (0:ℝ) ≤ n by positivity]) (fun h => h rfl)

lemma gamma_nz_off_real {z : ℂ} (hz : z.im ≠ 0) : Gamma z ≠ 0 := by
  refine Complex.Gamma_ne_zero (fun n he => hz ?_)
  rw [he,neg_im,natCast_im,neg_zero]

lemma multiplier_an {z : ℂ} (hz : 0 < z.im) (y : ℝ) :
    AnalyticAt ℂ (multiplier y) z := by
  have h1 : (z/2).im ≠ 0 := by
    rw [show (z/2).im=z.im/2 by simp]
    positivity
  have h2 : ((1-z)/2).im ≠ 0 := by
    rw [show ((1-z)/2).im= -z.im/2 by simp]
    exact div_ne_zero (neg_ne_zero.mpr hz.ne') (by norm_num)
  have h3 : AnalyticAt ℂ (fun w : ℂ => w/2) z := analyticAt_id.div_const
  have h4 : AnalyticAt ℂ (fun w : ℂ => (1-w)/2) z :=
    (analyticAt_const.sub analyticAt_id).div_const
  have ha : AnalyticAt ℂ (fun w : ℂ => Gamma (w/2)) z :=
    AnalyticAt.comp (f:=fun w : ℂ => w/2) (x:=z)
      (gamma_on (z/2) (Complex.mem_slitPlane_iff.mpr (.inr h1))) h3
  have hb : AnalyticAt ℂ (fun w : ℂ => Gamma ((1-w)/2)) z :=
    AnalyticAt.comp (f:=fun w : ℂ => (1-w)/2) (x:=z)
      (gamma_on ((1-z)/2) (Complex.mem_slitPlane_iff.mpr (.inr h2))) h4
  have hc : AnalyticAt ℂ (fun w : ℂ => (1/2-w)*(Real.log (Real.pi*y):ℂ)) z :=
    (analyticAt_const.sub analyticAt_id).mul analyticAt_const
  exact (ha.div hb (gamma_nz_off_real h2)).mul hc.cexp

lemma CW_an (y T : ℝ) {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (CW y T) z := by
  have ha : AnalyticAt ℂ (swArg T) z := by
    unfold swArg
    exact (analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).div_const).sub analyticAt_const))
  have hb : AnalyticAt ℂ (fun w => sin (swArg T w)) z :=
    Complex.analyticAt_sin.comp ha
  exact (multiplier_an hz y).mul (hb.pow 4)

lemma swArg_eq (hT : 0 < T) :
    swArg T (pt σ t) = (Real.pi*(t/T-1):ℝ) + I*(Real.pi*(1/2-σ)/T:ℝ) := by
  unfold swArg pt
  push_cast
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp [Complex.I_ne_zero]
  linear_combination (2*(σ:ℂ)-1)*(Complex.I_sq)

lemma waveL (x : ℝ) {d : ℂ} (hd : ‖d‖ ≤ 1) :
    ‖sin ((x:ℂ)+d)-sin (x:ℂ)‖ ≤ 2*‖d‖ := by
  rw [Complex.sin,Complex.sin]
  rw [show -(↑x+d)*I = -(↑x)*I+(-d*I) by ring,
    show (↑x+d)*I = ↑x*I+d*I by ring,exp_add,exp_add]
  have he : (exp (-↑x*I)*exp (-d*I)-exp (↑x*I)*exp (d*I))*I/2-
      (exp (-↑x*I)-exp (↑x*I))*I/2 =
      ((exp (-↑x*I)*(exp (-d*I)-1)-exp (↑x*I)*(exp (d*I)-1))*I)/2 := by ring
  rw [he,norm_div,norm_mul,norm_I,mul_one,norm_ofNat]
  have h1 : ‖exp (-↑x*I)‖=1 := by rw [← ofReal_neg,norm_exp_ofReal_mul_I]
  have h2 : ‖exp (↑x*I)‖=1 := norm_exp_ofReal_mul_I _
  have hd1 : ‖-d*I‖=‖d‖ := by simp
  have hd2 : ‖d*I‖=‖d‖ := by simp
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0:ℝ)≤2)).trans
  rw [norm_mul,norm_mul,h1,h2,one_mul,one_mul]
  have ha := norm_exp_sub_one_le (hd1 ▸ hd)
  have hb := norm_exp_sub_one_le (hd2 ▸ hd)
  rw [hd1] at ha
  rw [hd2] at hb
  linarith

lemma powDiff4 {u v : ℂ} (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 1) :
    ‖u^4-v^4‖ ≤ 40*‖u-v‖ := by
  rw [show u^4-v^4=(u-v)*(u^3+u^2*v+u*v^2+v^3) by ring,norm_mul,mul_comm (40:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h1 : ‖u^3‖ ≤ 27 := by rw [norm_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg u) hu 3]
  have h2 : ‖u^2*v‖ ≤ 9 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hu 2) hv (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : ‖u*v^2‖ ≤ 3 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul hu (pow_le_one₀ (norm_nonneg _) hv) (by positivity) (by norm_num)).trans (by norm_num)
  have h4 : ‖v^3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
  linarith [norm_add_le (u^3+u^2*v+u*v^2) (v^3),norm_add_le (u^3+u^2*v) (u*v^2),
    norm_add_le (u^3) (u^2*v)]

lemma win_err (hT : 100 ≤ T) (hs : σ ∈ Set.Icc (-(3/2):ℝ) (5/4)) :
    ‖sinWin T (pt σ t)-(w (t/T):ℂ)‖ ≤ 160*Real.pi/T := by
  have hp : 0 < T := by linarith
  let x := Real.pi*(t/T-1)
  let d : ℂ := I*(Real.pi*(1/2-σ)/T:ℝ)
  have hd : ‖d‖ ≤ 2*Real.pi/T := by
    unfold d
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_div,abs_mul,
      abs_of_pos hp,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ hp.le
    have hh : |1/2-σ| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1,hs.2],by linarith [hs.1,hs.2]⟩
    linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hd1 : ‖d‖ ≤ 1 := hd.trans ((div_le_one hp).mpr (by linarith [Real.pi_le_four]))
  have hv : ‖sin (x:ℂ)‖ ≤ 1 := by
    rw [← ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_one x
  have hd2 := waveL x hd1
  have hu : ‖sin ((x:ℂ)+d)‖ ≤ 3 := by
    have h := norm_le_norm_sub_add (sin ((x:ℂ)+d)) (sin (x:ℂ))
    linarith
  unfold sinWin w
  rw [swArg_eq hp,ofReal_pow,ofReal_sin]
  apply (powDiff4 hu hv).trans
  exact (mul_le_mul_of_nonneg_left (hd2.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    (by norm_num)).trans (le_of_eq (by ring))

lemma win_bd (hT : 100 ≤ T) (hs : σ ∈ Set.Icc (-(3/2):ℝ) (5/4)) :
    ‖sinWin T (pt σ t)‖ ≤ 8 := by
  have h := norm_le_norm_sub_add (sinWin T (pt σ t)) (w (t/T):ℂ)
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (w_bound _).1] at h
  have h0 : 160*Real.pi/T ≤ 7 := (div_le_iff₀ (by linarith)).mpr (by linarith [Real.pi_le_four])
  linarith [win_err (t:=t) hT hs,(w_bound (t/T)).2]

end GramSum
end
