import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part048
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part044
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part032

section
namespace RootTwoDot.HinzMitsuiRealQuadraticStrip
open Complex Set
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzAbelContinuation HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzWeightedDiskData
open scoped Classical

noncomputable def finiteModeError (C m t y : ℝ) : ℝ :=
  1+3*C+4*error (growth m t) y+error (growth m (2*t)) (2*y)

theorem finiteModeError_ge_one {C m t y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    1≤finiteModeError C m t y := by
  unfold finiteModeError
  linarith [error_nonneg (y:=y) (growth_ge_one (t:=t) hm),
    error_nonneg (y:=2*y) (growth_ge_one (t:=2*t) hm)]

noncomputable def allModeError (r s C m t y : ℝ) : ℝ :=
  max (finiteModeError C m t y) (realModeError r s C m y)

theorem allModeError_ge_one {r s C m t y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    1≤allModeError r s C m t y :=
  (finiteModeError_ge_one hC hm).trans (le_max_left _ _)

end RootTwoDot.HinzMitsuiRealQuadraticStrip

end

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope
open scoped Classical Topology




theorem weighted_logderiv_on_band {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal HinzVaughan.GI→ℂ) (hm : ∀ I J, w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I, ‖w I‖≤1)
    {D : ℝ} (E : Data w D) {T η x y : ℝ} (hη : 0<η) (hη' : η≤1/8)
    (hx : 1-η≤x) (hx' : x≤2) (hy : |y|≤T)
    (hband : ∀ u : ℂ, |u.im|≤T+2 → 1-2*η≤u.re → E.F u≠0) :
    ‖logDeriv E.F ((x:ℂ)+I*(y:ℂ))‖ ≤
      slopeConstant η*(Real.log (majorant D y)+(∑' p : PS,(N p)^(-2:ℝ))+1) := by
  let f := disk E.F y
  let X : ℂ := ((x-2:ℝ):ℂ)
  let z := (x:ℂ)+I*(y:ℂ)
  have hX : ‖X‖≤9/8 := by
    unfold X
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx')]
    linarith
  have heq : X+(2+I*(y:ℂ))=z := by unfold X z; push_cast; ring
  have hZ : (1:ℝ)/2<z.re := by
    dsimp [z]
    simp only [ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    linarith
  have hXnz : f X≠0 := by
    change E.F (X+(2+I*(y:ℂ)))≠0
    rw [heq]
    apply hband
    · simp only [z,Complex.add_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,one_mul,zero_add]
      linarith
    · simp only [z,Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
      linarith
  have hgap (a : ℂ) (ha : a∈ball (0:ℂ) (13/10)) (haz : f a=0) : η≤‖X-a‖ := by
    let u := a+(2+I*(y:ℂ))
    have haN := mem_ball_zero_iff.mp ha
    have him : |u.im|≤T+2 := by
      have hu : u.im=a.im+y := by simp [u,mul_im]
      rw [hu]
      exact (abs_add_le _ _).trans (by linarith [Complex.abs_im_le_norm a])
    have hre : u.re<1-2*η := by
      by_contra! h
      exact hband u him h haz
    have hu : u.re=a.re+2 := by simp [u,mul_re]
    have hRe : η≤(X-a).re := by
      dsimp [X]
      linarith
    exact hRe.trans (Complex.re_le_norm _)
  have hnorm : Real.exp (-(∑' p : PS,(N p)^(-2:ℝ)))≤‖f 0‖ := by
    rw [show f 0=idealL w (0+(2+I*(y:ℂ))) from disk_right_agrees E y (by norm_num),zero_add]
    simpa [Complex.mul_re] using
      weight_euler_lower ht hn hr w hm h1 h0 hw (z:=2+I*(y:ℂ)) (by norm_num [Complex.mul_re])
  have h0' : f 0≠0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hnorm)
  have hB := majorant_ge_one (y:=y) E.Dpos
  have hSl := disk_logderiv_abs hB hη (disk_analytic E y)
    (fun w hw=>disk_bound E y hw) h0' hX hXnz hgap
  have hlog : Real.log (majorant D y / ‖f 0‖)≤
      Real.log (majorant D y)+(∑' p : PS,(N p)^(-2:ℝ)) := by
    rw [Real.log_div (zero_lt_one.trans_le hB).ne' (norm_ne_zero_iff.mpr h0')]
    have hh := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hh
    linarith
  have hdf := E.holomorphic.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z∈{u : ℂ | (1:ℝ)/2<u.re} from hZ))
  have hshift : logDeriv f X=logDeriv E.F z := by
    let α := fun a : ℂ=>a+(2+I*(y:ℂ))
    have cal : α X=z := heq
    have hA : HasDerivAt α 1 X := (hasDerivAt_id _).add_const _
    change logDeriv (E.F ∘ α) X=_
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  rw [hshift] at hSl
  exact hSl.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)

end RootTwoDot.HinzMitsuiPerronSlope

end

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope HinzVaughan HinzAbelContinuation
  HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteContinuation
  HinzMitsuiFiniteEuler HinzFiniteZeroFreeStrip HinzFiniteHolomorphicGrowth
  HinzMitsuiRealQuadraticStrip HinzPrincipalComplexSlope
open scoped Classical Topology

theorem majorant_mono_height {D y H : ℝ} (hD : 1≤D) (hH : 0≤H) (hy : |y|≤H) :
    majorant D y≤majorant D H := by
  unfold majorant
  rw [abs_of_nonneg hH]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem error_mono_height {D y H : ℝ} (hD : 1≤D) (hH : 0≤H) (hy : |y|≤H) :
    error D y≤error D H := by
  unfold error
  have h := Real.log_le_log (zero_lt_one.trans_le (majorant_ge_one (y:=y) hD))
    (majorant_mono_height hD hH hy)
  exact mul_le_mul_of_nonneg_left (by linarith) HinzHorizontalZeroBound.diskConstant_pos.le

theorem principalError_mono_height (r s : ℝ) {y H : ℝ} (hH : 0≤H) (hy : |y|≤H) :
    principalError r s y≤principalError r s H := by
  have hD : principalDiskBound r s y≤principalDiskBound r s H := by
    unfold principalDiskBound
    rw [abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  unfold principalError
  have h := Real.log_le_log (zero_lt_one.trans_le (principalDiskBound_ge_one r s y)) hD
  exact mul_le_mul_of_nonneg_left (by linarith) HinzHorizontalZeroBound.diskConstant_pos.le

theorem allModeError_mono_height {r s C m t y H : ℝ} (hm : 1≤m) (hH : 0≤H) (hy : |y|≤H) :
    allModeError r s C m t y≤allModeError r s C m t H := by
  have hy2 : |2*y|≤2*H := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have hH2 : 0≤2*H := by linarith
  unfold allModeError
  apply max_le_max
  · unfold finiteModeError
    linarith [error_mono_height (growth_ge_one (t:=t) hm) hH hy,
      error_mono_height (growth_ge_one (t:=2*t) hm) hH2 hy2]
  · unfold realModeError
    linarith [error_mono_height (growth_ge_one (t:=0) hm) hH hy,
      principalError_mono_height r s hH2 hy2]

end RootTwoDot.HinzMitsuiPerronSlope

end

section
namespace RootTwoDot.HinzPerronUnsmoothing
open Complex Set Filter MeasureTheory HinzRieszPerronKernel
open scoped Classical BigOperators

noncomputable def unscaled (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Icc 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n

noncomputable def dirichletPrefix (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Icc 0 ⌊x⌋₊,a n

theorem unscaled_eq_riesz {a : ℕ→ℂ} (ha0 : a 0=0) {x : ℝ} (hx : 0<x) :
    unscaled a x=(x:ℂ)*(∑' n : ℕ,a n*rieszCut ((n:ℝ)/x)) := by
  rw [tsum_eq_sum (s:=Finset.Icc 0 ⌊x⌋₊)]
  · rw [unscaled,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn=>?_ )
    by_cases h : n=0
    · subst n
      simp [ha0]
    · have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have hNx := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hn).2
      rw [rieszCut,indicator_of_mem (show (n:ℝ)/x∈Ioc 0 1 from ⟨div_pos hn0 hx,(div_le_one hx).mpr hNx⟩),ofReal_div,
        ofReal_natCast,ofReal_sub,ofReal_natCast]
      field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  · intro n hn
    have h : ¬(n:ℝ)≤x := fun he => hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Nat.le_floor_iff hx.le).mpr he⟩)
    have hh : ¬(n:ℝ)/x≤1 := fun he=>h ((div_le_one hx).mp he)
    simp [rieszCut,hh]

theorem unscaled_diff_exact {a : ℕ→ℂ} {x h : ℝ} (_hx : 0≤x) (hh : 0<h) :
    unscaled a (x+h)-unscaled a x =
      (h:ℂ)*dirichletPrefix a x+∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  have hle := Nat.floor_mono (show x≤x+h by linarith)
  have he : Finset.Icc 0 ⌊x+h⌋₊ = Finset.Icc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_union]
    omega
  have hdis : Disjoint (Finset.Icc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    refine Finset.disjoint_left.mpr (fun _ h1 h2 => ?_)
    exact (not_lt_of_ge (Finset.mem_Icc.mp h1).2) (Finset.mem_Ioc.mp h2).1
  unfold unscaled dirichletPrefix
  rw [he,Finset.sum_union hdis,add_sub_right_comm,←Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun n hn=>?_ )
  simp only [ofReal_sub,ofReal_add,ofReal_natCast]
  ring



theorem coeff_prefix_bound_of_unscaled {a : ℕ→ℂ} {x h C : ℝ}
    (hx : 0≤x) (hh : 0<h) (hC : 0≤C)
    (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤C) :
    ‖dirichletPrefix a x‖≤(‖unscaled a (x+h)‖+‖unscaled a x‖)/h+(h+1)*C := by
  let E := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
  have hE : ‖E‖≤h*(h+1)*C := by
    have hrow (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
        ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤h*C := by
      have hn_hi := (Nat.le_floor_iff (show 0≤x+h by linarith)).mp (Finset.mem_Ioc.mp hn).2
      have hn_lo : x<n := by
        by_contra! hb
        exact (not_lt_of_ge ((Nat.le_floor_iff hx).mpr hb)) (Finset.mem_Ioc.mp hn).1
      rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr hn_hi)]
      exact mul_le_mul (by linarith) (ha n hn) (norm_nonneg _) hh.le
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hrow)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc]
    have hfloor : (⌊x+h⌋₊:ℝ)≤x+h := Nat.floor_le (by linarith)
    have hxfl := Nat.lt_floor_add_one x
    have hn : ⌊x⌋₊ ≤ ⌊x+h⌋₊ := Nat.floor_mono (by linarith)
    rw [Nat.cast_sub hn]
    exact (mul_le_mul_of_nonneg_right (show (⌊x+h⌋₊:ℝ)-⌊x⌋₊≤h+1 by linarith)
      (mul_nonneg hh.le hC)).trans_eq (by ring)
  have hi := unscaled_diff_exact (a:=a) hx hh
  change unscaled a (x+h)-unscaled a x = (h:ℂ)*dirichletPrefix a x+E at hi
  have he : (h:ℂ)*dirichletPrefix a x = unscaled a (x+h)-unscaled a x-E := by rw [hi]; ring
  have hnorm : h*‖dirichletPrefix a x‖≤‖unscaled a (x+h)‖+‖unscaled a x‖+h*(h+1)*C := by
    calc
      _ = ‖(h:ℂ)*dirichletPrefix a x‖ := by rw [norm_mul,Complex.norm_of_nonneg hh.le]
      _ = ‖unscaled a (x+h)-unscaled a x-E‖ := by rw [he]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hE)
  have hm : ‖dirichletPrefix a x‖ ≤
      (‖unscaled a (x+h)‖+‖unscaled a x‖+h*(h+1)*C)/h :=
    (le_div_iff₀ hh).mpr (by simpa [mul_comm] using hnorm)
  refine hm.trans_eq ?_
  field_simp [hh.ne']

end RootTwoDot.HinzPerronUnsmoothing

end

section
namespace RootTwoDot.HinzPerronTwistedCoeff
open Complex Set Filter
open HinzGoldenEuler HinzGoldenSlope HinzGoldenEulerBoundary HinzEulerDerivative HinzEulerPrimePowers
open HinzDirichletGrouping HinzPrincipalMangoldt HinzAngularMangoldt HinzAngularIdealPNT
open HinzFiniteSlope HinzPrimePsiBridge HinzVaughan HinzDivisorMoment HinzMitsuiShifted HinzMitsuiAngle
open HinzAbelContinuation HinzMitsuiFiniteContinuation HinzDivisorEnergy HinzSwitch
open scoped Classical NumberField Topology
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 2)) :=
  HinzBridge.ratDiscrFact
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

def primeWeightFrom (w : Ideal GI→ℂ) (p : PS) : ℂ := w (toGoldenIdeals p.asIdeal)

def weightMangoldt (w : Ideal GI→ℂ) : ℕ→ℂ :=
  HinzAngularMangoldt.twistedCoeff (primeWeightFrom w)

theorem weightMangoldt_zero (w : Ideal GI→ℂ) : weightMangoldt w 0=0 := by
  let : IsEmpty {j : PP // ppNorm j=0} := ⟨fun j=>ppNorm_ne_zero j.1 j.2⟩
  simp [weightMangoldt,HinzAngularMangoldt.twistedCoeff]

theorem weightMangoldt_dom {w : Ideal GI→ℂ} (hw : ∀ I,‖w I‖≤1) (n : ℕ) :
    ‖weightMangoldt w n‖≤mangoldtCoeff n := twistedCoeff_le (fun _=>hw _) n

theorem weightMangoldt_LSeries {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J)
    (h1 : w ⊤=1) (h0 : w ⊥=0) (hw : ∀ I,‖w I‖≤1) {z : ℂ} (hz : 1<z.re) :
    -logDeriv (idealL w) z = LSeries (weightMangoldt w) z := by
  let v := primeWeightFrom w
  have hv p : ‖v p‖≤1 := hw _
  have he : logDeriv (idealL w) z =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) (v p) s)) z := by
    have hopen : IsOpen {u : ℂ | 1<u.re} := isOpen_lt continuous_const Complex.continuous_re
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    filter_upwards [hopen.mem_nhds (show z∈{u : ℂ | 1<u.re} from hz)] with u hu
    exact weight_logEuler_eq ht hn hr w hm h1 h0 hw hu
  rw [he,negative_logDeriv_eq_prime_powers N v N_ge_two hv (N_summable ht hn hr) hz]
  simp_rw [twist_powerTerm]
  have hs : Summable (fun j : PP => ‖twistWeight v j*(ppNorm j:ℂ)^(-z)‖) := by
    simpa only [twist_powerTerm] using powerTerm_summable_sigma N v N_ge_two hv
      (N_summable ht hn hr) hz
  exact group_tsum_eq_LSeries ppNorm (twistWeight v) ppNorm_ne_zero z hs

theorem actual_finite_mangoldt_LSeries {r s t : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1) {z : ℂ} (hz : 1<z.re) :
    -logDeriv (continued (HinzMitsuiFiniteContinuation.twistedCoeff ht hn hr ψ t)) z =
      LSeries (weightMangoldt (twistedIdeal ht hn hr ψ t)) z := by
  let w := twistedIdeal ht hn hr ψ t
  have hmul := HinzMitsuiShifted.twistedIdeal_mul ht hn hr ψ hp
  have h1 := HinzMitsuiFiniteEuler.twistedIdeal_one ht hn hr ψ hp
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  have hb := HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)
  have he : logDeriv (continued (HinzMitsuiFiniteContinuation.twistedCoeff ht hn hr ψ t)) z =
      logDeriv (idealL w) z := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hopen : IsOpen {u : ℂ | 1<u.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show z∈{u : ℂ | 1<u.re} from hz)] with u hu
    obtain ⟨_, hs⟩ := HinzMitsuiFiniteEuler.weightedTransport w hmul h1 h0 hb u hu
    rw [finite_angular_agrees ht hn hr Q ψ hψ t hu,idealL,
      HinzMitsuiFiniteEuler.weightedCoeff_tsum w h0 u hs]
    rfl
  rw [he]
  exact weightMangoldt_LSeries ht hn hr w hmul h1 h0 hb hz

def weightedIdeal (w : Ideal GI→ℂ) (q : Id) : ℂ := (lambdaI q:ℂ)*w q

theorem weight_pow (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J) (h1 : w ⊤=1)
    (q : Id) (m : ℕ) : w (q^m) = (w q)^m := by
  induction m with
  | zero => simp [h1]
  | succ m ih => rw [pow_succ,hm,ih,pow_succ]

theorem weightMangoldt_normFiber (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J) (h1 : w ⊤=1) (n : ℕ) :
    weightMangoldt w n = ∑ q∈bounded (n:ℝ) with idealNatNorm q=n, weightedIdeal w q := by
  let I := (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n)
  let J := normPrimePowerIdeals n
  let e : {j : PP // ppNorm j=n} ≃ {q : Id // q∈J} := primePowerFiberEquiv n
  have hJ (j : {j : PP // ppNorm j=n}) : weightedIdeal w (e j).val = twistWeight (primeWeightFrom w) j.val := by
    change weightedIdeal w (goldenPrimePower j.val) = _
    rw [weightedIdeal,goldenPrimePower_weight,twistWeight,goldenPrimePower,weight_pow w hm h1]
    rfl
  have hF : (∑' j : {j : PP // ppNorm j=n}, twistWeight (primeWeightFrom w) j.val) = ∑ q∈J,weightedIdeal w q := by
    calc
      _ = ∑' j : {j : PP // ppNorm j=n},weightedIdeal w (e j).val := tsum_congr (fun j=>(hJ j).symm)
      _ = ∑' q : {q : Id // q∈J},weightedIdeal w q.val := e.tsum_eq (fun q : {q : Id // q∈J} => weightedIdeal w q.val)
      _ = _ := by rw [tsum_fintype]; exact Finset.sum_attach J (weightedIdeal w)
  have hS : J⊆I := by
    intro q hq
    obtain ⟨hB,hN,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hB,hN⟩
  change (∑' j : {j : PP // ppNorm j=n}, twistWeight (primeWeightFrom w) j.val) = ∑ q∈I,weightedIdeal w q
  rw [hF]
  refine Finset.sum_subset hS (fun q hq hnot => ?_)
  have hq' := Finset.mem_filter.mp hq
  have hN : ¬∃ p:Id, Prime p ∧ ∃ j:ℕ, q=p^(j+1) := fun h => hnot
    (Finset.mem_filter.mpr ⟨hq'.1,hq'.2,h⟩)
  simp [weightedIdeal,lambdaI,hN]



theorem weightMangoldt_prefix_eq (w : Ideal GI→ℂ) (hm : ∀ I J,w (I*J)=w I*w J) (h1 : w ⊤=1) {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,weightMangoldt w n) = ∑ q ∈ bounded x,weightedIdeal w q := by
  let I := bounded x
  let T := Finset.Icc 0 ⌊x⌋₊
  have hmap (q : Id) (hq : q∈I) : idealNatNorm q∈T := by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,(Nat.le_floor_iff hx).mpr ?_⟩
    exact (mem_bounded hx).mp hq |>.2
  have hf (n : ℕ) (hn : n∈T) :
      (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n) = I.filter (fun q=>idealNatNorm q=n) := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),mem_bounded hx]
    constructor
    · rintro ⟨⟨h₀,hN⟩,he⟩
      exact ⟨⟨h₀,hN.trans ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2)⟩,he⟩
    · rintro ⟨⟨h₀,hN⟩,he⟩
      refine ⟨⟨h₀,?_⟩,he⟩
      change (idealNatNorm q:ℝ)≤n
      rw [he]
  change (∑ n∈T,weightMangoldt w n) = ∑ q∈I,weightedIdeal w q
  calc
    _ = ∑ n∈T,∑ q∈I with idealNatNorm q=n,weightedIdeal w q := by
      refine Finset.sum_congr rfl (fun n hn=>?_); rw [weightMangoldt_normFiber w hm h1,hf n hn]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _


end
end RootTwoDot.HinzPerronTwistedCoeff

end

section
namespace RootTwoDot.HinzPerronRightMass
open Complex Set Filter
open HinzAngularIdealPNT HinzPrincipalMangoldt HinzPrincipalComplexSlope HinzGoldenEuler
  HinzPrimeNormArithmetic

theorem dominated_log {a : ℕ→ℂ} (ha : ∀ n, ‖a n‖≤mangoldtCoeff n)
    {x h : ℝ} (hx : 1≤x) (hh : 0<h) {n : ℕ} (hn : n≤⌊x+h⌋₊) :
    ‖a n‖≤2*Real.log (x+h) := by
  have hx' : 1≤x+h := by linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm : mangoldtCoeff 0=0 := HinzIdealMertens.mangoldtCoeff_zero
    exact (ha 0).trans (by rw [hm]; positivity [Real.log_nonneg hx'])
  · have hN : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp hn
    exact (ha n).trans ((mangoldtCoeff_le_two_vonMangoldt n).trans
      (mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hN)) (by norm_num)))

theorem right_mass_bound {r s c : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {a : ℕ→ℂ} (ha : ∀ n, ‖a n‖≤mangoldtCoeff n) (hc : 1<c) (hc2 : c≤2) :
    (∑' n, ‖LSeries.term a (c:ℂ) n‖) ≤ 1/(c-1)+principalError r s 0 := by
  let f : ℕ→ℂ := fun n => (mangoldtCoeff n:ℂ)
  let q : ℕ→ℝ := fun n => ‖LSeries.term f (c:ℂ) n‖
  have hf : ∀ n, ‖f n‖≤mangoldtCoeff n := by
    intro n
    rw [show f n=(mangoldtCoeff n:ℂ) by rfl,Complex.norm_of_nonneg (mangoldtCoeff_nonneg n)]
  have hc' : 1<(c:ℂ).re := by simpa using hc
  have hSa : Summable (fun n => ‖LSeries.term a (c:ℂ) n‖) :=
    summable_norm_iff.mpr (summable_of_dominated ha hc')
  have hSf : Summable q := summable_norm_iff.mpr (summable_of_dominated hf hc')
  have hQ (n : ℕ) : (q n:ℂ)=LSeries.term f (c:ℂ) n := by
    by_cases h : n=0
    · subst n
      simp [q]
    · have hR : (0:ℝ)≤n := Nat.cast_nonneg _
      have he : LSeries.term f (c:ℂ) n =
          ((mangoldtCoeff n/(n:ℝ)^c:ℝ):ℂ) := by
        rw [LSeries.term_of_ne_zero h, Complex.ofReal_div, Complex.ofReal_cpow hR, Complex.ofReal_natCast]
      rw [show q n=‖LSeries.term f (c:ℂ) n‖ by rfl,he,Complex.norm_of_nonneg (div_nonneg (mangoldtCoeff_nonneg n) (Real.rpow_nonneg hR _))]
  have hLs : Complex.ofReal (∑' n,q n)=LSeries f (c:ℂ) := by
    rw [Complex.ofReal_tsum,LSeries]
    exact tsum_congr hQ
  have hSlope := principal_complex_logderiv_upper ht hn hr 0 hc hc2
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at hSlope
  have he : (((1:ℝ)/(c-1):ℝ):ℂ) = (1:ℂ)/((c:ℂ)-1) := by push_cast; rfl
  rw [←he,Complex.ofReal_re] at hSlope
  have hCoeff := principal_mangoldt_LSeries ht hn hr hc'
  have hS : (∑' n,q n) ≤ 1/(c-1)+principalError r s 0 := by
    have e := congrArg Complex.re (hCoeff.trans hLs.symm)
    simp only [Complex.neg_re,Complex.ofReal_re] at e
    rw [←e]
    exact hSlope
  refine (hSa.tsum_le_tsum (fun n => LSeries.norm_term_le _ (show ‖a n‖≤‖f n‖ from ?_)) hSf).trans hS
  rw [show f n=(mangoldtCoeff n:ℂ) by rfl,Complex.norm_of_nonneg (mangoldtCoeff_nonneg n)]
  exact ha n

end RootTwoDot.HinzPerronRightMass

end

section
namespace RootTwoDot.HinzPerronCutoff
open Complex Set
open HinzPrincipalMangoldt HinzPrincipalComplexSlope HinzAngularIdealPNT
open HinzPerronRightMass HinzPerronRectangle HinzPerronSmoothedBound
  HinzPerronCutoffAlgebra HinzRieszPerronKernel HinzPerronUnsmoothing




theorem cutoff_smoothed {r s X k K : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (hL : 1≤Real.log X) (hk : 0≤k) (hk' : k≤1/8)
    (hK : 0≤K) {a : ℕ→ℂ} (ha0 : a 0=0)
    (ha : ∀ n,‖a n‖≤mangoldtCoeff n) {G : ℂ→ℂ}
    (hf : DifferentiableOn ℂ G (box (1-k/Real.sqrt (Real.log X)) (1+1/Real.log X)
      (Real.exp (Real.sqrt (Real.log X)))))
    (hG : ∀ z∈box (1-k/Real.sqrt (Real.log X)) (1+1/Real.log X)
      (Real.exp (Real.sqrt (Real.log X))),‖G z‖≤K*Real.log X)
    (hAgree : ∀ z : ℂ,1<z.re → G z=LSeries a z) :
    let E := |principalError r s 0|
    let C := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
    ‖unscaled a X‖≤ C*(X^2*Real.log X*Real.exp (-k*Real.sqrt (Real.log X))) := by
  let L := Real.log X
  let S := Real.sqrt L
  let b := 1-k/S
  let c := 1+1/L
  let T := Real.exp S
  let E := |principalError r s 0|
  let C := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
  have hX0 := zero_lt_one.trans_le hX
  have hL0 : 0<L := by dsimp [L]; linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS0 : 0<S := by linarith
  have hs₁ : 0≤k/S := div_nonneg hk hS0.le
  have hs₂ : k/S≤1/8 := (div_le_iff₀ hS0).mpr (by linarith)
  have hLc : 0<1/L := by positivity
  have hLc' : 1/L≤1 := (div_le_iff₀ hL0).mpr (by dsimp [L]; linarith)
  have hb : (1/2:ℝ)≤b := by unfold b; linarith
  have hc : 1<c := by unfold c; linarith
  have hc2 : c≤2 := by unfold c; linarith
  have hbc : b≤c := by unfold b c; linarith
  have hT : 0<T := Real.exp_pos _
  have hM : 0≤K*L := mul_nonneg hK hL0.le
  have hc' : 1<(c:ℂ).re := by simpa using hc
  have hw : DifferentiableOn ℂ (weighted X G) (box b c T) := by
    intro z hz
    have hz0 : 0<z.re := lt_of_lt_of_le (by norm_num) (hb.trans hz.1.1)
    have hz1 : z≠0 := by intro he; rw [he] at hz0; simp at hz0
    have hz2 : z+1≠0 := by
      intro he
      have h := congrArg Complex.re he
      simp at h
      linarith
    have hP : DifferentiableAt ℂ (fun w : ℂ => (X:ℂ)^w) z :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX0.ne'))
    have hQ : DifferentiableAt ℂ rieszKernel z :=
      (differentiableAt_const (c:=(1:ℂ))).div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hz1 hz2)
    exact (hP.mul hQ).differentiableWithinAt.mul (hf z hz)
  have he : 1/(c-1)=L := by rw [show c-1=1/L by unfold c; ring,one_div_one_div]
  have haB : (∑' n,‖LSeries.term a (c:ℂ) n‖) ≤ L+E :=
    (right_mass_bound ht hn hr ha hc hc2).trans (by rw [he]; exact add_le_add_right (le_abs_self _) _)
  have hSm := smoothed_bound_of_rectangle hX hb hc.le hbc hT hM hw hG
    (fun y _ => hAgree _ (by simpa using hc)) (summable_of_dominated ha hc') ha0
  have hCut := cutoff_error (k:=k) (K:=K) (E:=E) hX0 hL hk hk' hK (abs_nonneg _)
  have hh : ‖∑' n : ℕ,a n*rieszCut ((n:ℝ)/X)‖ ≤ C*(X*L*Real.exp (-k*S)) := by
    refine hSm.trans ((div_le_div_of_nonneg_right ?_ (by positivity : 0≤2*Real.pi)).trans hCut)
    apply add_le_add_right
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haB (by positivity)) (by norm_num)) hT.le
  rw [unscaled_eq_riesz ha0 hX0,norm_mul,Complex.norm_of_nonneg hX0.le]
  exact (mul_le_mul_of_nonneg_left hh hX0.le).trans_eq (by dsimp only [L,S,C,E]; ring)

end RootTwoDot.HinzPerronCutoff

end

section
namespace RootTwoDot.HinzPerronUnsmoothRate
open HinzPrincipalMangoldt HinzPerronRightMass HinzPerronUnsmoothing



theorem prefix_rate {a : ℕ→ℂ} (ha : ∀ n,‖a n‖≤mangoldtCoeff n)
    {x k C : ℝ} (hx : 1≤x) (hL : 1≤Real.log x) (hk : 0≤k) (hk' : k≤1/8) (hC : 0≤C)
    (hs : ∀ y ∈ Set.Icc x (2*x), ‖unscaled a y‖≤
      C*(y^2*Real.log y*Real.exp (-k*Real.sqrt (Real.log y)))) :
    ‖dirichletPrefix a x‖≤(9*C+8)*(x*Real.log x*Real.exp (-(k/4)*Real.sqrt (Real.log x))) := by
  let L := Real.log x
  let S := Real.sqrt L
  let U := Real.exp (-(k/4)*S)
  let h := x*U
  let y := x+h
  have hx0 : 0<x := by linarith
  have hL' : 1≤L := hL
  have hL0 : 0≤L := by linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS2 : S^2=L := Real.sq_sqrt hL0
  have hSL : S≤L := by nlinarith [mul_nonneg (show 0≤S-1 by linarith) (show 0≤S by linarith)]
  have hU : 0<U := Real.exp_pos _
  have hU1 : U≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hh : 0<h := mul_pos hx0 hU
  have hxY : x≤y := by unfold y; linarith
  have hY2 : y≤2*x := by
    have he := mul_le_mul_of_nonneg_left hU1 hx0.le
    unfold y h
    linarith
  have hy0 : 0<y := hx0.trans_le hxY
  have hLg : L≤Real.log y := Real.log_le_log hx0 hxY
  have hLg0 : 0≤Real.log y := hL0.trans hLg
  have hLg2 : Real.log y≤2*L := by
    have he := Real.log_le_log hy0 hY2
    rw [Real.log_mul (by norm_num) hx0.ne'] at he
    have h2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hhi : 1≤h := by
    have he : h=Real.exp (L-(k/4)*S) := by
      rw [Real.exp_sub, Real.exp_log hx0]
      unfold h U
      rw [neg_mul,Real.exp_neg]; rfl
    rw [he,Real.one_le_exp_iff]
    exact sub_nonneg.mpr (by
      calc
        (k/4)*S≤1*S := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ L := by simpa using hSL)
  have hdec : Real.exp (-k*Real.sqrt (Real.log y))≤Real.exp (-k*S) := by
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLg) hk
    change k*S≤_ at he
    linarith
  have hxB := hs x ⟨le_rfl,by linarith⟩
  have hyB := hs y ⟨hxY,hY2⟩
  have hyB' : ‖unscaled a y‖≤8*C*(x^2*L*Real.exp (-k*S)) := by
    have hySq : y^2≤(2*x)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hY2) (show 0≤2*x+y by positivity)]
    calc
      _ ≤ C*((2*x)^2*(2*L)*Real.exp (-k*S)) := hyB.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hySq hLg2 hLg0 (sq_nonneg _)) hdec (by positivity) (by positivity)) hC)
      _ = _ := by ring
  have hres := coeff_prefix_bound_of_unscaled (a:=a) hx0.le hh
    (show 0≤2*Real.log (x+h) by exact mul_nonneg (by norm_num) hLg0)
    (fun _ hn => dominated_log ha hx hh (Finset.mem_Ioc.mp hn).2)
  have hNe : U≠0 := hU.ne'
  have hdiv : (9*C*(x^2*L*Real.exp (-k*S)))/h≤9*C*(x*L*U) := by
    have hExp : Real.exp (-k*S)≤U^2 := by
      rw [show U^2=Real.exp (-(k/4)*S+(-(k/4)*S)) from ((Real.exp_add _ _).trans (by rw [sq])).symm]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hk (show 0≤S by linarith)]
    apply (div_le_iff₀ hh).mpr
    calc
      _ ≤ 9*C*(x^2*L*U^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
      _ = _ := by unfold h; ring
  have hsum : ‖unscaled a (x+h)‖+‖unscaled a x‖≤9*C*(x^2*L*Real.exp (-k*S)) := by
    change ‖unscaled a y‖+‖unscaled a x‖≤_
    change ‖unscaled a x‖≤C*(x^2*L*Real.exp (-k*S)) at hxB
    linarith only [hxB,hyB']
  have hlocal : (h+1)*(2*Real.log (x+h))≤8*(x*L*U) := by
    calc
      _ ≤ (2*h)*(4*L) := mul_le_mul (by linarith) (by linarith only [hLg2]) (by positivity)
        (by positivity)
      _ = _ := by unfold h; ring
  refine hres.trans ?_
  have hd := (div_le_div_of_nonneg_right hsum hh.le).trans hdiv
  change _ ≤ (9*C+8)*(x*L*U)
  linarith only [hd,hlocal]

end RootTwoDot.HinzPerronUnsmoothRate

end
