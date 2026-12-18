import Mathlib
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv
import Conjectures.NegMoments.ZetaGuinandWeilInequality

/- 
  Gaussian specialization and extension of the rectangle / vertical shift
  argument of the verified Goldbach community module
  Conjectures.NegMoments.ZetaGuinandWeilInequality, Apache-2.0, SHA-256
  4588b52e78f1a449edbcd929789140bae2cb66d8e8e8e35e29822e9dc33cd8b5.
  Here the test is not a compactly supported Fourier majorant or real on
  the real axis. The zero sum and the folded vertical integrals are complex,
  and the reflected test changes both the centre and the frequency.
-/

section
noncomputable section
namespace GWeil

def G (s c L : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z - (c : ℂ)) ^ 2 / (2 * ((s : ℂ) ^ 2))) *
    Complex.exp (Complex.I * (L : ℂ) * z)

def Hat (s c L ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) * s : ℝ) : ℂ) *
    Complex.exp (Complex.I * (c : ℂ) * ((L - ξ : ℝ) : ℂ)) *
    Complex.exp (-(((s ^ 2 * (ξ - L) ^ 2 / 2 : ℝ) : ℂ)))

def Q (s c L : ℝ) (z : ℂ) : ℂ :=
  G s c L (-Complex.I * (z - 1/2))

end GWeil
end
end

section
noncomputable section
namespace GWeil
open MeasureTheory Complex Filter Set
open scoped Topology

lemma entire (s c L : ℝ) : Differentiable ℂ (Q s c L) := by
  unfold Q G
  fun_prop

lemma line (s c L x y : ℝ) :
    Q s c L ((x:ℂ)+y*I) = G s c L ((y:ℂ) + (1/2-x:ℝ)*I) := by
  unfold Q
  congr 1
  push_cast
  linear_combination (norm := ring_nf) -(y:ℂ)*Complex.I_sq

lemma q_refl (s c L : ℝ) (z : ℂ) : Q s c L (1-z) = Q s (-c) (-L) z := by
  unfold Q G
  push_cast
  congr 2 <;> ring

lemma packet_norm (s c L y v : ℝ) :
    ‖G s c L ((y:ℂ)+v*I)‖ =
      Real.exp ((v^2-(y-c)^2)/(2*s^2) - L*v) := by
  unfold G
  rw [← Complex.exp_add,Complex.norm_exp]
  congr 1
  rw [show (2:ℂ)*(s:ℂ)^2 = ((2*s^2:ℝ):ℂ) by push_cast;rfl,div_eq_mul_inv,←Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,sq,div_eq_mul_inv]
  ring

lemma gaussian_decay (s c L : ℝ) (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-1:ℝ) 2, ∀ y : ℝ,
      ‖Q s c L ((x:ℂ)+y*I)‖ ≤ B*(1+|y|)^(-2:ℝ) := by
  let M := 4/(2*s^2) + 2*|L|
  let D := 2 + 4*c^2 + 8*s^2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D*Real.exp M, by positivity, fun x hx y => ?_⟩
  let v := 1/2-x
  have vv : v^2 ≤ 4 := by unfold v;nlinarith [hx.1,hx.2]
  have hv : |v| ≤ 2 := by rw [abs_le]; unfold v;constructor <;> linarith [hx.1,hx.2]
  have hvL : -(L*v) ≤ 2*|L| := by
    apply (neg_le_abs _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  let u := (y-c)^2/(2*s^2)
  have hu : 0 ≤ u := by unfold u;positivity
  have hM : (v^2-(y-c)^2)/(2*s^2) - L*v ≤ M-u := by
    unfold M u
    rw [sub_div]
    linarith [div_le_div_of_nonneg_right vv (by positivity : 0 ≤ 2*s^2)]
  have hsq : (1+|y|)^2 ≤ D * Real.exp u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hd.le)
    have eu : 8*s^2*u = 4*(y-c)^2 := by unfold u;field_simp;ring
    unfold D
    nlinarith [mul_nonneg (sq_nonneg c) hu,sq_abs y,sq_nonneg (|y|-1),sq_nonneg (y-2*c),sq_nonneg s]
  rw [line,packet_norm,Real.rpow_neg (by positivity),Real.rpow_two,←div_eq_mul_inv]
  apply (Real.exp_le_exp.mpr hM).trans
  rw [Real.exp_sub,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hsq (Real.exp_pos M).le using 1
  ring

end GWeil
end
end

section

/- The Gaussian is evaluated directly as a quadratic exponential on the
   right line.  The absolutely convergent interchange follows the
   right-line calculation of Conjectures.NegMoments.ZetaGuinandWeilInequality. -/
noncomputable section
namespace GWeil
open Complex MeasureTheory

private def lineP (t : ℝ) : ℂ := 2 + (t:ℂ)*I
private def quadP (s : ℝ) : ℂ := ((-1/(2*s^2):ℝ):ℂ)
private def linP (s c L ξ : ℝ) : ℂ :=
  -2 * quadP s * ((c:ℂ)+3/2*I) + I * ((L-ξ:ℝ):ℂ)
private def constP (s c L ξ : ℝ) : ℂ :=
  quadP s * ((c:ℂ)+3/2*I)^2 + 3/2*(L:ℂ)-2*(ξ:ℂ)

private lemma negP (s : ℝ) (hs : 0 < s) : (quadP s).re < 0 := by
  rw [quadP,ofReal_re]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

private lemma shifted (s c L ξ t : ℝ) :
    Q s c L (lineP t) * Complex.exp (-(ξ:ℂ) * lineP t) =
      Complex.exp (quadP s * (t:ℂ)^2 + linP s c L ξ * t + constP s c L ξ) := by
  unfold Q G lineP linP constP quadP
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq,show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul],
    show I^4 = 1 by rw [show 4=2*2 by rfl,pow_mul,I_sq];norm_num]
  ring

lemma right_q_integrable (s c L : ℝ) (hs : 0 < s) :
    Integrable (fun t : ℝ => Q s c L (2+(t:ℂ)*I)) := by
  have h := integrable_cexp_quadratic' (negP s hs) (linP s c L 0) (constP s c L 0)
  simp_rw [← shifted, ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one] at h
  exact h

private lemma normalP (s : ℝ) (hs : 0 < s) :
    ((Real.pi:ℂ) / -quadP s) ^ ((1:ℂ)/2) = ((Real.sqrt (2*Real.pi)*s:ℝ):ℂ) := by
  rw [show (Real.pi:ℂ) / -quadP s = ((2*Real.pi*s^2:ℝ):ℂ) by
    unfold quadP; push_cast; field_simp]
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by push_cast; rfl,
     ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
     Real.sqrt_sq hs.le]

private lemma fourierP (s c L ξ : ℝ) (hs : 0 < s) :
    (∫ t : ℝ, Q s c L (lineP t) * Complex.exp (-(ξ:ℂ) * lineP t)) =
      (Real.exp (-(ξ/2)):ℂ) * Hat s c L ξ := by
  simp_rw [shifted]
  rw [integral_cexp_quadratic (negP _ hs), normalP _ hs]
  have he : constP s c L ξ - linP s c L ξ ^ 2 / (4 * quadP s) =
      ((-(ξ/2):ℝ):ℂ) + I*(c:ℂ)*((L-ξ:ℝ):ℂ) + -((s^2*(ξ-L)^2/2:ℝ):ℂ) := by
    have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    unfold constP linP quadP
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he,Complex.exp_add,Complex.exp_add,Hat,Complex.ofReal_exp]
  ring

private def coefP (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)

private lemma prime_term (s c L : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫ t : ℝ, Q s c L (lineP t) * LSeries.term coefP (lineP t) n) =
      if 2 ≤ n then (((ArithmeticFunction.vonMangoldt n:ℝ) / Real.sqrt n : ℝ):ℂ) *
        Hat s c L (Real.log n) else 0 := by
  by_cases h2 : 2 ≤ n
  swap
  · rw [ite_eq_right h2]
    interval_cases n <;> simp [coefP,LSeries.term_of_ne_zero]
  rw [ite_eq_left h2]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let y := Real.log (n:ℝ)
  have hterm (t : ℝ) : Q s c L (lineP t) * LSeries.term coefP (lineP t) n =
      coefP n * (Q s c L (lineP t) * Complex.exp (-(y:ℂ) * lineP t)) := by
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_def_of_ne_zero hr,div_eq_mul_inv,
      ← Complex.exp_neg,← natCast_log, ← neg_mul]
    dsimp only [y]
    ring
  simp_rw [hterm]
  rw [integral_const_mul,fourierP s c L y hs]
  have hv : Real.exp (-(y/2)) = (Real.sqrt n)⁻¹ := by
    rw [Real.exp_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp]
    dsimp only [y]
    ring_nf
  rw [hv,ofReal_inv,ofReal_div]
  unfold coefP y
  ring

theorem prime (s c L : ℝ) (hs : 0 < s) :
    let P : ℕ → ℂ := fun n => if 2 ≤ n then
      (((ArithmeticFunction.vonMangoldt n:ℝ) / Real.sqrt n : ℝ):ℂ) *
        Hat s c L (Real.log n) else 0
    Summable (fun n => ‖P n‖) ∧
    (∫ t : ℝ, (deriv riemannZeta ((2:ℂ)+t*Complex.I) / riemannZeta ((2:ℂ)+t*Complex.I)) *
      Q s c L ((2:ℂ)+t*Complex.I)) = -(∑' n, P n) := by
  intro P
  let W := fun t : ℝ => Q s c L (lineP t)
  let F := fun (n : ℕ) (t : ℝ) => W t * LSeries.term coefP (lineP t) n
  have wc : Continuous W := by unfold W Q G lineP; fun_prop
  have wi : Integrable W := right_q_integrable s c L hs
  have ha : LSeriesSummable coefP 2 :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hn (n : ℕ) (x : ℝ) :
      ‖LSeries.term coefP (lineP x) n‖ = ‖LSeries.term coefP 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    simp only [LSeries.term_of_ne_zero h0,norm_div]
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp [lineP]
  have fi (n : ℕ) : Integrable (F n) := by
    refine (wi.norm.mul_const ‖LSeries.term coefP 2 n‖).mono' ?_
      (.of_forall fun x => by simp [F,hn])
    apply Continuous.aestronglyMeasurable
    unfold F
    apply wc.mul
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [LSeries.term_zero]; exact continuous_const
    simp only [LSeries.term_of_ne_zero hn']
    have hcx : Continuous lineP := by unfold lineP; fun_prop
    exact continuous_const.div (hcx.const_cpow (.inl (Nat.cast_ne_zero.mpr hn')))
      (fun _ => by simp [Complex.cpow_eq_zero_iff,hn'])
  have sn : Summable (fun n => ∫ x : ℝ, ‖F n x‖) := by
    simpa only [F,norm_mul,hn,integral_mul_const] using ha.norm.mul_left (∫ x : ℝ, ‖W x‖)
  have hterm (n : ℕ) : (∫ t : ℝ, F n t) = P n := prime_term s c L hs n
  constructor
  · apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ sn
    intro n
    rw [← hterm]
    exact norm_integral_le_integral_norm _
  have ls (x : ℝ) : (∑' n, F n x) =
      -((deriv riemannZeta (lineP x) / riemannZeta (lineP x)) * W x) := by
    unfold F
    rw [tsum_mul_left]
    change W x * LSeries coefP _ = _
    rw [show LSeries coefP (lineP x) = _ from
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [lineP])]
    ring
  have eqn := integral_tsum_of_summable_integral_norm fi sn
  simp_rw [ls, hterm] at eqn
  rw [integral_neg] at eqn
  rw [eqn,neg_neg]
  rfl

end GWeil
end

end

section
noncomputable section
namespace GWeil
open MeasureTheory Complex
open scoped ComplexConjugate

def Ar (z : ℂ) := (Complex.digamma (z/2) - (Real.log Real.pi : ℂ))/2
def av (s c L t : ℝ) := Ar (((1/2 : ℝ):ℂ)+t*Complex.I) *
  Q s c L (((1/2 : ℝ):ℂ)+t*Complex.I)

private lemma deriv_gamma_line {z : ℂ} (h : 0 < z.re) :
    HasDerivAt (fun t : ℝ => Complex.Gamma (z+t)) (deriv Complex.Gamma z) (0:ℝ) := by
  have hz : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro m he
    have hm := congrArg Complex.re he
    simp only [neg_re,natCast_re] at hm
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hg := hz.hasDerivAt
  have hd := (hasDerivAt_id' (0:ℂ)).const_add z
  have h' : HasDerivAt (fun x : ℂ => Complex.Gamma (z+x)) (deriv Complex.Gamma z) 0 := by
    have hi : HasDerivAt Complex.Gamma (deriv Complex.Gamma z) (z+(0:ℂ)) := by simpa using hg
    simpa only [Function.comp_def,mul_one] using! hi.comp (0:ℂ) hd
  exact (show HasDerivAt (fun x : ℂ => Complex.Gamma (z+x))
    (deriv Complex.Gamma z) ((0:ℝ):ℂ) by simpa using h').comp_ofReal

private lemma dg_reflect {z : ℂ} (h : 0 < z.re) :
    Complex.digamma (conj z) = conj (Complex.digamma z) := by
  have hs := (deriv_gamma_line h).star
  change HasDerivAt (fun t : ℝ => conj (Complex.Gamma (z+t)))
    (conj (deriv Complex.Gamma z)) 0 at hs
  simp only [← Complex.Gamma_conj,map_add,conj_ofReal] at hs
  have d := (deriv_gamma_line (z := conj z) (by simpa using h)).unique hs
  unfold Complex.digamma logDeriv
  simp only [Pi.div_apply,d,Complex.Gamma_conj,map_div₀]

theorem av_sum (s c L : ℝ) (h₁ : Integrable (av s c L)) (h₂ : Integrable (av s (-c) (-L))) :
    let A : ℝ → ℂ := fun t =>
      let z := (1/4:ℂ)+Complex.I*(t:ℂ)/2
      G s c L t * (((deriv Complex.Gamma z / Complex.Gamma z).re - Real.log Real.pi : ℝ):ℂ)
    Integrable A ∧ (∫ t : ℝ, av s c L t) + (∫ t : ℝ, av s (-c) (-L) t) = (∫ t : ℝ, A t) := by
  intro A
  have he : A = fun t => av s c L t + av s (-c) (-L) (-t) := by
    funext t
    let z := (1/4:ℂ)+Complex.I*(t:ℂ)/2
    have hz : 0 < z.re := by unfold z; norm_num
    have htt : (((1/2:ℝ):ℂ)+t*I)/2 = z := by unfold z; push_cast;ring
    have ht' : (((1/2:ℝ):ℂ)+((-t:ℝ):ℂ)*I)/2 = conj z := by
      unfold z
      simp only [map_add,map_mul,map_div₀,map_one,map_ofNat,conj_I,conj_ofReal]
      push_cast
      ring
    have hq : Q s (-c) (-L) (((1/2:ℝ):ℂ)+((-t:ℝ):ℂ)*I) = G s c L t := by
      rw [← q_refl,show (1:ℂ) - (((1/2:ℝ):ℂ)+((-t:ℝ):ℂ)*I) =
        (((1/2:ℝ):ℂ)+t*I) by push_cast; ring,line]
      simp
    change G s c L t * ((((Complex.digamma z).re - Real.log Real.pi):ℝ):ℂ) = _
    unfold av Ar
    rw [hq, htt,ht', dg_reflect hz, line,sub_self,ofReal_zero,zero_mul,add_zero]
    push_cast
    have hd := Complex.add_conj (Complex.digamma z)
    push_cast at hd
    linear_combination -(G s c L t / 2) * hd
  rw [he]
  refine ⟨h₁.add h₂.comp_neg,?_⟩
  rw [integral_add h₁ h₂.comp_neg, integral_neg_eq_self]

end GWeil
end

end

section
noncomputable section
namespace GWeil
open MeasureTheory Set Filter Complex
open scoped Topology

open private Complex.riemannXi Complex.differentiable_riemannXi Complex.riemannXi_zero
  NegMomentVertical.orders NegMomentVertical.strip_iff NegMomentVertical.mass_sum
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

open private NegMomentsGW.Zeros NegMomentsGW.mult NegMomentsGW.slab
   NegMomentsGW.slabZeros NegMomentsGW.mem_slabZeros NegMomentsGW.rectBdInt
   NegMomentsGW.residue_rectangle_simple_poles NegMomentsGW.logDeriv_eq_order_div_add_analytic NegMomentsGW.pos_mul_eq_residue_div_add_analytic
   NegMomentsGW.zeroCut NegMomentsGW.cut_tendsto NegMomentsGW.xi_ratio
   NegMomentsGW.xi NegMomentsGW.exists_good_shift_height_xi_wide NegMomentsGW.V
   NegMomentsGW.V_refl NegMomentsGW.xi_eq_mul_riemannZeta_of_re_gt_neg_two NegMomentsGW.xi_one_sub
   NegMomentsGW.differentiable_xi NegMomentsGW.xi_neg_logDeriv_eq_one_sub NegMomentsGW.growth
   NegMomentsGW.growth_ge NegMomentsGW.decay_int NegMomentsGW.decay_growth
   NegMomentsGW.xi_right_norm NegMomentsGW.vertical NegMomentsGW.arch
   NegMomentsGW.arch_norm NegMomentsGW.arch_diff NegMomentsGW.zld
   NegMomentsGW.poles NegMomentsGW.poles_refl NegMomentsGW.poles_bound
   NegMomentsGW.rectangle_limit NegMomentsGW.right_split NegMomentsGW.norm_logDeriv_zeta_of_three_halves_le
   NegMomentsGW.analyticAt_riemannZeta
  from Conjectures.NegMoments.ZetaGuinandWeilInequality
open NegMomentsGW

def weightedXi (a h t : ℝ) (s : ℂ) : ℂ :=
  deriv NegMomentsGW.xi s / NegMomentsGW.xi s * Q a h t s
lemma weighted_int {a : ℝ} (ha : 0 < a) (h t : ℝ)
    {x : ℝ} (hx : x = 2 ∨ x = -1) : Integrable (fun y => weightedXi a h t (NegMomentsGW.V x y)) := by
  obtain ⟨B,hB,hQ⟩ := gaussian_decay a h t ha
  have hr : ∀ y : ℝ, NegMomentsGW.xi (NegMomentsGW.V x y) ≠ 0 := by
    intro y
    have right (v : ℝ) : NegMomentsGW.xi (NegMomentsGW.V 2 v) ≠ 0 := by
      rw [NegMomentsGW.xi_eq_mul_riemannZeta_of_re_gt_neg_two (by norm_num [NegMomentsGW.V]) (Complex.ne_zero_of_re_pos (by norm_num [NegMomentsGW.V]))
        (by intro e; have := congrArg Complex.re e; norm_num [NegMomentsGW.V] at this)]
      exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num [NegMomentsGW.V]))
        (mul_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos (by norm_num [NegMomentsGW.V])) (sub_ne_zero.mpr
          (by intro e; have := congrArg Complex.re e; norm_num [NegMomentsGW.V] at this))) (Gammaℝ_ne_zero_of_re_pos (by norm_num [NegMomentsGW.V])))
    rcases hx with rfl|rfl
    · exact right y
    · rw [← NegMomentsGW.xi_one_sub,NegMomentsGW.V_refl]; norm_num; exact right (-y)
  have hcV : Continuous (NegMomentsGW.V x) := by unfold NegMomentsGW.V; fun_prop
  have hXi := NegMomentsGW.differentiable_xi
  have hQd := entire a h t
  have hcont : Continuous (fun y => weightedXi a h t (NegMomentsGW.V x y)) :=
    (((hXi.deriv.continuous.comp hcV).div (hXi.continuous.comp hcV) hr).mul (hQd.continuous.comp hcV))
  apply (NegMomentsGW.decay_int.const_mul (16*B)).mono' hcont.aestronglyMeasurable
  apply ae_of_all
  intro y
  have hx' : x ∈ Icc (-1:ℝ) 2 := by rcases hx with rfl|rfl <;> norm_num
  have H : ‖deriv NegMomentsGW.xi (NegMomentsGW.V x y) / NegMomentsGW.xi (NegMomentsGW.V x y)‖ ≤ 16*NegMomentsGW.growth y := by
    rcases hx with rfl|rfl
    · exact NegMomentsGW.xi_right_norm y
    · rw [←norm_neg (deriv NegMomentsGW.xi _ / NegMomentsGW.xi _),NegMomentsGW.xi_neg_logDeriv_eq_one_sub,NegMomentsGW.V_refl]
      convert NegMomentsGW.xi_right_norm (-y) using 1 <;> norm_num [NegMomentsGW.growth]
  change ‖(deriv NegMomentsGW.xi (NegMomentsGW.V x y)/NegMomentsGW.xi (NegMomentsGW.V x y))*Q a h t (NegMomentsGW.V x y)‖ ≤ _
  rw [norm_mul]
  exact ((mul_le_mul H (hQ x hx' y) (norm_nonneg _) (by have := NegMomentsGW.growth_ge y; linarith)).trans
    (by rw [←NegMomentsGW.decay_growth]; ring_nf; rfl))
lemma fold_left (a h t : ℝ) (P : ℂ → ℂ) (hP : ∀ s, P (1-s) = -P s) :
    NegMomentsGW.vertical (-1) (fun s => P s * Q a h t s) = -NegMomentsGW.vertical 2 (fun s => P s * Q a (-h) (-t) s) := by
  unfold NegMomentsGW.vertical
  rw [← integral_neg_eq_self (fun y : ℝ => P (NegMomentsGW.V (-1) y)*Q a h t (NegMomentsGW.V (-1) y)),←integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have e : NegMomentsGW.V (-1) (-y) = 1 - NegMomentsGW.V 2 y := by rw [NegMomentsGW.V_refl]; norm_num
  change P _ * Q a h t _ = -(P _ * Q a (-h) (-t) _)
  rw [e,hP,q_refl,neg_mul]

lemma good_integral {a : ℝ} (ha : 0 < a) (h t : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 2) {P : ℂ → ℂ} (hc : Continuous (fun y => P (NegMomentsGW.V x y)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖P (NegMomentsGW.V x y)‖ ≤ C * NegMomentsGW.growth y) :
    Integrable (fun y => P (NegMomentsGW.V x y)*Q a h t (NegMomentsGW.V x y)) := by
  obtain ⟨B,hB,hQ⟩ := gaussian_decay a h t ha
  have hV : Continuous (NegMomentsGW.V x) := by unfold NegMomentsGW.V; fun_prop
  have HC := hc.mul ((entire a h t).continuous.comp hV)
  apply (NegMomentsGW.decay_int.const_mul (C*B)).mono' HC.aestronglyMeasurable
  apply ae_of_all
  intro y
  change ‖P (NegMomentsGW.V x y) * Q a h t (NegMomentsGW.V x y)‖ ≤ _
  rw [norm_mul,←NegMomentsGW.decay_growth]
  calc _ ≤ (C*NegMomentsGW.growth y)*(B*(1+|y|)^(-2:ℝ)) :=
         mul_le_mul (hb y) (hQ x hx y) (norm_nonneg _) (mul_nonneg hC (by linarith [NegMomentsGW.growth_ge y]))
       _ = _ := by ring

lemma arch_int {a : ℝ} (ha : 0 < a) (h t x : ℝ)
    (hx : x ∈ Icc (1/2:ℝ) 2) :
    Integrable (fun y => NegMomentsGW.arch (NegMomentsGW.V x y)*Q a h t (NegMomentsGW.V x y)) := by
  apply good_integral ha h t ⟨by linarith [hx.1],hx.2⟩ _ (by norm_num : (0:ℝ) ≤ 10) (NegMomentsGW.arch_norm hx)
  apply continuous_iff_continuousAt.mpr
  intro y
  have hv : Continuous (NegMomentsGW.V x) := by unfold NegMomentsGW.V; fun_prop
  exact (NegMomentsGW.arch_diff (s := NegMomentsGW.V x y) (by simp [NegMomentsGW.V]; linarith [hx.1])).continuousAt.comp hv.continuousAt

lemma zld_int {a : ℝ} (ha : 0 < a) (h t : ℝ) :
    Integrable (fun y => NegMomentsGW.zld (NegMomentsGW.V 2 y)*Q a h t (NegMomentsGW.V 2 y)) := by
  refine good_integral (P := NegMomentsGW.zld) ha h t (by norm_num : (2:ℝ) ∈ Icc (-1:ℝ) 2) ?_ (by norm_num : (0:ℝ) ≤ 4)
    (fun y => (NegMomentsGW.norm_logDeriv_zeta_of_three_halves_le (s := NegMomentsGW.V 2 y) (by norm_num [NegMomentsGW.V])).trans (by linarith [NegMomentsGW.growth_ge y]))
  have hv : Continuous (NegMomentsGW.V 2) := by unfold NegMomentsGW.V; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro y
  have han := NegMomentsGW.analyticAt_riemannZeta (s := NegMomentsGW.V 2 y) (by intro e; have := congrArg Complex.re e; norm_num [NegMomentsGW.V] at this)
  exact (han.deriv.continuousAt.div han.continuousAt (riemannZeta_ne_zero_of_one_lt_re (by norm_num [NegMomentsGW.V]))).comp hv.continuousAt

lemma pole_int {a : ℝ} (ha : 0 < a) (h t : ℝ)
    (x : ℝ) (hx : x = 2 ∨ x = -1) :
    Integrable (fun y => NegMomentsGW.poles (NegMomentsGW.V x y)*Q a h t (NegMomentsGW.V x y)) := by
  have hspan : x ∈ Icc (-1:ℝ) 2 := by rcases hx with rfl|rfl <;> norm_num
  have hv : Continuous (NegMomentsGW.V x) := by unfold NegMomentsGW.V; fun_prop
  refine good_integral (P := NegMomentsGW.poles) ha h t hspan ?_ (by norm_num : (0:ℝ) ≤ 2) ?_
  · unfold NegMomentsGW.poles
    apply Continuous.add
    · apply continuous_const.div hv
      intro y e
      have hh := congrArg Complex.re e
      rcases hx with rfl|rfl <;> norm_num [NegMomentsGW.V] at hh
    · apply continuous_const.div (hv.sub continuous_const)
      intro y e
      have hh := congrArg Complex.re e
      rcases hx with rfl|rfl <;> norm_num [NegMomentsGW.V] at hh
  · intro y
    apply le_trans _ (show (2:ℝ) ≤ 2*NegMomentsGW.growth y by linarith [NegMomentsGW.growth_ge y])
    rcases hx with rfl|rfl
    · exact NegMomentsGW.poles_bound y
    · have e : NegMomentsGW.V (-1) y = 1-NegMomentsGW.V 2 (-y) := by rw [NegMomentsGW.V_refl]; norm_num
      rw [e,NegMomentsGW.poles_refl,norm_neg]
      exact NegMomentsGW.poles_bound _
lemma arch_shift {a : ℝ} (ha : 0 < a) (h t : ℝ) :
    NegMomentsGW.vertical 2 (fun s => NegMomentsGW.arch s*Q a h t s) = NegMomentsGW.vertical (1/2) (fun s => NegMomentsGW.arch s*Q a h t s) := by
  obtain ⟨B,hB,hQ⟩ := gaussian_decay a h t ha
  let F := fun s => NegMomentsGW.arch s*Q a h t s
  have h := NegMomentsGW.rectangle_limit (F := F) (l := 1/2) (r := 2) (B := 10*B) (c := 0) (by norm_num)
    (arch_int ha h t _ (by norm_num)) (arch_int ha h t _ (by norm_num))
    (fun x hx y _ => by
      rw [show ‖F (NegMomentsGW.V x y)‖ = _ from norm_mul _ _,←NegMomentsGW.decay_growth]
      exact (mul_le_mul (NegMomentsGW.arch_norm hx y) (hQ x ⟨by linarith [hx.1],hx.2⟩ y) (norm_nonneg _) (by linarith [NegMomentsGW.growth_ge y])).trans_eq (by ring))
    (fun Y _ => by
      have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨1/2,-Y⟩ ⟨2,Y⟩ (by
        intro s hs
        have hx := hs.1
        change s.re ∈ uIcc (1/2:ℝ) 2 at hx
        rw [uIcc_of_le (by norm_num)] at hx
        exact ((NegMomentsGW.arch_diff (by linarith [hx.1] : 0 < s.re)).mul (entire a h t s)).differentiableWithinAt)
      exact H)
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp h)

lemma poles_sum {a : ℝ} (ha : 0 < a) (h t : ℝ) :
    NegMomentsGW.vertical 2 (fun s => NegMomentsGW.poles s*Q a h t s) + NegMomentsGW.vertical 2 (fun s => NegMomentsGW.poles s*Q a (-h) (-t) s) =
      2*Real.pi*(Q a h t 0 + Q a h t 1) := by
  classical
  obtain ⟨B,hB,hQ⟩ := gaussian_decay a h t ha
  let F := fun s => NegMomentsGW.poles s*Q a h t s
  have hcon := entire a h t
  have hcut (Y : ℝ) (hY : 1 < Y) :
      NegMomentsGW.rectBdInt (-1) 2 (-Y) Y F = 2 * Real.pi * I * (Q a h t 0 + Q a h t 1) := by
    have hlocal (p q : ℂ) (hne : p ≠ q) :
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
        (1/(s-p)+1/(s-q))*Q a h t s = Q a h t p/(s-p)+g s := by
      refine ⟨fun s => dslope (Q a h t) p s + Q a h t s/(s-q),
        ((hcon.analyticAt p).dslope p).add ((hcon.analyticAt p).div
          (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)), ?_⟩
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with s hs hs'
      rw [dslope_of_ne _ hs,slope_def_field]
      field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr hs']
      ring
    have HR := NegMomentsGW.residue_rectangle_simple_poles F (-1) 2 (-Y) Y {0,1} (Q a h t)
      (by norm_num) (by linarith) (fun p hp => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl <;> norm_num <;> linarith)
      (fun p hp => by
        have h0 : p ≠ 0 := fun e => hp.2 (by simp [e])
        have h1 : p ≠ 1 := fun e => hp.2 (by simp [e])
        have hpole := (differentiableAt_const (1:ℂ)).div differentiableAt_id h0
        exact ((hpole.add ((differentiableAt_const (1:ℂ)).div (differentiableAt_id.sub_const 1)
          (sub_ne_zero.mpr h1))).mul (hcon p)).differentiableWithinAt)
      (fun p hp => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl
        · simpa [F,NegMomentsGW.poles] using hlocal 0 1 zero_ne_one
        · simpa [F,NegMomentsGW.poles,add_comm] using hlocal 1 0 one_ne_zero)
    simpa using HR
  have H := NegMomentsGW.rectangle_limit (F := F) (B := 2*B) (by norm_num : (-1:ℝ) ≤ 2)
    (pole_int ha h t _ (.inr rfl)) (pole_int ha h t _ (.inl rfl))
    (fun x hx y hy => by
      have h1 := (Complex.abs_im_le_norm (NegMomentsGW.V x y))
      have h2 := (Complex.abs_im_le_norm (NegMomentsGW.V x y-1))
      change |(NegMomentsGW.V x y).im| ≤ _ at h1
      rw [show (NegMomentsGW.V x y).im = y by simp [NegMomentsGW.V]] at h1
      rw [show (NegMomentsGW.V x y-1).im = y by simp [NegMomentsGW.V]] at h2
      have hp : ‖NegMomentsGW.poles (NegMomentsGW.V x y)‖ ≤ 2 := (norm_add_le _ _).trans (by
        simp only [norm_div,norm_one]
        linarith [one_div_le_one_div_of_le zero_lt_one (hy.trans h1),one_div_le_one_div_of_le zero_lt_one (hy.trans h2)])
      change ‖NegMomentsGW.poles _ * Q a h t _‖ ≤ _
      rw [norm_mul,←NegMomentsGW.decay_growth]
      have hl := mul_le_mul (hp.trans (show (2:ℝ) ≤ 2*NegMomentsGW.growth y by linarith [NegMomentsGW.growth_ge y])) (hQ x hx y)
        (norm_nonneg _) (show 0 ≤ 2*NegMomentsGW.growth y by linarith [NegMomentsGW.growth_ge y])
      convert hl using 1 <;> first | rfl | ring) hcut
  dsimp only [F] at H
  rw [fold_left a h t NegMomentsGW.poles NegMomentsGW.poles_refl] at H
  apply mul_left_cancel₀ I_ne_zero
  linear_combination H

end GWeil
end
end

section
noncomputable section
namespace GWeil
open MeasureTheory Set Filter Complex
open scoped Topology

open private Complex.riemannXi Complex.differentiable_riemannXi Complex.riemannXi_zero
  NegMomentVertical.orders NegMomentVertical.strip_iff NegMomentVertical.mass_sum
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

open private NegMomentsGW.Zeros NegMomentsGW.mult NegMomentsGW.slab
   NegMomentsGW.slabZeros NegMomentsGW.mem_slabZeros NegMomentsGW.rectBdInt
   NegMomentsGW.residue_rectangle_simple_poles NegMomentsGW.logDeriv_eq_order_div_add_analytic NegMomentsGW.pos_mul_eq_residue_div_add_analytic
   NegMomentsGW.zeroCut NegMomentsGW.cut_tendsto NegMomentsGW.xi_ratio
   NegMomentsGW.xi NegMomentsGW.exists_good_shift_height_xi_wide NegMomentsGW.V
   NegMomentsGW.V_refl NegMomentsGW.xi_eq_mul_riemannZeta_of_re_gt_neg_two NegMomentsGW.xi_one_sub
   NegMomentsGW.differentiable_xi NegMomentsGW.xi_neg_logDeriv_eq_one_sub NegMomentsGW.growth
   NegMomentsGW.growth_ge NegMomentsGW.decay_int NegMomentsGW.decay_growth
   NegMomentsGW.xi_right_norm NegMomentsGW.vertical NegMomentsGW.arch
   NegMomentsGW.arch_norm NegMomentsGW.arch_diff NegMomentsGW.zld
   NegMomentsGW.poles NegMomentsGW.poles_refl NegMomentsGW.poles_bound
   NegMomentsGW.rectangle_limit NegMomentsGW.right_split NegMomentsGW.norm_logDeriv_zeta_of_three_halves_le
   NegMomentsGW.analyticAt_riemannZeta
  from Conjectures.NegMoments.ZetaGuinandWeilInequality
open NegMomentsGW

lemma Q_xi_residues {a Y : ℝ} (_ha : 0 < a) (h t : ℝ) (hY : 0 < Y)
    (hfree : ∀ p ∈ NegMomentsGW.slab Y, (p.im = Y ∨ p.im = -Y) → Complex.riemannXi p ≠ 0) :
    NegMomentsGW.rectBdInt (-1) 2 (-Y) Y (fun s => deriv Complex.riemannXi s / Complex.riemannXi s * Q a h t s) =
      2 * Real.pi * I * ∑ p ∈ NegMomentsGW.slabZeros Y, (analyticOrderNatAt riemannZeta p : ℂ) * Q a h t p := by
  have hd := Complex.differentiable_riemannXi
  have hQ := entire a h t
  have hl : AnalyticOnNhd ℂ Complex.riemannXi univ := analyticOnNhd_univ_iff_differentiable.mpr hd
  apply NegMomentsGW.residue_rectangle_simple_poles _ _ _ _ _ _ _ (by norm_num) (by linarith)
  · intro p hp
    obtain ⟨hmem,hzero⟩ := (NegMomentsGW.mem_slabZeros p Y).mp hp
    obtain ⟨hx,hx',_⟩ := (NegMomentVertical.strip_iff p).mpr hzero
    have hlo := hmem.2.1
    have hhi := hmem.2.2
    exact ⟨by linarith, by linarith, lt_of_le_of_ne hlo
      (fun e => hfree p hmem (.inr e.symm) hzero), lt_of_le_of_ne hhi
      (fun e => hfree p hmem (.inl e) hzero)⟩
  · intro p hp
    have hn : Complex.riemannXi p ≠ 0 := fun e => hp.2 ((NegMomentsGW.mem_slabZeros p Y).mpr ⟨hp.1,e⟩)
    exact (((hd.deriv p).div (hd p) hn).mul (hQ p)).differentiableWithinAt
  · intro p hp
    have hnot : ¬ ∀ᶠ s in 𝓝 p, Complex.riemannXi s = 0 := by
      intro e
      have h0 := hl.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ p) e (mem_univ 0)
      rw [Complex.riemannXi_zero] at h0
      norm_num at h0
    obtain ⟨g,hg,he⟩ := NegMomentsGW.logDeriv_eq_order_div_add_analytic Complex.riemannXi p (hd.analyticAt _) hnot
    have hz := ((NegMomentVertical.strip_iff p).mpr ((NegMomentsGW.mem_slabZeros p Y).mp hp).2)
    rw [← NegMomentVertical.orders (⟨p,hz⟩ : NegMomentsGW.Zeros)]
    exact NegMomentsGW.pos_mul_eq_residue_div_add_analytic hg (hQ.analyticAt p) (he.mono fun _ hz => hz.2)


lemma zero_re (hRH : RiemannHypothesis) (r : NegMomentsGW.Zeros) : r.1.re = 1/2 := by
  exact hRH _ r.2.2.2 (by
    rintro ⟨n,h⟩
    have e := congrArg Complex.re h
    have hpos := r.2.1
    simp at e
    linarith [Nat.cast_nonneg (α := ℝ) n]) (fun e => by
      have := r.2.2.1
      rw [e] at this
      exact lt_irrefl _ this)

def zw (a h t : ℝ) (r : NegMomentsGW.Zeros) : ℂ :=
  (analyticOrderNatAt riemannZeta r.1 : ℂ) * Q a h t r.1

lemma sumable (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (h t : ℝ) :
    Summable (zw a h t) := by
  obtain ⟨B,h0,hB⟩ := gaussian_decay a h t ha
  have hm := (NegMomentVertical.mass_sum hRH (by norm_num : (0:ℝ) < 1) 0).summable.mul_right B
  apply Summable.of_norm_bounded hm
  intro r
  have hm0 : 0 ≤ NegMomentsGW.mult r := Nat.cast_nonneg _
  have hb := hB r.1.re (by rw [zero_re hRH r]; norm_num) r.1.im
  rw [Complex.re_add_im,Real.rpow_neg (by positivity),Real.rpow_two,←div_eq_mul_inv] at hb
  change _ ≤ (NegMomentsGW.mult r * (1/(1^2+(0-r.1.im)^2))) * B
  rw [zw,norm_mul,Complex.norm_natCast]
  change NegMomentsGW.mult r * ‖Q a h t r.1‖ ≤ _
  rw [one_pow,zero_sub,neg_sq,mul_assoc,div_mul_eq_mul_div,one_mul]
  apply mul_le_mul_of_nonneg_left _ hm0
  apply hb.trans
  exact div_le_div_of_nonneg_left h0 (by positivity)
    (by nlinarith [abs_nonneg r.1.im,sq_abs r.1.im])

lemma zero_sum (a h t Y : ℝ) :
    (∑ p ∈ NegMomentsGW.slabZeros Y, (analyticOrderNatAt riemannZeta p : ℂ) * Q a h t p) =
      (∑ r ∈ NegMomentsGW.zeroCut Y, zw a h t r) := by
  refine Finset.sum_bij' (fun p hp => (⟨p,(NegMomentVertical.strip_iff p).mpr ((NegMomentsGW.mem_slabZeros p Y).mp hp).2⟩ : NegMomentsGW.Zeros))
    (fun r _ => r.val) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_preimage.mpr hp
  · exact fun _ hr => Finset.mem_preimage.mp hr
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
lemma contour_limit (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (h t : ℝ)
    (hR : Integrable (fun y : ℝ => weightedXi a h t (2+y*I)))
    (hL : Integrable (fun y : ℝ => weightedXi a h t (-1+y*I))) :
    I*(∫ y : ℝ, weightedXi a h t (2+y*I)) - I*(∫ y : ℝ, weightedXi a h t (-1+y*I)) =
      2*Real.pi*I*(∑' r : NegMomentsGW.Zeros, zw a h t r) := by
  classical
  let m (n : ℕ) := n+4
  choose Y hYlo hYhi hgood using fun n => NegMomentsGW.exists_good_shift_height_xi_wide hRH (M := m n) (by dsimp [m]; omega)
  have ym : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
  have hY := tendsto_atTop_mono hYlo ym
  have hYpos (n : ℕ) : 0 < Y n := lt_of_lt_of_le (by dsimp [m]; positivity) (hYlo n)
  obtain ⟨B,hB0,hB⟩ := gaussian_decay a h t ha
  let F := weightedXi a h t
  let H (y : ℝ) := ∫ x in (-1:ℝ)..2, F ((x:ℂ)+y*I)
  have hor (v : ℕ → ℝ) (hv : ∀ n, v n = Y n ∨ v n = -Y n) :
      Tendsto (fun n => H (v n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun n => (7200000000*B) / Y n)
    · filter_upwards with n
      have hvabs : |v n| = Y n := by rcases hv n with e|e <;> simp [e,(hYpos n).le]
      have bound (x : ℝ) (hx : x ∈ uIoc (-1:ℝ) 2) :
          ‖F ((x:ℂ)+v n*I)‖ ≤ (2400000000*B) / Y n := by
        rw [uIoc_of_le (by norm_num)] at hx
        have hg := (hgood n x (v n) hx.1.le hx.2 (hv n)).2
        have hb := hB x ⟨hx.1.le,hx.2⟩ (v n)
        rw [hvabs,Real.rpow_neg (by linarith [hYpos n]),Real.rpow_two,←div_eq_mul_inv] at hb
        change ‖_ * Q a h t _‖ ≤ _
        rw [norm_mul]
        apply (mul_le_mul hg hb (norm_nonneg _) (by positivity)).trans
        rw [← mul_div_assoc,div_le_div_iff₀ (by nlinarith [hYpos n]) (hYpos n)]
        have hs' : (m n : ℝ) * Y n ≤ 4*(1+Y n)^2 :=
          (mul_le_mul_of_nonneg_right (hYlo n) (hYpos n).le).trans (by nlinarith [hYpos n])
        nlinarith only [mul_le_mul_of_nonneg_right hs' hB0]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans (by norm_num; ring_nf; rfl)
    · exact tendsto_const_nhds.div_atTop hY
  have hres (n : ℕ) := Q_xi_residues ha h t (hYpos n) (fun p hp h => by
    have hx := (hgood n p.re p.im hp.1.1 hp.1.2 h).1
    rw [Complex.re_add_im] at hx
    change NegMomentsGW.xi p / 2 ≠ 0
    exact div_ne_zero hx two_ne_zero)
  have sumlim := (sumable hRH ha h t).hasSum.comp (NegMomentsGW.cut_tendsto hY)
  have edge := (((hor Y (fun _ => Or.inl rfl)).sub (hor (fun n => -Y n) (fun _ => Or.inr rfl))))
  have vl := (intervalIntegral_tendsto_integral hL (tendsto_neg_atTop_atBot.comp hY) hY).const_mul I
  have vr := (intervalIntegral_tendsto_integral hR (tendsto_neg_atTop_atBot.comp hY) hY).const_mul I
  have hl := (((edge.neg).add vr).sub vl)
  have hr := sumlim.const_mul (2*(Real.pi:ℂ)*I)
  apply tendsto_nhds_unique (f := fun n => 2*(Real.pi:ℂ)*I* (∑ r ∈ NegMomentsGW.zeroCut (Y n), zw a h t r)) _ hr
  apply Tendsto.congr (fun n => ?_) (by simpa using hl)
  simpa [Function.comp_def,NegMomentsGW.rectBdInt,NegMomentsGW.xi_ratio,F,H,weightedXi,zero_sum,neg_sub] using hres n

end GWeil
end
end

section
noncomputable section
namespace GWeil
open MeasureTheory Set Filter Complex
open scoped Topology

open private Complex.riemannXi Complex.differentiable_riemannXi Complex.riemannXi_zero
  NegMomentVertical.orders NegMomentVertical.strip_iff NegMomentVertical.mass_sum
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

open private NegMomentsGW.Zeros NegMomentsGW.mult NegMomentsGW.slab
   NegMomentsGW.slabZeros NegMomentsGW.mem_slabZeros NegMomentsGW.rectBdInt
   NegMomentsGW.residue_rectangle_simple_poles NegMomentsGW.logDeriv_eq_order_div_add_analytic NegMomentsGW.pos_mul_eq_residue_div_add_analytic
   NegMomentsGW.zeroCut NegMomentsGW.cut_tendsto NegMomentsGW.xi_ratio
   NegMomentsGW.xi NegMomentsGW.exists_good_shift_height_xi_wide NegMomentsGW.V
   NegMomentsGW.V_refl NegMomentsGW.xi_eq_mul_riemannZeta_of_re_gt_neg_two NegMomentsGW.xi_one_sub
   NegMomentsGW.differentiable_xi NegMomentsGW.xi_neg_logDeriv_eq_one_sub NegMomentsGW.growth
   NegMomentsGW.growth_ge NegMomentsGW.decay_int NegMomentsGW.decay_growth
   NegMomentsGW.xi_right_norm NegMomentsGW.vertical NegMomentsGW.arch
   NegMomentsGW.arch_norm NegMomentsGW.arch_diff NegMomentsGW.zld
   NegMomentsGW.poles NegMomentsGW.poles_refl NegMomentsGW.poles_bound
   NegMomentsGW.rectangle_limit NegMomentsGW.right_split NegMomentsGW.norm_logDeriv_zeta_of_three_halves_le
   NegMomentsGW.analyticAt_riemannZeta
  from Conjectures.NegMoments.ZetaGuinandWeilInequality
open NegMomentsGW

def ordinate (s c L y : ℝ) : ℂ :=
  (analyticOrderNatAt riemannZeta ((1/2:ℂ)+y*I) : ℂ) * G s c L y

lemma reindex (hRH : RiemannHypothesis) {s : ℝ} (hs : 0 < s) (c L : ℝ) :
    HasSum (ordinate s c L) (∑' r : NegMomentsGW.Zeros, zw s c L r) := by
  let i : NegMomentsGW.Zeros → ℝ := fun r => r.val.im
  have hi : Function.Injective i := by
    intro r p e
    exact Subtype.ext (Complex.ext ((zero_re hRH r).trans (zero_re hRH p).symm) e)
  have he : ordinate s c L ∘ i = zw s c L := by
    ext1 r
    have hr : r.1 = (1/2:ℂ)+r.1.im*I := by
      apply Complex.ext <;> simp [zero_re hRH r]
    have hq : Q s c L r.1 = G s c L r.1.im := by
      conv_lhs => rw [← Complex.re_add_im r.1,GWeil.line,zero_re hRH r,sub_self]
      simp
    dsimp only [Function.comp, i, ordinate, zw]
    rw [hq,← hr]
  apply (hi.hasSum_iff (f := ordinate s c L) ?_).mp
  · rw [he]
    exact (sumable hRH hs c L).hasSum
  intro y hy
  have hz : riemannZeta ((1/2:ℂ)+y*I) ≠ 0 := by
    intro h
    apply hy
    refine ⟨⟨(1/2:ℂ)+y*I,by norm_num,by norm_num,h⟩,?_⟩
    simp [i]
  rw [ordinate,analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr hz)]
  simp

def pSide (s c L : ℝ) (n : ℕ) : ℂ :=
  if 2 ≤ n then (((ArithmeticFunction.vonMangoldt n:ℝ) / Real.sqrt n : ℝ):ℂ) *
    Hat s c L (Real.log n) else 0

lemma split_line (s c L : ℝ) (hs : 0 < s) :
    NegMomentsGW.vertical 2 (weightedXi s c L) =
      -(∑' n, pSide s c L n) +
       NegMomentsGW.vertical 2 (fun z => NegMomentsGW.poles z*Q s c L z) +
       NegMomentsGW.vertical (1/2) (fun z => NegMomentsGW.arch z*Q s c L z) := by
  have hprime : NegMomentsGW.vertical 2 (fun z => NegMomentsGW.zld z*Q s c L z) =
      -(∑' n, pSide s c L n) := by
    unfold NegMomentsGW.vertical NegMomentsGW.zld NegMomentsGW.V
    rw [Complex.ofReal_ofNat]
    exact (prime s c L hs).2
  rw [←arch_shift hs c L,←hprime]
  unfold NegMomentsGW.vertical
  let U := fun y => NegMomentsGW.zld (NegMomentsGW.V 2 y)*Q s c L (NegMomentsGW.V 2 y)
  let T := fun y => NegMomentsGW.poles (NegMomentsGW.V 2 y)*Q s c L (NegMomentsGW.V 2 y)
  let H := fun y => NegMomentsGW.arch (NegMomentsGW.V 2 y)*Q s c L (NegMomentsGW.V 2 y)
  have hU : Integrable U := zld_int hs c L
  have hT : Integrable T := pole_int hs c L _ (.inl rfl)
  have hG : Integrable H := arch_int hs c L 2 (by norm_num)
  calc _ = ∫ y : ℝ, (U+T) y + H y := integral_congr_ae (ae_of_all _ fun y => by
         dsimp [U,T,H,weightedXi,NegMomentsGW.zld]; rw [NegMomentsGW.right_split]; ring)
       _ = _ := by rw [integral_add (hU.add hT) hG]; congr 1; exact integral_add hU hT

lemma side_flip (s c L ξ : ℝ) : Hat s (-c) (-L) ξ = Hat s c L (-ξ) := by
  unfold Hat
  push_cast
  congr 3 <;> ring

lemma folded (hRH : RiemannHypothesis) {s : ℝ} (hs : 0 < s) (c L : ℝ) :
    NegMomentsGW.vertical 2 (weightedXi s c L) + NegMomentsGW.vertical 2 (weightedXi s (-c) (-L)) =
      2*Real.pi*(∑' y : ℝ, ordinate s c L y) := by
  let J := fun z => deriv NegMomentsGW.xi z / NegMomentsGW.xi z
  have hR : Integrable (fun y : ℝ => weightedXi s c L (2+y*I)) := by
    simpa [NegMomentsGW.V] using weighted_int hs c L (.inl rfl)
  have hL : Integrable (fun y : ℝ => weightedXi s c L (-1+y*I)) := by
    simpa [NegMomentsGW.V] using weighted_int hs c L (.inr rfl)
  have e := contour_limit hRH hs c L hR hL
  have fl : NegMomentsGW.vertical (-1) (weightedXi s c L) =
      -NegMomentsGW.vertical 2 (weightedXi s (-c) (-L)) :=
    fold_left s c L J (fun z => (NegMomentsGW.xi_neg_logDeriv_eq_one_sub (w := z)).symm)
  simp only [NegMomentsGW.vertical,NegMomentsGW.V,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat] at fl ⊢
  rw [fl] at e
  rw [(reindex hRH hs c L).tsum_eq]
  apply mul_left_cancel₀ I_ne_zero
  linear_combination e

end GWeil
end
end

open GWeil
open private NegMomentsGW.vertical NegMomentsGW.arch from Conjectures.NegMoments.ZetaGuinandWeilInequality

theorem Conjectures.TriangleLogSaving.T031V2 :
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
∀ (s c L : ℝ), 0 < s →
  let g : ℂ → ℂ := fun z =>
    Complex.exp (-(z - (c : ℂ)) ^ 2 / (2 * ((s : ℂ) ^ 2))) *
    Complex.exp (Complex.I * (L : ℂ) * z)
  let ghat : ℝ → ℂ := fun ξ =>
    ((Real.sqrt (2 * Real.pi) * s : ℝ) : ℂ) *
    Complex.exp (Complex.I * (c : ℂ) * ((L - ξ : ℝ) : ℂ)) *
    Complex.exp (-(((s ^ 2 * (ξ - L) ^ 2 / 2 : ℝ) : ℂ)))
  let Z : ℝ → ℂ := fun y => (mult y:ℂ) * g y
  let P : ℕ → ℂ := fun n => if 2 ≤ n then
    (((ArithmeticFunction.vonMangoldt n:ℝ) / Real.sqrt n : ℝ):ℂ) *
      (ghat (Real.log n) + ghat (-Real.log n)) else 0
  let A : ℝ → ℂ := fun t =>
    let z := (1/4:ℂ)+Complex.I*(t:ℂ)/2
    g t * (((deriv Complex.Gamma z / Complex.Gamma z).re - Real.log Real.pi : ℝ):ℂ)
  Summable (fun y => ‖Z y‖) ∧ Summable (fun n => ‖P n‖) ∧ MeasureTheory.Integrable A ∧
    (∑' y, Z y) = g (Complex.I/2) + g (-Complex.I/2) +
      ((∫ t : ℝ, A t) - ∑' n, P n) / (2*(Real.pi:ℂ)) := by
  intro hRH ρ mult s c L hs g ghat Z P A
  have hP : P = fun n => pSide s c L n + pSide s (-c) (-L) n := by
    funext n
    dsimp only [P,ghat,pSide]
    split
    · rw [side_flip]
      unfold Hat
      ring
    · simp
  have h₁ : Summable (pSide s c L) := (prime s c L hs).1.of_norm
  have h₂ : Summable (pSide s (-c) (-L)) := (prime s (-c) (-L) hs).1.of_norm
  have hA : MeasureTheory.Integrable A ∧
      NegMomentsGW.vertical (1/2) (fun z => NegMomentsGW.arch z * Q s c L z) +
      NegMomentsGW.vertical (1/2) (fun z => NegMomentsGW.arch z * Q s (-c) (-L) z)
        = (∫ t : ℝ, A t) :=
    av_sum s c L (arch_int hs c L _ (by norm_num)) (arch_int hs (-c) (-L) _ (by norm_num))
  refine ⟨(reindex hRH hs c L).summable.norm, by rw [hP];exact (h₁.add h₂).norm,hA.1,?_⟩
  have hfold := folded hRH hs c L
  rw [split_line s c L hs,split_line s (-c) (-L) hs] at hfold
  have hpoles := poles_sum hs c L
  have hq0 : Q s c L 0 = g (Complex.I/2) := by
    change Q s c L 0 = G s c L _
    unfold Q
    congr 1
    ring
  have hq1 : Q s c L 1 = g (-Complex.I/2) := by
    change Q s c L 1 = G s c L _
    unfold Q
    congr 1
    ring
  rw [hq0,hq1] at hpoles
  have hp : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  change (∑' y, ordinate s c L y) = _
  rw [hP,h₁.tsum_add h₂,← sub_eq_iff_eq_add',eq_div_iff hp]
  linear_combination -hfold + hpoles + hA.2
