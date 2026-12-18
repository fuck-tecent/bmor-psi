import Conjectures.TriangleLogSaving.Q03.ZeroFormula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Module
noncomputable section
namespace CutArc
open Real Finset
open scoped ComplexConjugate

def wave (t : ℝ) := Complex.exp (↑(2*π*t) * Complex.I)
lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  unfold wave
  rw [mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add]
  simp [← Complex.exp_conj,map_ofNat]

lemma wave_nat (n : ℕ) : wave n = 1 := by
  unfold wave
  rw [show ↑(2*π*(n:ℝ)) * Complex.I = (n:ℂ) * (2*π*Complex.I) by push_cast; ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

lemma wave_zero : wave 0 = 1 := by simpa using wave_nat 0

lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_cts : Continuous wave := by unfold wave; fun_prop

def cotan (x : ℝ) := cos (π*x) / sin (π*x)
def scale (x : ℝ) : ℂ := 1/2 + (cotan x:ℂ) * Complex.I / 2

lemma sin_low {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    2/R ≤ sin (π*x) := by
  have aux (z : ℝ) (hz : 1/R ≤ z) (hl : z ≤ 1/2) : 2/R ≤ sin (π*z) := by
    have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
    have ht := Real.mul_le_sin (show 0 ≤ π*z by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hl pi_pos.le])
    rw [show (2:ℝ) / π * (π*z) = 2*z by field_simp] at ht
    rw [show (2:ℝ)/R = 2*(1/R) by ring]
    linarith
  rcases le_total x (1/2) with h|h
  · exact aux x hx h
  · have h' := aux (1-x) (by linarith) (by linarith)
    rwa [mul_sub,mul_one,Real.sin_pi_sub] at h'

lemma cotan_bound {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    |cotan x| ≤ R := by
  have hs := sin_low hR hx hy
  have hp : 0 < sin (π*x) := lt_of_lt_of_le (by positivity) hs
  rw [cotan,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [div_le_iff₀ hR] at hs
  linarith [abs_cos_le_one (π*x)]

lemma cotan_down {R x y : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (h : x ≤ y) (hy : y ≤ 1-1/R) :
    cotan y ≤ cotan x := by
  have h0 : 0 < 2/R := by positivity
  rw [cotan,cotan,div_le_div_iff₀ (h0.trans_le (sin_low hR (hx.trans h) hy))
    (h0.trans_le (sin_low hR hx (h.trans hy)))]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy1 : y ≤ 1 := by linarith [show 0 < 1/R by positivity]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ π*y-π*x from sub_nonneg.mpr (mul_le_mul_of_nonneg_left h pi_pos.le))
    (by nlinarith only [mul_le_mul_of_nonneg_left hy1 pi_pos.le,mul_nonneg pi_pos.le hx0.le])
  rw [Real.sin_sub] at hs
  linarith

lemma scale_id {x : ℝ} (hx : sin (π*x) ≠ 0) : scale x * (1-wave x) = 1 := by
  have hc : (sin (π*x) : ℂ)^2 + (cos (π*x) : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π*x)
  have hs : (sin (π*x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [scale,cotan,Complex.ofReal_div,wave,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,show 2*π*x = 2*(π*x) by ring,Real.sin_two_mul,Real.cos_two_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  field_simp
  linear_combination (2*(cos (π*x):ℂ)*Complex.I) * (-hc) -
    2 * (cos (π*x):ℂ)^2 * (sin (π*x):ℂ) * Complex.I_sq

lemma scale_bound {R x : ℝ} (hR : 1 ≤ R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    ‖scale x‖ ≤ R := by
  have hb := cotan_bound (by linarith : 0 < R) hx hy
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

lemma scale_change {x y : ℝ} (h : cotan y ≤ cotan x) :
    ‖scale y - scale x‖ = (cotan x - cotan y)/2 := by
  rw [show scale y - scale x = -((↑(cotan x - cotan y):ℂ)*Complex.I/2) by
    unfold scale; push_cast; ring, norm_neg,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
  norm_num

lemma step_sum (a b : ℕ) (h : a < b) (u v : ℕ → ℂ) :
    ∑ i ∈ Ico a b, u i * (v i - v (i+1)) =
      u a*v a - u (b-1)*v b + ∑ i ∈ Ico a (b-1), (u (i+1)-u i)*v (i+1) := by
  have hab : a ≤ b-1 := by omega
  have hm := sum_Ico_sub (fun i => u i * v i) hab
  have he (i : ℕ) : u i * (v i - v (i+1)) =
      (u (i+1)-u i)*v (i+1) - (u (i+1)*v (i+1) - u i*v i) := by ring
  have hp := sum_Ico_succ_top hab (fun i => u i*(v i - v (i+1)))
  rw [show b-1+1=b by omega] at hp
  rw [hp,sum_congr rfl (fun i _ => he i),sum_sub_distrib,hm]
  ring

lemma arc_sum {a b : ℕ} (hab : a ≤ b) {R : ℝ} (hR : 1 ≤ R) (y : ℕ → ℂ) (v : ℕ → ℝ)
    (hn : ∀ d, ‖y d‖ = 1)
    (hv : ∀ i ∈ Ico a b, 1/R ≤ v i ∧ v i ≤ 1-1/R ∧ y (i+1) = y i * wave (v i))
    (hm : ∀ i ∈ Ico a (b-1), v i ≤ v (i+1)) : ‖∑ i ∈ Ico a b, y i‖ ≤ 3*R := by
  rcases hab.eq_or_lt with hab|hab
  · rw [hab,Ico_self,sum_empty,norm_zero]; linarith
  have ha := hv a (mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hb := hv (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have hr : 0 < R := by linarith
  have he : (∑ i ∈ Ico a b, y i) =
      ∑ i ∈ Ico a b, scale (v i)*(y i - y (i+1)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hv i hi
    have hs := scale_id (x := v i) (ne_of_gt (lt_of_lt_of_le (by positivity) (sin_low hr h1 h2)))
    rw [h3,← mul_one_sub,mul_left_comm,hs,mul_one]
  rw [he,step_sum a b hab (fun i => scale (v i)) y]
  apply (norm_add_le _ _).trans
  have hA := scale_bound hR ha.1 ha.2.1
  have hB := scale_bound hR hb.1 hb.2.1
  have hE := norm_sub_le (scale (v a)*y a) (scale (v (b-1))*y b)
  rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one] at hE
  have hF : ‖∑ i ∈ Ico a (b-1), (scale (v (i+1))-scale (v i))*y (i+1)‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    have hchange : ∀ i ∈ Ico a (b-1), ‖(scale (v (i+1))-scale (v i))*y (i+1)‖ =
        (cotan (v i) - cotan (v (i+1)))/2 := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      rw [norm_mul, hn, mul_one, scale_change (cotan_down hr
        (hv i (mem_Ico.mpr ⟨hl,by omega⟩)).1 (hm i hi)
        (hv (i+1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2.1)]
    rw [sum_congr rfl hchange, ← sum_div,
      show (∑ i ∈ Ico a (b-1), (cotan (v i)-cotan (v (i+1)))) =
        cotan (v a)-cotan (v (b-1)) by
        have hh := sum_Ico_sub (fun i => cotan (v i)) (show a ≤ b-1 by omega)
        rw [sum_sub_distrib] at hh ⊢; linarith]
    linarith [(abs_le.mp (cotan_bound hr ha.1 ha.2.1)).2,
      (abs_le.mp (cotan_bound hr hb.1 hb.2.1)).1]
  linarith only [hE,hA,hB,hF]

end CutArc

namespace CutAvg
open Finset CutArc
open scoped ComplexConjugate

def upper (N : ℕ) := Ico (N/2+1) (N+1)
def spin (d : ℝ) (n : ℕ) := e (d*Real.log n)
def logStep (m : ℕ) := Real.log (((m:ℝ)+1)/m)

theorem step_limits {m : ℕ} (hm : 0 < m) :
    1/((m:ℝ)+1) ≤ logStep m ∧ logStep m ≤ 1/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at h
  rw [show (m:ℝ)/(m+1)-1= -(1/(m+1:ℝ)) by field_simp;ring] at h
  rw [show ((m:ℝ)+1)/m-1= 1/(m:ℝ) by field_simp;ring] at h'
  refine ⟨?_,h'⟩
  rw [logStep,Real.log_div (by positivity) hp.ne']
  linarith

theorem step_decreasing {m : ℕ} (hm : 0 < m) : logStep (m+1) ≤ logStep m := by
  apply ((step_limits (by omega : 0 < m+1)).2).trans
  rw [Nat.cast_add_one]
  exact (step_limits hm).1

theorem spin_norm (d : ℝ) (m : ℕ) : ‖spin d m‖ = 1 := by
  rw [spin,e,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem spin_conj (d : ℝ) (m : ℕ) : conj (spin d m) = spin (-d) m := by
  rw [spin,spin,e,e,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul d,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem spin_step (d : ℝ) {m : ℕ} (hm : 0 < m) :
    spin (-d) (m+1) = spin (-d) m * wave (1-d*logStep m/(2*Real.pi)) := by
  have h : wave 1 = 1 := by simpa using wave_nat 1
  rw [wave_sub,h,one_mul,spin,spin,e,e,wave,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add,
    show 2*Real.pi*(d*logStep m/(2*Real.pi)) = d*logStep m by field_simp,
    logStep,Real.log_div (by positivity) (by positivity),Nat.cast_add_one]
  push_cast
  congr 1
  ring

theorem spin_arc_neg {N : ℕ} (hN : 4 ≤ N) {d : ℝ} (hd : 1 ≤ d) (hud : d ≤ 2*N) :
    ‖∑ n ∈ upper N, spin (-d) n‖ ≤ 96*N/(1+d) := by
  let R := 16*N/d
  let v := fun n => 1-d*logStep n/(2*Real.pi)
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hd' : 0 < d := by linarith
  have hr : 1 ≤ R := by rw [show R=16*N/d from rfl,le_div_iff₀ hd'];linarith
  have hi : 1/R = d/(16*N) := by unfold R;field_simp
  have hstep (m : ℕ) (hm : m ∈ upper N) :
      1/R ≤ v m ∧ v m ≤ 1-1/R ∧ spin (-d) (m+1) = spin (-d) m * wave (v m) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    have hm₀ : 0 < m := by omega
    have hh : (N:ℝ) ≤ 2*m := by exact_mod_cast (show N ≤ 2*m by omega)
    have hh' : (m:ℝ)+1 ≤ 2*N := by exact_mod_cast (show m+1 ≤ 2*N by omega)
    have h₁ : d*logStep m/(2*Real.pi) ≤ 2/3 := by
      rw [div_le_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_left (step_limits hm₀).2 hd'.le).trans
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [hud,hh,mul_le_mul_of_nonneg_right Real.pi_gt_three.le
        (Nat.cast_nonneg (α:=ℝ) m)]
    have h₂ : d/(16*N) ≤ d*logStep m/(2*Real.pi) := by
      apply le_trans _ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (step_limits hm₀).1 hd'.le) (by positivity))
      rw [←mul_div_assoc,mul_one,div_div]
      refine div_le_div_of_nonneg_left hd'.le (by positivity) ?_
      nlinarith only [mul_le_mul_of_nonneg_right hh' Real.pi_pos.le,
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) N)]
    have h₃ : d/(16*N) ≤ 1/3 := by rw [div_le_iff₀ (by positivity)];linarith
    rw [hi]
    exact ⟨by unfold v;linarith,by unfold v;linarith,spin_step d hm₀⟩
  have hm (i : ℕ) (hi : i ∈ Ico (N/2+1) (N+1-1)) : v i ≤ v (i+1) := by
    have hl := (mem_Ico.mp hi).1
    exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (step_decreasing (by omega)) hd'.le) (by positivity)) _
  apply (arc_sum (show N/2+1 ≤ N+1 by omega) hr (spin (-d)) v (spin_norm _) hstep hm).trans
  unfold R
  rw [←mul_div_assoc,div_le_div_iff₀ hd' (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) N)]

theorem spin_arc {N : ℕ} (hN : 4 ≤ N) {d : ℝ} (hud : |d| ≤ 2*N) :
    ‖∑ n ∈ upper N, spin d n‖ ≤ 96*N/(1+|d|) := by
  rcases le_total |d| 1 with h|h
  · apply (norm_sum_le _ _).trans
    simp only [spin_norm,sum_const,nsmul_eq_mul,mul_one,upper,Nat.card_Ico]
    have hc : ((N+1-(N/2+1):ℕ):ℝ) ≤ N := by exact_mod_cast (show N+1-(N/2+1)≤N by omega)
    apply hc.trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have he := spin_arc_neg hN h hud
  rcases le_total d 0 with hd|hd
  · rwa [abs_of_nonpos hd,neg_neg,←abs_of_nonpos hd] at he
  · rw [abs_of_nonneg hd] at he ⊢
    simp_rw [←spin_conj,←map_sum,Complex.norm_conj] at he
    exact he

end CutAvg
end

namespace CutAvg
open Finset AnalyticNumberTheory.AnalyticTools.EntireFunctions AnalyticNumberTheory.RiemannZeta
noncomputable section

def q (w : ℂ) := ‖w‖ ^ (-(4/3:ℝ))
def gap (w v : ℂ) := 1 / (1+(w.im-v.im)^2)
def mass (w v : ℂ) := ‖w‖⁻¹ * ‖v‖⁻¹ / (1+|w.im-v.im|)

theorem q_nonneg (w : ℂ) : 0 ≤ q w := by unfold q; positivity

theorem root_moment (Z : ZetaZeroEnumeration) {s : ℝ} (hs : 1 < s) :
    Summable fun n => ‖Z.zero n‖^(-s) := by
  refine summable_norm_rpow_neg_of_enumeration differentiable_xi (by norm_num)
    entireOrderLe_xi_one (by rw [xi_zero]; norm_num) hs
    Z.zero_ne_zero Z.finite_norm_le ?_
  intro ρ hρ
  by_cases h : ρ ∈ CriticalStripZeros
  · rw [←analyticOrderNatAt_riemannZeta_eq_xi h.2.1 h.2.2]
    exact Z.count_fiber ρ h
  have he : ({n : ℕ | Z.zero n = ρ}) = ∅ := by
    ext n
    constructor
    · intro hn
      change Z.zero n = ρ at hn
      exact False.elim (h (hn ▸ Z.mem_strip n))
    · simp
  have hn : xi ρ ≠ 0 := fun hh => h (by rw [criticalStripZeros_eq_xi_zeros]; exact hh)
  rw [he,Set.ncard_empty,analyticOrderNatAt,
    (analyticOnNhd_xi ρ trivial).analyticOrderAt_eq_zero.mpr hn]
  rfl

theorem log_moment {w : ℂ} (hw : w.re = 1/2) :
    q w * Real.log (|w.im|+2) ≤ 30 * ‖w‖^(-(7/6:ℝ)) := by
  have ha := (le_abs_self w.re).trans (Complex.abs_re_le_norm w)
  have h : 0 < ‖w‖ := by linarith
  have hi : |w.im|+2 ≤ 5*‖w‖ := by linarith [Complex.abs_im_le_norm w]
  have hl : Real.log (|w.im|+2) ≤ 30 * ‖w‖^((1/6):ℝ) := by
    apply (Real.log_le_log (by positivity) hi).trans
    apply (Real.log_le_rpow_div (by positivity) (by norm_num : 0<(1/6:ℝ))).trans
    rw [Real.mul_rpow (by norm_num) h.le]
    have h5 : (5:ℝ)^(1/6:ℝ) ≤ 5 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 5) (by norm_num : (1/6:ℝ) ≤ 1)
    linarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ ‖w‖^(1/6:ℝ) by positivity)]
  apply (mul_le_mul_of_nonneg_left hl (q_nonneg w)).trans
  rw [q,mul_left_comm,←Real.rpow_add h]
  norm_num

theorem pair_scalar {x y v l : ℝ} (hl : v^2 ≤ l) :
    x^3*y^3*v ≤ x^4*y^4+x^4*l+y^4*l := by
  have a : 0 ≤ (x^2*y^2-x*y*v)^2 := sq_nonneg _
  have b : 0 ≤ ((x^2-y^2)*v)^2 := sq_nonneg _
  have c : 0 ≤ (x^2*y^2)^2 := sq_nonneg _
  have d : 0 ≤ x^4*l := mul_nonneg (by positivity) ((sq_nonneg v).trans hl)
  have e : 0 ≤ y^4*l := mul_nonneg (by positivity) ((sq_nonneg v).trans hl)
  linarith only [a,b,c,d,e,mul_le_mul_of_nonneg_left hl (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ y^4 by positivity)]

theorem pair_estimate (w v : ℂ) :
    mass w v ≤ q w*q v + q w*gap w v + q v*gap v w := by
  let f := fun t : ℂ => ‖t‖^(-(1/3:ℝ))
  have hc (t : ℂ) : f t ^ 3 = ‖t‖⁻¹ := by
    rw [show f t=‖t‖^(-(1/3:ℝ)) from rfl, ← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
    exact Real.rpow_neg_one _
  have hd (t : ℂ) : f t ^ 4 = q t := by
    rw [show f t=‖t‖^(-(1/3:ℝ)) from rfl, ← Real.rpow_mul_natCast (norm_nonneg _),q]
    norm_num
  have hr : (1/(1+|w.im-v.im|))^2 ≤ gap w v := by
    rw [gap,div_pow,one_pow,one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [sq_abs (w.im-v.im),abs_nonneg (w.im-v.im)]
  have he : gap v w = gap w v := by rw [gap,gap,sub_sq_comm v.im]
  rw [mass,←hc,←hc,←hd,←hd,he,div_eq_mul_one_div]
  exact pair_scalar hr

theorem pair_total (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℕ,
      (∑ i ∈ s, ∑ j ∈ s, mass (Z.zero i) (Z.zero j)) ≤ A := by
  obtain ⟨C,hC,hL⟩ := tsum_hadamard_zeros_inv_one_add_sq_le
    Z.mem_strip Z.count_fiber Z.finite_norm_le
  let x := fun i => q (Z.zero i)
  let y := fun i => ‖Z.zero i‖^(-(7/6:ℝ))
  let U := ∑' i, x i
  let V := ∑' i, y i
  have hx : Summable x := root_moment Z (by norm_num : 1 < (4/3:ℝ))
  have hy : Summable y := root_moment Z (by norm_num : 1 < (7/6:ℝ))
  have hv : 0 ≤ V := tsum_nonneg fun _ => by unfold y;positivity
  refine ⟨1+U^2+60*C*V,by positivity,fun s => ?_⟩
  have hb : (∑ i ∈ s, ∑ j ∈ s, x i*gap (Z.zero i) (Z.zero j)) ≤ 30*C*V := by
    have hp (i : ℕ) : (∑ j ∈ s, x i*gap (Z.zero i) (Z.zero j)) ≤ 30*C*y i := by
      have h := hL (Z.zero i).im
      rw [←mul_sum]
      apply (mul_le_mul_of_nonneg_left ((h.1.sum_le_tsum s
        (fun _ _ => by positivity)).trans h.2) (q_nonneg (Z.zero i))).trans
      have hm := log_moment (strip_re rh (Z.mem_strip i))
      unfold y
      linarith only [mul_le_mul_of_nonneg_left hm hC.le]
    apply (sum_le_sum (fun i _ => hp i)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hy.sum_le_tsum _ (fun _ _ => by unfold y;positivity)) (by positivity)
  have ha : (∑ i ∈ s, ∑ j ∈ s, x i * x j) ≤ U^2 := by
    simp_rw [←mul_sum]
    rw [←sum_mul,←sq]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => q_nonneg _))
      (hx.sum_le_tsum _ (fun _ _ => q_nonneg _)) 2
  have hd : (∑ i ∈ s, ∑ j ∈ s, x j*gap (Z.zero j) (Z.zero i)) ≤ 30*C*V := by
    rw [sum_comm]
    exact hb
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => pair_estimate (Z.zero i) (Z.zero j)))).trans
  simp only [sum_add_distrib]
  unfold x at ha hb hd
  linarith only [ha,hb,hd]

end
end CutAvg

namespace CutAvg
open Finset AnalyticNumberTheory.RiemannZeta
open scoped ComplexConjugate
noncomputable section

def tone (w : ℂ) (k : ℕ) := spin w.im k / w

theorem tone_mul (w v : ℂ) (k : ℕ) :
    tone w k * conj (tone v k) = spin (w.im-v.im) k / (w*conj v) := by
  rw [tone,tone,map_div₀,div_mul_div_comm,spin_conj]
  have h : spin w.im k * spin (-v.im) k = spin (w.im-v.im) k := by
    unfold spin e
    rw [←Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [h]

theorem cross_bound {N : ℕ} (hN : 4 ≤ N) {w v : ℂ} (hw : |w.im| ≤ N)
    (hv : |v.im| ≤ N) :
    ‖∑ k ∈ upper N, tone w k * conj (tone v k)‖ ≤ 96*N*mass w v := by
  have hd : |w.im-v.im| ≤ 2*N := (abs_sub w.im v.im).trans (by linarith)
  simp_rw [tone_mul]
  rw [←sum_div,norm_div,norm_mul,Complex.norm_conj]
  apply (div_le_div_of_nonneg_right (spin_arc hN hd) (by positivity)).trans
  rw [mass]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv];ring)

theorem square_swap (s j : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ j, ‖∑ n ∈ s, f n k‖^2) =
      (∑ n ∈ s, ∑ m ∈ s, ∑ k ∈ j, f n k * conj (f m k)).re := by
  have h (k : ℕ) : ((‖∑ n ∈ s, f n k‖^2:ℝ):ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, f n k * conj (f m k) := by
    rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
    simp_rw [mul_sum]
  have he : ((∑ k ∈ j, ‖∑ n ∈ s, f n k‖^2:ℝ):ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, ∑ k ∈ j, f n k * conj (f m k) := by
    rw [Complex.ofReal_sum,sum_congr rfl (fun k _ => h k),sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [←he,Complex.ofReal_re]

theorem tone_bound (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 4 ≤ N → ∀ s : Finset ℕ,
      (∀ n ∈ s, |(Z.zero n).im| ≤ N) →
      (∑ k ∈ upper N, ‖∑ n ∈ s, tone (Z.zero n) k‖^2) ≤ B*N := by
  obtain ⟨A,hA,h⟩ := pair_total Z rh
  refine ⟨96*A,by positivity,fun N hN s hs => ?_⟩
  rw [square_swap s (upper N) (fun n => tone (Z.zero n))]
  apply ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
  apply (norm_sum_le _ _).trans
  have hb (i : ℕ) (hi : i ∈ s) :
      ‖∑ j ∈ s, ∑ k ∈ upper N, tone (Z.zero i) k * conj (tone (Z.zero j) k)‖ ≤
      96*N*(∑ j ∈ s, mass (Z.zero i) (Z.zero j)) := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => cross_bound hN (hs i hi) (hs j hj))
  apply (sum_le_sum hb).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (h s) (by positivity : 0 ≤ 96*(N:ℝ))).trans_eq (by ring)

theorem tone_link (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {x N : ℕ} (hx : 0 < x) :
    2*(spec x (positiveOrdinates rh N)).re = Real.sqrt x *
      (∑ n ∈ (finite_num_window Z N).toFinset, tone (Z.zero n) x).re := by
  have hx' : 0 < (x:ℝ) := by positivity
  rw [←cut_real rh Z hx',tsum_eq_sum (f:=fun n => cut x N (Z.zero n)) (s:=(finite_num_window Z N).toFinset)
    (fun n hn => ite_eq_right (fun hm => hn ((finite_num_window Z N).mem_toFinset.mpr hm)))]
  have he : (∑ n ∈ (finite_num_window Z N).toFinset, cut x N (Z.zero n)) =
      (Real.sqrt x:ℂ)*(∑ n ∈ (finite_num_window Z N).toFinset, tone (Z.zero n) x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hr : |(Z.zero n).im| ≤ N := (finite_num_window Z N).mem_toFinset.mp hn
    rw [cut,ite_eq_left hr,←point_eta (strip_re rh (Z.mem_strip n)),point_pow hx',
      tone,point_im,spin,mul_div_assoc]
  rw [he,Complex.re_ofReal_mul]

theorem spectral_bound (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 4 ≤ N →
    (∑ k ∈ upper N, (2*(spec k (positiveOrdinates rh N)).re)^2) ≤ B*(N:ℝ)^2 := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨B,hB,h⟩ := tone_bound Z rh
  refine ⟨B,hB,fun N hN => ?_⟩
  let s := (finite_num_window Z N).toFinset
  have he (k : ℕ) (hk : k ∈ upper N) :
      (2*(spec k (positiveOrdinates rh N)).re)^2 ≤
        N*‖∑ n ∈ s, tone (Z.zero n) k‖^2 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    rw [tone_link Z rh (by omega : 0 < k),mul_pow,Real.sq_sqrt (by positivity)]
    apply mul_le_mul (by exact_mod_cast (show k ≤ N by omega))
      _ (sq_nonneg _) (Nat.cast_nonneg _)
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  apply (sum_le_sum he).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (h N hN s
    (fun n hn => (finite_num_window Z N).mem_toFinset.mp hn)) (Nat.cast_nonneg _)).trans_eq
  ring

end
end CutAvg

namespace CutAvg
open Finset
noncomputable section

theorem upper_mean (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
    (∑ k ∈ upper N, E k ^ 2) ≤ C*(N:ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := E_error rh
  obtain ⟨B,hB,hb⟩ := spectral_bound rh
  refine ⟨512*A^2+2*B,by positivity,fun N hN => ?_⟩
  let Y := fun k : ℕ => 2*(spec k (positiveOrdinates rh N)).re
  have he (k : ℕ) (hk : k ∈ upper N) : E k ^ 2 ≤ 512*A^2*N+2*Y k ^ 2 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have hh := ha N hN k (by omega) (by omega)
    change |E k+Y k| ≤ _ at hh
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow] at hs
    linarith only [hs,mul_le_mul_of_nonneg_left (budget_squared hN) (sq_nonneg A),
      sq_nonneg (E k+2*Y k)]
  have hc : ((upper N).card:ℝ) ≤ N := by
    rw [upper,Nat.card_Ico]
    exact_mod_cast (show N+1-(N/2+1) ≤ N by omega)
  have hx : (∑ k ∈ upper N, Y k ^ 2) ≤ B*(N:ℝ)^2 := hb N hN
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 512*A^2*N by positivity),hx]

theorem split_energy (N : ℕ) :
    (∑ j ∈ Icc 1 N, E j ^ 2) =
    (∑ j ∈ Icc 1 (N/2), E j ^ 2) + (∑ j ∈ upper N, E j ^ 2) := by
  have hu : Icc 1 N = Icc 1 (N/2) ∪ upper N := by
    ext j
    simp only [mem_Icc,mem_union,upper,mem_Ico]
    omega
  have hd : Disjoint (Icc 1 (N/2)) (upper N) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    have h := (mem_Icc.mp hj).2
    have h' := (mem_Ico.mp hk).1
    omega
  rw [hu,sum_union hd]

theorem energy (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∑ j ∈ Icc 1 N, E j ^ 2) ≤ C*(N:ℝ)^2 := by
  obtain ⟨B,hB,h⟩ := upper_mean rh
  let S := ∑ j ∈ Icc 1 3, E j ^ 2
  have hs : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
  let C := S+2*B
  have hc : 0 < C := by unfold C;positivity
  refine ⟨C,hc,fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : 4 ≤ N
    · rw [split_energy]
      apply (add_le_add (ih (N/2) (by omega)) (h N hN)).trans
      have hh : ((N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by exact_mod_cast (show N/2*2 ≤ N by omega))
      have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hc.le
      have hb : 2*B ≤ C := by unfold C;linarith
      linarith only [ha,mul_le_mul_of_nonneg_right hb (sq_nonneg (N:ℝ)),
        mul_nonneg hc.le (sq_nonneg (N:ℝ))]
    · by_cases he : N=0
      · subst N
        simp
      have hm : Icc 1 N ⊆ Icc 1 3 := by
        intro i hi
        rw [mem_Icc] at hi ⊢
        omega
      have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
      apply (sum_le_sum_of_subset_of_nonneg hm (f:=fun j => E j^2)
        (fun _ _ _ => sq_nonneg _)).trans
      exact (show S ≤ C by unfold C;linarith).trans
        (le_mul_of_one_le_right hc.le (one_le_pow₀ hn))

theorem R_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |R N| ≤ C*(N:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := energy rh
  refine ⟨C,hC,fun N => ?_⟩
  have he : (∑ j ∈ Ico 1 N, E (N-j)^2) = ∑ j ∈ Ico 1 N, E j ^ 2 := by
    refine sum_bij' (fun j _ => N-j) (fun j _ => N-j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro j hj;simp only [mem_Ico] at hj ⊢;omega
  have hb : (∑ j ∈ Ico 1 N, E j^2) ≤ C*(N:ℝ)^2 := by
    apply le_trans _ (h N)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩
  have hp (j : ℕ) : |E j*E (N-j)| ≤ (E j^2+E (N-j)^2)/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (E j-E (N-j)),sq_nonneg (E j+E (N-j))]
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hp j))).trans
  rw [←sum_div,sum_add_distrib,he]
  linarith

end
end CutAvg
