import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Gamma.Stirling
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.RiemannZeta.AsymptoticsAndMeansPart1

namespace Window08
open Complex
noncomputable section

theorem base {t : ℝ} (ht : 1000000 ≤ t) :
    let b := t + 2*Real.sqrt t
    let K := (⌊Real.sqrt (b/(2*Real.pi))⌋₊:ℝ)
    300 ≤ K ∧ 4 ≤ Real.log K ∧ Real.sqrt t ≤ 27*K/10 ∧ b ≤ K^3 := by
  intro b K
  have hp := Real.pi_pos
  have h0 : 0 < t := by linarith
  have hb : t ≤ b := by unfold b; linarith [Real.sqrt_nonneg t]
  have hb0 := h0.trans_le hb
  have hK : 300 ≤ K := by
    have g : 300 ≤ ⌊Real.sqrt (b/(2*Real.pi))⌋₊ := by
      rw [Nat.le_floor_iff (by positivity),Real.le_sqrt (by positivity) (by positivity),
        le_div_iff₀ (by positivity)]
      norm_num
      linarith only [ht,hb,Real.pi_lt_four]
    unfold K; exact_mod_cast g
  have hK0 : 0 < K := by linarith
  have hx : 4 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le hK0]
    calc
      Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul];norm_num
      _ ≤ (3:ℝ)^4 := by gcongr; linarith [Real.exp_one_lt_d9]
      _ ≤ _ := by linarith
  have hu : Real.sqrt (b/(2*Real.pi)) < K+1 := Nat.lt_floor_add_one _
  have hsq : b ≤ (K+1)^2 * (2*Real.pi) := by
    rw [← div_le_iff₀ (by positivity)]
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ b/(2*Real.pi))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hu.le 2
  have hf : b ≤ (27*K/10)^2 := by
    refine hsq.trans ?_
    calc
      _ ≤ (K+1)^2 * (2*(16/5:ℝ)) := by gcongr; linarith [Real.pi_lt_d2]
      _ ≤ (27*K/10)^2 := by nlinarith [mul_nonneg (show 0 ≤ K-300 by linarith) hK0.le]
  refine ⟨hK,hx,?_,?_⟩
  · exact (Real.sqrt_le_iff.mpr ⟨by positivity,hb.trans hf⟩)
  · exact hf.trans (by nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg K)])

theorem small {K u : ℝ} (hk : 4 ≤ Real.log K) (hu : |u| ≤ 1/Real.log K) :
    |u| ≤ 1/4 ∧ |u| * Real.log K ≤ 1 := by
  have h : 0 < Real.log K := by linarith
  exact ⟨hu.trans (by gcongr), (le_div_iff₀ h).mp hu⟩

theorem location {K t h : ℝ} {τ : ℂ} (hk : 300 ≤ K) (hl : 4 ≤ Real.log K)
    (hy : Real.sqrt t ≤ 27*K/10) (hh : 0 ≤ h) (hh' : h ≤ 2*Real.pi/Real.log K)
    (ht : t ≤ τ.re) (ht' : τ.re ≤ t+2*Real.sqrt t) :
    let w := τ - ((t-K/2+h:ℝ):ℂ)
    K/4 ≤ w.re ∧ w.re ≤ 6*K ∧ w.im = τ.im := by
  intro w
  have h2 : h ≤ 2 := by
    refine hh'.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_four]
  simp only [w,sub_re,ofReal_re,sub_im,ofReal_im,sub_zero]
  exact ⟨by linarith, by linarith,trivial⟩

theorem power {K u v : ℝ} (hk : 300 ≤ K) (hl : 4 ≤ Real.log K)
    (hu : |u| ≤ 1/Real.log K) (hv : K/4 ≤ |v|) {A : ℝ} (hA : 0 < A) :
    K ^ (1-(1/2-u)) / |v| + A * K ^ (-(1/2-u)) ≤
      ((4+A)*Real.exp 1) / Real.sqrt K := by
  have hk0 : 0 < K := by linarith
  have h1 := (small hl hu).2
  have hx : K ^ u ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hk0,Real.exp_le_exp,mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_abs_self u) (by linarith : 0 ≤ Real.log K)).trans h1
  have h2 : K ^ (-(1/2-u)) ≤ Real.exp 1 / Real.sqrt K := by
    rw [show -(1/2-u)=u-(1/2:ℝ) by ring,Real.rpow_sub hk0,←Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_right hx (Real.sqrt_nonneg K)
  have q : 0 < |v| := by linarith
  have p : 0 < K ^ (-(1/2-u)) := Real.rpow_pos_of_pos hk0 _
  have ho : K ^ (1-(1/2-u)) / |v| ≤ 4 * K ^ (-(1/2-u)) := by
    rw [div_le_iff₀ q,sub_eq_add_neg,Real.rpow_add hk0,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right hv p.le]
  calc
    _ ≤ (4+A) * K ^ (-(1/2-u)) := by linarith
    _ ≤ (4+A) * (Real.exp 1 / Real.sqrt K) := by gcongr
    _ = _ := by ring
end
end Window08

namespace Window08
open Complex
noncomputable section

def pt (w : ℂ) : ℂ := 1/2+I*w

def theta (G : ℂ → ℂ) (z : ℂ) : ℂ :=
    (G (1/4+I*z/2)-G (1/4-I*z/2))/(2*I) - z*(Real.log Real.pi:ℂ)/2

def logFactor (G : ℂ → ℂ) (s : ℂ) : ℂ :=
    (Real.log Real.pi:ℂ) * (-s/2) + G (s/2)

def wave (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, exp (-I*w*(Real.log n:ℂ))/(Real.sqrt n:ℂ)

theorem wave_eq (N : ℕ) (w : ℂ) :
    wave N w = ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-pt w) := by
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 := (Finset.mem_Icc.mp hn).1
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hc : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (Real.sqrt n:ℂ) = exp ((Real.log n:ℂ)/2) := by
    rw [← ofReal_ofNat (n:=2),←ofReal_div,←ofReal_exp,Real.exp_half,Real.exp_log hx]
  rw [he,←exp_sub,cpow_def_of_ne_zero hc,←ofReal_natCast,←ofReal_log hx.le]
  congr 1
  unfold pt
  ring

theorem logFactor_eq {G : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → exp (G z) = Gamma z)
    {s : ℂ} (hs : 0 < s.re) : exp (logFactor G s) = Gammaℝ s := by
  have hn : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [logFactor,exp_add,hg _ (by simp;linarith),Gammaℝ_def,cpow_def_of_ne_zero hn,
    ofReal_log Real.pi_pos.le]

theorem twice (G : ℂ → ℂ) (w : ℂ) :
    2 * I * theta G w = logFactor G (pt w) - logFactor G (1 - pt w) := by
  unfold theta logFactor pt
  rw [show (1/2+I*w)/2=1/4+I*w/2 by ring,show (1-(1/2+I*w))/2=1/4-I*w/2 by ring]
  field_simp
  ring

-- Use the symmetry of the completed zeta, not a branch of the logarithm of zeta.
theorem reflect {G : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → exp (G z) = Gamma z)
    {w : ℂ} (hw : |w.im| ≤ 1/4) :
    exp (2*I*theta G w) * riemannZeta (pt w) = riemannZeta (pt (-w)) := by
  have h1 : 0 < (pt w).re := by simp [pt]; linarith [(abs_le.mp hw).2]
  have h2 : 0 < (1 - pt w).re := by simp [pt]; linarith [(abs_le.mp hw).1]
  have e1 := Gammaℝ_ne_zero_of_re_pos h1
  have e2 := Gammaℝ_ne_zero_of_re_pos h2
  have hx : pt w ≠ 0 := by intro h; rw [h,zero_re] at h1; exact lt_irrefl _ h1
  have hy : 1-pt w ≠ 0 := by intro h; rw [h,zero_re] at h2; exact lt_irrefl _ h2
  rw [twice,exp_sub,logFactor_eq hg h1,logFactor_eq hg h2,
      show pt (-w)=1-pt w by unfold pt;ring,
      riemannZeta_def_of_ne_zero hx,riemannZeta_def_of_ne_zero hy,completedRiemannZeta_one_sub]
  field_simp

theorem combine {G : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → exp (G z) = Gamma z)
    {w : ℂ} (hw : |w.im| ≤ 1/4) (x : ℂ) :
    2*(exp (I*theta G w)*riemannZeta (pt w))*cos (x-theta G w) =
      exp (I*x)*riemannZeta (pt w) + exp (-I*x)*riemannZeta (pt (-w)) := by
  rw [←reflect hg hw,cos,←mul_assoc (exp (-I*x)),←exp_add]
  have h1 : exp (I*x)= exp (I*theta G w) * exp ((x-theta G w)*I) := by
    rw [←exp_add];congr 1;ring
  have h2 : exp (-I*x+2*I*theta G w)=exp (I*theta G w)* exp (-(x-theta G w)*I) := by
    rw [←exp_add];congr 1;ring
  rw [h1,h2]
  ring

theorem combine_le {G : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → exp (G z) = Gamma z)
    {w : ℂ} (hw : |w.im| ≤ 1/4) {x : ℂ} {M E : ℝ}
    (hx : ‖exp (I*x)‖ ≤ M) (hx' : ‖exp (-I*x)‖ ≤ M)
    {f g : ℂ} (hf : ‖f-riemannZeta (pt w)‖ ≤ E) (hF : ‖g-riemannZeta (pt (-w))‖ ≤ E) :
    ‖exp (I*x)*f + exp (-I*x)*g -
      2*(exp (I*theta G w)*riemannZeta (pt w))*cos (x-theta G w)‖ ≤ 2*M*E := by
  rw [combine hg hw, add_sub_add_comm,←mul_sub,←mul_sub]
  have hm := (norm_nonneg _).trans hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,show 2*M*E=M*E+M*E by ring]
  exact add_le_add (mul_le_mul hx hf (norm_nonneg _) hm) (mul_le_mul hx' hF (norm_nonneg _) hm)
end
end Window08

namespace Window08
open Complex AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

-- Use the real-normalized Stirling remainder; the principal logarithm of Γ
-- itself need not be holomorphic throughout the open right half-plane.
def branch (z : ℂ) : ℂ :=
    (Real.log (2*Real.pi) / 2 : ℝ) + log z * (z - 1/2) + (-z + stirlingRemainder z)

theorem branch_right (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ branch z ∧ exp (branch z) = Gamma z := by
  have hs : z ∈ slitPlane := Or.inl hz
  constructor
  · unfold branch
    have hr := (hasDerivAt_stirlingRemainder hs).differentiableAt
    have hl := (Complex.hasDerivAt_log hs).differentiableAt
    fun_prop
  · rw [branch,exp_add,exp_add,←ofReal_exp,Real.exp_half,Real.exp_log (by positivity),
      complex_gamma_eq_stirling hs,cpow_def_of_ne_zero (slitPlane_ne_zero hs)]

theorem normalized {x : ℝ} (hx : 0 < x) :
    branch (x:ℂ) = (Real.log ‖Gamma (x:ℂ)‖:ℂ) := by
  rw [Gamma_ofReal,norm_real,Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos hx),
    real_log_gamma_eq_stirling hx,branch,stirlingRemainder_ofReal hx,←ofReal_log hx.le]
  push_cast
  ring

def err : ℝ := stirlingStripErrorConst 0 1

theorem log_size {a y : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hy : 1 ≤ |y|) (h0 : 0 < a) :
    ∃ r : ℝ, |r| ≤ err ∧
      (branch ((a:ℂ)+y*I)).re = Real.log (Real.sqrt (2*Real.pi)) -
        Real.pi/2 * |y| + (a-1/2)*Real.log |y| + r := by
  obtain ⟨r,he,hr⟩ := norm_complex_gamma_strip_log_error_le ha hy
  have hp : 0 < |y| := by linarith
  have h := (branch_right ((a:ℂ)+y*I) (by simpa using h0)).2
  rw [←h,Complex.norm_exp] at he
  refine ⟨r,hr.trans (div_le_self (stirlingStripErrorConst_nonneg 0 1) hy),?_⟩
  apply Real.exp_injective
  rw [he,Real.exp_add,Real.exp_add,Real.exp_sub,Real.exp_log (by positivity),
      Real.rpow_def_of_pos hp,neg_mul,Real.exp_neg,mul_comm (Real.log |y|)]
  ring
end
end Window08

namespace Window08
open Complex AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

theorem phase_size {K : ℝ} {z : ℂ} (hl : 4 ≤ Real.log K) (_hk : 0 < K)
    (hr : 2 ≤ z.re) (hr' : z.re ≤ K^3) (hi : |z.im| ≤ 1/Real.log K) :
    |(I*theta branch z).re| ≤ 4 + err := by
  have h1 := (small hl hi).1
  have h2 := (small hl hi).2
  obtain ⟨hmin,hmax⟩ := abs_le.mp h1
  have ht : 1 ≤ z.re/2 := by linarith
  have hp : 0 < z.re/2 := by linarith
  have hs : |z.im * Real.log (z.re/2)| ≤ 3 := by
    have hlog : Real.log (z.re/2) ≤ 3 * Real.log K := by
      have h := Real.log_le_log hp (show z.re/2 ≤ K^3 by linarith)
      rw [Real.log_pow,Nat.cast_ofNat] at h
      exact h
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg ht)]
    linarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg z.im)]
  have hpi : |z.im * Real.log Real.pi| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have hu : Real.log Real.pi ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four]
    linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg z.im)]
  obtain ⟨r,hr1,e1⟩ := log_size (a:=1/4-z.im/2) (y:=z.re/2)
    ⟨by linarith,by linarith⟩ (ht.trans (le_abs_self _)) (by linarith)
  obtain ⟨s,hr2,e2⟩ := log_size (a:=1/4+z.im/2) (y:=-(z.re/2))
    ⟨by linarith,by linarith⟩ (by rw [abs_neg];exact ht.trans (le_abs_self _)) (by linarith)
  rw [abs_of_pos hp] at e1
  rw [abs_neg,abs_of_pos hp] at e2
  have e : 2*(I*theta branch z) =
      branch (1/4+I*z/2) - branch (1/4-I*z/2) - I*z*(Real.log Real.pi:ℂ) := by
    unfold theta
    field_simp
  rw [show 1/4+I*z/2 = ((1/4-z.im/2:ℝ):ℂ)+(z.re/2:ℝ)*I by
         apply Complex.ext <;> simp; ring,
      show 1/4-I*z/2 = ((1/4+z.im/2:ℝ):ℂ)+(-(z.re/2):ℝ)*I by
         apply Complex.ext <;> simp; ring] at e
  have hrx := congrArg Complex.re e
  rw [two_mul,add_re,sub_re,sub_re,e1,e2,mul_re (I*z),I_mul_re z,ofReal_re,ofReal_im] at hrx
  rw [abs_le] at hs hpi hr1 hr2 ⊢
  constructor <;> linarith

theorem phase_bound {K : ℝ} {z : ℂ} (hl : 4 ≤ Real.log K) (hk : 0 < K)
    (hr : 2 ≤ z.re) (hr' : z.re ≤ K^3) (hi : |z.im| ≤ 1/Real.log K) :
    ‖exp (I*theta branch z)‖ ≤ Real.exp (4+err) ∧
    ‖exp (-I*theta branch z)‖ ≤ Real.exp (4+err) := by
  have h := abs_le.mp (phase_size hl hk hr hr' hi)
  rw [norm_exp,norm_exp,neg_mul,neg_re,Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨h.2,by linarith⟩
end
end Window08

namespace Window08
open Complex
noncomputable section

def Estimate (A : ℝ) : Prop :=
    ∀ (N : ℕ), 1 ≤ N → ∀ (σ v : ℝ), 0 < σ → 1 ≤ |v| → |v| ≤ 6*(N:ℝ) →
      ‖riemannZeta ((σ:ℂ)+v*I) - ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-((σ:ℂ)+v*I))‖ ≤
        (N:ℝ)^(1-σ)/|v|+A*(N:ℝ)^(-σ)

theorem truncate {A : ℝ} (ha : 0 < A) (h : Estimate A)
    {m : ℕ} (hm : 300 ≤ (m:ℝ)) (hl : 4 ≤ Real.log m) {w : ℂ}
    (hu : |w.im| ≤ 1/Real.log m) (hv : (m:ℝ)/4 ≤ |w.re|) (hv' : |w.re| ≤ 6*(m:ℝ)) :
    ‖wave m w - riemannZeta (pt w)‖ ≤ ((4+A)*Real.exp 1)/Real.sqrt m := by
  have h1 := (abs_le.mp (small hl hu).1).2
  have h2 : 1 ≤ m := by exact_mod_cast (show 1 ≤ (m:ℝ) by linarith)
  have e : pt w = ((1/2-w.im:ℝ):ℂ)+w.re*I := by
    apply Complex.ext <;> simp [pt]; ring
  rw [wave_eq,e,norm_sub_rev]
  exact (h m h2 (1/2-w.im) w.re (by linarith) (by linarith) hv').trans
    (power hm hl hu hv ha)
end
end Window08

namespace Window08
open Complex
noncomputable section

-- The registered Hardy--Littlewood estimate has a uniform constant whenever
-- |Im s| ≤ c N with c < 2π. The floor in our window still permits c = 6.
theorem supplied : ∃ A : ℝ, 0 < A ∧ Estimate A := by
  obtain ⟨A,ha,h⟩ := AnalyticNumberTheory.RiemannZeta.riemannZeta_approx_dirichletPoly_sub_bound
    (c:=6) (by norm_num) (by linarith [Real.pi_gt_three])
  refine ⟨A,ha,?_⟩
  intro N hn σ v hσ hv hv'
  simpa only [AnalyticNumberTheory.DirichletSeries.dirichletPoly,one_mul] using h hn hσ hv hv'
end
end Window08

namespace Window08
open Complex AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

theorem uniform {A : ℝ} (ha : 0 < A) (h : Estimate A) {t : ℝ} (ht : 1000000 ≤ t)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2*Real.pi/Real.log (⌊Real.sqrt
      ((t+2*Real.sqrt t)/(2*Real.pi))⌋₊:ℝ))
    {τ : ℂ} (ht1 : t ≤ τ.re) (ht2 : τ.re ≤ t+2*Real.sqrt t)
    (ht3 : |τ.im| ≤ 1/Real.log (⌊Real.sqrt ((t+2*Real.sqrt t)/(2*Real.pi))⌋₊:ℝ)) :
    let m := ⌊Real.sqrt ((t+2*Real.sqrt t)/(2*Real.pi))⌋₊
    let K := (m:ℝ)
    let w := τ - ((t-K/2+r:ℝ):ℂ)
    let E := (2 * Real.exp (4+err) * ((4+A)*Real.exp 1))/Real.sqrt m
    let x := theta branch τ
    let W := exp (I*theta branch w)*riemannZeta (pt w)
    ‖wave m w - riemannZeta (pt w)‖ ≤ E ∧
    ‖wave m (-w) - riemannZeta (pt (-w))‖ ≤ E ∧
    ‖exp (I*x)*wave m w + exp (-I*x)*wave m (-w) - 2*W*cos (x-theta branch w)‖ ≤ E := by
  intro m K w E x W
  obtain ⟨hK,hL,hy,hb⟩ := base ht
  obtain ⟨hv,hv',hu⟩ := location hK hL hy hr hr' ht1 ht2
  change 300 ≤ K at hK
  change K/4 ≤ w.re at hv
  change w.re ≤ 6*K at hv'
  change w.im = τ.im at hu
  have hv0 : 0 < w.re := by linarith
  have hs : |w.im| ≤ 1/Real.log K := by rw [hu];exact ht3
  have e1 := truncate (m:=m) ha h hK hL hs
    (by rw [abs_of_pos hv0];exact hv) (by rw [abs_of_pos hv0];exact hv')
  have e2 := truncate (m:=m) (w:=-w) ha h hK hL
    (by rw [neg_im,abs_neg];exact hs)
    (by rw [neg_re,abs_neg,abs_of_pos hv0];exact hv)
    (by rw [neg_re,abs_neg,abs_of_pos hv0];exact hv')
  have e3 := phase_bound (z:=τ) hL (by change 0 < K;linarith)
    (by linarith) (ht2.trans hb) ht3
  have e4 := combine_le (G:=branch) (fun z hz => (branch_right z hz).2)
    (small hL hs).1 e3.1 e3.2 e1 e2
  have em : 1 ≤ 2 * Real.exp (4+err) := by
    have he : 0 ≤ err := stirlingStripErrorConst_nonneg 0 1
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 4+err by linarith)]
  have e5 : ((4+A)*Real.exp 1)/Real.sqrt m ≤ E := by
    unfold E
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) em)
      (Real.sqrt_nonneg _)
  refine ⟨e1.trans e5,e2.trans e5,?_⟩
  unfold E
  rw [mul_div_assoc]
  exact e4
end
end Window08

open Window08 in
theorem Conjectures.TriangleLogSaving.R08aV2 : (∃ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
 (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ G z ∧ Complex.exp (G z) = Complex.Gamma z) ∧
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
∃ C T : ℝ, 0 < C ∧ 10000 ≤ T ∧ ∀ t : ℝ, T ≤ t →
let b := t+2*Real.sqrt t
let m := ⌊Real.sqrt (b/(2*Real.pi))⌋₊
let K := (m:ℝ)
∀ h : ℝ, 0 ≤ h → h ≤ 2*Real.pi/Real.log K →
let a := t-K/2+h
let f : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 m,
  Complex.exp (-Complex.I*(z-(a:ℂ))*(Real.log n:ℂ))/(Real.sqrt n:ℂ)
let g : ℂ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 m,
  Complex.exp (Complex.I*(z-(a:ℂ))*(Real.log n:ℂ))/(Real.sqrt n:ℂ)
let F : ℂ → ℂ := fun z => Complex.exp (Complex.I*θ z)*f z + Complex.exp (-Complex.I*θ z)*g z
∀ τ : ℂ, t ≤ τ.re → τ.re ≤ b → |τ.im| ≤ 1/Real.log K →
let w := τ-(a:ℂ)
let Z := Complex.exp (Complex.I*θ w)*riemannZeta (1/2+Complex.I*w)
‖f τ-riemannZeta (1/2+Complex.I*w)‖ ≤ C/Real.sqrt K ∧
‖g τ-riemannZeta (1/2-Complex.I*w)‖ ≤ C/Real.sqrt K ∧
‖F τ-2*Z*Complex.cos (θ τ-θ w)‖ ≤ C/Real.sqrt K) := by
  refine ⟨branch,?_,branch_right,?_⟩
  · simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      (normalized (x:=1/4) (by norm_num))
  intro θ
  obtain ⟨A,ha,h⟩ := supplied
  refine ⟨2 * Real.exp (4+err) * ((4+A)*Real.exp 1), 1000000, by positivity, by norm_num, ?_⟩
  intro t ht b m K r hr hr' a f g F τ ht1 ht2 ht3 w Z
  have hw : wave m (-w) = g τ := by
    unfold wave
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [neg_mul_neg]
  have hp : pt (-w) = 1/2-Complex.I*w := by unfold pt;ring
  have hu := uniform ha h ht hr hr' ht1 ht2 ht3
  dsimp only at hu
  rw [hw,hp] at hu
  exact hu
