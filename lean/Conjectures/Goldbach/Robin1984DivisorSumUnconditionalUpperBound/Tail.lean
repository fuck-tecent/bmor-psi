import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Arithmetic

open Finset Real
namespace Robin1984

private theorem growth {x : ℝ} (hx : (10:ℝ)^8 ≤ x) :
    (log x)^3 ≤ (7/10)*sqrt x ∧ 21*log x ≤ 19*x^(1/6:ℝ) := by
  let C : ℝ := 10^8
  have hc : 0<C := by norm_num [C]
  have hxp : 0<x := hc.trans_le hx
  let u := (x/C)^(1/6:ℝ)
  have hu : 1≤u := Real.one_le_rpow ((one_le_div hc).mpr hx) (by norm_num)
  have h6 : u^6=x/C := by
    dsimp [u]
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have fact : x=C*u^6 := by rw [h6];field_simp
  have hlog : 0≤log x := log_nonneg (by linarith)
  have hl : log x≤19*u := by
    have h21 : log C≤19 := calc
      _ ≤ log ((2:ℝ)^27) := log_le_log hc (by norm_num [C])
      _ = 27*log 2 := log_pow _ _
      _ ≤ _ := by linarith [log_two_lt_d9]
    rw [fact,log_mul hc.ne' (by positivity),Real.log_pow u 6]
    have hh := log_le_sub_one_of_pos (show 0<u by linarith)
    change log C+6*log u ≤ 19*u
    linarith only [hh,h21,hu]
  have hs : (10000:ℝ)*u^3 ≤ sqrt x := by
    rw [fact,sqrt_mul hc.le,show u^6=(u^3)^2 by ring,sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_right ((le_sqrt (by norm_num) hc.le).2 (by norm_num [C])) (by positivity)
  have hl3 := pow_le_pow_left₀ hlog hl 3
  constructor
  · nlinarith only [hl3,hs,pow_nonneg (zero_le_one.trans hu) 3]
  · have hrt : (21:ℝ) ≤ C^(1/6:ℝ) := by
      have h : (21:ℝ)^6 ≤ C := by norm_num [C]
      have h' := Real.rpow_le_rpow (show (0:ℝ)≤21^6 by norm_num) h (show (0:ℝ) ≤ 1/6 by norm_num)
      rw [←Real.rpow_natCast_mul (by norm_num)] at h'
      norm_num at h'
      rw [show C=(100000000:ℝ) by norm_num [C]]
      exact h'
    have hr : x^(1/6:ℝ) = C^(1/6:ℝ)*u := by
      calc
        _ = (C*(x/C))^(1/6:ℝ) := by rw [show C*(x/C)=x by field_simp]
        _ = _ := Real.mul_rpow hc.le (by positivity)
    rw [hr]
    nlinarith only [hl,mul_le_mul_of_nonneg_right hrt (zero_le_one.trans hu)]

private theorem log_ge_eighteen {x : ℝ} (h : (10:ℝ)^8≤x) : 18≤log x := by
  have hx := Real.log_le_log (by norm_num : (0:ℝ)<2^26) (show (2:ℝ)^26≤x by linarith)
  rw [Real.log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx,Real.log_two_gt_d9]

private theorem theta_error {x : ℝ} (hx : (10:ℝ)^8 ≤ x) :
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, log (p:ℝ)) - x| ≤
      sqrt x*(log x)^2/20 := by
  have xp : 0<x := by linarith
  have sp := (sqrt_pos.mpr xp).le
  have hl := log_ge_eighteen hx
  have hS := Conjectures.Goldbach.RhSchoenfeldPsi
    (fun _ hs hs₁ => MertensTail19b0Upper.MertensSqrtTransfer.nonzero_on_right riemannHypothesis hs hs₁)
    x (by linarith)
  have hp := abs_le.mp (hS.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<25) (by linarith [Real.pi_gt_d4] : (25:ℝ)≤8*Real.pi)))
  have hc := Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)
  have hlog4 : log 4≤139/100 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
  have hm := mul_le_mul_of_nonneg_left (growth hx).2 (Real.rpow_nonneg xp.le (1/3:ℝ))
  have hr : x^(1/3:ℝ)*x^(1/6:ℝ)=sqrt x := by rw [←Real.rpow_add xp,Real.sqrt_eq_rpow];norm_num
  have hpp : log 4*sqrt x+2*x^(1/3:ℝ)*log x ≤ (16/5)*sqrt x := by
    nlinarith only [hm,hr,sp,mul_le_mul_of_nonneg_right hlog4 sp]
  have hsl := mul_le_mul_of_nonneg_right (show 324≤(log x)^2 by nlinarith [sq_nonneg (log x-18)]) sp
  apply abs_le.mpr
  constructor <;> linarith only [hp.1,hp.2,hc.1,hc.2,hpp,hsl]

theorem log_margin_weak_tail {n : ℕ} (hn : n≠0) (H : ℝ) (e : H=log (n:ℝ)) (hH : (10:ℝ)^8≤H) :
    log (abundancy n) - eulerMascheroniConstant - log (log H) ≤ (4/25)/((log H)^2) := by
  have hpos : 0<H := by linarith
  have hs := sqrt_pos.mpr hpos
  have hl : 1≤log H := by
    have h := log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤H by linarith)
    rw [show (4:ℝ)=2^2 by norm_num,log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hlog : 0<log H := by linarith
  have h20 := log_ge_eighteen hH
  have h1 := log_margin_upper hn e (by linarith : 2≤H)
  have h2 := MertensTail19b0Upper.MertensSqrtTransfer.strict_upper H (by linarith)
    (fun _ h => theta_error (hH.trans h))
  rw [MertensLowerTransfer.constant_eq] at h2
  have h3 := (MertensLowerTransfer.strict_endpoints H hpos).2
  have h4 := (abs_le.mp (theta_error hH)).1
  have sets : (Icc 1 ⌊H⌋₊:Finset ℕ)=Ioc 0 ⌊H⌋₊ := by ext p;simp only [mem_Icc,mem_Ioc];omega
  rw [sets] at h4
  change -(sqrt H*log H^2/20) ≤ Chebyshev.theta H-H at h4
  have h5 : (H-Chebyshev.theta H)/(H*log H) ≤ log H/(20*sqrt H) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (show H-Chebyshev.theta H ≤ sqrt H*log H^2/20 by linarith) (show 0≤20*sqrt H by positivity)
    nlinarith only [hmul,show sqrt H*(log H)^2*sqrt H=H*(log H)^2 by rw [mul_right_comm,Real.mul_self_sqrt hpos.le]]
  have h6 : 1/H ≤ log H/(200*sqrt H) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    have h200 : 200 ≤ sqrt H := (le_sqrt (by norm_num) hpos.le).2 (by linarith)
    have hsq := Real.sq_sqrt hpos.le
    nlinarith only [hsq,mul_le_mul_of_nonneg_right h200 hs.le,mul_le_mul_of_nonneg_right hl hpos.le]
  have h7 : (3*log H+6)/(20*sqrt H) ≤ (1/6)*log H/sqrt H := by
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith only [mul_le_mul_of_nonneg_right (show 18≤log H by linarith) hs.le]
  have hh : log (abundancy n) - eulerMascheroniConstant - log (log H) ≤
      (9/40)*log H/sqrt H := by
    have he : log H/(20*sqrt H) = (1/20)*log H/sqrt H := by ring
    rw [he] at h5
    rw [show log H/(200*sqrt H)=(1/200)*(log H/sqrt H) by ring] at h6
    have ha : 1/20*log H/sqrt H=(1/20)*(log H/sqrt H) := by ring
    have hb : (1/6)*log H/sqrt H= (1/6)*(log H/sqrt H) := by ring
    have hc : (9/40)*log H/sqrt H= (9/40)*(log H/sqrt H) := by ring
    rw [ha] at h5
    rw [hb] at h7
    rw [hc]
    linarith only [h1,h2,h3,h5,h6,h7,div_nonneg hlog.le hs.le]
  apply hh.trans
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith only [(growth hH).1,hs]

theorem tail_frozen_bound {n : ℕ} (hn : n≠0) (hH : (10:ℝ)^8 ≤ log (n:ℝ)) :
    (∑ d ∈ n.divisors,(d:ℝ)) ≤ exp eulerMascheroniConstant*n*log (log (n:ℝ)) +
      ((6483:ℝ)/10000)*n/log (log (n:ℝ)) := by
  let H := log (n:ℝ)
  let L := log H
  have lp : 1 ≤ L := by
    have h := log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤H by dsimp [H];linarith)
    rw [show (4:ℝ)=2^2 by norm_num,log_pow] at h
    dsimp only [L];norm_num at h;linarith [log_two_gt_d9]
  have lp' : 0<L := by linarith
  let u := (4/25)/L^2
  have un : 0 ≤ u := by dsimp [u];positivity
  have us : u ≤ 1/2 := by dsimp [u];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [sq_nonneg (L-1)]
  have eu : exp u ≤ 1+2*u := by
    have he := Real.add_one_le_exp (-u)
    rw [Real.exp_neg,←one_div] at he
    have hmul := (le_div_iff₀ (Real.exp_pos _)).mp he
    have hh : (1+2*u)*(1-u) ≥ 1 := by nlinarith [mul_nonneg un (show 0 ≤ 1-2*u by linarith)]
    by_contra! hbad
    have hx := mul_lt_mul_of_pos_right hbad (show 0 < 1-u by linarith)
    nlinarith only [hmul,hh,hx] 
  have eg : exp eulerMascheroniConstant ≤ 2 := by
    refine (exp_le_exp.mpr (Real.eulerMascheroniConstant_lt_two_thirds.le.trans ?_)).trans_eq (exp_log (by norm_num : (0:ℝ)<2))
    linarith [Real.log_two_gt_d9]
  have h := log_margin_weak_tail hn H rfl hH
  change log (abundancy n)-eulerMascheroniConstant-log L ≤ u at h
  have ha := exp_le_exp.mpr (show log (abundancy n) ≤ eulerMascheroniConstant+log L+u by linarith)
  rw [exp_log (abundancy_pos (Nat.pos_of_ne_zero hn)),exp_add,exp_add,exp_log lp'] at ha
  have hbound := ha.trans (mul_le_mul_of_nonneg_left eu (by positivity))
  have scale : exp eulerMascheroniConstant*L*(1+2*u) =
      exp eulerMascheroniConstant*L + ((8/25)*exp eulerMascheroniConstant)/L := by
    dsimp [u];field_simp;ring
  rw [scale] at hbound
  have hb : ((8/25)*exp eulerMascheroniConstant)/L ≤ (6483/10000)/L := by
    rw [div_le_div_iff₀ (by positivity) lp'];nlinarith [mul_le_mul_of_nonneg_right eg lp'.le]
  have hf := hbound.trans (add_le_add_right hb _)
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  change (Robin1984.Core.sigmaOneNat n:ℝ)/n ≤ _ at hf
  have hf' := (div_le_iff₀ np).mp hf
  simpa only [Core.sigmaOneNat,ArithmeticFunction.sigma_one_apply,Nat.cast_sum] using
    hf'.trans_eq (show _ = exp eulerMascheroniConstant*n*L + (6483/10000)*n/L by ring)
end Robin1984
