import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Reduction
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Task405ad22f3ddbf08b772029c0
import Conjectures.Cuts.Task13c79ee6587a766928235438

open Real Finset
namespace Robin1984

private theorem log_anchor {a : ℝ} (ha : 0 < a) (hu : a ≤ 75000) :
    log a ≤ 45/4 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 45
  have h' : a^4 ≤ exp 1 ^ 45 := calc
    _ ≤ (75000:ℝ)^4 := pow_le_pow_left₀ ha.le hu _
    _ ≤ _ := (by norm_num : (75000:ℝ)^4 ≤ 2.7182818283^45).trans h
  have l := log_le_log (pow_pos ha _) h'
  rw [log_pow,log_pow,log_exp] at l
  norm_num at l
  linarith

private theorem log_scale {y a : ℝ} (k : ℕ) (ha : 0 < a) (hay : a ≤ y)
    (hsmall : a^k ≤ 75000) (hk : (k:ℝ) ≤ 45/4) :
    log (y^k) ≤ (45/4)*(y/a) := by
  have hb := log_anchor (pow_pos ha k) hsmall
  have hratio : 1 ≤ y/a := (one_le_div ha).mpr hay
  have hy : 0 < y := ha.trans_le hay
  have ht := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [Real.log_div hy.ne' ha.ne'] at ht
  rw [Real.log_pow] at hb ⊢
  nlinarith only [hb,mul_le_mul_of_nonneg_left ht k.cast_nonneg,
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hratio)]

theorem mid_growth {x : ℝ} (hx : (37283397387/500000:ℝ)<x) :
    log x ≤ (413/10000)*sqrt x ∧ log x ≤ (268/1000)*x^(1/3:ℝ) := by
  have xp : 0 < x := by linarith
  have s : (273:ℝ) ≤ sqrt x := (le_sqrt (by norm_num) xp.le).2 (by linarith)
  have sc := log_scale 2 (by norm_num : (0:ℝ)<273) s (by norm_num) (by norm_num)
  rw [Real.sq_sqrt xp.le] at sc
  have r3 : (x^(1/3:ℝ))^3=x := by
    rw [←Real.rpow_mul_natCast xp.le]
    norm_num
  have rp := Real.rpow_nonneg xp.le (1/3:ℝ)
  have hc : (42:ℝ) ≤ x^(1/3:ℝ) := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h rp (by decide : 3≠0)
    rw [r3] at h'
    linarith
  have cc := log_scale 3 (by norm_num : (0:ℝ)<42) hc (by norm_num) (by norm_num)
  rw [r3] at cc
  constructor
  · linarith [sqrt_nonneg x]
  · linarith

theorem mid_scale {x : ℝ} (hx : (37283397387/500000:ℝ)<x) :
    ((433/100:ℝ)*sqrt x*log x + 2*x^(1/3:ℝ)*(log x)^2 + (log x)^2)
      ≤ (325/1000)*x := by
  have xp : 0 < x := by linarith
  have lp : 0 ≤ log x := log_nonneg (by linarith)
  obtain ⟨hs,hc⟩ := mid_growth hx
  have sr := Real.sqrt_nonneg x
  have cr := Real.rpow_nonneg xp.le (1/3:ℝ)
  have h₁ := mul_le_mul_of_nonneg_left hs sr
  have h₂ := pow_le_pow_left₀ lp hs 2
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp hc 2) cr
  have r3 : (x^(1/3:ℝ))^3=x := by rw [←Real.rpow_mul_natCast xp.le];norm_num
  nlinarith only [h₁,h₂,h₃,r3,Real.sq_sqrt xp.le,xp]

theorem mid_finish {n : ℕ} (hn : n ≠ 0) {H : ℝ} (e : H=log (n:ℝ))
    (hh : (37283397387/500000:ℝ)<H)
    (h : log (abundancy n)-eulerMascheroniConstant-log (log H) ≤ (325/1000)/(log H)^2) :
    (∑ d ∈ n.divisors,(d:ℝ)) ≤ exp eulerMascheroniConstant*n*log (log (n:ℝ)) +
      ((6483:ℝ)/10000)*n/log (log (n:ℝ)) := by
  let L := log H
  have lp : 10 ≤ L := by
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith only [hh,he])
  have lpos : 0 < L := by linarith
  let u := (325/1000)/L^2
  have u0 : 0 ≤ u := by dsimp [u];positivity
  have u1 : u ≤ 1/200 := by
    dsimp [u];rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L-10)]
  have eu : exp u ≤ 1+(101/100)*u := by
    have he := Real.add_one_le_exp (-u)
    rw [Real.exp_neg,←one_div] at he
    have hmul := (le_div_iff₀ (Real.exp_pos _)).mp he
    by_contra! hb
    have hx := mul_lt_mul_of_pos_right hb (show 0<1-u by linarith)
    nlinarith only [hmul,hx,mul_nonneg u0 (show 0≤1/100-(101/100)*u by linarith)]
  have eg : exp eulerMascheroniConstant ≤ 196/100 := by
    have h₁ := Real.exp_le_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds.le
    have h₂ := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 2
    have heq : (exp (2/3))^3 = (exp 1)^2 := by rw [←exp_nat_mul,←exp_nat_mul];norm_num
    by_contra! hb
    have hb' := pow_lt_pow_left₀ (hb.trans_le h₁) (by norm_num : (0:ℝ)≤196/100) (by decide : 3≠0)
    rw [heq] at hb'
    norm_num at h₂ hb'
    linarith only [hb',h₂]
  change log (abundancy n)-eulerMascheroniConstant-log L ≤ u at h
  have ha := exp_le_exp.mpr (show log (abundancy n) ≤ eulerMascheroniConstant+log L+u by linarith)
  rw [exp_log (abundancy_pos (Nat.pos_of_ne_zero hn)),exp_add,exp_add,exp_log lpos] at ha
  have b := ha.trans (mul_le_mul_of_nonneg_left eu (by positivity))
  have fac : exp eulerMascheroniConstant*L*(1+101/100*u) =
      exp eulerMascheroniConstant*L + ((101/100)*(325/1000)*exp eulerMascheroniConstant)/L := by
    dsimp [u];field_simp
  rw [fac] at b
  have hcor : ((101/100)*(325/1000)*exp eulerMascheroniConstant)/L ≤ (6483/10000)/L :=
    div_le_div_of_nonneg_right (by linarith only [eg]) lpos.le
  have hf := b.trans (add_le_add_right hcor _)
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  change (Core.sigmaOneNat n:ℝ)/n ≤ _ at hf
  have hf' := (div_le_iff₀ np).mp hf
  subst H
  simpa only [Core.sigmaOneNat,ArithmeticFunction.sigma_one_apply,Nat.cast_sum] using
    hf'.trans_eq (show _ = exp eulerMascheroniConstant*n*L + (6483/10000)*n/L by ring)
end Robin1984

open Real Finset
namespace Robin1984

theorem mid_of_estimates {n : ℕ} {H : ℝ} (he : H=log (n:ℝ))
    (lo : (37283397387/500000:ℝ)<H)
    (hm : MertensLowerTransfer.strictSum H ≤ log (log H)+MertensLowerTransfer.mertensConstant+
      2/(sqrt H*log H))
    (hp : |Chebyshev.psi H-H| ≤ (47/50)*sqrt H) :
    (∑ d ∈ n.divisors,(d:ℝ)) ≤ exp eulerMascheroniConstant*n*log (log (n:ℝ)) +
      ((6483:ℝ)/10000)*n/log (log (n:ℝ)) := by
  have hn : n ≠ 0 := by rintro rfl;norm_num at he;linarith
  have xp : 0 < H := by linarith
  have sr := Real.sqrt_pos.mpr xp
  have sq := Real.sq_sqrt xp.le
  have lp : 0 < log H := log_pos (by linarith)
  have hf := log_margin_upper hn he (by linarith)
  have hend := (MertensLowerTransfer.strict_endpoints H xp).2
  rw [MertensLowerTransfer.constant_eq] at hm
  have hc := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (x:=H) (by linarith)).2
  have hlog4 : log 4 ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
  have htheta : H-Chebyshev.theta H ≤ (233/100)*sqrt H + 2*H^(1/3:ℝ)*log H := by
    linarith only [(abs_le.mp hp).1,hc,mul_le_mul_of_nonneg_right hlog4 sr.le]
  have hall : log (abundancy n)-eulerMascheroniConstant-log (log H) ≤
      2/(sqrt H*log H)+1/H+((233/100)*sqrt H+2*H^(1/3:ℝ)*log H)/(H*log H) := by
    linarith only [hf,hm,hend,div_le_div_of_nonneg_right htheta (mul_nonneg xp.le lp.le)]
  apply mid_finish hn he lo (hall.trans ?_)
  have hnorm : 2/(sqrt H*log H)=2*sqrt H/(H*log H) := by
    field_simp
    nlinarith only [sq]
  rw [hnorm]
  calc
    _ = ((433/100)*sqrt H*log H+2*H^(1/3:ℝ)*(log H)^2+(log H)^2)/(H*(log H)^2) := by
      field_simp
      ring
    _ ≤ ((325/1000)*H)/(H*(log H)^2) := div_le_div_of_nonneg_right (mid_scale lo) (by positivity)
    _ = _ := by field_simp
end Robin1984

theorem Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound :
letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ n : ℕ, 3 ≤ n →
    Finset.sum (Nat.divisors n) (fun d : ℕ => (d : ℝ)) ≤
      Real.exp γ * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
      ((6483 : ℝ) / 10000) * (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  apply Robin1984.robinOfRemainingInterval
  intro n lo hi
  let H := log (n:ℝ)
  have hlo : (37283397387/500000:ℝ)<H := lo
  have hhi : H < (10:ℝ)^8 := hi
  apply Robin1984.mid_of_estimates (H:=H) rfl hlo
  · by_cases hc : H ≤ (10:ℝ)^6
    · have h0 := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 10
      rw [← Real.exp_nat_mul] at h0
      norm_num at h0
      exact (Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 H (by linarith only [hlo,h0]) hc).2
    · exact (Conjectures.Cuts.Task13c79ee6587a766928235438 H (lt_of_not_ge hc) (by linarith)).2
  · exact PsiFinite.GoldbachChebyshev.lowerRange H (by norm_num;linarith only [hlo])
      (by norm_num;linarith only [hhi])
