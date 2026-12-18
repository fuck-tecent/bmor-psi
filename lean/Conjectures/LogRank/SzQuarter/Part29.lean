import Conjectures.LogRank.SzQuarter.Part28

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentCoarse.SmallError
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t}

lemma high_terminal (t : Tools) : ∀ᶠ p in high t, p.TerminalChecks := by
  have h₁ := ((Factor.dim (t := t)).big.mul Factor.logK.big).tiny
  have h₂ := (((Factor.cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 10)).mul
    Factor.dim).mul Factor.logK).fit (by norm_num : (0:ℝ) < 0.02)
  filter_upwards [high_slack t,high_first t 1000 (by norm_num),h₁,h₂] with p hs hl hd hw
  exact ⟨hs,hl,by rwa [mul_comm],hw⟩

lemma high_scale (t : Tools) :
    ∀ᶠ p in high t, tiny p.K p.σ ≤ lowerScale p.K p.D p.δ ^ 2 := by
  filter_upwards [(Factor.inv_lower.big.pow 2).tiny] with p hh
  have he := lowerScale_pos p.hk p.hd p.hδ
  rw [inv_pow,mul_comm,← div_eq_mul_inv,div_le_one (by positivity)] at hh
  exact hh

lemma Plan.correction (p : Plan t) : p.G₀ * (2*√(8*p.s)) ≤ 0.001 := by
  have hg := zero_lt_one.trans_le p.g_one
  have hs := p.score_pos
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  rw [Plan.s]
  have hh : p.G₀^2 ≤ p.G₀^4 := pow_le_pow_right₀ p.g_one (by decide)
  rw [show p.G₀^2 * ((2:ℝ)^2 * (8 * ((10^6*p.G₀)^4)⁻¹)) =
      (32*p.G₀^2)/(10^6*p.G₀)^4 by ring,div_le_iff₀ (by positivity)]
  linarith only [hh,pow_nonneg hg.le 4]

lemma high_mismatch (t : Tools) :
    ∀ᶠ p in high t, p.G₀*p.mismatch + p.β ≤ 0.01 := by
  have h := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 1000)).mul
    Factor.growth.big).tiny
  filter_upwards [h,high_beta t] with p hh hβ
  rw [Plan.mismatch,mul_add]
  linarith only [hh,p.correction,hβ]

lemma raw_linear (p : Plan t) {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ p.cap) :
    raw p.b m ≤ 1000*p.b^2*p.cap := by
  have h : m^(0.775:ℝ) ≤ m := by
    exact (rpow_le_rpow_of_exponent_le hm (by norm_num : (0.775:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  exact mul_le_mul_of_nonneg_left (h.trans hm') (by positivity)

lemma high_raw (t : Tools) : ∀ᶠ p in high t, ∀ m : ℝ, 1 ≤ m → m ≤ p.cap →
    p.top*(raw p.b m*tiny p.K p.σ^18) ≤ p.charge := by
  have hf := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 1000)).mul
    (Factor.plan_b.big.pow 2)).mul Factor.cap
  have hh := ((Factor.top.big.mul hf).mul Factor.inv_charge.big).tiny
  filter_upwards [hh,high_slack t] with p h hs
  intro m hm hm'
  have ht := p.charge_pos
  rw [mul_right_comm _ p.charge⁻¹,← div_eq_mul_inv,div_le_one ht,mul_assoc] at h
  have hr : 0 ≤ 1000*p.b^2*p.cap := by have hp := p.cap_pos; positivity
  rw [← mul_assoc] at h
  refine le_trans ?_ h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (raw_linear p hm hm') (pow_le_of_le_one hs.lpos.le hs.lone (by decide))
      (pow_nonneg hs.lpos.le _) hr) (zero_le_one.trans p.top_one)

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.TransportError
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {m A : ℝ}
namespace Plan

def leftPrice (p : Plan t) :=
  1000*(p.penalty₀+1)^6*(p.top+1)^2*(p.J:ℝ)*p.G₀*p.b^2

def rightPrice (p : Plan t) :=
  p.linearCost^10*(p.top+1)^2*(1001*p.b^2)*3

lemma left_bound (p : Plan t) (hm : 1 ≤ m)
    (hA : A ≤ (p.J:ℝ)*m^(0.005:ℝ)) :
    1000*(p.penalty₀+1)^6*(p.top+1)^2*A*p.G₀*p.b^2*m^(-0.225:ℝ) ≤
      p.leftPrice / m^(0.22:ℝ) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hg := zero_lt_one.trans_le p.g_one
  have ht : 0 ≤ 1000*(p.penalty₀+1)^6*(p.top+1)^2 := by positivity
  have hw := mul_le_mul_of_nonneg_left hA ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw hg.le) (sq_nonneg p.b))
    (rpow_nonneg hm₀.le (-0.225:ℝ))).trans_eq ?_
  rw [leftPrice,div_eq_mul_inv,← rpow_neg hm₀.le,
    show -(0.22:ℝ) = 0.005 + -0.225 by norm_num,rpow_add hm₀]
  ring

lemma raw_plus (p : Plan t) (hm : 1 ≤ m) (hm' : m ≤ p.cap) :
    1+raw p.b m ≤ 1001*p.b^2*p.cap := by
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.b_one (n := 2)) p.cap_one
  linarith only [hh,raw_linear p hm hm']

set_option maxRecDepth 4096 in
lemma right_bound (p : Plan t) (hm : 1 ≤ m) (hm' : m ≤ p.cap) :
    p.R^10*(p.top+1)^2*(1+raw p.b m)*(p.β+p.β+p.β) ≤ p.rightPrice/p.cap := by
  have hw := mul_le_mul_of_nonneg_left (p.raw_plus hm hm')
    (by positivity : 0 ≤ p.R^10*(p.top+1)^2)
  have hβ := p.β_pos
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ p.β+p.β+p.β)).trans ?_
  have hp := p.cap_pos
  have hl : p.cap^12 * p.β ≤ 1 := by
    rw [β,← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ p.cap_one (by decide)
  have ht : 0 ≤ p.rightPrice := by unfold rightPrice; positivity
  rw [le_div_iff₀ hp]
  refine le_trans ?_ (mul_le_of_le_one_right ht hl)
  rw [R_eq,rightPrice]
  exact le_of_eq (by ring)

lemma charge_half {a b : ℝ} (p : Plan t) (hb : 0 < b)
    (h : 2*a*p.charge⁻¹ ≤ b) : a/b ≤ p.charge/2 := by
  rw [← div_eq_mul_inv,div_le_iff₀ p.charge_pos] at h
  rw [div_le_iff₀ hb]
  linarith only [h]

end Plan

namespace Factor

lemma leftPrice : SmallCost (fun p : Plan t => p.leftPrice) := by
  have one := cnst (seedBase t) (a := 1) le_rfl
  have c := cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 1000)
  exact ((((c.mul ((penalty.add one).pow 6)).mul
    ((top.add one).pow 2)).mul plan_J).mul growth).mul (plan_b.pow 2)

lemma rightPrice : SmallCost (fun p : Plan t => p.rightPrice) := by
  have one := cnst (seedBase t) (a := 1) le_rfl
  have c := cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 1001)
  exact (((linearCost.pow 10).mul ((top.add one).pow 2)).mul
    (c.mul (plan_b.pow 2))).mul (cnst _ (by norm_num))

end Factor

lemma high_transport (t : Tools) : ∀ᶠ p in high t, ∀ m A : ℝ,
    (p.m₀:ℝ) ≤ m → m ≤ p.cap → 0 ≤ A → A ≤ (p.J:ℝ)*m^(0.005:ℝ) →
    p.overhead m A ≤ p.charge := by
  have hc := Factor.cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 2)
  have hl := ((hc.mul Factor.leftPrice).mul Factor.inv_charge).fit (by norm_num :
    (0:ℝ) < 0.22)
  have hr := ((hc.mul Factor.rightPrice).mul Factor.inv_charge).fit_one
  filter_upwards [hl,hr] with p h₁ h₂
  intro m A hm hm' _ hA
  have hm₁ := p.m1.trans hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hL := (p.left_bound hm₁ hA).trans (p.charge_half (rpow_pos_of_pos hm₀ _)
    (h₁.trans (rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num))))
  have hR := (p.right_bound hm₁ hm').trans (p.charge_half p.cap_pos
    (h₂.trans (hm.trans hm')))
  exact (add_le_add hL hR).trans_eq (add_halves _)

lemma high_costs (t : Tools) : ∀ᶠ p in high t, p.Costs := by
  filter_upwards [high_terminal t,high_scale t,high_beta t,high_mismatch t,high_raw t,
    high_transport t] with p ht hs hb hm hr hl
  exact ⟨ht,hs,hb.trans (by norm_num),hm,hr,hl⟩

lemma high_paths (t : Tools) : ∀ᶠ p in high t, p.PathChecks := by
  filter_upwards [high_costs t,high_levels t] with p hc hl
  exact ⟨hc,hl⟩

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.FinalSize
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {n H : ℕ} {m ε : ℝ}
namespace Plan

def fixedCost (p : Plan t) :=
  2+5*p.D+1/rate + log p.T + log (1/p.β) + log (2+log p.K) + 1/(p.σ/10^5)

def trialLoad (p : Plan t) (m ε : ℝ) :=
  TangentQuantum.size p.K (5*p.D) rate m p.T (p.β*ε) + 1/(p.σ/10^5)

def calibratedTrial (p : Plan t) (H : ℕ) : Prop :=
  ∀ m ε : ℝ, p.m₀ ≤ m → m ≤ p.cap → 0 < ε → ε ≤ 1 →
    let S := work p.K p.D p.δ p.σ m ε ^ H
    exp (-S) ≤ p.β*ε ∧ p.trialLoad m ε ^ t.L ≤ S

set_option maxRecDepth 4096 in
lemma load_eq (p : Plan t) (hm : 0 < m) (he : 0 < ε) :
    p.trialLoad m ε = p.fixedCost + log m + log (2/ε) := by
  have ht := zero_lt_one.trans_le p.T_ge
  have hβ := p.β_pos
  unfold trialLoad TangentQuantum.size fixedCost
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) ht.ne',
    log_mul (by norm_num) hm.ne',log_mul hβ.ne' he.ne',one_div p.β,log_inv,
    log_div (by norm_num) he.ne']
  ring

set_option maxRecDepth 4096 in
lemma load_precision (p : Plan t) (hm : 1 ≤ m) (he : 0 < ε) :
    -log (p.β*ε) ≤ p.trialLoad m ε := by
  rw [p.load_eq (zero_lt_one.trans_le hm) he,fixedCost,log_mul p.β_pos.ne' he.ne',
    log_div (by norm_num) he.ne',one_div p.β,log_inv]
  have hs := p.hσ
  linarith only [p.hd,log_nonneg p.T_ge,p.loglog_nn,log_nonneg hm,
    log_nonneg (by norm_num : (1:ℝ) ≤ 2),show 0 ≤ 1/(p.σ/10^5) by positivity,
    show 0 ≤ 1/rate by norm_num [rate]]

lemma extra_nn (he : 0 < ε) (he' : ε ≤ 1) : 0 ≤ log (2/ε) :=
  log_nonneg ((le_div_iff₀ he).mpr (by linarith))

lemma full_work (hm : p.m₀ ≤ m) (he : 0 < ε) (he' : ε ≤ 1) :
    p.total ≤ work p.K p.D p.δ p.σ m ε := by
  have hl := log_le_log (zero_lt_one.trans_le p.m1) hm
  unfold total small work
  linarith only [hl,extra_nn he he']

lemma load_bound (h : p.fixedCost ≤ p.total^n) (hn : 0 ≤ p.fixedCost)
    (hm : p.m₀ ≤ m) (he : 0 < ε) (he' : ε ≤ 1) :
    0 ≤ p.trialLoad m ε ∧ p.trialLoad m ε ≤ work p.K p.D p.δ p.σ m ε ^ (n+2) := by
  let w := work p.K p.D p.δ p.σ m ε
  have hm' := p.m1.trans hm
  have hw : p.total ≤ w := full_work hm he he'
  have hw₂ := p.total_two.trans hw
  have hw₁ := p.total_one.trans hw
  have h₁ : p.fixedCost ≤ w^(n+1) :=
    h.trans ((pow_le_pow_left₀ (zero_le_one.trans p.total_one) hw _).trans
      (pow_le_pow_right₀ hw₁ (Nat.le_succ n)))
  have h₂ : log m + log (2/ε) ≤ w^(n+1) := by
    refine le_trans ?_ (le_self_pow₀ hw₁ (Nat.succ_ne_zero n))
    have hs := p.hσ
    have hh := p.small_two
    unfold w work
    unfold small at hh
    linarith only [hh,one_div_pos.mpr hs]
  rw [p.load_eq (zero_lt_one.trans_le hm') he]
  refine ⟨by linarith only [hn,log_nonneg hm',extra_nn he he'],?_⟩
  change _ ≤ w^(n+2)
  rw [pow_succ]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hw₂
    (pow_nonneg (zero_le_one.trans hw₁) (n+1))]

set_option maxRecDepth 4096 in
lemma calibrated_of_load (h : p.fixedCost ≤ p.total^n) (hn : 0 ≤ p.fixedCost)
    (hH : (n+2)*(t.L+1) ≤ H) : p.calibratedTrial H := by
  intro m ε hm _ he he'
  have hw := p.total_one.trans (full_work hm he he')
  obtain ⟨hl,hu⟩ := load_bound h hn hm he he'
  have h₁ : n+2 ≤ H := (Nat.le_mul_of_pos_right (n+2) (Nat.succ_pos t.L)).trans hH
  have h₂ : (n+2)*t.L ≤ H := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hH
  constructor
  · rw [← log_le_log_iff (exp_pos _) (mul_pos p.β_pos he),log_exp,neg_le]
    exact (p.load_precision (p.m1.trans hm) he).trans
      (hu.trans (pow_le_pow_right₀ hw h₁))
  · refine (pow_le_pow_left₀ hl hu _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hw h₂

end Plan

namespace Poly

lemma fixedCost : Poly (trialBase t) (fun p => p.fixedCost) := by
  have h₁ := cnst (trialBase t) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := (cnst (trialBase t) (by norm_num : (0:ℝ) ≤ 5)).mul dim.small.big
  have h₃ := cnst (trialBase t) (by norm_num [rate] : 0 ≤ 1/rate)
  have h₄ : Poly (trialBase t) (fun p => 1/(p.σ/10^5)) := by
    refine ((cnst _ (by norm_num : (0:ℝ) ≤ 10^5)).mul sigma).agree ?_
    exact Eventually.of_forall fun p => by rw [one_div,one_div,inv_div,div_eq_mul_inv]
  exact (((((h₁.add h₂).add h₃).add Factor.T.cost).add
    Factor.one_beta.cost).add loglog.big).add h₄

end Poly

lemma high_quantum (t : Tools) :
    ∃ n : ℕ, ∀ᶠ p in high t, ∀ H : ℕ, n ≤ H → p.calibratedTrial H := by
  obtain ⟨n,hn⟩ := (Poly.fixedCost (t := t)).bound
  refine ⟨(n+2)*(t.L+1),?_⟩
  filter_upwards [hn,Poly.fixedCost.nn] with p hh hp
  exact fun H => Plan.calibrated_of_load hh hp

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Calibration
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t}

lemma program_size (t : Tools) : Poly (trialBase t) (fun p => programSize p.D p.cap) := by
  have c := Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)
  have d := (Factor.cnst _ (by norm_num : (1:ℝ) ≤ 5)).mul (Factor.dim (t := t)).big
  have h := c.mul (c.mul ((Factor.cap.add (Factor.cnst _ le_rfl)).mul d))
  have h₁ := Poly.cnst (trialBase t) (show 0 ≤ 2+log 5 by
    linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 5)])
  exact (h₁.add h.cost).add (Poly.cnst _ (by norm_num [rate]))

lemma high_prog (t : Tools) :
    ∀ᶠ p in high t, ∀ m : ℝ, 1 ≤ m → m ≤ p.cap → programSize p.D m ^ t.G ≤ log p.K := by
  filter_upwards [((program_size t).pow t.G).second] with p hh
  intro m hm hm'
  have hd := p.d0
  have hw : 1 ≤ 2*(2*((m+1)*(5*p.D))) := by
    have h : 1 ≤ (m+1)*(5*p.D) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith only [p.d1])
    linarith only [h]
  have he : 0 ≤ programSize p.D m := by
    unfold programSize
    linarith only [log_nonneg hw,log_nonneg (by norm_num : (1:ℝ) ≤ 5),
      show 0 ≤ 1/rate by norm_num [rate]]
  refine (pow_le_pow_left₀ he ?_ t.G).trans hh
  unfold programSize
  gcongr

lemma high_exponent (t : Tools) :
    ∃ B : ℕ, ∀ᶠ p in high t, p.cap ≤ (p.m₀:ℝ)^(ratio p.D ^ B) ∧ p.b ≤ (2+p.D)^B ∧
      gain p.K p.D p.δ B * p.top ≤ 0.03 := by
  have htop := (Factor.cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 100)).mul Factor.top
  obtain ⟨n,hn⟩ := htop.cost.bound
  obtain ⟨j,hj⟩ := (Poly.plan_b (t := t)).bound
  let B := (t.B+4)*(t.A+20) + j + n
  refine ⟨B,?_⟩
  filter_upwards [hn,hj] with p hl hb
  refine ⟨rpow_le_rpow_of_exponent_le p.m1
    (pow_le_pow_right₀ p.ratio_one (by unfold Plan.capExp B; omega)),
    hb.trans (pow_le_pow_right₀ ((arityBase t).one p) (by unfold B; omega)),?_⟩
  have hl' := hl.trans (pow_le_pow_right₀ p.small_one (by unfold B; omega : n ≤ B))
  have ht := zero_lt_one.trans_le p.top_one
  have hh := (log_le_iff_le_exp (by positivity : 0 < 100*p.top)).mp hl'
  change exp (-(p.small^B)) * p.top ≤ 0.03
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  change 100*p.top ≤ exp (p.small^B) at hh
  linarith only [hh,ht]

lemma high_checks (t : Tools) :
    ∃ B H : ℕ, ∀ᶠ p in high t, ∀ h : ℕ, H ≤ h → p.Checks B h := by
  obtain ⟨B,hB⟩ := high_exponent t
  obtain ⟨H,hH⟩ := high_quantum t
  have hname := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)).add
    Factor.plan_names.big).tiny
  have hdeg := ((Factor.plan_b (t := t)).pow 1000).fit_one
  have hprep := (((Factor.prep (t := t)).add Poly.sigma).pow t.N).second
  refine ⟨B,H,?_⟩
  filter_upwards [hB,hH,high_paths t,hname,hdeg,hprep,high_reg t (by norm_num :
    (1:ℝ) ≤ 2),high_prog t] with p hb hh hq hn hd hp hs hg
  exact fun h he => ⟨hq,hb.1,hb.2.1,hb.2.2,hn,hd,hp,hs,hg,hh h he⟩

theorem calibrated (t : Tools) : ∃ B H : ℕ, Calibrated t B H := by
  obtain ⟨B,H,hH⟩ := high_checks t
  obtain ⟨n,hn⟩ := high_iff.mp hH
  refine ⟨B,max n H,fun p hl hu => hn p ?_ _ (le_max_right _ _)⟩
  exact Plan.Large.down (p := p) ⟨hl,hu⟩ (le_max_left _ _)

theorem calibrated_search (t : Tools) : ∃ B H : ℕ, Search t.C t.L B H := by
  obtain ⟨B,H,h⟩ := calibrated t
  exact ⟨B,H,search_of_calibrated h⟩

end LogRank.TangentCoarse
end

-- LogRank.TangentQuantum.Size
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

structure Setting (K D e : ℝ) (m : ℕ) (T δ : ℝ) : Prop where
  base : 2 ≤ K
  dim : 1 ≤ D
  rate : 0 < e
  rate1 : e ≤ 1
  copies : 1 ≤ m
  norm : 1 ≤ T
  pos : 0 < δ
  acc : δ ≤ 1

def width (D e : ℝ) := 16 * (D+1) * (1/e)

namespace Setting
variable {K D e T δ : ℝ} {m : ℕ} (p : Setting K D e m T δ)
include p

lemma m1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr p.copies
lemma mp : (0:ℝ) < m := by linarith [p.m1]
lemma kp : 0 < K := by linarith [p.base]
lemma dp : 0 < D := by linarith [p.dim]
lemma tp : 0 < T := by linarith [p.norm]
lemma inv : 1 ≤ 1/e := (one_le_div p.rate).mpr p.rate1
lemma lK : 0 ≤ log K := log_nonneg (by linarith [p.base])
lemma lT : 0 ≤ log T := log_nonneg p.norm
lemma lm : 0 ≤ log m := log_nonneg p.m1
lemma lδ : 0 ≤ -log δ := neg_nonneg.mpr (log_nonpos p.pos.le p.acc)
lemma llK : 0 ≤ log (2+log K) := log_nonneg (by linarith [p.lK])
omit p in
lemma l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
lemma amount : (size K D e m T δ) = 2+D+1/e + (log 2 + log m + log T - log δ) + log (2+log K) := by
  have hm := p.mp
  have ht := p.tp
  have hd := p.pos
  rw [size, log_div (by positivity) hd.ne', log_mul (by positivity) ht.ne',
    log_mul (by positivity) hm.ne']

lemma parts :
    4 ≤ (size K D e m T δ) ∧ D ≤ (size K D e m T δ) ∧ 1/e ≤ (size K D e m T δ) ∧ log m ≤ (size K D e m T δ) ∧ log T ≤ (size K D e m T δ) ∧ -log δ ≤ (size K D e m T δ) ∧ log 2 ≤ (size K D e m T δ) ∧
    log (2+log K) ≤ (size K D e m T δ) := by
  rw [p.amount]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [p.dim,p.inv,p.lT,p.lm,p.lδ,p.llK,l2]

lemma four : 4 ≤ (size K D e m T δ) := p.parts.1
lemma two : 2 ≤ (size K D e m T δ) := by linarith only [p.four]
lemma one : 1 ≤ (size K D e m T δ) := by linarith only [p.four]
lemma Dbound : PowerLimit (size K D e m T δ) 1 D := PowerLimit.basic p.two p.dp.le p.parts.2.1
lemma eBound : PowerLimit (size K D e m T δ) 1 (1/e) := PowerLimit.basic p.two
  (zero_le_one.trans p.inv) p.parts.2.2.1
lemma mBound : PowerLimit (size K D e m T δ) 1 (log m) := PowerLimit.basic p.two p.lm p.parts.2.2.2.1
lemma TBound : PowerLimit (size K D e m T δ) 1 (log T) := PowerLimit.basic p.two p.lT p.parts.2.2.2.2.1
lemma δBound : PowerLimit (size K D e m T δ) 1 (-log δ) := PowerLimit.basic p.two p.lδ p.parts.2.2.2.2.2.1
lemma log2Bound : PowerLimit (size K D e m T δ) 1 (log 2) :=
  PowerLimit.basic p.two l2 p.parts.2.2.2.2.2.2.1
lemma llBound : PowerLimit (size K D e m T δ) 1 (log (2+log K)) :=
  PowerLimit.basic p.two p.llK p.parts.2.2.2.2.2.2.2

lemma num {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 10^6) : PowerLimit (size K D e m T δ) 10 c :=
  ⟨p.two,hc,hc'.trans ((by norm_num : (10:ℝ)^6 ≤ 4^10).trans
    (pow_le_pow_left₀ (by norm_num) p.four 10))⟩

lemma widthBound : PowerLimit (size K D e m T δ) 13 (width D e) :=
  ((p.num (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul
    (p.Dbound.add (PowerLimit.one p.two))).mul p.eBound

lemma expBound : PowerLimit (size K D e m T δ) 144 (TangentStates.exponent (width D e)) :=
  ((p.num (by norm_num : (0:ℝ) ≤ 10^6) (by norm_num)).mul
    (p.widthBound.add (PowerLimit.one p.two))).pow 6

lemma width1 : 1 ≤ width D e :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [p.dim])) p.inv

lemma width_eq : e/4 * width D e = 4*(D+1) := by
  have he := p.rate
  unfold width
  field_simp
  ring

lemma width_dim : (K^(e/4))^(width D e) = K^(4*(D+1)) := by
  rw [← Real.rpow_mul p.kp.le,p.width_eq]

lemma width_data (hU : (Fintype.card U : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D) :
    (Fintype.card (Option (U × Y)) : ℝ) ≤ (K^(e/4))^(width D e) := by
  rw [Fintype.card_option, Fintype.card_prod, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, p.width_dim]
  have hk := p.kp
  have hh : 1 ≤ K^D := Real.one_le_rpow (by linarith [p.base]) p.dp.le
  calc
    _ ≤ K^D * K^D + 1 := add_le_add (mul_le_mul hU hY (Nat.cast_nonneg _) (by positivity)) le_rfl
    _ ≤ K^(D+D+1) := by
      rw [Real.rpow_add hk,Real.rpow_one, Real.rpow_add hk]
      nlinarith only [p.base,mul_le_mul_of_nonneg_left p.base (sq_nonneg (K^D)),hh]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [p.base]) (by linarith [p.dim])

lemma width_aux (hS : (Fintype.card S : ℝ) ≤ K^(D*m)) :
    (Fintype.card S : ℝ) ≤ (K^(e/4))^(width D e*m) := by
  rw [← Real.rpow_mul p.kp.le, ← mul_assoc,p.width_eq]
  exact hS.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [p.base])
    (mul_le_mul_of_nonneg_right (by linarith [p.dim]) (Nat.cast_nonneg _)))

end Setting

namespace Setting
variable {K D e T δ τ : ℝ} {m : ℕ} (p : Setting K D e m T δ)
include p

lemma program (hs : (size K D e m T δ)^256 ≤ log K)
    (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^D)
    (hY : (Fintype.card Y : ℝ) ≤ K^D)
    (hS : (Fintype.card S : ℝ) ≤ K^(D*m))
    (s : Signal μ S) (f : X → E → ℝ)
    (hf : Bdd μ f 1)
    (h₁ : Scalar μ K e (fun x => prodVec (f x) (s.v x)))
    (h₂ : Mixed μ K e f s.v) : Program U Y s f K e (width D e) m := by
  have hb : 25000/e ≤ log K := by
    rw [div_eq_mul_one_div]
    exact ((p.num (by norm_num) (by norm_num)).mul p.eBound).end_le (by decide) hs
  have he := p.rate
  refine ⟨hu,p.base,he,hb,p.width1,?_,p.copies,?_,p.width_data hU hY,
    p.width_aux hS,hf,h₁,h₂⟩
  · rw [Real.rpow_def_of_pos p.kp]
    exact le_trans (by linarith [(div_le_iff₀ he).mp hb]) (Real.add_one_le_exp _)
  · rw [Real.log_rpow p.kp]
    have hh := (((p.num (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul
      p.expBound).mul p.eBound).end_le (by decide) hs
    rw [← mul_div_assoc, mul_one] at hh
    linarith only [(div_le_iff₀ he).mp hh]

lemma costBound (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : -log τ ≤ (size K D e m T δ)^40) :
    PowerLimit (size K D e m T δ) 220 (log (cost m (width D e) τ)) := by
  have hm := p.mp
  have ht : PowerLimit (size K D e m T δ) 40 (-log τ) :=
    ⟨p.two,neg_nonneg.mpr (log_nonpos hτ.le hτ'),hh⟩
  have h : log (cost m (width D e) τ) = (4*TangentStates.exponent (width D e)) *
      ((log 2 + log m) + (4 * (-log τ) + (log 2 + log 2))) := by
    rw [cost,price,Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hm.ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, show Real.log 4 = log 2+log 2 from by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
    push_cast
    ring
  rw [h]
  have h4 := p.num (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  exact ((h4.mul p.expBound).mul ((p.log2Bound.add p.mBound).add
    ((h4.mul ht).add (p.log2Bound.add p.log2Bound)))).inc (by decide)

lemma cost_le (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : -log τ ≤ (size K D e m T δ)^40) {L : ℕ}
    (hl : 220 ≤ L) : cost m (width D e) τ ≤ exp ((size K D e m T δ)^L) :=
  (Real.log_le_iff_le_exp (cost_pos p.copies hτ)).mp ((p.costBound hτ hτ' hh).inc hl).le

lemma sqrt_cost_le (hτ : 0 < τ) (hτ' : τ ≤ 1) (hh : -log τ ≤ (size K D e m T δ)^40) {L : ℕ}
    (hl : 220 ≤ L) : √(cost m (width D e) τ) ≤ exp ((size K D e m T δ)^L) := by
  have h := p.cost_le hτ hτ' hh hl
  refine Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,h.trans ?_⟩
  rw [sq]
  exact le_mul_of_one_le_right (exp_pos _).le
    (Real.one_le_exp_iff.mpr (pow_nonneg (by linarith [p.two]) _))

end Setting

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Axes
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq S] (s : Signal μ S)

def axes : Frame S :=
  ⟨s.ensemble.state.U,s.ensemble.state.U_left,s.ensemble.state.U_right⟩

def mass (i : S) := s.ensemble.state.eigen i

def axis (i : S) := (axes s).U.col i

def coord (i : S) (x : X) := s.v x ⬝ᵥ axis s i

def wave (i : S) (x : X) := (√(mass s i))⁻¹ * coord s i x

def coef (g : X → ℝ) (i : S) := μ.E fun x => wave s i x * g x

lemma mass_sum : ∑ i, mass s i = 1 := s.ensemble.state.eigen_sum

lemma mass_nn (i : S) : 0 ≤ mass s i := s.ensemble.state.eigen_nonneg i

lemma axes_second : (axes s).op (mass s) = second μ s.v := s.ensemble.state.spectral

lemma axis_orth (i j : S) : axis s i ⬝ᵥ axis s j = if i = j then 1 else 0 := by
  rw [axis,axis,← gram_dot,(axes s).left,Matrix.one_apply]

lemma axis_unit (i : S) : axis s i ⬝ᵥ axis s i = 1 := (axes s).col_unit i

lemma axis_norm (i : S) : vnorm (axis s i) = 1 := by
  rw [vnorm,axis_unit,Real.sqrt_one]

lemma axis_frame (u v : S → ℝ) :
    ∑ i, (u ⬝ᵥ axis s i) * (v ⬝ᵥ axis s i) = u ⬝ᵥ v := by
  simp only [dotProduct_comm u (axis s _),dotProduct_comm v (axis s _)]
  change ((axes s).Uᵀ *ᵥ u) ⬝ᵥ ((axes s).Uᵀ *ᵥ v) = _
  rw [mv_dot,transpose_transpose,mulVec_mulVec,(axes s).right,one_mulVec]

lemma axis_parseval (u : S → ℝ) :
    ∑ i, (u ⬝ᵥ axis s i)^2 = u ⬝ᵥ u := by simp only [sq,axis_frame]

lemma axis_image (i : S) :
    second μ s.v *ᵥ axis s i = mass s i • axis s i := by
  ext k
  rw [← axes_second, axis]
  change ((axes s).op (mass s) * (axes s).U) k i = _
  rw [Frame.op_act,Matrix.mul_diagonal,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

lemma coord_inner (i : S) (v : S → ℝ) :
    μ.E (fun x => coord s i x * (s.v x ⬝ᵥ v)) = mass s i * (axis s i ⬝ᵥ v) := by
  rw [← smul_eq_mul, ← smul_dotProduct, ← axis_image]
  have h (x : X) : projector (s.v x) *ᵥ axis s i = coord s i x • s.v x := by
    ext j
    simp [projector, vecMulVec_mulVec, coord, mul_comm]
  simp only [second,Matrix.sum_mulVec,smul_mulVec,h,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Law.E]

lemma coord_sq (i : S) :
    μ.E (fun x => coord s i x ^ 2) = mass s i := by
  simpa only [coord,sq,axis_unit,mul_one] using coord_inner s i (axis s i)

lemma coef_dot (v : S → ℝ) (i : S) :
    coef s (fun x => s.v x ⬝ᵥ v) i = √(mass s i) * (axis s i ⬝ᵥ v) := by
  rw [coef]
  simp only [wave,mul_assoc,Law.E_mul_left,coord_inner]
  rw [← mul_assoc]
  rcases (mass_nn s i).eq_or_lt with hz|hp
  · simp [← hz]
  · have he : (√(mass s i))⁻¹ * mass s i = √(mass s i) := by
      apply (mul_right_injective₀ (by positivity : √(mass s i) ≠ 0))
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul,Real.mul_self_sqrt hp.le]
    rw [he]

lemma wave_zero (i : S) (hi : mass s i = 0) (x : X) : wave s i x = 0 := by simp [wave,hi]

lemma wave_orth (i j : S) :
    μ.E (fun x => wave s i x * wave s j x) =
      if i = j ∧ 0 < mass s i then 1 else 0 := by
  have hh := coef_dot s (axis s j) i
  change μ.E (fun x => wave s i x * (s.v x ⬝ᵥ axis s j)) = _ at hh
  rw [axis_orth] at hh
  conv_lhs =>
    arg 2
    ext x
    rhs
    unfold wave coord
  conv_lhs =>
    arg 2
    ext x
    rw [mul_left_comm]
  rw [Law.E_mul_left,hh]
  by_cases h : i = j
  · subst j
    rcases (mass_nn s i).eq_or_lt with hz|hp
    · simp [← hz]
    · simp [hp, inv_mul_cancel₀ (by positivity : √(mass s i) ≠ 0)]
  · simp [h]

lemma wave_energy (i : S) : μ.E (fun x => wave s i x ^ 2) ≤ 1 := by
  simp only [sq,wave_orth]
  split <;> norm_num

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Bessel
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma E_finset {I : Type} (μ : Law X) (Q : Finset I) (g : X → I → ℝ) :
    μ.E (fun x => ∑ i ∈ Q, g x i) = ∑ i ∈ Q, μ.E (fun x => g x i) := by
  simp only [Law.E, Finset.mul_sum]
  exact sum_comm

variable [DecidableEq S] (s : Signal μ S) (Q : Finset S)

def part (g : X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ Q, wave s i x * coef s g i

lemma coef_zero (g : X → ℝ) {i : S} (hi : mass s i = 0) : coef s g i = 0 := by
  simp only [coef,wave_zero s i hi,zero_mul,Law.E_const]

lemma coef_congr {f g : X → ℝ} (h : ∀ x, 0 < μ x → f x = g x) :
    coef s f = coef s g :=
  funext fun _ => μ.E_congr fun x hx => by rw [h x hx]

lemma coef_scale (g : X → ℝ) (i : S) (b : ℝ) :
    coef s (fun x => b * g x) i = b * coef s g i := by
  simp only [coef, mul_left_comm (wave s i _) b, Law.E_mul_left]

lemma coef_sum {I : Type} (Q : Finset I) (g : X → I → ℝ) (i : S) :
    coef s (fun x => ∑ k ∈ Q, g x k) i = ∑ k ∈ Q, coef s (fun x => g x k) i := by
  simp only [coef, Finset.mul_sum, E_finset]

lemma part_pair (f g : X → ℝ) :
    μ.E (fun x => part s Q f x * g x) = ∑ i ∈ Q, coef s f i * coef s g i := by
  simp only [part, Finset.sum_mul, E_finset]
  exact sum_congr rfl fun i _ => by
    unfold coef
    rw [← Law.E_mul_left]
    exact μ.E_congr fun _ _ => by ring

lemma part_coef (g : X → ℝ) (i : S) :
    coef s (part s Q g) i = if i ∈ Q then coef s g i else 0 := by
  have h : coef s (part s Q g) i =
      ∑ j ∈ Q, (if i = j ∧ 0 < mass s i then (1:ℝ) else 0) * coef s g j := by
    unfold coef part
    simp only [Finset.mul_sum,E_finset,← mul_assoc,Law.E_mul_right,wave_orth]
    rfl
  rw [h]
  rcases (mass_nn s i).eq_or_lt with hz|hp
  · simp [← hz,coef_zero s g hz.symm]
  · simp [hp, ite_mul]

lemma part_energy (g : X → ℝ) :
    μ.E (fun x => part s Q g x ^ 2) = ∑ i ∈ Q, coef s g i ^ 2 := by
  simp only [sq,part_pair]
  exact sum_congr rfl fun i hi => by simp only [part_coef,hi,ite_true]

lemma bessel (g : X → ℝ) : ∑ i, coef s g i ^ 2 ≤ μ.E (fun x => g x ^ 2) := by
  have h := μ.E_nonneg fun x => sq_nonneg (part s univ g x - g x)
  have he (x : X) : (part s univ g x - g x)^2 =
      part s univ g x ^ 2 + g x ^ 2 - 2 * (part s univ g x * g x) := by ring
  simp only [he, Law.E_sub, Law.E_add, Law.E_mul_left, part_energy, part_pair, ← sq] at h
  linarith

lemma coef_isometry (v : S → ℝ) :
    ∑ i, coef s (fun x => s.v x ⬝ᵥ v) i ^ 2 =
      μ.E (fun x => (s.v x ⬝ᵥ v)^2) := by
  simp only [coef_dot,mul_pow,Real.sq_sqrt (mass_nn s _)]
  refine Eq.trans ?_ (quad_state s.ensemble v)
  change _ = PowersEntropy.quad (second μ s.v) v
  rw [quad_trace, trace_mul_comm, ← axes_second,Frame.trace_op]
  exact sum_congr rfl fun i _ => by rw [quad_projector,dotProduct_comm]; rfl

lemma coef_vec (g : X → Y → ℝ) (y : Y → ℝ) (i : S) :
    coef s (fun x => g x ⬝ᵥ y) i = (fun j => coef s (fun x => g x j) i) ⬝ᵥ y := by
  simp only [coef,dotProduct,Finset.mul_sum,E_finset,← mul_assoc, Law.E_mul_right]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.CrossEntropy
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma log_step {v w p : ℝ} (hv : 0 < v) (hw : 0 < w) (hp : 0 ≤ p) :
    p * log v - p * log w ≤ v * (p / w) - p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hw)
  rw [Real.log_div hv.ne' hw.ne'] at h
  exact (show p * log v - p * log w = p * (log v - log w) by ring).trans_le
    ((mul_le_mul_of_nonneg_left h hp).trans_eq (by ring))

lemma sum_zero_term {f : S → ℝ} (h : ∀ i, 0 ≤ f i) (hz : ∑ i, f i = 0) (i : S) :
    f i = 0 := le_antisymm ((single_le_sum (f := f) (fun j _ => h j)
      (mem_univ i)).trans_eq hz) (h i)

variable [DecidableEq S] [DecidableEq V] (s : Signal μ S) (v : Signal μ V)

lemma spectral_log (w : S → V → ℝ)
    (hn : ∀ i j, 0 ≤ w i j)
    (hz : ∀ i, mass s i = 0 → ∀ j, w i j = 0)
    (hc : ∀ j, ∑ i, w i j = mass v j)
    (hr : ∀ i, ∑ j, w i j / mass v j ≤ 1) :
    ∑ i, (∑ j, w i j) * log (mass s i) ≤ -v.H := by
  have hu (i : S) (j : V) : w i j * log (mass s i) - w i j * log (mass v j) ≤
      mass s i * (w i j / mass v j) - w i j := by
    rcases (mass_nn s i).eq_or_lt with h|h
    · simp [hz i h.symm]
    rcases (mass_nn v j).eq_or_lt with h'|h'
    · have hh := sum_zero_term (f := fun t => w t j) (fun t => hn _ _)
        ((hc j).trans h'.symm) i
      simp [hh]
    exact log_step h h' (hn i j)
  have hl (i : S) :
      (∑ j, w i j) * log (mass s i) - ∑ j, w i j * log (mass v j) ≤
        mass s i - ∑ j, w i j := by
    have hh := sum_le_sum (s := univ) fun j _ => hu i j
    rw [sum_sub_distrib,sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hh
    exact hh.trans (sub_le_sub (mul_le_of_le_one_right (mass_nn s i) (hr i)) le_rfl)
  have h := sum_le_sum (s := univ) fun i _ => hl i
  rw [sum_sub_distrib,sum_sub_distrib,mass_sum,sum_comm (f := w),
    sum_comm (f := fun i j => w i j * log (mass v j))] at h
  simp only [← Finset.sum_mul, hc, mass_sum, sub_self] at h
  rw [Signal.H,State.H,neg_neg]
  exact sub_nonpos.mp h

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Coupling
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def Lift (t : Signal μ V) (s : Signal μ S) (u : Signal μ U)
    (J : Matrix (U × S) V ℝ) : Prop :=
  ∀ x, 0 < μ x → J *ᵥ t.v x = prodVec (u.v x) (s.v x)

def rowBlock (J : Matrix (U × S) V ℝ) (a : U) : Matrix S V ℝ :=
  Matrix.of fun i j => J (a,i) j

omit [Fintype U] [Fintype S] in
lemma rowBlock_apply (J : Matrix (U × S) V ℝ) (a : U) (v : V → ℝ) (i : S) :
    (rowBlock J a *ᵥ v) i = (J *ᵥ v) (a,i) := rfl

lemma rowBlock_norm {J : Matrix (U × S) V ℝ} {b : ℝ} (hj : Op J b) (a : U) :
    Op (rowBlock J a) b := by
  have he : rowBlock J a = (push (Prod.mk a))ᵀ * J := by
    ext i j
    exact (push_tr_apply (Prod.mk a) (J.col j) i).symm
  rw [he]
  exact (Op.push (f := Prod.mk a) (fun _ _ h => (Prod.mk.inj h).2)).transpose.on_left hj

variable [DecidableEq V] [DecidableEq S]
  (t : Signal μ V) (s : Signal μ S) (u : Signal μ U)

def edge (i : V) (j : S) (a : U) : ℝ :=
  coef t (fun x => u.v x a * coord s j x) i

def coupling (i : V) (j : S) : ℝ := ∑ a, edge t s u i j a ^ 2

lemma coupling_nn (i : V) (j : S) : 0 ≤ coupling t s u i j :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma coupling_zero (i : V) (hi : mass t i = 0) (j : S) :
    coupling t s u i j = 0 := by
  simp only [coupling,edge,coef_zero _ _ hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow,sum_const_zero]

lemma edge_ratio (i : V) (j : S) (a : U) :
    edge t s u i j a ^ 2 / mass s j =
      coef s (fun x => wave t i x * u.v x a) j ^ 2 := by
  have he : coef s (fun x => wave t i x * u.v x a) j =
      (√(mass s j))⁻¹ * edge t s u i j a := by
    rw [coef, edge, coef, ← Law.E_mul_left]
    exact μ.E_congr fun x _ => by rw [wave]; ring
  rw [he, mul_pow,inv_pow,Real.sq_sqrt (mass_nn _ _),div_eq_mul_inv,mul_comm]

lemma coupling_rows (i : V) : ∑ j, coupling t s u i j / mass s j ≤ 1 := by
  simp only [coupling, Finset.sum_div, edge_ratio]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun a _ => bessel s (fun x => wave t i x * u.v x a)) ?_
  rw [← E_finset]
  refine le_trans ?_ (wave_energy t i)
  refine le_of_eq (μ.E_congr fun x hx => ?_)
  simp only [mul_pow, ← Finset.mul_sum, ← dot_sq, u.unit x hx, mul_one]

variable {t s u} {J : Matrix (U × S) V ℝ}
omit [DecidableEq V] [DecidableEq S] in
lemma Lift.eval (h : Lift t s u J) (a : U) (v : S → ℝ) (x : X) (hx : 0 < μ x) :
    u.v x a * (s.v x ⬝ᵥ v) = t.v x ⬝ᵥ ((rowBlock J a)ᵀ *ᵥ v) := by
  rw [mv_dot,transpose_transpose]
  simp only [dotProduct, Finset.mul_sum, rowBlock_apply, h x hx, prodVec,mul_assoc]

lemma Lift.edge (h : Lift t s u J) (i : V) (j : S) (a : U) :
    TangentQuantum.edge t s u i j a =
      √(mass t i) * ((rowBlock J a *ᵥ axis t i) ⬝ᵥ axis s j) := by
  rw [TangentQuantum.edge, show (fun x => u.v x a * coord s j x) =
    (fun x => u.v x a * (s.v x ⬝ᵥ axis s j)) from rfl]
  rw [coef_congr t (h.eval a (axis s j)),coef_dot,mv_dot _ (axis t i),transpose_transpose]

lemma Lift.columns (h : Lift t s u J) (j : S) : ∑ i, coupling t s u i j = mass s j := by
  have he (a : U) :
      ∑ i, TangentQuantum.edge t s u i j a ^ 2 =
        μ.E (fun x => (u.v x a * coord s j x) ^ 2) := by
    unfold TangentQuantum.edge coord
    rw [coef_congr t (h.eval a (axis s j)),coef_isometry]
    exact μ.E_congr fun x hx => by rw [h.eval _ _ x hx]
  unfold coupling
  rw [sum_comm]
  simp only [he,← E_finset]
  rw [← coord_sq]
  exact μ.E_congr fun x hx => by
    simp only [mul_pow,← Finset.sum_mul, ← dot_sq, u.unit x hx, one_mul]

lemma Lift.row_mass (h : Lift t s u J) (i : V) :
    ∑ j, coupling t s u i j = mass t i * ((J *ᵥ axis t i) ⬝ᵥ (J *ᵥ axis t i)) := by
  simp only [coupling,h.edge,mul_pow,Real.sq_sqrt (mass_nn t i)]
  rw [sum_comm]
  simp only [← Finset.mul_sum,axis_parseval]
  simp only [dotProduct,Fintype.sum_prod_type,rowBlock_apply]

lemma Lift.total (h : Lift t s u J) : ∑ i, ∑ j, coupling t s u i j = 1 := by
  rw [sum_comm]
  simp only [h.columns,mass_sum]

lemma Lift.charge (h : Lift t s u J) {b : ℝ} (hb : Op J b) (j : S) :
    ∑ i, coupling t s u i j / mass t i ≤ Fintype.card U * b^2 := by
  have he (i : V) (a : U) : TangentQuantum.edge t s u i j a ^ 2 / mass t i ≤
      ((rowBlock J a)ᵀ *ᵥ axis s j ⬝ᵥ axis t i)^2 := by
    rw [h.edge,mul_pow,Real.sq_sqrt (mass_nn t i), dotProduct_comm _ (axis s j),
      mv_dot (rowBlock J a)]
    rcases (mass_nn t i).eq_or_lt with hz|hp
    · simp only [← hz,zero_mul,zero_div]
      exact sq_nonneg _
    · rw [mul_div_cancel_left₀ _ hp.ne']
  simp only [coupling,Finset.sum_div]
  rw [sum_comm]
  refine le_trans (b := ∑ _a : U, b^2) (sum_le_sum fun a _ => ?_) ?_
  · refine (sum_le_sum fun i _ => he i a).trans ?_
    rw [axis_parseval]
    simpa only [axis_unit,mul_one] using (rowBlock_norm hb a).transpose.quad (axis s j)
  · simp only [sum_const,card_univ,nsmul_eq_mul,le_refl]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Conditional
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def constantMark (μ : Law X) : Signal μ Unit :=
  ⟨fun _ _ => 1, fun _ _ => by simp [dotProduct]⟩

variable [DecidableEq U] [DecidableEq S] [DecidableEq V]
  {t : Signal μ V} {s : Signal μ S} {u : Signal μ U} {J : Matrix (U × S) V ℝ}

lemma Lift.entropy (h : Lift t s u J) :
    ∑ i, (∑ j, coupling t s u i j) * log (mass t i) ≤ -(u.prod s).H := by
  let B := push (Prod.mk () : U × S → Unit × U × S)
  have he : Function.Injective (Prod.mk () : U × S → Unit × U × S) :=
    fun _ _ h => (Prod.mk.inj h).2
  have ht : Lift t (u.prod s) (constantMark μ) (B * J) := by
    intro x hx
    rw [← mulVec_mulVec, h x hx]
    ext i
    rcases i with ⟨⟨⟩,i⟩
    simp [B, push, mulVec, dotProduct, prodVec, constantMark, Signal.prod, pairVec]
  have hh := spectral_log t (u.prod s) (coupling t (u.prod s) (constantMark μ))
    (coupling_nn _ _ _) (coupling_zero _ _ _) ht.columns (coupling_rows _ _ _)
  simp only [ht.row_mass,← mulVec_mulVec,B,push_mulVec_dot he] at hh
  simpa only [h.row_mass] using hh

lemma joint_ge (u : Signal μ U) (s : Signal μ S) :
    s.H ≤ (u.prod s).H := by
  have h : Lift (u.prod s) s u 1 := fun _ _ => by rw [one_mulVec]; rfl
  have hh := spectral_log (u.prod s) s (coupling (u.prod s) s u)
    (coupling_nn _ _ _) (coupling_zero _ _ _) h.columns (coupling_rows _ _ _)
  simp only [h.row_mass,one_mulVec,axis_unit,mul_one] at hh
  exact neg_le_neg_iff.mp (show -(u.prod s).H ≤ -s.H from by
    rw [Signal.H,State.H,neg_neg]
    exact hh)

lemma conditional (u : Signal μ U) (p : Signal μ S) (m q : ℕ) (hq : 1 ≤ q) :
    (u.copies q).H / q - 2*m*log (Fintype.card S : ℝ)/q ≤
      (u.prod (p.copies m)).H - (p.copies m).H := by
  have hh := u.S_cond p 1 m q
  have hr := joint_ge (p.copies m) (u.copies q)
  have hs : u.S p q m = ((p.copies m).prod (u.copies q)).H :=
    Signal.H_pull _ _ (Equiv.prodComm _ _) (fun x i => mul_comm _ _)
  have hc : u.S p 1 m = (u.prod (p.copies m)).H := by
    refine Signal.H_pull _ _
      ((Equiv.funUnique (Fin 1) U).prodCongr (Equiv.refl _)) ?_
    intro x i
    change (∏ k : Fin 1, u.v x (i.1 k)) * (p.copies m).v x i.2 =
      u.v x (i.1 default) * (p.copies m).v x i.2
    simp
  have hdim := (p.copies m).H_le
  rw [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow, Real.log_pow] at hdim
  rw [mul_one, hs, hc, Signal.S_right] at hh
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [← sub_div, div_le_iff₀ hp]
  linarith only [hh,hr,hdim,(p.copies m).H_nonneg]

lemma Lift.entropy_defect (h : Lift t s u J) :
    ∑ i, ∑ j, coupling t s u i j *
        (log (Fintype.card U : ℝ) + log (mass t i) - log (mass s j)) ≤
      log (Fintype.card U : ℝ) - ((u.prod s).H - s.H) := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← Finset.sum_mul]
  have he : ∑ i, ∑ j, coupling t s u i j * log (mass s j) = -s.H := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,h.columns,Signal.H,State.H,neg_neg]
    rfl
  rw [he,h.total,one_mul]
  linarith only [h.entropy]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Score
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq S] [DecidableEq V] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} (h : Lift t s u J)

def Lift.joint (h : Lift t s u J) : Law (V × S) where
  mass z := coupling t s u z.1 z.2
  nn _ := coupling_nn _ _ _ _ _
  total := by rw [Fintype.sum_prod_type]; exact h.total

def score (t : Signal μ V) (s : Signal μ S) (U : Type) [Fintype U] (z : V × S) :=
  log (Fintype.card U : ℝ) + log (mass t z.1) - log (mass s z.2)

lemma Lift.active (h : Lift t s u J) (z : V × S) (hz : 0 < h.joint z) :
    0 < mass t z.1 ∧ 0 < mass s z.2 := by
  change 0 < coupling t s u z.1 z.2 at hz
  constructor
  · exact (mass_nn _ _).lt_of_ne fun he => hz.ne' (coupling_zero _ _ _ z.1 he.symm _)
  · rw [← h.columns]
    exact hz.trans_le (single_le_sum (f := fun i => coupling t s u i z.2)
      (fun i _ => coupling_nn _ _ _ i _) (mem_univ _))

lemma Lift.large [DecidableEq U] (h : Lift t s u J) :
    h.joint.E (score t s U) ≤ log (Fintype.card U : ℝ) - ((u.prod s).H - s.H) := by
  rw [Law.E,Fintype.sum_prod_type]
  exact h.entropy_defect

lemma Lift.small (h : Lift t s u J) {b : ℝ} (hb : Op J b)
    (hu : 0 < Fintype.card U) :
    h.joint.E (fun z => exp (-score t s U z)) ≤ b^2 := by
  let d : ℝ := Fintype.card U
  have hp : 0 < d := Nat.cast_pos.mpr hu
  have he (i : V) (j : S) :
      coupling t s u i j * exp (-score t s U (i,j)) =
        coupling t s u i j / mass t i * (mass s j / d) := by
    rcases (coupling_nn t s u i j).eq_or_lt with hz|hz
    · simp [← hz]
    obtain ⟨h₁,h₂⟩ := h.active (i,j) hz
    change 0 < mass t i at h₁
    change 0 < mass s j at h₂
    change _ * exp (-(log d + log (mass t i) - log (mass s j))) = _
    rw [neg_sub,exp_sub,exp_add,exp_log h₁,exp_log h₂,exp_log hp]
    ring
  change ∑ z : V × S, coupling t s u z.1 z.2 * exp (-score t s U z) ≤ _
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [he,← Finset.sum_mul]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.charge hb j)
    (div_nonneg (mass_nn s j) hp.le)).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.sum_div,mass_sum]
  change d * b^2 * (1/d) = _
  field_simp

lemma score_negative {z b : ℝ} (hb : 1 ≤ b) :
    max (-z) 0 ≤ 4 * log b + exp (-z) / b^4 := by
  have hb0 : 0 < b := by linarith
  have hp : 0 ≤ 4*log b := mul_nonneg (by norm_num) (log_nonneg hb)
  apply max_le _ (add_nonneg hp (by positivity))
  have hh := Real.log_le_sub_one_of_pos (show 0 < exp (-z) / b^4 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow] at hh
  push_cast at hh
  linarith

lemma score_tail {K b : ℝ} {p : Law X} {z : X → ℝ} (hk : 1000 ≤ log K)
    (hb : 1 ≤ b) (hbk : b^1000 ≤ K) (hz : p.E (fun x => exp (-z x)) ≤ (b^2)^2) :
    p.E (fun x => max (-z x) 0) ≤ 0.01 * log K := by
  have hb0 : 0 < b := by linarith
  have hp := Real.log_le_log (by positivity) hbk
  rw [Real.log_pow] at hp
  push_cast at hp
  refine (p.E_mono fun x _ => score_negative (z := z x) hb).trans ?_
  rw [Law.E_add, Law.E_const]
  simp only [div_eq_mul_inv, Law.E_mul_right]
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ (b^4)⁻¹ by positivity)
  rw [show (b^2)^2 * (b^4)⁻¹ = 1 from by field_simp] at hh
  linarith

lemma central {L : ℝ} {p : Law X} {z : X → ℝ} (hl : 0 < L)
    (hu : p.E z ≤ 1.34 * L)
    (hn : p.E (fun x => max (-z x) 0) ≤ 0.01 * L) :
    0.06 ≤ p.prob (fun x => -L ≤ z x ∧ z x ≤ 1.46 * L) := by
  let A x := -L ≤ z x ∧ z x ≤ 1.46 * L
  have hh (x : X) (_hx : 0 < p x) :
      1.46 * L ≤ z x + 2.46 * max (-z x) 0 + 1.46 * L * (if A x then 1 else 0) := by
    split
    · linarith [le_max_left (-z x) 0,le_max_right (-z x) 0]
    next h =>
      simp only [A,not_and] at h
      by_cases hf : -L ≤ z x
      · linarith [le_max_right (-z x) 0,lt_of_not_ge (h hf)]
      · linarith [le_max_left (-z x) 0]
  have hb := p.E_mono hh
  have he : p.E (fun x => if A x then 1 else 0) = p.prob A := by
    rw [Law.prob_E]
    exact p.E_congr fun _ _ => by split_ifs <;> rfl
  rw [Law.E_const,Law.E_add,Law.E_add,Law.E_mul_left,Law.E_mul_left,he] at hb
  change 0.06 ≤ p.prob A
  apply le_of_mul_le_mul_left _ hl
  linarith only [hb,hu,hn,hl]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Mesh
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def mesh (L x : ℝ) : ℤ := ⌊x / (L/50)⌋

lemma mesh_low {L : ℝ} (h : 0 < L) (x : ℝ) : (mesh L x : ℝ) * (L/50) ≤ x :=
  (le_div_iff₀ (by positivity : 0 < L/50)).mp (Int.floor_le _)

lemma mesh_high {L : ℝ} (h : 0 < L) (x : ℝ) :
    x < ((mesh L x : ℝ)+1) * (L/50) :=
  (div_lt_iff₀ (by positivity : 0 < L/50)).mp (Int.lt_floor_add_one _)

lemma mesh_cover {L a b : ℝ} (h : 0 < L) (hl : -L ≤ a-b) (hu : a-b ≤ 1.46 * L) :
    ∃ k : Fin 125, mesh L (a+L) = mesh L b + (k : ℤ) := by
  have hh : mesh L b ≤ mesh L (a+L) :=
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) (by positivity : 0 ≤ L/50))
  have ht : mesh L (a+L) - mesh L b < 125 := by
    have hg : (mesh L (a+L) : ℝ) - mesh L b < 125 := by
      apply lt_of_mul_lt_mul_right _ (le_of_lt h)
      linarith only [mesh_low h (a+L),mesh_high h b,hu,h]
    exact_mod_cast hg
  exact ⟨⟨(mesh L (a+L) - mesh L b).toNat,by omega⟩,by simp; omega⟩

lemma mesh_upper {L a : ℝ} {k : Fin 125} {j : ℤ} (h : 0 < L)
    (hc : mesh L (a+L) = j + (k : ℤ)) :
    a ≤ 1.55 * L + (j:ℝ) * (L/50) := by
  have ht := mesh_high h (a+L)
  rw [hc] at ht
  push_cast at ht
  have hk : (k.val : ℝ) < 125 := by exact_mod_cast k.isLt
  nlinarith only [ht,h,mul_lt_mul_of_pos_right hk h]

lemma offset_exists {L : ℝ} (h : 0 < L) (p : Law X) (a b : X → ℝ)
    (hg : 0.06 ≤ p.prob (fun x => -L ≤ a x - b x ∧ a x - b x ≤ 1.46*L)) :
    ∃ k : Fin 125, 0.0001 ≤ p.prob
      (fun x => mesh L (a x+L) = mesh L (b x) + (k : ℤ)) := by
  let P := fun k : Fin 125 => fun x => mesh L (a x+L) = mesh L (b x) + (k : ℤ)
  have ht : p.prob (fun x => -L ≤ a x - b x ∧ a x - b x ≤ 1.46*L) ≤
      ∑ k, p.prob (P k) := by
    simp only [Law.prob_E, ← E_finset]
    refine p.E_mono fun x _ => ?_
    split
    next h' =>
      obtain ⟨k,hk⟩ := mesh_cover h h'.1 h'.2
      refine le_trans (b := @ite ℝ (P k x) (Classical.propDecidable _) 1 0) ?_ ?_
      · simp [P,hk]
      · exact single_le_sum (f := fun i => @ite ℝ (P i x) (Classical.propDecidable _) 1 0)
          (fun i _ => by split <;> norm_num) (mem_univ k)
    · exact sum_nonneg fun _ _ => by split <;> norm_num
  by_contra! hn
  have hh := sum_le_sum (s := univ) (fun k _ => (hn k).le)
  change ∑ k, p.prob (P k) ≤ _ at hh
  rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  linarith only [hh,ht,hg]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Bands
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S]

structure Bands (t : Signal μ V) (s : Signal μ S) (d M : ℝ) where
  I : Type
  [fin : Fintype I]
  left : I → Finset V
  right : I → Finset S
  low : I → ℝ
  pos : ∀ r, 0 < low r
  apartL : Pairwise (fun r q => Disjoint (left r) (left q))
  apartR : Pairwise (fun r q => Disjoint (right r) (right q))
  active : ∀ r, ∀ i ∈ left r, 0 < mass t i
  lower : ∀ r, ∀ j ∈ right r, low r ≤ mass s j
  upper : ∀ r, ∀ i ∈ left r, d * mass t i ≤ M * low r

instance {μ : Law X} {t : Signal μ V} {s : Signal μ S} {d M : ℝ} (obj : Bands t s d M) : Fintype obj.I := obj.fin

variable {t : Signal μ V} {s : Signal μ S} {u : Signal μ U}
  {J : Matrix (U × S) V ℝ} {d M m : ℝ}

def Bands.test (B : Bands t s d M) (u : Signal μ U) : ℝ :=
  ∑ r, ∑ i ∈ B.left r, ∑ j ∈ B.right r, coupling t s u i j

lemma Bands.test_nn (B : Bands t s d M) (u : Signal μ U) : 0 ≤ B.test u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => coupling_nn _ _ _ _ _

lemma bands_sum {I Y : Type} [Fintype I] [Fintype Y] (f : I → Finset Y)
    (hf : Pairwise (fun r q => Disjoint (f r) (f q)))
    {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ r, ∑ i ∈ f r, g i ≤ ∑ i, g i := by
  rw [← sum_biUnion (by exact fun i _ j _ hij => hf hij)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i

lemma Bands.test_le (B : Bands t s d M) (h : Lift t s u J) : B.test u ≤ 1 := by
  refine le_trans ?_ h.total.le
  refine le_trans ?_ (bands_sum B.left B.apartL fun _ =>
    sum_nonneg fun _ _ => coupling_nn _ _ _ _ _)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => coupling_nn _ _ _ _ _)

lemma Bands.captures (B : Bands t s d M) (h : Lift t s u J)
    {P : V × S → Prop} (hP : ∀ i j, 0 < coupling t s u i j → P (i,j) →
      ∃ r, i ∈ B.left r ∧ j ∈ B.right r) :
    h.joint.prob P ≤ B.test u := by
  have he (r : B.I) :
      ∑ i ∈ B.left r, ∑ j ∈ B.right r, coupling t s u i j =
      ∑ i, ∑ j, if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0 := by
    rw [← sum_filter_of_ne (s := univ) (p := fun i => i ∈ B.left r) (by
      intro i hi h
      by_contra ho
      exact h (by simp [ho]))]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun i hi => ?_
    simp [hi]
  simp only [Bands.test,he,Law.prob,Fintype.sum_prod_type,Lift.joint]
  rw [sum_comm (s := univ) (t := univ) (f := fun r i =>
    ∑ j, if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun r j =>
    if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0)]
  refine sum_le_sum fun j _ => ?_
  have hp (r : B.I) : 0 ≤ if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0 :=
    by split <;> first | exact coupling_nn _ _ _ _ _ | exact le_rfl
  split
  next hg =>
    rcases (coupling_nn t s u i j).eq_or_lt with hz|hz
    · exact hz.symm.le.trans (sum_nonneg fun _ _ => hp _)
    obtain ⟨r,hr⟩ := hP i j hz hg
    refine le_trans ?_ (single_le_sum (fun k _ => hp k) (mem_univ r))
    simp [hr.1,hr.2]
  · exact sum_nonneg fun _ _ => hp _

lemma Lift.select (h : Lift t s u J) (hu : 0 < Fintype.card U) {b : ℝ} (hb : 1 ≤ b)
    (hj : Op J (b^2)) (hm : 1000 ≤ log m) (hbm : b^1000 ≤ m)
    (hg : h.joint.E (score t s U) ≤ 1.34 * log m) :
    ∃ B : Bands t s (Fintype.card U) (m^(1.55:ℝ)), 0.0001 ≤ B.test u := by
  let d : ℝ := Fintype.card U
  let L := log m
  have hd : 0 < d := Nat.cast_pos.mpr hu
  have hm0 : 0 < m := by
    have h0 : 0 < b := by linarith
    exact (by positivity : 0 < b^1000).trans_le hbm
  have hl : 0 < L := by unfold L; linarith
  have hgood := central hl hg (score_tail hm hb hbm (h.small hj hu))
  let a i := log d + log (mass t i)
  let f j := log (mass s j)
  obtain ⟨k,hk⟩ := offset_exists hl h.joint (fun z => a z.1) (fun z => f z.2) hgood
  let T := univ.image fun j => mesh L (f j)
  let F (r : T) := univ.filter fun i => 0 < mass t i ∧ mesh L (a i + L) = r.val + (k:ℤ)
  let G (r : T) := univ.filter fun j => 0 < mass s j ∧ mesh L (f j) = r.val
  let w (r : T) := exp ((r.val:ℝ)*(L/50))
  have hF : Pairwise (fun r q => Disjoint (F r) (F q)) := by
    intro r q hr
    apply disjoint_left.mpr
    intro i hi hi'
    exact hr (Subtype.ext (add_right_cancel (((mem_filter.mp hi).2.2).symm.trans
      (mem_filter.mp hi').2.2)))
  have hG : Pairwise (fun r q => Disjoint (G r) (G q)) := by
    intro r q hr
    apply disjoint_left.mpr
    intro j hj hj'
    exact hr (Subtype.ext (((mem_filter.mp hj).2.2).symm.trans (mem_filter.mp hj').2.2))
  have hw (r : T) (j : S) (hj : j ∈ G r) : w r ≤ mass s j := by
    obtain ⟨hp,hc⟩ := (mem_filter.mp hj).2
    unfold w
    rw [← hc, ← Real.le_log_iff_exp_le hp]
    exact mesh_low hl (f j)
  have ht (r : T) (i : V) (hi : i ∈ F r) :
      d * mass t i ≤ m^(1.55:ℝ) * w r := by
    obtain ⟨hp,hc⟩ := (mem_filter.mp hi).2
    have he := mesh_upper hl hc
    apply (Real.log_le_log_iff (by positivity) (by unfold w; positivity)).mp
    unfold w
    rw [Real.log_mul hd.ne' hp.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hm0, Real.log_exp]
    exact he
  let B : Bands t s d (m^(1.55:ℝ)) :=
    ⟨T,F,G,w,fun _ => exp_pos _,hF,hG,fun _ _ hi => (mem_filter.mp hi).2.1,hw,ht⟩
  refine ⟨B,hk.trans (B.captures h ?_)⟩
  intro i j hp he
  have ht' := h.active (i,j) hp
  let r : T := ⟨mesh L (f j),mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  exact ⟨r,mem_filter.mpr ⟨mem_univ _,ht'.1,he⟩,mem_filter.mpr ⟨mem_univ _,ht'.2,rfl⟩⟩

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Mask
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def Bands.keep (i : V) (j : S) : Prop := ∃ r, i ∈ B.left r ∧ j ∈ B.right r

lemma Bands.keep_at {r : B.I} {i : V} (hi : i ∈ B.left r) (j : S) :
    B.keep i j ↔ j ∈ B.right r := by
  refine ⟨?_, fun hj => ⟨r,hi,hj⟩⟩
  rintro ⟨q,hq,hj⟩
  have he : q = r := by
    by_contra hn
    exact disjoint_left.mp (B.apartL hn) hq hi
  rwa [he] at hj

lemma Bands.rpos {r : B.I} {j : S} (hj : j ∈ B.right r) : 0 < mass s j :=
  (B.pos r).trans_le (B.lower r j hj)

lemma Bands.sum_left (g : V → ℝ) (h : ∀ i, (∀ r, i ∉ B.left r) → g i = 0) :
    ∑ i, g i = ∑ r, ∑ i ∈ B.left r, g i := by
  rw [← sum_biUnion (by exact fun i _ j _ hij => B.apartL hij)]
  symm
  exact sum_subset (subset_univ _) fun i _ hi =>
    h i fun r hr => hi (mem_biUnion.mpr ⟨r,mem_univ _,hr⟩)

lemma Bands.sum_keep (g : V → S → ℝ) :
    ∑ i, ∑ j, (if B.keep i j then g i j else 0) =
      ∑ r, ∑ i ∈ B.left r, ∑ j ∈ B.right r, g i j := by
  rw [B.sum_left]
  · refine sum_congr rfl fun r _ => sum_congr rfl fun i hi => ?_
    simp [B.keep_at hi]
  · intro i hi
    have hz : ∀ j, ¬B.keep i j := fun _ h => by obtain ⟨r,hr,_⟩ := h; exact hi r hr
    simp [hz]

def Bands.mask (A : Matrix V (U × S) ℝ) : Matrix V (U × S) ℝ :=
  Matrix.of fun i j => if B.keep i j.2 then A i j else 0

omit [Fintype U] in
lemma Bands.mask_entry (A : Matrix V (U × S) ℝ) (i : V) (j : U × S) :
    B.mask A i j = if B.keep i j.2 then A i j else 0 := rfl

lemma Bands.masked (A W : Matrix V (U × S) ℝ) (c : V → ℝ) (q : S → ℝ)
    (l : B.I → ℝ) {R : ℝ} (hr : 0 ≤ R) (ha : Op A b)
    (hw : ∀ i a j, W i (a,j) =
      if B.keep i j then c i * q j * A i (a,j) else 0)
    (hl : ∀ r, ∀ i ∈ B.left r, |c i| ≤ l r)
    (hq : ∀ r, ∀ j ∈ B.right r, |l r * q j| ≤ R) :
    Op W (R*b) := by
  refine ⟨mul_nonneg hr ha.nn,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (mul_nonneg hr ha.nn) (vnorm_nn v)),mul_pow,
    vnorm_sq,dot_sq,dot_sq,Fintype.sum_prod_type]
  let w := fun r : B.I => fun z : U × S =>
    if z.2 ∈ B.right r then q z.2 * v z else 0
  have h₁ (r : B.I) (i : V) (hi : i ∈ B.left r) :
      (W *ᵥ v) i = c i * (A *ᵥ w r) i := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,hw,B.keep_at hi,w,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring
  have h₂ (r : B.I) :
      l r ^2 * (w r ⬝ᵥ w r) ≤ R^2 * ∑ j ∈ B.right r, ∑ a, v (a,j)^2 := by
    rw [dot_sq,Fintype.sum_prod_type,sum_comm]
    rw [← sum_subset (f := fun j => ∑ a, w r (a,j) ^ 2)
      (subset_univ (B.right r)) (by intro j _ hj; simp [w,hj])]
    simp only [Finset.mul_sum]
    refine sum_le_sum fun j hj => sum_le_sum fun a _ => ?_
    simp only [w,hj,ite_true,← mul_pow,← mul_assoc]
    rw [mul_pow,mul_pow R]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq.mpr ((hq r j hj).trans
      (le_abs_self _)))) (sq_nonneg _)
  have h₃ (r : B.I) : ∑ i ∈ B.left r, (W *ᵥ v) i ^ 2 ≤
      (R*b)^2 * ∑ j ∈ B.right r, ∑ a, v (a,j)^2 := by
    have hx := ha.quad (w r)
    rw [dot_sq] at hx
    calc
      _ ≤ ∑ i ∈ B.left r, l r^2 * (A *ᵥ w r) i ^2 := sum_le_sum fun i hi => by
        rw [h₁ r i hi,mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
          ((hl r i hi).trans (le_abs_self _))) (sq_nonneg _)
      _ ≤ ∑ i, l r^2 * (A *ᵥ w r) i ^2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun _ _ _ => by positivity
      _ ≤ l r^2 * (b^2 * (w r ⬝ᵥ w r)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm, mul_pow R b, mul_comm (R^2),mul_assoc]
        exact mul_le_mul_of_nonneg_left (h₂ r) (sq_nonneg _)
  rw [B.sum_left]
  · refine (sum_le_sum fun r _ => h₃ r).trans ?_
    rw [← Finset.mul_sum,sum_comm (f := fun a j => v (a,j)^2)]
    exact mul_le_mul_of_nonneg_left
      (bands_sum B.right B.apartR (fun j => sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  · intro i hi
    have hz : ∀ j, ¬B.keep i j := fun _ h => by obtain ⟨r,hr,_⟩ := h; exact hi r hr
    simp [mulVec,dotProduct,hw,hz]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Bridge
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def coordinates (t : Signal μ V) (s : Signal μ S) (J : Matrix (U × S) V ℝ) :
    Matrix V (U × S) ℝ := Matrix.of fun i z =>
  (rowBlock J z.1 *ᵥ axis t i) ⬝ᵥ axis s z.2

def Bands.bridge (u : Signal μ U) : Matrix V (U × S) ℝ :=
  B.mask (Matrix.of fun i z => (√(mass s z.2))⁻¹ * edge t s u i z.2 z.1)

def Bands.flux (J : Matrix (U × S) V ℝ) : Matrix V (U × S) ℝ :=
  B.mask (Matrix.of fun i z => mass t i * (mass s z.2)⁻¹ * coordinates t s J i z)

lemma axes_op (s : Signal μ S) : Op (axes s).U 1 := by
  apply Op.of_small
  intro v
  rw [← quad_gram,Frame.left,quad_one]

lemma coordinates_op (t : Signal μ V) (s : Signal μ S)
    (h : Op J b) : Op (coordinates t s J) b := by
  have he : coordinates t s J =
      ((axes t).Uᵀ * Jᵀ * ((1 : Mat U) ⊗ₖ (axes s).U)) := by
    ext i z
    change (rowBlock J z.1 *ᵥ axis t i) ⬝ᵥ axis s z.2 = _
    simp [mulVec,dotProduct,rowBlock,axis,Matrix.mul_apply,Matrix.one_apply,ite_mul,
      Matrix.col,mul_comm,Fintype.sum_prod_type]
  rw [he]
  exact ((axes_op t).transpose.on_left h.transpose).on_right
    (by simpa only [one_mul] using (Op.one U).kron (axes_op s))

lemma Bands.bridge_entry (u : Signal μ U) (i : V) (a : U) (j : S) :
    B.bridge u i (a,j) = if B.keep i j then
      (√(mass s j))⁻¹ * edge t s u i j a else 0 := rfl

lemma Bands.transition (u : Signal μ U) (i : V) (a : U) (j : S) :
    B.bridge u i (a,j) = if B.keep i j then
      μ.E (fun x => wave t i x * u.v x a * wave s j x) else 0 := by
  rw [B.bridge_entry,edge,coef,← Law.E_mul_left]
  congr 1
  exact μ.E_congr fun _ _ => by unfold wave; ring

lemma Bands.bridge_formula (h : Lift t s u J) (i : V) (a : U) (j : S) :
    B.bridge u i (a,j) = if B.keep i j then
      √(mass t i) * (√(mass s j))⁻¹ * coordinates t s J i (a,j) else 0 := by
  rw [B.bridge_entry,h.edge]
  simp only [coordinates, Matrix.of_apply]
  split <;> ring

lemma Bands.mass_le (hd : 0 < d) {r : B.I} {i : V} (hi : i ∈ B.left r) :
    mass t i ≤ (M/d) * B.low r := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact B.upper r i hi

lemma Bands.bridge_op (hd : 0 < d) (hm : 0 < M) (h : Lift t s u J) (hj : Op J b) :
    Op (B.bridge u) (√(M/d)*b) := by
  refine B.masked (coordinates t s J) _ (fun i => √(mass t i))
    (fun j => (√(mass s j))⁻¹) (fun r => √((M/d)*B.low r)) (by positivity)
    (coordinates_op _ _ hj) (B.bridge_formula h) ?_ ?_
  · intro r i hi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (B.mass_le hd hi)
  · intro r j hj'
    have hp := B.rpos hj'
    rw [abs_of_nonneg (by positivity),← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (B.lower r j hj') (by positivity))

lemma Bands.flux_op (hd : 0 < d) (hm : 0 < M) (hj : Op J b) :
    Op (B.flux J) ((M/d)*b) := by
  refine B.masked (coordinates t s J) _ (mass t)
    (fun j => (mass s j)⁻¹) (fun r => M/d * B.low r) (by positivity)
    (coordinates_op _ _ hj) (fun _ _ _ => rfl) ?_ ?_
  · intro r i hi
    rw [abs_of_nonneg (mass_nn t i)]
    exact B.mass_le hd hi
  · intro r j hj'
    have hp := B.rpos hj'
    have hw := B.pos r
    rw [abs_of_nonneg (by positivity),← div_eq_mul_inv,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (B.lower r j hj') (by positivity)

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Kernel
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def Bands.kernel (u : Signal μ U) (a : U) (x y : X) : ℝ :=
  ∑ i, ∑ j, B.bridge u i (a,j) * wave t i y * wave s j x

def Bands.operator (u : Signal μ U) : Matrix (X × U) X ℝ :=
  Matrix.of fun z y => (1000 * √d) * μ y * B.kernel u z.2 z.1 y * (s.v z.1 ⬝ᵥ s.v y)

lemma Bands.support (u : Signal μ U) (x : X) (a : U) (y : X) (hy : μ y = 0) :
    B.operator u (x,a) y = 0 := by simp [operator,hy]

omit [Fintype Y] in
lemma Bands.action (u : Signal μ U) (g : X → Y → ℝ) (x : X) (a : U) (v : Y) :
    TangentQuantum.action (B.operator u) g x (a,v) = (1000 * √d) *
      μ.E (fun y => B.kernel u a x y * ((s.v x ⬝ᵥ s.v y) * g y v)) := by
  simp only [TangentQuantum.action,Bands.operator,Matrix.of_apply,Law.E,Finset.mul_sum,mul_assoc]

omit [Fintype Y] in
lemma Bands.action_sum (u : Signal μ U) (g : X → Y → ℝ) (x : X) (a : U) (v : Y) :
    TangentQuantum.action (B.operator u) g x (a,v) = (1000 * √d) *
      ∑ j, s.v x j * μ.E (fun y => B.kernel u a x y * (s.v y j * g y v)) := by
  rw [B.action]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, E_finset, ← Law.E_mul_left]
  exact sum_congr rfl fun _ _ => μ.E_congr fun _ _ => by ring

lemma Bands.kernel_coef (u : Signal μ U) (f : X → ℝ) (a : U) (x : X) :
    μ.E (fun y => B.kernel u a x y * f y) =
      ∑ j, wave s j x * ((B.bridge u)ᵀ *ᵥ coef t f) (a,j) := by
  simp only [kernel,coef,mulVec,dotProduct,transpose_apply,Finset.sum_mul,Finset.mul_sum,
    E_finset,← Law.E_mul_left]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => μ.E_congr fun _ _ => by ring

lemma Bands.kernel_pair (u : Signal μ U) (f g : X → ℝ) (a : U) :
    μ.E (fun x => f x * μ.E (fun y => B.kernel u a x y * g y)) =
      ∑ i, ∑ j, B.bridge u i (a,j) * coef s f j * coef t g i := by
  simp only [kernel_coef, mulVec,dotProduct,transpose_apply,Finset.mul_sum,E_finset]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show coef s f j = μ.E (fun x => wave s j x * f x) from rfl,
    ← Law.E_mul_left, ← Law.E_mul_right]
  exact μ.E_congr fun _ _ => by ring

lemma Bands.pair (u : Signal μ U) (f g : X → ℝ) (a : U) :
    μ.E (fun x => f x * μ.E (fun y => B.kernel u a x y * g y)) =
      ∑ r, μ.E fun z => u.v z a * part s (B.right r) f z * part t (B.left r) g z := by
  rw [B.kernel_pair]
  simp only [transition,ite_mul,zero_mul]
  rw [B.sum_keep]
  refine sum_congr rfl fun r _ => ?_
  simp only [part,Finset.mul_sum,Finset.sum_mul,E_finset]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [← Law.E_mul_right,← Law.E_mul_right]
    exact μ.E_congr fun _ _ => by ring

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Raw
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

lemma synthesis_inner (s : Signal μ S) (f : S → ℝ) (g : X → ℝ) :
    μ.E (fun x => (∑ j, wave s j x * f j) * g x) = ∑ i, f i * coef s g i := by
  simp only [coef, Finset.sum_mul, E_finset, ← Law.E_mul_left]
  exact sum_congr rfl fun _ _ => μ.E_congr fun _ _ => by ring

lemma synthesis_energy (s : Signal μ S) (f : S → ℝ) :
    μ.E (fun x => (∑ j, wave s j x * f j)^2) ≤ ∑ i, f i ^ 2 := by
  simp only [sq,synthesis_inner]
  refine sum_le_sum fun i _ => ?_
  have hh : coef s (fun x => ∑ j, wave s j x * f j) i =
      if 0 < mass s i then f i else 0 := by
    rw [coef]
    simp only [Finset.mul_sum,E_finset, ← mul_assoc,Law.E_mul_right,wave_orth]
    by_cases h : 0 < mass s i <;> simp [h,ite_mul]
  rw [hh]
  split
  · exact le_rfl
  · rw [mul_zero]
    exact mul_self_nonneg _

lemma Bands.line (u : Signal μ U) {R : ℝ} (h : Op (B.bridge u) R) (g : X → ℝ) :
    μ.E (fun x => ∑ a, (μ.E (fun y => B.kernel u a x y * g y))^2) ≤
      R^2 * μ.E (fun x => g x ^2) := by
  have h₁ := h.transpose.quad (coef t g)
  rw [dot_sq, Fintype.sum_prod_type, dot_sq] at h₁
  simp only [kernel_coef, E_finset]
  refine (sum_le_sum fun a _ => synthesis_energy s
    (fun j => ((B.bridge u)ᵀ *ᵥ coef t g) (a,j))).trans ?_
  exact h₁.trans (mul_le_mul_of_nonneg_left (bessel t g) (sq_nonneg _))

omit [Fintype Y] in
lemma Bands.one_field (u : Signal μ U) {R : ℝ} (h : Op (B.bridge u) R)
    (g : X → Y → ℝ) (v : Y) :
    μ.E (fun x => ∑ a, (TangentQuantum.action (B.operator u) g x (a,v))^2) ≤
      (1000 * √d)^2 * (R^2 * μ.E (fun x => g x v ^2)) := by
  let f (j : S) (x : X) := s.v x j * g x v
  let H (x : X) (a : U) (j : S) := μ.E fun y => B.kernel u a x y * f j y
  have h₁ (x : X) (hx : 0 < μ x) (a : U) :
      TangentQuantum.action (B.operator u) g x (a,v) ^ 2 ≤
      (1000 * √d)^2 * ∑ j, H x a j ^2 := by
    rw [B.action_sum, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    change (s.v x ⬝ᵥ H x a)^2 ≤ _
    simpa only [s.unit x hx, one_mul, dot_sq] using dot_cs (s.v x) (H x a)
  refine (μ.E_mono fun x hx => sum_le_sum fun a _ => h₁ x hx a).trans ?_
  simp only [← Finset.mul_sum, Law.E_mul_left, E_finset]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sum_comm]
  have h₂ := sum_le_sum (s := univ) fun j _ => B.line u h (f j)
  rw [← Finset.mul_sum, ← E_finset, ← E_finset] at h₂
  refine le_trans ?_ (h₂.trans_eq ?_)
  · simp only [H,E_finset,le_refl]
  · congr 1
    exact μ.E_congr fun x hx => by
      simp only [f, mul_pow, ← Finset.sum_mul,← dot_sq,s.unit x hx,one_mul]

lemma Bands.raw_bound (hd : 0 < d) (hm : 0 < M) (h : Lift t s u J) (hj : Op J (b^2))
    (g : X → Y → ℝ) :
    rms μ (TangentQuantum.action (B.operator u) g) ≤
      1000 * b^2 * √M * rms μ g := by
  have hp := rms_nn μ g
  apply le_of_sq_le_sq _ (by positivity)
  rw [rms_dot, mul_pow _ (rms μ g),rms_dot]
  have h₁ := sum_le_sum (s := univ) fun v _ => B.one_field u (B.bridge_op hd hm h hj) g v
  simp only [← Finset.mul_sum,← E_finset] at h₁
  refine le_trans ?_ (h₁.trans_eq ?_)
  · exact le_of_eq (μ.E_congr fun x _ => by rw [dot_sq,Fintype.sum_prod_type,sum_comm])
  · simp only [← dot_sq]
    rw [mul_pow (1000:ℝ),Real.sq_sqrt hd.le,mul_pow (√(M/d)),Real.sq_sqrt (by positivity),
      mul_pow _ (√M),Real.sq_sqrt hm.le]
    field_simp

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Energy
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def Bands.emit (u : Signal μ U) (x : X) (a : U) (v : V) : ℝ :=
  μ.E (fun y => B.kernel u a x y * t.v y v)

lemma Bands.emit_dot (u : Signal μ U) (x : X) (a : U) (p : V → ℝ) :
    B.emit u x a ⬝ᵥ p = μ.E (fun y => B.kernel u a x y * (t.v y ⬝ᵥ p)) := by
  simp only [dotProduct,emit,← Law.E_mul_right,Finset.mul_sum,E_finset,mul_assoc]

lemma Bands.emit_axis (u : Signal μ U) (x : X) (a : U) (i : V) :
    B.emit u x a ⬝ᵥ axis t i =
      ∑ j, wave s j x * (B.bridge u i (a,j) * √(mass t i)) := by
  rw [B.emit_dot,B.kernel_coef]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec_apply,dotProduct]
  simp [coef_dot,axis_orth,mul_ite]

lemma Bands.bridge_energy (u : Signal μ U) (hd : 0 < d) (hm : 0 < M)
    (a : U) (i : V) (j : S) :
    (B.bridge u i (a,j) * √(mass t i))^2 ≤ M/d * edge t s u i j a ^ 2 := by
  rw [B.bridge_entry]
  split
  next h =>
    obtain ⟨r,hr,hj⟩ := h
    have hp := B.rpos hj
    have ht := (B.mass_le hd hr).trans
      (mul_le_mul_of_nonneg_left (B.lower r j hj) (by positivity))
    rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt (mass_nn t i),Real.sq_sqrt hp.le,
      mul_comm _ (mass t i), ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr ht) (sq_nonneg _)
  · rw [zero_mul]
    exact (by norm_num : (0:ℝ)^2 = 0).le.trans (by positivity)

lemma Bands.emit_energy (hd : 0 < d) (hm : 0 < M) (h : Lift t s u J) :
    μ.E (fun x => ∑ a, vnorm (B.emit u x a) ^ 2) ≤ M/d := by
  have he (a : U) (i : V) :
      μ.E (fun x => (B.emit u x a ⬝ᵥ axis t i)^2) ≤
        M/d * ∑ j, edge t s u i j a ^ 2 := by
    simp only [emit_axis]
    rw [Finset.mul_sum]
    exact (synthesis_energy s _).trans (sum_le_sum fun j _ => B.bridge_energy u hd hm a i j)
  simp only [vnorm_sq, ← axis_parseval t, E_finset]
  refine (sum_le_sum fun a _ => sum_le_sum fun i _ => he a i).trans_eq ?_
  simp only [← Finset.mul_sum]
  rw [sum_comm]
  have ht : ∑ i, ∑ a, ∑ j, edge t s u i j a ^ 2 = 1 := by
    refine Eq.trans ?_ h.total
    exact sum_congr rfl fun _ _ => sum_comm
  rw [ht,mul_one]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Realize
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def untwist (A : Matrix V (U × S) ℝ) : Matrix (U × V) S ℝ :=
  Matrix.of fun i j => A i.2 (i.1,j)

omit [DecidableEq S] [DecidableEq V] [Fintype V] in
lemma untwist_apply (A : Matrix V (U × S) ℝ) (v : S → ℝ) (a : U) (i : V) :
    (untwist A *ᵥ v) (a,i) = (A *ᵥ (push (Prod.mk a) *ᵥ v)) i := by
  rw [mulVec_mulVec]
  simp only [untwist,mulVec,dotProduct,Matrix.of_apply,mul_push_apply]

omit [DecidableEq S] [DecidableEq V] in
lemma op_by_tilt {A : Matrix (U × V) S ℝ} (h : Op (√(Fintype.card U : ℝ) • tilt A) b) :
    Op A b := by
  refine ⟨h.nn,fun v => (vnorm_iff (mul_nonneg h.nn (vnorm_nn v))).mpr ?_⟩
  rw [mul_pow,vnorm_sq,dot_sq,Fintype.sum_prod_type]
  have hp (a : U) : Fintype.card U * ∑ i, (A *ᵥ v) (a,i) ^2 ≤ b^2 * (v ⬝ᵥ v) := by
    have hm := h.quad (push (Prod.mk a) *ᵥ v)
    rw [push_mulVec_dot (fun _ _ h => (Prod.mk.inj h).2), smul_mulVec, ← vnorm_sq,
      vnorm_scale, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _),vnorm_sq,dot_sq] at hm
    simpa only [← untwist_apply, show untwist (tilt A) = A from rfl] using hm
  cases isEmpty_or_nonempty U
  · simp only [Fintype.sum_empty]
    exact mul_nonneg (sq_nonneg _) (dot_nn _)
  have hh := sum_le_sum (s := univ) fun a _ => hp a
  rw [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

omit [DecidableEq S] [DecidableEq V] in
lemma frame_action [DecidableEq U] (M : Mat S) (a : U) (v : S → ℝ) :
    ((1 : Mat U) ⊗ₖ M) *ᵥ (push (Prod.mk a) *ᵥ v) = push (Prod.mk a) *ᵥ (M *ᵥ v) := by
  rw [mulVec_mulVec,mulVec_mulVec]
  congr 1
  ext i j
  rcases i with ⟨b,i⟩
  rw [mul_push_apply]
  by_cases h : a = b <;> simp [Matrix.mul_apply,push,ite_mul,h,eq_comm]

def Bands.physical [DecidableEq U] (J : Matrix (U × S) V ℝ) : Matrix (U × V) S ℝ :=
  untwist ((axes t).U * B.flux J * ((1 : Mat U) ⊗ₖ (axes s).Uᵀ))

lemma Bands.physical_bound [DecidableEq U] (hd : 0 < d) (hm : 0 < M)
    (h : Op J b) : Op (tilt (B.physical J)) (M/d*b) :=
  ((axes_op _).on_left (B.flux_op hd hm h)).on_right
    (by simpa only [one_mul] using (Op.one U).kron (axes_op s).transpose)

lemma Bands.emit_row (h : Lift t s u J) (a : U) (x : X) (i : V) :
    B.emit u x a ⬝ᵥ axis t i =
      ∑ j, B.flux J i (a,j) * coord s j x := by
  rw [B.emit_axis]
  refine sum_congr rfl fun j _ => ?_
  rw [B.bridge_formula h, flux,mask_entry,Matrix.of_apply,wave]
  split
  · have ht := Real.mul_self_sqrt (mass_nn t i)
    have hs := Real.mul_self_sqrt (mass_nn s j)
    have hh : (√(mass s j))⁻¹ * (√(mass s j))⁻¹ = (mass s j)⁻¹ := by
      rw [← mul_inv,hs]
    calc
      _ = (√(mass s j))⁻¹ * (√(mass s j))⁻¹ *
          (√(mass t i) * √(mass t i)) * coordinates t s J i (a,j) * coord s j x := by ring
      _ = _ := by rw [ht,hh]; ring
  · ring

lemma Bands.physical_apply [DecidableEq U] (h : Lift t s u J) (a : U) (x : X) (i : V) :
    (B.physical J *ᵥ s.v x) (a,i) = B.emit u x a i := by
  rw [physical,untwist_apply, ← mulVec_mulVec,frame_action,← mulVec_mulVec]
  have he : ((B.flux J) *ᵥ (push (Prod.mk a) *ᵥ ((axes s).Uᵀ *ᵥ s.v x))) =
      (axes t).Uᵀ *ᵥ B.emit u x a := by
    ext r
    rw [mulVec_mulVec]
    change _ = axis t r ⬝ᵥ B.emit u x a
    rw [dotProduct_comm, B.emit_row h]
    rw [mulVec_apply,dotProduct]
    exact sum_congr rfl fun j _ => by
      rw [Matrix.row, mul_push_apply]
      change _ * (axis s j ⬝ᵥ s.v x) = _
      rw [dotProduct_comm,coord]
  rw [he, mulVec_mulVec,Frame.right,one_mulVec]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.CoherentAction
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def Tracks (t : Signal μ V) (s : Signal μ S) (f : X → Y → ℝ) (L : ℝ) :=
  Named μ t.v (fun x => prodVec (f x) (s.v x)) L

omit [Fintype Y] in
lemma Bands.decoded (u : Signal μ U) (A : Matrix (Y × S) V ℝ) (f : X → Y → ℝ)
    (ha : ∀ x, 0 < μ x → prodVec (f x) (s.v x) = A *ᵥ t.v x)
    (x : X) (a : U) (y : Y) (j : S) :
    (A *ᵥ B.emit u x a) (y,j) =
      μ.E (fun z => B.kernel u a x z * (s.v z j * f z y)) := by
  simp only [mulVec_apply, dotProduct, Bands.emit, ← Law.E_mul_left, ← E_finset]
  refine μ.E_congr fun z hz => ?_
  have he : s.v z j * f z y = (A *ᵥ t.v z) (y,j) := by
    rw [← ha z hz]
    exact mul_comm _ _
  rw [he,mulVec_apply,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def Bands.circuit [DecidableEq U] (J : Matrix (U × S) V ℝ)
    (A : Matrix (Y × S) V ℝ) : Matrix (U × Y × S) S ℝ :=
  (1000 * √d) • after A (B.physical J)

omit [Fintype Y] in
lemma Bands.circuit_eq [DecidableEq U] (h : Lift t s u J)
    (A : Matrix (Y × S) V ℝ) (f : X → Y → ℝ)
    (ha : ∀ x, 0 < μ x → prodVec (f x) (s.v x) = A *ᵥ t.v x) :
    TangentQuantum.action (B.operator u) f =
      observe (B.circuit J A) s s.v := by
  rw [circuit,observe_scale]
  ext x i
  rcases i with ⟨a,y⟩
  rw [B.action_sum]
  simp only [Pi.smul_apply, smul_eq_mul, observe, coherent, contract, regroup_act,
    after_apply, B.physical_apply h, ← B.decoded u A f ha]
  rfl

def circuitCost (M b : ℝ) : ℝ := 1000 * M * b^4

lemma Bands.circuit_control [DecidableEq U] (hcard : d = Fintype.card U)
    (hd : 0 < d) (hm : 0 < M) (hj : Op J (b^2))
    {A : Matrix (Y × S) V ℝ} (ha : Op A (b^2)) :
    Op (√(Fintype.card U : ℝ) • tilt (B.circuit J A)) (circuitCost M b) := by
  have ht := (B.physical_bound hd hm hj).scale (Real.sqrt_nonneg (Fintype.card U : ℝ))
  have hw := (after_bound ha ht).scale (by positivity : 0 ≤ 1000 * √d)
  rw [circuit, tilt_scale, smul_comm]
  rw [← hcard, show 1000 * √d * (b^2 * (√d * (M/d*b^2))) = circuitCost M b by
    unfold circuitCost
    rw [show 1000 * √d * (b^2 * (√d * (M/d*b^2))) =
      1000 * (√d * √d) * b^4 * M / d by ring, Real.mul_self_sqrt hd.le]
    field_simp] at hw
  rw [← hcard]
  exact hw

lemma Bands.realized (h : Lift t s u J) (hcard : d = Fintype.card U)
    (hd : 0 < d) (hm : 0 < M) (hj : Op J (b^2))
    {f : X → Y → ℝ} (hf : Tracks t s f (b^2)) :
    ∃ A : Matrix (U × Y × S) S ℝ, TangentQuantum.action (B.operator u) f =
      observe A s s.v ∧ Op A (circuitCost M b) ∧
        Op (√(Fintype.card U : ℝ) • tilt A) (circuitCost M b) := by
  obtain ⟨A,ha,he⟩ := hf
  have ht := B.circuit_control hcard hd hm hj ha
  exact ⟨_, B.circuit_eq h A f he, op_by_tilt ht,ht⟩

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Budget
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def level (n : ℕ) := 512 * (n+1)

lemma level_large (n : ℕ) : 256 ≤ level n := by unfold level; omega

def testSize (K D e m T δ : ℝ) := exp (size K D e m T δ ^ 220)

def gain (C D e : ℝ) := 2 * multiplier C (2*D) e

def exceptional (K e : ℝ) := exp (-(K^(e/2)))

def tolerance (m b δ : ℝ) := δ/(2*circuitCost (m^(1.55:ℝ)) b)

namespace Setting
variable {K D e b T δ : ℝ} {m : ℕ} (p : Setting K D e m T δ)
include p

lemma internal : Setting K D e m 1 δ := {p with norm := le_rfl}

lemma internal_le : size K D e m 1 δ ≤ (size K D e m T δ) := by
  rw [p.internal.amount,p.amount,Real.log_one]
  linarith only [p.lT]

lemma rad_internal : testSize K D e m 1 δ ≤ (testSize K D e m T δ) := by
  unfold testSize
  exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (zero_le_one.trans p.internal.one) p.internal_le _)

lemma rad_rank {L : ℕ} (hL : 220 ≤ L) : testSize K D e m 1 δ ≤ rankCost K D e m δ L :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ p.internal.one hL)

lemma rad_four : 4 ≤ (testSize K D e m T δ) := by
  have h := p.four.trans (le_self_pow₀ p.one (by decide : (220:ℕ) ≠ 0))
  exact (by linarith : 4 ≤ (size K D e m T δ)^220 + 1).trans (Real.add_one_le_exp _)

lemma rad_norm : T ≤ (testSize K D e m T δ) := by
  rw [testSize, ← Real.log_le_iff_le_exp p.tp]
  exact (p.TBound.inc (by decide : 1 ≤ 220)).le

lemma rad_bound : PowerLimit (size K D e m T δ) 220 (log (testSize K D e m T δ)) := by
  rw [testSize,Real.log_exp]
  exact ⟨p.two,pow_nonneg (zero_le_one.trans p.one) _,le_rfl⟩

lemma c₁ (hb : 1 ≤ b) : 1 ≤ circuitCost ((m:ℝ)^(1.55:ℝ)) b :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow p.m1 (by norm_num))) (one_le_pow₀ hb)

lemma tol_pos (hb : 1 ≤ b) : 0 < tolerance m b δ :=
  div_pos p.pos (mul_pos (by norm_num) (zero_lt_one.trans_le (p.c₁ hb)))

lemma tol_le (hb : 1 ≤ b) : tolerance m b δ ≤ 1 :=
  div_le_one_of_le₀ (p.acc.trans (by linarith only [p.c₁ hb]))
    (by linarith only [p.c₁ hb])

lemma tol_eq (hb : 1 ≤ b) : circuitCost ((m:ℝ)^(1.55:ℝ)) b * tolerance m b δ = δ/2 := by
  have hh := (zero_lt_one.trans_le (p.c₁ hb)).ne'
  unfold tolerance
  field_simp

lemma logbBound (hb : 1 ≤ b) (hbm : b ≤ m) : PowerLimit (size K D e m T δ) 1 (log b) :=
  p.mBound.mono (Real.log_nonneg hb) (Real.log_le_log (zero_lt_one.trans_le hb) hbm)

lemma logNum {x : ℝ} (hx : 1 ≤ x) (hy : x ≤ 10^6) : PowerLimit (size K D e m T δ) 10 (log x) :=
  (p.num (zero_le_one.trans hx) hy).mono (Real.log_nonneg hx)
    (le_trans (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)) (by linarith))

lemma tol_bound (hb : 1 ≤ b) (hbm : b ≤ m) : -log (tolerance m b δ) ≤ (size K D e m T δ)^40 := by
  have hp := zero_lt_one.trans_le hb
  have hm := p.mp
  have he : -log (tolerance m b δ) = (-log δ) +
      (log 2 + ((log 1000 + (1.55:ℝ)*log m) + 4*log b)) := by
    rw [tolerance,circuitCost,Real.log_div p.pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_rpow hm,Real.log_pow]
    push_cast
    ring
  rw [he]
  have ha := p.logNum (by norm_num : (1:ℝ) ≤ 1000) (by norm_num)
  have hc := p.num (by norm_num : (0:ℝ) ≤ 1.55) (by norm_num)
  have hd := p.num (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  exact ((p.δBound.add (p.log2Bound.add ((ha.add (hc.mul p.mBound)).add
    (hd.mul (p.logbBound hb hbm))))).inc (by decide)).le

end Setting

structure Budget (K D e σ b T δ : ℝ) (m n : ℕ) : Prop extends Setting K D e m T δ where
  sig : 0 < σ
  oneB : 1 ≤ b
  nameSize : b^1000 ≤ (m : ℝ)
  copiesLarge : 1000 ≤ log m
  threshold : (size K D e m T δ + 1/σ) ^ level n ≤ log K

end LogRank.TangentQuantum
end
