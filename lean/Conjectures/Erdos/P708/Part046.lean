import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P708.Part045

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- RampLogTail.lean
section
namespace Erdos708.ElementaryRamp
open Finset
theorem trap_step {r a d : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (ha : 0 ≤ a)
    (hd0 : r/(1+r) ≤ d) (hd1 : r-r^2/2 ≤ d)
    (hd2 : d ≤ r-r^2/2+r^3/3) (hd3 : d ≤ r) :
    |(a*r+(a+d)*r/(1+r))/2 - ((a+d)^2-a^2)/2| ≤ (a+1)*r^3/2 := by
  have hp : 0 < 1+r := by linarith
  have hde : 0 ≤ d := (div_nonneg hr hp.le).trans hd0
  let coeff := (r+r/(1+r))/2-d
  have hcoeff_eq : (r+r/(1+r))/2 = r-r^2/2+r^3/(2*(1+r)) := by
    field_simp [hp.ne']
    ring
  have hcoeff_lo : 0 ≤ coeff := by
    dsimp [coeff]
    rw [hcoeff_eq]
    have h : r^3/3 ≤ r^3/(2*(1+r)) :=
      div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) (by linarith)
    linarith only [hd2,h]
  have hcoeff_hi : coeff ≤ r^3/2 := by
    dsimp [coeff]
    rw [hcoeff_eq]
    have h : r^3/(2*(1+r)) ≤ r^3/2 :=
      div_le_div_of_nonneg_left (pow_nonneg hr _) (by norm_num) (by linarith)
    linarith only [hd1,h]
  have he : r-r/(1+r) = r^2/(1+r) := by field_simp [hp.ne']; ring
  have he' : r^2/(1+r) ≤ r^2 := by
    simpa only [div_one] using
      div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num : (0:ℝ)<1) (by linarith : 1≤1+r)
  have hf : d-r/(1+r) ≤ r^2 := by linarith only [hd3,he,he']
  have hlo : 0 ≤ a*coeff := mul_nonneg ha hcoeff_lo
  have hhi : a*coeff ≤ a*(r^3/2) := mul_le_mul_of_nonneg_left hcoeff_hi ha
  have hprod : d*(d-r/(1+r)) ≤ r^3 := by
    have hz : 0 ≤ d-r/(1+r) := sub_nonneg.mpr hd0
    nlinarith only [mul_le_mul hd3 hf hz hr]
  have hprod0 : 0 ≤ d*(d-r/(1+r)) := mul_nonneg hde (sub_nonneg.mpr hd0)
  have heq : (a*r+(a+d)*r/(1+r))/2 - ((a+d)^2-a^2)/2 =
      a*coeff-d*(d-r/(1+r))/2 := by
    dsimp [coeff]
    ring
  rw [heq,abs_le]
  constructor <;> nlinarith only [hlo,hhi,hprod,hprod0,mul_nonneg ha (pow_nonneg hr 3),pow_nonneg hr 3]
noncomputable def remainderPotential (n : ℝ) := 2/(n-1)^2 + 1/(2000*(n-1))
theorem remainder_bound {n a : ℝ} (hn : 2 ≤ n) (ha : a ≤ 7+n/1000) :
    (a+1)*(1/n)^3/2 ≤ remainderPotential n - remainderPotential (n+1) := by
  have hn0 : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have h1x : (1:ℝ)/n^2 ≤ 1/(n*(n-1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hn0 hm)
    nlinarith only [hn0]
  have h1 : (1:ℝ)/n^2 ≤ 1/(n-1)-1/n := by
    convert h1x using 1
    field_simp [hn0.ne',hm.ne']
    ring
  have h2x : (2:ℝ)/n^3 ≤ (2*n-1)/(n^2*(n-1)^2) := by
    apply (div_le_div_iff₀ (pow_pos hn0 _) (mul_pos (pow_pos hn0 _) (pow_pos hm _))).mpr
    have hp : 2*(n-1)^2 ≤ (2*n-1)*n := by nlinarith only [hn]
    have hg := mul_le_mul_of_nonneg_right hp (sq_nonneg n)
    nlinarith only [hg]
  have h2 : (2:ℝ)/n^3 ≤ 1/(n-1)^2-1/n^2 := by
    convert h2x using 1
    field_simp [hn0.ne',hm.ne']
    ring
  have hr : 0 ≤ (1/n)^3/2 := by positivity
  have hu := mul_le_mul_of_nonneg_right (show a+1 ≤ 8+n/1000 by linarith only [ha]) hr
  have he : (8+n/1000)*(1/n)^3/2 = 4/n^3 + 1/(2000*n^2) := by
    field_simp [hn0.ne']
    ring
  rw [← mul_div_assoc, ← mul_div_assoc, he] at hu
  refine hu.trans ?_
  unfold remainderPotential
  rw [show n+1-1=n by ring]
  have h₁ := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/2000)
  have h₂ := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2)
  rw [mul_sub,
    show (1/2000:ℝ)*(1/n^2) = 1/(2000*n^2) by rw [div_mul_div_comm, one_mul],
    show (1/2000:ℝ)*(1/(n-1)) = 1/(2000*(n-1)) by rw [div_mul_div_comm, one_mul],
    show (1/2000:ℝ)*(1/n) = 1/(2000*n) by rw [div_mul_div_comm, one_mul]] at h₁
  rw [mul_sub,
    show (2:ℝ)*(2/n^3) = 4/n^3 by ring,
    show (2:ℝ)*(1/(n-1)^2) = 2/(n-1)^2 by ring,
    show (2:ℝ)*(1/n^2) = 2/n^2 by ring] at h₂
  exact (add_le_add h₂ h₁).trans_eq (by ring)
theorem tape_error (e : ℕ → ℝ) (K : ℕ)
    (h : ∀ j < K, |e j| ≤ remainderPotential (1000+(j:ℝ)) -
      remainderPotential (1000+(j+1:ℕ))) :
    |∑ j ∈ range K, e j| < (3/10^6:ℝ) := by
  have hb : ∀ m ≤ K, |∑ j ∈ range m, e j| ≤
      remainderPotential 1000 - remainderPotential (1000+(m:ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have hsum := abs_add_le (∑ j ∈ range m, e j) (e m)
      have ho := ih (by omega)
      have hp := h m (by omega)
      push_cast at hp ⊢
      linarith only [hsum,ho,hp]
  have hf : 0 ≤ remainderPotential (1000+(K:ℝ)) := by
    unfold remainderPotential
    have hm : 0 ≤ (1000:ℝ)+(K:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    exact add_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hm))
  have hi := hb K le_rfl
  have hc : remainderPotential 1000 < (3/10^6:ℝ) := by norm_num [remainderPotential]
  linarith only [hi,hf,hc]
end Erdos708.ElementaryRamp
end

-- RampActualLogTail.lean
section
namespace Erdos708.ElementaryRamp
open Finset
open Real
private theorem increment_bounds {r : ℝ} (hr : 0 ≤ r) :
    r/(1+r) ≤ log (1+r) ∧ r-r^2/2 ≤ log (1+r) ∧
    log (1+r) ≤ r-r^2/2+r^3/3 ∧ log (1+r) ≤ r := by
  have hp : 0 < 1+r := by linarith
  have ht : 0 < 2+r := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp)
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub] at h2
  have hdiv : 1-1/(1+r) = r/(1+r) := by field_simp [hp.ne']; ring
  let z := r/(2+r)
  have hz0 : 0 ≤ z := div_nonneg hr ht.le
  have hz1 : z < 1 := (div_lt_iff₀ ht).mpr (by linarith)
  have hz2 : 0 < 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz1.le) (add_nonneg (show 0≤(1:ℝ) by norm_num) hz0)]
  have heq : (1+z)/(1-z) = 1+r := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    dsimp [z]
    field_simp [ht.ne']
    ring
  have ha := Real.sum_range_le_log_div hz0 hz1 1
  have hb := Real.log_div_le_sum_range_add hz0 hz1 2
  rw [heq] at ha hb
  norm_num [sum_range_succ] at ha hb
  have hlam : r-r^2/2 ≤ 2*z := by
    have h : 2*z - (r-r^2/2) = r^3/(2*(2+r)) := by
      dsimp [z]
      field_simp [ht.ne']
      ring
    have hn : 0 ≤ r^3/(2*(2+r)) := div_nonneg (pow_nonneg hr _) (by positivity)
    linarith only [h,hn]
  have hcu :
      2*(z+z^3/3+z^5/(1-z^2)) ≤ r-r^2/2+r^3/3 := by
    have h : (r-r^2/2+r^3/3) - 2*(z+z^3/3+z^5/(1-z^2)) =
        r^4*(12+18*r+11*r^2+2*r^3)/(6*(1+r)*(2+r)^3) := by
      have hz : 1-z^2 = 4*(1+r)/(2+r)^2 := by
        dsimp [z]
        field_simp [ht.ne']
        ring
      rw [hz]
      dsimp [z]
      field_simp [ht.ne',hp.ne']
      ring
    have hn : 0 ≤ r^4*(12+18*r+11*r^2+2*r^3)/(6*(1+r)*(2+r)^3) := by
      apply div_nonneg
      · exact mul_nonneg (pow_nonneg hr _) (by positivity)
      · positivity
    linarith only [h,hn]
  exact ⟨by linarith only [h2,hdiv], by linarith only [ha,hlam],
    by linarith only [hb,hcu],by linarith only [h1]⟩
private theorem log1000_lt7 : log (1000:ℝ) < 7 := by
  have he : (2.7:ℝ) < exp 1 := (by norm_num : (2.7:ℝ) ≤ 2.7182818283).trans_lt Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he (by norm_num : (0:ℝ)≤2.7) (by decide : (7:ℕ) ≠ 0)
  have hh : (1000:ℝ) < exp 7 := by
    calc
      _ < (2.7:ℝ)^7 := by norm_num
      _ < (exp 1)^7 := hpow
      _ = exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.log_lt_log (by norm_num : (0:ℝ)<1000) hh
  simpa only [Real.log_exp] using this
noncomputable def fLog (n : ℕ) : ℝ := log n / n
noncomputable def squareLog (n : ℕ) : ℝ := (log n)^2/2
noncomputable def tapeStep (n : ℕ) : ℝ :=
    (fLog n+fLog (n+1))/2 - (squareLog (n+1)-squareLog n)
private theorem one_step (n : ℕ) (hn : 1000 ≤ n) :
    |tapeStep n| ≤ remainderPotential n-remainderPotential ((n+1:ℕ):ℝ) := by
  let x : ℝ := n
  have hx : 1000 ≤ x := by change (1000:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  let r := 1/x
  let a := log x
  let d := log (1+r)
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/2 := by
    dsimp [r]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  obtain ⟨hd0,hd1,hd2,hd3⟩ := increment_bounds hr0
  have hh := trap_step hr0 hr1 ha0 hd0 hd1 hd2 hd3
  have hmul : x*(1+r) = x+1 := by dsimp [r]; field_simp [hx0.ne']
  have hlog : log (x+1) = a+d := by
    rw [← hmul, Real.log_mul hx0.ne' (by linarith : 1+r ≠ 0)]
  have hf : (a+d)*r/(1+r) = log (x+1)/(x+1) := by
    rw [hlog, ← hmul]
    dsimp [r]
    field_simp [hx0.ne',show 1+1/x ≠ 0 from (show 0 < 1+1/x by positivity).ne']
  have hsame : tapeStep n =
      (a*r+(a+d)*r/(1+r))/2-((a+d)^2-a^2)/2 := by
    unfold tapeStep fLog squareLog
    push_cast
    rw [hf]
    change (log x/x+log (x+1)/(x+1))/2-((log (x+1))^2/2-(log x)^2/2) = _
    rw [hlog]
    dsimp [a,r]
    ring
  have hl := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div hx0.ne' (by norm_num : (1000:ℝ) ≠ 0)] at hl
  have hA : a ≤ 7+x/1000 := by dsimp [a]; linarith only [hl,log1000_lt7]
  have hb := remainder_bound (n:=x) (a:=a) (by linarith) hA
  rw [hsame]
  push_cast
  exact hh.trans hb
private theorem tape_telescope (K : ℕ) :
    (∑ j ∈ range K, tapeStep (1000+j)) =
      (∑ j ∈ range K, fLog (1000+j+1))
        - (squareLog (1000+K)-squareLog 1000)
        + (fLog 1000 - fLog (1000+K))/2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih, tapeStep]
    ring
theorem log_tape (K : ℕ) :
    |(∑ j ∈ range K, fLog (1000+j+1))
        - (squareLog (1000+K)-squareLog 1000)
        + (fLog 1000 - fLog (1000+K))/2| < (3/10^6:ℝ) := by
  rw [← tape_telescope]
  apply tape_error
  intro j _
  have h := one_step (1000+j) (by omega)
  push_cast at h ⊢
  simpa only [add_assoc] using h
end Erdos708.ElementaryRamp
end

-- RampAnchorBounds.lean
section
namespace Erdos708.ElementaryRamp
theorem anchor_numbers {s t y z γ r d : ℝ}
    (hs : 23.78917903 ≤ s ∧ s ≤ 23.78917904)
    (hy : 12.4292161968 ≤ y ∧ y ≤ 12.429216197)
    (hz : 6.9077552789 ≤ z ∧ z ≤ 6.9077552790)
    (hg : 0.57721558 ≤ γ ∧ γ ≤ 0.57721659)
    (hr : 11.8524818979 ≤ r ∧ r ≤ 11.8524818980)
    (hd : 70.2559224613 ≤ d ∧ d ≤ 70.2559224619)
    (ht : |t-s-(y^2-z^2)/2+(z/1000-y/250000)/2| ≤ 0.000003) :
    |r-y+γ| ≤ 0.001 ∧
      -0.262 ≤ t-d-γ*y ∧ t-d-γ*y ≤ -0.259 := by
  have hY0 : 0 ≤ y := by linarith only [hy.1]
  have hZ0 : 0 ≤ z := by linarith only [hz.1]
  have hG0 : 0 ≤ γ := by linarith only [hg.1]
  have hYY0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12.4292161968) hy.1 2
  have hYY1 := pow_le_pow_left₀ hY0 hy.2 2
  have hZZ0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.9077552789) hz.1 2
  have hZZ1 := pow_le_pow_left₀ hZ0 hz.2 2
  have hGY0 := mul_le_mul hg.1 hy.1 (by norm_num : (0:ℝ) ≤ 12.4292161968) hG0
  have hGY1 := mul_le_mul hg.2 hy.2 hY0 (by norm_num : (0:ℝ) ≤ 0.57721659)
  rw [abs_le] at ht
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hr.1,hr.2,hy.1,hy.2,hg.1,hg.2]
  constructor <;> nlinarith only [ht.1,ht.2,hs.1,hs.2,hd.1,hd.2,
    hYY0,hYY1,hZZ0,hZZ1,hGY0,hGY1,hy.1,hy.2,hz.1,hz.2]
end Erdos708.ElementaryRamp
end

-- MangoldtBounded.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
open ArithmeticFunction
theorem bounded_stamps {n Y : ℕ} (hn : n ≤ Y) (hY : Y ≤ 250000) (w : ℕ → ℝ) :
    (∑ m ∈ Icc 1 n, vonMangoldt m * w m) =
      ∑ p ∈ primeList Y, ∑ e ∈ Icc 1 18,
        if p^e ≤ n then Real.log p * w (p^e) else 0 := by
  rw [mangoldt_stamps]
  have hs : primeList n ⊆ primeList Y := by
    intro p hp
    exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl hn (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl ?_
    intro p hp
    have hpr := (mem_filter.mp hp).2
    have hnp : n ≠ 0 := Nat.ne_of_gt (hpr.pos.trans_le (mem_Icc.mp (mem_filter.mp hp).1).2)
    have hl : p.log n < 18 := by
      apply Nat.log_lt_of_lt_pow hnp
      exact lt_of_lt_of_le (show n < 2^18 by omega) (Nat.pow_le_pow_left hpr.two_le _)
    rw [←sum_filter]
    have he : Icc 1 (p.log n) = (Icc 1 18).filter (fun e ↦ p ^ e ≤ n) := by
      ext e
      simp only [mem_Icc,mem_filter]
      constructor
      · rintro ⟨he,hu⟩
        exact ⟨⟨he,hu.trans hl.le⟩,Nat.pow_le_of_le_log hnp hu⟩
      exact fun h ↦ ⟨h.1.1,Nat.le_log_of_pow_le hpr.one_lt h.2⟩
    rw [he]
  intro p hp hpn
  have hpr := (mem_filter.mp hp).2
  apply sum_eq_zero
  intro e he
  apply ite_eq_right
  intro h
  have hle := Nat.le_of_dvd (pow_pos hpr.pos e)
    (dvd_pow_self p (Nat.ne_of_gt (mem_Icc.mp he).1))
  exact hpn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hle.trans h⟩,hpr⟩)
end
end Erdos708.FloorKernels
end

-- RampStampCost.lean
section
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section
set_option maxHeartbeats 900000 in
def StampLogs : Prop := ∀ p : ℕ, 1 ≤ p → p ≤ limit →
  (logLo p:ℝ) ≤ scale * Real.log p ∧ scale * Real.log p ≤ logHi p
set_option maxHeartbeats 900000 in
theorem stamp_low {a b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b
set_option maxHeartbeats 900000 in
theorem stamp_high {a b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ceilD a b := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr
  suffices h : a ≤ ceilD a b * b by exact_mod_cast h
  unfold ceilD
  have h := Nat.mod_add_div (a+b-1) b
  have ht := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm]
  omega
set_option maxHeartbeats 900000 in
theorem stamp_sub {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (a:ℝ)-b ≤ x) : ((a-b:ℕ):ℝ) ≤ x := by
  rcases le_total b a with h' | h'
  · rwa [Nat.cast_sub h']
  rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero]
  exact hx
set_option maxHeartbeats 900000 in
theorem stamp_sub' {a b : ℕ} {x : ℝ}
    (h : x ≤ (a:ℝ)-b) : x ≤ ((a-b:ℕ):ℝ) := by
  have h' : a ≤ a-b+b := by omega
  have hc : (a:ℝ) ≤ ((a-b:ℕ):ℝ)+b := by exact_mod_cast h'
  linarith
set_option maxHeartbeats 900000 in
def massR (p q : ℕ) : ℝ := scale * (Real.log p / q)
set_option maxHeartbeats 900000 in
def massD (p q : ℕ) : ℝ := massR p q * (Real.log limit - Real.log q)
set_option maxHeartbeats 900000 in
theorem stamp_r (h : StampLogs) {p q : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (hq : 0 < q) :
    ((logLo p/q:ℕ):ℝ) ≤ massR p q ∧ massR p q ≤ ceilD (logHi p) q := by
  unfold massR
  rw [←mul_div_assoc]
  exact ⟨(stamp_low hq).trans (div_le_div_of_nonneg_right (h p hp hpl).1 (by positivity)),
    (div_le_div_of_nonneg_right (h p hp hpl).2 (by positivity)).trans (stamp_high hq)⟩
end
end Erdos708.ElementaryRamp
end

-- RampStampMoment.lean
section
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section
set_option maxHeartbeats 900000 in
theorem stamp_d (h : StampLogs) {p a : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (hq : p^a ≤ limit) :
    ((logLo p*(logLo limit - a*logHi p)/(p^a*scale):ℕ):ℝ) ≤ massD p (p^a) ∧
    massD p (p^a) ≤ ceilD (logHi p*(logHi limit - a*logLo p)) (p^a*scale) := by
  have hs : 0 < scale := by decide
  have hprod : 0 < p^a*scale := Nat.mul_pos (pow_pos hp _) hs
  have ht : 0 < (↑(p^a*scale):ℝ) := by exact_mod_cast hprod
  have hl : 0 ≤ Real.log limit - Real.log ↑(p^a) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hq))
  have hv := h limit (by decide) le_rfl
  have hc := h p hp hpl
  have hlo : ((logLo limit-a*logHi p:ℕ):ℝ) ≤
      scale * (Real.log limit - Real.log ↑(p^a)) := by
    apply stamp_sub (mul_nonneg (by positivity) hl)
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_pow]
    linarith only [hv.1,mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg (α:=ℝ) a)]
  have hhi : scale * (Real.log limit - Real.log ↑(p^a)) ≤
      ((logHi limit-a*logLo p:ℕ):ℝ) := by
    apply stamp_sub'
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_pow]
    linarith only [hv.2,mul_le_mul_of_nonneg_left hc.1 (Nat.cast_nonneg (α:=ℝ) a)]
  have he : massD p (p^a) = scale * Real.log p *
      (scale * (Real.log limit - Real.log ↑(p^a))) / ↑(p^a*scale) := by
    unfold massD massR
    rw [Nat.cast_mul]
    field_simp
  rw [he]
  constructor
  · apply (stamp_low hprod).trans
    apply div_le_div_of_nonneg_right _ ht.le
    rw [Nat.cast_mul]
    exact mul_le_mul hc.1 hlo (by positivity) ((Nat.cast_nonneg _).trans hc.1)
  apply le_trans _ (stamp_high hprod)
  apply div_le_div_of_nonneg_right _ ht.le
  rw [Nat.cast_mul]
  exact mul_le_mul hc.2 hhi (mul_nonneg (by positivity) hl) (Nat.cast_nonneg _)
end
end Erdos708.ElementaryRamp
end

-- RampPowersSound.lean
section
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section
set_option maxHeartbeats 900000 in
def Stamps (s t : RawState) (r d : ℝ) : Prop :=
  (t.rlo:ℝ) ≤ s.rlo+r ∧ (s.rhi:ℝ)+r ≤ t.rhi ∧
  (t.dlo:ℝ) ≤ s.dlo+d ∧ (s.dhi:ℝ)+d ≤ t.dhi
set_option maxHeartbeats 900000 in
theorem Stamps.trans {s t u : RawState} {r d r' d' : ℝ}
    (h : Stamps s t r d) (h' : Stamps t u r' d') :
    Stamps s u (r+r') (d+d') := by
  unfold Stamps at *
  exact ⟨by linarith [h.1,h'.1],by linarith [h.2.1,h'.2.1],
    by linarith [h.2.2.1,h'.2.2.1], by linarith [h.2.2.2,h'.2.2.2]⟩
set_option maxHeartbeats 900000 in
def total (f : ℕ → ℕ → ℝ) (p a k : ℕ) :=
  ∑ e ∈ Ico a (a+k), if p^e ≤ limit then f p (p^e) else 0
set_option maxHeartbeats 900000 in
theorem total_first (f : ℕ → ℕ → ℝ) (p a k : ℕ) (hq : p^a ≤ limit) :
    total f p a (k+1) = f p (p^a) + total f p (a+1) k := by
  have hs : Ico a (a+(k+1)) = insert a (Ico (a+1) (a+1+k)) := by
    ext
    simp only [mem_Ico,mem_insert]
    omega
  unfold total
  rw [hs,sum_insert (by simp), ite_eq_left hq]
set_option maxHeartbeats 900000 in
theorem total_last (f : ℕ → ℕ → ℝ) {p a : ℕ} (k : ℕ)
    (hp : 1 ≤ p) (hq : limit < p^a) : total f p a k = 0 := by
  apply sum_eq_zero
  intro e he
  exact ite_eq_right (not_le_of_gt (hq.trans_le (Nat.pow_le_pow_right hp (mem_Ico.mp he).1)))
set_option maxHeartbeats 900000 in
theorem powers_sound (h : StampLogs) {p : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (s : RawState) (a k : ℕ) :
    Stamps s (addPowers p (logLo p) (logHi p) k a (p^a) s)
      (total massR p a k) (total massD p a k) := by
  induction k generalizing s a with
  | zero => simp [Stamps,addPowers,total]
  | succ k ih =>
    rw [addPowers]
    split
    · rename_i hq
      rw [total_last _ _ hp hq,total_last _ _ hp hq]
      simp [Stamps]
    rename_i hq
    have hq' := not_lt.mp hq
    rw [total_first _ _ _ _ hq',total_first _ _ _ _ hq',←pow_succ]
    refine Stamps.trans ?_ (ih _ _)
    have hr := stamp_r h hp hpl (pow_pos hp a)
    have hd := stamp_d h hp hpl hq'
    simp only [Stamps,Nat.cast_add]
    exact ⟨add_le_add le_rfl hr.1,add_le_add le_rfl hr.2,
      (add_le_add) le_rfl hd.1,add_le_add le_rfl hd.2⟩
end
end Erdos708.ElementaryRamp
end

-- RampPageSound.lean
section
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section
set_option maxHeartbeats 900000 in
theorem raw_stamps (h : StampLogs) {p : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (s : RawState) : Stamps s (rawStep s p).1
      (total massR p 1 18) (total massD p 1 18) := by
  let t := 64*scale
  let b : RawState := {s with
    vlo := s.vlo*(p-1)/p, vhi := ceilD (s.vhi*(p-1)) p,
    klo := s.klo+(if 600 < p then t/(1000*p) else 0),
    khi := s.khi+(if 600 < p then ceilD t (1000*p) else 0)}
  have hh := powers_sound h hp hpl b 1 18
  rw [pow_one] at hh
  exact hh
set_option maxHeartbeats 900000 in
theorem page_stamps (h : StampLogs) {a : ℕ} {xs : List ℕ}
    (ok : enumerationPage a xs = true) (ha : a ≤ limit) (s : RawState) :
    Stamps s (numericalPage s xs).1
      (∑ p ∈ xs.toFinset, total massR p 1 18)
      (∑ p ∈ xs.toFinset, total massD p 1 18) := by
  induction xs generalizing s a with
  | nil => simp [Stamps,numericalPage]
  | cons p ps ih =>
    have hpr := ((enum_exact ok ha (x:=p)).mp List.mem_cons_self).2.2
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hpl : p ≤ limit := by tauto
    have hps : enumerationPage p ps = true := by tauto
    have hp : p ∉ ps.toFinset := by
      rw [List.mem_toFinset,enum_exact hps hpl]
      simp
    rw [List.toFinset_cons,sum_insert hp,sum_insert hp]
    exact (raw_stamps h hpr.pos hpl s).trans (ih hps hpl _)
set_option maxHeartbeats 900000 in
theorem page_complete (h : StampLogs) {xs : List ℕ} {s : RawState}
    (ok : enumerationPage 1 xs = true)
    (hend : endAt 1 xs = 249989) (hs : (numericalPage initial xs).1 = s) :
    Stamps initial s (∑ p ∈ primeList limit, total massR p 1 18)
      (∑ p ∈ primeList limit, total massD p 1 18) := by
  have ha : 1 ≤ limit := by decide
  have he : xs.toFinset = primeList limit := by
    ext p
    rw [List.mem_toFinset,enum_exact ok ha,hend,primeList,mem_filter,mem_Icc]
    constructor
    · rintro ⟨h1,h2,hp⟩
      exact ⟨⟨hp.pos,h2.trans (by decide)⟩,hp⟩
    rintro ⟨⟨_,h2⟩,hp⟩
    exact ⟨hp.one_lt,le_of_not_gt fun hg ↦ noPrime_final hg h2 hp,hp⟩
  rw [←he,←hs]
  exact page_stamps h ok ha initial
end
end Erdos708.ElementaryRamp
end

-- RampStampIntegral.lean
section
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section
set_option maxHeartbeats 900000 in
theorem stamp_integral {f : ℕ → ℕ → ℝ} (w : ℕ → ℝ)
    (hw : ∀ p q : ℕ, f p q = scale * (Real.log p * w q)) :
    (∑ p ∈ primeList limit, total f p 1 18) =
      scale * (∑ m ∈ Icc 1 limit, vonMangoldt m * w m) := by
  rw [bounded_stamps (le_refl limit) (by decide) w,mul_sum]
  refine sum_congr rfl ?_
  intro p _
  have he : Ico 1 (1+18) = Icc (1:ℕ) 18 := by ext; simp only [mem_Ico,mem_Icc]; omega
  rw [total,he,mul_sum]
  refine sum_congr rfl ?_
  intro e _
  split
  · exact hw _ _
  rw [mul_zero]
set_option maxHeartbeats 900000 in
theorem ramp_stamps (h : StampLogs) {xs : List ℕ} {s : RawState}
    (ok : enumerationPage 1 xs = true)
    (hend : endAt 1 xs = 249989) (hs : (numericalPage initial xs).1 = s) :
    (s.rlo:ℝ) ≤ scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m) ∧
    scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m) ≤ s.rhi ∧
    (s.dlo:ℝ) ≤ scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m *
      (Real.log limit - Real.log m)) ∧
    scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m *
      (Real.log limit - Real.log m)) ≤ s.dhi := by
  have hr := stamp_integral (f:=massR) (fun q ↦ 1/q)
    (by intro p q; unfold massR; ring)
  have hd := stamp_integral (f:=massD) (fun q ↦ (1/q) * (Real.log limit - Real.log q))
    (by intro p q; unfold massD massR; ring)
  have hc := page_complete h ok hend hs
  rw [hr,hd] at hc
  simpa only [Stamps,initial,Nat.cast_zero,zero_add,←mul_assoc,←mul_div_assoc,mul_one] using hc
end
end Erdos708.ElementaryRamp
end

-- RampGammaEstimate.lean
section
namespace Erdos708.ElementaryRamp
open Slim Real
set_option maxHeartbeats 900000 in
theorem gamma_estimate {g : ℝ}
    (hk : (kl:ℝ) ≤ S*Real.exp (-g) ∧ S*Real.exp (-g) ≤ kh) :
    0.57721558 ≤ g ∧ g ≤ 0.57721659 := by
  have hl := (lowLog_bounds actual_series (x:=S) (y:=kh) (by decide) (by decide) (by decide)).1
  have hu := (lowLog_bounds actual_series (x:=S) (y:=kl) (by decide) (by decide) (by decide)).2
  have h1 : lowLog S kh = 5772155815581690 := by decide +kernel
  have h2 : lowLog S kl = 5772165815682694 := by decide +kernel
  rw [h1] at hl
  rw [h2] at hu
  have hs : 0 < (S:ℝ) := by norm_num [S]
  have hL := Real.log_le_log (mul_pos hs (Real.exp_pos _)) hk.2
  have hU := Real.log_le_log (show (0:ℝ) < kl by norm_num [kl]) hk.1
  rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp] at hL hU
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (show log S-log kh ≤ g by linarith) hs.le)
  have hu' := (mul_le_mul_of_nonneg_left (show g ≤ log S-log kl by linarith) hs.le).trans hu
  norm_num [S] at hl' hu'
  constructor <;> linarith only [hl',hu']
end Erdos708.ElementaryRamp
end

-- RampActualAnchor.lean
section
namespace Erdos708.ElementaryRamp
open Finset ArithmeticFunction FloorKernels
noncomputable section
private theorem Yrows : rows (limit:ℝ) = Icc 1 limit := by
  simp [rows]
private theorem tape_range (K : ℕ) :
    |(∑ n ∈ Ico (1001:ℕ) (1001+K), Real.log n/(n:ℝ)) -
      (squareLog (1000+K) - squareLog 1000) +
      (fLog 1000 - fLog (1000+K))/2| ≤ (3/10^6:ℝ) := by
  have hh := le_of_lt (log_tape K)
  have hshift : (∑ j ∈ range K, fLog (1000+j+1)) =
      ∑ n ∈ Ico (1001:ℕ) (1001+K), Real.log n/(n:ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro j _
    have he : 1000+j+1 = 1001+j := by omega
    rw [he,fLog]
  rw [hshift] at hh
  exact hh
private theorem tape_Y :
    |(∑ n ∈ Icc 1 limit, Real.log n/(n:ℝ)) -
      (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) -
      ((Real.log limit)^2-(Real.log (1000:ℝ))^2)/2 +
      (Real.log (1000:ℝ)/1000 - Real.log limit/(limit:ℝ))/2| ≤ 0.000003 := by
  have hh := tape_range 249000
  norm_num [squareLog,fLog] at hh
  have hd : Disjoint (Icc 1 (1000:ℕ)) (Ico (1001:ℕ) 250001) := by
    rw [disjoint_left]
    intro j h₁ h₂
    have hh₁ := mem_Icc.mp h₁
    have hh₂ := mem_Ico.mp h₂
    omega
  have hSplit : Icc 1 limit = Icc 1 (1000:ℕ) ∪ Ico (1001:ℕ) 250001 := by
    ext j
    simp only [mem_Icc,mem_Ico,mem_union,limit]
    omega
  rw [hSplit,sum_union hd]
  change |(∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) +
      (∑ n ∈ Ico (1001:ℕ) 250001, Real.log n/(n:ℝ)) -
        (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) -
        ((Real.log (250000:ℝ))^2-(Real.log (1000:ℝ))^2)/2 +
        (Real.log (1000:ℝ)/1000 - Real.log (250000:ℝ)/250000)/2| ≤ 0.000003
  rw [add_sub_cancel_left]
  rw [sub_div]
  rw [show (0.000003:ℝ) = 3/1000000 by norm_num]
  exact hh
private theorem stamp_logs : StampLogs :=
  fun p hp hY ↦ ⟨actual_log_enclosure.lower p hp hY,actual_log_enclosure.upper p hp hY⟩
theorem actual_anchor {γ : ℝ} (hγ : 0.57721558 ≤ γ ∧ γ ≤ 0.57721659) :
    |E vonMangoldt limit (Real.log limit) γ| ≤ 0.001 ∧
      -0.262 ≤ tail Real.log limit -
        F vonMangoldt (fun n : ℕ ↦ Real.log n) limit (Real.log limit) γ ∧
      tail Real.log limit -
        F vonMangoldt (fun n : ℕ ↦ Real.log n) limit (Real.log limit) γ ≤ -0.259 := by
  have hh := ramp_stamps stamp_logs (join all_checked linked).2.1 (join all_checked linked).2.2
    (congrArg Prod.fst tape_state)
  let s : ℝ := ∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)
  let t : ℝ := ∑ n ∈ Icc 1 limit, Real.log n/(n:ℝ)
  let r : ℝ := ∑ n ∈ Icc 1 limit, vonMangoldt n/(n:ℝ)
  let d : ℝ := ∑ n ∈ Icc 1 limit, vonMangoldt n/(n:ℝ)*(Real.log limit-Real.log n)
  change (finish.rlo:ℝ) ≤ scale*r ∧ scale*r ≤ finish.rhi ∧
    (finish.dlo:ℝ) ≤ scale*d ∧ scale*d ≤ finish.dhi at hh
  obtain ⟨hr0,hr1,hd0,hd1⟩ := hh
  norm_num [finish,scale,Erdos708.Slim.S] at hr0 hr1 hd0 hd1
  have hr : 11.8524818979 ≤ r ∧ r ≤ 11.8524818980 := by
    constructor <;> linarith only [hr0,hr1]
  have hd : 70.2559224613 ≤ d ∧ d ≤ 70.2559224619 := by
    constructor <;> linarith only [hd0,hd1]
  have h := anchor_numbers (s:=s) (t:=t) (r:=r) (d:=d) ordinary_sum_1000
    logY_digits log1000_digits hγ hr hd tape_Y
  constructor
  · unfold E
    rw [Yrows]
    simpa only [r,limit,Nat.cast_ofNat] using h.1
  · have hf : tail Real.log limit -
        F vonMangoldt (fun n : ℕ ↦ Real.log n) limit (Real.log limit)
          γ = t-d-γ*(Real.log limit) := by
      unfold tail F t d
      rw [Yrows]
      ring
    rw [hf]
    exact h.2
end
end Erdos708.ElementaryRamp
end

-- Unrestricted708.lean
section
namespace Erdos708.Unrestricted
open ArithmeticFunction Real Erdos708.Slim Erdos708.FloorKernels
open Erdos708.ElementaryRamp Erdos708.ProductClock.Moment
open Filter Erdos708.FC4388Draft
open scoped Asymptotics
noncomputable section
private theorem ramp :
    RampData vonMangoldt (Real.exp (-eulerMascheroniConstant))
      eulerMascheroniConstant finiteMoment := by
  obtain ⟨he,hf⟩ := actual_anchor (gamma_estimate actual_kappa)
  apply actual_ramp actual_kappa
  · rw [show (0.001:ℝ) = 1/1000 by norm_num] at he
    exact he
  · rw [show (-0.262:ℝ) = -262/1000 by norm_num,
      show (-0.259:ℝ) = -259/1000 by norm_num] at hf
    exact hf
private theorem certificate :
    NumericalInputs (Real.exp (-eulerMascheroniConstant))
      (Signed vonMangoldt eulerMascheroniConstant)
      (trajectory vonMangoldt eulerMascheroniConstant finiteMoment) :=
  Erdos708.Stamps.actual ramp
theorem cover (n : ℕ) : Erdos708.HasCoveringSize n (2*n) :=
  by
  intro A hcard hA start
  simpa only [hcard] using Erdos708.formalConjectures_cover_of_sieve certificate.sieve A hA start
theorem two_n (n : ℕ) : Erdos708.g n ≤ 2*n := certificate.two_n n
theorem signed (A : Finset ℕ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) :
    ∃ B ⊆ Finset.Ico z (z+(W:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  certificate.signed A z W hA
theorem main :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, (Erdos708.g n:ℝ) ≤ (2+ε)*n :=
  certificate.main
theorem parts_i :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∃ F : ℕ → ℝ, F =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ n, (g n : ℝ) ≤ (2 + F n) * n :=
  certificate.parts_i
theorem parts_ii :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g → ∀ n, g n ≤ 2*n :=
  certificate.parts_ii
end
end Erdos708.Unrestricted
end
