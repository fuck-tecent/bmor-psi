import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Mertens
import Mathlib
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveResidual

section PartCostBudget

open Finset Real
open scoped Classical

namespace Chen1715.Cost

noncomputable section

def edge (i : ℕ) : ℝ := Base.epsCost + (Base.z - Base.epsCost) * i / 48

def capSlack (w : ℝ) : ℝ := (w-Base.epsCost)/3

def markFloor (r : ℝ) : ℝ := max Base.z (Base.dMark-2*Base.z-(10*r-Base.epsCost)/3)

def stripeTop (l : ℝ) : ℝ := Base.z - (2*l+Base.epsCost)/3

def stripeBound (l : ℝ) : ℝ :=
  1/l-1/Base.z+2*max 0 (1/l-1/stripeTop l)

def oddTail (a : ℝ) : ℝ := a^4/(24*(1-a^2/30))

def boxBudget (l r t : ℝ) : ℝ :=
  (r-l)/l * (r*(capSlack r/r)^3*stripeBound l/(12*markFloor r)
              +(capSlack r/r)^2*oddTail t/(4*Base.z))

end

def expNine (t : ℚ) : ℚ := ∑ k ∈ range 9, t^k / k.factorial

def logCaps : List ℕ := [14118, 13492, 12902, 12345, 11818, 11317, 10840, 10385, 9949, 9532, 9132, 8746, 8376, 8018, 7673, 7339, 7016, 6703, 6400, 6106, 5820, 5541, 5271, 5008, 4751, 4501, 4257, 4018, 3786, 3558, 3336, 3118, 2905, 2697, 2493, 2292, 2096, 1904, 1715, 1530, 1348, 1169, 994, 821, 651, 485, 321, 159]

def boxCaps : List ℕ := [11530, 33107, 54546, 72348, 85830, 95348, 101610, 105322, 107044, 107274, 106323, 104368, 101617, 98075, 93800, 88754, 82902, 76170, 68476, 59708, 54161, 53188, 52385, 51710, 51136, 50645, 50211, 49811, 49434, 49053, 48659, 48230, 47755, 47218, 45018, 41930, 38810, 35660, 32484, 29284, 26064, 22828, 19580, 16322, 13058, 9790, 6523, 3259]

noncomputable def logCap (i : Fin 48) : ℝ := (logCaps.getD i 0 : ℝ)/10000

noncomputable section

private theorem edge_rat (i : ℕ) : edge i = ((2559/100000 : ℚ) + (21/200-2559/100000) * i / 48 : ℚ) := by
  norm_num [edge, Base.epsCost, Base.z]

private theorem logCap_rat (i : Fin 48) :
    logCap i = ((logCaps.getD i 0 : ℚ)/10000 : ℚ) := by
  norm_num [logCap]

private theorem expNine_le_exp {t : ℚ} (ht : 0 ≤ t) : (expNine t : ℝ) ≤ exp (t : ℝ) := by
  simpa [expNine, Rat.cast_sum] using Real.sum_le_exp_of_nonneg (by exact_mod_cast ht) 9

set_option maxHeartbeats 4000000 in
theorem logCap_spec (i : Fin 48) : log (Base.z / edge i) ≤ logCap i := by
  have ht : 0 ≤ (logCaps.getD i 0 : ℚ)/10000 := by positivity
  have h : (21/200 : ℚ) / ((2559/100000 : ℚ) + (21/200-2559/100000) * i.val / 48) ≤
      expNine ((logCaps.getD i 0 : ℚ)/10000) := by
    fin_cases i <;> decide +kernel
  have hp : 0 < edge i := by
    unfold edge
    have h₀ : 0 ≤ (Base.z-Base.epsCost)*i.val/48 := by
      exact div_nonneg (mul_nonneg (by norm_num [Base.z, Base.epsCost]) (Nat.cast_nonneg _)) (by norm_num)
    have h₁ : 0 < Base.epsCost := by norm_num [Base.epsCost]
    linarith only [h₀,h₁]
  have hz : 0 < Base.z := by norm_num [Base.z]
  rw [← log_exp (logCap i)]
  apply log_le_log (div_pos hz hp)
  have hReal : Base.z / edge i ≤ (expNine ((logCaps.getD i 0 : ℚ)/10000) : ℝ) := by
    rw [edge_rat, show Base.z = ((21/200 : ℚ) : ℝ) by norm_num [Base.z], ← Rat.cast_div]
    exact_mod_cast h
  exact hReal.trans (by simpa only [logCap_rat] using expNine_le_exp ht)

set_option maxHeartbeats 4000000 in
theorem logCap_bounds (i : Fin 48) : 0 ≤ logCap i ∧ logCap i ≤ 3/2 := by
  constructor
  · unfold logCap
    positivity
  · rw [logCap_rat]
    have h : (logCaps.getD i 0 : ℚ)/10000 ≤ 3/2 := by fin_cases i <;> decide +kernel
    have h' : (↑((logCaps.getD i 0 : ℚ)/10000) : ℝ) ≤ ((3/2 : ℚ):ℝ) := by exact_mod_cast h
    simpa using h' 

end

private def rqEdge (i : ℕ) : ℚ := 2559/100000 + (21/200-2559/100000) * i / 48

private def rqBoxBudget (l r t : ℚ) : ℚ :=
  let k := (r-2559/100000)/3/r
  let b := 1/l-1/(21/200)+2*max 0 (1/l-1/(21/200-(2*l+2559/100000)/3))
  let m := max (21/200) (58118/100000-2*(21/200)-(10*r-2559/100000)/3)
  (r-l)/l * (r*k^3*b/(12*m) + k^2*(t^4/(24*(1-t^2/30)))/(4*(21/200)))

noncomputable section

private theorem rqBoxBudget_cast (l r t : ℚ) :
    (rqBoxBudget l r t : ℝ) = boxBudget l r t := by
  simp only [rqBoxBudget, boxBudget, capSlack, stripeBound, stripeTop, markFloor, oddTail,
    Base.epsCost, Base.z, Base.dMark, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_max]
  norm_num

set_option maxHeartbeats 4000000 in
theorem boxBudget_le (i : Fin 48) :
    boxBudget (edge i) (edge (i.val+1)) (logCap i) ≤ (boxCaps.getD i 0 : ℝ)/10^9 := by
  have h : rqBoxBudget (rqEdge i) (rqEdge (i.val+1)) ((logCaps.getD i 0 : ℚ)/10000) ≤
      (boxCaps.getD i 0 : ℚ)/10^9 := by
    fin_cases i <;> decide +kernel
  have h₁ : (rqEdge i : ℝ) = edge i := (edge_rat i).symm
  have h₂ : (rqEdge (i.val+1) : ℝ) = edge (i.val+1) := (edge_rat _).symm
  have hR : (rqBoxBudget (rqEdge i) (rqEdge (i.val+1))
        ((logCaps.getD i 0 : ℚ)/10000) : ℝ) ≤ ((boxCaps.getD i 0 : ℚ)/10^9 : ℚ) := by
    exact_mod_cast h
  rw [rqBoxBudget_cast, h₁,h₂, ← logCap_rat] at hR
  simpa using hR

set_option maxHeartbeats 4000000 in
theorem boxCaps_sum :
    (∑ i : Fin 48, (boxCaps.getD i 0 : ℝ)/10^9) < 3/1000 := by
  rw [← Finset.sum_div]
  have h : (∑ i : Fin 48, boxCaps.getD i 0) < 3000000 := by decide +kernel
  have hR : (∑ i : Fin 48, (boxCaps.getD i 0 : ℝ)) < 3000000 := by exact_mod_cast h
  linarith

end
end Chen1715.Cost

end PartCostBudget

section PartCostPrime

namespace Chen1715.Cost

open Finset Filter Set Real ChenCore ChenMertens
open scoped Topology Classical

noncomputable section

theorem pow_le_iff_le_size {X p : ℕ} {a : ℝ} (hX : 1 < (X : ℝ)) (hp : 0 < p) :
    (X : ℝ)^a ≤ (p : ℝ) ↔ a ≤ Base.size X p := by
  rw [Base.size, le_div_iff₀ (log_pos hX),
    ← log_rpow (zero_lt_one.trans hX)]
  exact (log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hX) _) (Nat.cast_pos.mpr hp)).symm

theorem lt_pow_iff_size_lt {X p : ℕ} {a : ℝ} (hX : 1 < (X : ℝ)) (hp : 0 < p) :
    (p : ℝ) < (X : ℝ)^a ↔ Base.size X p < a :=
  lt_iff_lt_of_le_iff_le (pow_le_iff_le_size hX hp)

theorem atMost_size_one {X p : ℕ} (hX : 1 < (X : ℝ)) (hp : 0 < p) (h : p ≤ X) :
    Base.size X p ≤ 1 := by
  have hlog := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)
  rw [Base.size, div_le_iff₀ (log_pos hX), one_mul]
  exact hlog

def LargeOdd (S : Finset ℕ) : Prop := ∀ p ∈ S, p.Prime ∧ 2 < p

theorem LargeOdd.weight_nonneg {S : Finset ℕ} (hS : LargeOdd S) (p : ℕ) (hp : p ∈ S) :
    0 ≤ chenG p := by
  have h := (hS p hp).2
  rw [chenG, ite_eq_left h]
  have h₃ : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  exact div_nonneg zero_le_one (by linarith)

def PrimeIntervals (X : ℕ) (a e : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (l r : ℝ), LargeOdd S → a ≤ l → l ≤ r →
    (∀ p ∈ S, Base.size X p ∈ Set.Icc l r) →
    (∑ p ∈ S, chenG p) ≤ log (r/l) + e

set_option maxHeartbeats 2000000 in
theorem eventually_primeIntervals {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, PrimeIntervals X a e := by
  have ht := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hl := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hC : 0 < mertensC+1 := by linarith [mertensC_pos]
  filter_upwards [eventually_ge_atTop (2:ℕ),
      ht.eventually (eventually_ge_atTop (2+3/e)),
      hl.eventually (eventually_ge_atTop (6*(mertensC+1)/(e*a)))] with X hX hPow hLog
  intro S l r hS hal hlr hmem
  change 2+3/e ≤ (X:ℝ)^a at hPow
  change 6*(mertensC+1)/(e*a) ≤ log (X:ℝ) at hLog
  have hX' : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hpLog := log_pos hX'
  have hl₀ := ha.trans_le hal
  have hr₀ := hl₀.trans_le hlr
  let d := a*e/3
  have hd : 0 < d := by dsimp only [d]; positivity
  let I := primeBin X l (r+d)
  have hsub : S ⊆ I := by
    intro p hp
    have hp' := (hS p hp).1
    obtain ⟨hlo,hhi⟩ := hmem p hp
    apply mem_primeBin_iff.mpr
    exact ⟨hp', (pow_le_iff_le_size hX' hp'.pos).mpr hlo,
      (lt_pow_iff_size_lt hX' hp'.pos).mpr (hhi.trans_lt (lt_add_of_pos_right _ hd))⟩
  have hPow' : 2+3/e ≤ (X:ℝ)^l := hPow.trans (rpow_le_rpow_of_exponent_le hX'.le hal)
  have hp2 : 2 ≤ (X:ℝ)^l := by linarith [show 0 ≤ 3/e by positivity]
  have hpositive (p : ℕ) (hp : p ∈ I) : 0 ≤ 1/((p:ℝ)-1) := by
    have hp2' : (2:ℝ) ≤ p := hp2.trans (mem_primeBin_iff.mp hp).2.1
    exact div_nonneg zero_le_one (by linarith)
  have herr := (abs_le.mp (primeBin_recip_pred_sub_log_bound hX hl₀
    (hlr.trans (le_add_of_nonneg_right hd.le)) hp2)).2
  have h₁ : 2*(mertensC+1)/(l*log (X:ℝ)) ≤ e/3 := by
    have h₁' := (div_le_iff₀ (mul_pos he ha)).mp hLog
    have hmul := mul_le_mul_of_nonneg_right hal hpLog.le
    rw [div_le_iff₀ (mul_pos hl₀ hpLog)]
    nlinarith [mul_le_mul_of_nonneg_right hmul he.le]
  have h₂ : 1/((X:ℝ)^l-1) ≤ e/3 := by
    rw [div_le_iff₀ (by linarith : 0 < (X:ℝ)^l-1)]
    have h₂' := (div_le_iff₀ he).mp (show 3/e ≤ (X:ℝ)^l-1 by linarith)
    nlinarith
  have h₃ : log ((r+d)/l) ≤ log (r/l) + e/3 := by
    have hz : 0 < r+d := by positivity
    rw [log_div hz.ne' hl₀.ne', log_div hr₀.ne' hl₀.ne']
    have hdlog := log_le_sub_one_of_pos (div_pos hz hr₀)
    rw [log_div hz.ne' hr₀.ne', add_div, div_self hr₀.ne'] at hdlog
    have hdiv : d/r ≤ e/3 := by
      rw [div_le_iff₀ hr₀]
      dsimp [d]
      nlinarith [mul_le_mul_of_nonneg_right (hal.trans hlr) he.le]
    linarith
  calc
    (∑ p ∈ S, chenG p) = ∑ p ∈ S, 1/((p:ℝ)-1) := by
      exact sum_congr rfl fun p hp => by rw [chenG, ite_eq_left (hS p hp).2]
    _ ≤ ∑ p ∈ I, 1/((p:ℝ)-1) := sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hpositive p hp)
    _ ≤ _ := by
      change (∑ p ∈ I, 1/((p:ℝ)-1)) - log ((r+d)/l) ≤ _ at herr
      linarith

theorem PrimeIntervals.mass_le {X : ℕ} {a e l r : ℝ} (hm : PrimeIntervals X a e) {S : Finset ℕ}
    (ha : 0 < a) (hS : LargeOdd S) (hl : a ≤ l) (hr : l ≤ r)
    (h : ∀ p ∈ S, Base.size X p ∈ Set.Icc l r) :
    (∑ p ∈ S, chenG p) ≤ (r-l)/l + e := by
  have h₀ := ha.trans_le hl
  have hlog := log_le_sub_one_of_pos (div_pos (h₀.trans_le hr) h₀)
  have hrew : r/l - 1 = (r-l)/l := by rw [sub_div, div_self h₀.ne']
  rw [hrew] at hlog
  linarith only [hm S l r hS hl hr h, hlog]

end
end Chen1715.Cost

end PartCostPrime

section PartCostMoments

open Finset Set MeasureTheory intervalIntegral
open scoped Classical

namespace Chen1715.Cost

noncomputable section

def layerMass {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ S.filter (fun p => t ≤ g p), f p

theorem layerMass_integral {ι : Type*} {S : Finset ι} {f g : ι → ℝ}
    {H : ℝ} (hH : 0 ≤ H) (hg : ∀ p ∈ S, g p ∈ Icc 0 H)
    {K : ℝ → ℝ} (hK : IntervalIntegrable K volume 0 H) :
    IntervalIntegrable (fun t => K t * layerMass S f g t) volume 0 H ∧
      (∫ t in 0..H, K t * layerMass S f g t) =
        ∑ p ∈ S, f p * ∫ t in 0..g p, K t := by
  let F (p : ι) (t : ℝ) := (Iic (g p)).indicator (fun y => f p * K y) t
  have hF (p : ι) (_hp : p ∈ S) : IntervalIntegrable (F p) volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH]
    exact (hK.const_mul (f p)).1.indicator measurableSet_Iic
  have heq : (fun t => K t * layerMass S f g t) = fun t => ∑ p ∈ S, F p t := by
    ext t
    rw [layerMass, sum_filter, mul_sum]
    apply sum_congr rfl
    intro p _
    by_cases h : t ≤ g p
    · simp [F, h, mul_comm]
    · simp [F, h]
  rw [heq]
  have hfEq : (∑ i ∈ S, F i) = fun t => ∑ p ∈ S, F p t := by
    ext t
    simp
  refine ⟨hfEq ▸ IntervalIntegrable.sum S hF, ?_⟩
  rw [intervalIntegral.integral_finsetSum hF]
  apply sum_congr rfl
  intro p hp
  change (∫ t in 0..H, ({x : ℝ | x ≤ g p}).indicator (fun y => f p * K y) t) = _
  rw [intervalIntegral.integral_indicator (hg p hp), intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1000000 in
theorem sum_moment_le {ι : Type*} {S : Finset ι} {f g : ι → ℝ} {H c e : ℝ}
    (hH : 0 ≤ H) (hg : ∀ p ∈ S, g p ∈ Icc 0 H)
    (hMass : ∀ t ∈ Icc 0 H, layerMass S f g t ≤ c*(H-t)+e) (n : ℕ) :
    (∑ p ∈ S, f p * (g p)^(n+1)) ≤ c * H^(n+2)/((n:ℝ)+2) + e * H^(n+1) := by
  let K : ℝ → ℝ := fun t => ((n:ℝ)+1) * t^n
  have hcK : Continuous K := continuous_const.mul (continuous_id.pow _)
  obtain ⟨hlint,hl⟩ := layerMass_integral hH hg
    (hcK.intervalIntegrable 0 H)
  have hKi (u : ℝ) : (∫ t in 0..u, K t) = u^(n+1) := by
    dsimp [K]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    field_simp
  simp_rw [hKi] at hl
  rw [← hl]
  have hcR : Continuous (fun t : ℝ => K t * (c*(H-t)+e)) :=
    hcK.mul ((continuous_const.mul (continuous_const.sub continuous_id)).add continuous_const)
  refine (intervalIntegral.integral_mono_on hH hlint (hcR.intervalIntegrable 0 H)
    (fun t ht => mul_le_mul_of_nonneg_left (hMass t ht)
      (mul_nonneg (by positivity) (pow_nonneg ht.1 _)))).trans_eq ?_
  have heq (t : ℝ) : K t * (c*(H-t)+e) =
      ((n:ℝ)+1) * ((c*H+e) * t^n - c * t^(n+1)) := by
    dsimp [K]
    rw [pow_succ]
    ring
  simp_rw [heq]
  have hi (k : ℕ) : IntervalIntegrable (fun t : ℝ => t^k) volume 0 H :=
    (continuous_id.pow k).intervalIntegrable 0 H
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hi n).const_mul (c*H+e)) ((hi (n+1)).const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, zero_pow (by omega), zero_pow (by omega), sub_zero, sub_zero]
  rw [show n+1+1 = n+2 by omega, pow_succ H (n+1)]
  push_cast
  field_simp
  ring

end
end Chen1715.Cost

end PartCostMoments

section PartCostLayer

namespace Chen1715.Cost

open Finset Set Real ChenCore
open scoped Classical

noncomputable section

 
theorem mark_moment {X : ℕ} {R : Finset ℕ} {a e A m H : ℝ}
    (hM : PrimeIntervals X a e) (ha : 0 < a) (he : 0 ≤ e) (hm : a ≤ m)
    (hR : LargeOdd R) (hH : 0 ≤ H)
    (h : ∀ r ∈ R, m ≤ Base.size X r ∧ A - Base.size X r ∈ Icc 0 H) :
    (∑ r ∈ R, chenG r * (A - Base.size X r)) ≤ H^2/(2*m) + e*H := by
  have hm₀ := ha.trans_le hm
  have hMass (t : ℝ) (ht : t ∈ Icc 0 H) :
      layerMass R chenG (fun r => A - Base.size X r) t ≤ (1/m)*(H-t)+e := by
    let L := max m (A-H)
    let U := A-t
    have hl : a ≤ L := hm.trans (le_max_left _ _)
    have hmem r (hr : r ∈ R.filter (fun r => t ≤ A-Base.size X r)) :
        Base.size X r ∈ Icc L U := by
      obtain ⟨hr,htr⟩ := mem_filter.mp hr
      obtain ⟨hμ,_,hμ'⟩ := h r hr
      exact ⟨max_le hμ (by linarith), by linarith⟩
    rcases le_or_gt L U with hLU|hLU
    · unfold layerMass
      refine (hM.mass_le ha (fun j hj => hR j (mem_filter.mp hj).1) hl hLU hmem).trans ?_
      have hLen : U-L ≤ H-t := by
        have hL := le_max_right m (A-H)
        dsimp [L,U] at *
        linarith only [hL]
      have h1 := div_le_div_of_nonneg_right hLen (ha.trans_le hl).le
      have h2 := div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) hm₀ (le_max_left m (A-H))
      linarith only [h1,h2, show (H-t)/m = (1/m)*(H-t) by ring]
    · have hen : R.filter (fun r => t ≤ A-Base.size X r) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        exact hLU.not_ge ((hmem r hr).1.trans (hmem r hr).2)
      simp only [layerMass, hen, sum_empty]
      exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)) he
  have h' := sum_moment_le hH (fun r hr => (h r hr).2) hMass 0
  norm_num at h'
  convert h' using 1
  ring

 
theorem stripe_moment {X : ℕ} {R : Finset ℕ} {a e H c m : ℝ}
    (hM : PrimeIntervals X a e) (ha : 0 < a) (he : 0 ≤ e)
    (hR : LargeOdd R) (hH : 0 ≤ H) (hm : a ≤ m)
    (h : ∀ q ∈ R, m ≤ Base.size X q ∧ |Base.size X q - c| ≤ H)
    (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ t ∈ Icc (0:ℝ) H,
      (max m (c-(H-t)) ≤ c+(H-t)) → c+(H-t)-max m (c-(H-t)) ≤ K*(H-t)) :
    (∑ q ∈ R, chenG q * (H-|Base.size X q-c|)^2) ≤
        (K/m)*H^3/3 + e*H^2 := by
  have hg q (hq : q ∈ R) : H-|Base.size X q-c| ∈ Icc (0:ℝ) H := by
    exact ⟨sub_nonneg.mpr (h q hq).2,sub_le_self _ (abs_nonneg _)⟩
  have hm₀ : 0 < m := ha.trans_le hm
  have hMass (t : ℝ) (ht : t ∈ Icc 0 H) :
      layerMass R chenG (fun q => H-|Base.size X q-c|) t ≤ (K/m)*(H-t)+e := by
    let L := max m (c-(H-t))
    let U := c+(H-t)
    have hl : a ≤ L := hm.trans (le_max_left _ _)
    have hmem q (hq : q ∈ R.filter (fun q => t ≤ H-|Base.size X q-c|)) :
        Base.size X q ∈ Icc L U := by
      obtain ⟨hq,htq⟩ := mem_filter.mp hq
      have hdist : |Base.size X q-c| ≤ H-t := by linarith
      obtain ⟨h₁,h₂⟩ := abs_le.mp hdist
      exact ⟨max_le (h q hq).1 (by linarith),by linarith⟩
    rcases le_or_gt L U with hLU|hLU
    · unfold layerMass
      refine (hM.mass_le ha (fun j hj => hR j (mem_filter.mp hj).1) hl hLU hmem).trans ?_
      have hLen := hL t ht hLU
      have h1 := div_le_div_of_nonneg_right hLen (ha.trans_le hl).le
      have h2 := div_le_div_of_nonneg_left (mul_nonneg hK (sub_nonneg.mpr ht.2)) hm₀
        (le_max_left m (c-(H-t)))
      linarith only [h1,h2,show K*(H-t)/m = (K/m)*(H-t) by ring]
    · have hen : R.filter (fun q => t ≤ H-|Base.size X q-c|) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact hLU.not_ge ((hmem q hq).1.trans (hmem q hq).2)
      simp only [layerMass, hen, sum_empty]
      exact add_nonneg (mul_nonneg (div_nonneg hK hm₀.le) (sub_nonneg.mpr ht.2)) he
  have h' := sum_moment_le hH hg hMass 1
  norm_num at h'
  exact h'

end
end Chen1715.Cost

end PartCostLayer

section PartCostResidual

open Finset Filter Real ChenCore BuchstabSwitching TwinSwitch.Sieve
open scoped Topology

namespace Chen1715.Cost

noncomputable section

theorem sift_mem_spec {p : ℕ} {z : ℝ} (hp : p ∈ siftPrimes 2 1 z) :
    p.Prime ∧ 2 < p ∧ (p : ℝ) < z := by
  have hm := Finset.mem_filter.mp hp
  exact ⟨hm.2.1, hm.2.2.1, Nat.lt_ceil.mp (Finset.mem_range.mp hm.1)⟩

theorem chen_density_range {p : ℕ} (hp : 2 < p) :
    0 ≤ chenG p ∧ chenG p < 1 := by
  have h₃ : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  rw [chenG, ite_eq_left hp]
  exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

set_option maxHeartbeats 3000000 in
 
theorem WMinus_le_uniform {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ z : ℝ in atTop, ∀ D a : ℝ, 0 < D →
      a ≤ z^θ → 2 ≤ log D / log z → log D / log z ≤ 4 →
      let P := (siftPrimes 2 1 z).filter (fun p : ℕ => a ≤ (p : ℝ))
      WMinus chenG D P ≤ (buchstabf cBuchstab (log D / log z) + η) * sieveV chenG P := by
  obtain ⟨K,hK⟩ := exists_even_truncation (show 0 < η / 2 by positivity)
  let e : ℝ := η / (2 * (K + 1))
  let θ : ℝ := (1 / 3 : ℝ)^K
  have he : 0 < e := by dsimp [e]; positivity
  have hbound : ∀ᶠ z : ℝ in atTop, ∀ k ∈ range K, ∀ D : ℝ, 0 < D →
      2 ≤ log D / log z → log D / log z ≤ 4 →
      fHat (2 * (k + 1)) (log D / log z) - e ≤
        T_sum chenG (2 * (k + 1)) D (siftPrimes 2 1 z) /
          sieveV chenG (siftPrimes 2 1 z) :=
    (eventually_all_finset (I := range K)).mpr (fun k _ => evenBoundaryLower k e he)
  refine ⟨θ, by dsimp [θ]; positivity, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with z hbound hz
  intro D a hD ha hs₂ hs₄ P
  let s := log D / log z
  let Q := siftPrimes 2 1 z
  have hP (p : ℕ) (hp : p ∈ P) := sift_mem_spec (Finset.mem_filter.mp hp).1
  have hV : 0 < sieveV chenG P := sieveV_pos fun p hp => (chen_density_range (hP p hp).2.1).2
  have hl : (2 : ℝ) * log z ≤ log D := (le_div_iff₀ (log_pos hz)).mp hs₂
  have hsq : z^2 ≤ D := by
    apply (log_le_log_iff (by positivity : 0 < z^2) hD).mp
    simpa only [log_pow, Nat.cast_ofNat] using hl
  have hzD : z ≤ D := by nlinarith
  have hzd : z ≤ D / z := (le_div_iff₀ (zero_lt_one.trans hz)).mpr (by simpa only [pow_two] using hsq)
  have hrow (k : ℕ) (hk : k ∈ range K) :
      fHat (2 * (k + 1)) s - e ≤
        T_sum chenG (2 * (k + 1)) D P / sieveV chenG P := by
    have hk' : k + 1 ≤ K := mem_range.mp hk
    have hmod : Nat.mod (2 * (k+1)) 2 = 0 := Nat.mul_mod_right _ _
    have hhalf : 2 * (k+1) / 2 = k+1 := by omega
    have hpow : θ ≤ (1 / 3 : ℝ)^(k+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'
    have hcut : a ≤ u_bjs (2 * (k+1)) D z := by
      change a ≤ (if Nat.mod (2 * (k+1)) 2 = 0 then
        (D / z)^((1 / 3 : ℝ)^(2 * (k+1) / 2)) else D^((1 / 3 : ℝ)^((2 * (k+1) + 1) / 2)))
      rw [if_pos hmod, hhalf]
      exact ha.trans ((rpow_le_rpow_of_exponent_le hz.le hpow).trans
        (rpow_le_rpow (zero_lt_one.trans hz).le hzd (by positivity)))
    have heq := boundary_presieve_normalized chenG (P := Q) (n := 2 * (k+1))
      (by omega) hz hzD (fun p hp => (sift_mem_spec hp).1.pos)
      (fun _ hp => (sift_mem_spec hp).2.2)
      (fun _ hp => (chen_density_range (sift_mem_spec hp).2.1).2) hcut
    change T_sum chenG (2 * (k+1)) D P / sieveV chenG P = _ at heq
    rw [heq]
    exact hbound k hk D hD hs₂ hs₄
  have hsum := Finset.sum_le_sum fun k hk => (le_div_iff₀ hV).mp (hrow k hk)
  rw [← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have heK : (K : ℝ) * e ≤ η / 2 := by
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < 2 * ((K : ℝ) + 1) by positivity)]
    linarith
  have hcompare : 1 - (buchstabf cBuchstab s + η) ≤
      (∑ k ∈ range K, fHat (2 * (k+1)) s) - (K : ℝ) * e := by
    linarith only [hK s hs₂, heK]
  have hu := WMinus_le_of_even_boundaries K
    (fun p hp => (hP p hp).1.pos)
    (fun p hp => ⟨(chen_density_range (hP p hp).2.1).1,(chen_density_range (hP p hp).2.1).2.le⟩)
    ((mul_le_mul_of_nonneg_right hcompare hV.le).trans hsum)
  convert hu using 1
  ring

theorem buchstabf_le_slack {s h w : ℝ} (hs : 2 ≤ s) (hs₄ : s ≤ 4) (hslack : s ≤ 2 + h / w) :
    buchstabf cBuchstab s ≤ exp eulerMascheroniConstant * (h / w) := by
  have hlog : log (s - 1) ≤ h / w := by
    have h := log_le_sub_one_of_pos (show 0 < s-1 by linarith)
    linarith
  have hlog₀ : 0 ≤ log (s-1) := log_nonneg (by linarith)
  rw [buchstabf_eq_on_2_4 cBuchstab hs hs₄, cBuchstab]
  calc
    2 * exp eulerMascheroniConstant * log (s-1) / s ≤
        2 * exp eulerMascheroniConstant * log (s-1) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    _ = exp eulerMascheroniConstant * log (s-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (exp_pos _).le

end
end Chen1715.Cost

end PartCostResidual

section PartCostNormalize

namespace Chen1715.Cost

open Finset Filter Set Real ChenCore BuchstabSwitching TwinSwitch.Sieve
open scoped Topology Classical

noncomputable section

def slack (X r : ℕ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  Base.dMark - Base.size X r - (∑ q ∈ S, Base.size X q) - 3 * Base.size X p

theorem size_le_dyad {X p : ℕ} (hX : 1 < (X:ℝ)) (hp : 0 < p) :
    Base.size X p ≤ Base.dyad X p := by
  have h : (p : ℝ) < (2 : ℝ)^(Nat.log 2 p + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) p
  have hl := log_le_log (Nat.cast_pos.mpr hp) h.le
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hl
  exact div_le_div_of_nonneg_right hl (log_pos hX).le

theorem size_mono {X p q : ℕ} (hX : 1 < (X:ℝ)) (hp : 0 < p) (hpq : p ≤ q) :
    Base.size X p ≤ Base.size X q :=
  div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpq)) (log_pos hX).le

theorem rpow_size {X p : ℕ} (hX : 1 < (X:ℝ)) (hp : 0 < p) :
    (X:ℝ)^(Base.size X p) = p := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hX), Base.size]
  have hLog := (Real.log_pos hX).ne'
  rw [mul_comm, div_mul_cancel₀ _ hLog, exp_log (Nat.cast_pos.mpr hp)]

theorem sift_mem_iff {z : ℝ} {p : ℕ} :
    p ∈ siftPrimes 2 1 z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  refine ⟨sift_mem_spec, ?_⟩
  rintro ⟨hp,hp₂,hz⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hz),hp,hp₂,?_⟩
  simp only [mul_one]
  exact fun hd => hp₂.not_ge (Nat.le_of_dvd (by decide) hd)

theorem large_mem_iff {X p : ℕ} {u z : ℝ} :
    p ∈ largePrimes X u z ↔ p.Prime ∧ 2 < p ∧ (X:ℝ)^u ≤ (p:ℝ) ∧ (p:ℝ) < z := by
  rw [largePrimes, mem_filter, sift_mem_iff]
  tauto

theorem large_filter_lt {X p : ℕ} {u z : ℝ} (hp : (p:ℝ) ≤ z) :
    (largePrimes X u z).filter (fun q => q < p) = largePrimes X u p := by
  ext q
  simp only [mem_filter,large_mem_iff]
  exact ⟨fun ⟨⟨hQ,h₂,h₃,h₄⟩,hlt⟩ => ⟨hQ,h₂,h₃,Nat.cast_lt.mpr hlt⟩,
    fun ⟨hQ,h₂,h₃,h₄⟩ => ⟨⟨hQ,h₂,h₃,h₄.trans_le hp⟩,Nat.cast_lt.mp h₄⟩⟩

theorem sieveV_large_ratio {X : ℕ} {u a b : ℝ} (ha : (X:ℝ)^u ≤ a)
    (hab : a ≤ b) :
    sieveV chenG (largePrimes X u a) / sieveV chenG (largePrimes X u b) =
      sieveV chenG (siftPrimes 2 1 a) / sieveV chenG (siftPrimes 2 1 b) := by
  have hcomp (z : ℝ) (hz : (X:ℝ)^u ≤ z) :
      sieveV chenG (siftPrimes 2 1 z) =
        sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) * sieveV chenG (largePrimes X u z) := by
    have hF : (siftPrimes 2 1 z).filter (fun p : ℕ => (p:ℝ) < (X:ℝ)^u) =
        siftPrimes 2 1 ((X:ℝ)^u) := by
      ext p
      simp only [mem_filter,sift_mem_iff]
      exact ⟨fun ⟨⟨hpp,h2,_⟩,hl⟩ => ⟨hpp,h2,hl⟩, fun ⟨hpp,h2,hl⟩ =>
        ⟨⟨hpp,h2,hl.trans_le hz⟩,hl⟩⟩
    unfold largePrimes sieveV
    rw [← hF, ← Finset.prod_filter_mul_prod_filter_not (siftPrimes 2 1 z)
      (fun p : ℕ => (p:ℝ) < (X:ℝ)^u)]
    simp only [not_lt]
  have hV₀ : 0 < sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u)) :=
    sieveV_pos fun _ hp => (chen_density_range (sift_mem_spec hp).2.1).2
  rw [hcomp a ha,hcomp b (ha.trans hab),mul_div_mul_left _ _ hV₀.ne']

set_option maxHeartbeats 2000000 in
theorem residual_log_bounds {X r p : ℕ} {S : Finset ℕ} (hX : 1 < (X:ℝ))
    (hr : 0 < r) (hp : 1 < p) (hS : ∀ q ∈ S, 0 < q)
    (hg : Base.costGate X r S p)
    (hs : 2 ≤ log (Base.residual X r S p) / log (p:ℝ)) :
    0 < Base.residual X r S p ∧ 0 < Base.epsCost ∧ Base.epsCost < Base.size X p ∧
      log (Base.residual X r S p) / log (p:ℝ) ≤ 2 + slack X r S p / Base.size X p ∧
      log (Base.residual X r S p) / log (p:ℝ) ≤ 4 := by
  let w := Base.size X p
  let h := slack X r S p
  obtain ⟨hsl,_,_,hpos,_⟩ := hg
  change 0 ≤ h at hsl
  change 0 < (w-Base.epsCost)/3-h at hpos
  have hε : 0 < Base.epsCost := by norm_num [Base.epsCost]
  have hwε : Base.epsCost < w := by linarith
  have hw := hε.trans hwε
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast hp
  have hprod : 0 < ∏ q ∈ S, (q:ℝ) := prod_pos fun q hq => Nat.cast_pos.mpr (hS q hq)
  have hn : 0 < (Base.markLevel X (Nat.log 2 r) : ℝ) := by
    by_contra! hn
    have heq := le_antisymm hn (Nat.cast_nonneg _)
    simp [Base.residual, heq] at hs
    norm_num at hs
  have hD : 0 < Base.residual X r S p := div_pos hn (mul_pos hprod hp₀)
  have hlogD := log_le_log hn (Nat.floor_le
    (rpow_nonneg (zero_lt_one.trans hX).le (Base.dMark - Base.dyad X r)))
  change log (Base.markLevel X (Nat.log 2 r):ℝ) ≤
    log ((X:ℝ)^(Base.dMark - Base.dyad X r)) at hlogD
  rw [log_rpow (zero_lt_one.trans hX)] at hlogD
  have hLp : log (p:ℝ) = w*log (X:ℝ) := (div_mul_cancel₀ _ (log_pos hX).ne').symm
  have hLs : (∑ q ∈ S, log (q:ℝ)) = (∑ q ∈ S, Base.size X q) * log (X:ℝ) := by
    rw [sum_mul]
    exact sum_congr rfl fun q _ => (div_mul_cancel₀ _ (log_pos hX).ne').symm
  have hlog : log (Base.residual X r S p) ≤ (2*w+h) * log (X:ℝ) := by
    rw [Base.residual, log_div hn.ne' (mul_pos hprod hp₀).ne',
      log_mul hprod.ne' hp₀.ne', log_prod (fun q hq => (Nat.cast_pos.mpr (hS q hq)).ne'),
      hLs, hLp]
    have hdyad := mul_le_mul_of_nonneg_right (size_le_dyad hX hr) (log_pos hX).le
    dsimp [h, slack]
    linarith only [hlogD, hdyad]
  have hh' : h/w ≤ (1:ℝ)/3 := by
    rw [div_le_iff₀ hw]
    linarith
  have hscale : log (Base.residual X r S p) / log (p:ℝ) ≤ 2 + h/w := by
    apply (div_le_iff₀ (log_pos hp₁)).mpr
    rw [hLp]
    refine hlog.trans_eq ?_
    field_simp [hw.ne']
  exact ⟨hD,hε,hwε,hscale,hscale.trans (by linarith only [hh'])⟩

set_option maxHeartbeats 3000000 in
theorem eventually_branch_kernel {e : ℝ} (he : 0 < e) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀, ∀ᶠ X : ℕ in atTop,
      ∀ r ∈ Base.marks X, ∀ p ∈ Base.large X u, ∀ S ⊆ Base.large X u,
      Base.costGate X r S p →
      2 ≤ log (Base.residual X r S p) / log (p:ℝ) →
      max 0 (WMinus chenG (Base.residual X r S p) ((Base.large X u).filter (· < p))) ≤
        Base.z * exp eulerMascheroniConstant *
          (slack X r S p / (Base.size X p)^2 + e) * sieveV chenG (Base.large X u) := by
  let E := exp eulerMascheroniConstant
  let η := e * Base.epsCost * E / 4
  let δ := min (1/4) (e * Base.epsCost/100)
  have hE : 0 < E := exp_pos _
  have hε : 0 < Base.epsCost := by norm_num [Base.epsCost]
  have hz : 0 < Base.z := by norm_num [Base.z]
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ (1:ℝ)/4 := min_le_left _ _
  obtain ⟨θ,hθ,hR⟩ := WMinus_le_uniform hη
  obtain ⟨B,hB,hM⟩ := chen_sieveV_ratio_bounds hδ (by linarith)
  obtain ⟨C,hC⟩ := eventually_atTop.mp hR
  refine ⟨Base.epsCost * θ,mul_pos hε hθ,fun u hu => ?_⟩
  have hTrend := (tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hTrend.eventually (eventually_ge_atTop (max B C))] with X hX hXBC
  have hX' : 1 < (X : ℝ) := by exact_mod_cast hX
  change max B C ≤ (X:ℝ)^Base.epsCost at hXBC
  intro r hr p hp S hSP hg hs
  have hPr := large_mem_iff.mp hr
  have hPp := large_mem_iff.mp hp
  have hS (q : ℕ) (hq : q ∈ S) : 0 < q := (large_mem_iff.mp (hSP hq)).1.pos
  obtain ⟨hD,_,hwε,hs',hs₄⟩ := residual_log_bounds hX' hPr.1.pos
    (by omega : 1 < p) hS hg hs
  let w := Base.size X p
  let h := slack X r S p
  have hw : 0 < w := hε.trans hwε
  have hh : 0 ≤ h := hg.1
  have hhcap : h ≤ (w-Base.epsCost)/3 := le_of_lt (sub_pos.mp hg.2.2.2.1)
  let Z := (X:ℝ)^Base.z
  have hpL : (X:ℝ)^Base.epsCost ≤ (p:ℝ) :=
    (pow_le_iff_le_size hX' hPp.1.pos).mpr hwε.le
  have hcut : (X:ℝ)^u ≤ (p:ℝ)^θ := by
    rw [← rpow_size hX' hPp.1.pos, ← rpow_mul (zero_lt_one.trans hX').le]
    exact rpow_le_rpow_of_exponent_le hX'.le (hu.2.le.trans
      (mul_le_mul_of_nonneg_right hwε.le hθ.le))
  have hW := hC (p:ℝ) (((le_max_right _ _).trans hXBC).trans hpL)
    (Base.residual X r S p) ((X:ℝ)^u) hD hcut hs hs₄
  have hpZ : (p:ℝ) ≤ Z := hPp.2.2.2.le
  rw [show ((Base.large X u).filter (· < p)) = largePrimes X u p from large_filter_lt hpZ]
  have hWP : WMinus chenG (Base.residual X r S p) (largePrimes X u p) ≤
      (E * (h/w) + η) * sieveV chenG (largePrimes X u p) :=
    hW.trans (mul_le_mul_of_nonneg_right
      (by linarith only [buchstabf_le_slack hs hs₄ hs'])
      (sieveV_nonneg fun q hq => (chen_density_range (large_mem_iff.mp hq).2.1).2.le))
  have hV : 0 < sieveV chenG (Base.large X u) :=
    sieveV_pos fun q hq => (chen_density_range (large_mem_iff.mp hq).2.1).2
  have hz_log : log Z / log (p:ℝ) = Base.z / w := by
    dsimp [Z,w,Base.size]
    rw [log_rpow (zero_lt_one.trans hX')]
    have hp₁ : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    field_simp [(log_pos hX').ne', (log_pos hp₁).ne']
  have hVratio := (hM (p:ℝ) Z (((le_max_left _ _).trans hXBC).trans hpL)
    ((((le_max_left _ _).trans hXBC).trans hpL).trans hpZ)).2
  rw [← sieveV_large_ratio hPp.2.2.1 hpZ, hz_log] at hVratio
  have hδscale : (1+δ)/(1-δ) ≤ 1+4*δ := by
    rw [div_le_iff₀ (by linarith : 0 < 1-δ)]
    nlinarith [mul_nonneg hδ.le (show 0 ≤ 1/2-δ by linarith)]
  have hratio : sieveV chenG (largePrimes X u p) ≤
      (1+4*δ)*(Base.z/w)*sieveV chenG (Base.large X u) := by
    change sieveV chenG (largePrimes X u p) ≤ (1+4*δ)*(Base.z/w)*sieveV chenG (largePrimes X u Z)
    have hV' : 0 < sieveV chenG (largePrimes X u Z) := hV
    exact (div_le_iff₀ hV').mp (hVratio.trans (mul_le_mul_of_nonneg_right hδscale (by positivity)))
  have ha : h/w^2 ≤ 1/(3*Base.epsCost) := by
    have h₁ : h/w ≤ (1:ℝ)/3 := (div_le_iff₀ hw).mpr (by linarith)
    calc
      h/w^2 = (h/w)/w := by field_simp [hw.ne']
      _ ≤ ((1:ℝ)/3)/w := div_le_div_of_nonneg_right h₁ hw.le
      _ ≤ ((1:ℝ)/3)/Base.epsCost := div_le_div_of_nonneg_left (by norm_num) hε hwε.le
      _ = _ := by ring
  have hb : η/(E*w) ≤ e/4 := by
    apply (div_le_iff₀ (mul_pos hE hw)).mpr
    dsimp [η]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwε.le hE.le) he.le
    nlinarith
  have hc : (4*δ)*(h/w^2) ≤ e/2 := by
    have hd : δ ≤ e*Base.epsCost/100 := min_le_right _ _
    calc
      _ ≤ (4*δ)*(1/(3*Base.epsCost)) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ (4*(e*Base.epsCost/100))*(1/(3*Base.epsCost)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by field_simp [hε.ne']; linarith
  have hη' : (1+4*δ)*(η/(E*w)) ≤ e/2 := by
    have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+4*δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show 1+4*δ ≤ 2 by linarith) (show 0 ≤ e/4 by positivity)
    linarith only [h₁,h₂]
  have hcoeff : (E*(h/w)+η)*((1+4*δ)*(Base.z/w)) ≤
      Base.z * E * (h/w^2+e) := by
    rw [show (E*(h/w)+η)*((1+4*δ)*(Base.z/w)) =
      (Base.z*E)*((h/w^2)+(4*δ)*(h/w^2)+(1+4*δ)*(η/(E*w))) by field_simp [hw.ne',hE.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc,hη']) (mul_nonneg hz.le hE.le)
  refine max_le (by positivity) (hWP.trans ?_)
  calc
    _ ≤ (E*(h/w)+η)*((1+4*δ)*(Base.z/w)*sieveV chenG (Base.large X u)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hV.le

end
end Chen1715.Cost

end PartCostNormalize

section PartCostPairs

namespace Chen1715.Cost

open Finset Filter Set Real ChenCore ChenMertens Dyadic2k.RI BuchstabSwitching MeasureTheory
open scoped Classical Topology

noncomputable section

theorem descPrimes_pair {x y : ℕ} (hxy : y < x) :
    descPrimes {x,y} = [x,y] := by
  have hx : ∀ q ∈ ({y} : Finset ℕ), q < x := by
    intro q hq
    rw [mem_singleton.mp hq]
    exact hxy
  rw [descPrimes_insert hx,descPrimes_singleton]

set_option maxHeartbeats 1000000 in
theorem sum_pairs (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    (∑ U ∈ S.powersetCard 2, f U) =
      ∑ y ∈ S, ∑ x ∈ S.filter (fun x => y < x), f {x,y} := by
  let P := (S ×ˢ S).filter (fun xy : ℕ × ℕ => xy.1 < xy.2)
  have hpair : (∑ xy ∈ P, f {xy.2,xy.1}) =
      (∑ U ∈ S.powersetCard 2, f U) := by
    apply sum_bij (fun xy _ => {xy.2,xy.1})
    · intro xy hxy
      obtain ⟨hm,hlt⟩ := mem_filter.mp hxy
      obtain ⟨h₁,h₂⟩ := mem_product.mp hm
      have hsub : ({xy.2,xy.1} : Finset ℕ) ⊆ S := by
        intro q hq
        rcases mem_insert.mp hq with he|he
        · exact he ▸ h₂
        · exact (mem_singleton.mp he) ▸ h₁
      exact mem_powersetCard.mpr ⟨hsub, by rw [card_insert_of_notMem (by simpa using hlt.ne'),Finset.card_singleton]⟩
    · intro xy hxy ab hab he
      have ha := (mem_filter.mp hxy).2
      have hb := (mem_filter.mp hab).2
      have hhe : xy.2 = ab.2 ∨ xy.2 = ab.1 := by
        have h : xy.2 ∈ ({ab.2,ab.1} : Finset ℕ) := he ▸ mem_insert_self _ _
        simpa using h
      have hhe' : ab.2 = xy.2 ∨ ab.2 = xy.1 := by
        have h : ab.2 ∈ ({xy.2,xy.1} : Finset ℕ) := he.symm ▸ mem_insert_self _ _
        simpa using h
      have hmax : xy.2 = ab.2 := by omega
      have hmin : xy.1 = ab.2 ∨ xy.1 = ab.1 := by
        have h : xy.1 ∈ ({ab.2,ab.1} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self _)
        simpa using h
      exact Prod.ext (by omega) hmax
    · intro U hU
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
      have ha : a ∈ S := hsub (mem_insert_self ..)
      have hb : b ∈ S := hsub (mem_insert_of_mem (mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with h|h
      · exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩, Finset.pair_comm b a⟩
      · exact ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,h⟩,rfl⟩
    · intro xy _
      rfl
  rw [← hpair, show (∑ xy ∈ P, f {xy.2,xy.1}) =
      ∑ xy ∈ S ×ˢ S, if xy.1 < xy.2 then f {xy.2,xy.1} else 0 from sum_filter ..,
    sum_product]
  simp only [sum_filter]

private theorem inverse_square_integral {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    (∫ x in l..r, (1/x)*(1/x)) = 1/l-1/r := by
  have hd (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt (fun t : ℝ => -(t⁻¹)) ((1/x)*(1/x)) x := by
    have hx₀ := (hl.trans_le hx.1).ne'
    convert (hasDerivAt_inv hx₀).neg using 1
    rw [neg_neg, one_div, ← inv_pow, pow_two]
  have hc₁ : ContinuousOn (fun x : ℝ => 1/x) (Icc l r) :=
    continuousOn_const.div continuousOn_id (fun _ hx => (hl.trans_le hx.1).ne')
  have hc := hc₁.mul hc₁
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by rwa [uIcc_of_le hlr] at hx))
    (hc.intervalIntegrable_of_Icc hlr)
  simpa only [one_div, neg_sub_neg] using h

set_option maxHeartbeats 2000000 in
theorem eventually_weighted_cheng {l r e : ℝ} (hl : 0<l) (hr : l≤r) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, LargeOdd S →
      (∀ p ∈ S, Base.size X p ∈ Icc l r) →
      (∑ p ∈ S, chenG p / Base.size X p) ≤ 1/l-1/r+e := by
  let d := e*l*l/2
  have hd : 0<d := by dsimp [d]; positivity
  have hr' : l < r+d := hr.trans_lt (lt_add_of_pos_right _ hd)
  have hG : ContinuousOn (fun x : ℝ × ℝ => (1:ℝ)/x.2) (({0} : Set ℝ) ×ˢ Icc l (r+d)) :=
    continuousOn_const.div continuousOn_snd (fun _ hx => (hl.trans_le hx.2.1).ne')
  obtain ⟨N,hN⟩ := primeBin_weighted_sum_uniform hl hr' (G := fun _ x => 1/x) isCompact_singleton hG 0 _ (half_pos he)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ)] with X hXN hX S hS hmem
  have hX' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hs : S ⊆ primeBin X l (r+d) := by
    intro p hp
    obtain ⟨hlo,hhi⟩ := hmem p hp
    have hp' := (hS p hp).1
    exact mem_primeBin_iff.mpr ⟨hp',(pow_le_iff_le_size hX' hp'.pos).mpr hlo,
      (lt_pow_iff_size_lt hX' hp'.pos).mpr (hhi.trans_lt (lt_add_of_pos_right _ hd))⟩
  have hb := (abs_le.mp (hN X 1 ∅ 0 (mem_singleton 0) hXN (by decide)
    (by simpa using hX.trans' (by decide : 1≤2)) (by simp)).1).2
  change (∑ p ∈ primeBin X l (r+d), (1/((p:ℝ)-1)) * (1/Base.size X p)) -
    (∫ x in l..(r+d), (1/x)*(1/x)) ≤ e/2 at hb
  rw [inverse_square_integral hl hr'.le] at hb
  have hpaper : 1/r - 1/(r+d) ≤ e/2 := by
    have hrr := hl.trans_le hr
    rw [show (1:ℝ)/r-1/(r+d) = d/(r*(r+d)) by field_simp [hrr.ne', (by positivity : 0 < r+d).ne']; ring]
    apply (div_le_iff₀ (mul_pos hrr (by positivity))).mpr
    have h1 := mul_le_mul hr (hr.trans (le_add_of_nonneg_right hd.le)) hl.le hrr.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ e/2 by positivity)
    dsimp [d] at *
    linarith only [h2,show e*l*l/2 = (e/2)*(l*l) by ring]
  calc
    (∑ p ∈ S, chenG p / Base.size X p) =
      ∑ p ∈ S, (1/((p:ℝ)-1)) * (1/Base.size X p) := by
        apply sum_congr rfl
        intro p hp
        rw [chenG, ite_eq_left (hS p hp).2]
        ring
    _ ≤ ∑ p ∈ primeBin X l (r+d), (1/((p:ℝ)-1)) * (1/Base.size X p) := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro p hp _
      have hpPrime := (mem_primeBin_iff.mp hp).1
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
      have hh : 0 ≤ Base.size X p := by
        have h := (mem_primeBin_iff.mp hp).2.1
        exact (hl.trans_le ((pow_le_iff_le_size hX' hpPrime.pos).mp h)).le
      exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one hh)
    _ ≤ _ := by linarith only [hb,hpaper]

end
end Chen1715.Cost

end PartCostPairs
