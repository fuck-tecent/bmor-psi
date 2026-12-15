import Conjectures.Goldbach.Ogp01Maass.SieveRho
import Conjectures.Goldbach.Ogp01Maass.SieveVariable
import Conjectures.Goldbach.Ogp01Maass.SieveCost

open Finset Filter
namespace MaassReduction
namespace Sift

lemma main_bound {X ε : ℝ} (he : 0 < ε)
    (hy1 : 1 ≤ Real.log (Real.log X)) {P : Finset ℕ} {n : ℕ}
    (hr : ∀ p ∈ P, 0 ≤ rho n p ∧ rho n p ≤ 1)
    (hl : (1 - ε/2) * Real.log (Real.log X) ≤ P.sum (rho n))
    (hu : P.sum (rho n) ≤ 2 * Real.log (Real.log X)) :
    (∏ p ∈ P, (1 - rho n p)) + ((P.sum (rho n)) ^ (2*sieveOrder X+1)) /
      (Nat.factorial (2*sieveOrder X+1) : ℝ) ≤
        2 * Real.exp (Real.log (Real.log X)*(-1+ε/2)) := by
  let y := Real.log (Real.log X)
  change 1 ≤ y at hy1
  change (1-ε/2)*y ≤ P.sum (rho n) at hl
  have hy0 : 0 < y := by linarith
  have he' : Real.exp (-y) ≤ Real.exp (y*(-1+ε/2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : (∏ p ∈ P, (1 - rho n p)) ≤ Real.exp (y*(-1+ε/2)) := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (-rho n p) := by
        refine prod_le_prod₀ (fun p hi => sub_nonneg.mpr (hr p hi).2) ?_
        intro p _
        linarith only [Real.add_one_le_exp (-rho n p)]
      _ = Real.exp (-(P.sum (rho n))) := by rw [← Real.exp_sum, sum_neg_distrib]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfac := sieve_factorial (k := 2*sieveOrder X + 1) hy1
    (sum_nonneg fun p hi => (hr p hi).1) hu (by
      push_cast
      have hceil : 16*y ≤ (sieveOrder X:ℝ) := Nat.le_ceil _
      change 32 * y ≤ _
      linarith)
  rw [two_mul (Real.exp _)]
  exact add_le_add hprod (hfac.trans he')

lemma budget {X ε A : ℝ} (he : 0 < ε) (hx : 1 < X)
    (hy : 1 ≤ Real.log (Real.log X)) (hc : (4*A+1)/(ε/2) ≤ Real.log (Real.log X)) :
    A*(2*X) * (2 * Real.exp (Real.log (Real.log X)*(-1+ε/2))) +
      X * Real.exp (-Real.log (Real.log X)) ≤ X * Real.log X ^ (-1+ε) := by
  let y := Real.log (Real.log X)
  have hb := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  change 1 ≤ y at hy
  change (4*A+1)/(ε/2) ≤ y at hc
  have hy0 : 0 < y := by linarith
  have he' : Real.exp (-y) ≤ Real.exp (y*(-1+ε/2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.rpow_def_of_pos hb]
  have hc' : 4*A+1 ≤ Real.exp (y*(ε/2)) :=
    (div_le_iff₀ (by positivity : 0 < ε/2) |>.mp hc).trans
      (by linarith only [Real.add_one_le_exp (y*(ε/2))])
  refine (add_le_add_right (mul_le_mul_of_nonneg_left he' hx0.le) _).trans ?_
  calc
    _ = X * ((4*A+1) * Real.exp (y*(-1+ε/2))) := by unfold y; ring
    _ ≤ X * (Real.exp (y*(ε/2)) * Real.exp (y*(-1+ε/2))) := by gcongr
    _ = X * Real.exp (y*(-1+ε)) := by rw [← Real.exp_add]; congr 2; ring

end Sift

set_option maxHeartbeats 800000 in
theorem new_sieve {N : ℕ} {a : ℕ → ℂ} (hN : 0 < N)
    (hs : MaassMode.LinearSecond a) (hap : SmoothAP N a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
    ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => tags (pool X) ((n:ℤ)+h).toNat = 0 ∧ 0 < (n:ℤ)+h),
      ‖a n‖^2 ≤ X * Real.log X ^ (-1+ε) := by
  obtain ⟨A,_,hlin⟩ := hs
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually_ge_atTop 1000000,
    ht.eventually_ge_atTop ((4*A+1)/(ε/2)),
    ht.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1),
    hap, Sift.density hN he] with X hx hy hc hsq ha hd h hh hhX
  let y := Real.log (Real.log X)
  have hb := Real.log_pos hx
  have hx0 := zero_lt_one.trans hx
  change 1000000 ≤ y at hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  change 1 ≤ Real.exp y / y^2 at hsq
  rw [le_div_iff₀ (by positivity), one_mul, show Real.exp y = Real.log X from Real.exp_log hb] at hsq
  obtain ⟨W,hw,hm,hu,hAP⟩ := ha
  let P := sievePrimes N X h
  let T := Icc 1 ⌊2*X⌋₊
  have hP : P ⊆ pool X := filter_subset _ _
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬p ∣ N ∧ ¬(p:ℤ) ∣ h :=
    ⟨(pool_mem (hP hp)).1,(mem_filter.mp hp).2⟩
  have hr (n : ℕ) (_ : n ∈ T) (p : ℕ) (hi : p ∈ P) :
      0 ≤ Sift.rho n p ∧ Sift.rho n p ≤ 1 := Sift.rho_bounds n p (hp p hi).1
  have hsum : T.sum W ≤ A * (2*X) := by
    refine (sum_le_sum fun n _ => hu n).trans (hlin _ (by positivity) T ?_)
    intro n hn
    exact ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))⟩
  refine (unmarked_upper hx0.le hP hw hm).trans (le_trans ?_
    ((add_le_add (mul_le_mul_of_nonneg_right hsum (by positivity :
      0 ≤ 2 * Real.exp (y*(-1+ε/2)))) (Sift.count_cost hx hy hsq hP)).trans
        (Sift.budget he hx hy1 hc)))
  refine Sift.variable_sieve (fun n _ => hw n) hr ?_ ?_
  · intro n hn
    exact Sift.main_bound he hy1 (hr n hn) (hd h hh hhX n hn).1 (hd h hh hhX n hn).2
  intro J hJ hcard
  refine Sift.ap_average (fun p hi => (hp p (hJ hi)).1) (fun p hi => (hp p (hJ hi)).2.2) ?_
  have hpos : 0 < ∏ p ∈ J, p := prod_pos (fun p hi => (hp p (hJ hi)).1.pos)
  have hcop : (∏ p ∈ J, p).Coprime N := Nat.coprime_prod_left_iff.mpr fun p hi =>
    (hp p (hJ hi)).1.coprime_iff_not_dvd.mpr (hp p (hJ hi)).2.1
  exact hAP _ hpos hcop (by rw [Nat.cast_prod]
                            exact (sieve_modulus hx (hJ.trans hP) hcard).trans (Sift.moduli hx hy).1)

end MaassReduction
