import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Rankin
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset Filter Topology MeasureTheory Real ErdosStraus.PrimeEstimates.Mertens
open scoped Classical
noncomputable section
namespace SmoothCOne


lemma factors_sum {N : ℕ} (hN : 0 < N) {L a : ℝ} (hL : 0 < L) (eL : log N = L)
    (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    ∑ p ∈ N.primeFactors, (p:ℝ)^(a-1) ≤ L^a*(primeReciprocalSum ⌊L⌋₊+2) := by
  let S : Finset ℕ := N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L)
  have hs : S ⊆ primesUpTo ⌊L⌋₊ := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_primesUpTo.mpr ⟨(Nat.mem_primeFactors.mp h1).1,Nat.le_floor h2⟩
  have hc := card_pf hN
  rw [eL] at hc
  calc
    _ ≤ ∑ p ∈ N.primeFactors,
        ((if (p:ℝ) ≤ L then L^a*(1/(p:ℝ)) else 0) + L^a/L) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
      split_ifs with h
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [Real.rpow_sub_one hp0.ne',← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hp0.le h ha) hp0.le
      · rw [zero_add,← Real.rpow_sub_one hL.ne']
        exact Real.rpow_le_rpow_of_nonpos hL (le_of_not_ge h) (by linarith)
    _ = L^a*(∑ p ∈ S, 1/(p:ℝ)) + (N.primeFactors.card:ℝ)*(L^a/L) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    _ ≤ L^a*(primeReciprocalSum ⌊L⌋₊) + 2*L*(L^a/L) := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_right hc (by positivity))
      unfold primeReciprocalSum
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = _ := by field_simp

lemma root_log {l : ℝ} (hl : 0 < l) (hh : 1000 ≤ log l) :
    80*log l ≤ √l := by
  have hi := Real.pow_div_factorial_le_exp (log l/2) (by linarith) 2
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hl,show log l*(1/2)=log l/2 by ring]
  norm_num [Nat.factorial] at hi
  nlinarith

lemma prime_budget :
    ∀ᶠ l : ℝ in atTop, 4*√l*(primeReciprocalSum ⌊exp l⌋₊+2) ≤ l/10 := by
  obtain ⟨C,hC,h⟩ := mertensSecond
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1000),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (mertensSecondConstant+C+2))]
    with l hl hh h3
  have hp : 0 < l := by linarith
  have hx : 2 ≤ exp l := by linarith [Real.add_one_le_exp l]
  have h1 := (abs_le.mp (h _ hx)).2
  rw [Real.log_exp] at h1
  have hc : C/l ≤ C := div_le_self hC.le (by linarith)
  have hr := root_log hp hh
  calc
    _ ≤ 4*√l*(√l/40) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      rw [show 4*√l*(√l/40) = (√l)^2/10 by ring,Real.sq_sqrt hp.le]

lemma rare_eventual : ∀ᶠ l : ℝ in atTop, ∀ N : ℕ, 0 < N → log N = exp l →
    Rare N (Kcut l) (scaleH l) := by
  filter_upwards [prime_budget,eventually_gt_atTop (1:ℝ)] with l h hl
  intro N hN eL
  have hp : 0 < l := by linarith
  refine rare_rank hN (exp_pos _) (shift_nn hl.le) (shift_le hp) (exp_pos _)
    (pow_Kcut hl).le ?_
  have hi := factors_sum hN (exp_pos _) eL (shift_nn hl.le) (shift_le hp)
  rw [pow_shift l hp] at hi
  change exp (4*∑ p ∈ N.primeFactors, (p:ℝ)^(shift l-1)) ≤ exp (l/200)^20
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  rw [mul_assoc] at h
  linarith only [h,hi]

end SmoothCOne
