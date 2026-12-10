import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail

open Finset MeasureTheory

private theorem smallBudget_totient {N : ℕ} (hN : 0 < N) :
    (N : ℝ) / (N.totient : ℝ) ≤ 5 * (N : ℝ) ^ (1/32 : ℝ) := by
  classical
  let ratio : ℕ → ℝ := fun p => (p : ℝ) / ((p : ℝ) - 1)
  have hP (p : ℕ) (hp : p ∈ N.primeFactors) : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hr (p : ℕ) (hp : p ∈ N.primeFactors) : 0 ≤ ratio p := by
    exact div_nonneg (by positivity) (by linarith [hP p hp])
  have heq : (N : ℝ) / (N.totient : ℝ) = ∏ p ∈ N.primeFactors, ratio p := by
    have hf : (N.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hN).ne'
    have hd : (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
      exact prod_ne_zero_iff.mpr (fun p hp => by linarith [hP p hp])
    dsimp only [ratio]
    rw [prod_div_distrib, div_eq_div_iff hf hd]
    have hs : (∏ p ∈ N.primeFactors, ((p : ℝ) - 1)) =
        ∏ p ∈ N.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    rw [hs, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.mul_comm (∏ p ∈ N.primeFactors, p), Nat.totient_mul_prod_primeFactors]
  let low := N.primeFactors.filter (· < 13)
  let high := N.primeFactors.filter (fun p => ¬ p < 13)
  let small : Finset ℕ := {2, 3, 5, 7, 11}
  have hlow : low ⊆ small := by
    intro p hp
    have hlt := (mem_filter.mp hp).2
    have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    interval_cases p <;> first | decide | norm_num at hprime
  have hlowcap : ∏ p ∈ low, ratio p ≤ 5 := by
    calc
      _ ≤ ∏ p ∈ small, ratio p := by
        apply prod_le_prod_of_subset_of_one_le₀
        · exact hlow
        · exact fun p hp => hr p (mem_filter.mp hp).1
        · intro p hp _
          simp only [small, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [ratio]
      _ ≤ 5 := by norm_num [small, ratio]
  have hhi (p : ℕ) (hp : p ∈ high) : ratio p ≤ (p : ℝ) ^ (1/32 : ℝ) := by
    have hp13 : (13 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt (mem_filter.mp hp).2
    have hb : (p : ℝ) - 1 > 0 := by linarith
    have hrat : ratio p ≤ (13/12 : ℝ) := by
      apply (div_le_iff₀ hb).mpr
      linarith
    apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ p)]
    norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (32 : ℝ) ≠ 0),
      Real.rpow_one]
    exact (pow_le_pow_left₀ (hr p (mem_filter.mp hp).1) hrat 32).trans
      ((show (13/12 : ℝ)^32 ≤ 13 by norm_num).trans hp13)
  have hprod : ∏ p ∈ high, p ≤ N := by
    apply Nat.le_of_dvd hN
    exact (Finset.prod_dvd_prod_of_subset high N.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N)
  have hhighcap : ∏ p ∈ high, ratio p ≤ (N : ℝ) ^ (1/32 : ℝ) := by
    calc
      _ ≤ ∏ p ∈ high, (p : ℝ) ^ (1/32 : ℝ) :=
        prod_le_prod₀ (fun p hp => hr p (mem_filter.mp hp).1) hhi
      _ = (∏ p ∈ high, (p : ℝ)) ^ (1/32 : ℝ) :=
        Real.finsetProd_rpow high (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) _
      _ ≤ _ := Real.rpow_le_rpow (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
        (by have h := Nat.cast_le (α := ℝ).mpr hprod; simpa only [Nat.cast_prod] using h) (by norm_num)
  rw [heq, ← prod_filter_mul_prod_filter_not N.primeFactors (· < 13) ratio]
  exact mul_le_mul hlowcap hhighcap (prod_nonneg (fun p hp => hr p (mem_filter.mp hp).1)) (by norm_num)

private theorem smallBudget_exp : Real.exp 20 ≤ 500000000 := by
  rw [show (20 : ℝ) = 20 * 1 by ring, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 20).trans (by norm_num)

private theorem smallBudget_twenty : (20 : ℝ) ^ (-2-2*(1/32 : ℝ)) ≤ 1/440 := by
  have h : (11/10 : ℝ) ≤ (20 : ℝ) ^ (1/16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 20)]
    norm_num
  rw [show (-2-2*(1/32 : ℝ)) = -(2+1/16) by norm_num, Real.rpow_neg (by norm_num),
    inv_eq_one_div, Real.rpow_add (by norm_num)]
  norm_num only [Real.rpow_two]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

private theorem smallBudget_power {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    (70000000000000000 : ℝ) ≤ (N : ℝ) ^ (29/32 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N),
    show (29/32 : ℝ) * ((32 : ℕ) : ℝ) = ((29 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (show (70000000000000000 : ℝ)^32 ≤ (4000000000000000000 : ℝ)^29 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN) 29)

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorActualBudget : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let η : ℝ := 1/32
      let mass := fun (q : ℕ) [NeZero q] =>
        ∫ p : ℝ × ℝ, ‖W (point η p.1) (point η p.2)*S q (point η p.1) (point η p.2)‖
      let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12)
      (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @mass q ⟨hq⟩) ≤ 1/128) := by
  classical
  intro sinc w W point S N hN η mass Q
  let z : ℝ := (N : ℝ)
  have hz : 0 < z := by dsimp [z]; exact_mod_cast (show 0 < N by omega)
  have hphi : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  let K : ℝ := 8 * 500000000 * (1/440) * 2400^2
  have hmass (q : ℕ) [NeZero q] (h3 : 3 ≤ q) (h12 : q ≤ 12) :
      mass q ≤ K * (q : ℝ) := by
    have ht := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail
      (1/32 : ℝ) (by norm_num) (by norm_num) q h3).2 0 le_rfl
    have hnull : {p : ℝ × ℝ | 0 < |p.1| ∨ 0 < |p.2|} =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]
      have heq : {p : ℝ × ℝ | 0 < |p.1| ∨ 0 < |p.2|}ᶜ = {(0,0)} := by
        ext p
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          not_or, not_lt, abs_nonpos_iff, Prod.ext_iff]
      rw [heq, measure_singleton]
    rw [setIntegral_congr_set hnull, Measure.restrict_univ] at ht
    have hlog : Real.log (2 * (q : ℝ)) ≤ 16/5 := by
      have h3r : (3 : ℝ) ≤ q := by exact_mod_cast h3
      have h12r : (q : ℝ) ≤ 12 := by exact_mod_cast h12
      refine (Real.log_le_log (by positivity) (show 2 * (q : ℝ) ≤ 24 by linarith)).trans ?_
      rw [show (24 : ℝ) = 3 * 2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      linarith [(abs_le.mp Real.log_three_near_10).2, Real.log_two_lt_d9]
    have hlog0 : 0 ≤ Real.log (2 * (q : ℝ)) := by
      apply Real.log_nonneg
      have : (3 : ℝ) ≤ q := by exact_mod_cast h3
      linarith
    let a : ℝ := 2+5*(3/2-(1/32 : ℝ))+(3/(2*(1/32 : ℝ))-1)*(4+Real.log (2*(q : ℝ))/2)
    let b : ℝ := (3/(2*(1/32 : ℝ))-1)/4
    let B : ℝ := a/(5/4) + (5*a+b)*(1/(5/4)^2) +
      (4*a+5*b)*(2/(5/4)^3) + 4*b*(6/(5/4)^4)
    have hB : 0 ≤ B := by dsimp [B, a, b]; linarith
    have hB' : B ≤ 2400 := by dsimp [B, a, b]; linarith
    have hmass' : mass q ≤ 8 * Real.exp 20 * (20 : ℝ)^(-2-2*(1/32 : ℝ)) *
        (q : ℝ) * B * B := by
      dsimp only [B, a, b]
      simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one, zero_div, zero_pow
        (show 2 ≠ 0 by decide), zero_pow (show 3 ≠ 0 by decide), zero_add] using ht
    refine hmass'.trans ?_
    calc
      _ ≤ 8 * 500000000 * (1/440 : ℝ) * (q : ℝ) * 2400 * 2400 := by
        gcongr
        · exact smallBudget_exp
        · exact smallBudget_twenty
      _ = K * (q : ℝ) := by unfold K; ring
  have hsum : (∑ q ∈ Q, if hq : q = 0 then 0 else @mass q ⟨hq⟩) ≤ K * 75 := by
    calc
      _ ≤ ∑ q ∈ Q, K * (q : ℝ) := by
        apply sum_le_sum
        intro q hq
        have hb := (mem_filter.mp hq).2
        simpa only [dite_eq_right (by omega : q ≠ 0)] using @hmass q ⟨by omega⟩ hb.1 hb.2
      _ ≤ ∑ q ∈ Icc (3 : ℕ) 12, K * (q : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          exact mem_Icc.mpr (mem_filter.mp hq).2
        · intro q hq _
          dsimp [K]
          positivity
      _ = K * 75 := by
        rw [← mul_sum]
        congr 1
        rw [← Nat.cast_sum]
        exact_mod_cast (show (∑ q ∈ Icc (3 : ℕ) 12, q) = 75 by decide)
  have hratio : z / (N.totient : ℝ) ≤ 5 * z ^ (1/32 : ℝ) :=
    smallBudget_totient (by omega)
  have hscale : z ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi)^2) ≤
      5 / (36 * z ^ (29/32 : ℝ)) := by
    have hp : (36 : ℝ) ≤ (2 * Real.pi)^2 := by nlinarith [Real.pi_gt_three]
    calc
      _ = (z / (N.totient : ℝ)) * (z ^ (2 * η - 1) / (2 * Real.pi)^2) := by
        rw [Real.rpow_sub hz, Real.rpow_one]
        field_simp [hz.ne', hphi.ne', Real.pi_ne_zero]
      _ ≤ (5 * z ^ (1/32 : ℝ)) * (z ^ (2 * η - 1) / 36) := by
        exact mul_le_mul hratio (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp)
          (by positivity) (by positivity)
      _ = 5 / (36 * z ^ (29/32 : ℝ)) := by
        rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hz]
        rw [show (1/32 : ℝ) + (2 * η - 1) = -(29/32) by dsimp [η]; norm_num,
          Real.rpow_neg hz.le]
        field_simp [Real.rpow_pos_of_pos hz _ |>.ne']
  calc
    _ ≤ (5 / (36 * z ^ (29/32 : ℝ))) * (K * 75) := by
      exact mul_le_mul hscale hsum (sum_nonneg (by
        intro q hq
        split
        · exact le_rfl
        · exact integral_nonneg (fun _ => norm_nonneg _))) (by positivity)
    _ ≤ (5 / (36 * 70000000000000000)) * (K * 75) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [K]; positivity)
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_left (smallBudget_power hN) (by norm_num)
    _ ≤ 1/128 := by norm_num [K]
