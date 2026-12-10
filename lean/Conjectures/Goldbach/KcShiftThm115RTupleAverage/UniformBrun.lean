import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TupleBV
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairScale
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Mert

open Finset Filter KcShiftP71.TypeI

namespace KcShiftTuple

/-- The small-level Brun sieve on a prime cofactor interval, with arbitrary
logarithmic saving and a constant independent of the coefficients. -/
theorem uniform_brun (r : ℕ) {κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ (N : ℤ) (a : Fin r → ℕ)
      (P : ℕ), Squarefree P → ∀ lo hi : ℕ, lo ≤ hi → (hi : ℝ) ≤ Y →
      (∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P) →
      (∀ p ∈ P.primeFactors, (p : ℝ) ≤ (Real.log Y)^κ ∧ (roots N a p).card ≤ r) →
      let Q := (Ioc lo hi).filter Nat.Prime
      let E := ∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ)-1))
      |((Q.filter (fun q : ℕ =>
        (∏ i : Fin r, ((a i : ℤ) * q + N)).natAbs.Coprime P)).card : ℝ) - E*Q.card| ≤
        C * Y * Real.log Y ^ (-A) := by
  obtain ⟨M,hM,hMert⟩ := sum_prime_inv_pred_le
  obtain ⟨C,hC,hBV⟩ := tuple_root_ap_error r A hA
  let T := Real.exp 2 * r * (κ+M) + A
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound (inv_pos.mpr hκ)
  refine ⟨4*C+3, by positivity, ?_⟩
  filter_upwards [hBV, brun_cutoff_scale (ζ := 1/2) (by norm_num) hT
      (by norm_num : (0:ℝ) < 9/20), Real.tendsto_log_atTop.eventually hsmall,
      Real.tendsto_log_atTop.eventually ((tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop 2)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
      eventually_gt_atTop (0:ℝ)] with Y hBV hcut hsmall hz2 hL2 hY
  intro N a P hP lo hi hlo hhi hcop hp Q E
  let L := Real.log Y
  let z := L^κ
  let R := ⌈T * Real.log L⌉₊
  have hL : 0 < L := (Real.exp_pos 1).trans_le hL2
  have hll : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL).mpr hL2
  change 2 ≤ z at hz2
  have hz1 : 1 ≤ z := by linarith
  have hlogz : Real.log z = κ * Real.log L := Real.log_rpow hL κ
  have hzpos : 0 < Real.log z := by rw [hlogz]; positivity
  have hpr : P.primeFactors ⊆ (Icc 1 ⌊z⌋₊).filter Nat.Prime := by
    intro p h
    have hpp := Nat.prime_of_mem_primeFactors h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le,Nat.le_floor (hp p h).1⟩,hpp⟩
  let mass := ∑ p ∈ P.primeFactors, ((roots N a p).card : ℝ) / ((p : ℝ)-1)
  have hmass : mass ≤ r*(Real.log (Real.log z)+M) := calc
    mass ≤ ∑ p ∈ P.primeFactors, (r : ℝ) * (1/((p : ℝ)-1)) := by
      apply sum_le_sum
      intro p h
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right (by exact_mod_cast (hp p h).2)
      have := Nat.prime_of_mem_primeFactors h
      exact sub_nonneg.mpr (by exact_mod_cast this.one_le)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg hpr (fun p h _ => ?_)).trans (hMert z hz2)
      exact inv_pred_nonneg (mem_filter.mp h).2
  have hTR := Nat.le_ceil (T * Real.log L)
  change T * Real.log L ≤ (R : ℝ) at hTR
  have hloglog : Real.log (Real.log z)+M ≤ (κ+M)*Real.log L := by
    have h := Real.log_le_sub_one_of_pos hzpos
    rw [hlogz] at h ⊢
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hll)]
  have hR : Real.exp 2 * mass ≤ (R : ℝ)+1 := by
    have h := mul_le_mul_of_nonneg_left
      (hmass.trans (mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg r))) (Real.exp_pos 2).le
    dsimp [T] at hTR
    nlinarith [mul_nonneg hA.le (by linarith : 0 ≤ Real.log L)]
  have hzcut : z ≤ Real.exp (L^(1/2 : ℝ)) := by
    rw [← Real.log_le_iff_le_exp (by positivity : 0 < z), hlogz]
    change ‖Real.log L‖ ≤ κ⁻¹ * ‖L ^ (1/2 : ℝ)‖ at hsmall
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL.le _)] at hsmall
    simpa [← mul_assoc,hκ.ne'] using mul_le_mul_of_nonneg_left hsmall hκ.le
  let D := P.divisors.filter (fun d => d.primeFactors.card ≤ R+1)
  have hsub : D ⊆ Icc 1 ⌊Y^(9/20 : ℝ)⌋₊ := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hs := hP.squarefree_of_dvd hdiv
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,Nat.le_floor ?_⟩
    calc (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
         _ ≤ ∏ _p ∈ d.primeFactors, z := prod_le_prod₀ (by intros; positivity)
               (fun p h => (hp p (Nat.primeFactors_mono hdiv hP.ne_zero h)).1)
         _ ≤ z^(R+1) := by rw [prod_const]; exact pow_le_pow_right₀ hz1 (mem_filter.mp hd).2
         _ ≤ _ := (pow_le_pow_left₀ (by positivity : 0 ≤ z) hzcut (R+1)).trans hcut
  have herr := hBV N a D hsub (fun d hd => by
    have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    exact ⟨hP.squarefree_of_dvd hdiv, fun p h => (hp _ (Nat.primeFactors_mono hdiv hP.ne_zero h)).2⟩)
  have he : Real.exp (-((R : ℝ)+1)) ≤ L ^ (-A) := by
    rw [Real.rpow_def_of_pos hL]
    apply Real.exp_le_exp.mpr
    have hTA : A ≤ T := by dsimp [T]; exact le_add_of_nonneg_left (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hTA (by linarith : 0 ≤ Real.log L)]
  have hQ : (Q.card : ℝ) ≤ Y := by
    have hle := card_filter_le (Ioc lo hi) Nat.Prime
    rw [Nat.card_Ioc] at hle
    exact (by exact_mod_cast (hle.trans (Nat.sub_le _ _)) : (Q.card : ℝ) ≤ hi).trans hhi
  have htr := small_sieve_remainder N a hP hlo hY.le hhi hcop R hR
  have heQ := mul_le_mul he hQ (Nat.cast_nonneg _) (Real.rpow_nonneg hL.le _)
  change _ ≤ 4 * _ + 3 * Real.exp (-((R : ℝ)+1)) * Q.card at htr
  change _ ≤ (4*C+3)*Y*L^(-A)
  linarith only [htr, herr, heQ]

end KcShiftTuple
