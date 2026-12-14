import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridDefs

/-! A weighted prime sum from Legendre's formula for the factorial. -/
noncomputable section
namespace PreGcd
open Finset Real Filter

private theorem prime_log_sum_factorial (z : ℕ) :
    (∑ p ∈ primesTo z, (z.factorial.factorization p:ℝ) * Real.log p) ≤
      (z:ℝ) * Real.log z := by
  have hsub : primesTo z ⊆ z.factorial.primeFactors := by
    intro p hp
    obtain ⟨hb,hprime⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos (mem_Icc.mp hb).2,
      Nat.factorial_ne_zero z⟩
  have hprod : (z.factorial:ℝ) =
      ∏ p ∈ z.factorial.primeFactors, (p:ℝ) ^ z.factorial.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero z)
  calc
    _ ≤ ∑ p ∈ z.factorial.primeFactors, (z.factorial.factorization p:ℝ) * Real.log p := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      exact mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ = Real.log z.factorial := by
      rw [hprod,Real.log_prod]
      · simp_rw [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ ≤ Real.log ((z:ℝ)^z) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos z) (by exact_mod_cast z.factorial_le_pow)
    _ = _ := Real.log_pow _ _

private theorem div_le_twice_mult {z p : ℕ} (hp : p.Prime) (hpz : p ≤ z) :
    (z:ℝ)/p ≤ 2 * z.factorial.factorization p := by
  have le : z / p ≤ z.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p z < Nat.log p z + 2 by omega)]
    simpa only [pow_one] using
      (single_le_sum (f := fun i => z / p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p z + 2) from mem_Ico.mpr ⟨le_rfl,by omega⟩))
  have hstep : z < (z/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  have hq : 0 < z/p := Nat.div_pos hpz hp.pos
  have hz : z ≤ 2 * z.factorial.factorization p * p :=
    hstep.le.trans (Nat.mul_le_mul_right _ (by omega))
  exact (div_le_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mpr (by exact_mod_cast hz)

theorem sieve_log {W D : ℕ} {g : ℕ → ℝ} (hg : massCond W D g) {z : ℕ} (hz : 2 ≤ z) :
    (∑ p ∈ primesTo z, g p * Real.log p) ≤ 8 * Real.log z := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  apply le_of_mul_le_mul_left _ hz'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primesTo z, 8 * ((z.factorial.factorization p:ℝ) * Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hb,hprime⟩ := mem_filter.mp hp
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hb
      have hlg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hlg
      calc
        _ ≤ (z:ℝ)*(4/p) := mul_le_mul_of_nonneg_left (hg p hprime hlo).2.1 hz'.le
        _ = 4*((z:ℝ)/p) := by ring
        _ ≤ _ := by linarith [div_le_twice_mult hprime hhi]
    _ ≤ _ := by
      rw [← mul_sum, mul_left_comm (z:ℝ) 8]
      exact mul_le_mul_of_nonneg_left (prime_log_sum_factorial z) (by norm_num)

theorem sieve_scale : ∀ᶠ R : ℕ in atTop,
    let z := ⌊(R:ℝ)^(1/16:ℝ)⌋₊
    2 ≤ R ∧ 2 ≤ z ∧ Real.log R ≤ 32 * Real.log z ∧ 8 * Real.log z ≤ Real.log R / 2 := by
  have hlim : Tendsto (fun R : ℕ => (R:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (eventually_ge_atTop 2)] with R hR h
  let z := ⌊(R:ℝ)^(1/16:ℝ)⌋₊
  have hz : 2 ≤ z := Nat.le_floor (by norm_num; exact h)
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlo : (z:ℝ) ≤ (R:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hhi : (R:ℝ)^(1/16:ℝ) ≤ (z:ℝ)^2 :=
    (Nat.lt_floor_add_one _).le.trans (by change (z:ℝ) + 1 ≤ (z:ℝ)^2; nlinarith)
  have ha := Real.log_le_log (by linarith : 0 < (z:ℝ)) hlo
  have hb := Real.log_le_log (by positivity) hhi
  rw [Real.log_rpow hR'] at ha hb
  rw [Real.log_pow,Nat.cast_ofNat] at hb
  exact ⟨hR,hz,by change Real.log R ≤ 32 * Real.log z; linarith,
    by change 8 * Real.log z ≤ Real.log R / 2; linarith⟩

end PreGcd
