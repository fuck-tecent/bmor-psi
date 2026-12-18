import Conjectures.Erdos.P1057.Part019

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_principal_factor (d : ℕ) (hd : Odd d) :
    (1 : DirichletCharacter ℂ d) (-2 : ZMod d) = 1 := by
  apply MulChar.one_apply
  exact (show IsUnit (2 : ZMod d) from
    (ZMod.isUnit_iff_coprime 2 d).mpr hd.coprime_two_left).neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_character_decomposition {Ω : Type*} (d : ℕ) [NeZero d] (hd : Odd d)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    (d.totient : ℂ) * (∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), μ t) =
      (∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t) +
        typeINonprincipalRemainder d T μ value := by
  classical
  have hsum := sum_erase_add univ
    (fun χ : DirichletCharacter ℂ d => χ (-2 : ZMod d) * typeICharacterSum T μ value χ)
    (mem_univ (1 : DirichletCharacter ℂ d))
  have hrem : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
      χ (-2 : ZMod d) * typeICharacterSum T μ value χ) =
      typeINonprincipalRemainder d T μ value := by
    unfold typeINonprincipalRemainder
    apply sum_congr
    · ext χ
      simp only [mem_erase, mem_univ, and_true]
    · intro χ _
      rfl
  rw [typeI_character_expansion, ← hsum,
    typeI_principal_factor d hd, one_mul, typeI_principal_character_sum, hrem]
  exact add_comm (typeINonprincipalRemainder d T μ value)
    (∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_nonprincipal_remainder_norm_le {Ω : Type*} (d : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    ‖typeINonprincipalRemainder d T μ value‖ ≤ typeINonprincipalNormSum d T μ value := by
  classical
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_deviation_le {Ω : Type*} (d : ℕ) [NeZero d] (hd : Odd d)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    ‖(∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), μ t) -
        (∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t) / (d.totient : ℂ)‖ ≤
      typeINonprincipalNormSum d T μ value / (d.totient : ℝ) := by
  have hφ : (d.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
  have heq : (∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), μ t) -
      (∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t) / (d.totient : ℂ) =
        typeINonprincipalRemainder d T μ value / (d.totient : ℂ) := by
    apply (eq_div_iff hφ).mpr
    have h := typeI_character_decomposition d hd T μ value
    field_simp
    linear_combination h
  rw [heq, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (typeI_nonprincipal_remainder_norm_le d T μ value)
    (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_real_deviation_le {Ω : Type*} (d : ℕ) [NeZero d] (hd : Odd d)
    (T : Finset Ω) (μ : Ω → ℝ) (value : Ω → ℕ) :
    |(∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), μ t) -
        (∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t) / (d.totient : ℝ)| ≤
      typeINonprincipalNormSum d T (fun t => (μ t : ℂ)) value / (d.totient : ℝ) := by
  have h := typeI_deviation_le d hd T (fun t => (μ t : ℂ)) value
  have hcast :
      (((∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), μ t) -
        (∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t) / (d.totient : ℝ) : ℝ) : ℂ) =
      (∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), (μ t : ℂ)) -
        (∑ t ∈ T.filter (fun t => (value t).Coprime d), (μ t : ℂ)) / (d.totient : ℂ) := by
    push_cast
    rfl
  rw [← hcast] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonprincipal_conductor_one_lt {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) : 1 < χ.conductor := by
  have h0 := χ.conductor_ne_zero
  have h1 : χ.conductor ≠ 1 := fun h => hχ (χ.eq_one_iff_conductor_eq_one.mpr h)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonprincipal_primitiveCharacter_ne_one {d : ℕ}
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter, h, map_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_conductor_mul_complement {d : ℕ} (χ : DirichletCharacter ℂ d) :
    χ.conductor * (d / χ.conductor) = d :=
  Nat.mul_div_cancel' χ.conductor_dvd_level
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_apply_eq_primitive_mul_coprime {d : ℕ}
    (χ : DirichletCharacter ℂ d) (n : ℕ) :
    χ (n : ZMod d) = χ.primitiveCharacter (n : ZMod χ.conductor) *
      (if n.Coprime (d / χ.conductor) then (1 : ℂ) else 0) := by
  by_cases hnd : n.Coprime d
  · have hnh := hnd.of_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
    rw [if_pos hnh, mul_one]
    have h := χ.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr hnd)
    simpa only [Int.cast_natCast] using h.symm
  · have hzero : χ (n : ZMod d) = 0 := by
      have h := (χ.apply_eq_zero_iff (n : ℤ)).mpr
        (by simpa only [Nat.isCoprime_iff_coprime] using hnd)
      simpa only [Int.cast_natCast] using h
    rw [hzero]
    by_cases hnh : n.Coprime (d / χ.conductor)
    · have hnf : ¬ n.Coprime χ.conductor := by
        intro hnf
        apply hnd
        have h := hnf.mul_right hnh
        rwa [character_conductor_mul_complement] at h
      have hz : χ.primitiveCharacter (n : ZMod χ.conductor) = 0 := by
        have h := (χ.primitiveCharacter.apply_eq_zero_iff (n : ℤ)).mpr
          (by simpa only [Nat.isCoprime_iff_coprime] using hnf)
        simpa only [Int.cast_natCast] using h
      rw [hz, zero_mul]
    · rw [if_neg hnh, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_weighted_sum_eq_primitive_filtered {Ω : Type*} {d : ℕ}
    (χ : DirichletCharacter ℂ d) (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    (∑ t ∈ T, μ t * χ (value t : ZMod d)) =
      ∑ t ∈ T.filter (fun t => (value t).Coprime (d / χ.conductor)),
        μ t * χ.primitiveCharacter (value t : ZMod χ.conductor) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  rw [character_apply_eq_primitive_mul_coprime]
  split_ifs <;> simp
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_euler_correction_product_lower (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n) :
    (1 / 2 : ℝ) ≤ ∏ n ∈ S, (1 - 1 / (n : ℝ)^2) := by
  have hnonneg : 0 ≤ ∏ n ∈ S, (1 - 1 / (n : ℝ)^2) := by
    apply prod_nonneg
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS n hn
    apply sub_nonneg.mpr
    apply (div_le_one (by nlinarith : (0 : ℝ) < (n : ℝ)^2)).mpr
    nlinarith
  have hid : (∏ n ∈ S, (1 - 1 / (n : ℝ)^2)) *
      (∏ n ∈ S, (1 + 1 / ((n : ℝ)^2 - 1))) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have h0 : (n : ℝ)^2 ≠ 0 := by nlinarith
    have h1 : (n : ℝ)^2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_left (euler_correction_product_le_two S hS) hnonneg
  rw [hid] at hmul
  linarith
section
variable
  (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime)
include P hP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_avoidance_product_pos  : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  apply prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).mpr hp1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_avoidance_product_lower  {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ p ∈ P, (p : ℝ) ≤ z) :
    1 / ((2 * primeEulerProductUpperConstant) * Real.log (2 * z)) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  have hpos := finite_prime_avoidance_product_pos P hP
  have hden : 0 < (2 * primeEulerProductUpperConstant) * Real.log (2 * z) := by
    apply mul_pos (mul_pos (by norm_num) primeEulerProductUpperConstant_pos)
    exact Real.log_pos (by linarith)
  have hid : (∏ p ∈ P, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left
    (finite_inverse_prime_euler_product_le_log P hP hz hbound) hpos.le
  rw [hid] at hm
  exact (div_le_iff₀ hden).mpr hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_odd_prime_correction_product_lower  (hodd : ∀ p ∈ P, p ≠ 2) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)^2) := by
  have hp3 : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have := (hP p hp).two_le
    have := hodd p hp
    omega
  have hpred : ∀ n ∈ P.image (fun p : ℕ => (p - 1 : ℕ)), 2 ≤ n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have := hp3 p hp
    omega
  have hinj : Set.InjOn (fun p : ℕ => (p - 1 : ℕ)) P := by
    intro p hp q hq heq
    change p - 1 = q - 1 at heq
    have := hp3 p hp
    have := hp3 q hq
    omega
  have heq : (∏ n ∈ P.image (fun p : ℕ => (p - 1 : ℕ)), (1 - 1 / (n : ℝ)^2)) =
      ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)^2) := by
    rw [prod_image hinj]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one]
  rw [← heq]
  exact finite_euler_correction_product_lower _ hpred
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_odd_prime_predecessor_avoidance_product_lower  (hodd : ∀ p ∈ P, p ≠ 2)
    {z : ℝ} (hz : 1 ≤ z) (hbound : ∀ p ∈ P, (p : ℝ) ≤ z) :
    1 / ((4 * primeEulerProductUpperConstant) * Real.log (2 * z)) ≤
      ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)) := by
  have hfactor : (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))) =
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)^2)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlog : 0 < Real.log (2 * z) := Real.log_pos (by linarith)
  calc
    _ = (1 / ((2 * primeEulerProductUpperConstant) * Real.log (2 * z))) * (1/2) := by ring
    _ ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)^2)) :=
      mul_le_mul (finite_prime_avoidance_product_lower P hP hz hbound)
        (finite_odd_prime_correction_product_lower P hP hodd) (by norm_num)
        (finite_prime_avoidance_product_pos P hP).le
    _ = _ := hfactor.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_odd_prime_predecessor_avoidance_product_pos  (hodd : ∀ p ∈ P, p ≠ 2) :
    0 < ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)) := by
  apply prod_pos
  intro p hp
  have hp3 : 3 ≤ p := by
    have := (hP p hp).two_le
    have := hodd p hp
    omega
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).mpr (by linarith)
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedTotientSieveRemainder (T : Finset ℕ) (μ : ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ u ∈ T.filter (fun u => d ∣ 2*u + 1), μ u) -
    (∑ u ∈ T, μ u) / (Nat.totient d : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_totient_intersection_moment (T S : Finset ℕ) (μ : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ u ∈ T.filter (fun u => ∀ p ∈ S, p ∣ 2*u + 1), μ u) =
      (∑ u ∈ T, μ u) * (∏ p ∈ S, 1 / ((p : ℝ) - 1)) +
        shiftedTotientSieveRemainder T μ (∏ p ∈ S, p) := by
  have hf : T.filter (fun u => ∀ p ∈ S, p ∣ 2*u + 1) =
      T.filter (fun u => (∏ p ∈ S, p) ∣ 2*u + 1) := by
    apply filter_congr
    intro u _
    exact (prime_subset_product_dvd_iff S hS (2*u + 1)).symm
  rw [hf, ← totient_sieve_prime_product_reciprocal S hS]
  unfold shiftedTotientSieveRemainder
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_shifted_totient_prime_sieve :
    ∃ K : ℝ, 0 < K ∧ ∀ (P T : Finset ℕ) (μ : ℕ → ℝ) {z : ℝ} {h : ℕ},
      1 < z → 1 ≤ h → Even h →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≠ 2) →
      (∀ p ∈ P, (p : ℝ) ≤ z) → (∀ u ∈ T, 0 ≤ μ u) →
      |(∑ u ∈ T.filter (fun u => ∀ p ∈ P, ¬p ∣ 2*u + 1), μ u) -
          (∑ u ∈ T, μ u) * (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)))| ≤
        (∑ u ∈ T, μ u) * (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))) *
          K * Real.exp (-(h : ℝ)) +
          ∑ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)),
            |shiftedTotientSieveRemainder T μ d| := by
  obtain ⟨K, hK, hsieve⟩ := exists_odd_prime_reciprocal_sieve_events
  refine ⟨K, hK, ?_⟩
  intro P T μ z h hz hh heven hP hodd hPz hμ
  apply hsieve P T μ (fun u p => p ∣ 2*u + 1) (shiftedTotientSieveRemainder T μ)
    hz (sum_nonneg hμ) hh heven hP hodd hPz hμ
  intro S hS
  exact shifted_totient_intersection_moment T S μ
    (fun p hp => hP p ((mem_powerset.mp hS) hp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedRoughSet (T : Finset ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact T.filter (fun u : ℕ => ∀ p : ℕ, p ∈ (2*u + 1).primeFactors → z < (p : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_shifted_rough_set_iff (T : Finset ℕ) (z : ℝ) (u : ℕ) :
    u ∈ shiftedRoughSet T z ↔ u ∈ T ∧
      ∀ p ∈ (2*u + 1).primeFactors, z < (p : ℝ) := by
  classical
  simp only [shiftedRoughSet, mem_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_shifted_totient_rough_sieve :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : Finset ℕ) (μ : ℕ → ℝ) {z : ℝ} {h : ℕ},
      1 < z → 1 ≤ h → Even h → (∀ u ∈ T, 0 ≤ μ u) →
      |(∑ u ∈ shiftedRoughSet T z, μ u) -
          (∑ u ∈ T, μ u) *
            (∏ p ∈ (primeBand 0 z).erase 2, (1 - 1 / ((p : ℝ) - 1)))| ≤
        (∑ u ∈ T, μ u) *
          (∏ p ∈ (primeBand 0 z).erase 2, (1 - 1 / ((p : ℝ) - 1))) *
          K * Real.exp (-(h : ℝ)) +
          ∑ d ∈ blockSieveModuli ((primeBand 0 z).erase 2) (z^(4 * (h : ℝ) + 2)),
            |shiftedTotientSieveRemainder T μ d| := by
  classical
  obtain ⟨K, hK, hsieve⟩ := exists_shifted_totient_prime_sieve
  refine ⟨K, hK, ?_⟩
  intro T μ z h hz hh heven hμ
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz.le
  have hb := hsieve ((primeBand 0 z).erase 2) T μ hz hh heven
    (fun p hp => small_prime_pool_prime (mem_of_mem_erase hp))
    (fun p hp => (mem_erase.mp hp).1)
    (fun p hp => small_prime_pool_le hz0 (mem_of_mem_erase hp)) hμ
  have hf : T.filter (fun u => ∀ p ∈ (primeBand 0 z).erase 2, ¬p ∣ 2*u + 1) =
      shiftedRoughSet T z := by
    ext u
    simp only [mem_filter, mem_shifted_rough_set_iff]
    exact and_congr_right (fun _ => two_mul_add_one_odd_prime_avoidance_iff_rough u hz0)
  rw [hf] at hb
  exact hb
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_modulus_mem_factoredNumbers (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D : ℝ} {d : ℕ} (hd : d ∈ blockSieveModuli P D) : d ∈ Nat.factoredNumbers P := by
  exact Nat.mem_factoredNumbers_of_primeFactors_subset
    (Nat.ne_of_gt (block_sieve_modulus_properties P hP D hd).1)
    (block_sieve_modulus_primeFactors_subset P hP D hd)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aimeBeyond_prime_coprime_sieve_modulus (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {p d : ℕ} {D : ℝ} (hp : p.Prime) (hout : p ∉ P)
    (hd : d ∈ blockSieveModuli P D) : Nat.Coprime p d := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  apply hout
  apply block_sieve_modulus_primeFactors_subset P hP D hd
  exact hp.mem_primeFactors hdiv (Nat.ne_of_gt (block_sieve_modulus_properties P hP D hd).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_prime_sieve_product_injective (P Q : Finset ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (hout : ∀ p ∈ Q, p ∉ P) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (Q.product (blockSieveModuli P D)) := by
  intro x hx y hy hxy
  obtain ⟨hxp, hxd⟩ := mem_product.mp hx
  obtain ⟨hyp, hyd⟩ := mem_product.mp hy
  have hxfree : Disjoint x.1.primeFactors P := by
    rw [(hQ x.1 hxp).primeFactors]
    exact disjoint_singleton_left.mpr (hout x.1 hxp)
  have hyfree : Disjoint y.1.primeFactors P := by
    rw [(hQ y.1 hyp).primeFactors]
    exact disjoint_singleton_left.mpr (hout y.1 hyp)
  obtain ⟨hd, hp⟩ := supported_free_product_unique
    (sieve_modulus_mem_factoredNumbers P hP hxd) (hQ x.1 hxp).ne_zero hxfree
    (sieve_modulus_mem_factoredNumbers P hP hyd) (hQ y.1 hyp).ne_zero hyfree
    (by simpa only [mul_comm] using hxy)
  exact Prod.ext hp hd
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probability_pairing_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (K : X → Y → ℂ) {M : ℝ} (hM : 0 ≤ M) (hK : ∀ x y, ‖K x y‖ ≤ M)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * (K x y * f x * g y)‖ ≤
      M * Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  rcases eq_or_lt_of_le hM with hM0 | hMp
  · have hz (x : X) (y : Y) : K x y = 0 := norm_le_zero_iff.mp (by simpa [← hM0] using hK x y)
    simp [hz, ← hM0]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMp.ne'
  let K' := fun x y => K x y / (M : ℂ)
  have hK' (x : X) (y : Y) : ‖K' x y‖ ≤ 1 := by
    dsimp only [K']
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMp]
    exact (div_le_one hMp).mpr (hK x y)
  have h := finite_pair_event_pairing_le μ ν hμ hν (fun _ _ => True) K' hK' f g
  have hmass : finitePairEventMass μ ν (fun _ _ => True) = 1 := by
    simp only [finitePairEventMass, if_true, ← Finset.mul_sum, hνmass, mul_one, hμmass]
  rw [hmass, Real.sqrt_one, one_mul] at h
  simp only [if_true] at h
  have he : (∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * (K x y * f x * g y)) =
      (M : ℂ) * ∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * (K' x y * f x * g y) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [K']
    field_simp
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMp]
  exact mul_le_mul_of_nonneg_left h hM
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_retained_comparison_pairing {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (E : X → Y → Prop) (raw comparison : X → Y → ℂ)
    (hraw : ∀ x y, ‖raw x y‖ ≤ 1) (hzero : ∀ x y, E x y → comparison x y = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : ∀ x y, ¬E x y → ‖raw x y - comparison x y‖ ≤ ε)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * ((raw x y - comparison x y) * f x * g y)‖ ≤
      (Real.sqrt (finitePairEventMass μ ν E) + ε) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  let keep := fun x y => if E x y then (0 : ℂ) else raw x y - comparison x y
  have hk (x : X) (y : Y) : ‖keep x y‖ ≤ ε := by
    dsimp only [keep]
    split_ifs with h
    · simpa only [norm_zero] using hε
    · exact hclose x y h
  have hr := finite_pair_event_pairing_le μ ν hμ hν E raw hraw f g
  have hc := finite_probability_pairing_bound μ ν hμ hν hμmass hνmass keep hε hk f g
  have he : (∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * ((raw x y - comparison x y) * f x * g y)) =
      (∑ x, ∑ y, if E x y then ((μ x * ν y : ℝ) : ℂ) * (raw x y * f x * g y) else 0) +
      ∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * (keep x y * f x * g y) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : E x y <;> simp [keep, h, hzero x y]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hr hc).trans_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_retained_comparison_pairing_supported {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (E : X → Y → Prop) (raw comparison : X → Y → ℂ)
    (hraw : ∀ x y, ‖raw x y‖ ≤ 1) (hzero : ∀ x y, E x y → comparison x y = 0)
    (f : X → ℂ) (g : Y → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x y, f x ≠ 0 → g y ≠ 0 → ¬E x y → ‖raw x y - comparison x y‖ ≤ ε) :
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * ((raw x y - comparison x y) * f x * g y)‖ ≤
      (Real.sqrt (finitePairEventMass μ ν E) + ε) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  let cut := fun x y => f x ≠ 0 ∧ g y ≠ 0
  let raw' := fun x y => if cut x y then raw x y else 0
  let comparison' := fun x y => if cut x y then comparison x y else 0
  have hr (x : X) (y : Y) : ‖raw' x y‖ ≤ 1 := by
    dsimp only [raw']
    split_ifs
    · exact hraw x y
    · simp
  have hz (x : X) (y : Y) (he : E x y) : comparison' x y = 0 := by
    simp only [comparison', hzero x y he, ite_self]
  have hc (x : X) (y : Y) (he : ¬E x y) : ‖raw' x y - comparison' x y‖ ≤ ε := by
    dsimp only [raw', comparison']
    split_ifs with hcut
    · exact hclose x y hcut.1 hcut.2 he
    · simpa only [sub_self, norm_zero] using hε
  have he (x : X) (y : Y) :
      (raw' x y - comparison' x y) * f x * g y =
        (raw x y - comparison x y) * f x * g y := by
    by_cases hx : f x = 0
    · simp [hx]
    by_cases hy : g y = 0
    · simp [hy]
    simp [raw', comparison', cut, hx, hy]
  simpa only [he] using finite_retained_comparison_pairing μ ν hμ hν hμmass hνmass E
    raw' comparison' hr hz hε hc f g
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def jointRawTensorCutoff {N : ℕ} {P : Fin N → Type*}
    {R : (g : Fin N) → P g → Type*} (B : ℕ)
    (row : (g : Fin N) → (GlobalBirthHistoryState (R g) → ℂ) →
      GlobalBirthHistoryState (R g) → ℂ)
    (F : GlobalBirthJointState R → ℂ) (s : GlobalBirthJointState R) : ℂ :=
  globalBirthJointRawCutoff B (finTensorRow N row (globalBirthJointRawCutoff B F)) s
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ)
  (Δ D : Fin N → ℤ) (t : Fin N → ℕ) (B : ℕ)
  (source target : (g : Fin N) → Fin (t g) → P g)
  (H : (g : Fin N) → Finset (P g))
  (q : (g : Fin N) → BoundedOrderedTuple (UnrestrictedResidueParticle (n g)) B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def jointStateEdgeRawTarget
    (e : UnrestrictedJointEvent n Δ D t B (fun g => (source g, q g))) :
    GlobalBirthJointState (fun g p => ZMod (n g p)) :=
  fun g =>
    let u := unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (source g, q g) (e g)
    (H g ∪ univ.image u.1, boundedOrderedTupleToFinite u.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def jointStateEdgePhase
    (e : UnrestrictedJointEvent n Δ D t B (fun g => (source g, q g))) : ℂ :=
  ∏ g, globalBirthBoundedEdgePhase (n g) (Δ g) (D g) (t g) B (target g) (H g)
    (source g, q g) (e g).1 (e g).2.1 (e g).2.2.1 (e g).2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_raw_tensor_cutoff_edge_events
    (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (row : (g : Fin N) → (GlobalBirthHistoryState (fun p => ZMod (n g p)) → ℂ) →
      GlobalBirthHistoryState (fun p => ZMod (n g p)) → ℂ)
    (hrows : ∀ g (K : GlobalBirthHistoryState (fun p => ZMod (n g p)) → ℂ),
      row g K (H g, boundedOrderedTupleToFinite (q g)) =
      ∑ e : UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B (source g, q g),
        (unrestrictedBoundedEventWeight (n g) (Δ g) (D g)
          (fun p => β g p / V g) ρ (V g) (t g) B (source g, q g) e : ℂ) *
        globalBirthBoundedEdgePhase (n g) (Δ g) (D g) (t g) B (target g) (H g)
          (source g, q g) e.1 e.2.1 e.2.2.1 e.2.2.2 *
        K (H g ∪ univ.image (unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (source g, q g) e).1,
          boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (source g, q g) e).2))
    (F : GlobalBirthJointState (fun g p => ZMod (n g p)) → ℂ) :
    jointRawTensorCutoff B row F (fun g => (H g, boundedOrderedTupleToFinite (q g))) =
      ∑ e : UnrestrictedJointEvent n Δ D t B (fun g => (source g, q g)),
        (unrestrictedJointCutoffEventWeight n Δ D (fun g p => β g p / V g) ρ V t B
          (fun g => (source g, q g)) e : ℂ) *
        jointStateEdgePhase n Δ D t B source target H q e *
          F (jointStateEdgeRawTarget n Δ D t B source H q e) := by
  have hr := fin_tensor_row_events_at N
    row
    (fun g => (H g, boundedOrderedTupleToFinite (q g)))
    (fun g => UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B (source g, q g))
    (fun g e =>
      (H g ∪ univ.image (unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (source g, q g) e).1,
        boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (source g, q g) e).2))
    (fun g e =>
      (unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (fun p => β g p / V g)
        ρ (V g) (t g) B (source g, q g) e : ℂ) *
      globalBirthBoundedEdgePhase (n g) (Δ g) (D g) (t g) B (target g) (H g)
        (source g, q g) e.1 e.2.1 e.2.2.1 e.2.2.2)
    hrows (globalBirthJointRawCutoff B F)
  simp only [prod_mul_distrib, ← Complex.ofReal_prod] at hr
  change finTensorRow N row (globalBirthJointRawCutoff B F) (fun g => (H g, boundedOrderedTupleToFinite (q g))) =
    ∑ e : UnrestrictedJointEvent n Δ D t B (fun g => (source g, q g)),
      ((∏ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (fun p => β g p / V g)
        ρ (V g) (t g) B (source g, q g) (e g) : ℝ) : ℂ) *
      jointStateEdgePhase n Δ D t B source target H q e *
      globalBirthJointRawCutoff B F (jointStateEdgeRawTarget n Δ D t B source H q e) at hr
  unfold jointRawTensorCutoff
  change (if productTotalMemory (fun g => (source g, q g)) ≤ B then
    finTensorRow N row (globalBirthJointRawCutoff B F) (fun g => (H g, boundedOrderedTupleToFinite (q g))) else 0) = _
  rw [hr]
  have hout (e : UnrestrictedJointEvent n Δ D t B (fun g => (source g, q g))) :
      globalBirthJointRawCutoff B F (jointStateEdgeRawTarget n Δ D t B source H q e) =
      if productTotalMemory (unrestrictedJointEventTarget n Δ D t B (fun g => (source g, q g)) e) ≤ B
      then F (jointStateEdgeRawTarget n Δ D t B source H q e) else 0 := rfl
  simp only [hout]
  unfold unrestrictedJointCutoffEventWeight
  by_cases hi : productTotalMemory (fun g => (source g, q g)) ≤ B
  · rw [if_pos hi]
    apply sum_congr rfl
    intro e _
    by_cases ho : productTotalMemory (unrestrictedJointEventTarget n Δ D t B (fun g => (source g, q g)) e) ≤ B
    · have hb : productTotalMemory (fun g => (source g, q g)) ≤ B ∧
          productTotalMemory (unrestrictedJointEventTarget n Δ D t B (fun g => (source g, q g)) e) ≤ B := ⟨hi, ho⟩
      rw [if_pos ho, if_pos hb]
    · have hb : ¬ (productTotalMemory (fun g => (source g, q g)) ≤ B ∧
          productTotalMemory (unrestrictedJointEventTarget n Δ D t B (fun g => (source g, q g)) e) ≤ B) :=
        fun h => ho h.2
      rw [if_neg ho, if_neg hb]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul]
  · rw [if_neg hi]
    symm
    apply sum_eq_zero
    intro e _
    have hb : ¬ (productTotalMemory (fun g => (source g, q g)) ≤ B ∧
        productTotalMemory (unrestrictedJointEventTarget n Δ D t B (fun g => (source g, q g)) e) ≤ B) :=
      fun h => hi h.1
    rw [if_neg hb]
    simp only [Complex.ofReal_zero, zero_mul]
end Joint
end
section
open Finset
open scoped Classical
section Full
variable {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
  (H : (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullEdgeLedgerUpdate (e : FullActiveEdgeEvent n S B A Δ D x) :
    (g : Fin N) → Finset (P g) :=
  fun g => H g ∪ univ.image
    ((productActiveMemorySplit S B (fullActiveEdgeEventTarget n S B A Δ D x e)).2 g).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullEdgeLedgerRawTarget (e : FullActiveEdgeEvent n S B A Δ D x) :
    GlobalBirthJointState (fun g p => ZMod (n g p)) :=
  fun g => (fullEdgeLedgerUpdate n S B A Δ D H x e g,
    boundedOrderedTupleToFinite (fullActiveEdgeEventTarget n S B A Δ D x e g).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_ledger_raw_target_eq (e : FullActiveEdgeEvent n S B A Δ D x) :
    fullEdgeLedgerRawTarget n S B A Δ D H x e =
      fun g =>
        let u := unrestrictedBoundedEventTarget (n g)
          (Δ (productActiveMemorySplit S B x).1 e.1 g)
          (D (productActiveMemorySplit S B x).1 e.1 g)
          (S g)ᶜ.card B ((productActiveMemorySplit S B x).2 g) (e.2 g)
        (H g ∪ univ.image u.1, boundedOrderedTupleToFinite u.2) := by
  unfold fullEdgeLedgerRawTarget fullEdgeLedgerUpdate fullActiveEdgeEventTarget
  simp only [Equiv.apply_symm_apply]
  rfl
end Full
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unitAddCharDirichlet {r : ℕ} (ψ : AddChar (Additive (ZMod r)ˣ) ℂ) :
    DirichletCharacter ℂ r := dirichletOfUnitCharacter (addCharOfMulToMonoidHom ψ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_add_char_dirichlet_apply {r : ℕ}
    (ψ : AddChar (Additive (ZMod r)ˣ) ℂ) (v : (ZMod r)ˣ) :
    unitAddCharDirichlet ψ (v : ZMod r) = ψ (Additive.ofMul v) := by
  exact dirichletOfUnitCharacter_apply _ v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_unit_character_expansion {r Q : ℕ} (hr : 0 < r) (hrQ : r ≤ Q)
    (F : ZMod r → ℂ) (hF : ∀ v : (ZMod r)ˣ, ‖F v‖ ≤ 1) :
    ∃ c : AddChar (Additive (ZMod r)ˣ) ℂ → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (Q : ℝ) ∧
      ∀ n : ℕ, n.Coprime r →
        (∑ ψ, c ψ * unitAddCharDirichlet ψ (n : ZMod r)) = F (n : ZMod r) := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let f : Additive (ZMod r)ˣ → ℂ := fun v => F (v.toMul : ZMod r)
  refine ⟨finiteCharacterCoefficient f, ?_, ?_⟩
  · apply (finite_character_coefficient_l1 f (fun v => hF v.toMul)).trans
    apply Real.sqrt_le_sqrt
    have hc : Fintype.card (Additive (ZMod r)ˣ) = r.totient := by
      rw [Fintype.card_additive, ZMod.card_units_eq_totient]
    rw [hc]
    exact_mod_cast (Nat.totient_le r).trans hrQ
  · intro n hn
    have he := finite_character_expansion f (Additive.ofMul (ZMod.unitOfCoprime n hn))
    simpa only [← unit_add_char_dirichlet_apply, ZMod.coe_unitOfCoprime, f,
      toMul_ofMul] using he
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_dirichlet_reproduction (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) →
      (∀ j p, p ∈ P j → p.Prime ∧ Q < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      ∀ q : ℕ, 0 < q → q ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (y : ∀ j, P j),
      upperLogCell h (Real.log (∏ j, (y j).val : ℕ)) ∈ kept →
        ‖(∑ x, (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
            primeProductIdealKernel P V Q h kept x y *
            χ ((∏ j, (x j).val : ℕ) : ZMod q)) -
          χ ((∏ j, (y j).val : ℕ) : ZMod q)‖ ≤
        (Q * Q : ℕ) * (((C / V i) * a ^ (-(1 : ℝ) / 32) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) := by
  obtain ⟨C, hC, hbnd⟩ := prime_product_ideal_character_reproduction hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept q hq hqQ χ y hy
  obtain ⟨t, _, ht⟩ := bounded_primitive_inducing hq hqQ χ
  have heval (x : ∀ j, P j) :
      boundedPrimitiveValue t ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus t)) =
        χ ((∏ j, (x j).val : ℕ) : ZMod q) := by
    apply ht
    exact Nat.coprime_prod_left_iff.mpr (fun j _ =>
      prime_above_modulus_coprime (hp j (x j).val (x j).property).1 hq hqQ
        (hp j (x j).val (x j).property).2)
  simpa only [heval] using hbnd Q hQ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept t y hy
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanSignedPatternBlock {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : Finset I → Finset J → ℂ) (q : Finset I → Finset J → Finset I → Finset J → ℂ) : ℂ :=
  (∑ S ∈ U.powerset, ∑ T ∈ V.powerset, r S T) -
    ∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
      (-1 : ℂ) ^ (A.card + B.card) * (∑ S ∈ U.powerset, ∑ T ∈ V.powerset, q S T A B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_comparison_sum_restrict {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (q : Finset I → Finset J → ℂ) (S : Finset I) (T : Finset J)
    (hzero : ∀ A ∈ cleanNonemptySubsets U, ∀ B ∈ cleanNonemptySubsets V,
      ¬(A ⊆ U \ S ∧ B ⊆ V \ T) → q A B = 0) :
    (∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
      (-1 : ℂ) ^ (A.card + B.card) * q A B) =
    ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets (V \ T),
      (-1 : ℂ) ^ (A.card + B.card) * q A B := by
  have hA := clean_nonempty_subsets_mono (sdiff_subset (s := U) (t := S))
  have hB := clean_nonempty_subsets_mono (sdiff_subset (s := V) (t := T))
  calc
    _ = ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets V,
        (-1 : ℂ) ^ (A.card + B.card) * q A B := by
      symm
      apply sum_subset hA
      intro A ha hn
      apply sum_eq_zero
      intro B hb
      rw [hzero A ha B hb, mul_zero]
      intro h
      exact hn ((clean_mem_nonempty_subsets _ _).mpr
        ⟨((clean_mem_nonempty_subsets _ _).mp ha).1, h.1⟩)
    _ = _ := by
      apply sum_congr rfl
      intro A ha
      symm
      apply sum_subset hB
      intro B hb hn
      rw [hzero A (hA ha) B hb, mul_zero]
      intro h
      exact hn ((clean_mem_nonempty_subsets _ _).mpr
        ⟨((clean_mem_nonempty_subsets _ _).mp hb).1, h.2⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_pattern_component_sum_comm {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (q : Finset I → Finset J → Finset I → Finset J → ℂ) :
    (∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
      ∑ S ∈ U.powerset, ∑ T ∈ V.powerset, (-1 : ℂ) ^ (A.card + B.card) * q S T A B) =
    ∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
      ∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
        (-1 : ℂ) ^ (A.card + B.card) * q S T A B := by
  calc
    _ = ∑ A ∈ cleanNonemptySubsets U, ∑ S ∈ U.powerset,
        ∑ B ∈ cleanNonemptySubsets V, ∑ T ∈ V.powerset,
          (-1 : ℂ) ^ (A.card + B.card) * q S T A B := by
      apply sum_congr rfl; intro A _; exact sum_comm
    _ = ∑ S ∈ U.powerset, ∑ A ∈ cleanNonemptySubsets U,
        ∑ B ∈ cleanNonemptySubsets V, ∑ T ∈ V.powerset,
          (-1 : ℂ) ^ (A.card + B.card) * q S T A B := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro S _
      calc
        _ = ∑ A ∈ cleanNonemptySubsets U, ∑ T ∈ V.powerset,
            ∑ B ∈ cleanNonemptySubsets V, (-1 : ℂ) ^ (A.card + B.card) * q S T A B := by
          apply sum_congr rfl; intro A _; exact sum_comm
        _ = _ := sum_comm
section
variable
  {I J : Type*}
  [sharedInstance1 : DecidableEq I]
  [sharedInstance2 : DecidableEq J]
  (U : Finset I)
  (V : Finset J)
  (r : Finset I → Finset J → ℂ)
  (q : Finset I → Finset J → Finset I → Finset J → ℂ)
  (hzero : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets U, ∀ B ∈ cleanNonemptySubsets V,
        ¬(A ⊆ U \ S ∧ B ⊆ V \ T) → q S T A B = 0)
include I J sharedInstance1 sharedInstance2 U V r q hzero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_pattern_block_eq_component_block  :
    cleanSignedPatternBlock U V r q = cleanSignedComponentBlock U V r q := by
  unfold cleanSignedPatternBlock cleanSignedComponentBlock
  simp only [mul_sum, sum_sub_distrib]
  rw [clean_pattern_component_sum_comm]
  apply congrArg (fun z : ℂ => (∑ S ∈ U.powerset, ∑ T ∈ V.powerset, r S T) - z)
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  exact clean_comparison_sum_restrict U V (q S T) S T (hzero S hS T hT)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_signed_pattern_block_bound
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets (U \ S), ∀ B ∈ cleanNonemptySubsets (V \ T),
        ‖q S T A B - r S T‖ ≤ ε) :
    ‖cleanSignedPatternBlock U V r q‖ ≤
      ‖(∑ T ∈ V.powerset, r U T) + ∑ S ∈ U.powerset.erase U, r S V‖ +
        (3 : ℝ) ^ (U.card + V.card) * ε := by
  rw [clean_pattern_block_eq_component_block U V r q hzero, clean_signed_block_cancellation]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (clean_signed_component_error_bound U V r q ε hε herr))
end
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullPermutationMixedPath (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :=
  FiniteEventPath (FullPermutationMixedEvent n S B A Δ D) (fullPermutationMixedEventTarget n S B A Δ D) steps s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationMixedPathAction (steps : List (Option (J ⊕ K)))
    (phase : ∀ s, FullPermutationMixedPath n S B A Δ D steps s → ℂ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ) :=
  let _ : ∀ (k : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D k s) := fullPermutationMixedEventFintype n S B A Δ D
  finiteEventPathAction (FullPermutationMixedEvent n S B A Δ D) (fullPermutationMixedEventTarget n S B A Δ D)
    (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps phase f
end
end
section
open Finset Classical
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalFullSharedIndices {J ell : ℕ} (C : Finset (Fin J)) : Finset (Fin (J + ell)) :=
  univ.map (Fin.castLEEmb ((Nat.sub_le J C.card).trans (Nat.le_add_right J ell)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_shared_indices_card {J ell : ℕ} (C : Finset (Fin J)) :
    (physicalFullSharedIndices (ell := ell) C).card = J - C.card := by
  simp only [physicalFullSharedIndices, card_map, card_univ, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_unshared_indices_card {J ell : ℕ} (C : Finset (Fin J)) :
    (physicalFullSharedIndices (ell := ell) C)ᶜ.card = ell + C.card := by
  rw [card_compl, Fintype.card_fin, physical_full_shared_indices_card]
  have hc : C.card ≤ J := by simpa only [Fintype.card_fin] using card_le_univ C
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSharedEquiv {J ell : ℕ} (C : Finset (Fin J)) :
    ↥(physicalFullSharedIndices (ell := ell) C) ≃ ↥(physicalSharedSlots (ell := ell) C) :=
  (physicalFullSharedIndices C).equivFin.trans
    ((finCongr ((physical_full_shared_indices_card C).trans
      (physical_shared_slots_card C).symm)).trans (physicalSharedSlots C).equivFin.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullUnsharedEquiv {J ell : ℕ} (C : Finset (Fin J)) :
    ↥((physicalFullSharedIndices (ell := ell) C)ᶜ) ≃ ↥(physicalUnsharedSlots (ell := ell) C) :=
  (physicalFullSharedIndices C)ᶜ.equivFin.trans
    ((finCongr (physical_full_unshared_indices_card C)).trans (physicalGroupUnsharedIndex C))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSlotIndex {J ell : ℕ} (C : Finset (Fin J)) :
    Fin (J + ell) ≃ PhysicalSlots J ell :=
  finitePartitionEquiv (physicalFullSharedIndices C) (physicalSharedSlots C)
    (physicalFullSharedEquiv C) (physicalFullUnsharedEquiv C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_slot_index_shared_iff {J ell : ℕ} (C : Finset (Fin J))
    (i : Fin (J + ell)) :
    physicalFullSlotIndex C i ∈ physicalSharedSlots C ↔ i ∈ physicalFullSharedIndices C :=
  finite_partition_equiv_mem_iff _ _ _ _ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_slot_index_unshared {J ell : ℕ} (C : Finset (Fin J))
    (i : Fin (physicalFullSharedIndices (ell := ell) C)ᶜ.card) :
    physicalFullSlotIndex C ((physicalFullSharedIndices C)ᶜ.equivFin.symm i).val =
      (physicalGroupUnsharedIndex C (finCongr (physical_full_unshared_indices_card C) i)).val := by
  have h := finite_partition_equiv_right (physicalFullSharedIndices C) (physicalSharedSlots C)
    (physicalFullSharedEquiv C) (physicalFullUnsharedEquiv C)
    ((physicalFullSharedIndices C)ᶜ.equivFin.symm i)
  refine h.trans ?_
  change (physicalGroupUnsharedIndex C (finCongr (physical_full_unshared_indices_card C)
    ((physicalFullSharedIndices C)ᶜ.equivFin ((physicalFullSharedIndices C)ᶜ.equivFin.symm i)))).val = _
  exact congrArg (fun j => (physicalGroupUnsharedIndex C
    (finCongr (physical_full_unshared_indices_card C) j)).val)
    ((physicalFullSharedIndices C)ᶜ.equivFin.apply_symm_apply i)
end
section
open Finset Classical
end
section
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_weighted_product_rational_bilinear_bound
    {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (a N : ℕ) (A : ℤ) (V : ℕ)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (f : X → ℂ) (g : Y → ℂ)
    (hπrange : ∀ x, f x ≠ 0 → a ≤ π x ∧ π x < a + N)
    (hτrange : ∀ y, g y ≠ 0 → A ≤ (τ y : ℤ) ∧ (τ y : ℤ) ≤ A + (V : ℤ))
    {C D P Q : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hπ : ∀ x, f x ≠ 0 → P ≤ (π x : ℝ))
    (hτ : ∀ y, g y ≠ 0 → Q ≤ (τ y : ℝ))
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      (Complex.exp (Complex.I * (2 * Real.pi *
        (((u : ℝ) / r + β) * τ y) : ℝ))) ^ (π x)‖ ^ 2 ≤
      ((1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))) *
          ((C / P) * ∑ x, μ x * ‖f x‖ ^ 2) *
          ((D / Q) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  let SX := {x : X // f x ≠ 0}
  let SY := {y : Y // g y ≠ 0}
  have hμatomS (m : ℕ) :
      (∑ x ∈ Finset.univ.filter (fun x : SX => π x.val = m), μ x.val) ≤ C / (m : ℝ) :=
    (finite_subtype_fiber_mass_le (fun x => f x ≠ 0) π μ hμ m).trans (hμatom m)
  have hνatomS (m : ℕ) :
      (∑ y ∈ Finset.univ.filter (fun y : SY => τ y.val = m), ν y.val) ≤ D / (m : ℝ) :=
    (finite_subtype_fiber_mass_le (fun y => g y ≠ 0) τ ν hν m).trans (hνatom m)
  have hb := weighted_product_rational_bilinear_bound
    (fun x : SX => π x.val) (fun y : SY => τ y.val) a N A V
    (fun x => hπrange x.val x.property) (fun y => hτrange y.val y.property)
    (fun x => μ x.val) (fun y => ν y.val) (fun x => hμ x.val) (fun y => hν y.val)
    (fun x => f x.val) (fun y => g y.val) hC hD hP hQ
    (fun x => hπ x.val x.property) (fun y => hτ y.val y.property)
    hμatomS hνatomS hr hcop hβ
  have he := finite_test_support_bilinear μ ν f g (fun x y =>
    (Complex.exp (Complex.I * (2 * Real.pi *
      (((u : ℝ) / r + β) * τ y) : ℝ))) ^ (π x))
  rw [he] at hb
  simpa only [SX, SY, finite_test_support_energy] using hb
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_kernel_transform_nonzero_term {D X : Type*} [Fintype X]
    (μ : X → ℝ) (K : D → X → ℂ) (f : X → ℂ) (d : D)
    (hd : (∑ x, (μ x : ℂ) * K d x * f x) ≠ 0) :
    ∃ x, μ x ≠ 0 ∧ K d x ≠ 0 ∧ f x ≠ 0 := by
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨x, ?_, ?_, ?_⟩
  · intro he
    simp [he] at hx
  · intro he
    simp [he] at hx
  · intro he
    simp [he] at hx
section
variable
  {D X : Type*}
  [sharedInstance1 : Fintype X]
  (π : D → ℝ)
  (τ : X → ℝ)
  (μ : X → ℝ)
  (K : D → X → ℂ)
  (f : X → ℂ)
  (hK : ∀ d x, K d x ≠ 0 →
      0 < π d ∧ 0 < τ x ∧ |Real.log (π d) - Real.log (τ x)| ≤ Real.log 2)
include D X sharedInstance1 π τ μ K f hK
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_localized_kernel_transform_range
    {a b : ℝ} (hf : ∀ x, f x ≠ 0 → a ≤ τ x ∧ τ x ≤ b)
    (d : D) (hd : (∑ x, (μ x : ℂ) * K d x * f x) ≠ 0) :
    a / 2 ≤ π d ∧ π d ≤ 2 * b := by
  obtain ⟨x, _, hxK, hxf⟩ := finite_kernel_transform_nonzero_term μ K f d hd
  obtain ⟨hp, hq, hlog⟩ := hK d x hxK
  have hc := positive_log_distance_le_factor_two hp hq hlog
  have hs := hf x hxf
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_localized_kernel_transform_dyadic_support
    {U : ℝ} (hf : ∀ x, f x ≠ 0 → U ≤ τ x ∧ τ x ≤ 2 * U)
    (d : D) (hd : (∑ x, (μ x : ℂ) * K d x * f x) ≠ 0) :
    U / 2 ≤ π d ∧ π d ≤ 4 * U := by
  have h := log_localized_kernel_transform_range π τ μ K f hK hf d hd
  constructor <;> linarith
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_test_modulation_ne_zero_iff {X : Type*}
    (χ f : X → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) (x : X) :
    χ x * f x ≠ 0 ↔ f x ≠ 0 := by
  have hx : χ x ≠ 0 := by
    intro he
    have hn := hχ x
    simp [he] at hn
  simp only [ne_eq, mul_eq_zero, hx, false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_test_modulation_energy {X : Type*} [Fintype X]
    (μ : X → ℝ) (χ f : X → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) :
    (∑ x, μ x * ‖χ x * f x‖ ^ 2) = ∑ x, μ x * ‖f x‖ ^ 2 := by
  simp only [norm_mul, hχ, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_mellin_factor_norm (ζ p : ℝ) :
    ‖Complex.exp ((ζ * Real.log p : ℝ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero]
end
section
open Finset
open scoped Classical
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (hμ : ∀ i x, 0 ≤ μ i x)
  (hmass : ∀ i, ∑ y, μ i y = 1)
  (U : Finset I)
  (f : (∀ i, X i) → ℂ)
include I sharedInstance1 sharedInstance2 X sharedInstance4 μ hμ hmass U f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_complement_energy_add  :
    finiteWeightedEnergy (finiteProductWeight μ) (f - finiteCoordinateComponent μ U U.toList f) +
      finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ U U.toList f) =
      finiteWeightedEnergy (finiteProductWeight μ) f := by
  have he := finite_weighted_orthogonal_energy (U.powerset.erase U) (finiteProductWeight μ)
    (fun x => prod_nonneg (fun i _ => hμ i (x i)))
    (fun S => finiteCoordinateComponent μ S U.toList f)
    (fun S hS T hT hST => finite_coordinate_components_orthogonal μ hmass U.toList S T
      (by simpa using mem_powerset.mp (mem_erase.mp hS).2)
      (by simpa using mem_powerset.mp (mem_erase.mp hT).2) hST f f)
  rw [clean_component_erase_sum] at he
  rw [he, sum_erase_add _ _ (show U ∈ U.powerset by simp)]
  simpa using finite_coordinate_component_energy_sum μ hμ hmass U.toList U.nodup_toList f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_complement_energy_le  :
    finiteWeightedEnergy (finiteProductWeight μ) (f - finiteCoordinateComponent μ U U.toList f) ≤
      finiteWeightedEnergy (finiteProductWeight μ) f := by
  have he := finite_probe_complement_energy_add μ hμ hmass U f
  have hn : 0 ≤ finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ U U.toList f) :=
    sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun i _ => hμ i (x i)) (sq_nonneg _)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_complement_norm_le  :
    Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (f - finiteCoordinateComponent μ U U.toList f)) ≤
      Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) :=
  Real.sqrt_le_sqrt (finite_probe_complement_energy_le μ hμ hmass U f)
end
end
section
open Finset
open scoped Classical InnerProductSpace
section
variable
  {X : Type*}
  [sharedInstance1 : Fintype X]
  (w : X → ℝ)
  (hw : ∀ x, 0 ≤ w x)
include X sharedInstance1 w hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_vector_norm_energy  (f : X → ℂ) :
    ‖finiteMeasureVector w f‖ = Real.sqrt (finiteWeightedEnergy w f) := by
  unfold finiteWeightedEnergy
  rw [← finite_measure_vector_norm_sq w hw, Real.sqrt_sq (norm_nonneg _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_unit_multiplier_energy_le  (k : X → ℂ) (hk : ∀ x, ‖k x‖ ≤ 1)
    (f : X → ℂ) :
    finiteWeightedEnergy w (fun x => f x * k x) ≤ finiteWeightedEnergy w f := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hw x)
  rw [norm_mul, mul_pow]
  have h : ‖k x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (k x), hk x]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sq_nonneg ‖f x‖)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_raw_pairing_norm_le  (k : X → ℂ) (hk : ∀ x, ‖k x‖ ≤ 1)
    (f g : X → ℂ) :
    ‖cleanRawPairing w k f g‖ ≤
      Real.sqrt (finiteWeightedEnergy w f) * Real.sqrt (finiteWeightedEnergy w g) := by
  have he : cleanRawPairing w k f g =
      inner ℂ (finiteMeasureVector w f) (finiteMeasureVector w (fun x => g x * k x)) := by
    rw [finite_measure_vector_inner w hw]
    unfold cleanRawPairing
    apply sum_congr rfl
    intro x _
    ring
  rw [he]
  calc
    _ ≤ ‖finiteMeasureVector w f‖ * ‖finiteMeasureVector w (fun x => g x * k x)‖ :=
      norm_inner_le_norm _ _
    _ = Real.sqrt (finiteWeightedEnergy w f) *
        Real.sqrt (finiteWeightedEnergy w (fun x => g x * k x)) := by
      rw [finite_measure_vector_norm_energy w hw, finite_measure_vector_norm_energy w hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (finite_unit_multiplier_energy_le w hw k hk g)) (Real.sqrt_nonneg _)
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_conductor_pair_injective (d : ℕ) :
    Function.Injective (fun χ : DirichletCharacter ℂ d =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : (f : ℕ) × DirichletCharacter ℂ f)) := by
  intro χ ψ h
  have hh := congrArg (fun t : (f : ℕ) × DirichletCharacter ℂ f =>
    if ht : t.1 ∣ d then DirichletCharacter.changeLevel ht t.2 else 1) h
  simpa only [dif_pos χ.conductor_dvd_level, dif_pos ψ.conductor_dvd_level,
    DirichletCharacter.changeLevel_primitiveCharacter] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIPrimitiveConductorNormSum {Ω : Type*} (d : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) : ℝ := by
  classical
  exact ∑ f ∈ d.divisors.filter (fun f => 1 < f),
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
      ‖∑ t ∈ T.filter (fun t => (value t).Coprime (d / f)),
        μ t * ψ (value t : ZMod f)‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_conductor_norm_sum_le {Ω : Type*} (d : ℕ) [NeZero d]
    (C : Finset (DirichletCharacter ℂ d)) (hC : ∀ χ ∈ C, χ ≠ 1)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    (∑ χ ∈ C, ‖typeICharacterSum T μ value χ‖) ≤
      typeIPrimitiveConductorNormSum d T μ value := by
  classical
  let pair := fun χ : DirichletCharacter ℂ d =>
    (⟨χ.conductor, χ.primitiveCharacter⟩ : (f : ℕ) × DirichletCharacter ℂ f)
  let D : Finset ((f : ℕ) × DirichletCharacter ℂ f) :=
    (d.divisors.filter (fun f => 1 < f)).sigma (fun f =>
      (univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1))
  let w : ((f : ℕ) × DirichletCharacter ℂ f) → ℝ := fun x =>
    ‖∑ t ∈ T.filter (fun t => (value t).Coprime (d / x.1)),
      μ t * x.2 (value t : ZMod x.1)‖
  have hinj : Set.InjOn pair C := (character_conductor_pair_injective d).injOn
  have hsub : C.image pair ⊆ D := by
    intro x hx
    obtain ⟨χ, hχ, rfl⟩ := mem_image.mp hx
    apply mem_sigma.mpr
    constructor
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne d⟩,
        nonprincipal_conductor_one_lt χ (hC χ hχ)⟩
    · exact mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive,
        nonprincipal_primitiveCharacter_ne_one χ (hC χ hχ)⟩
  calc
    _ = ∑ x ∈ C.image pair, w x := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro χ _
      change ‖∑ t ∈ T, μ t * χ (value t : ZMod d)‖ = _
      rw [character_weighted_sum_eq_primitive_filtered]
    _ ≤ ∑ x ∈ D, w x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => norm_nonneg _)
    _ = typeIPrimitiveConductorNormSum d T μ value := by
      rw [show D = (d.divisors.filter (fun f => 1 < f)).sigma (fun f =>
        (univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)) from rfl,
        sum_sigma]
      rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_nonprincipal_norm_sum_le_conductors {Ω : Type*} (d : ℕ) [NeZero d]
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    typeINonprincipalNormSum d T μ value ≤ typeIPrimitiveConductorNormSum d T μ value := by
  classical
  unfold typeINonprincipalNormSum
  apply character_conductor_norm_sum_le
  intro χ hχ
  simpa only [mem_erase, mem_univ, and_true] using hχ
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_prime_shifted_intersection_moment (T S : Finset ℕ) (μ : ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (hS : ∀ q ∈ S, q.Prime) :
    (∑ u ∈ (T.filter (fun u => p ∣ 2*u + 1)).filter
      (fun u => ∀ q ∈ S, q ∣ 2*u + 1), μ u) =
      ((∑ u ∈ T, μ u) / ((p : ℝ) - 1)) * (∏ q ∈ S, 1 / ((q : ℝ) - 1)) +
        shiftedTotientSieveRemainder T μ (p * ∏ q ∈ S, q) := by
  have hfilter : (T.filter (fun u => p ∣ 2*u + 1)).filter
      (fun u => ∀ q ∈ S, q ∣ 2*u + 1) =
      T.filter (fun u => ∀ q ∈ insert p S, q ∣ 2*u + 1) := by
    ext u
    simp only [mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  rw [hfilter]
  have hpr : ∀ q ∈ insert p S, q.Prime := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hS q hq
  have hm := shifted_totient_intersection_moment T (insert p S) μ hpr
  rw [prod_insert hpS, prod_insert hpS] at hm
  convert hm using 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_fixed_prime_shifted_sieve :
    ∃ K : ℝ, 0 < K ∧ ∀ (P T : Finset ℕ) (μ : ℕ → ℝ) (p : ℕ)
      {z : ℝ} {h : ℕ},
      1 < z → 1 ≤ h → Even h → p.Prime → p ∉ P →
      (∀ q ∈ P, q.Prime) → (∀ q ∈ P, q ≠ 2) →
      (∀ q ∈ P, (q : ℝ) ≤ z) → (∀ u ∈ T, 0 ≤ μ u) →
      |(∑ u ∈ T.filter (fun u => p ∣ 2*u + 1 ∧ ∀ q ∈ P, ¬q ∣ 2*u + 1), μ u) -
          ((∑ u ∈ T, μ u) / ((p : ℝ) - 1)) *
            (∏ q ∈ P, (1 - 1 / ((q : ℝ) - 1)))| ≤
        ((∑ u ∈ T, μ u) / ((p : ℝ) - 1)) *
          (∏ q ∈ P, (1 - 1 / ((q : ℝ) - 1))) * K * Real.exp (-(h : ℝ)) +
          ∑ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)),
            |shiftedTotientSieveRemainder T μ (p*d)| := by
  obtain ⟨K, hK, hsieve⟩ := exists_odd_prime_reciprocal_sieve_events
  refine ⟨K, hK, ?_⟩
  intro P T μ p z h hz hh heven hp hpP hP hodd hPz hμ
  have hden : 0 < (p : ℝ) - 1 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hm : ∀ S ∈ P.powerset,
      (∑ u ∈ (T.filter (fun u => p ∣ 2*u + 1)).filter
        (fun u => ∀ q ∈ S, q ∣ 2*u + 1), μ u) =
        ((∑ u ∈ T, μ u) / ((p : ℝ) - 1)) * (∏ q ∈ S, 1 / ((q : ℝ) - 1)) +
          shiftedTotientSieveRemainder T μ (p * ∏ q ∈ S, q) := by
    intro S hS
    have hSP := mem_powerset.mp hS
    exact fixed_prime_shifted_intersection_moment T S μ hp (fun hpS => hpP (hSP hpS))
      (fun q hq => hP q (hSP hq))
  have hb := hsieve P (T.filter (fun u => p ∣ 2*u + 1)) μ
    (fun u q => q ∣ 2*u + 1) (fun d => shiftedTotientSieveRemainder T μ (p*d))
    hz (div_nonneg (sum_nonneg hμ) hden.le) hh heven hP hodd hPz
    (fun u hu => hμ u (mem_filter.mp hu).1) hm
  simpa only [filter_filter] using hb
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oddSquarefreeModuli (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun d => Squarefree d ∧ Odd d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_shifted_remainder_bound (T M : Finset ℕ) (μ : ℕ → ℝ)
    (hM : ∀ d ∈ M, 0 < d ∧ Odd d) :
    (∑ d ∈ M, |shiftedTotientSieveRemainder T μ d|) ≤
      (∑ d ∈ M, typeINonprincipalNormSum d T (fun u => (μ u : ℂ)) (fun u => u) /
        (d.totient : ℝ)) +
      ∑ d ∈ M, |(∑ u ∈ T.filter (fun u => Nat.Coprime d u), μ u) / (d.totient : ℝ) -
        (∑ u ∈ T, μ u) / (d.totient : ℝ)| := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hdecomp := @typeI_real_deviation_le ℕ d ⟨Nat.ne_of_gt (hM d hd).1⟩
    (hM d hd).2 T μ (fun u => u)
  have hfilter : T.filter (fun u => Nat.Coprime u d) =
      T.filter (fun u => Nat.Coprime d u) := by
    apply filter_congr
    intro u _
    exact Nat.coprime_comm
  rw [hfilter] at hdecomp
  unfold shiftedTotientSieveRemainder
  exact (abs_sub_le _ ((∑ u ∈ T.filter (fun u => Nat.Coprime d u), μ u) /
    (d.totient : ℝ)) _).trans (add_le_add hdecomp le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateNonprincipalTypeIMass (c L q : ℝ) (r jStar N : ℕ) : ℝ :=
  ∑ d ∈ oddSquarefreeModuli N,
    typeINonprincipalNormSum d (arithmeticProductWindow 1 (Real.exp L))
      (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
      (d.totient : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_typeI_remainder_bound {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 0 ≤ q → ∀ r jStar N : ℕ,
      (N : ℝ) ≤ Real.exp L →
      (∑ d ∈ oddSquarefreeModuli N,
        |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) d|) ≤
        candidateNonprincipalTypeIMass c L q r jStar N +
          candidateCoefficientWindowMass c L q r jStar *
            ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  filter_upwards [eventually_candidate_principal_coprime_loss hc] with L hprincipal
  intro q hq r jStar N hN
  have hM : ∀ d ∈ oddSquarefreeModuli N, 0 < d ∧ Odd d := by
    intro d hd
    exact ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2.2⟩
  apply (typeI_shifted_remainder_bound (arithmeticProductWindow 1 (Real.exp L))
    (oddSquarefreeModuli N) (candidateCoefficient c L q r jStar) hM).trans
  apply add_le_add le_rfl
  apply le_trans _ (hprincipal q hq r jStar N hN)
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
  · intro d _ _
    exact abs_nonneg _
end
section
open Finset Classical
universe uJ uK uP uA
section
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedGhostLedgerTarget [∀ g, DecidableEq (P g)] (j : J)
    (s : BoundedGhostJointLedgerState n M B)
    (e : FullMixedMemoryEvent n S B A Δ D (.inl j) (fun g => (s g).2)) :
    BoundedGhostJointLedgerState n M B :=
  boundedGhostJointTarget n M B s e.down
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedGhostFreshnessPhase (j : J)
    (s : BoundedGhostJointLedgerState n M B)
    (e : FullMixedMemoryEvent n S B A Δ D (.inl j) (fun g => (s g).2)) : ℂ :=
  if boundedGhostJointFresh n M B s e.down then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_freshness_phase_norm (j : J)
    (s : BoundedGhostJointLedgerState n M B)
    (e : FullMixedMemoryEvent n S B A Δ D (.inl j) (fun g => (s g).2)) :
    ‖fullMixedGhostFreshnessPhase n S B A Δ D j s e‖ ≤ 1 := by
  unfold fullMixedGhostFreshnessPhase
  split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_sum_ulift [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)]
    [∀ k c, Fintype (A k c)] (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (F : CoupledGhostEvent M B s → ℂ) :
    let _ : ∀ (k : J ⊕ K) x, Fintype (FullMixedMemoryEvent n S B A Δ D k x) :=
      fullMixedMemoryEventFintype n S B A Δ D
    (∑ e : FullMixedMemoryEvent n S B A Δ D (.inl j) s, F e.down) =
      ∑ e : CoupledGhostEvent M B s, F e := by
  let _ : ∀ (k : J ⊕ K) x, Fintype (FullMixedMemoryEvent n S B A Δ D k x) :=
    fullMixedMemoryEventFintype n S B A Δ D
  refine Eq.trans ?_ (Equiv.sum_comp
    (Equiv.ulift : ULift.{uA} (CoupledGhostEvent M B s) ≃ CoupledGhostEvent M B s) F)
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_ledger_event_sum [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (j : J) (F : GlobalBirthJointState (fun g p => ZMod (n g p)) → ℂ)
    (s : BoundedGhostJointLedgerState n M B) :
    let _ : ∀ (k : J ⊕ K) x, Fintype (FullMixedMemoryEvent n S B A Δ D k x) :=
      fullMixedMemoryEventFintype n S B A Δ D
    (∑ e : FullMixedMemoryEvent n S B A Δ D (.inl j) (fun g => (s g).2),
      (fullMixedMemoryEventWeight n S B A Δ D ω μ q ρ V (.inl j) (fun g => (s g).2) e : ℂ) *
        fullMixedGhostFreshnessPhase n S B A Δ D j s e *
        F (boundedGhostJointDecode n M B (fullMixedGhostLedgerTarget n S B A Δ D j s e))) =
    ∑ e : CoupledGhostEvent M B (fun g => (s g).2),
      (coupledGhostJointEventWeight
        (fun g => physicalGhostRetention (n g) (q j) ρ)
        (fun g => physicalGhostTermination (n g) (q j) ρ)
        (fun g => physicalGhostBirth (n g) (q j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) M B (fun g => (s g).2) e : ℂ) *
      (if boundedGhostJointFresh n M B s e then 1 else 0) *
        F (boundedGhostJointDecode n M B (boundedGhostJointTarget n M B s e)) := by
  let _ : ∀ (k : J ⊕ K) x, Fintype (FullMixedMemoryEvent n S B A Δ D k x) :=
    fullMixedMemoryEventFintype n S B A Δ D
  dsimp only
  simpa only [fullMixedMemoryEventWeight, fullMixedGhostFreshnessPhase, fullMixedGhostLedgerTarget] using
    full_mixed_ghost_sum_ulift n S B A Δ D j (fun g => (s g).2)
      (fun e => (coupledGhostJointEventWeight
        (fun g => physicalGhostRetention (n g) (q j) ρ)
        (fun g => physicalGhostTermination (n g) (q j) ρ)
        (fun g => physicalGhostBirth (n g) (q j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) M B (fun g => (s g).2) e : ℂ) *
        (if boundedGhostJointFresh n M B s e then 1 else 0) *
        F (boundedGhostJointDecode n M B (boundedGhostJointTarget n M B s e)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_raw_visit_events [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
    (ω : ∀ k c, A k c → ℝ) (β : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (j : J) (a : ∀ g, P g → Bool) (hV : ∀ g, V g ≠ 0)
    (F : GlobalBirthJointState (fun g p => ZMod (n g p)) → ℂ)
    (s : BoundedGhostJointLedgerState n M B) :
    let _ : ∀ (k : J ⊕ K) x, Fintype (FullMixedMemoryEvent n S B A Δ D k x) :=
      fullMixedMemoryEventFintype n S B A Δ D
    globalBirthJointCutRawRow
      (fun g => GlobalBirthRawStep.visit (a := a g) (fun _ => 0) (β g)
        (1 - q j) (V g) ρ (hV g) B) B B F (boundedGhostJointDecode n M B s) =
    ∑ e : FullMixedMemoryEvent n S B A Δ D (.inl j) (fun g => (s g).2),
      (fullMixedMemoryEventWeight n S B A Δ D ω (fun g p => β g p / V g) q ρ V
        (.inl j) (fun g => (s g).2) e : ℂ) *
      fullMixedGhostFreshnessPhase n S B A Δ D j s e *
        F (boundedGhostJointDecode n M B (fullMixedGhostLedgerTarget n S B A Δ D j s e)) := by
  let _ : ∀ (k : J ⊕ K) x, Fintype (FullMixedMemoryEvent n S B A Δ D k x) :=
    fullMixedMemoryEventFintype n S B A Δ D
  dsimp only
  refine Eq.trans ?_ (full_mixed_ghost_ledger_event_sum n S B A Δ D ω
    (fun g p => β g p / V g) q ρ V j F s).symm
  simpa only [sub_sub_cancel] using global_birth_joint_visit_bounded_events n β
    (fun _ => 1 - q j) V (fun _ => ρ) M B a hV F s
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_zero_of_right_discarded {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (Q : ℕ) (h : ℝ) (kept : Finset ℤ)
    (x y : ∀ i, P i) (hy : upperLogCell h (Real.log (∏ i, (y i).val : ℕ)) ∉ kept) :
    primeProductIdealKernel P V Q h kept x y = 0 := by
  unfold primeProductIdealKernel finiteCellFrameKernel
  split_ifs with hxy
  · have he : upperLogCell h (Real.log (∏ i, (x i).val : ℕ)) =
        upperLogCell h (Real.log (∏ i, (y i).val : ℕ)) := hxy.1
    have hm : upperLogCell h (Real.log (∏ i, (x i).val : ℕ)) ∈ kept := hxy.2
    rw [he] at hm
    exact (hy hm).elim
  · rfl
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (KA : X → X → ℂ)
  (KB : Y → Y → ℂ)
  (x : X)
  (y : Y)
  (F : X → Y → ℂ)
include X Y sharedInstance1 sharedInstance2 μ ν KA KB x y F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_zero_left  (hzero : ∀ d, KA d x = 0) :
    finiteTwoKernelAverage μ ν KA KB x y F = 0 := by
  simp only [finiteTwoKernelAverage, hzero, mul_zero, zero_mul, Finset.sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_zero_right  (hzero : ∀ e, KB e y = 0) :
    finiteTwoKernelAverage μ ν KA KB x y F = 0 := by
  simp only [finiteTwoKernelAverage, hzero, mul_zero, zero_mul, Finset.sum_const_zero]
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteKernelTestTransform {X : Type*} [Fintype X]
    (μ : X → ℝ) (K : X → X → ℂ) (f : X → ℂ) (d : X) : ℂ :=
  ∑ x, (μ x : ℂ) * K d x * f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_four_swap {A B C D M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid M]
    (F : A → B → C → D → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc
    _ = ∑ ab : A × B, ∑ cd : C × D, F ab.1 ab.2 cd.1 cd.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ cd : C × D, ∑ ab : A × B, F ab.1 ab.2 cd.1 cd.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (KA : X → X → ℂ)
  (KB : Y → Y → ℂ)
include X Y sharedInstance1 sharedInstance2 μ ν KA KB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_pairing_fubini
    (f : X → ℂ) (g : Y → ℂ) (F : X → Y → ℂ) :
    (∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      finiteTwoKernelAverage μ ν KA KB x y F) =
    ∑ d, ∑ e, ((μ d : ℂ) * finiteKernelTestTransform μ KA f d) *
      ((ν e : ℂ) * finiteKernelTestTransform ν KB g e) * F d e := by
  simp only [finiteTwoKernelAverage, finiteKernelTestTransform, Finset.mul_sum, Finset.sum_mul]
  rw [finite_sum_four_swap]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_pairing_modulated
    (f χ : X → ℂ) (g ψ : Y → ℂ) (F : X → Y → ℂ) :
    (∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      finiteTwoKernelAverage μ ν KA KB x y (fun d e => χ d * ψ e * F d e)) =
    ∑ d, ∑ e, ((μ d : ℂ) * (χ d * finiteKernelTestTransform μ KA f d)) *
      ((ν e : ℂ) * (ψ e * finiteKernelTestTransform ν KB g e)) * F d e := by
  rw [finite_two_kernel_pairing_fubini]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring
end
end
section
open Finset
open scoped Classical
section Full
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ)
  {M : Fin N → ℕ} (S : (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → Fin N → ℤ)
  (target : (g : Fin N) → Fin (S g)ᶜ.card → P g)
  (H : (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullEdgeLedgerPhase
    (e : FullActiveEdgeEvent n S B A Δ D x) : ℂ :=
  ∏ g, globalBirthBoundedEdgePhase (n g)
    (Δ (productActiveMemorySplit S B x).1 e.1 g)
    (D (productActiveMemorySplit S B x).1 e.1 g) (S g)ᶜ.card B (target g) (H g)
    ((productActiveMemorySplit S B x).2 g)
    (e.2 g).1 (e.2 g).2.1 (e.2 g).2.2.1 (e.2 g).2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] [∀ c, Fintype (A c)] in
theorem full_edge_ledger_phase_norm_le
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    ‖fullEdgeLedgerPhase n S B A Δ D target H x e‖ ≤ 1 := by
  unfold fullEdgeLedgerPhase
  rw [norm_prod]
  apply prod_le_one₀
  · intro g _
    exact norm_nonneg _
  · intro g _
    exact global_birth_bounded_edge_phase_norm_le _ _ _ _ _ _ _ _ _ _ _ _
end Full
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_zmod {r : ℕ} [NeZero r] (u : ℤ) (n : ℕ) :
    (AddChar.zmod r (u : ZMod r) (n : ZMod r) : ℂ) =
      Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * n) : ℝ)) := by
  have ht := congrArg (fun z : Circle => (z : ℂ)) (AddChar.zmod_intCast r u (n : ℤ))
  simp only [Int.cast_natCast, Circle.coe_exp] at ht
  rw [ht]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_unit_character_expansion {r Q : ℕ} (hr : 0 < r) (hrQ : r ≤ Q)
    (u : ℤ) :
    ∃ c : AddChar (Additive (ZMod r)ˣ) ℂ → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (Q : ℝ) ∧
      ∀ n : ℕ, n.Coprime r →
        (∑ ψ, c ψ * unitAddCharDirichlet ψ (n : ZMod r)) =
          Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * n) : ℝ)) := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  obtain ⟨c, hc, he⟩ := finite_unit_character_expansion hr hrQ
    (fun z => (AddChar.zmod r (u : ZMod r) z : ℂ)) (fun v => (Circle.norm_coe _).le)
  exact ⟨c, hc, fun n hn => (he n hn).trans (rational_phase_zmod u n)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_bilinear_character_expansion {r Q : ℕ} (hr : 0 < r) (hrQ : r ≤ Q)
    (u : ℤ) :
    ∃ c : AddChar (Additive (ZMod r)ˣ) ℂ → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (Q : ℝ) ∧
      ∀ m n : ℕ, m.Coprime r → n.Coprime r →
        (∑ ψ, c ψ * unitAddCharDirichlet ψ (m : ZMod r) *
          unitAddCharDirichlet ψ (n : ZMod r)) =
          Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (m * n)) : ℝ)) := by
  obtain ⟨c, hc, he⟩ := rational_unit_character_expansion hr hrQ u
  refine ⟨c, hc, ?_⟩
  intro m n hm hn
  simpa only [Nat.cast_mul, map_mul, mul_assoc] using he (m * n) (hm.mul_left hn)
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_signed_cancellation_bound {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ y, μ i y = 1)
    (U V : Finset I) (k : (∀ i, X i) → ℂ)
    (K : Finset I → Finset I → (∀ i, X i) → (∀ i, X i) → ℂ)
    (f g : (∀ i, X i) → ℂ)
    (hzero : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets U, ∀ B ∈ cleanNonemptySubsets V,
        ¬(A ⊆ U \ S ∧ B ⊆ V \ T) →
        cleanKernelPairing (finiteProductWeight μ) (K A B)
          (finiteCoordinateComponent μ S U.toList f)
          (finiteCoordinateComponent μ T V.toList g) = 0)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets (U \ S), ∀ B ∈ cleanNonemptySubsets (V \ T),
        ‖cleanKernelPairing (finiteProductWeight μ) (K A B)
            (finiteCoordinateComponent μ S U.toList f)
            (finiteCoordinateComponent μ T V.toList g) -
          cleanRawPairing (finiteProductWeight μ) k
            (finiteCoordinateComponent μ S U.toList f)
            (finiteCoordinateComponent μ T V.toList g)‖ ≤
        ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
          (finiteCoordinateComponent μ S U.toList f)) *
          Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
            (finiteCoordinateComponent μ T V.toList g))) :
    ‖cleanRawPairing (finiteProductWeight μ) k f g -
      ∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
        (-1 : ℂ) ^ (A.card + B.card) * cleanKernelPairing (finiteProductWeight μ) (K A B) f g‖ ≤
      ‖cleanRawPairing (finiteProductWeight μ) k (finiteCoordinateComponent μ U U.toList f) g +
        cleanRawPairing (finiteProductWeight μ) k
          (f - finiteCoordinateComponent μ U U.toList f) (finiteCoordinateComponent μ V V.toList g)‖ +
      (3 : ℝ) ^ (U.card + V.card) * ε *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) := by
  let r S T := cleanRawPairing (finiteProductWeight μ) k
    (finiteCoordinateComponent μ S U.toList f) (finiteCoordinateComponent μ T V.toList g)
  let q S T A B := cleanKernelPairing (finiteProductWeight μ) (K A B)
    (finiteCoordinateComponent μ S U.toList f) (finiteCoordinateComponent μ T V.toList g)
  have h := clean_signed_pattern_block_bound U V r q hzero
    (ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) *
      Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g))
    (mul_nonneg (mul_nonneg hε (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (fun S hS T hT A hA B hB => finite_probe_comparison_error_uniform μ hμ hmass U V S T
      (mem_powerset.mp hS) (mem_powerset.mp hT) f g ε hε _ (herr S hS T hT A hA B hB))
  unfold cleanSignedPatternBlock at h
  dsimp only [r, q] at h
  rw [clean_raw_component_pairing_sum] at h
  simp_rw [clean_kernel_component_pairing_sum] at h
  rw [clean_raw_component_exceptional_pairing] at h
  simpa only [mul_assoc] using h
end
section
open Finset Classical
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullMemoryState {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B) :
    ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B :=
  fun g => (fun i => L g (physicalFullSlotIndex (C g) i), q g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_memory_state_unshared {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B) (g : G) :
    ((productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
      (physicalFullMemoryState C L q)).2 g).1 =
    (physicalGroupUnsharedEmbedding C L g) ∘
      finCongr (physical_full_unshared_indices_card (ell := ell) (C g)) := by
  funext i
  change L g (physicalFullSlotIndex (C g)
    ((physicalFullSharedIndices (C g))ᶜ.equivFin.symm i).val) = _
  rw [physical_full_slot_index_unshared]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_memory_state_total {G : Type*} [Fintype G] {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B) :
    productTotalMemory (physicalFullMemoryState C L q) = ∑ g, (q g).1.val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_memory_state_shared {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (hshared : physicalSharedCompatible C L R)
    (q r : ∀ g, BoundedOrderedTuple (Z g) B) :
    (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
      (physicalFullMemoryState C L q)).1 =
    (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
      (physicalFullMemoryState C R r)).1 := by
  funext g i
  let j := ((physicalFullSharedIndices (ell := ell) (C g)).equivFin.symm i).val
  change L g (physicalFullSlotIndex (C g) j) = R g (physicalFullSlotIndex (C g) j)
  have hj : physicalFullSlotIndex (C g) j ∈ physicalSharedSlots (C g) :=
    (physical_full_slot_index_shared_iff (C g) j).mpr
      ((physicalFullSharedIndices (ell := ell) (C g)).equivFin.symm i).property
  obtain ⟨s, hs, he⟩ := (physical_mem_shared_slots_iff (C g) _).mp hj
  rw [he]
  exact hshared g s hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_memory_state_weight {G : Type*} [Fintype G] {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B)
    (μ : ∀ g, ↥(P g) → ℝ) (ν : ∀ g, Z g → ℝ) :
    productMemoryWeight μ ν (physicalFullMemoryState C L q) =
      ∏ g, (∏ i : PhysicalSlots J ell, μ g (L g i)) * boundedOrderedMemoryWeight (ν g) (q g) := by
  apply prod_congr rfl
  intro g _
  change (∏ i, μ g (L g (physicalFullSlotIndex (C g) i))) * _ = _
  rw [(physicalFullSlotIndex (C g)).prod_comp (fun i => μ g (L g i))]
  rfl
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_dyad_coefficient_le {U V r L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hr : 0 < r) (hL : 1 ≤ L) :
    ((1 + 3 * V / r) * (2 * U + 2 * r * L)) / (U * V) ≤
      6 * L * (1 / r + 1 / U + 1 / V + r / (U * V)) := by
  apply (div_le_iff₀ (mul_pos hU hV)).mpr
  have he : 6 * L * (1 / r + 1 / U + 1 / V + r / (U * V)) * (U * V) =
      (3 * (1 + V / r)) * (2 * L * (U + r)) := by
    field_simp
    ring
  rw [he]
  apply mul_le_mul
  · have heq : 1 + 3 * V / r = 3 * (1 + V / r) - 2 := by ring
    rw [heq]
    linarith
  · nlinarith [mul_nonneg hU.le (sub_nonneg.mpr hL)]
  · positivity
  · positivity
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (π : X → ℕ)
  (τ : Y → ℕ)
  (U V : ℕ)
  (hU : 0 < U)
  (hV : 0 < V)
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (hμ : ∀ x, 0 ≤ μ x)
  (hν : ∀ y, 0 ≤ ν y)
  (f : X → ℂ)
  (g : Y → ℂ)
  (hπrange : ∀ x, f x ≠ 0 → U ≤ π x ∧ π x < 2 * U)
  (hτrange : ∀ y, g y ≠ 0 → V ≤ τ y ∧ τ y < 2 * V)
  {C D : ℝ}
  (hC : 0 ≤ C)
  (hD : 0 ≤ D)
  (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
  (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
  {u : ℤ}
  {r : ℕ}
  (hr : 0 < r)
  (hcop : (r : ℤ).gcd u = 1)
  {β : ℝ}
  (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
include X Y sharedInstance1 sharedInstance2 π τ U V hU hV μ ν hμ hν f g hπrange hτrange C D hC hD hμatom hνatom u r hr hcop β hβ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_weighted_product_dyadic_bound
     :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      (Complex.exp (Complex.I * (2 * Real.pi *
        (((u : ℝ) / r + β) * τ y) : ℝ))) ^ (π x)‖ ^ 2 ≤
      ((1 + 3 * (V : ℝ) / r) *
        (2 * (U : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))) *
          ((C / U) * ∑ x, μ x * ‖f x‖ ^ 2) *
          ((D / V) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  apply supported_weighted_product_rational_bilinear_bound π τ U U (V : ℤ) V
    μ ν hμ hν f g
  · intro x hx
    have hp := hπrange x hx
    omega
  · intro y hy
    obtain ⟨hlo, hhi⟩ := hτrange y hy
    constructor
    · exact_mod_cast hlo
    · have hbound : τ y ≤ V + V := by omega
      exact_mod_cast hbound
  · exact hC
  · exact hD
  · exact_mod_cast hU
  · exact_mod_cast hV
  · intro x hx
    exact_mod_cast (hπrange x hx).1
  · intro y hy
    exact_mod_cast (hτrange y hy).1
  · exact hμatom
  · exact hνatom
  · exact hr
  · exact hcop
  · exact hβ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_weighted_product_dyadic_clean_bound
     :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      (Complex.exp (Complex.I * (2 * Real.pi *
        (((u : ℝ) / r + β) * τ y) : ℝ))) ^ (π x)‖ ^ 2 ≤
      6 * C * D * (1 + Real.log r) *
        (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (V : ℝ) + (r : ℝ) / ((U : ℝ) * V)) *
        (∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2 := by
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hL : 1 ≤ 1 + Real.log (r : ℝ) := by
    have hl := Real.log_nonneg (by exact_mod_cast hr : (1 : ℝ) ≤ r)
    linarith
  have hc := rational_dyad_coefficient_le hUR hVR hrR hL
  have hEx : 0 ≤ ∑ x, μ x * ‖f x‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  have hEy : 0 ≤ ∑ y, ν y * ‖g y‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _))
  have hm := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (mul_nonneg (mul_nonneg hC hD) hEx) hEy)
  have hb := supported_weighted_product_dyadic_bound π τ U V hU hV
    μ ν hμ hν f g hπrange hτrange hC hD hμatom hνatom hr hcop hβ
  apply hb.trans
  convert hm using 1 <;> ring
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_exceptional_pairing_envelope {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ y, μ i y = 1)
    (U V : Finset I) (k : (∀ i, X i) → ℂ) (hk : ∀ x, ‖k x‖ ≤ 1)
    (f g : (∀ i, X i) → ℂ) (a b θA θB : ℝ)
    (hf : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) ≤ a)
    (hg : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) ≤ b)
    (hA : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ U U.toList f)) ≤ θA * a)
    (hB : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ V V.toList g)) ≤ θB * b) :
    ‖cleanRawPairing (finiteProductWeight μ) k (finiteCoordinateComponent μ U U.toList f) g +
      cleanRawPairing (finiteProductWeight μ) k
        (f - finiteCoordinateComponent μ U U.toList f) (finiteCoordinateComponent μ V V.toList g)‖ ≤
      (θA + θB) * a * b := by
  have hw : ∀ x, 0 ≤ finiteProductWeight μ x := fun x => prod_nonneg (fun i _ => hμ i (x i))
  have ha : 0 ≤ a := (Real.sqrt_nonneg _).trans hf
  have hθa : 0 ≤ θA * a := (Real.sqrt_nonneg _).trans hA
  calc
    _ ≤ ‖cleanRawPairing (finiteProductWeight μ) k (finiteCoordinateComponent μ U U.toList f) g‖ +
        ‖cleanRawPairing (finiteProductWeight μ) k
          (f - finiteCoordinateComponent μ U U.toList f) (finiteCoordinateComponent μ V V.toList g)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ U U.toList f)) *
          Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) +
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (f - finiteCoordinateComponent μ U U.toList f)) *
          Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ V V.toList g)) :=
      (add_le_add) (clean_raw_pairing_norm_le _ hw k hk _ _) (clean_raw_pairing_norm_le _ hw k hk _ _)
    _ ≤ (θA * a) * b + a * (θB * b) := by
      apply add_le_add
      · exact mul_le_mul hA hg (Real.sqrt_nonneg _) hθa
      · exact mul_le_mul ((finite_probe_complement_norm_le μ hμ hmass U f).trans hf) hB
          (Real.sqrt_nonneg _) ha
    _ = _ := by ring
end
section
open Finset
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_sieve_moduli_subset (P : Finset ℕ) (D : ℝ) (N : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) (hDN : D ≤ (N : ℝ)) :
    blockSieveModuli P D ⊆ oddSquarefreeModuli N := by
  have hprod : Odd (∏ p ∈ P, p) := by
    apply prod_induction (fun p : ℕ => p) Odd
    · intro a b ha hb
      exact ha.mul hb
    · decide
    · intro p hp
      exact (hP p hp).odd_of_ne_two (hodd p hp)
  intro d hd
  obtain ⟨hd0, hdD, hdsq, hdvd⟩ := block_sieve_modulus_properties P hP D hd
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hd0, Nat.cast_le.mp (hdD.trans hDN)⟩, hdsq, ?_⟩
  exact hprod.of_dvd_nat hdvd
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrimitiveTypeIMass (c L q : ℝ) (r jStar N : ℕ) : ℝ :=
  ∑ d ∈ oddSquarefreeModuli N,
    typeIPrimitiveConductorNormSum d (arithmeticProductWindow 1 (Real.exp L))
      (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
      (d.totient : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_nonprincipal_typeI_mass_le_primitive (c L q : ℝ) (r jStar N : ℕ) :
    candidateNonprincipalTypeIMass c L q r jStar N ≤
      candidatePrimitiveTypeIMass c L q r jStar N := by
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  exact div_le_div_of_nonneg_right
    (@typeI_nonprincipal_norm_sum_le_conductors ℕ d ⟨hd0.ne'⟩
      (arithmeticProductWindow 1 (Real.exp L))
      (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u))
    (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_typeI_remainder_le_primitive {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 0 ≤ q → ∀ r jStar N : ℕ,
      (N : ℝ) ≤ Real.exp L →
      (∑ d ∈ oddSquarefreeModuli N,
        |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) d|) ≤
        candidatePrimitiveTypeIMass c L q r jStar N +
          candidateCoefficientWindowMass c L q r jStar *
            ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  filter_upwards [eventually_candidate_typeI_remainder_bound hc] with L hL
  intro q hq r jStar N hN
  exact (hL q hq r jStar N hN).trans
    (add_le_add (candidate_nonprincipal_typeI_mass_le_primitive c L q r jStar N) le_rfl)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeKernelError (C : ℝ) (Q : ℕ) (V a ξ : ℝ) : ℝ :=
  (Q * Q : ℕ) * (((C / V) * a ^ (-(1 : ℝ) / 32) *
    (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_error_nonneg {C V a ξ : ℝ} {Q : ℕ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (ha : 2 ≤ a) (hξ : 0 ≤ ξ) (hQ : 0 < Q) :
    0 ≤ primeKernelError C Q V a ξ := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hq : (1 : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast Nat.mul_pos hQ hQ
  have hlogq := Real.log_nonneg hq
  unfold primeKernelError
  positivity
end
section
open Finset Classical
universe uK uA
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
variable {K : Type uK} {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels (fun g => ↥(P g)) (S k) → Type uA)
  [∀ k c, Fintype (A k c)]
  (ΔE DE : ∀ k c, A k c → Fin N → ℤ)
end ResiduePath
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_kernel_supported_rational_bound
    {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (a N : ℕ) (A : ℤ) (V : ℕ)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (KA : X → X → ℂ) (KB : Y → Y → ℂ) (f : X → ℂ) (g : Y → ℂ)
    (χ : X → ℂ) (ψ : Y → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) (hψ : ∀ y, ‖ψ y‖ = 1)
    (hπrange : ∀ x, finiteKernelTestTransform μ KA f x ≠ 0 → a ≤ π x ∧ π x < a + N)
    (hτrange : ∀ y, finiteKernelTestTransform ν KB g y ≠ 0 →
      A ≤ (τ y : ℤ) ∧ (τ y : ℤ) ≤ A + (V : ℤ))
    {C D P Q BA BB : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hπ : ∀ x, finiteKernelTestTransform μ KA f x ≠ 0 → P ≤ (π x : ℝ))
    (hτ : ∀ y, finiteKernelTestTransform ν KB g y ≠ 0 → Q ≤ (τ y : ℝ))
    (hEA : (∑ x, μ x * ‖finiteKernelTestTransform μ KA f x‖ ^ 2) ≤
      BA * ∑ x, μ x * ‖f x‖ ^ 2)
    (hEB : (∑ y, ν y * ‖finiteKernelTestTransform ν KB g y‖ ^ 2) ≤
      BB * ∑ y, ν y * ‖g y‖ ^ 2)
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      finiteTwoKernelAverage μ ν KA KB x y (fun d e => χ d * ψ e *
        (Complex.exp (Complex.I * (2 * Real.pi *
          (((u : ℝ) / r + β) * τ e) : ℝ))) ^ (π d))‖ ^ 2 ≤
      ((1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))) *
          ((C / P) * BA * ∑ x, μ x * ‖f x‖ ^ 2) *
          ((D / Q) * BB * ∑ y, ν y * ‖g y‖ ^ 2) := by
  rw [finite_two_kernel_pairing_modulated]
  have hb := supported_weighted_product_rational_bilinear_bound π τ a N A V μ ν hμ hν
    (fun x => χ x * finiteKernelTestTransform μ KA f x)
    (fun y => ψ y * finiteKernelTestTransform ν KB g y)
    (fun x hx => hπrange x ((unit_test_modulation_ne_zero_iff χ _ hχ x).mp hx))
    (fun y hy => hτrange y ((unit_test_modulation_ne_zero_iff ψ _ hψ y).mp hy))
    hC hD hP hQ
    (fun x hx => hπ x ((unit_test_modulation_ne_zero_iff χ _ hχ x).mp hx))
    (fun y hy => hτ y ((unit_test_modulation_ne_zero_iff ψ _ hψ y).mp hy))
    hμatom hνatom hr hcop hβ
  rw [unit_test_modulation_energy μ χ _ hχ, unit_test_modulation_energy ν ψ _ hψ] at hb
  have hR : 0 ≤ (1 + 3 * (V : ℝ) / r) *
      (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r)) := by
    have hl := Real.log_nonneg (by exact_mod_cast hr : (1 : ℝ) ≤ r)
    positivity
  have hCP : 0 ≤ C / P := div_nonneg hC hP.le
  have hDQ : 0 ≤ D / Q := div_nonneg hD hQ.le
  have hTA : 0 ≤ ∑ x, μ x * ‖finiteKernelTestTransform μ KA f x‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  have hTB : 0 ≤ ∑ y, ν y * ‖finiteKernelTestTransform ν KB g y‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _))
  have hCA := mul_le_mul_of_nonneg_left hEA hCP
  have hCB := mul_le_mul_of_nonneg_left hEB hDQ
  have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hCA hR) hCB
    (mul_nonneg hDQ hTB) (mul_nonneg hR ((mul_nonneg hCP hTA).trans hCA))
  exact hb.trans (by simpa only [mul_assoc] using hbound)
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_edge_ledger_target_of_nonzero {P : Type*} [DecidableEq P]
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) (target : Fin t → P) (H : Finset P)
    (μ : P → ℝ) (ρ V : ℝ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s)
    (hw : unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e ≠ 0)
    (hphase : globalBirthBoundedEdgePhase n Δ D t B target H s
      e.1 e.2.1 e.2.2.1 e.2.2.2 ≠ 0) :
    (unrestrictedBoundedEventTarget n Δ D t B s e).1 = target := by
  have hout : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1).1 ≤ B := by
    by_contra h
    apply hw
    simp only [unrestrictedBoundedEventWeight, h, and_false, if_false]
  have ht : unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2 = target ∧
      (∀ i, e.2.2.2 i ∉ H) := by
    by_contra h
    apply hphase
    simp only [globalBirthBoundedEdgePhase, h, if_false]
  simpa only [unrestrictedBoundedEventTarget, dif_pos hout] using ht.1
section Full
variable {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
  (target : (g : Fin N) → Fin (S g)ᶜ.card → P g)
  (H : (g : Fin N) → Finset (P g))
  (ω : ∀ c, A c → ℝ) (μ : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullActiveEdgeEvent n S B A Δ D x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, DecidableEq (P g)] in
theorem full_edge_ledger_local_weight_ne_zero
    (hw : fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e ≠ 0) (g : Fin N) :
    unrestrictedBoundedEventWeight (n g)
      (Δ (productActiveMemorySplit S B x).1 e.1 g)
      (D (productActiveMemorySplit S B x).1 e.1 g) (μ g) ρ (V g) (S g)ᶜ.card B
      ((productActiveMemorySplit S B x).2 g) (e.2 g) ≠ 0 := by
  intro hz
  apply hw
  rw [fullActiveEdgeEventWeight_full_caps]
  split_ifs
  · rw [prod_eq_zero (mem_univ g) hz, mul_zero]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_ledger_target_of_nonzero
    (hw : fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e ≠ 0)
    (hphase : fullEdgeLedgerPhase n S B A Δ D target H x e ≠ 0) (g : Fin N) :
    ((productActiveMemorySplit S B (fullActiveEdgeEventTarget n S B A Δ D x e)).2 g).1 =
      target g := by
  have hp : globalBirthBoundedEdgePhase (n g)
      (Δ (productActiveMemorySplit S B x).1 e.1 g)
      (D (productActiveMemorySplit S B x).1 e.1 g) (S g)ᶜ.card B (target g) (H g)
      ((productActiveMemorySplit S B x).2 g)
      (e.2 g).1 (e.2 g).2.1 (e.2 g).2.2.1 (e.2 g).2.2.2 ≠ 0 := by
    intro hz
    apply hphase
    exact prod_eq_zero (mem_univ g) hz
  unfold fullActiveEdgeEventTarget
  rw [Equiv.apply_symm_apply]
  exact bounded_edge_ledger_target_of_nonzero _ _ _ _ _ _ _ _ _ _ _ _
    (full_edge_ledger_local_weight_ne_zero n S B A Δ D ω μ ρ V x e hw g) hp
end Full
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_shared_label_product {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B) (g : G) :
    (∏ i, ((productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
      (physicalFullMemoryState C L q)).1 g i).val) =
    ∏ j ∈ univ \ C g, (L g (Sum.inl j)).val := by
  let S := physicalFullSharedIndices (ell := ell) (C g)
  let T := physicalSharedSlots (ell := ell) (C g)
  change (∏ i : Fin S.card, (L g (physicalFullSlotIndex (C g) (S.equivFin.symm i).val)).val) = _
  calc
    _ = ∏ i : Fin S.card, (L g (physicalFullSharedEquiv (C g) (S.equivFin.symm i)).val).val := by
      apply prod_congr rfl
      intro i _
      exact congrArg (fun s => (L g s).val)
        (finite_partition_equiv_left S T (physicalFullSharedEquiv (C g))
          (physicalFullUnsharedEquiv (C g)) (S.equivFin.symm i))
    _ = ∏ i : T, (L g i.val).val :=
      (S.equivFin.symm.trans (physicalFullSharedEquiv (C g))).prod_comp (fun i => (L g i.val).val)
    _ = ∏ i ∈ T, (L g i).val := prod_coe_sort T (fun i => (L g i).val)
    _ = _ := by simp only [T, physicalSharedSlots, prod_map, Function.Embedding.inl_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSharedD {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (c : SharedActiveLabels (fun g => ↥(P g)) (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) : ℕ :=
  ∏ g, (∏ i, (c g i).val) * ∏ j : C g, (aux g j).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_shared_D_eq {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell)
    (q : ∀ g, BoundedOrderedTuple (Z g) B) (aux : PhysicalAuxLabels P C) :
    physicalFullSharedD C
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (physicalFullMemoryState C L q)).1 aux = physicalD C L aux := by
  unfold physicalFullSharedD physicalD physicalGroupD
  apply prod_congr rfl
  intro g _
  rw [physical_full_shared_label_product]
end
section
open Finset
open scoped Classical
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_split_state_eq {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B) (g : G) :
    (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
      (physicalFullMemoryState C L q)).2 g =
    ((activeEmbeddingSizeCast (physical_full_unshared_indices_card (ell := ell) (C g)).symm
      (physicalGroupUnsharedEmbedding C L g) : Fin (physicalFullSharedIndices (C g))ᶜ.card → ↥(P g)), q g) := by
  apply Prod.ext
  · rw [physical_full_memory_state_unshared]
    funext i
    symm
    exact active_embedding_size_cast_apply _ _ i
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_split_edge_bounded_events {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hlist : physicalListAdmissible C aux L R)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (a b k : ℤ) (hstep : b = a + k * (physicalD C L aux : ℤ))
    (q : ∀ g, BoundedOrderedTuple (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (g : G) (H : Finset ↥(P g)) (β : ↥(P g) → ℝ) (ρ V : ℝ)
    (F : Finset ↥(P g) →
      FiniteOrderedTuple (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) → ℂ) :
    let np := fun p : ↥(P g) => p.val
    let D : ℤ := physicalD C L aux
    let Δ := -k * D
    let S := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let x := (productActiveMemorySplit S B (physicalFullMemoryState C L q)).2 g
    let y := (productActiveMemorySplit S B (physicalFullMemoryState C R q)).2 g
    globalBirthEdgeRawRow (physicalGroupUnsharedEmbedding C L g)
      (physicalGroupUnsharedEmbedding C R g) (physicalGroupPhaseDelta a b g) H (q g).2
      (globalBirthRawHitIndices (physicalGroupPhaseDelta a b g)
        (boundedOrderedTupleToFinite (q g))) β ρ V B F =
    ∑ e : UnrestrictedBoundedEvent np Δ D (S g)ᶜ.card B x,
      (unrestrictedBoundedEventWeight np Δ D (fun p => β p / V) ρ V (S g)ᶜ.card B x e : ℂ) *
      globalBirthBoundedEdgePhase np Δ D (S g)ᶜ.card B y.1 H x
        e.1 e.2.1 e.2.2.1 e.2.2.2 *
      F (H ∪ univ.image (unrestrictedBoundedEventTarget np Δ D (S g)ᶜ.card B x e).1)
        (boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget np Δ D (S g)ᶜ.card B x e).2) := by
  dsimp only
  rw [physical_full_split_state_eq C L q g, physical_full_split_state_eq C R q g]
  have hδ := physical_group_phase_delta_as_integer_step (P := P)
    a b k (physicalD C L aux : ℤ) hstep g
  simpa only [hδ] using global_birth_bounded_edge_events_size_cast
    (fun p : ↥(P g) => p.val) (-k * (physicalD C L aux : ℤ)) (physicalD C L aux : ℤ)
    (physical_full_unshared_indices_card (ell := ell) (C g)).symm B
    (physicalGroupUnsharedEmbedding C L g) (physicalGroupUnsharedEmbedding C R g)
    (physical_group_unshared_source_not_dvd C L aux hP hdis hlist.2.1 g)
    (physical_group_unshared_target_not_dvd C L R aux hlist hP hdis g)
    H (q g) β ρ V F
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_signed_ideal_block_envelope {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ y, μ i y = 1)
    (U V : Finset I) (k : (∀ i, X i) → ℂ) (hk : ∀ x, ‖k x‖ ≤ 1)
    (K : Finset I → Finset I → (∀ i, X i) → (∀ i, X i) → ℂ)
    (f g : (∀ i, X i) → ℂ) (a b θA θB : ℝ)
    (hf : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) ≤ a)
    (hg : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) ≤ b)
    (hA : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ U U.toList f)) ≤
      θA * a)
    (hB : Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ V V.toList g)) ≤
      θB * b)
    (hzero : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets U, ∀ B ∈ cleanNonemptySubsets V,
        ¬(A ⊆ U \ S ∧ B ⊆ V \ T) →
        cleanKernelPairing (finiteProductWeight μ) (K A B)
          (finiteCoordinateComponent μ S U.toList f)
          (finiteCoordinateComponent μ T V.toList g) = 0)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets (U \ S), ∀ B ∈ cleanNonemptySubsets (V \ T),
        ‖cleanKernelPairing (finiteProductWeight μ) (K A B)
            (finiteCoordinateComponent μ S U.toList f)
            (finiteCoordinateComponent μ T V.toList g) -
          cleanRawPairing (finiteProductWeight μ) k
            (finiteCoordinateComponent μ S U.toList f)
            (finiteCoordinateComponent μ T V.toList g)‖ ≤
        ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
          (finiteCoordinateComponent μ S U.toList f)) *
          Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
            (finiteCoordinateComponent μ T V.toList g))) :
    ‖cleanRawPairing (finiteProductWeight μ) k f g -
      ∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
        (-1 : ℂ) ^ (A.card + B.card) * cleanKernelPairing (finiteProductWeight μ) (K A B) f g‖ ≤
      (θA + θB + (3 : ℝ) ^ (U.card + V.card) * ε) * a * b := by
  have hc := finite_probe_signed_cancellation_bound μ hμ hmass U V k K f g hzero ε hε herr
  have he := finite_exceptional_pairing_envelope μ hμ hmass U V k hk f g a b θA θB hf hg hA hB
  have ha : 0 ≤ a := (Real.sqrt_nonneg _).trans hf
  have hab := mul_le_mul hf hg (Real.sqrt_nonneg _) ha
  have hscale : (3 : ℝ) ^ (U.card + V.card) * ε *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) ≤
      (3 : ℝ) ^ (U.card + V.card) * ε * a * b := by
    have hn : 0 ≤ (3 : ℝ) ^ (U.card + V.card) * ε := mul_nonneg (by positivity) hε
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hab hn
  calc
    _ ≤ _ := hc
    _ ≤ (θA + θB) * a * b + (3 : ℝ) ^ (U.card + V.card) * ε * a * b := add_le_add he hscale
    _ = _ := by ring
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_kernel_reproduction {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (μ : X → ℝ) (ν : Y → ℝ)
    (KA : X → X → ℂ) (KB : Y → Y → ℂ) (x : X) (y : Y)
    {r Q : ℕ} (hr : 0 < r) (hrQ : r ≤ Q) (u : ℤ)
    (hπ : ∀ d, (π d).Coprime r) (hτ : ∀ e, (τ e).Coprime r)
    {εA εB : ℝ} (hεA : 0 ≤ εA) (hεB : 0 ≤ εB)
    (hA : ∀ χ : DirichletCharacter ℂ r,
      ‖(∑ d, (μ d : ℂ) * KA d x * χ (π d : ZMod r)) - χ (π x : ZMod r)‖ ≤ εA)
    (hB : ∀ χ : DirichletCharacter ℂ r,
      ‖(∑ e, (ν e : ℂ) * KB e y * χ (τ e : ZMod r)) - χ (τ y : ZMod r)‖ ≤ εB) :
    ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e =>
        Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π d * τ e)) : ℝ))) -
      Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π x * τ y)) : ℝ))‖ ≤
        Real.sqrt (Q : ℝ) * (εA + εB + εA * εB) := by
  obtain ⟨c, hc, he⟩ := rational_bilinear_character_expansion hr hrQ u
  let χA := fun (ψ : AddChar (Additive (ZMod r)ˣ) ℂ) (d : X) =>
    unitAddCharDirichlet ψ (π d : ZMod r)
  let χB := fun (ψ : AddChar (Additive (ZMod r)ˣ) ℂ) (e : Y) =>
    unitAddCharDirichlet ψ (τ e : ZMod r)
  have hphase (d : X) (e : Y) :
      (∑ ψ, c ψ * (χA ψ d * χB ψ e)) =
        Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π d * τ e)) : ℝ)) := by
    simpa only [χA, χB, mul_assoc] using he (π d) (τ e) (hπ d) (hτ e)
  have hb := finite_two_kernel_expansion_error Finset.univ μ ν KA KB x y c χA χB
    εA εB (Real.sqrt (Q : ℝ)) hεA hεB hc
    (fun ψ _ => (unitAddCharDirichlet ψ).norm_le_one _) (fun ψ _ => (unitAddCharDirichlet ψ).norm_le_one _)
    (fun ψ _ => hA (unitAddCharDirichlet ψ)) (fun ψ _ => hB (unitAddCharDirichlet ψ))
  simpa only [hphase] using hb
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  (P : G → Finset ℕ) (V : G → ℝ) (baseline : ∀ g, P g → ℝ)
  (hpositive : ∀ g (p : P g), 0 < p.val)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (hbaseline : ∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1)
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels (fun g => P g) (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (q : J → ℝ)
include hMass hbaseline
end
end
section
open Finset Classical
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_kernel_multiplier_comparison {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (μ : X → ℝ) (ν : Y → ℝ)
    (KA : X → X → ℂ) (KB : Y → Y → ℂ) (x : X) (y : Y)
    {r Q : ℕ} (hr : 0 < r) (hrQ : r ≤ Q) (u : ℤ)
    (hπ : ∀ d, (π d).Coprime r) (hτ : ∀ e, (τ e).Coprime r)
    {εA εB δ RA RB : ℝ} (hεA : 0 ≤ εA) (hεB : 0 ≤ εB)
    (hA : ∀ χ : DirichletCharacter ℂ r,
      ‖(∑ d, (μ d : ℂ) * KA d x * χ (π d : ZMod r)) - χ (π x : ZMod r)‖ ≤ εA)
    (hB : ∀ χ : DirichletCharacter ℂ r,
      ‖(∑ e, (ν e : ℂ) * KB e y * χ (τ e : ZMod r)) - χ (τ y : ZMod r)‖ ≤ εB)
    (hμ : ∀ d, 0 ≤ μ d) (hν : ∀ e, 0 ≤ ν e) (hδ : 0 ≤ δ)
    (hRA : ∑ d, μ d * ‖KA d x‖ ≤ RA) (hRB : ∑ e, ν e * ‖KB e y‖ ≤ RB)
    (M : X → Y → ℂ) (hMnorm : ‖M x y‖ ≤ 1)
    (hM : ∀ d e, KA d x * KB e y ≠ 0 → ‖M d e - M x y‖ ≤ δ) :
    ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e => M d e *
        Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π d * τ e)) : ℝ))) -
      M x y * Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π x * τ y)) : ℝ))‖ ≤
        δ * RA * RB + Real.sqrt (Q : ℝ) * (εA + εB + εA * εB) := by
  let phase := fun d e => Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π d * τ e)) : ℝ))
  have hp (d : X) (e : Y) : ‖phase d e‖ ≤ 1 := by
    simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, le_refl]
  have hrep := rational_kernel_reproduction π τ μ ν KA KB x y hr hrQ u hπ hτ hεA hεB hA hB
  have hchange := finite_two_kernel_multiplier_replacement μ ν KA KB x y M phase δ RA RB
    hμ hν hδ hRA hRB hp hM
  change ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e => M d e * phase d e) -
    M x y * phase x y‖ ≤ _
  calc
    _ = ‖(finiteTwoKernelAverage μ ν KA KB x y (fun d e => M d e * phase d e) -
        M x y * finiteTwoKernelAverage μ ν KA KB x y phase) +
        M x y * (finiteTwoKernelAverage μ ν KA KB x y phase - phase x y)‖ := by
      congr 1
      ring
    _ ≤ ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e => M d e * phase d e) -
        M x y * finiteTwoKernelAverage μ ν KA KB x y phase‖ +
        ‖M x y * (finiteTwoKernelAverage μ ν KA KB x y phase - phase x y)‖ := norm_add_le _ _
    _ ≤ δ * RA * RB + Real.sqrt (Q : ℝ) * (εA + εB + εA * εB) := by
      apply add_le_add hchange
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hMnorm (norm_nonneg _)).trans (by simpa only [one_mul] using hrep)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_arc_rational_phase_factor (ζ β : ℝ) {r : ℕ} (u : ℤ) {n : ℝ} (hn : 0 < n) :
    majorArcMultiplier ζ β (Real.log n) *
      Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * n) : ℝ)) =
    Complex.exp (Complex.I * (ζ * Real.log n + 2 * Real.pi * (((u : ℝ) / r + β) * n) : ℝ)) := by
  rw [majorArcMultiplier, Real.exp_log hn, ← Complex.exp_add]
  congr 1
  push_cast
  ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalFullBoundedState {N : ℕ} (P : Fin N → Finset ℕ) (J ell B : ℕ) :=
  ProductBoundedOrderedState (fun g => ↥(P g))
    (fun g => UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) (fun _ => J + ell) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullEdgeD {N J ell : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J))
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (_g : Fin N) : ℤ := physicalFullSharedD C c aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullEdgeDelta {N J ell : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (k : ℤ)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (g : Fin N) : ℤ := -k * physicalFullEdgeD C c aux g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalFullEdgeEvent {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (k : ℤ) (x : PhysicalFullBoundedState P J ell B) :=
  FullActiveEdgeEvent (fun g (p : ↥(P g)) => p.val)
    (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
    (physicalFullEdgeDelta C k) (physicalFullEdgeD C) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_D_at_state {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (L : PhysicalMarkLists P J ell)
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (aux : PhysicalAuxLabels P C) (g : Fin N) :
    physicalFullEdgeD C (productActiveMemorySplit
      (fun g => physicalFullSharedIndices (C g)) B (physicalFullMemoryState C L q)).1 aux g =
      (physicalD C L aux : ℤ) := by
  unfold physicalFullEdgeD
  rw [physical_full_shared_D_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_delta_at_state {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (k : ℤ) (L : PhysicalMarkLists P J ell)
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (aux : PhysicalAuxLabels P C) (g : Fin N) :
    physicalFullEdgeDelta C k (productActiveMemorySplit
      (fun g => physicalFullSharedIndices (C g)) B (physicalFullMemoryState C L q)).1 aux g =
      -k * (physicalD C L aux : ℤ) := by
  unfold physicalFullEdgeDelta
  rw [physical_full_edge_D_at_state]
end
section
open Finset Classical
section
variable {I J K G : Type*} [Fintype G] [DecidableEq G]
  (P : G → Finset ℕ) (V : G → ℝ) (baseline : ∀ g, P g → ℝ)
  (hpositive : ∀ g (p : P g), 0 < p.val)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (hbaseline : ∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1)
  {M : G → ℕ} (S : I → K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ i k, SharedActiveLabels (fun g => P g) (S i k) → Type*)
  [∀ i k c, Fintype (A i k c)]
  (Δ D : ∀ i k c, A i k c → G → ℤ) (ω : ∀ i k c, A i k c → ℝ)
  (q : I → J → ℝ)
include hMass hbaseline
end
end
section
open scoped BigOperators Classical
end
end Bounty
end
