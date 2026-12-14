import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.EulerTail
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly

/- Derived from FixedDiameterClusterPowerExceptions.Euler in the same project. -/

/-!
# Uniform bounds for the correlation Euler product

For a nonzero shift the divisor contribution is small by counting large
prime divisors. For arbitrary shifts we sum over all primes, bounding
each dyadic block by the elementary primorial bound.
-/

namespace FixedCluster

open Finset Filter

theorem euler_square_tail {D : ℕ} (hD : 0 < D) (Z : ℕ) :
    (∑ p ∈ (Nat.primesLE Z).filter (D < ·), 1 / ((p : ℝ) - 1)^2) ≤ 2 / (D : ℝ) := by
  let f (p : ℕ) := -(2 / ((p : ℝ) - 1))
  let t := max D Z
  have hs : (Nat.primesLE Z).filter (D < ·) ⊆ Ico (D+1) (t+1) := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    have hl := (Nat.mem_primesLE.mp hp).1
    exact mem_Ico.mpr ⟨hn, Nat.lt_succ_of_le (hl.trans (le_max_right _ _))⟩
  calc
    _ ≤ ∑ p ∈ Ico (D+1) (t+1), 1 / ((p : ℝ) - 1)^2 :=
      sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity
    _ ≤ ∑ p ∈ Ico (D+1) (t+1), (f (p+1) - f p) := by
      refine sum_le_sum fun p hp => ?_
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (show 2 ≤ p by have := (mem_Ico.mp hp).1; omega)
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ = f (t+1) - f (D+1) := sum_Ico_sub _ (Nat.succ_le_succ (le_max_left _ _))
    _ ≤ _ := by
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      linarith [show 0 ≤ 2 / (t : ℝ) by positivity]

private theorem prime_sub_pos {p Z : ℕ} (hp : p ∈ Nat.primesLE Z) :
    0 < (p : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  linarith

private theorem corrEuler_exp (D Z V : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    corrEuler D Z V C ≤ Real.exp (C *
      ((∑ p ∈ (Nat.primesLE Z).filter (D < ·), 1 / ((p : ℝ) - 1)^2) +
       ∑ p ∈ (Nat.primesLE Z).filter (D < ·) with p ∣ V, 1 / ((p : ℝ) - 1))) := by
  rw [sum_filter (fun p => p ∣ V), ← sum_add_distrib, mul_sum, Real.exp_sum]
  unfold corrEuler
  apply prod_le_prod₀
  · intro p hp
    have hp1 := prime_sub_pos (mem_filter.mp hp).1
    split_ifs <;> positivity
  · intro p _
    refine le_trans ?_ (Real.add_one_le_exp _)
    split_ifs <;> apply le_of_eq <;> ring

theorem corrEuler_le_one_add (K : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Z V : ℕ, V ≠ 0 → V ≤ X^K →
      corrEuler ⌊Real.log X / 100000⌋₊ Z V C ≤ 1 + ε := by
  let δ := Real.log (1 + ε) / (2 * (C + 1))
  have hδ : 0 < δ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have ht : Tendsto (fun X : ℕ => (⌊Real.log X / 100000⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp euler_cut_tendsto
  filter_upwards [prime_divisor_tail K hδ, ht.eventually (eventually_ge_atTop (2 / δ)),
    euler_cut_tendsto.eventually (eventually_ge_atTop 1)] with X htail hsize hD
  intro Z V hV hVX
  let D := ⌊Real.log X / 100000⌋₊
  change 1 ≤ D at hD
  change 2 / δ ≤ (D : ℝ) at hsize
  have hsq := euler_square_tail hD Z
  have hdiv : 2 / (D : ℝ) ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hD)]
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hsize
  have hd := htail V hV hVX (((Nat.primesLE Z).filter (D < ·)).filter (· ∣ V)) (by
    intro p hp
    obtain ⟨hp, hpV⟩ := mem_filter.mp hp
    obtain ⟨hp, hpD⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp).2, hpD, hpV⟩)
  refine (corrEuler_exp D Z V hC).trans ?_
  apply (Real.exp_le_exp.mpr ?_).trans (Real.exp_log (by linarith : 0 < 1 + ε)).le
  refine (mul_le_mul_of_nonneg_left (add_le_add (hsq.trans hdiv) hd) hC).trans ?_
  have heq : δ * (2 * (C + 1)) = Real.log (1 + ε) := div_mul_cancel₀ _ (by positivity)
  linarith

private theorem log_step (x : ℝ) (hx : 0 < x) :
    1 / (x+1) ≤ Real.log (x+1) - Real.log x := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < x / (x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at ht
  have he : x / (x+1) + 1 / (x+1) = 1 := by
    rw [← add_div, div_self (by positivity)]
  linarith

private theorem dyadic_reciprocal_block (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ (Nat.primesLE (2^(n+1)) \ Nat.primesLE (2^n)), 1 / ((p : ℝ) - 1)) ≤
      8 * (Real.log ((n : ℝ)+1) - Real.log n) := by
  let S := Nat.primesLE (2^(n+1)) \ Nat.primesLE (2^n)
  have hs : ∀ p ∈ S, 2^n < p := by
    intro p hp
    obtain ⟨hm, hnot⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h, (Nat.mem_primesLE.mp hm).2⟩)
  have hc : n * S.card ≤ 4 * 2^n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = (2^n)^S.card := pow_mul _ _ _
      _ ≤ ∏ p ∈ S, p := prime_set_card_pow _ _ hs
      _ ≤ primorial (2^(n+1)) := by
        rw [primorial_eq_prod_primesLE]
        exact Nat.le_of_dvd (primorial_pos _) (prod_dvd_prod_of_subset _ _ (fun p => p)
          (fun _ hp => (mem_sdiff.mp hp).1))
      _ ≤ 4^(2^(n+1)) := primorial_le_four_pow _
      _ = 2^(4 * 2^n) := by
        rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, pow_succ 2 n]
        congr 1
        ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine (prime_set_inv_le S (by positivity) hs).trans ?_
  calc
    _ ≤ 4 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn0, mul_comm (S.card : ℝ)]
      exact_mod_cast hc
    _ ≤ 8 * (1 / ((n : ℝ)+1)) := by
      rw [mul_one_div, div_le_div_iff₀ hn0 (by positivity)]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_step _ hn0) (by norm_num)

theorem dyadic_prime_reciprocals (n : ℕ) :
    (∑ p ∈ Nat.primesLE (2^(n+1)), 1 / ((p : ℝ) - 1)) ≤
      1 + 8 * Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    rw [show Nat.primesLE (2^(0+1)) = {2} by decide]
    norm_num
  | succ n ih =>
    have hs : Nat.primesLE (2^(n+1)) ⊆ Nat.primesLE (2^(n+1+1)) :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← sum_sdiff hs]
    have hd := dyadic_reciprocal_block (n+1) (by omega)
    push_cast at hd ⊢
    linarith

theorem prime_reciprocals_le {S : Finset ℕ} {X : ℕ} (hX : 2 ≤ X)
    (hS : S ⊆ Nat.primesLE X) :
    (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ 10 * Real.log ((1 + Nat.log 2 X : ℕ) : ℝ) := by
  let n := Nat.log 2 X
  have h2 : (2 : ℝ) ≤ n + (1 : ℝ) := by
    have hn : 1 ≤ n := Nat.le_log_of_pow_le (by decide) (by simpa using hX)
    exact_mod_cast (show 2 ≤ n + 1 by omega)
  have hlog : 1 / 2 ≤ Real.log ((n : ℝ) + 1) := by
    have he := log_step 1 (by norm_num)
    norm_num at he
    exact he.trans (Real.log_le_log (by norm_num) h2)
  have hs : S ⊆ Nat.primesLE (2^(n+1)) :=
    hS.trans (Nat.primesLE_mono (Nat.lt_pow_succ_log_self (by decide) X).le)
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun p hp _ => (one_div_pos.mpr (prime_sub_pos hp)).le)) ?_
  rw [Nat.add_comm 1 (Nat.log 2 X), Nat.cast_add, Nat.cast_one]
  refine (dyadic_prime_reciprocals n).trans ?_
  change 1 + 8 * Real.log ((n : ℝ)+1) ≤ 10 * Real.log ((n : ℝ)+1)
  linarith

theorem corrEuler_le_all {C : ℝ} (hC : 0 ≤ C) {X : ℕ} (hX : 2 ≤ X)
    (D Z V : ℕ) (hZ : Z ≤ X) :
    corrEuler D Z V C ≤ ((1 + Nat.log 2 X : ℕ) : ℝ)^(⌈20*C⌉₊ + 1) := by
  let S := (Nat.primesLE Z).filter (D < ·)
  let L : ℝ := ↑(1 + Nat.log 2 X : ℕ)
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast (show 1 ≤ 1 + Nat.log 2 X by omega)
  have hs : S ⊆ Nat.primesLE X := (filter_subset _ _).trans (Nat.primesLE_mono hZ)
  have hsq : (∑ p ∈ S, 1 / ((p : ℝ) - 1)^2) ≤ 10 * Real.log L := by
    refine le_trans (sum_le_sum ?_) (prime_reciprocals_le hX hs)
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (hs hp)).2.two_le
    exact one_div_le_one_div_of_le (prime_sub_pos (hs hp)) (by nlinarith)
  have hdiv := prime_reciprocals_le hX ((filter_subset (fun p => p ∣ V) S).trans hs)
  have hc : 20*C ≤ ((⌈20*C⌉₊ + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine (corrEuler_exp D Z V hC).trans ?_
  rw [← Real.exp_log (pow_pos (show 0 < L by linarith) (⌈20*C⌉₊ + 1)), Real.log_pow,
    Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (add_le_add hsq hdiv) hC).trans ?_
  change C * (10 * Real.log L + 10 * Real.log L) ≤ _ * Real.log L
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right hc (Real.log_nonneg hL))

theorem corrEuler_le_log_pow {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ D Z V : ℕ, Z ≤ X →
      corrEuler D Z V C ≤ ((1 + Nat.log 2 X : ℕ) : ℝ)^B := by
  refine ⟨⌈20*C⌉₊ + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact corrEuler_le_all hC hX

end FixedCluster
