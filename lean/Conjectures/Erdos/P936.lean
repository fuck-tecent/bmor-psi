import Mathlib
import Conjectures.Goldbach.AlpogeResearchNormCubicSupport

open Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux
open Filter

namespace ErdosNineThreeSix

theorem strong_le {m : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m) : rad m ^ 2 ≤ m := by
  unfold rad
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hm.ne').symm.le
  apply Finset.prod_le_prod
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  exact Nat.pow_le_pow_right pr.pos ((pr.pow_dvd_iff_le_factorization hm.ne').mp (h p hp))

theorem small_fact (n : ℕ) (hn : 2 * 65537 ≤ n) :
    rad n.factorial ^ 4 < n.factorial := by
  have hl : rad n.factorial ≤ primorial n := by
    unfold rad primorial
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (pr.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp))), pr⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.pos
  let k := n / 2
  have hk : 65536 < k := by unfold k; omega
  have hk' : 0 < n - k := by unfold k; omega
  calc
    rad n.factorial ^ 4 ≤ (4 ^ n) ^ 4 :=
      Nat.pow_le_pow_left (hl.trans (primorial_le_four_pow n)) _
    _ = 256 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ 256 ^ (2 * (n - k)) :=
      Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    _ = 65536 ^ (n - k) := by rw [pow_mul]; norm_num
    _ < k ^ (n - k) := Nat.pow_lt_pow_left hk hk'.ne'
    _ ≤ k.factorial * k ^ (n - k) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial (by unfold k; omega)


theorem large_pair :
    ∃ N : ℕ, ∀ x y : ℕ, N ≤ y → 0 < x → x + 1 = y →
      y ^ 3 ≤ (rad x * rad y) ^ 4 := by
  have abc := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  obtain ⟨N, hN⟩ := lower abc 0 1 1 1 (by decide) (by decide) (by decide)
    (1 / 3) (by norm_num)
  refine ⟨N, fun x y hy hx he => ?_⟩
  have h := hN y hy x 1 y (rad x * rad y) hx (by decide) (by simp) he
    (by simp) (by simpa using rad_mul_le x y)
  rw [pow_one] at h
  have hh := pow_le_pow_left₀ (by positivity) h 3
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1 + 1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(4 : ℕ) by norm_num,
    Real.rpow_natCast] at hh
  exact_mod_cast hh

theorem impossible {x m y : ℕ} (hm : 0 < m) (hy : m ≤ y)
    (hs : rad x ^ 4 < y) (hr : y ^ 3 ≤ (rad x * rad m) ^ 4)
    (h : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m) : False := by
  have h2 := (strong_le hm h).trans hy
  have h4 : rad m ^ 4 ≤ y ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [mul_pow] at hr
  apply (not_lt_of_ge hr)
  calc
    rad x ^ 4 * rad m ^ 4 ≤ rad x ^ 4 * y ^ 2 := Nat.mul_le_mul_left _ h4
    _ < y * y ^ 2 := Nat.mul_lt_mul_of_pos_right hs (by have := hm.trans_le hy; positivity)
    _ = y ^ 3 := by ring


theorem neighbors (f : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, n ≤ f n ∧ rad (f n) ^ 4 < f n) :
    (∀ᶠ n in atTop, ¬ (∀ p ∈ (f n + 1).primeFactors, p ^ 2 ∣ f n + 1)) ∧
    (∀ᶠ n in atTop, ¬ (∀ p ∈ (f n - 1).primeFactors, p ^ 2 ∣ f n - 1)) := by
  obtain ⟨N, hN⟩ := large_pair
  constructor
  · filter_upwards [hf, eventually_ge_atTop N] with n hn h
    exact impossible (Nat.succ_pos _) le_rfl (Nat.lt_succ_of_lt hn.2)
      (hN _ _ (by omega) (by omega) rfl)
  · filter_upwards [hf, eventually_ge_atTop N, eventually_ge_atTop 2] with n hn h ht
    have hh := hN (f n - 1) (f n) (by omega) (by omega) (by omega)
    rw [mul_comm (rad (f n - 1))] at hh
    exact impossible (by omega) (Nat.sub_le _ _) hn.2 hh

theorem pow_small : ∀ᶠ n : ℕ in atTop, n ≤ 2 ^ n ∧ rad (2 ^ n) ^ 4 < 2 ^ n := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  have ht := Nat.lt_two_pow_self (n := n)
  refine ⟨ht.le, ?_⟩
  rw [rad_pow 2 (by omega : n ≠ 0)]
  exact (Nat.pow_le_pow_left (rad_le (by decide : 0 < 2)) 4).trans_lt
    (by norm_num; omega)

theorem fact_small : ∀ᶠ n : ℕ in atTop,
    n ≤ n.factorial ∧ rad n.factorial ^ 4 < n.factorial := by
  filter_upwards [eventually_ge_atTop (2 * 65537)] with n hn
  exact ⟨Nat.self_le_factorial n, small_fact n hn⟩

end ErdosNineThreeSix

open ErdosNineThreeSix



theorem Conjectures.Erdos.P936 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n;
let EventuallyNotPowerful (a : ℕ → ℕ) : Prop := ∀ᶠ n in Filter.atTop, ¬ Powerful (a n);
(EventuallyNotPowerful (2 ^ · + 1)) ∧
(EventuallyNotPowerful (2 ^ · - 1)) ∧
(EventuallyNotPowerful (fun n => n.factorial + 1)) ∧
(EventuallyNotPowerful (fun n => n.factorial - 1))
)) := by
  have a := neighbors (fun n => 2 ^ n) pow_small
  have b := neighbors Nat.factorial fact_small
  exact ⟨a.1, a.2, b.1, b.2⟩
