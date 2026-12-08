import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.ExplicitPsiSubTheta

open Finset Filter Asymptotics
open scoped BigOperators

namespace Conjectures.Cuts.PrefixDeficitAux

private def primes (y q a : ℕ) : Finset ℕ :=
  (range (y + 1)).filter fun p => p.Prime ∧ Nat.mod p q = a

private theorem mem_primes {p y q a : ℕ} :
    p ∈ primes y q a ↔ p ≤ y ∧ p.Prime ∧ Nat.mod p q = a := by
  simp [primes]

private theorem primes_mono {u v q a : ℕ} (h : u ≤ v) :
    primes u q a ⊆ primes v q a := by
  intro p hp
  obtain ⟨hle, hp, ha⟩ := mem_primes.mp hp
  exact mem_primes.mpr ⟨hle.trans h, hp, ha⟩

private noncomputable def theta (y q a : ℕ) : ℝ :=
  ∑ p ∈ primes y q a, Real.log (p : ℝ)

private theorem one_le_log {x : ℝ} (hx : 100 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

private theorem theta_bound {X y q a : ℕ} (hy : 100 ≤ y) (hyX : y ≤ X)
    (hq3 : 3 ≤ q) (hqX : q ≤ X) (haq : a < q) (ha : a.Coprime q) :
    |theta y q a - (y : ℝ) / (q.totient : ℝ)| ≤
      9 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  classical
  have hyR : (100 : ℝ) ≤ y := by exact_mod_cast hy
  have hyXr : (y : ℝ) ≤ X := by exact_mod_cast hyX
  have hqXr : (q : ℝ) ≤ X := by exact_mod_cast hqX
  let s := Icc 1 y
  let t := s.filter Nat.Prime
  let s' := s.filter fun n => Nat.ModEq q n a
  let t' := primes y q a
  have ht : t ⊆ s := filter_subset _ _
  have ht' : t' ⊆ s' := by
    intro p hp
    obtain ⟨hpy, hp, hpa⟩ := mem_primes.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpy⟩, by
      change p % q = a % q
      rwa [Nat.mod_eq_of_lt haq]⟩
  have hsub : s' \ t' ⊆ s \ t := by
    intro p hp
    obtain ⟨hp', hpt'⟩ := mem_sdiff.mp hp
    obtain ⟨hps, hpa⟩ := mem_filter.mp hp'
    refine mem_sdiff.mpr ⟨hps, ?_⟩
    intro hpt
    apply hpt'
    refine mem_primes.mpr ⟨(mem_Icc.mp hps).2, (mem_filter.mp hpt).2, ?_⟩
    change p % q = a % q at hpa
    rwa [Nat.mod_eq_of_lt haq] at hpa
  let psi := ∑ n ∈ s', ArithmeticFunction.vonMangoldt n
  have hsum' : (∑ n ∈ s' \ t', ArithmeticFunction.vonMangoldt n) = psi - theta y q a := by
    have h := sum_sdiff (f := ArithmeticFunction.vonMangoldt) ht'
    dsimp only [psi, theta, t'] at h ⊢
    have heq : (∑ n ∈ primes y q a, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ primes y q a, Real.log (n : ℝ) :=
      sum_congr rfl fun n hn => ArithmeticFunction.vonMangoldt_apply_prime (mem_primes.mp hn).2.1
    rw [heq] at h
    linarith
  have hsum : (∑ n ∈ s \ t, ArithmeticFunction.vonMangoldt n) ≤
      Real.log 4 * Real.sqrt (y : ℝ) + 2 * (y : ℝ) ^ (1 / 3 : ℝ) * Real.log (y : ℝ) := by
    have h := sum_sdiff (f := ArithmeticFunction.vonMangoldt) ht
    have heq : (∑ n ∈ t, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ t, Real.log (n : ℝ) :=
      sum_congr rfl fun n hn => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2
    rw [heq] at h
    have hb := (Conjectures.Goldbach.ExplicitPsiSubTheta (y : ℝ) (by linarith)).2
    dsimp only at hb
    rw [Nat.floor_natCast] at hb
    change (∑ n ∈ s, ArithmeticFunction.vonMangoldt n) - (∑ n ∈ t, Real.log (n : ℝ)) ≤ _ at hb
    linarith
  have hdiff : |theta y q a - psi| ≤
      Real.log 4 * Real.sqrt (y : ℝ) + 2 * (y : ℝ) ^ (1 / 3 : ℝ) * Real.log (y : ℝ) := by
    have hnn : 0 ≤ psi - theta y q a := by
      rw [← hsum']
      exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_sub_comm, abs_of_nonneg hnn, ← hsum']
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans hsum
  have hpsi := Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re
    (y : ℝ) q a hyR hq3 ha
  rw [Nat.floor_natCast] at hpsi
  change |psi - (y : ℝ) / (q.totient : ℝ)| ≤ _ at hpsi
  have hlX : 1 ≤ Real.log (X : ℝ) := one_le_log (hyR.trans hyXr)
  have hly : 1 ≤ Real.log (y : ℝ) := one_le_log hyR
  have hlyX := Real.log_le_log (by positivity : (0 : ℝ) < y) hyXr
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hlq0 := Real.log_nonneg hq0
  have hlqX := Real.log_le_log (by linarith : (0 : ℝ) < q) hqXr
  have hsq := Real.sqrt_le_sqrt hyXr
  have hpiy : 1 ≤ (8 * Real.pi : ℝ) := by linarith [Real.pi_gt_three]
  have hpiq : 1 ≤ (2 * Real.pi : ℝ) := by linarith [Real.pi_gt_three]
  have hlog4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))]
  have hthird : (y : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ y) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)).trans
      (Real.rpow_le_rpow (by positivity) hyXr (by norm_num))
  have hp1 : (Real.log (y : ℝ)) ^ 2 / (8 * Real.pi) ≤ (Real.log (X : ℝ)) ^ 2 :=
    (div_le_self (sq_nonneg _) hpiy).trans (by gcongr)
  have hp2 : Real.log (q : ℝ) * Real.log (y : ℝ) / (2 * Real.pi) ≤ (Real.log (X : ℝ)) ^ 2 :=
    (div_le_self (by positivity) hpiq).trans (by rw [pow_two]; gcongr)
  have hlog_sq : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
  have hcoeff : (Real.log (y : ℝ)) ^ 2 / (8 * Real.pi) +
      Real.log (q : ℝ) * Real.log (y : ℝ) / (2 * Real.pi) +
      3 / 4 * Real.log (y : ℝ) + 1 / 2 * Real.log (q : ℝ) ≤
      4 * (Real.log (X : ℝ)) ^ 2 := by linarith
  have hpsi' : |psi - (y : ℝ) / (q.totient : ℝ)| ≤
      4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    calc
      _ ≤ Real.sqrt (y : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) :=
        hpsi.trans (mul_le_mul_of_nonneg_left hcoeff (Real.sqrt_nonneg _))
      _ ≤ _ := by
        rw [show 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
          Real.sqrt (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) by ring]
        gcongr
  have hdiff' : |theta y q a - psi| ≤
      5 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have h1 : Real.log 4 * Real.sqrt (y : ℝ) ≤
        3 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      calc
        _ ≤ 3 * Real.sqrt (X : ℝ) := by
          exact mul_le_mul hlog4 hsq (Real.sqrt_nonneg _) (by norm_num)
        _ ≤ _ := by
          have hsq1 : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (X : ℝ))]
    have h2 : 2 * (y : ℝ) ^ (1 / 3 : ℝ) * Real.log (y : ℝ) ≤
        2 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      rw [mul_assoc]
      gcongr
      exact hlyX.trans hlog_sq
    exact hdiff.trans (by linarith)
  exact (abs_sub_le (theta y q a) psi ((y : ℝ) / (q.totient : ℝ))).trans (by linarith)

private theorem eventually_log_small :
    ∀ᶠ x : ℝ in atTop, 3600 * (Real.log x)^3 ≤ x ^ (1 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 4)).def
    (by norm_num : (0 : ℝ) < 1 / 3600)
  filter_upwards [h, eventually_ge_atTop (100 : ℝ)] with x hx hx100
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := by linarith [one_le_log hx100]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg hx0 _),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
  linarith

private noncomputable def margin (X : ℕ) : ℝ :=
  (X : ℝ) / (400 * Real.log (X : ℝ))

-- Multiplying by the totient keeps the endpoint error uniform for the allowed moduli.
private theorem scaled_theta {X y q a : ℕ} (hy : 100 ≤ y) (hyX : y ≤ X)
    (hq3 : 3 ≤ q) (hq4 : q ^ 4 ≤ X) (haq : a < q) (ha : a.Coprime q)
    (hsmall : 3600 * (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ (1 / 4 : ℝ)) :
    |(q.totient : ℝ) * theta y q a - (y : ℝ)| ≤ margin X := by
  have hx100 : (100 : ℝ) ≤ X := by exact_mod_cast hy.trans hyX
  have hxpos : (0 : ℝ) < X := by linarith
  have hlog : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log hx100)
  have hqX : q ≤ X := (le_self_pow₀ (by omega : 1 ≤ q) (by decide : 4 ≠ 0)).trans hq4
  have htot : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hqQ : (q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hxpos.le _) (by decide : 4 ≠ 0)).mp
    rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hxpos.le, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact_mod_cast hq4
  have htQ : (q.totient : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    (show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hqQ
  have hscale : (q.totient : ℝ) * (9 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤ margin X := by
    apply (le_div_iff₀ (by positivity : 0 < 400 * Real.log (X : ℝ))).mpr
    calc
      _ = (q.totient : ℝ) * Real.sqrt (X : ℝ) * (3600 * (Real.log (X : ℝ)) ^ 3) := by ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = X := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
          show (1 / 4 : ℝ) + 1 / 2 + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hfactor : (q.totient : ℝ) * (theta y q a - (y : ℝ) / (q.totient : ℝ)) =
      (q.totient : ℝ) * theta y q a - (y : ℝ) := by field_simp
  rw [← hfactor, abs_mul, abs_of_pos htot]
  exact (mul_le_mul_of_nonneg_left (theta_bound hy hyX hq3 hqX haq ha) htot.le).trans hscale

-- The primes up to T each contribute an extra quarter after replacing log p by log U.
private theorem card_comparison {T U V q a : ℕ} (hT : 100 ≤ T) (hTU : 3 * T ≤ 2 * U)
    (hUV : U ≤ V)
    (hmain : (3 * theta V q a - 4 * theta U q a) * (4 * Real.log (U : ℝ)) ≤ theta T q a) :
    3 * (primes V q a).card ≤ 4 * (primes U q a).card := by
  classical
  have hTUr : 3 * (T : ℝ) ≤ 2 * U := by exact_mod_cast hTU
  have hTU' : T ≤ U := by omega
  have hTr : (100 : ℝ) ≤ T := by exact_mod_cast hT
  have hUr : (100 : ℝ) ≤ U := by exact_mod_cast hT.trans hTU'
  let L := Real.log (U : ℝ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (one_le_log hUr)
  have hgap : Real.log (T : ℝ) + 1 / 4 ≤ L := by
    have htpos : (0 : ℝ) < T := by linarith
    have hratio : (3 / 2 : ℝ) * T ≤ U := by linarith
    have hlog := Real.log_le_log (by positivity : 0 < (3 / 2 : ℝ) * T) hratio
    rw [Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) htpos.ne'] at hlog
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    dsimp [L]
    linarith
  let S := primes T q a
  let B := primes U q a
  let D := primes V q a
  have hSB : S ⊆ B := primes_mono hTU'
  have hBD : B ⊆ D := primes_mono hUV
  have hS : theta T q a ≤ L * (S.card : ℝ) := by
    rw [show L * (S.card : ℝ) = ∑ _p ∈ S, L by simp [mul_comm]]
    exact sum_le_sum fun p hp => Real.log_le_log
      (by exact_mod_cast (mem_primes.mp hp).2.1.pos)
      (by exact_mod_cast (mem_primes.mp hp).1.trans hTU')
  have hB : theta U q a + (S.card : ℝ) / 4 ≤ L * (B.card : ℝ) := by
    have hsmall : theta T q a ≤ (L - 1 / 4) * (S.card : ℝ) := by
      rw [show (L - 1 / 4) * (S.card : ℝ) = ∑ _p ∈ S, (L - 1 / 4) by simp only [sum_const, nsmul_eq_mul, mul_comm]]
      refine sum_le_sum fun p hp => ?_
      have h := Real.log_le_log (by exact_mod_cast (mem_primes.mp hp).2.1.pos : (0 : ℝ) < p)
        (by exact_mod_cast (mem_primes.mp hp).1 : (p : ℝ) ≤ T)
      linarith
    have hlarge : (∑ p ∈ B \ S, Real.log (p : ℝ)) ≤ L * ((B \ S).card : ℝ) := by
      rw [show L * ((B \ S).card : ℝ) = ∑ _p ∈ B \ S, L by simp [mul_comm]]
      exact sum_le_sum fun p hp => Real.log_le_log
        (by exact_mod_cast (mem_primes.mp (mem_sdiff.mp hp).1).2.1.pos)
        (by exact_mod_cast (mem_primes.mp (mem_sdiff.mp hp).1).1)
    have hsum := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hSB
    change (∑ p ∈ B \ S, Real.log (p : ℝ)) + theta T q a = theta U q a at hsum
    have hcard : ((B \ S).card : ℝ) + (S.card : ℝ) = B.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hSB
    nlinarith [congrArg (L * ·) hcard]
  have hD : L * ((D.card : ℝ) - B.card) ≤ theta V q a - theta U q a := by
    have hlarge : L * ((D \ B).card : ℝ) ≤ ∑ p ∈ D \ B, Real.log (p : ℝ) := by
      rw [show L * ((D \ B).card : ℝ) = ∑ _p ∈ D \ B, L by simp [mul_comm]]
      refine sum_le_sum fun p hp => Real.log_le_log (by linarith) ?_
      obtain ⟨hpD, hpB⟩ := mem_sdiff.mp hp
      have hp' := mem_primes.mp hpD
      have hUp : U ≤ p := by
        by_contra! h
        exact hpB (mem_primes.mpr ⟨h.le, hp'.2⟩)
      exact_mod_cast hUp
    have hsum := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hBD
    change (∑ p ∈ D \ B, Real.log (p : ℝ)) + theta U q a = theta V q a at hsum
    have hcard : ((D \ B).card : ℝ) + (B.card : ℝ) = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hBD
    nlinarith [congrArg (L * ·) hcard]
  have hmain' : 3 * theta V q a - 4 * theta U q a ≤ theta T q a / (4 * L) :=
    (le_div_iff₀ (by positivity)).mpr hmain
  have hS' : theta T q a / (4 * L) ≤ (S.card : ℝ) / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * L)).mpr
    linarith
  have hineq : 3 * (D.card : ℝ) ≤ 4 * (B.card : ℝ) := by
    apply le_of_mul_le_mul_left _ hL
    nlinarith
  exact_mod_cast hineq

private theorem endpoints_large_mod {T H q a : ℕ} (hT : 100 ≤ T) (hH : H ≤ T)
    (hwin : (H : ℝ) + 1 ≤ margin (4 * T)) (hq : 3 ≤ q) (hq4 : q ^ 4 ≤ 4 * T)
    (haq : a < q) (ha : a.Coprime q)
    (hsmall : 3600 * (Real.log ((4 * T : ℕ) : ℝ)) ^ 3 ≤
      ((4 * T : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :
    3 * (primes (2 * (4 * T + 2 * H) / 3) q a).card ≤
      4 * (primes (2 * T - 1) q a).card := by
  let X := 4 * T
  let U := 2 * T - 1
  let V := 2 * (4 * T + 2 * H) / 3
  have hTU : 3 * T ≤ 2 * U := by dsimp [U]; omega
  have hTU' : T ≤ U := by omega
  have hUV : U ≤ V := by dsimp [U, V]; omega
  have hVX : V ≤ X := by dsimp [V, X]; omega
  have h100X : (100 : ℝ) ≤ X := by exact_mod_cast (show 100 ≤ X by dsimp [X]; omega)
  have hTr : (100 : ℝ) ≤ T := by exact_mod_cast hT
  have hXr : (X : ℝ) = 4 * (T : ℝ) := by simp [X]
  have hL : 1 ≤ Real.log (X : ℝ) := one_le_log h100X
  have hLU : 1 ≤ Real.log (U : ℝ) :=
    one_le_log (by exact_mod_cast hT.trans hTU')
  have hLUX : Real.log (U : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < U by omega)) (by exact_mod_cast (hUV.trans hVX))
  have ht := abs_le.mp (scaled_theta hT (show T ≤ X by dsimp [X]; omega) hq hq4 haq ha hsmall)
  have hu := abs_le.mp (scaled_theta (hT.trans hTU') (hUV.trans hVX) hq hq4 haq ha hsmall)
  have hv := abs_le.mp (scaled_theta (hT.trans (hTU'.trans hUV)) hVX hq hq4 haq ha hsmall)
  have htot : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hGeo : 3 * (V : ℝ) ≤ 4 * (U : ℝ) + 4 * ((H : ℝ) + 1) := by
    exact_mod_cast (show 3 * V ≤ 4 * U + 4 * (H + 1) by dsimp [U,V]; omega)
  have hM : 0 ≤ margin X := by unfold margin; positivity
  have hE : margin X ≤ (T : ℝ) / 100 := by
    apply (div_le_iff₀ (by positivity : 0 < 400 * Real.log (X : ℝ))).mpr
    calc
      (X : ℝ) = 4 * (T : ℝ) := hXr
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ T by positivity)]
  have hMarg : margin X * (400 * Real.log (X : ℝ)) = X :=
    div_mul_cancel₀ _ (by positivity)
  have hfirst : 3 * ((q.totient : ℝ) * theta V q a) - 4 * ((q.totient : ℝ) * theta U q a) ≤
      11 * margin X := by linarith [hv.2, hu.1]
  have hsecond : (11 * margin X) * (4 * Real.log (X : ℝ)) ≤ (q.totient : ℝ) * theta T q a := by
    nlinarith [ht.1]
  apply card_comparison hT hTU hUV
  apply le_of_mul_le_mul_left _ htot
  calc
    _ = (3 * ((q.totient : ℝ) * theta V q a) - 4 * ((q.totient : ℝ) * theta U q a)) *
        (4 * Real.log (U : ℝ)) := by ring
    _ ≤ (11 * margin X) * (4 * Real.log (U : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ ≤ (11 * margin X) * (4 * Real.log (X : ℝ)) := by gcongr
    _ ≤ _ := hsecond

private theorem primes_two (y : ℕ) :
    primes y 2 1 = primes y 4 1 ∪ primes y 4 3 := by
  ext p
  simp only [mem_union, mem_primes]
  change (p ≤ y ∧ p.Prime ∧ p % 2 = 1) ↔
    (p ≤ y ∧ p.Prime ∧ p % 4 = 1) ∨ (p ≤ y ∧ p.Prime ∧ p % 4 = 3)
  constructor
  · rintro ⟨hpy, hp, ha⟩
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
    · exact Or.inl ⟨hpy, hp, h⟩
    · exact Or.inr ⟨hpy, hp, h⟩
  · rintro (⟨hpy, hp, ha⟩ | ⟨hpy, hp, ha⟩)
    · exact ⟨hpy, hp, by omega⟩
    · exact ⟨hpy, hp, by omega⟩

private theorem disjoint_four (y : ℕ) : Disjoint (primes y 4 1) (primes y 4 3) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h1 := (mem_primes.mp hp).2.2
  have h3 := (mem_primes.mp hq).2.2
  omega

private theorem primes_one {y : ℕ} (hy : 2 ≤ y) :
    primes y 1 0 = insert 2 (primes y 2 1) := by
  ext p
  simp only [mem_insert, mem_primes]
  change (p ≤ y ∧ p.Prime ∧ p % 1 = 0) ↔ p = 2 ∨ (p ≤ y ∧ p.Prime ∧ p % 2 = 1)
  constructor
  · rintro ⟨hpy, hp, -⟩
    by_cases he : p = 2
    · exact Or.inl he
    · have hodd : p % 2 = 1 := by
        have h := hp.eq_two_or_odd
        rcases h with h | h
        · exact (he h).elim
        · exact h
      exact Or.inr ⟨hpy, hp, hodd⟩
  · rintro (rfl | ⟨hpy, hp, -⟩)
    · exact ⟨hy, Nat.prime_two, by decide⟩
    · exact ⟨hpy, hp, Nat.mod_one _⟩

private theorem small_mod {U V q a : ℕ} (hU : 2 ≤ U) (hV : 2 ≤ V)
    (hq : 1 ≤ q) (hq' : q < 3) (haq : a < q) (ha : a.Coprime q)
    (h1 : 3 * (primes V 4 1).card ≤ 4 * (primes U 4 1).card)
    (h3 : 3 * (primes V 4 3).card ≤ 4 * (primes U 4 3).card) :
    3 * (primes V q a).card ≤ 4 * (primes U q a).card := by
  have hT : 3 * (primes V 2 1).card ≤ 4 * (primes U 2 1).card := by
    rw [primes_two V, primes_two U, card_union_of_disjoint (disjoint_four V),
      card_union_of_disjoint (disjoint_four U)]
    omega
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · obtain rfl : a = 0 := by omega
    rw [primes_one hU, primes_one hV]
    have hmissing (y : ℕ) : 2 ∉ primes y 2 1 := fun h => by
      have h' := (mem_primes.mp h).2.2
      exact (by decide : Nat.mod 2 2 ≠ 1) h'
    rw [card_insert_of_notMem (hmissing U), card_insert_of_notMem (hmissing V)]
    omega
  · obtain rfl : a = 1 := by
      by_contra h
      obtain rfl : a = 0 := by omega
      exact (by decide : ¬ Nat.Coprime 0 2) ha
    exact hT

private theorem endpoints {T H K : ℕ} (hT : 100 ≤ T) (hH : H ≤ T)
    (hwin : (H : ℝ) + 1 ≤ margin (4 * T)) (hK : 4 ≤ K) (hKX : K ^ 100 ≤ 4 * T)
    (hsmall : 3600 * (Real.log ((4 * T : ℕ) : ℝ)) ^ 3 ≤
      ((4 * T : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :
    ∀ q a : ℕ, 1 ≤ q → q ≤ K → a < q → a.Coprime q →
      3 * (primes (2 * (4 * T + 2 * H) / 3) q a).card ≤
        4 * (primes (2 * T - 1) q a).card := by
  have hpowers {q : ℕ} (hqK : q ≤ K) : q ^ 4 ≤ 4 * T :=
    (Nat.pow_le_pow_left hqK 4).trans ((Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 4 ≤ 100)).trans hKX)
  intro q a hq1 hqK haq ha
  by_cases hq3 : 3 ≤ q
  · exact endpoints_large_mod hT hH hwin hq3 (hpowers hqK) haq ha hsmall
  · exact small_mod (by omega) (by omega) hq1 (by omega) haq ha
      (endpoints_large_mod hT hH hwin (by decide) (hpowers hK) (by decide) (by decide) hsmall)
      (endpoints_large_mod hT hH hwin (by decide) (hpowers hK) (by decide) (by decide) hsmall)

private def retained (X U V : ℕ) : Finset ℕ :=
  (primes (2 * X) 1 0).filter fun p => p ≤ U ∨ V < p

private theorem mem_retained {p X U V : ℕ} :
    p ∈ retained X U V ↔ (p ≤ 2 * X ∧ p.Prime) ∧ (p ≤ U ∨ V < p) := by
  have hmod (n : ℕ) : Nat.mod n 1 = 0 := Nat.mod_one n
  simp [retained, mem_primes, hmod]

-- Each count loses only primes above U and at most min y V.
private theorem prefix_bound {X U V y q a : ℕ} (hy : y ≤ 2 * X) (hUV : U ≤ V)
    (hcomp : 3 * (primes V q a).card ≤ 4 * (primes U q a).card) :
    3 * q * (primes y q a).card ≤ 4 * q * (primes y q a ∩ retained X U V).card := by
  let B := primes y q a
  let S := B ∩ retained X U V
  let D := primes (min y V) q a \ primes U q a
  have hD : B \ S = D := by
    refine Finset.ext fun p => ?_
    constructor
    · intro hp
      obtain ⟨hpB, hpS⟩ := mem_sdiff.mp hp
      obtain ⟨hpy, hprime, hpa⟩ := mem_primes.mp hpB
      have hmid : U < p ∧ p ≤ V := by
        constructor
        · by_contra! h
          exact hpS (mem_inter.mpr ⟨hpB, mem_retained.mpr ⟨⟨hpy.trans hy, hprime⟩, Or.inl h⟩⟩)
        · by_contra! h
          exact hpS (mem_inter.mpr ⟨hpB, mem_retained.mpr ⟨⟨hpy.trans hy, hprime⟩, Or.inr h⟩⟩)
      exact mem_sdiff.mpr ⟨mem_primes.mpr ⟨le_min hpy hmid.2, hprime, hpa⟩,
        fun h => (not_le_of_gt hmid.1) (mem_primes.mp h).1⟩
    · intro hp
      obtain ⟨hpD, hpU⟩ := mem_sdiff.mp hp
      obtain ⟨hle, hprime, hpa⟩ := mem_primes.mp hpD
      obtain ⟨hpy, hpV⟩ := le_min_iff.mp hle
      refine mem_sdiff.mpr ⟨mem_primes.mpr ⟨hpy, hprime, hpa⟩, ?_⟩
      intro h
      rcases (mem_retained.mp (mem_inter.mp h).2).2 with hU | hV
      · exact hpU (mem_primes.mpr ⟨hU, hprime, hpa⟩)
      · exact (not_lt_of_ge hpV) hV
  have hdel : 4 * D.card ≤ B.card := by
    by_cases hyU : y ≤ U
    · have h0 : D = ∅ := sdiff_eq_empty_iff_subset.mpr
        (primes_mono ((min_le_left y V).trans hyU))
      simp [h0]
    · have hUC : U ≤ min y V := le_min (by omega) hUV
      have hcard : D.card + (primes U q a).card = (primes (min y V) q a).card :=
        card_sdiff_add_card_eq_card (primes_mono hUC)
      have h1 := card_le_card (primes_mono (q := q) (a := a) (min_le_left y V))
      have h2 := card_le_card (primes_mono (q := q) (a := a) (min_le_right y V))
      dsimp [B]
      omega
  have hcard : D.card + S.card = B.card := by
    rw [← hD]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have h3 : 3 * B.card ≤ 4 * S.card := by omega
  simpa only [B, S, mul_assoc, mul_left_comm] using Nat.mul_le_mul_left q h3

private theorem central_empty {T H N : ℕ} (hT : 0 < T) (hX : 4 * T ≤ N) (hN : N ≤ 4 * T + 2 * H) :
    ((retained (4 * T) (2 * T - 1) (2 * (4 * T + 2 * H) / 3)).filter
      fun p => 3 * p ≥ N ∧ 3 * p ≤ 2 * N ∧
        (N - p) ∈ retained (4 * T) (2 * T - 1) (2 * (4 * T + 2 * H) / 3)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpA, hp1, hp2, hp'A⟩ := mem_filter.mp hp
  have hpU := (mem_retained.mp hpA).2
  have hp'U := (mem_retained.mp hp'A).2
  omega

private theorem eventually_window (d : ℕ) :
    ∀ᶠ k : ℝ in atTop, 200 * (Real.log 4 + (d + 1 : ℝ) * Real.log k) ≤ k := by
  have hε : 0 < 1 / (400 * (d + 1 : ℝ)) := by positivity
  have h := Real.isLittleO_log_id_atTop.def hε
  filter_upwards [h, eventually_ge_atTop (400 * Real.log 4), eventually_ge_atTop (100 : ℝ)] with k hk h4 hk100
  have hk0 : 0 ≤ k := by linarith
  have hlog : 0 ≤ Real.log k := by linarith [one_le_log hk100]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, id_eq, abs_of_nonneg hk0] at hk
  have hpos : 0 < 400 * (d + 1 : ℝ) := by positivity
  have hbound : Real.log k * (400 * (d + 1 : ℝ)) ≤ k := by
    apply (le_div_iff₀ hpos).mp
    simpa [div_eq_mul_inv, mul_comm] using hk
  linarith

-- T = k^(d+1) and H = k^d make H^d one factor of k larger than T^(d-1).
private theorem choose_parameters (d C X₀ : ℕ) (hd : 2 ≤ d) :
    ∃ T H K : ℕ, 100 ≤ T ∧ H ≤ T ∧ X₀ ≤ 4 * T ∧
      4 ≤ K ∧ K ^ 100 ≤ 4 * T ∧ 4 * T < (K + 1) ^ 100 ∧
      (H : ℝ) + 1 ≤ margin (4 * T) ∧
      3600 * (Real.log ((4 * T : ℕ) : ℝ)) ^ 3 ≤ ((4 * T : ℕ) : ℝ) ^ (1 / 4 : ℝ) ∧
      C * (4 * T) ^ (d - 1) < H ^ d := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp eventually_log_small.natCast_atTop
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_window d).natCast_atTop
  let k := a + b + X₀ + 4 ^ 100 + C * 4 ^ (d - 1) + 100
  let H := k ^ d
  let T := k ^ (d + 1)
  let K := Nat.nthRoot 100 (4 * T)
  have hk : 0 < k := by dsimp [k]; omega
  have hH : 0 < H := pow_pos hk _
  have hTk : k ≤ T := le_self_pow₀ hk (by omega)
  have hHT : H ≤ T := Nat.pow_le_pow_right hk (by omega)
  have hTk' (c : ℕ) (hc : c ≤ k) : c ≤ 4 * T := by omega
  have hT : 100 ≤ T := by dsimp [k] at hTk; omega
  have hKX : K ^ 100 ≤ 4 * T :=
    (Nat.le_nthRoot_iff (by decide : (100 : ℕ) ≠ 0)).mp (show K ≤ K from le_rfl)
  have hK4 : 4 ≤ K := (Nat.le_nthRoot_iff (by decide : (100 : ℕ) ≠ 0)).mpr
    (hTk' _ (by dsimp [k]; omega))
  have hXK : 4 * T < (K + 1) ^ 100 :=
    (Nat.nthRoot_lt_iff (by decide : (100 : ℕ) ≠ 0)).mp (show K < K + 1 by omega)
  have hXr : ((4 * T : ℕ) : ℝ) = 4 * (T : ℝ) := by simp
  have hlog : Real.log ((4 * T : ℕ) : ℝ) = Real.log 4 + (d + 1 : ℝ) * Real.log (k : ℝ) := by
    rw [hXr, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : (T : ℝ) ≠ 0)]
    simp [T, Real.log_pow]
  have hlogK := hb k (by dsimp [k]; omega : b ≤ k)
  rw [← hlog] at hlogK
  have hL : 1 ≤ Real.log ((4 * T : ℕ) : ℝ) :=
    one_le_log (by exact_mod_cast (by omega : 100 ≤ 4 * T))
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hhk : (H : ℝ) * (k : ℝ) = T := by exact_mod_cast (show H * k = T by simp [H, T, pow_succ])
  have hwin : (H : ℝ) + 1 ≤ margin (4 * T) := by
    apply (le_div_iff₀ (by positivity : 0 < 400 * Real.log ((4 * T : ℕ) : ℝ))).mpr
    calc
      _ ≤ (2 * (H : ℝ)) * (400 * Real.log ((4 * T : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * ((H : ℝ) * (200 * Real.log ((4 * T : ℕ) : ℝ))) := by ring
      _ ≤ 4 * ((H : ℝ) * (k : ℝ)) := by gcongr
      _ = ((4 * T : ℕ) : ℝ) := by rw [hhk, hXr]
  have hpow : H ^ d = k * T ^ (d - 1) := by
    dsimp [H, T]
    rw [← pow_mul, ← pow_mul, ← pow_succ']
    congr 1
    have he : (d + 1) * (d - 1) + (d + 1) = (d + 1) * d := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hf : (d + 1) * d = d * d + d := by ring
    omega
  have hbig : C * (4 * T) ^ (d - 1) < H ^ d := by
    rw [mul_pow, ← mul_assoc, hpow]
    have hlt : C * 4 ^ (d - 1) < k := by dsimp [k]; omega
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  exact ⟨T, H, K, hT, hHT, hTk' _ (by dsimp [k]; omega), hK4, hKX, hXK,
    hwin, ha _ (hTk' _ (by dsimp [k]; omega)), hbig⟩

end Conjectures.Cuts.PrefixDeficitAux

open Conjectures.Cuts.PrefixDeficitAux in
theorem Conjectures.Cuts.Refutebccc628a8b7ac95fdf5de860 : ¬ (by
  classical
  exact
    let P : ℕ → ℕ → ℕ → Finset ℕ := fun y q a =>
      (Finset.range (y+1)).filter (fun p => p.Prime ∧ Nat.mod p q = a)
    ∃ d C X₀ : ℕ, 2 ≤ d ∧ 0<C ∧ 16 ≤ X₀ ∧
      ∀ (X K : ℕ) (A : Finset ℕ), X₀ ≤ X →
        K^100 ≤ X → X < (K+1)^100 →
        (∀ p ∈ A, p.Prime ∧ p ≤ 2*X) →
        (∀ y q a : ℕ, y ≤ 2*X → 1 ≤ q → q ≤ K → a < q → Nat.Coprime a q →
          3*q*(P y q a).card ≤ 4*q*((P y q a) ∩ A).card + X/K) →
        let R : ℕ → ℕ := fun N =>
          (A.filter fun p => 3*p ≥ N ∧ 3*p ≤ 2*N ∧ (N-p) ∈ A).card
        let E := (Finset.Ico X (2*X)).filter (fun N => Even N ∧ (R N)^d < X^(d-1))
        E.card^d ≤ C*X^(d-1)) := by
  classical
  intro h
  obtain ⟨d, C, X₀, hd, _hC, _hX₀, h⟩ := h
  obtain ⟨T, H, K, hT, hHT, hX₀, hK, hKX, hXK, hwin, hsmall, hbig⟩ :=
    choose_parameters d C X₀ hd
  let X := 4 * T
  let U := 2 * T - 1
  let V := 2 * (4 * T + 2 * H) / 3
  let A := retained X U V
  have hUV : U ≤ V := by dsimp [U, V]; omega
  have hA : ∀ p ∈ A, Nat.Prime p ∧ p ≤ 2 * X := by
    intro p hp
    exact ⟨(mem_retained.mp hp).1.2, (mem_retained.mp hp).1.1⟩
  have hpref : ∀ y q a : ℕ, y ≤ 2 * X → 1 ≤ q → q ≤ K → a < q → a.Coprime q →
      3 * q * (primes y q a).card ≤ 4 * q * (primes y q a ∩ A).card + X / K := by
    intro y q a hy hq hqK haq ha
    have hcomp := endpoints hT hHT hwin hK hKX hsmall q a hq hqK haq ha
    exact (prefix_bound hy hUV hcomp).trans (Nat.le_add_right _ _)
  have hlim := h X K A hX₀ hKX hXK hA hpref
  let R : ℕ → ℕ := fun N =>
    (A.filter fun p => 3 * p ≥ N ∧ 3 * p ≤ 2 * N ∧ (N - p) ∈ A).card
  let E := (Ico X (2 * X)).filter fun N => Even N ∧ R N ^ d < X ^ (d - 1)
  change E.card ^ d ≤ C * X ^ (d - 1) at hlim
  let slice := (range H).image fun j => X + 2 * j
  have hslice : slice ⊆ E := by
    intro N hN
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hN
    have hjH := mem_range.mp hj
    have hpos : 0 < X := by dsimp [X]; omega
    have hN : X + 2 * j < 2 * X := by dsimp [X]; omega
    have hR : R (X + 2 * j) = 0 := by
      have hempty := central_empty (T := T) (H := H) (N := X + 2 * j) (by omega)
        (by dsimp [X]; omega) (by dsimp [X]; omega)
      exact congrArg Finset.card hempty
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hN⟩, ⟨2 * T + j, ?_⟩, ?_⟩
    · dsimp [X]
      omega
    · rw [hR, zero_pow (by omega : d ≠ 0)]
      exact pow_pos hpos _
  have hcard : slice.card = H := by
    rw [card_image_of_injective]
    · exact card_range _
    · intro j j' hj
      change X + 2 * j = X + 2 * j' at hj
      omega
  have hHE : H ≤ E.card := by rw [← hcard]; exact card_le_card hslice
  exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left hHE d) hlim)) hbig
