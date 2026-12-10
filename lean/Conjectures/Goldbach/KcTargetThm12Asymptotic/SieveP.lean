import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Brun
import Conjectures.Goldbach.KcTargetThm12Asymptotic.PrimeAP

/-!
The primes `q` of an interval and of a residue class for which `N - a q` has no prime
factor up to `z`: Brun's pure sieve with the distribution of primes in progressions.
-/

namespace KcThm12

open Finset

/-- The logarithm of a large integer exceeds any given bound. -/
theorem sieveP_log_ge (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ Real.log (N : ℝ) := by
  refine ⟨Nat.ceil (Real.exp K), fun N hN => ?_⟩
  have h1 : Real.exp K ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
  have h2 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos K) h1
  exact (Real.le_log_iff_exp_le h2).mpr h1

/-- A logarithm that is at least one forces a positive argument. -/
theorem sieveP_cast_pos (N : ℕ) (hL : 1 ≤ Real.log (N : ℝ)) : (0 : ℝ) < (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exfalso
    rw [h0, Nat.cast_zero, Real.log_zero] at hL
    linarith
  · exact Nat.cast_pos.mpr h0

/-- The condition `M ∣ N - a * q` fixes the residue class of `q` modulo `M`. -/
theorem sieveP_class (N a M : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M) (hN : Nat.Coprime N M) :
    ∃ r : ℕ, Nat.Coprime r M ∧
      ∀ q : ℕ, a * q ≤ N → (M ∣ N - a * q ↔ q % M = r % M) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a * b ≡ 1 [MOD M] := by
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha h1
      refine ⟨b, ?_⟩
      show a * b % M = 1 % M
      rw [hb, Nat.mod_eq_of_lt h1]
    · have h2 : M = 1 := by omega
      subst h2
      exact ⟨0, Nat.modEq_one⟩
  have hbM : Nat.Coprime b M := by
    have h1 : b * a ≡ 1 [MOD M] := by
      rw [mul_comm]
      exact hb
    exact Nat.coprime_of_mul_modEq_one a h1
  refine ⟨b * N, Nat.Coprime.mul_left hbM hN, fun q hq => ?_⟩
  rw [← Nat.modEq_iff_dvd' hq]
  constructor
  · intro h
    have h1 : b * (a * q) ≡ b * N [MOD M] := Nat.ModEq.mul_left b h
    have h2 : a * b * q ≡ 1 * q [MOD M] := Nat.ModEq.mul_right q hb
    have h3 : b * (a * q) = a * b * q := by ring
    rw [h3] at h1
    rw [one_mul] at h2
    exact h2.symm.trans h1
  · intro h
    have h0 : q ≡ b * N [MOD M] := h
    have h1 : a * q ≡ a * (b * N) [MOD M] := Nat.ModEq.mul_left a h0
    have h2 : a * b * N ≡ 1 * N [MOD M] := Nat.ModEq.mul_right N hb
    have h3 : a * (b * N) = a * b * N := by ring
    rw [h3] at h1
    rw [one_mul] at h2
    exact h1.trans h2

/-- The totient of a product of distinct primes. -/
theorem sieveP_totient_prod (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    Nat.totient (∏ l ∈ T, l) = ∏ l ∈ T, (l - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert l S hl ih =>
    have hS : ∀ x ∈ S, x.Prime := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hlp : l.Prime := hT l (Finset.mem_insert_self l S)
    have hcop : Nat.Coprime l (∏ x ∈ S, x) := by
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes hlp (hS x hx)).mpr (fun hxl => hl ?_)
      rw [hxl]
      exact hx
    rw [Finset.prod_insert hl, Finset.prod_insert hl, Nat.totient_mul hcop,
      Nat.totient_prime hlp, ih hS]

/-- The logarithms of the prime factors of `N` add up to at most `log N`. -/
theorem sieveP_sum_log_primeFactors (N : ℕ) (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log (q : ℝ) ≤ Real.log (N : ℝ) := by
  have h1 : ∑ q ∈ N.primeFactors, Real.log (q : ℝ) =
      Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro q hq
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [h1]
  apply Real.log_le_log
  · exact Nat.cast_pos.mpr
      (Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos))
  · exact Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N))

/-- Reciprocals of `l - 1` over integers `l` of `[3, n]` add up to at most `log n`. -/
theorem sieveP_sum_inv (n : ℕ) (S : Finset ℕ) (hS : ∀ l ∈ S, 3 ≤ l ∧ l ≤ n) :
    ∑ l ∈ S, (1 : ℝ) / ((l : ℝ) - 1) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hS0 : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro l hl
      have h1 := hS l hl
      omega
    simp [hS0, hn]
  have h1 : ∑ l ∈ S, (1 : ℝ) / ((l : ℝ) - 1) =
      ∑ j ∈ S.image (fun l : ℕ => (l - 1 : ℕ)), ((j : ℝ))⁻¹ := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl (fun l hl => ?_)
      have h3 := (hS l hl).1
      have h4 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [h4, one_div]
    · intro x hx y hy hxy
      have hx3 := (hS x hx).1
      have hy3 := (hS y hy).1
      have hxy' : x - 1 = y - 1 := hxy
      omega
  have h2 : S.image (fun l : ℕ => (l - 1 : ℕ)) ⊆ Finset.Ioc 1 n := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    have h3 := hS l hl
    rw [Finset.mem_Ioc]
    omega
  have h3 : ∑ j ∈ S.image (fun l : ℕ => (l - 1 : ℕ)), ((j : ℝ))⁻¹ ≤
      ∑ j ∈ Finset.Ioc 1 n, ((j : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg h2
      (fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg j))
  have h4 : (harmonic n : ℝ) = ∑ j ∈ Finset.Ioc 1 n, ((j : ℝ))⁻¹ + 1 := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [← Finset.sum_erase_add (Finset.Icc 1 n) _ (Finset.left_mem_Icc.mpr hn),
      Finset.Icc_erase_left, Nat.cast_one, inv_one]
  have h5 := harmonic_le_one_add_log n
  linarith

/-- The combinatorial factor of the sieve is below a small power of `N`. -/
theorem sieveP_num1 (L : ℝ) (hL : (71 : ℝ) ^ 8 ≤ L) :
    (Real.exp (L ^ ((3 : ℝ) / 8)) + 2) ^ (Nat.ceil (8 * L ^ ((3 : ℝ) / 8)) + 1) ≤
      Real.exp (L / 250) := by
  have hL0 : (0 : ℝ) ≤ L := le_trans (by positivity) hL
  obtain ⟨t, ht0, ht8, ht3⟩ :
      ∃ t : ℝ, 0 ≤ t ∧ t ^ 8 = L ∧ t ^ 3 = L ^ ((3 : ℝ) / 8) := by
    refine ⟨L ^ ((1 : ℝ) / 8), Real.rpow_nonneg hL0 _, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
  have ht71 : (71 : ℝ) ≤ t := by
    by_contra hlt
    have h1 : t ^ 8 < (71 : ℝ) ^ 8 := pow_lt_pow_left₀ (not_le.mp hlt) ht0 (by norm_num)
    linarith
  rw [← ht3]
  have hG1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have hG0 : (0 : ℝ) ≤ t ^ 3 := by linarith
  have hE2 : (2 : ℝ) ≤ Real.exp (t ^ 3) := by
    have h1 := Real.add_one_le_exp (t ^ 3)
    linarith
  have hz : Real.exp (t ^ 3) + 2 ≤ Real.exp (2 * t ^ 3) := by
    have h2 : Real.exp (2 * t ^ 3) = Real.exp (t ^ 3) * Real.exp (t ^ 3) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : 2 * Real.exp (t ^ 3) ≤ Real.exp (t ^ 3) * Real.exp (t ^ 3) :=
      mul_le_mul_of_nonneg_right hE2 (by linarith)
    rw [h2]
    linarith
  have hR : ((Nat.ceil (8 * t ^ 3) + 1 : ℕ) : ℝ) ≤ 8 * t ^ 3 + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * t ^ 3 by linarith)
    push_cast
    linarith
  have hexp : ((Nat.ceil (8 * t ^ 3) + 1 : ℕ) : ℝ) * (2 * t ^ 3) ≤ L / 250 := by
    have h3 : ((Nat.ceil (8 * t ^ 3) + 1 : ℕ) : ℝ) * (2 * t ^ 3) ≤
        (8 * t ^ 3 + 2) * (2 * t ^ 3) := mul_le_mul_of_nonneg_right hR (by linarith)
    have h4 : t ^ 3 * 1 ≤ t ^ 3 * t ^ 3 := mul_le_mul_of_nonneg_left hG1 hG0
    have h5 : (5000 : ℝ) ≤ t ^ 2 := by nlinarith
    have h6 : (0 : ℝ) ≤ (t ^ 2 - 5000) * (t ^ 3 * t ^ 3) :=
      mul_nonneg (by linarith) (mul_nonneg hG0 hG0)
    have h7 : (t ^ 2 - 5000) * (t ^ 3 * t ^ 3) = t ^ 8 - 5000 * (t ^ 3 * t ^ 3) := by ring
    have h8 : (8 * t ^ 3 + 2) * (2 * t ^ 3) = 16 * (t ^ 3 * t ^ 3) + 4 * (t ^ 3 * 1) := by
      ring
    rw [← ht8]
    linarith
  calc (Real.exp (t ^ 3) + 2) ^ (Nat.ceil (8 * t ^ 3) + 1)
      ≤ (Real.exp (2 * t ^ 3)) ^ (Nat.ceil (8 * t ^ 3) + 1) :=
        pow_le_pow_left₀ (by linarith) hz _
    _ = Real.exp (((Nat.ceil (8 * t ^ 3) + 1 : ℕ) : ℝ) * (2 * t ^ 3)) := by
        rw [Real.exp_nat_mul]
    _ ≤ Real.exp (L / 250) := Real.exp_le_exp.mpr hexp

/-- A power of the logarithm is below a small power of `N`. -/
theorem sieveP_num2 (C L : ℝ) (hC : 0 ≤ C) (hL1 : 1 ≤ L) (hL : (C + 1) * 125000000 ≤ L) :
    (C * Real.exp (L / 2) * L ^ 2 + L) * Real.exp (L / 250) ≤ Real.exp (L * (51 / 100)) := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have h1 : (L / 500) ^ 3 ≤ Real.exp (3 * L / 500) := by
    have h2 : Real.exp (3 * L / 500) = Real.exp (L / 500) ^ 3 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 : L / 500 ≤ Real.exp (L / 500) := by
      have h := Real.add_one_le_exp (L / 500)
      linarith
    rw [h2]
    exact pow_le_pow_left₀ (by linarith) h3 3
  have h4 : L * 1 ≤ L * L := mul_le_mul_of_nonneg_left hL1 hL0
  have h5 : (C + 1) * 125000000 * (L * L) ≤ L * (L * L) :=
    mul_le_mul_of_nonneg_right hL (mul_nonneg hL0 hL0)
  have h6 : (L / 500) ^ 3 = L * (L * L) / 125000000 := by ring
  have hpoly : C * (L * L) + L ≤ Real.exp (3 * L / 500) := by
    have h7 : (C + 1) * 125000000 * (L * L) =
        125000000 * (C * (L * L)) + 125000000 * (L * L) := by ring
    rw [h6] at h1
    linarith
  have hE : Real.exp (L * (51 / 100)) =
      Real.exp (L / 2) * Real.exp (3 * L / 500) * Real.exp (L / 250) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE1 : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
  have hE0 : 0 < Real.exp (L / 2) := Real.exp_pos _
  have h8 : C * Real.exp (L / 2) * L ^ 2 + L ≤ Real.exp (L / 2) * (C * (L * L) + L) := by
    have h9 : 1 * L ≤ Real.exp (L / 2) * L := mul_le_mul_of_nonneg_right hE1 hL0
    have h10 : Real.exp (L / 2) * (C * (L * L) + L) =
        C * Real.exp (L / 2) * L ^ 2 + Real.exp (L / 2) * L := by ring
    rw [h10]
    linarith
  have h11 : Real.exp (L / 2) * (C * (L * L) + L) ≤
      Real.exp (L / 2) * Real.exp (3 * L / 500) :=
    mul_le_mul_of_nonneg_left hpoly hE0.le
  rw [hE]
  exact mul_le_mul_of_nonneg_right (le_trans h8 h11) (Real.exp_pos _).le

/-- The truncation term of the sieve is below `exp (-G)`. -/
theorem sieveP_tail (G : ℝ) (R : ℕ) (hG : 1 ≤ G) (hR : 8 * G ≤ (R : ℝ) + 1) :
    3 * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) ≤ Real.exp (-G) := by
  have h1 := brun_tail G R (by linarith) hR
  have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h := Real.add_one_le_exp (-(1 / 2) : ℝ)
    linarith
  have h2 : (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (-G) * Real.exp (-(3 * G)) := by
    calc (1 / 2 : ℝ) ^ (R + 1) ≤ (Real.exp (-(1 / 2))) ^ (R + 1) :=
          pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (((R + 1 : ℕ) : ℝ) * (-(1 / 2))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-G + -(3 * G)) := by
          apply Real.exp_le_exp.mpr
          push_cast
          linarith
      _ = Real.exp (-G) * Real.exp (-(3 * G)) := Real.exp_add _ _
  have h5 : Real.exp (-(3 * G)) * Real.exp (3 * G) = 1 := by
    rw [← Real.exp_add]
    simp
  have h6 : (4 : ℝ) ≤ Real.exp (3 * G) := by
    have h := Real.add_one_le_exp (3 * G)
    linarith
  have h7 : 0 < Real.exp (-(3 * G)) := Real.exp_pos _
  have h8 : 0 < Real.exp (-G) := Real.exp_pos _
  have h9 : Real.exp (-(3 * G)) * 4 ≤ 1 :=
    calc Real.exp (-(3 * G)) * 4 ≤ Real.exp (-(3 * G)) * Real.exp (3 * G) :=
          mul_le_mul_of_nonneg_left h6 h7.le
      _ = 1 := h5
  have h10 : 3 * (Real.exp (-G) * Real.exp (-(3 * G))) ≤ Real.exp (-G) := by
    have h11 : Real.exp (-G) * (Real.exp (-(3 * G)) * 4) ≤ Real.exp (-G) * 1 :=
      mul_le_mul_of_nonneg_left h9 h8.le
    have h12 : 0 ≤ Real.exp (-G) * Real.exp (-(3 * G)) := (mul_pos h8 h7).le
    have h13 : Real.exp (-G) * (Real.exp (-(3 * G)) * 4) =
        4 * (Real.exp (-G) * Real.exp (-(3 * G))) := by ring
    linarith
  linarith

/-- The modulus `h * ∏ T` stays below `N`. -/
theorem sieveP_modulus_le (N : ℕ) (hL71 : (71 : ℝ) ^ 8 ≤ Real.log (N : ℝ)) (h : ℕ)
    (hh : (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50)) (T : Finset ℕ)
    (hT : ∀ l ∈ T, (l : ℝ) ≤ zz N)
    (hcard : T.card ≤ Nat.ceil (8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) + 1) :
    h * ∏ l ∈ T, l ≤ N := by
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := le_trans (by norm_num) hL71
  have hNpos : (0 : ℝ) < (N : ℝ) := sieveP_cast_pos N hL1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h0 : 0 < N := Nat.cast_pos.mp hNpos
    exact_mod_cast h0
  have hz1 : (1 : ℝ) ≤ zz N :=
    Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have h1 : ((∏ l ∈ T, l : ℕ) : ℝ) ≤ zz N ^ T.card := by
    rw [Nat.cast_prod]
    calc ∏ l ∈ T, (l : ℝ) ≤ ∏ _l ∈ T, zz N :=
          Finset.prod_le_prod₀ (fun l _ => Nat.cast_nonneg l) hT
      _ = zz N ^ T.card := Finset.prod_const _
  have h2 : zz N ^ T.card ≤ Real.exp (Real.log (N : ℝ) / 250) := by
    calc zz N ^ T.card
        ≤ zz N ^ (Nat.ceil (8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) + 1) :=
          pow_le_pow_right₀ hz1 hcard
      _ ≤ (zz N + 2) ^ (Nat.ceil (8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ Real.exp (Real.log (N : ℝ) / 250) := sieveP_num1 (Real.log (N : ℝ)) hL71
  have h3 : Real.exp (Real.log (N : ℝ) / 250) = (N : ℝ) ^ ((1 : ℝ) / 250) := by
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have h4 : (N : ℝ) ^ ((23 : ℝ) / 50) * (N : ℝ) ^ ((1 : ℝ) / 250) ≤ (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    calc (N : ℝ) ^ ((23 : ℝ) / 50 + 1 / 250) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have h5 : ((h * ∏ l ∈ T, l : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [Nat.cast_mul]
    refine le_trans (mul_le_mul hh ?_ (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) h4
    rw [← h3]
    exact le_trans h1 h2
  exact Nat.cast_le.mp h5

/-- The error term of the sieve is below `N ^ (51 / 100)`. -/
theorem sieveP_err (C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hL71 : (71 : ℝ) ^ 8 ≤ Real.log (N : ℝ))
    (hLC : (C + 1) * 125000000 ≤ Real.log (N : ℝ)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ zz N + 2) :
    (C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ)) *
        c ^ (Nat.ceil (8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) + 1) ≤
      (N : ℝ) ^ ((51 : ℝ) / 100) := by
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := le_trans (by norm_num) hL71
  have hNpos : (0 : ℝ) < (N : ℝ) := sieveP_cast_pos N hL1
  have h1 : c ^ (Nat.ceil (8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) + 1) ≤
      Real.exp (Real.log (N : ℝ) / 250) :=
    le_trans (pow_le_pow_left₀ hc0 hc _) (sieveP_num1 (Real.log (N : ℝ)) hL71)
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hpow : (N : ℝ) ^ ((51 : ℝ) / 100) = Real.exp (Real.log (N : ℝ) * (51 / 100)) :=
    Real.rpow_def_of_pos hNpos _
  have h2 := sieveP_num2 C (Real.log (N : ℝ)) hC hL1 hLC
  have h3 : 0 ≤ C * Real.exp (Real.log (N : ℝ) / 2) * (Real.log (N : ℝ)) ^ 2 +
      Real.log (N : ℝ) := by
    have h4 : 0 ≤ C * Real.exp (Real.log (N : ℝ) / 2) * (Real.log (N : ℝ)) ^ 2 :=
      mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (sq_nonneg _)
    linarith
  rw [hsqrt, hpow]
  exact le_trans (mul_le_mul_of_nonneg_left h1 h3) h2

/-- Membership in the sifting set. -/
theorem sieveP_mem_PA {N a l : ℕ} :
    l ∈ PA N a ↔ l ≤ Nat.floor (zz N) ∧ l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N := by
  unfold PA
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]

/-- The level of distribution: the primes of a class modulo `h * ∏ T`. -/
theorem sieveP_level (C : ℝ)
    (hC : ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
      n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (N a h n₁ m : ℕ) (hN2 : 2 ≤ N) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hn : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T : Finset ℕ) (hTp : ∀ l ∈ T, l.Prime) (hTa : ∀ l ∈ T, ¬ l ∣ a)
    (hTN : ∀ l ∈ T, ¬ l ∣ N) (hTh : ∀ l ∈ T, ¬ l ∣ h)
    (hah : Nat.Coprime a h) (hNh : Nat.Coprime N h)
    (hM : h * ∏ l ∈ T, l ≤ N) :
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ T, l ∣ N - a * q), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * ∏ l ∈ T, (1 / ((l : ℝ) - 1))| ≤
      C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) := by
  have hhe : Nat.Coprime h (∏ l ∈ T, l) :=
    Nat.Coprime.prod_right (fun l hl =>
      (((hTp l hl).coprime_iff_not_dvd).mpr (hTh l hl)).symm)
  have hae : Nat.Coprime a (∏ l ∈ T, l) :=
    Nat.Coprime.prod_right (fun l hl =>
      (((hTp l hl).coprime_iff_not_dvd).mpr (hTa l hl)).symm)
  have hNe : Nat.Coprime N (∏ l ∈ T, l) :=
    Nat.Coprime.prod_right (fun l hl =>
      (((hTp l hl).coprime_iff_not_dvd).mpr (hTN l hl)).symm)
  have hepos : 0 < ∏ l ∈ T, l := Finset.prod_pos (fun l hl => (hTp l hl).pos)
  have hMpos : 0 < h * ∏ l ∈ T, l := Nat.mul_pos hh hepos
  obtain ⟨r, hr, hclass⟩ := sieveP_class N a (h * ∏ l ∈ T, l) hMpos
    (Nat.Coprime.mul_right hah hae) (Nat.Coprime.mul_right hNh hNe)
  have hm : m ≤ N := le_trans (Nat.le_mul_of_pos_left m ha) ham
  have hkey : ∀ q ∈ Finset.Icc n₁ m, ((h ∣ N - a * q ∧ ∀ l ∈ T, l ∣ N - a * q) ↔
      q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)) := by
    intro q hq
    have hq2 : a * q ≤ N :=
      le_trans (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hq).2) ham
    rw [← hclass q hq2]
    constructor
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hhe h1
        (Finset.prod_primes_dvd _ (fun l hl => (hTp l hl).prime) h2)
    · intro h1
      exact ⟨dvd_trans (dvd_mul_right h _) h1, fun l hl =>
        dvd_trans (dvd_trans (Finset.dvd_prod_of_mem (fun l => l) hl) (dvd_mul_left _ h)) h1⟩
  have hsplit : (∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ)) =
      (∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ T, l ∣ N - a * q), Real.log (q : ℝ)) +
      ∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q ∣ N ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)))
        (fun q => ¬ q ∣ N)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hq, hp, hmod⟩, hqN⟩
        exact ⟨hq, hp, hqN, (hkey q hq).mpr hmod⟩
      · rintro ⟨hq, hp, hqN, hdiv⟩
        exact ⟨⟨hq, hp, (hkey q hq).mp hdiv⟩, hqN⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, not_not]
      constructor
      · rintro ⟨⟨hq, hp, hmod⟩, hqN⟩
        exact ⟨hq, hp, hqN, hmod⟩
      · rintro ⟨hq, hp, hqN, hmod⟩
        exact ⟨⟨hq, hp, hmod⟩, hqN⟩
  have hrem0 : 0 ≤ ∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q ∣ N ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ) :=
    Finset.sum_nonneg (fun q _ => Real.log_natCast_nonneg q)
  have hrem1 : ∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q ∣ N ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ) ≤ Real.log (N : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := N.primeFactors) ?_ ?_)
      (sieveP_sum_log_primeFactors N (by omega))
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact Nat.mem_primeFactors.mpr ⟨hq.2.1, hq.2.2.1, by omega⟩
    · intro q _ _
      exact Real.log_natCast_nonneg q
  have htot : (Nat.totient (h * ∏ l ∈ T, l) : ℝ) =
      (Nat.totient h : ℝ) * ∏ l ∈ T, ((l : ℝ) - 1) := by
    rw [Nat.totient_mul hhe, sieveP_totient_prod T hTp, Nat.cast_mul, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [Nat.cast_sub (hTp l hl).one_le, Nat.cast_one]
  have hmain : ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
        ∏ l ∈ T, (1 / ((l : ℝ) - 1)) =
      ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient (h * ∏ l ∈ T, l) : ℝ) := by
    rw [htot, Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, mul_one]
  have hap := hC (h * ∏ l ∈ T, l) r n₁ m N hMpos hr hn hm hM hN2
  rw [hsplit] at hap
  rw [hmain]
  rw [abs_le] at hap ⊢
  constructor
  · linarith [hap.1]
  · linarith [hap.2]

/-- The sieve estimate for a fixed large `N`. -/
theorem sieveP_main (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
      n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (N : ℕ) (hL71 : (71 : ℝ) ^ 8 ≤ Real.log (N : ℝ))
    (hLC : (C + 1) * 125000000 ≤ Real.log (N : ℝ)) (hNeven : Even N)
    (a h n₁ m : ℕ) (ha : 1 ≤ a)
    (hapf : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N)
    (hh : 1 ≤ h) (hhle : (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50)) (hhN : Nat.Coprime h N)
    (hhpf : ∀ p ∈ h.primeFactors, zz N < (p : ℝ))
    (hn : n₁ ≤ m + 1) (ham : a * m ≤ N) :
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * V1 N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
          Real.exp (-(Real.log (N : ℝ)) ^ ((3 : ℝ) / 8)) + (N : ℝ) ^ ((51 : ℝ) / 100) := by
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := le_trans (by norm_num) hL71
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have h01 : N = 0 ∨ N = 1 := by omega
    rcases h01 with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero] at hL1
      linarith
    · rw [h0, Nat.cast_one, Real.log_one] at hL1
      linarith
  have hG1 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 8) :=
    Real.one_le_rpow hL1 (by norm_num)
  have hz0 : (0 : ℝ) ≤ zz N := (Real.exp_pos _).le
  have hz1 : (1 : ℝ) ≤ zz N := Real.one_le_exp (by linarith)
  have hzlog : Real.log (zz N) = Real.log (N : ℝ) ^ ((3 : ℝ) / 8) := Real.log_exp _
  have hPA : ∀ l ∈ PA N a, 3 ≤ l ∧ l ≤ Nat.floor (zz N) := by
    intro l hl
    obtain ⟨h1, h2, -, h4⟩ := sieveP_mem_PA.mp hl
    refine ⟨?_, h1⟩
    have h5 : l ≠ 2 := by
      intro h6
      rw [h6] at h4
      exact h4 hNeven.two_dvd
    have h7 := h2.two_le
    omega
  have hg0 : ∀ l ∈ PA N a, (0 : ℝ) ≤ 1 / ((l : ℝ) - 1) := by
    intro l hl
    have h1 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (hPA l hl).1
    apply div_nonneg zero_le_one
    linarith
  have hGsum : ∑ l ∈ PA N a, (1 : ℝ) / ((l : ℝ) - 1) ≤
      Real.log (N : ℝ) ^ ((3 : ℝ) / 8) := by
    refine le_trans (sieveP_sum_inv (Nat.floor (zz N)) (PA N a) hPA) ?_
    rw [← hzlog]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hz1)) (Nat.floor_le hz0)
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = Nat.ceil (8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) :=
    ⟨_, rfl⟩
  have hR8 : 8 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8) ≤ (R : ℝ) := by
    rw [hRdef]
    exact Nat.le_ceil _
  have hGR : 2 * Real.log (N : ℝ) ^ ((3 : ℝ) / 8) ≤ (R : ℝ) + 2 := by linarith
  have hX0 : (0 : ℝ) ≤ ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr0 : (0 : ℝ) ≤ C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
      Real.log (N : ℝ) := by
    have h1 : 0 ≤ C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
      mul_nonneg (mul_nonneg hCpos.le (Real.sqrt_nonneg _)) (sq_nonneg _)
    linarith
  have hah : Nat.Coprime a h := by
    apply Nat.coprime_of_dvd
    intro k hk hka hkh
    have h1 := hapf k (Nat.mem_primeFactors.mpr ⟨hk, hka, by omega⟩)
    have h2 := hhpf k (Nat.mem_primeFactors.mpr ⟨hk, hkh, by omega⟩)
    linarith
  have hlevel : ∀ T : Finset ℕ, T ⊆ PA N a → T.card ≤ R + 1 →
      |(∑ q ∈ ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q)).filter
          (fun q => T ⊆ (PA N a).filter (fun l => l ∣ N - a * q)), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * ∏ l ∈ T, (1 / ((l : ℝ) - 1))| ≤
      C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) := by
    intro T hT hcard
    have hTm : ∀ l ∈ T, l ≤ Nat.floor (zz N) ∧ l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N :=
      fun l hl => sieveP_mem_PA.mp (hT hl)
    have hTz : ∀ l ∈ T, (l : ℝ) ≤ zz N := fun l hl =>
      le_trans (Nat.cast_le.mpr (hTm l hl).1) (Nat.floor_le hz0)
    have hTh : ∀ l ∈ T, ¬ l ∣ h := by
      intro l hl hdvd
      have h1 := hhpf l (Nat.mem_primeFactors.mpr ⟨(hTm l hl).2.1, hdvd, by omega⟩)
      have h2 := hTz l hl
      linarith
    have hM : h * ∏ l ∈ T, l ≤ N :=
      sieveP_modulus_le N hL71 h hhle T hTz (by rw [← hRdef]; exact hcard)
    have hlev := sieveP_level C hC N a h n₁ m hN2 ha hh hn ham T
      (fun l hl => (hTm l hl).2.1) (fun l hl => (hTm l hl).2.2.1)
      (fun l hl => (hTm l hl).2.2.2) hTh hah hhN.symm hM
    have hset : ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q)).filter
          (fun q => T ⊆ (PA N a).filter (fun l => l ∣ N - a * q)) =
        (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ T, l ∣ N - a * q) := by
      ext q
      simp only [Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨⟨hq, hp, hqN, hd⟩, hsub⟩
        exact ⟨hq, hp, hqN, hd, fun l hl => (hsub hl).2⟩
      · rintro ⟨hq, hp, hqN, hd, hall⟩
        exact ⟨⟨hq, hp, hqN, hd⟩, fun l hl => ⟨hT hl, hall l hl⟩⟩
    rw [hset]
    exact hlev
  have hbrun := brun_pure (ι := ℕ)
    ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q))
    (fun q => Real.log (q : ℝ)) (fun q _ => Real.log_natCast_nonneg q)
    (PA N a) (fun q => (PA N a).filter (fun l => l ∣ N - a * q))
    (fun q _ => Finset.filter_subset _ _)
    (fun l => 1 / ((l : ℝ) - 1)) hg0
    (((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ)) hX0 R
    (C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ)) hr0
    hlevel (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) hGsum hGR
  have hS : (∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) =
      ∑ q ∈ ((Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q)).filter
          (fun q => (PA N a).filter (fun l => l ∣ N - a * q) = ∅), Real.log (q : ℝ) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_filter, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨hq, hp, hqN, hd, hall⟩
      exact ⟨⟨hq, hp, hqN, hd⟩, fun l hl => hall l hl⟩
    · rintro ⟨⟨hq, hp, hqN, hd⟩, hall⟩
      exact ⟨hq, hp, hqN, hd, fun l hl => @hall l hl⟩
  have hV : V1 N a = ∏ l ∈ PA N a, (1 - 1 / ((l : ℝ) - 1)) := rfl
  rw [hS, hV]
  refine le_trans hbrun (add_le_add ?_ ?_)
  · calc 3 * (((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ)) *
          ((Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ (R + 1) / ((R + 1).factorial : ℝ))
        = ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
          (3 * ((Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ (R + 1) /
            ((R + 1).factorial : ℝ))) := by ring
      _ ≤ ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
          Real.exp (-(Real.log (N : ℝ)) ^ ((3 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left
            (sieveP_tail (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) R hG1 (by linarith)) hX0
  · have hcard : ((PA N a).card : ℝ) + 1 ≤ zz N + 2 := by
      have h1 : (PA N a).card ≤ Nat.floor (zz N) + 1 := by
        unfold PA
        exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_range _))
      have h2 : ((PA N a).card : ℝ) ≤ (Nat.floor (zz N) : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (Nat.floor (zz N) : ℝ) ≤ zz N := Nat.floor_le hz0
      linarith
    rw [hRdef]
    exact sieveP_err C hCpos.le N hL71 hLC _ (by positivity) hcard

theorem sieveP : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ a h n₁ m : ℕ,
    1 ≤ a → Nat.Coprime a N → (∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N) →
    1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ ((23 : ℝ) / 50) → Nat.Coprime h N →
    (∀ p ∈ h.primeFactors, zz N < (p : ℝ)) →
    n₁ ≤ m + 1 → a * m ≤ N →
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ PA N a, ¬ l ∣ N - a * q), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * V1 N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
          Real.exp (-(Real.log (N : ℝ)) ^ ((3 : ℝ) / 8)) + (N : ℝ) ^ ((51 : ℝ) / 100) := by
  obtain ⟨C, hCpos, hC⟩ := theta_ap_interval
  obtain ⟨N₀, hN₀⟩ := sieveP_log_ge (max ((71 : ℝ) ^ 8) ((C + 1) * 125000000))
  refine ⟨N₀, fun N hN hNeven a h n₁ m ha _ hapf hh hhle hhN hhpf hn ham => ?_⟩
  have hLK := hN₀ N hN
  exact sieveP_main C hCpos hC N (le_trans (le_max_left _ _) hLK)
    (le_trans (le_max_right _ _) hLK) hNeven a h n₁ m ha hapf hh hhle hhN hhpf hn ham

end KcThm12
