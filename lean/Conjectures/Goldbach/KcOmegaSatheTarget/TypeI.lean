import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeIRed
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeIAux
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeIGrh
import Conjectures.Goldbach.KcOmegaSatheTarget.Brun
import Conjectures.Goldbach.KcOmegaSatheTarget.BrunTail
import Conjectures.Goldbach.KcOmegaSatheTarget.TIMain.Main

/-!
# Type I block of Proposition 11.8 (`blk118TypeI_proof : Blk118TypeI`)

Combines Brun truncation (`Brun.brun_Rz`, `Brun.brun_density`, `BrunTail.brun_tail`),
pointwise GRH for primes in arithmetic progressions (`grh_primes_ap`), and the
main-term asymptotic (`TIM.tiMain_proof`) to prove `TIPerM` and hence `Blk118TypeI`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace TypeIFinal

/-! ## Single-modulus prime sum in arithmetic progression -/

/-- For a modulus `k < q` (for all `q ∈ (Y1, Y2]`), either `(k, mN) = 1` (GRH gives main term
`Wsum / φ(k)` plus error) or `¬ (k, mN) = 1` (no prime `q ∈ (Y1, Y2]` satisfies `k ∣ N - mq`). -/
lemma single_k_ap (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hgrh : ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
      ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
      (∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) →
      |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
          (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
        C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2)
    (N m Y1 Y2 k : ℕ) (hk : 1 ≤ k) (hmN : Nat.Coprime m N) (hY1 : 1 ≤ Y1)
    (hmq : ∀ q, Y1 < q → q ≤ Y2 → m * q < N ∧ (k : ℝ) < (q : ℝ))
    (W : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B)
    (hWm : ∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) :
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, if k ∣ N - m * q then W q else 0) -
        (if Nat.Coprime k (m * N) then (1 / (Nat.totient k : ℝ)) else 0) *
          ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2 := by
  by_cases hcop : Nat.Coprime k (m * N)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcop h)]
    have hkm : Nat.Coprime m k := (Nat.coprime_mul_iff_right.mp hcop).1.symm
    have hkN : Nat.Coprime N k := (Nat.coprime_mul_iff_right.mp hcop).2.symm
    set c := resid N m k
    have hc : Nat.Coprime c k := resid_coprime N m k hk hkm hkN
    have hsum_eq : (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, if k ∣ N - m * q then W q else 0) =
        ∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp, hdv⟩
        exact ⟨⟨h1, h2⟩, hp, (dvd_sub_iff_mod N m k q hk hkm (hmq q h1 h2).1.le).mp hdv⟩
      · rintro ⟨⟨h1, h2⟩, hp, hmod⟩
        exact ⟨⟨h1, h2⟩, hp, (dvd_sub_iff_mod N m k q hk hkm (hmq q h1 h2).1.le).mpr hmod⟩
    rw [hsum_eq]
    exact hgrh k c Y1 Y2 hk hc hY1 W B hB hW hWm
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcop), zero_mul, sub_zero]
    have hzero : ∀ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, ¬ k ∣ N - m * q := by
      intro q hq hdv
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      obtain ⟨⟨h1, h2⟩, hpq⟩ := hq
      have hne1 : Nat.gcd k (m * N) ≠ 1 := Nat.coprime_iff_gcd_eq_one.not.mp hcop
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
      have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_left k (m * N))
      have hpmN : p ∣ m * N := dvd_trans hpg (Nat.gcd_dvd_right k (m * N))
      have hpv : p ∣ N - m * q := dvd_trans hpk hdv
      rcases hp.dvd_mul.mp hpmN with hpm | hpN
      · have hpmq : p ∣ m * q := dvd_trans hpm (dvd_mul_right m q)
        have hpN' : p ∣ N := by
          have := Nat.dvd_add hpv hpmq
          rwa [Nat.sub_add_cancel (hmq q h1 h2).1.le] at this
        have hp1 : p ∣ 1 := hmN.gcd_eq_one ▸ Nat.dvd_gcd hpm hpN'
        exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
      · have hpmq : p ∣ m * q := by
          have hsub : m * q = N - (N - m * q) := (Nat.sub_sub_self (hmq q h1 h2).1.le).symm
          rw [hsub]
          exact Nat.dvd_sub hpN hpv
        rcases hp.dvd_mul.mp hpmq with hpm | hpq_dvd
        · have hp1 : p ∣ 1 := hmN.gcd_eq_one ▸ Nat.dvd_gcd hpm hpN
          exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
        · have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hpq).mp hpq_dvd
          have hple : p ≤ k := Nat.le_of_dvd (by omega) hpk
          have hqle : (q : ℝ) ≤ (k : ℝ) := by rw [← hpeq]; exact_mod_cast hple
          linarith [(hmq q h1 h2).2]
    have hsum0 : (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, if k ∣ N - m * q then W q else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact ite_eq_right_iff.mpr (fun h => absurd h (hzero q hq))
    rw [hsum0, abs_zero]
    positivity

/-! ## One-modulus Brun + GRH asymptotic -/

lemma one_mod_brun_grh (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hgrh : ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
      ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
      (∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) →
      |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
          (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
        C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * (k : ℝ) * ((Y2 : ℝ) + 2)) ^ 2)
    (N m Y1 Y2 t R0 : ℕ) (z Fmax L3 : ℝ) (hz : 1 ≤ z) (ht1 : 1 ≤ t) (hmN : Nat.Coprime m N)
    (hY1 : 1 ≤ Y1) (_hL3_nn : 0 ≤ L3)
    (ht_rough : ∀ p ∈ t.primeFactors, z < (p : ℝ))
    (hf_bound : ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      (f : ℝ) ≤ Fmax)
    (hmq : ∀ q, Y1 < q → q ≤ Y2 → m * q < N ∧ (t : ℝ) * Fmax < (q : ℝ))
    (hL3 : ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ≤ L3)
    (W : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B)
    (hWm : ∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) :
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime,
        if t ∣ N - m * q then Rr z (N - m * q) * W q else 0) -
      (if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) *
        (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * N),
          (1 - 1 / ((p : ℝ) - 1))) *
        (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q)| ≤
    (2 / (Nat.totient t : ℝ)) *
      (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
        (1 : ℝ) / (Nat.totient f : ℝ)) *
      (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q) +
    (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
      (C_grh * B * Real.sqrt (Y2 : ℝ) * L3 ^ 2) := by
  set Q := (Finset.Ioc Y1 Y2).filter Nat.Prime with hQdef
  set Wsum : ℝ := ∑ q ∈ Q, W q with hWsum
  set Fle := (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0) with hFle
  set Feq := (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1) with hFeq
  set Fall := (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1) with hFall
  set E_grh : ℝ := C_grh * B * Real.sqrt (Y2 : ℝ) * L3 ^ 2 with hEgrh
  have hEgrh0 : 0 ≤ E_grh := by positivity
  have hWsum0 : 0 ≤ Wsum := by
    apply Finset.sum_nonneg; intro q hq
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    exact (hW q hq'.1 hq'.2).1
  have hφt_pos : (0 : ℝ) < Nat.totient t := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
  -- Properties of any `f ∈ Fall`: `1 ≤ f`, `Nat.Coprime t f`, `single_k_ap` bound
  have hf_cop : ∀ f ∈ (Brun.Pz z).divisors, 1 ≤ f ∧ Nat.Coprime t f := by
    intro f hf
    have hfd := Nat.mem_divisors.mp hf
    have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_dvd_iff] at hfd; exact hfd.2 hfd.1)
    refine ⟨hf1, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpt : p ∣ t := dvd_trans hpg (Nat.gcd_dvd_left t f)
    have hpf : p ∣ f := dvd_trans hpg (Nat.gcd_dvd_right t f)
    have hpz1 : z < (p : ℝ) := ht_rough p (Nat.mem_primeFactors.mpr ⟨hp, hpt, by omega⟩)
    have hpz2 : (p : ℝ) ≤ z := (Brun.prime_dvd_Pz (by linarith) hp).mp (dvd_trans hpf hfd.1)
    linarith
  have hS_ap : ∀ f ∈ Fall,
      |(∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0) -
        (if Nat.Coprime (t * f) (m * N) then (1 / (Nat.totient (t * f) : ℝ)) else 0) * Wsum| ≤
        E_grh := by
    intro f hf
    have hf_div : f ∈ (Brun.Pz z).divisors := (Finset.mem_filter.mp hf).1
    obtain ⟨hf1, htf_cop⟩ := hf_cop f hf_div
    have htf1 : 1 ≤ t * f := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hmq_tf : ∀ q, Y1 < q → q ≤ Y2 → m * q < N ∧ ((t * f : ℕ) : ℝ) < (q : ℝ) := by
      intro q h1 h2
      refine ⟨(hmq q h1 h2).1, ?_⟩
      push_cast
      have hle : (t : ℝ) * (f : ℝ) ≤ (t : ℝ) * Fmax :=
        mul_le_mul_of_nonneg_left (hf_bound f hf) (Nat.cast_nonneg _)
      linarith [(hmq q h1 h2).2]
    have h1 := single_k_ap C_grh hC_grh hgrh N m Y1 Y2 (t * f) htf1 hmN hY1 hmq_tf W B hB hW hWm
    have hlog_nn : 0 ≤ Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ ((t * f : ℕ) : ℝ) := by exact_mod_cast htf1
      have : (0 : ℝ) ≤ (Y2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsq : Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ^ 2 ≤ L3 ^ 2 :=
      pow_le_pow_left₀ hlog_nn (hL3 f hf) 2
    calc _ ≤ C_grh * B * Real.sqrt (Y2 : ℝ) * Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ^ 2 := h1
      _ ≤ E_grh := mul_le_mul_of_nonneg_left hsq (by positivity)
  -- Step 1: Brun truncation on `Q`
  have hbrun_sum :
      |(∑ q ∈ Q, if t ∣ N - m * q then Rr z (N - m * q) * W q else 0) -
        ∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
          (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0)| ≤
      ∑ f ∈ Feq, ∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0 := by
    -- Swap sums over `f` and `q`
    have hswap1 : (∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
          (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0)) =
        ∑ q ∈ Q, if t ∣ N - m * q then
          (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f ∣ N - m * q ∧ f.primeFactors.card ≤ R0),
            (ArithmeticFunction.moebius f : ℝ)) * W q else 0 := by
      have h1 : ∀ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
            (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0) =
          ∑ q ∈ Q, if t ∣ N - m * q then
            (if f ∣ N - m * q then (ArithmeticFunction.moebius f : ℝ) * W q else 0) else 0 := by
        intro f hf
        have hcop_tf := (hf_cop f (Finset.mem_filter.mp hf).1).2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        by_cases htv : t ∣ N - m * q <;> by_cases hfv : f ∣ N - m * q
        · have htfv : t * f ∣ N - m * q := hcop_tf.mul_dvd_of_dvd_of_dvd htv hfv
          rw [ite_eq_left_iff.mpr (fun h => absurd htfv h),
            ite_eq_left_iff.mpr (fun h => absurd htv h),
            ite_eq_left_iff.mpr (fun h => absurd hfv h)]
        · have htfv : ¬ t * f ∣ N - m * q := fun h => hfv (dvd_trans (dvd_mul_left f t) h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h htfv),
            ite_eq_left_iff.mpr (fun h => absurd htv h),
            ite_eq_right_iff.mpr (fun h => absurd h hfv), mul_zero]
        · have htfv : ¬ t * f ∣ N - m * q := fun h => htv (dvd_trans (dvd_mul_right t f) h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h htfv),
            ite_eq_right_iff.mpr (fun h => absurd h htv), mul_zero]
        · have htfv : ¬ t * f ∣ N - m * q := fun h => htv (dvd_trans (dvd_mul_right t f) h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h htfv),
            ite_eq_right_iff.mpr (fun h => absurd h htv), mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      by_cases htv : t ∣ N - m * q
      · simp only [htv, ite_true]
        rw [Finset.sum_mul, hFle, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro f _
        by_cases h1 : f.primeFactors.card ≤ R0 <;> by_cases h2 : f ∣ N - m * q <;> simp [h1, h2]
      · simp [htv]
    have hswap2 : (∑ f ∈ Feq, ∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0) =
        ∑ q ∈ Q, if t ∣ N - m * q then
          (∑ f ∈ Feq, if f ∣ N - m * q then (1 : ℝ) else 0) * W q else 0 := by
      have h1 : ∀ f ∈ Feq, (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0) =
          ∑ q ∈ Q, if t ∣ N - m * q then (if f ∣ N - m * q then W q else 0) else 0 := by
        intro f hf
        have hcop_tf := (hf_cop f (Finset.mem_filter.mp hf).1).2
        apply Finset.sum_congr rfl; intro q _
        by_cases htv : t ∣ N - m * q <;> by_cases hfv : f ∣ N - m * q
        · have htfv : t * f ∣ N - m * q := hcop_tf.mul_dvd_of_dvd_of_dvd htv hfv
          rw [ite_eq_left_iff.mpr (fun h => absurd htfv h),
            ite_eq_left_iff.mpr (fun h => absurd htv h),
            ite_eq_left_iff.mpr (fun h => absurd hfv h)]
        · have htfv : ¬ t * f ∣ N - m * q := fun h => hfv (dvd_trans (dvd_mul_left f t) h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h htfv),
            ite_eq_left_iff.mpr (fun h => absurd htv h),
            ite_eq_right_iff.mpr (fun h => absurd h hfv)]
        · have htfv : ¬ t * f ∣ N - m * q := fun h => htv (dvd_trans (dvd_mul_right t f) h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h htfv),
            ite_eq_right_iff.mpr (fun h => absurd h htv)]
        · have htfv : ¬ t * f ∣ N - m * q := fun h => htv (dvd_trans (dvd_mul_right t f) h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h htfv),
            ite_eq_right_iff.mpr (fun h => absurd h htv)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      by_cases htv : t ∣ N - m * q
      · simp only [htv, ite_true, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro f _; split_ifs <;> ring
      · simp [htv]
    rw [hswap1, hswap2, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q hq => ?_)
    have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have hWq0 : 0 ≤ W q := (hW q hq'.1 hq'.2).1
    have hv0 : N - m * q ≠ 0 := by have := (hmq q hq'.1 hq'.2).1; omega
    by_cases htv : t ∣ N - m * q
    · simp only [htv, ite_true]
      rw [← sub_mul, abs_mul, abs_of_nonneg hWq0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (Brun.brun_Rz (by linarith) hv0 R0) hWq0
    · simp [htv]
  -- Step 2: Bound `∑ f ∈ Feq, S(t*f)` using `hS_ap`
  have hFeq_sub : Feq ⊆ Fall := fun f hf => by
    rw [hFeq, Finset.mem_filter] at hf
    rw [hFall, Finset.mem_filter]; exact ⟨hf.1, le_of_eq hf.2⟩
  have hFle_sub : Fle ⊆ Fall := fun f hf => by
    rw [hFle, Finset.mem_filter] at hf
    rw [hFall, Finset.mem_filter]; exact ⟨hf.1, Nat.le_succ_of_le hf.2⟩
  have hFeq_le : (∑ f ∈ Feq, ∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0) ≤
      (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
      (Feq.card : ℝ) * E_grh := by
    have hpt : ∀ f ∈ Feq, (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0) ≤
        (1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum + E_grh := by
      intro f hf
      have hap := (abs_le.mp (hS_ap f (hFeq_sub hf))).2
      have htf_cop := (hf_cop f (Finset.mem_filter.mp hf).1).2
      have hmain_le : (if Nat.Coprime (t * f) (m * N) then (1 / (Nat.totient (t * f) : ℝ)) else 0) * Wsum ≤
          (1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum := by
        split_ifs
        · rw [Nat.totient_mul htf_cop, Nat.cast_mul]; apply le_of_eq; ring
        · rw [zero_mul]; positivity
      linarith
    calc _ ≤ ∑ f ∈ Feq, ((1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum + E_grh) :=
          Finset.sum_le_sum hpt
      _ = (∑ f ∈ Feq, (1 / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient f : ℝ)) * Wsum) +
          (Feq.card : ℝ) * E_grh := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
          (Feq.card : ℝ) * E_grh := by
          congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- Step 3: Approximate `∑ f ∈ Fle, μ(f) * S(t*f)` by the truncated density times `Wsum`
  set D_trunc : ℝ := ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => Nat.Coprime f (m * N) ∧ f.primeFactors.card ≤ R0),
      (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ)
  have hFle_diff : |(∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
        (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0)) -
      (if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum| ≤
      (Fle.card : ℝ) * E_grh := by
    have hD_eq : (if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum =
        ∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) *
          ((if Nat.Coprime (t * f) (m * N) then (1 / (Nat.totient (t * f) : ℝ)) else 0) * Wsum) := by
      have h1 : D_trunc = ∑ f ∈ Fle,
          if Nat.Coprime f (m * N) then (ArithmeticFunction.moebius f : ℝ) / (Nat.totient f : ℝ) else 0 := by
        dsimp only [D_trunc]
        rw [hFle, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro f _
        by_cases h1 : f.primeFactors.card ≤ R0 <;> by_cases h2 : Nat.Coprime f (m * N) <;> simp [h1, h2]
      rw [h1]
      generalize Wsum = W0
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro f hf
      have htf_cop := (hf_cop f (Finset.mem_filter.mp hf).1).2
      have hcop_iff : Nat.Coprime (t * f) (m * N) ↔ Nat.Coprime t (m * N) ∧ Nat.Coprime f (m * N) :=
        Nat.coprime_mul_iff_left
      by_cases htM : Nat.Coprime t (m * N) <;> by_cases hfM : Nat.Coprime f (m * N)
      · have htfM : Nat.Coprime (t * f) (m * N) := hcop_iff.mpr ⟨htM, hfM⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd htM h),
          ite_eq_left_iff.mpr (fun h => absurd hfM h),
          ite_eq_left_iff.mpr (fun h => absurd htfM h),
          Nat.totient_mul htf_cop, Nat.cast_mul]
        ring
      · have htfM : ¬ Nat.Coprime (t * f) (m * N) := fun h => hfM (hcop_iff.mp h).2
        rw [ite_eq_right_iff.mpr (fun h => absurd h hfM),
          ite_eq_right_iff.mpr (fun h => absurd h htfM)]; ring
      · have htfM : ¬ Nat.Coprime (t * f) (m * N) := fun h => htM (hcop_iff.mp h).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h htM),
          ite_eq_right_iff.mpr (fun h => absurd h htfM)]; ring
      · have htfM : ¬ Nat.Coprime (t * f) (m * N) := fun h => htM (hcop_iff.mp h).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h htM),
          ite_eq_right_iff.mpr (fun h => absurd h htfM)]; ring
    rw [hD_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc _ ≤ ∑ _f ∈ Fle, E_grh := Finset.sum_le_sum fun f hf => by
            rw [← mul_sub, abs_mul]
            exact le_trans (mul_le_mul (TIM.abs_moebius_le_one f) (hS_ap f (hFle_sub hf))
              (abs_nonneg _) zero_le_one) (by rw [one_mul])
      _ = (Fle.card : ℝ) * E_grh := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 4: Replace `D_trunc` by `∏ (1 - 1/(p-1))` via `Brun.brun_density`
  set Vprod := ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ m * N),
      (1 - 1 / ((p : ℝ) - 1))
  have hDens_diff :
      |(if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum -
        (if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) * Vprod * Wsum| ≤
      (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum := by
    have hbd := Brun.brun_density z R0 (m * N)
    by_cases htM : Nat.Coprime t (m * N)
    · rw [ite_eq_left_iff.mpr (fun h => absurd htM h)]
      have heq : (1 / (Nat.totient t : ℝ)) * D_trunc * Wsum -
          (1 / (Nat.totient t : ℝ)) * Vprod * Wsum =
          (1 / (Nat.totient t : ℝ)) * (D_trunc - Vprod) * Wsum := by ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Nat.totient t : ℝ)),
        abs_of_nonneg hWsum0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by positivity)) hWsum0
    · simp only [htM, ite_false, zero_mul, sub_zero, abs_zero]
      apply mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) hWsum0
  -- Combine Steps 1, 2, 3, 4 and use `Fle.card + Feq.card = Fall.card`
  have hcards : (Fle.card : ℝ) + (Feq.card : ℝ) = (Fall.card : ℝ) := by
    have hdisj : Disjoint Fle Feq := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      omega
    have hunion : Fle ∪ Feq = Fall := by
      ext f
      simp only [hFle, hFeq, hFall, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with h | h
        · right; exact ⟨h1, h⟩
        · left; exact ⟨h1, by omega⟩
    have hc : Fle.card + Feq.card = Fall.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hc
  have htri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d => by
    calc |a - d| = |(a - b) + ((b - c) + (c - d))| := by ring_nf
      _ ≤ |a - b| + |(b - c) + (c - d)| := abs_add_le _ _
      _ ≤ |a - b| + (|b - c| + |c - d|) := add_le_add le_rfl (abs_add_le _ _)
      _ = |a - b| + |b - c| + |c - d| := by ring
  have hstep := htri
    (∑ q ∈ Q, if t ∣ N - m * q then Rr z (N - m * q) * W q else 0)
    (∑ f ∈ Fle, (ArithmeticFunction.moebius f : ℝ) * (∑ q ∈ Q, if t * f ∣ N - m * q then W q else 0))
    ((if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) * D_trunc * Wsum)
    ((if Nat.Coprime t (m * N) then (1 / (Nat.totient t : ℝ)) else 0) * Vprod * Wsum)
  have hcomb : ((1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
      (Feq.card : ℝ) * E_grh) + (Fle.card : ℝ) * E_grh +
      (1 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum =
      (2 / (Nat.totient t : ℝ)) * (∑ f ∈ Feq, (1 : ℝ) / (Nat.totient f : ℝ)) * Wsum +
      ((Fle.card : ℝ) + (Feq.card : ℝ)) * E_grh := by ring
  rw [← hcards, ← hcomb]
  linarith [hstep, hbrun_sum, hFeq_le, hFle_diff, hDens_diff]

/-! ## Algebraic decomposition of `Ssum` -/

set_option maxHeartbeats 600000 in
lemma Ssum_decomp (ζ lam η : ℝ) (N m : ℕ)
    (hQ : ∀ q ∈ Qset lam η N m, 1 ≤ N - m * q) :
    Ssum ζ lam η N m =
      (∑ d ∈ Finset.Icc 1 (Ucut lam N), nuz ζ N d *
        ∑ q ∈ Qset lam η N m, if d ∣ N - m * q then
          Rr (zcut ζ N) (N - m * q) * Real.log ((N - m * q : ℕ) : ℝ) else 0) -
      (∑ d ∈ Finset.Icc 1 (Ucut lam N), (nuz ζ N d * Real.log (d : ℝ)) *
        ∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr (zcut ζ N) (N - m * q) else 0) -
      (∑ d ∈ Finset.Icc 1 (Ucut lam N), ∑ l ∈ Finset.Icc 1 (Ucut lam N),
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) *
        ∑ q ∈ Qset lam η N m, if d * l ∣ N - m * q then Rr (zcut ζ N) (N - m * q) else 0) := by
  set z := zcut ζ N
  set U := Ucut lam N
  set Q := Qset lam η N m
  unfold Ssum wV
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · -- First sum: split `log((v/d : ℕ)) = log v - log d`
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hv1 : 1 ≤ N - m * q := hQ q hq
    by_cases hdv : d ∣ N - m * q
    · simp only [hdv, ite_true]
      have hlog : Real.log (((N - m * q) / d : ℕ) : ℝ) =
          Real.log ((N - m * q : ℕ) : ℝ) - Real.log (d : ℝ) := by
        have hq0 : (N - m * q) / d ≠ 0 := by
          intro h0
          rcases Nat.div_eq_zero_iff.mp h0 with h | h
          · omega
          · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
        have hmul : ((((N - m * q) / d : ℕ) : ℝ)) * (d : ℝ) = ((N - m * q : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdv
        have hlogm := Real.log_mul (by exact_mod_cast hq0 : (((N - m * q) / d : ℕ) : ℝ) ≠ 0)
          (by exact_mod_cast (show d ≠ 0 by omega) : (d : ℝ) ≠ 0)
        rw [hmul] at hlogm; linarith
      have hR_eq : Rr z (N - m * q) = Rr z d * Rr z (N - m * q) := by
        by_cases hr : ∀ p ∈ (N - m * q).primeFactors, z < (p : ℝ)
        · have hrd : ∀ p ∈ d.primeFactors, z < (p : ℝ) := fun p hp =>
            hr p (Nat.primeFactors_mono hdv (by omega) hp)
          unfold Rr
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
            ite_eq_left_iff.mpr (fun h => absurd hrd h), mul_one]
        · unfold Rr
          rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      rw [hlog, TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
      calc Rr z (N - m * q) * ((ArithmeticFunction.moebius d : ℝ) *
              (Real.log ((N - m * q : ℕ) : ℝ) - Real.log (d : ℝ)))
          = (Rr z d * Rr z (N - m * q)) * ((ArithmeticFunction.moebius d : ℝ) *
              (Real.log ((N - m * q : ℕ) : ℝ) - Real.log (d : ℝ))) := by rw [← hR_eq]
        _ = Rr z d * (ArithmeticFunction.moebius d : ℝ) *
              (Rr z (N - m * q) * Real.log ((N - m * q : ℕ) : ℝ)) -
            Rr z d * (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              Rr z (N - m * q) := by ring
    · simp [hdv]
  · -- Second sum: swap `q` inside `d, l`
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l hl
    apply Finset.sum_congr rfl; intro q hq
    have hv1 : 1 ≤ N - m * q := hQ q hq
    by_cases hdv : d * l ∣ N - m * q
    · simp only [hdv, ite_true]
      have hR_eq : Rr z (N - m * q) = Rr z (d * l) * Rr z (N - m * q) := by
        by_cases hr : ∀ p ∈ (N - m * q).primeFactors, z < (p : ℝ)
        · have hrdl : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ) := fun p hp =>
            hr p (Nat.primeFactors_mono hdv (by omega) hp)
          unfold Rr
          rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
            ite_eq_left_iff.mpr (fun h => absurd hrdl h), mul_one]
        · unfold Rr
          rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      calc Rr z (N - m * q) * ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l)
          = (Rr z (d * l) * Rr z (N - m * q)) *
              ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l) := by rw [← hR_eq]
        _ = (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr z (d * l) * Rr z (N - m * q) := by ring
    · simp [hdv]

/-- Exact equality between the sum of the three main terms and `∑ q ∈ Qset, Vz * Dm(log(N-mq))`. -/
lemma main_term_eq_sum_Dm (ζ lam η : ℝ) (N m : ℕ) :
    (∑ d ∈ Finset.Icc 1 (Ucut lam N), nuz ζ N d *
        ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
          ∑ q ∈ Qset lam η N m, Real.log ((N - m * q : ℕ) : ℝ))) -
    (∑ d ∈ Finset.Icc 1 (Ucut lam N), (nuz ζ N d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
          ∑ _q ∈ Qset lam η N m, (1 : ℝ))) -
    (∑ d ∈ Finset.Icc 1 (Ucut lam N), ∑ l ∈ Finset.Icc 1 (Ucut lam N),
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) *
        ((if Nat.Coprime (d * l) (m * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz ζ N m *
          ∑ _q ∈ Qset lam η N m, (1 : ℝ))) =
    ∑ q ∈ Qset lam η N m, Vz ζ N m * Dm ζ lam N m (Real.log ((N - m * q : ℕ) : ℝ)) := by
  set U := Ucut lam N
  set Q := Qset lam η N m
  unfold Dm feT
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have h1 : ∀ d ∈ Finset.Icc 1 U,
        nuz ζ N d * ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
          ∑ q ∈ Q, Real.log ((N - m * q : ℕ) : ℝ)) -
        (nuz ζ N d * Real.log (d : ℝ)) *
          ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
            ∑ _q ∈ Q, (1 : ℝ)) =
        ∑ q ∈ Q, Vz ζ N m * ((if Nat.Coprime d (m * N) then nuz ζ N d / (Nat.totient d : ℝ) else 0) *
          (Real.log ((N - m * q : ℕ) : ℝ) - Real.log (d : ℝ))) := by
      intro d _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    ring
  · have h2 : ∀ d ∈ Finset.Icc 1 U, ∀ l ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
          Rr (zcut ζ N) (d * l)) *
        ((if Nat.Coprime (d * l) (m * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz ζ N m *
          ∑ _q ∈ Q, (1 : ℝ)) =
        ∑ _q ∈ Q, Vz ζ N m *
          (if Nat.Coprime (d * l) (m * N) then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr (zcut ζ N) (d * l) / (Nat.totient (d * l) : ℝ) else 0) := by
      intro d _ l _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun l hl => h2 d hd l hl))]
    rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]

end TypeIFinal

open TypeIFinal

/-! ## Proof of `TIPerM` and `Blk118TypeI` -/

set_option maxHeartbeats 800000 in
theorem tiPerM_proof : TIPerM := by
  intro η hη hη2 ζ hζ0 hζ1 lam hlam hlam8 A hA
  obtain ⟨C_grh, hC_grh, hgrh⟩ := grh_primes_ap
  obtain ⟨C_main, hC_main, N_main, hmain⟩ := TIM.tiMain_proof ζ hζ0 hζ1 lam hlam hlam8 A hA
  obtain ⟨C1, hC1, N_bt, hbt⟩ := Brun.brun_tail ζ hζ0 hζ1 (A + 5) (by linarith) (lam / 100) (by positivity)
  obtain ⟨Lz, _, hLz⟩ := TIM.ev_rpow_le_exp_rpow 2 1 ζ one_pos hζ0
  obtain ⟨N_Lz, hN_Lz⟩ := TIM.ev_log_ge_real (max 4 Lz)
  obtain ⟨N_pow, hN_pow⟩ := ev_logpow' 3 (lam / 25) (by positivity)
  obtain ⟨N_c, hN_c⟩ := ev_logpow' 0 (lam / 25) (by positivity) -- unused placeholder? Let's get `N^s ≥ const`!
  -- Actually we want `100 * C_grh * L^3 ≤ N^(lam/25)` -> get `L^4 ≤ N^(lam/25)` and `L ≥ 100 * C_grh`!
  obtain ⟨N_pow4, hN_pow4⟩ := ev_logpow' 4 (lam / 25) (by positivity)
  obtain ⟨N_grhC, hN_grhC⟩ := TIM.ev_log_ge_real (100 * C_grh)
  set N_eta : ℕ := Nat.ceil (1 / η) + 2
  set NA : ℕ := max (max N_main N_bt) (max N_Lz N_pow4)
  set NB : ℕ := max (max N_grhC N_eta) 16
  refine ⟨C_main + 40, by positivity, max NA NB, ?_⟩
  intro N hN m hm hcop hmN_lt
  have hNA : NA ≤ N := le_trans (le_max_left _ _) hN
  have hNB : NB ≤ N := le_trans (le_max_right _ _) hN
  have hN_main' : N_main ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNA
  have hN_bt' : N_bt ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNA
  have hN_Lz' : N_Lz ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNA
  have hN_pow4' : N_pow4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNA
  have hN_grhC' : N_grhC ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNB
  have hN_eta' : N_eta ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNB
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hNB
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set z : ℝ := zcut ζ N with hzdef
  set U : ℕ := Ucut lam N with hUdef
  set R0 : ℕ := Brun.R0of C1 N with hR0def
  have hLbig := hN_Lz N hN_Lz'
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL_Lz : Lz ≤ L := le_trans (le_max_right _ _) hLbig
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h100C : 100 * C_grh ≤ L := hN_grhC N hN_grhC'
  have hz_ge : L ^ (2 : ℝ) ≤ z := by have := hLz L hL_Lz; rwa [one_mul] at this
  have h4L_le_z : 4 * L ≤ z := by
    have hsq : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hsq] at hz_ge; nlinarith
  have hz1 : 1 ≤ z := by linarith
  -- `m ≤ N`
  have hmN_le : m ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ lam := Real.one_le_rpow (Nat.one_le_cast.mpr hN1) hlam.le
    have h2 : (m : ℝ) ≤ (m : ℝ) * (N : ℝ) ^ lam := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
    exact_mod_cast (lt_of_le_of_lt h2 hmN_lt).le
  -- `Qset` interval representation
  obtain ⟨Y1, Y2, hY1, hY2N, hQ_eq, hQ_prop⟩ := Qset_interval lam η hη (by linarith) hlam N m hN1
  by_cases hY12 : Y2 ≤ Y1
  · have hQ_emp : Qset lam η N m = ∅ := by
      rw [hQ_eq, Finset.Ioc_eq_empty (by omega), Finset.filter_empty]
    have hS0 : Ssum ζ lam η N m = 0 := by unfold Ssum; rw [hQ_emp, Finset.sum_empty]
    have hp0 : piLam lam η N m = 0 := by rw [← card_Qset, hQ_emp, Finset.card_empty]
    rw [hS0, hp0, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity
  push Not at hY12
  -- Bounds on `Y2`, `√Y2`, `U`, `ηN`
  have hηN1 : (1 : ℝ) ≤ η * (N : ℝ) := by
    have h1 : 1 / η ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (1 / η) ≤ N by omega))
    rw [div_le_iff₀ hη] at h1; linarith
  have hY2_le : (Y2 : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    have hmY2 : m * Y2 < N := (hQ_prop Y2 hY12 le_rfl).1
    have h1 : (m : ℝ) * (Y2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmY2.le
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsqrtY2 : Real.sqrt (Y2 : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_div hNpos.le]
    exact Real.sqrt_le_sqrt hY2_le
  have hQcard : ((Qset lam η N m).card : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    have h1 : (Qset lam η N m).card ≤ Y2 := by
      rw [hQ_eq]
      calc ((Finset.Ioc Y1 Y2).filter Nat.Prime).card ≤ (Finset.Ioc Y1 Y2).card := Finset.card_filter_le _ _
        _ = Y2 - Y1 := Nat.card_Ioc Y1 Y2
        _ ≤ Y2 := Nat.sub_le Y2 Y1
    exact le_trans (by exact_mod_cast h1) hY2_le
  have hU_le_rpow : (U : ℝ) ≤ (N : ℝ) ^ (lam / 10) := Nat.floor_le (by positivity)
  have hU_le_N : U ≤ N := by
    have h1 : (N : ℝ) ^ (lam / 10) ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hU2_le_N : U * U ≤ N := by
    have h1 : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ (lam / 10) * (N : ℝ) ^ (lam / 10) :=
            mul_le_mul hU_le_rpow hU_le_rpow (by positivity) (by positivity)
        _ = (N : ℝ) ^ (lam / 5) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  -- Brun tail data
  obtain ⟨hbt_sum, hbt_card, hbt_f⟩ := hbt N hN_bt'
  -- Helper: `2 * (t * f) * (Y2 + 2) ≤ N ^ 3`, so `log(...) ≤ 3 * L`
  have hlog3L : ∀ t : ℕ, (t : ℝ) ≤ (N : ℝ) ^ (lam / 5) →
      ∀ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1),
      Real.log (2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)) ≤ 3 * L := by
    intro t ht f hf
    have hfle : (f : ℝ) ≤ (N : ℝ) ^ (lam / 100) := hbt_f f hf
    have htf : ((t * f : ℕ) : ℝ) ≤ (N : ℝ) ^ (21 * lam / 100) := by
      push_cast
      calc (t : ℝ) * (f : ℝ) ≤ (N : ℝ) ^ (lam / 5) * (N : ℝ) ^ (lam / 100) :=
            mul_le_mul ht hfle (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (21 * lam / 100) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have htf_le_N : ((t * f : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((t * f : ℕ) : ℝ) ≤ (N : ℝ) ^ (21 * lam / 100) := htf
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    have hY2_2 : (Y2 : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have : (Y2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hY2N
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have hprod_le : 2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2) ≤ (N : ℝ) ^ 3 := by
      have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
      calc 2 * ((t * f : ℕ) : ℝ) * ((Y2 : ℝ) + 2)
          ≤ 2 * (N : ℝ) * (2 * (N : ℝ)) := by
            apply mul_le_mul _ hY2_2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left htf_le_N (by norm_num)
        _ = 4 * (N : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4N (by positivity)
        _ = (N : ℝ) ^ 3 := by ring
    by_cases htf0 : t * f = 0
    · rw [htf0]; simp; positivity
    · have h1 := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_pow] at h1; simpa using h1
  -- Helper: `t * N^(lam/100) < q` for `t ≤ N^(lam/5)` and `q ∈ (Y1, Y2]`
  have htf_lt_q : ∀ t : ℕ, (t : ℝ) ≤ (N : ℝ) ^ (lam / 5) →
      ∀ q, Y1 < q → q ≤ Y2 → m * q < N ∧ (t : ℝ) * (N : ℝ) ^ (lam / 100) < (q : ℝ) := by
    intro t ht q h1 h2
    refine ⟨(hQ_prop q h1 h2).1, ?_⟩
    have hmul : (t : ℝ) * (N : ℝ) ^ (lam / 100) ≤ (N : ℝ) ^ (21 * lam / 100) := by
      calc (t : ℝ) * (N : ℝ) ^ (lam / 100) ≤ (N : ℝ) ^ (lam / 5) * (N : ℝ) ^ (lam / 100) :=
            mul_le_mul_of_nonneg_right ht (by positivity)
        _ = (N : ℝ) ^ (21 * lam / 100) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have hle : (N : ℝ) ^ (21 * lam / 100) ≤ (N : ℝ) ^ lam :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith)
    linarith [(hQ_prop q h1 h2).2.2]
  -- Helper: `1 / φ(t) ≤ 2 / t` for `z`-rough `1 ≤ t ≤ N`
  have hinv_phi : ∀ t : ℕ, 1 ≤ t → t ≤ N → (∀ p ∈ t.primeFactors, z < (p : ℝ)) →
      (1 : ℝ) / (Nat.totient t : ℝ) ≤ 2 / (t : ℝ) := by
    intro t ht1 htN hr
    have hω : (t.primeFactors.card : ℝ) ≤ z / 2 := by
      have h1 := card_primeFactors_le_log t (by omega)
      have h2 : Real.log (t : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast htN)
      linarith
    have h2φ := le_two_mul_totient z (by linarith) t (by omega) hr hω
    have hφpos : (0 : ℝ) < Nat.totient t := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
    rw [div_le_div_iff₀ hφpos (by positivity)]; linarith
  -- Harmonic sum bound `∑_{d ∈ Icc 1 U} 1/d ≤ 2 * L`
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hU_le_N)
    linarith
  -- Weight `W_log q := Real.log ((N - m * q : ℕ) : ℝ)` is `∈ [0, L]` and antitone on `(Y1, Y2]`
  set Wlog : ℕ → ℝ := fun q => Real.log ((N - m * q : ℕ) : ℝ)
  have hWlog_b : ∀ q, Y1 < q → q ≤ Y2 → 0 ≤ Wlog q ∧ Wlog q ≤ L := by
    intro q h1 h2
    have hv1 : (1 : ℝ) ≤ ((N - m * q : ℕ) : ℝ) := le_trans hηN1 (hQ_prop q h1 h2).2.1
    have hvN : ((N - m * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (m * q)
    exact ⟨Real.log_nonneg hv1, Real.log_le_log (by linarith) hvN⟩
  have hWlog_m : ∀ q, Y1 < q → q < Y2 → Wlog (q + 1) ≤ Wlog q := by
    intro q h1 h2
    have hv1 : (1 : ℝ) ≤ ((N - m * (q + 1) : ℕ) : ℝ) :=
      le_trans hηN1 (hQ_prop (q + 1) (by omega) (by omega)).2.1
    exact Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_left m (by omega)) N)
  -- `Wsum` upper bounds
  have hWlog_sum : (∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, Wlog q) ≤ L * ((N : ℝ) / (m : ℝ)) := by
    calc _ ≤ ∑ _q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, L := Finset.sum_le_sum fun q hq => by
            have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
            exact (hWlog_b q hq'.1 hq'.2).2
      _ = (((Finset.Ioc Y1 Y2).filter Nat.Prime).card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Qset lam η N m).card : ℝ) * L := by rw [hQ_eq]
      _ ≤ ((N : ℝ) / (m : ℝ)) * L := mul_le_mul_of_nonneg_right hQcard hL0.le
      _ = L * ((N : ℝ) / (m : ℝ)) := by ring
  have hW1_sum : (∑ _q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, (1 : ℝ)) ≤ (N : ℝ) / (m : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hQ_eq]; exact hQcard
  -- GRH single-term bound `E_base = N^(lam/100) * C_grh * √(N/m) * (3*L)^2`
  set E1 : ℝ := (N : ℝ) ^ (lam / 100) * (C_grh * L * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2)
  set E0 : ℝ := (N : ℝ) ^ (lam / 100) * (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2)
  have hE1_eq : E1 = 9 * C_grh * L ^ 3 * (N : ℝ) ^ (lam / 100) * Real.sqrt (Y2 : ℝ) := by ring
  have hE0_eq : E0 = 9 * C_grh * L ^ 2 * (N : ℝ) ^ (lam / 100) * Real.sqrt (Y2 : ℝ) := by ring
  -- Helper: `U ≤ N^(lam/5)`
  have hU_le_5 : (U : ℝ) ≤ (N : ℝ) ^ (lam / 5) :=
    le_trans hU_le_rpow (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith))
  -- Helper: `t ≤ N^(lam/5)` for `d, l ∈ Icc 1 U`
  have hdl_le_5 : ∀ d l : ℕ, d ≤ U → l ≤ U → ((d * l : ℕ) : ℝ) ≤ (N : ℝ) ^ (lam / 5) := by
    intro d l hd hl
    push_cast
    calc (d : ℝ) * (l : ℝ) ≤ (U : ℝ) * (U : ℝ) :=
          mul_le_mul (by exact_mod_cast hd) (by exact_mod_cast hl) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (N : ℝ) ^ (lam / 10) * (N : ℝ) ^ (lam / 10) :=
          mul_le_mul hU_le_rpow hU_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (lam / 5) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  -- Bound Error 1a (log v sum)
  have hErr1a :
      |(∑ d ∈ Finset.Icc 1 U, nuz ζ N d *
          ∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr z (N - m * q) * Wlog q else 0) -
       (∑ d ∈ Finset.Icc 1 U, nuz ζ N d *
          ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
            ∑ q ∈ Qset lam η N m, Wlog q))| ≤
      8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * E1 := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |nuz ζ N d * (∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr z (N - m * q) * Wlog q else 0) -
          nuz ζ N d * ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
            ∑ q ∈ Qset lam η N m, Wlog q)| ≤
        (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + E1 := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      by_cases hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)
      · have hnuz_le : |nuz ζ N d| ≤ 1 := by
          rw [TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
          have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h => absurd hr h)
          rw [← hzdef, hRr, one_mul]; exact TIM.abs_moebius_le_one d
        have hd5 : (d : ℝ) ≤ (N : ℝ) ^ (lam / 5) := le_trans (by exact_mod_cast hdU) hU_le_5
        have h1 := one_mod_brun_grh C_grh hC_grh hgrh N m Y1 Y2 d R0 z ((N : ℝ) ^ (lam / 100))
          (3 * L) hz1 hd1 hcop hY1 (by positivity) hr hbt_f (htf_lt_q d hd5) (hlog3L d hd5)
          Wlog L hL0.le hWlog_b hWlog_m
        rw [← hQ_eq] at h1
        rw [← mul_sub, abs_mul]
        have h2 : |nuz ζ N d| * |(∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr z (N - m * q) * Wlog q else 0) -
            (if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
              ∑ q ∈ Qset lam η N m, Wlog q| ≤
            (2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ q ∈ Qset lam η N m, Wlog q) +
              (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
                (C_grh * L * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) := by
          exact le_trans (mul_le_mul hnuz_le h1 (abs_nonneg _) zero_le_one) (by rw [one_mul])
        have h3 : (2 / (Nat.totient d : ℝ)) ≤ 4 / (d : ℝ) := by
          have h := hinv_phi d hd1 (le_trans hdU hU_le_N) hr
          calc 2 / (Nat.totient d : ℝ) = 2 * (1 / (Nat.totient d : ℝ)) := by ring
            _ ≤ 2 * (2 / (d : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
            _ = 4 / (d : ℝ) := by ring
        have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
            (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have hW_nn : 0 ≤ ∑ q ∈ Qset lam η N m, Wlog q := by
          rw [hQ_eq]; apply Finset.sum_nonneg; intro q hq
          have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          exact (hWlog_b q hq'.1 hq'.2).1
        have hW_le : (∑ q ∈ Qset lam η N m, Wlog q) ≤ L * ((N : ℝ) / (m : ℝ)) := by
          rw [hQ_eq]; exact hWlog_sum
        have ha : (2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ q ∈ Qset lam η N m, Wlog q) ≤
            (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) := by
          apply mul_le_mul _ hW_le hW_nn (by positivity)
          exact mul_le_mul h3 hbt_sum hsum_nn (by positivity)
        have hb : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
              (C_grh * L * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤ E1 :=
          mul_le_mul_of_nonneg_right hbt_card (by positivity)
        linarith
      · have hnuz0 : nuz ζ N d = 0 := by
          rw [TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
          have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h => absurd h hr)
          rw [← hzdef, hRr0, zero_mul]
        rw [hnuz0, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, ((4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + E1) :=
          Finset.sum_le_sum hpt
      _ = (4 * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) +
          (U : ℝ) * E1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (4 * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (2 * L) + (U : ℝ) * E1 := by
          exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
      _ ≤ 8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * E1 := by
          refine add_le_add ?_ le_rfl
          have hLpow : L ^ (-(A + 5)) * L ^ (2 : ℝ) ≤ L ^ (-A) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL2 : L * L = L ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (4 * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (2 * L)
              = 8 * ((N : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * (L * L)) := by ring
            _ = 8 * ((N : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * L ^ (2 : ℝ)) := by rw [hL2]
            _ ≤ 8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow (by positivity)
  -- Bound Error 1b (log d sum)
  have hErr1b :
      |(∑ d ∈ Finset.Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
          ∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr z (N - m * q) else 0) -
       (∑ d ∈ Finset.Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
          ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
            ∑ _q ∈ Qset lam η N m, (1 : ℝ)))| ≤
      8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * (L * E0) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(nuz ζ N d * Real.log (d : ℝ)) * (∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr z (N - m * q) else 0) -
          (nuz ζ N d * Real.log (d : ℝ)) * ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
            ∑ _q ∈ Qset lam η N m, (1 : ℝ))| ≤
        (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + L * E0 := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      by_cases hr : ∀ p ∈ d.primeFactors, z < (p : ℝ)
      · have hnuz_le : |nuz ζ N d| ≤ 1 := by
          rw [TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
          have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h => absurd hr h)
          rw [← hzdef, hRr, one_mul]; exact TIM.abs_moebius_le_one d
        have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
        have hlogdL : Real.log (d : ℝ) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast le_trans hdU hU_le_N)
        have hcoef_le : |nuz ζ N d * Real.log (d : ℝ)| ≤ L := by
          rw [abs_mul, abs_of_nonneg hlogd0]
          exact le_trans (mul_le_mul hnuz_le hlogdL hlogd0 zero_le_one) (by rw [one_mul])
        have hd5 : (d : ℝ) ≤ (N : ℝ) ^ (lam / 5) := le_trans (by exact_mod_cast hdU) hU_le_5
        have h1 := one_mod_brun_grh C_grh hC_grh hgrh N m Y1 Y2 d R0 z ((N : ℝ) ^ (lam / 100))
          (3 * L) hz1 hd1 hcop hY1 (by positivity) hr hbt_f (htf_lt_q d hd5) (hlog3L d hd5)
          (fun _ => 1) 1 zero_le_one (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ => le_rfl)
        simp only [mul_one] at h1
        rw [← hQ_eq] at h1
        rw [← mul_sub, abs_mul]
        have h2 : |nuz ζ N d * Real.log (d : ℝ)| *
            |(∑ q ∈ Qset lam η N m, if d ∣ N - m * q then Rr z (N - m * q) else 0) -
              (if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
                ∑ _q ∈ Qset lam η N m, (1 : ℝ)| ≤
            L * ((2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η N m, (1 : ℝ)) +
              (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
                (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2)) :=
          mul_le_mul hcoef_le h1 (abs_nonneg _) hL0.le
        have h3 : (2 / (Nat.totient d : ℝ)) ≤ 4 / (d : ℝ) := by
          have h := hinv_phi d hd1 (le_trans hdU hU_le_N) hr
          calc 2 / (Nat.totient d : ℝ) = 2 * (1 / (Nat.totient d : ℝ)) := by ring
            _ ≤ 2 * (2 / (d : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
            _ = 4 / (d : ℝ) := by ring
        have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
            (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have hW_nn : 0 ≤ ∑ _q ∈ Qset lam η N m, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
        have hW_le : (∑ _q ∈ Qset lam η N m, (1 : ℝ)) ≤ (N : ℝ) / (m : ℝ) := by rw [hQ_eq]; exact hW1_sum
        have ha : (2 / (Nat.totient d : ℝ)) *
              (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η N m, (1 : ℝ)) ≤
            (4 / (d : ℝ)) * L ^ (-(A + 5)) * ((N : ℝ) / (m : ℝ)) := by
          apply mul_le_mul _ hW_le hW_nn (by positivity)
          exact mul_le_mul h3 hbt_sum hsum_nn (by positivity)
        have hb : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
              (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤ E0 :=
          mul_le_mul_of_nonneg_right hbt_card (by positivity)
        have hmulL : L * ((4 / (d : ℝ)) * L ^ (-(A + 5)) * ((N : ℝ) / (m : ℝ)) + E0) =
            (4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + L * E0 := by ring
        calc _ ≤ L * ((4 / (d : ℝ)) * L ^ (-(A + 5)) * ((N : ℝ) / (m : ℝ)) + E0) :=
              le_trans h2 (mul_le_mul_of_nonneg_left (add_le_add ha hb) hL0.le)
          _ = _ := hmulL
      · have hnuz0 : nuz ζ N d = 0 := by
          rw [TIM.nuz_eq_Rr_mul_mu ζ N d hd1]
          have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h => absurd h hr)
          rw [← hzdef, hRr0, zero_mul]
        rw [hnuz0, zero_mul, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, ((4 / (d : ℝ)) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + L * E0) :=
          Finset.sum_le_sum hpt
      _ = (4 * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) +
          (U : ℝ) * (L * E0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (4 * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (2 * L) + (U : ℝ) * (L * E0) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
      _ ≤ 8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * (L * E0) := by
          refine add_le_add ?_ le_rfl
          have hLpow : L ^ (-(A + 5)) * L ^ (2 : ℝ) ≤ L ^ (-A) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL2 : L * L = L ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc (4 * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (2 * L)
              = 8 * ((N : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * (L * L)) := by ring
            _ = 8 * ((N : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * L ^ (2 : ℝ)) := by rw [hL2]
            _ ≤ 8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow (by positivity)
  -- Bound Error 2 (double sum over `d, l`)
  have hErr2 :
      |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
          ∑ q ∈ Qset lam η N m, if d * l ∣ N - m * q then Rr z (N - m * q) else 0) -
       (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
          ((if Nat.Coprime (d * l) (m * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz ζ N m *
            ∑ _q ∈ Qset lam η N m, (1 : ℝ)))| ≤
      16 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + ((U : ℝ) ^ 2) * (L * E0) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt_d : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            ∑ q ∈ Qset lam η N m, if d * l ∣ N - m * q then Rr z (N - m * q) else 0) -
         (∑ l ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            ((if Nat.Coprime (d * l) (m * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz ζ N m *
              ∑ _q ∈ Qset lam η N m, (1 : ℝ)))| ≤
        (8 / (d : ℝ)) * L ^ (-(A + 5)) * (L ^ 2 * ((N : ℝ) / (m : ℝ))) + (U : ℝ) * (L * E0) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hpt_l : ∀ l ∈ Finset.Icc 1 U,
          |((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            (∑ q ∈ Qset lam η N m, if d * l ∣ N - m * q then Rr z (N - m * q) else 0) -
           ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
            ((if Nat.Coprime (d * l) (m * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz ζ N m *
              ∑ _q ∈ Qset lam η N m, (1 : ℝ))| ≤
          (4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + L * E0 := by
        intro l hl
        obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlN : d * l ≤ N := le_trans (Nat.mul_le_mul hdU hlU) hU2_le_N
        by_cases hr : ∀ p ∈ (d * l).primeFactors, z < (p : ℝ)
        · have hRr : Rr z (d * l) = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h => absurd hr h)
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlU hU_le_N))
          have hcoef_le : |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)| ≤ L := by
            rw [hRr, mul_one, abs_mul, abs_of_nonneg hΛ0]
            exact le_trans (mul_le_mul (TIM.abs_moebius_le_one d) hΛL hΛ0 zero_le_one) (by rw [one_mul])
          have hdl5 := hdl_le_5 d l hdU hlU
          have h1 := one_mod_brun_grh C_grh hC_grh hgrh N m Y1 Y2 (d * l) R0 z ((N : ℝ) ^ (lam / 100))
            (3 * L) hz1 hdl1 hcop hY1 (by positivity) hr hbt_f (htf_lt_q (d * l) hdl5) (hlog3L (d * l) hdl5)
            (fun _ => 1) 1 zero_le_one (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ => le_rfl)
          simp only [mul_one] at h1
          rw [← hQ_eq] at h1
          rw [← mul_sub, abs_mul]
          have h2 := mul_le_mul hcoef_le h1 (abs_nonneg _) hL0.le
          have h3 : (2 / (Nat.totient (d * l) : ℝ)) ≤ 4 / ((d : ℝ) * (l : ℝ)) := by
            have h := hinv_phi (d * l) hdl1 hdlN hr
            push_cast at h
            calc 2 / (Nat.totient (d * l) : ℝ) = 2 * (1 / (Nat.totient (d * l) : ℝ)) := by ring
              _ ≤ 2 * (2 / ((d : ℝ) * (l : ℝ))) := mul_le_mul_of_nonneg_left h (by norm_num)
              _ = 4 / ((d : ℝ) * (l : ℝ)) := by ring
          have hsum_nn : 0 ≤ ∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
              (1 : ℝ) / (Nat.totient f : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hW_nn : 0 ≤ ∑ _q ∈ Qset lam η N m, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
          have hW_le : (∑ _q ∈ Qset lam η N m, (1 : ℝ)) ≤ (N : ℝ) / (m : ℝ) := by rw [hQ_eq]; exact hW1_sum
          have ha : (2 / (Nat.totient (d * l) : ℝ)) *
                (∑ f ∈ (Brun.Pz z).divisors.filter (fun f => f.primeFactors.card = R0 + 1),
                  (1 : ℝ) / (Nat.totient f : ℝ)) * (∑ _q ∈ Qset lam η N m, (1 : ℝ)) ≤
              (4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * ((N : ℝ) / (m : ℝ)) := by
            apply mul_le_mul _ hW_le hW_nn (by positivity)
            exact mul_le_mul h3 hbt_sum hsum_nn (by positivity)
          have hb : (((Brun.Pz z).divisors.filter (fun f => f.primeFactors.card ≤ R0 + 1)).card : ℝ) *
                (C_grh * Real.sqrt (Y2 : ℝ) * (3 * L) ^ 2) ≤ E0 :=
            mul_le_mul_of_nonneg_right hbt_card (by positivity)
          have hmulL : L * ((4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * ((N : ℝ) / (m : ℝ)) + E0) =
              (4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + L * E0 := by ring
          calc _ ≤ L * ((4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * ((N : ℝ) / (m : ℝ)) + E0) :=
                le_trans h2 (mul_le_mul_of_nonneg_left (add_le_add ha hb) hL0.le)
            _ = _ := hmulL
        · have hRr0 : Rr z (d * l) = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h => absurd h hr)
          rw [hRr0, mul_zero, zero_mul, zero_mul, sub_zero, abs_zero]; positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 U,
            ((4 / ((d : ℝ) * (l : ℝ))) * L ^ (-(A + 5)) * (L * ((N : ℝ) / (m : ℝ))) + L * E0) :=
            Finset.sum_le_sum hpt_l
        _ = ((4 / (d : ℝ)) * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) *
              (∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ)) + (U : ℝ) * (L * E0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
              Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro l _; ring
        _ ≤ ((4 / (d : ℝ)) * L ^ (-(A + 5)) * L * ((N : ℝ) / (m : ℝ))) * (2 * L) + (U : ℝ) * (L * E0) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
        _ = (8 / (d : ℝ)) * L ^ (-(A + 5)) * (L ^ 2 * ((N : ℝ) / (m : ℝ))) + (U : ℝ) * (L * E0) := by
            ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U,
          ((8 / (d : ℝ)) * L ^ (-(A + 5)) * (L ^ 2 * ((N : ℝ) / (m : ℝ))) + (U : ℝ) * (L * E0)) :=
          Finset.sum_le_sum hpt_d
      _ = (8 * L ^ (-(A + 5)) * L ^ 2 * ((N : ℝ) / (m : ℝ))) *
            (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) + ((U : ℝ) ^ 2) * (L * E0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro d _; ring
          · ring
      _ ≤ (8 * L ^ (-(A + 5)) * L ^ 2 * ((N : ℝ) / (m : ℝ))) * (2 * L) + ((U : ℝ) ^ 2) * (L * E0) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hH_U (by positivity)) le_rfl
      _ ≤ 16 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + ((U : ℝ) ^ 2) * (L * E0) := by
          refine add_le_add ?_ le_rfl
          have hLpow : L ^ (-(A + 5)) * L ^ (3 : ℝ) ≤ L ^ (-A) := by
            rw [← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL3 : L ^ 2 * L = L ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          calc (8 * L ^ (-(A + 5)) * L ^ 2 * ((N : ℝ) / (m : ℝ))) * (2 * L)
              = 16 * ((N : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * (L ^ 2 * L)) := by ring
            _ = 16 * ((N : ℝ) / (m : ℝ)) * (L ^ (-(A + 5)) * L ^ (3 : ℝ)) := by rw [hL3]
            _ ≤ 16 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow (by positivity)
  -- Bound the total GRH error by `(N : ℝ)^(1/2 + lam/4) / √m`
  have hGRH_tot : (U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0) ≤
      (N : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) := by
    have hE1_eq' : E1 = L * E0 := by rw [hE1_eq, hE0_eq]; ring
    have hU1 : (U : ℝ) ≤ (N : ℝ) ^ (lam / 5) := hU_le_5
    have hU2 : (U : ℝ) ^ 2 ≤ (N : ℝ) ^ (lam / 5) := by
      have := hdl_le_5 U U le_rfl le_rfl; push_cast at this; rw [sq]; exact this
    have hsum_U : (U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0) ≤
        3 * (N : ℝ) ^ (lam / 5) * (L * E0) := by
      rw [hE1_eq']
      have hLE0 : 0 ≤ L * E0 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hU1 hLE0
      have h2 := mul_le_mul_of_nonneg_right hU2 hLE0
      linarith
    have h3LE : 3 * (N : ℝ) ^ (lam / 5) * (L * E0) =
        (27 * C_grh * L ^ 3) * ((N : ℝ) ^ (21 * lam / 100) * Real.sqrt (Y2 : ℝ)) := by
      rw [hE0_eq]
      have hpow : (N : ℝ) ^ (lam / 5) * (N : ℝ) ^ (lam / 100) = (N : ℝ) ^ (21 * lam / 100) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc 3 * (N : ℝ) ^ (lam / 5) * (L * (9 * C_grh * L ^ 2 * (N : ℝ) ^ (lam / 100) * Real.sqrt (Y2 : ℝ)))
          = (27 * C_grh * L ^ 3) * (((N : ℝ) ^ (lam / 5) * (N : ℝ) ^ (lam / 100)) * Real.sqrt (Y2 : ℝ)) := by ring
        _ = (27 * C_grh * L ^ 3) * ((N : ℝ) ^ (21 * lam / 100) * Real.sqrt (Y2 : ℝ)) := by rw [hpow]
    have hcoef : 27 * C_grh * L ^ 3 ≤ (N : ℝ) ^ (lam / 25) := by
      have h4 := hN_pow4 N hN_pow4'
      have hL4_eq : L ^ (4 : ℝ) = L * L ^ 3 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← hLdef, hL4_eq] at h4
      have h27 : 27 * C_grh ≤ L := by linarith
      calc 27 * C_grh * L ^ 3 ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right h27 (by positivity)
        _ ≤ (N : ℝ) ^ (lam / 25) := h4
    calc (U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0)
        ≤ (27 * C_grh * L ^ 3) * ((N : ℝ) ^ (21 * lam / 100) * Real.sqrt (Y2 : ℝ)) := by
          rw [← h3LE]; exact hsum_U
      _ ≤ (N : ℝ) ^ (lam / 25) * ((N : ℝ) ^ (21 * lam / 100) * (Real.sqrt (N : ℝ) / Real.sqrt (m : ℝ))) := by
          apply mul_le_mul hcoef _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrtY2 (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : (N : ℝ) ^ (lam / 25) * ((N : ℝ) ^ (21 * lam / 100) * (N : ℝ) ^ ((1 : ℝ) / 2)) =
              (N : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) := by
            rw [← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
          rw [mul_div_assoc', mul_div_assoc', hpow]
  -- Bound the main-term error `|∑ q ∈ Qset, Vz * Dm(log(N - m*q)) - SNe N m * piLam|`
  have hMain_err :
      |(∑ q ∈ Qset lam η N m, Vz ζ N m * Dm ζ lam N m (Real.log ((N - m * q : ℕ) : ℝ))) -
        SNe N m * (piLam lam η N m : ℝ)| ≤
      C_main * ((N : ℝ) / (m : ℝ)) * L ^ (-A) := by
    have hcard_eq : SNe N m * (piLam lam η N m : ℝ) = ∑ _q ∈ Qset lam η N m, SNe N m := by
      rw [Finset.sum_const, nsmul_eq_mul, card_Qset, mul_comm]
    rw [hcard_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ q ∈ Qset lam η N m,
        |Vz ζ N m * Dm ζ lam N m (Real.log ((N - m * q : ℕ) : ℝ)) - SNe N m| ≤
          C_main * L ^ (-A) := by
      intro q hq
      rw [hQ_eq, Finset.mem_filter, Finset.mem_Ioc] at hq
      have hwb := hWlog_b q hq.1.1 hq.1.2
      exact hmain N hN_main' m hm hcop hmN_le (Real.log ((N - m * q : ℕ) : ℝ)) hwb.1 hwb.2
    calc _ ≤ ∑ _q ∈ Qset lam η N m, C_main * L ^ (-A) := Finset.sum_le_sum hpt
      _ = ((Qset lam η N m).card : ℝ) * (C_main * L ^ (-A)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (m : ℝ)) * (C_main * L ^ (-A)) :=
          mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = C_main * ((N : ℝ) / (m : ℝ)) * L ^ (-A) := by ring
  -- Combine everything via `Ssum_decomp` and `main_term_eq_sum_Dm`
  have hQ_pos : ∀ q ∈ Qset lam η N m, 1 ≤ N - m * q := by
    intro q hq
    rw [hQ_eq, Finset.mem_filter, Finset.mem_Ioc] at hq
    have := (hQ_prop q hq.1.1 hq.1.2).1; omega
  have hdecomp := Ssum_decomp ζ lam η N m hQ_pos
  have hmeq := main_term_eq_sum_Dm ζ lam η N m
  rw [← hUdef, ← hzdef] at hdecomp hmeq
  have htri4 : ∀ a1 a2 a3 b1 b2 b3 c : ℝ,
      |(a1 - a2 - a3) - c| ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| + |(b1 - b2 - b3) - c| := by
    intro a1 a2 a3 b1 b2 b3 c
    have heq : (a1 - a2 - a3) - c = (a1 - b1) - (a2 - b2) - (a3 - b3) + ((b1 - b2 - b3) - c) := by ring
    rw [heq]
    calc |(a1 - b1) - (a2 - b2) - (a3 - b3) + ((b1 - b2 - b3) - c)|
        ≤ |(a1 - b1) - (a2 - b2) - (a3 - b3)| + |(b1 - b2 - b3) - c| := abs_add_le _ _
      _ ≤ |(a1 - b1) - (a2 - b2)| + |a3 - b3| + |(b1 - b2 - b3) - c| := by
          linarith [abs_sub ((a1 - b1) - (a2 - b2)) (a3 - b3)]
      _ ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| + |(b1 - b2 - b3) - c| := by
          linarith [abs_sub (a1 - b1) (a2 - b2)]
  rw [hdecomp]
  refine le_trans (htri4 _ _ _
    (∑ d ∈ Finset.Icc 1 U, nuz ζ N d *
        ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
          ∑ q ∈ Qset lam η N m, Wlog q))
    (∑ d ∈ Finset.Icc 1 U, (nuz ζ N d * Real.log (d : ℝ)) *
        ((if Nat.Coprime d (m * N) then (1 / (Nat.totient d : ℝ)) else 0) * Vz ζ N m *
          ∑ _q ∈ Qset lam η N m, (1 : ℝ)))
    (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l)) *
        ((if Nat.Coprime (d * l) (m * N) then (1 / (Nat.totient (d * l) : ℝ)) else 0) * Vz ζ N m *
          ∑ _q ∈ Qset lam η N m, (1 : ℝ)))
    (SNe N m * (piLam lam η N m : ℝ))) ?_
  rw [hmeq]
  have h1leC : (1 : ℝ) ≤ C_main + 40 := by linarith
  have hgrh_C : (N : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) ≤
      (C_main + 40) * (N : ℝ) ^ ((1 : ℝ) / 2 + lam / 4) / Real.sqrt (m : ℝ) := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) h1leC
  have hmain_C : (8 + 8 + 16 + C_main) * ((N : ℝ) / (m : ℝ)) * L ^ (-A) ≤
      (C_main + 40) * ((N : ℝ) / (m : ℝ)) * L ^ (-A) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum_all := add_le_add (add_le_add (add_le_add hErr1a hErr1b) hErr2) hMain_err
  have hrearr : (8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * E1) +
      (8 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + (U : ℝ) * (L * E0)) +
      (16 * ((N : ℝ) / (m : ℝ)) * L ^ (-A) + ((U : ℝ) ^ 2) * (L * E0)) +
      C_main * ((N : ℝ) / (m : ℝ)) * L ^ (-A) =
      (8 + 8 + 16 + C_main) * ((N : ℝ) / (m : ℝ)) * L ^ (-A) +
      ((U : ℝ) * E1 + (U : ℝ) * (L * E0) + ((U : ℝ) ^ 2) * (L * E0)) := by ring
  rw [hrearr] at hsum_all
  exact le_trans hsum_all (add_le_add hmain_C (le_trans hGRH_tot hgrh_C))

/-- **Type I block of Proposition 11.8.** -/
theorem blk118TypeI_proof : Blk118TypeI := blk118TypeI_of_perM tiPerM_proof

end

end KcSatheTarget
