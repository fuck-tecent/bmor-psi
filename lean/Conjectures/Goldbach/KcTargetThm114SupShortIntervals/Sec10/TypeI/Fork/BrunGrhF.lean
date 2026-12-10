import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeIRed
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeIAux
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeIGrh
import Conjectures.Goldbach.KcOmegaSatheTarget.Brun
import Conjectures.Goldbach.KcOmegaSatheTarget.BrunTail
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Fork.MainF

/-! Fork (owner KTc3) of the first part of `KcOmegaSatheTarget/TypeI.lean` (origin/main):
`single_k_ap` and `one_mod_brun_grh` (Brun truncation plus the pointwise progression bound for
one modulus), importing `Fork.MainF` so that it does not clash with Lemma 10.9. -/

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

end TypeIFinal

end

end KcSatheTarget
