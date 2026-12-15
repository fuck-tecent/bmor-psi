import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiUncondBv

namespace Bfi47

open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-! ### 4. Elementary Unconditional Siegel–Walfisz for `μ` via Contraction -/

/-- Exact convolution identity `(moebius * Λ) n = -(moebius n) * log n` for all `n : ℕ`. -/
private lemma mul_coe_zeta_apply (f : ArithmeticFunction ℝ) {k : ℕ} (hk : 0 < k) :
    (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = ∑ d ∈ k.divisors, f d := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e => f d * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) e))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hq : 0 < k / d :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  simp [ArithmeticFunction.zeta_apply, hq.ne']

theorem moebius_conv_vonMangoldt (n : ℕ) :
    ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) * Λ (n / d) = -((moebius n : ℤ) : ℝ) * Real.log (n : ℝ) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun k => -((moebius k : ℤ) : ℝ) * Real.log (k : ℝ), by simp⟩
  have hfz : f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.vonMangoldt := by
    ext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [f]
    · rw [mul_coe_zeta_apply f hk]
      have h1 : ∑ d ∈ k.divisors, f d =
          ∑ d ∈ k.divisors, ((moebius d : ℤ) : ℝ) * Real.log ((k / d : ℕ) : ℝ) -
          Real.log (k : ℝ) * ∑ d ∈ k.divisors, ((moebius d : ℤ) : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hq_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hdvd) hd_pos
        have hlog : Real.log ((k / d : ℕ) : ℝ) = Real.log (k : ℝ) - Real.log (d : ℝ) := by
          rw [Nat.cast_div hdvd (by exact_mod_cast hd_pos.ne'),
            Real.log_div (by exact_mod_cast hk.ne') (by exact_mod_cast hd_pos.ne')]
        change -((moebius d : ℤ) : ℝ) * Real.log (d : ℝ) = _
        rw [hlog]; ring
      have h2 : ∑ d ∈ k.divisors, ((moebius d : ℤ) : ℝ) * Real.log ((k / d : ℕ) : ℝ) = Λ k := by
        have hconv : ((moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) k = Λ k := by
          have := congrArg (fun g : ArithmeticFunction ℝ => g k)
            (show (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log = Λ from by
              rw [← ArithmeticFunction.vonMangoldt_mul_zeta, ← mul_assoc,
                mul_comm (moebius : ArithmeticFunction ℝ) Λ, mul_assoc,
                ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one])
          exact this
        rw [← hconv, ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (f := fun d e => ((moebius : ArithmeticFunction ℝ) d) * ArithmeticFunction.log e)]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [ArithmeticFunction.log_apply]
      have h3 : Real.log (k : ℝ) * ∑ d ∈ k.divisors, ((moebius d : ℤ) : ℝ) = 0 := by
        have hmz : ∑ d ∈ k.divisors, ((moebius d : ℤ) : ℝ) = if k = 1 then 1 else 0 := by
          have := congrArg (fun g : ArithmeticFunction ℝ => g k)
            (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
          rw [mul_coe_zeta_apply (moebius : ArithmeticFunction ℝ) hk] at this
          simpa [ArithmeticFunction.one_apply] using this
        rw [hmz]
        split_ifs with hk1
        · simp [hk1]
        · ring
      rw [h1, h2, h3, sub_zero]
  have hmul : (moebius : ArithmeticFunction ℝ) * Λ = f := by
    calc (moebius : ArithmeticFunction ℝ) * Λ
        = (moebius : ArithmeticFunction ℝ) * (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
          rw [hfz]
      _ = ((moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * f := by
          rw [mul_comm f, ← mul_assoc]
      _ = 1 * f := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
      _ = f := one_mul f
  have hval := congrArg (fun g : ArithmeticFunction ℝ => g n) hmul
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e => ((moebius : ArithmeticFunction ℝ) d) * Λ e)] at hval
  simpa [f] using hval

/-- Twisted convolution identity for any Dirichlet character `χ`. -/
theorem char_moebius_conv_vonMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∑ d ∈ n.divisors, (χ (d : ZMod q) * ((moebius d : ℤ) : ℂ)) *
        (χ ((n / d : ℕ) : ZMod q) * (Λ (n / d) : ℂ)) =
      -(χ (n : ZMod q) * ((moebius n : ℤ) : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
  have hmul : ∀ d ∈ n.divisors,
      (χ (d : ZMod q) * ((moebius d : ℤ) : ℂ)) * (χ ((n / d : ℕ) : ZMod q) * (Λ (n / d) : ℂ)) =
      χ (n : ZMod q) * ((((moebius d : ℤ) : ℝ) * Λ (n / d) : ℝ) : ℂ) := by
    intro d hd
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hχ : χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) = χ (n : ZMod q) := by
      rw [← map_mul, ← Nat.cast_mul, hdn]
    push_cast
    linear_combination ((((moebius d : ℤ) : ℂ) * (Λ (n / d) : ℂ))) * hχ
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, ← Complex.ofReal_sum,
    moebius_conv_vonMangoldt n]
  push_cast; ring

/-- Five-line elementary Mertens upper bound: `∑_{k=1}^N Λ(k) / k ≤ 2 log N`. -/
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, Λ k / (k : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : ∑ k ∈ Finset.Icc 1 N, Λ k * ((N / k : ℕ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    have hlog : ∀ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) = ∑ k ∈ n.divisors, Λ k := fun n _ =>
      (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
    rw [Finset.sum_congr rfl hlog]
    have hswap : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ n.divisors, Λ k =
        ∑ k ∈ Finset.Icc 1 N, ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => k ∣ n), Λ k := by
      trans ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if k ∣ n then Λ k else 0
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hd⟩,
            fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩) (fun _ _ => rfl)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Finset.Icc 1 N).filter (fun n => k ∣ n)).card = N / k := by
      have hbij : (Finset.Icc 1 N).filter (fun n => k ∣ n) =
          (Finset.Icc 1 (N / k)).image (fun m => k * m) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · by_contra hm0; push Not at hm0; interval_cases m; simp at hn1
          · exact (Nat.le_div_iff_mul_le hk1).mpr (by linarith)
        · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hk1 hm1, by
            have := (Nat.le_div_iff_mul_le hk1).mp hmN; linarith⟩, ⟨m, rfl⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc]
      exact Nat.add_sub_cancel (N / k) 1
    exact_mod_cast hcard.symm
  have h2 : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun n hn => Real.log_le_log
            (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
            (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      _ = (N : ℝ) * Real.log (N : ℝ) := by simp [Nat.card_Icc]
  have h3 : (N : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 N, Λ k / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, Λ k * ((N / k : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hq1 : 1 ≤ N / k := Nat.div_pos hkN hk1
    have hq_ge : (N : ℝ) / (2 * (k : ℝ)) ≤ ((N / k : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod N k
      have hlt : N % k < k := Nat.mod_lt N hk1
      have hNlt : (N : ℝ) < ((N / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by
        have : N < k * (N / k) + k := by omega
        exact_mod_cast (by linarith : N < (N / k) * k + k)
      have hq1R : (1 : ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hq1
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (N : ℝ) / 2 * (Λ k / (k : ℝ)) = Λ k * ((N : ℝ) / (2 * (k : ℝ))) := by ring
      _ ≤ Λ k * ((N / k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hq_ge vonMangoldt_nonneg
  have htot : (N : ℝ) / 2 * ∑ k ∈ Finset.Icc 1 N, Λ k / (k : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) :=
    h3.trans (h1.le.trans h2)
  nlinarith

/-- Discrete Abel summation for `∑_{n=1}^N f(n) log n`. -/
private theorem sum_mul_log_abel (f : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, f n * (Real.log (n : ℝ) : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, f n) * (Real.log (N : ℝ) : ℂ) -
      ∑ n ∈ Finset.Icc 1 (N - 1),
        (∑ m ∈ Finset.Icc 1 n, f m) * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    conv_rhs => rhs; rw [hIcc2, Finset.sum_insert hnotmem2]
    ring

/-- Disjoint hyperbola split for `∑_{n=1}^N (a * b)(n)` at cutoff `K`. -/
private theorem sum_dirConv_hyperbola (a b : ℕ → ℂ) (N K : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, a d * b (n / d) =
      (∑ k ∈ Finset.Icc 1 K, b k * ∑ m ∈ Finset.Icc 1 (N / k), a m) +
      (∑ m ∈ Finset.Icc 1 (N / (K + 1)), a m *
        ((∑ k ∈ Finset.Icc 1 (N / m), b k) - (∑ k ∈ Finset.Icc 1 K, b k))) := by
  -- Both sides equal ∑_{(m, k) ∈ S} a m * b k where S = {(m, k) | 1 ≤ m, 1 ≤ k, m * k ≤ N}
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
  have hlhs : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, a d * b (n / d) =
      ∑ p ∈ S, a p.1 * b p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) (t := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      refine Finset.sum_bij (fun d _ => (d, n / d)) ?_ ?_ ?_ ?_
      · intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd1
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, (Nat.le_of_dvd hn1 hdvd).trans hnN⟩, ⟨hq1, (Nat.div_le_self n d).trans hnN⟩⟩,
          hmul.le.trans hnN⟩, hmul⟩
      · intro d₁ _ d₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        obtain ⟨⟨⟨⟨hm1, _⟩, ⟨_, _⟩⟩, _⟩, hmul⟩ := hp
        refine ⟨p.1, Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩, ?_⟩
        ext
        · rfl
        · exact Nat.div_eq_of_eq_mul_left hm1 (by rw [mul_comm]; exact hmul.symm)
      · intro _ _; rfl
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
  have hsplit : ∑ p ∈ S, a p.1 * b p.2 =
      (∑ p ∈ S.filter (fun p => p.2 ≤ K), a p.1 * b p.2) +
      (∑ p ∈ S.filter (fun p => ¬(p.2 ≤ K)), a p.1 * b p.2) :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have h1 : ∑ p ∈ S.filter (fun p => p.2 ≤ K), a p.1 * b p.2 =
      ∑ k ∈ Finset.Icc 1 K, b k * ∑ m ∈ Finset.Icc 1 (N / k), a m := by
    trans ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 (N / k), a m * b k
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.2) (t := Finset.Icc 1 K)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          exact Finset.mem_Icc.mpr ⟨hp.1.1.1.1.1,
            (Nat.le_div_iff_mul_le hk1).mpr (by rw [← hp.2]; exact hp.1.1.2)⟩
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
        · intro m hm
          obtain ⟨hm1, hmdiv⟩ := Finset.mem_Icc.mp hm
          have hmul : m * k ≤ N := (Nat.le_div_iff_mul_le hk1).mp hmdiv
          refine ⟨(m, k), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨⟨⟨hm1, le_trans (Nat.le_mul_of_pos_right m hk1) hmul⟩,
            ⟨hk1, le_trans (Nat.le_mul_of_pos_left k hm1) hmul⟩⟩, hmul⟩, hkK⟩, trivial⟩
        · intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hp.2]
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.2.1, hp.2⟩
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  have h2 : ∑ p ∈ S.filter (fun p => ¬(p.2 ≤ K)), a p.1 * b p.2 =
      ∑ m ∈ Finset.Icc 1 (N / (K + 1)), a m *
        ((∑ k ∈ Finset.Icc 1 (N / m), b k) - (∑ k ∈ Finset.Icc 1 K, b k)) := by
    trans ∑ m ∈ Finset.Icc 1 (N / (K + 1)), ∑ k ∈ Finset.Icc (K + 1) (N / m), a m * b k
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1)
        (t := Finset.Icc 1 (N / (K + 1)))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N / (K + 1) := (Finset.mem_Icc.mp hm).2
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          exact (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm, ← hp.2]; exact hp.1.1.2)
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
        · intro k hk
          obtain ⟨hkK, hkdiv⟩ := Finset.mem_Icc.mp hk
          have hmul : m * k ≤ N := by
            have := (Nat.le_div_iff_mul_le hm1).mp hkdiv; linarith
          refine ⟨(m, k), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨⟨⟨hm1, le_trans (Nat.le_mul_of_pos_right m (by omega)) hmul⟩,
            ⟨by omega, le_trans (Nat.le_mul_of_pos_left k hm1) hmul⟩⟩, hmul⟩, by omega⟩, trivial⟩
        · intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hp.2]
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hK1 : K + 1 ≤ p.2 := by omega
        have hmul : p.1 * (K + 1) ≤ N := le_trans (Nat.mul_le_mul_left p.1 hK1) hp.1.2
        exact Finset.mem_Icc.mpr ⟨hp.1.1.1.1, (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mpr hmul⟩
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N / (K + 1) := (Finset.mem_Icc.mp hm).2
      have hK_le : K ≤ N / m := by
        have h1' : m * (K + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mp hmN
        exact (Nat.le_div_iff_mul_le hm1).mpr (by nlinarith)
      rw [← Finset.mul_sum]
      congr 1
      have hpart : Finset.Icc 1 (N / m) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (N / m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (N / m)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hlhs, hsplit, h1, h2]

/-- General `k`-step discrete contraction lemma on `[1, ∞)`. -/
theorem discrete_contraction {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) (hF1 : ∀ n, F n ≤ 1)
    {δ E : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hE0 : 0 ≤ E)
    {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hstep : ∀ N : ℕ, N₀ ≤ N →
      ∃ M : ℕ, 1 ≤ M ∧ (N : ℝ) ^ (1 - 2 * δ) ≤ (M : ℝ) ∧ M ≤ N ∧
      ∀ hne : (Finset.Icc M N).Nonempty,
        F N ≤ (1 / 2 : ℝ) * (Finset.Icc M N).sup' hne F + E) :
    ∀ k : ℕ, ∀ N : ℕ, (N₀ : ℝ) ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ k) → 1 ≤ N →
      F N ≤ ((1 / 2 : ℝ) ^ k) + 2 * E := by
  intro k
  induction k with
  | zero =>
    intro N _ _
    simp only [pow_zero]
    linarith [hF1 N]
  | succ k ih =>
    intro N hN hN1
    have h12d_pos : 0 < 1 - 2 * δ := by linarith
    have h12d_le1 : 1 - 2 * δ ≤ 1 := by linarith
    have hpow_le1 : (1 - 2 * δ) ^ (k + 1) ≤ 1 := pow_le_one₀ h12d_pos.le h12d_le1
    have hN_ge_N0 : N₀ ≤ N := by
      have hR : (N₀ : ℝ) ≤ (N : ℝ) := by
        calc (N₀ : ℝ) ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ (k + 1)) := hN
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hpow_le1
          _ = (N : ℝ) := Real.rpow_one _
      exact_mod_cast hR
    obtain ⟨M, hM1, hMlo, hMhi, hFstep⟩ := hstep N hN_ge_N0
    have hsup_le : (Finset.Icc M N).sup' ⟨N, Finset.mem_Icc.mpr ⟨hMhi, le_rfl⟩⟩ F ≤
        (1 / 2 : ℝ) ^ k + 2 * E := by
      refine Finset.sup'_le _ _ fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans hM1 (Finset.mem_Icc.mp hm).1
      have hmlo : (N : ℝ) ^ (1 - 2 * δ) ≤ (m : ℝ) :=
        hMlo.trans (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
      have hmpow : (N₀ : ℝ) ≤ (m : ℝ) ^ ((1 - 2 * δ) ^ k) := by
        calc (N₀ : ℝ) ≤ (N : ℝ) ^ ((1 - 2 * δ) ^ (k + 1)) := hN
          _ = ((N : ℝ) ^ (1 - 2 * δ)) ^ ((1 - 2 * δ) ^ k) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg N), pow_succ']
          _ ≤ (m : ℝ) ^ ((1 - 2 * δ) ^ k) :=
              Real.rpow_le_rpow (by positivity) hmlo (by positivity)
      exact ih m hmpow hm1
    calc F N
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k + 2 * E) + E :=
          (hFstep ⟨N, Finset.mem_Icc.mpr ⟨hMhi, le_rfl⟩⟩).trans
            (add_le_add (mul_le_mul_of_nonneg_left hsup_le (by norm_num)) le_rfl)
      _ = (1 / 2 : ℝ) ^ (k + 1) + 2 * E := by rw [pow_succ']; ring

/-- One-step contraction bound for `M_χ(N) / N` when `χ ≠ 1` (nonprincipal character). -/
theorem moebius_nonprincipal_step {q : ℕ} (hq : 1 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {δ C_sw E : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hCsw : 0 < C_sw) (hE : 2 ≤ E)
    {N : ℕ} (hN : 16 ≤ N)
    (hNd : 4 ≤ (N : ℝ) ^ δ) (hNlog : 8 ≤ Real.log (N : ℝ))
    (hNpow : (N : ℝ) ^ (-δ) ≤ (Real.log (N : ℝ)) ^ (-(E - 1)))
    (hSW : ∀ z : ℝ, (N : ℝ) ^ (δ / 2) ≤ z → z ≤ (N : ℝ) →
      ‖primeCharacterError z χ‖ ≤ C_sw * z / (Real.log z) ^ E) :
    let F := fun m : ℕ =>
      if m = 0 then (0 : ℝ) else
        ‖∑ n ∈ Finset.Icc 1 m, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ / (m : ℝ)
    let K : ℕ := ⌊(N : ℝ) ^ δ⌋₊
    let M : ℕ := min (N / K) (⌊(N : ℝ) ^ (1 - δ)⌋₊)
    1 ≤ M ∧ (N : ℝ) ^ (1 - 2 * δ) ≤ (M : ℝ) ∧ M ≤ N ∧
      F N ≤ (1 / 2 : ℝ) * (Finset.Icc M N).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨min_le_of_left_le (Nat.div_le_self N K), le_rfl⟩⟩ F +
        (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (N : ℝ)) ^ (E - 1) := by
  intro F K M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hK_ge4 : 4 ≤ K := by
    have : (4 : ℝ) ≤ (N : ℝ) ^ δ := hNd
    exact Nat.le_floor this
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_le_rpow : (K : ℝ) ≤ (N : ℝ) ^ δ := Nat.floor_le (by positivity)
  have hK_ge_half : (N : ℝ) ^ δ / 2 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ δ)
    linarith
  have hM_le_N : M ≤ N := min_le_of_left_le (Nat.div_le_self N K)
  have hN1d_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    have h1 : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hN1d_div : (N : ℝ) ^ (1 - 2 * δ) ≤ (N : ℝ) ^ (1 - δ) / 2 := by
    have hsplit : (N : ℝ) ^ (1 - δ) = (N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ δ := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [hsplit]
    have : 2 * (N : ℝ) ^ (1 - 2 * δ) ≤ (N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ δ := by
      nlinarith [Real.rpow_pos_of_pos hNpos (1 - 2 * δ)]
    linarith
  have hdiv_ge : (N : ℝ) ^ (1 - 2 * δ) ≤ ((N / K : ℕ) : ℝ) := by
    have h1 : (N : ℝ) / (K : ℝ) - 1 ≤ ((N / K : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod N K
      have hlt : N % K < K := Nat.mod_lt N hK1
      have : (N : ℝ) < ((N / K : ℕ) : ℝ) * (K : ℝ) + (K : ℝ) := by
        have : N < (N / K) * K + K := by nlinarith
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hKpos]
      linarith
    have h2 : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]
      calc (N : ℝ) ^ (1 - δ) * (K : ℝ)
          ≤ (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left hK_le_rpow (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    linarith
  have hfl_ge : (N : ℝ) ^ (1 - 2 * δ) ≤ (⌊(N : ℝ) ^ (1 - δ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 - δ))
    linarith
  have hM_ge : (N : ℝ) ^ (1 - 2 * δ) ≤ (M : ℝ) := by
    dsimp only [M]
    rw [Nat.cast_min]
    exact le_min hdiv_ge hfl_ge
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * δ) :=
      Real.one_le_rpow hN1 (by linarith)
    exact_mod_cast (h1.trans hM_ge)
  refine ⟨hM1, hM_ge, hM_le_N, ?_⟩
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)
  let U : ℝ := (Finset.Icc M N).sup' ⟨N, Finset.mem_Icc.mpr ⟨hM_le_N, le_rfl⟩⟩ F
  have hU_nn : 0 ≤ U :=
    le_trans (by dsimp only [F]; split_ifs <;> positivity)
      (Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hM_le_N, le_rfl⟩))
  have hS_le_U : ∀ m ∈ Finset.Icc M N, ‖S m‖ ≤ U * (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hM1 (Finset.mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hle : F m ≤ U := Finset.le_sup' F hm
    have hFm : F m = ‖S m‖ / (m : ℝ) := by dsimp only [F, S]; rw [if_neg (by omega)]
    rw [hFm, div_le_iff₀ hmpos] at hle
    exact hle
  have hS_triv : ∀ m : ℕ, ‖S m‖ ≤ (m : ℝ) := by
    intro m
    calc ‖S m‖ ≤ ∑ n ∈ Finset.Icc 1 m, ‖χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul]
          have hmu : ‖((moebius n : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) hmu
      _ = (m : ℝ) := by simp [Nat.card_Icc]
  -- Key identity: -∑_{n=1}^N χ(n) μ(n) log n = ∑_{n=1}^N ((χ μ) * (χ Λ))(n)
  have hconv_sum : -(∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)) * (Real.log (n : ℝ) : ℂ)) =
      (∑ k ∈ Finset.Icc 1 K, (χ (k : ZMod q) * (Λ k : ℂ)) * S (N / k)) +
      (∑ m ∈ Finset.Icc 1 (N / (K + 1)), (χ (m : ZMod q) * ((moebius m : ℤ) : ℂ)) *
        ((∑ k ∈ Finset.Icc 1 (N / m), χ (k : ZMod q) * (Λ k : ℂ)) -
         (∑ k ∈ Finset.Icc 1 K, χ (k : ZMod q) * (Λ k : ℂ)))) := by
    rw [← Finset.sum_neg_distrib]
    trans ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
        (χ (d : ZMod q) * ((moebius d : ℤ) : ℂ)) * (χ ((n / d : ℕ) : ZMod q) * (Λ (n / d) : ℂ))
    · refine Finset.sum_congr rfl fun n _ => (char_moebius_conv_vonMangoldt χ n).symm
    · exact sum_dirConv_hyperbola (fun d => χ (d : ZMod q) * ((moebius d : ℤ) : ℂ))
        (fun k => χ (k : ZMod q) * (Λ k : ℂ)) N K
  -- Bound Part A: k ≤ K
  have hPartA : ‖∑ k ∈ Finset.Icc 1 K, (χ (k : ZMod q) * (Λ k : ℂ)) * S (N / k)‖ ≤
      2 * δ * U * (N : ℝ) * Real.log (N : ℝ) := by
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        ‖(χ (k : ZMod q) * (Λ k : ℂ)) * S (N / k)‖ ≤ U * (N : ℝ) * (Λ k / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hdiv_mem : N / k ∈ Finset.Icc M N :=
        Finset.mem_Icc.mpr ⟨min_le_of_left_le (Nat.div_le_div_left hkK hk1), Nat.div_le_self N k⟩
      have hdiv_le : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := Nat.cast_div_le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      have h1 : ‖χ (k : ZMod q)‖ * Λ k ≤ Λ k :=
        mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
      calc ‖χ (k : ZMod q)‖ * Λ k * ‖S (N / k)‖
          ≤ Λ k * (U * ((N / k : ℕ) : ℝ)) :=
            mul_le_mul h1 (hS_le_U _ hdiv_mem) (norm_nonneg _) vonMangoldt_nonneg
        _ ≤ Λ k * (U * ((N : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_le hU_nn) vonMangoldt_nonneg
        _ = U * (N : ℝ) * (Λ k / (k : ℝ)) := by ring
    have hlogK : Real.log (K : ℝ) ≤ δ * Real.log (N : ℝ) := by
      calc Real.log (K : ℝ) ≤ Real.log ((N : ℝ) ^ δ) := Real.log_le_log hKpos hK_le_rpow
        _ = δ * Real.log (N : ℝ) := Real.log_rpow hNpos δ
    calc ‖∑ k ∈ Finset.Icc 1 K, (χ (k : ZMod q) * (Λ k : ℂ)) * S (N / k)‖
        ≤ ∑ k ∈ Finset.Icc 1 K, ‖(χ (k : ZMod q) * (Λ k : ℂ)) * S (N / k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, U * (N : ℝ) * (Λ k / (k : ℝ)) := Finset.sum_le_sum hpt
      _ = U * (N : ℝ) * ∑ k ∈ Finset.Icc 1 K, Λ k / (k : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ U * (N : ℝ) * (2 * Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_le hK1) (by positivity)
      _ ≤ U * (N : ℝ) * (2 * (δ * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogK (by norm_num)) (by positivity)
      _ = 2 * δ * U * (N : ℝ) * Real.log (N : ℝ) := by ring
  -- Bound Part B: m ≤ N / (K + 1) using hSW
  have hPartB : ‖∑ m ∈ Finset.Icc 1 (N / (K + 1)), (χ (m : ZMod q) * ((moebius m : ℤ) : ℂ)) *
        ((∑ k ∈ Finset.Icc 1 (N / m), χ (k : ZMod q) * (Λ k : ℂ)) -
         (∑ k ∈ Finset.Icc 1 K, χ (k : ZMod q) * (Λ k : ℂ)))‖ ≤
      4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) := by
    have hpsi_eq : ∀ y : ℕ,
        ∑ k ∈ Finset.Icc 1 y, χ (k : ZMod q) * (Λ k : ℂ) = primeCharacterError (y : ℝ) χ := by
      intro y
      unfold primeCharacterError primeCharacterPrefix
      rw [if_neg hχ, sub_zero, Nat.floor_natCast, Icc_one_eq_Ioc_zero]
    have hK_ge_halfd : (N : ℝ) ^ (δ / 2) ≤ (K : ℝ) := by
      have hsq : (N : ℝ) ^ δ = (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have h2le : 2 ≤ (N : ℝ) ^ (δ / 2) := by
        nlinarith [Real.rpow_pos_of_pos hNpos (δ / 2), hsq, hNd]
      have : (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ δ / 2 := by nlinarith [hsq]
      exact this.trans hK_ge_half
    have hK_le_N : (K : ℝ) ≤ (N : ℝ) :=
      hK_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (show δ ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
    have hlog_lb : ∀ z : ℝ, (N : ℝ) ^ (δ / 2) ≤ z →
        (δ / 2) * Real.log (N : ℝ) ≤ Real.log z := by
      intro z hz
      calc (δ / 2) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (δ / 2)) := (Real.log_rpow hNpos _).symm
        _ ≤ Real.log z := Real.log_le_log (by positivity) hz
    have hsw_K : ‖primeCharacterError (K : ℝ) χ‖ ≤
        C_sw * (2 / δ) ^ E * (K : ℝ) / (Real.log (N : ℝ)) ^ E := by
      have h1 := hSW (K : ℝ) hK_ge_halfd hK_le_N
      have h2 : (δ / 2) * Real.log (N : ℝ) ≤ Real.log (K : ℝ) := hlog_lb (K : ℝ) hK_ge_halfd
      have h3 : ((δ / 2) * Real.log (N : ℝ)) ^ E ≤ (Real.log (K : ℝ)) ^ E :=
        Real.rpow_le_rpow (by positivity) h2 (by linarith)
      calc ‖primeCharacterError (K : ℝ) χ‖
          ≤ C_sw * (K : ℝ) / (Real.log (K : ℝ)) ^ E := h1
        _ ≤ C_sw * (K : ℝ) / ((δ / 2) * Real.log (N : ℝ)) ^ E :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h3
        _ = C_sw * (2 / δ) ^ E * (K : ℝ) / (Real.log (N : ℝ)) ^ E := by
            rw [Real.mul_rpow (by positivity) hlogN_pos.le]
            have hinv : ((δ / 2) ^ E)⁻¹ = (2 / δ) ^ E := by
              rw [← Real.inv_rpow (by positivity), inv_div]
            rw [div_mul_eq_div_div, div_eq_mul_inv (C_sw * (K : ℝ)), hinv]; ring
    have hpt : ∀ m ∈ Finset.Icc 1 (N / (K + 1)),
        ‖(χ (m : ZMod q) * ((moebius m : ℤ) : ℂ)) *
          ((∑ k ∈ Finset.Icc 1 (N / m), χ (k : ZMod q) * (Λ k : ℂ)) -
           (∑ k ∈ Finset.Icc 1 K, χ (k : ZMod q) * (Λ k : ℂ)))‖ ≤
        2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (1 / (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmhi : m ≤ N / (K + 1) := (Finset.mem_Icc.mp hm).2
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hK1_le : K + 1 ≤ N / m := by
        have h1' : m * (K + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mp hmhi
        exact (Nat.le_div_iff_mul_le hm1).mpr (by linarith)
      have hNm_ge : (N : ℝ) ^ (δ / 2) ≤ ((N / m : ℕ) : ℝ) :=
        hK_ge_halfd.trans (by exact_mod_cast (show K ≤ N / m by omega))
      have hNm_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N m
      have hNm_le_div : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
      have hK_le_div : (K : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (by exact_mod_cast (show K ≤ N / m by omega) : (K : ℝ) ≤ ((N / m : ℕ) : ℝ)).trans hNm_le_div
      have hsw_Nm : ‖primeCharacterError ((N / m : ℕ) : ℝ) χ‖ ≤
          C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E := by
        have h1 := hSW ((N / m : ℕ) : ℝ) hNm_ge hNm_le
        have h2 : (δ / 2) * Real.log (N : ℝ) ≤ Real.log ((N / m : ℕ) : ℝ) := hlog_lb _ hNm_ge
        have h3 : ((δ / 2) * Real.log (N : ℝ)) ^ E ≤ (Real.log ((N / m : ℕ) : ℝ)) ^ E :=
          Real.rpow_le_rpow (by positivity) h2 (by linarith)
        calc ‖primeCharacterError ((N / m : ℕ) : ℝ) χ‖
            ≤ C_sw * ((N / m : ℕ) : ℝ) / (Real.log ((N / m : ℕ) : ℝ)) ^ E := h1
          _ ≤ C_sw * ((N : ℝ) / (m : ℝ)) / ((δ / 2) * Real.log (N : ℝ)) ^ E :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNm_le_div hCsw.le)
                (by positivity) h3
          _ = C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E := by
              rw [Real.mul_rpow (by positivity) hlogN_pos.le]
              have hinv : ((δ / 2) ^ E)⁻¹ = (2 / δ) ^ E := by
                rw [← Real.inv_rpow (by positivity), inv_div]
              rw [div_mul_eq_div_div, div_eq_mul_inv (C_sw * ((N : ℝ) / (m : ℝ))), hinv]; ring
      have hcoeff : ‖χ (m : ZMod q) * ((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_intCast]
        exact mul_le_one₀ (χ.norm_le_one _) (abs_nonneg _)
          (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m))
      rw [hpsi_eq, hpsi_eq, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans ?_
      refine (norm_sub_le _ _).trans ?_
      have hsw_K' : ‖primeCharacterError (K : ℝ) χ‖ ≤
          C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E :=
        hsw_K.trans (by gcongr)
      calc ‖primeCharacterError ((N / m : ℕ) : ℝ) χ‖ + ‖primeCharacterError (K : ℝ) χ‖
          ≤ C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E +
            C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E := add_le_add hsw_Nm hsw_K'
        _ = 2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (1 / (m : ℝ)) := by ring
    have hH_le : ∑ m ∈ Finset.Icc 1 (N / (K + 1)), (1 / (m : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      have h1 : ∑ m ∈ Finset.Icc 1 (N / (K + 1)), (1 / (m : ℝ)) = (harmonic (N / (K + 1)) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      rw [h1]
      exact (harmonic_le_one_add_log _).trans (by
        have hle : Real.log ((N / (K + 1) : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
          by_cases h0 : N / (K + 1) = 0
          · simp [h0]; linarith
          · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
              (by exact_mod_cast Nat.div_le_self N (K + 1))
        linarith)
    have hpowE : (Real.log (N : ℝ)) ^ E = (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) := by
      conv_lhs => rw [show E = (E - 1) + 1 by ring]
      rw [Real.rpow_add hlogN_pos, Real.rpow_one]
    calc ‖∑ m ∈ Finset.Icc 1 (N / (K + 1)), (χ (m : ZMod q) * ((moebius m : ℤ) : ℂ)) *
            ((∑ k ∈ Finset.Icc 1 (N / m), χ (k : ZMod q) * (Λ k : ℂ)) -
             (∑ k ∈ Finset.Icc 1 K, χ (k : ZMod q) * (Λ k : ℂ)))‖
        ≤ ∑ m ∈ Finset.Icc 1 (N / (K + 1)),
            2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (1 / (m : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = 2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E *
            ∑ m ∈ Finset.Icc 1 (N / (K + 1)), (1 / (m : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hH_le (by positivity)
      _ = 4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by
          rw [hpowE]; field_simp [hlogN_pos.ne', ne_of_gt (Real.rpow_pos_of_pos hlogN_pos (E - 1))]; ring
      _ ≤ 4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  -- Partial summation on LHS: S(N) log N = ∑ f(n) log n + ∑_{n=1}^{N-1} S(n) (log(n+1) - log n)
  have habel := sum_mul_log_abel (fun n => χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)) N (by omega)
  have hSN_eq : S N * (Real.log (N : ℝ) : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)) * (Real.log (n : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Icc 1 (N - 1), S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ) := by
    dsimp only [S]
    linear_combination -habel
  -- Bound the Abel remainder ∑_{n=1}^{N-1} ‖S(n)‖ * (log(n+1) - log n)
  have hlog_step : ∀ n : ℕ, 1 ≤ n →
      0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
        Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div (by positivity) hnpos.ne']
      congr 1; push_cast; field_simp [hnpos.ne']
    rw [hdiv]
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; rfl)
  have hRem : ‖∑ n ∈ Finset.Icc 1 (N - 1),
        S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖ ≤
      (N : ℝ) ^ (1 - δ) + U * (N : ℝ) := by
    have hM_le_fl : M ≤ ⌊(N : ℝ) ^ (1 - δ)⌋₊ := min_le_right _ _
    calc ‖∑ n ∈ Finset.Icc 1 (N - 1),
            S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
            ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖ := norm_sum_le _ _
      _ = (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n < M),
            ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖) +
          (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M)),
            ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (fun n => n < M) _).symm
      _ ≤ (N : ℝ) ^ (1 - δ) + U * (N : ℝ) := by
          refine add_le_add ?_ ?_
          · have hsub : (Finset.Icc 1 (N - 1)).filter (fun n => n < M) ⊆ Finset.Icc 1 M := by
              intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
            calc ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n < M),
                    ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖
                ≤ ∑ _n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n < M), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
                  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
                  have hl := hlog_step n hn1
                  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl.1]
                  calc ‖S n‖ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
                      ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul (hS_triv n) hl.2 hl.1 (Nat.cast_nonneg n)
                    _ = 1 := by field_simp [hnpos.ne']
              _ ≤ (M : ℝ) := by
                  have hc := Finset.card_le_card hsub
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hc2 : M = (Finset.Icc 1 M).card := by simp [Nat.card_Icc]
                  exact_mod_cast (hc.trans_eq hc2.symm)
              _ ≤ (⌊(N : ℝ) ^ (1 - δ)⌋₊ : ℝ) := by exact_mod_cast hM_le_fl
              _ ≤ (N : ℝ) ^ (1 - δ) := Nat.floor_le (by positivity)
          · calc ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M)),
                    ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖
                ≤ ∑ _n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M)), U := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  obtain ⟨hI, hge⟩ := Finset.mem_filter.mp hn
                  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
                  have hnN : n ≤ N := le_trans (Finset.mem_Icc.mp hI).2 (Nat.sub_le N 1)
                  have hnM : n ∈ Finset.Icc M N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
                  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
                  have hl := hlog_step n hn1
                  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl.1]
                  calc ‖S n‖ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
                      ≤ (U * (n : ℝ)) * (1 / (n : ℝ)) :=
                        mul_le_mul (hS_le_U n hnM) hl.2 hl.1 (by positivity)
                    _ = U := by field_simp [hnpos.ne']
              _ ≤ (N : ℝ) * U := by
                  have hc : ((Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M))).card ≤ N := by
                    have h1 := Finset.card_le_card (Finset.filter_subset (fun n => ¬(n < M)) (Finset.Icc 1 (N - 1)))
                    simp only [Nat.card_Icc] at h1; omega
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hU_nn
              _ = U * (N : ℝ) := by ring
  -- Combine all bounds and divide by N * log N
  have hlogsum_le : ‖∑ n ∈ Finset.Icc 1 N,
        (χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)) * (Real.log (n : ℝ) : ℂ)‖ ≤
      2 * δ * U * (N : ℝ) * Real.log (N : ℝ) +
      4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) := by
    rw [← norm_neg, hconv_sum]
    exact (norm_add_le _ _).trans (add_le_add hPartA hPartB)
  have hSN_bound : ‖S N‖ * Real.log (N : ℝ) ≤
      (2 * δ + 1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) +
      (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ) * Real.log (N : ℝ) := by
    have hnorm_lhs : ‖S N * (Real.log (N : ℝ) : ℂ)‖ = ‖S N‖ * Real.log (N : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogN_pos]
    rw [← hnorm_lhs, hSN_eq]
    have h1d_le : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by
      have hsplit : (N : ℝ) ^ (1 - δ) = (N : ℝ) * (N : ℝ) ^ (-δ) := by
        rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
      rw [hsplit]
      have hpow' : (N : ℝ) ^ (-δ) ≤ 1 / (Real.log (N : ℝ)) ^ (E - 1) := by
        rwa [Real.rpow_neg hlogN_pos.le, ← one_div] at hNpow
      calc (N : ℝ) * (N : ℝ) ^ (-δ)
          ≤ (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ (E - 1)) :=
            mul_le_mul_of_nonneg_left hpow' hNpos.le
        _ = (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by ring
        _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ = (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by ring
    have hUterm : U * (N : ℝ) = (1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) := by
      field_simp [hlogN_pos.ne']
    refine (norm_add_le _ _).trans ((add_le_add hlogsum_le hRem).trans ?_)
    have h4 : 4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) +
        (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) =
        (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ) * Real.log (N : ℝ) := by
      ring
    linarith [h1d_le, hUterm, h4]
  have hcoeff_half : 2 * δ + 1 / Real.log (N : ℝ) ≤ 1 / 2 := by
    have h1 : 1 / Real.log (N : ℝ) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) hNlog
    linarith
  have hFN : F N = ‖S N‖ / (N : ℝ) := by dsimp only [F, S]; rw [if_neg (by omega)]
  rw [hFN, div_le_iff₀ hNpos]
  have hdiv : ‖S N‖ ≤ (1 / 2 : ℝ) * U * (N : ℝ) +
      (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ) := by
    have h1 : ‖S N‖ * Real.log (N : ℝ) ≤
        ((1 / 2 : ℝ) * U * (N : ℝ) +
          (4 * C_sw * (2 / δ) ^ E + 1) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ)) * Real.log (N : ℝ) := by
      refine hSN_bound.trans ?_
      have hUmono : (2 * δ + 1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) ≤
          (1 / 2 : ℝ) * U * (N : ℝ) * Real.log (N : ℝ) := by gcongr
      linarith
    exact le_of_mul_le_mul_right h1 hlogN_pos
  linarith

/-- One-step contraction bound for `M_1(N) / N` (trivial character `q = 1`) via `μ * (Λ - 1) = -μ·log - δ₁`. -/
theorem moebius_one_step {δ C_sw E : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 24)
    (hCsw : 0 < C_sw) (hE : 2 ≤ E)
    {N : ℕ} (hN : 16 ≤ N)
    (hNd : 4 ≤ (N : ℝ) ^ δ) (hNlog : 16 ≤ Real.log (N : ℝ))
    (hNpow : (N : ℝ) ^ (-δ) ≤ (Real.log (N : ℝ)) ^ (-(E - 1)))
    (hSW : ∀ z : ℝ, (N : ℝ) ^ (δ / 2) ≤ z → z ≤ (N : ℝ) →
      |(∑ k ∈ Finset.Icc 1 ⌊z⌋₊, Λ k) - z| ≤ C_sw * z / (Real.log z) ^ E) :
    let F := fun m : ℕ =>
      if m = 0 then (0 : ℝ) else |∑ n ∈ Finset.Icc 1 m, ((moebius n : ℤ) : ℝ)| / (m : ℝ)
    let K : ℕ := ⌊(N : ℝ) ^ δ⌋₊
    let M : ℕ := min (N / K) (⌊(N : ℝ) ^ (1 - δ)⌋₊)
    1 ≤ M ∧ (N : ℝ) ^ (1 - 2 * δ) ≤ (M : ℝ) ∧ M ≤ N ∧
      F N ≤ (1 / 2 : ℝ) * (Finset.Icc M N).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨min_le_of_left_le (Nat.div_le_self N K), le_rfl⟩⟩ F +
        (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (N : ℝ)) ^ (E - 1) := by
  intro F K M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hK_ge4 : 4 ≤ K := Nat.le_floor hNd
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_le_rpow : (K : ℝ) ≤ (N : ℝ) ^ δ := Nat.floor_le (by positivity)
  have hK_ge_half : (N : ℝ) ^ δ / 2 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ δ); linarith
  have hM_le_N : M ≤ N := min_le_of_left_le (Nat.div_le_self N K)
  have hN1d_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    have h1 : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  have hN1d_div : (N : ℝ) ^ (1 - 2 * δ) ≤ (N : ℝ) ^ (1 - δ) / 2 := by
    have hsplit : (N : ℝ) ^ (1 - δ) = (N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ δ := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [hsplit]
    nlinarith [Real.rpow_pos_of_pos hNpos (1 - 2 * δ)]
  have hdiv_ge : (N : ℝ) ^ (1 - 2 * δ) ≤ ((N / K : ℕ) : ℝ) := by
    have h1 : (N : ℝ) / (K : ℝ) - 1 ≤ ((N / K : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod N K
      have hlt : N % K < K := Nat.mod_lt N hK1
      have : (N : ℝ) < ((N / K : ℕ) : ℝ) * (K : ℝ) + (K : ℝ) := by
        exact_mod_cast (show N < (N / K) * K + K by nlinarith)
      rw [sub_le_iff_le_add, div_le_iff₀ hKpos]; linarith
    have h2 : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]
      calc (N : ℝ) ^ (1 - δ) * (K : ℝ)
          ≤ (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left hK_le_rpow (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    linarith
  have hfl_ge : (N : ℝ) ^ (1 - 2 * δ) ≤ (⌊(N : ℝ) ^ (1 - δ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 - δ)); linarith
  have hM_ge : (N : ℝ) ^ (1 - 2 * δ) ≤ (M : ℝ) := by
    dsimp only [M]; rw [Nat.cast_min]; exact le_min hdiv_ge hfl_ge
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * δ) := Real.one_le_rpow hN1 (by linarith)
    exact_mod_cast (h1.trans hM_ge)
  refine ⟨hM1, hM_ge, hM_le_N, ?_⟩
  let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, (((moebius n : ℤ) : ℝ) : ℂ)
  let U : ℝ := (Finset.Icc M N).sup' ⟨N, Finset.mem_Icc.mpr ⟨hM_le_N, le_rfl⟩⟩ F
  have hU_nn : 0 ≤ U :=
    le_trans (by dsimp only [F]; split_ifs <;> positivity)
      (Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hM_le_N, le_rfl⟩))
  have hS_norm_eq : ∀ m : ℕ, ‖S m‖ = |∑ n ∈ Finset.Icc 1 m, ((moebius n : ℤ) : ℝ)| := by
    intro m
    dsimp only [S]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  have hS_le_U : ∀ m ∈ Finset.Icc M N, ‖S m‖ ≤ U * (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hM1 (Finset.mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hle : F m ≤ U := Finset.le_sup' F hm
    have hFm : F m = ‖S m‖ / (m : ℝ) := by dsimp only [F]; rw [if_neg (by omega), hS_norm_eq]
    rw [hFm, div_le_iff₀ hmpos] at hle
    exact hle
  have hS_triv : ∀ m : ℕ, ‖S m‖ ≤ (m : ℝ) := by
    intro m
    rw [hS_norm_eq]
    calc |∑ n ∈ Finset.Icc 1 m, ((moebius n : ℤ) : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 m, |((moebius n : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      _ = (m : ℝ) := by simp [Nat.card_Icc]
  -- Identity: ∑_{n=1}^N (moebius * (Λ - 1))(n) = -(∑_{n=1}^N μ(n) log n) - 1
  have hconv_id : ∀ n ∈ Finset.Icc 1 N,
      ∑ d ∈ n.divisors, (((moebius d : ℤ) : ℝ) : ℂ) * (((Λ (n / d) - 1 : ℝ)) : ℂ) =
      -((((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) - (if n = 1 then (1 : ℂ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hmz : ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
      have := congrArg (fun g : ArithmeticFunction ℝ => g n)
        (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
      rw [mul_coe_zeta_apply (moebius : ArithmeticFunction ℝ) hn1] at this
      simpa [ArithmeticFunction.one_apply] using this
    have hR : ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) * (Λ (n / d) - 1) =
        -((moebius n : ℤ) : ℝ) * Real.log (n : ℝ) - (if n = 1 then 1 else 0) := by
      have hexp : ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) * (Λ (n / d) - 1) =
          (∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) * Λ (n / d)) - ∑ d ∈ n.divisors, ((moebius d : ℤ) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hexp, moebius_conv_vonMangoldt n, hmz]
    have hC := congrArg Complex.ofReal hR
    push_cast at hC
    simpa [apply_ite Complex.ofReal] using hC
  have hconv_sum : -(∑ n ∈ Finset.Icc 1 N, (((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) - 1 =
      (∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ) * S (N / k)) +
      (∑ m ∈ Finset.Icc 1 (N / (K + 1)), (((moebius m : ℤ) : ℝ) : ℂ) *
        ((∑ k ∈ Finset.Icc 1 (N / m), (((Λ k - 1 : ℝ)) : ℂ)) -
         (∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ)))) := by
    have hone : ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    have hlhs : -(∑ n ∈ Finset.Icc 1 N, (((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) - 1 =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (((moebius d : ℤ) : ℝ) : ℂ) * (((Λ (n / d) - 1 : ℝ)) : ℂ) := by
      rw [Finset.sum_congr rfl hconv_id, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hone]
    rw [hlhs]
    exact sum_dirConv_hyperbola (fun d => (((moebius d : ℤ) : ℝ) : ℂ))
      (fun k => (((Λ k - 1 : ℝ)) : ℂ)) N K
  -- Bound Part A: k ≤ K, using |Λ k - 1| ≤ Λ k + 1
  have hPartA : ‖∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ) * S (N / k)‖ ≤
      (3 * δ + 1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) := by
    have hpt : ∀ k ∈ Finset.Icc 1 K,
        ‖(((Λ k - 1 : ℝ)) : ℂ) * S (N / k)‖ ≤ U * (N : ℝ) * (Λ k / (k : ℝ) + 1 / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hdiv_mem : N / k ∈ Finset.Icc M N :=
        Finset.mem_Icc.mpr ⟨min_le_of_left_le (Nat.div_le_div_left hkK hk1), Nat.div_le_self N k⟩
      have hdiv_le : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := Nat.cast_div_le
      have habs : |Λ k - 1| ≤ Λ k + 1 := by
        rw [abs_le]; constructor <;> linarith [vonMangoldt_nonneg (n := k)]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |Λ k - 1| * ‖S (N / k)‖
          ≤ (Λ k + 1) * (U * ((N / k : ℕ) : ℝ)) :=
            mul_le_mul habs (hS_le_U _ hdiv_mem) (norm_nonneg _) (by linarith [vonMangoldt_nonneg (n := k)])
        _ ≤ (Λ k + 1) * (U * ((N : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_le hU_nn)
              (by linarith [vonMangoldt_nonneg (n := k)])
        _ = U * (N : ℝ) * (Λ k / (k : ℝ) + 1 / (k : ℝ)) := by ring
    have hlogK : Real.log (K : ℝ) ≤ δ * Real.log (N : ℝ) := by
      calc Real.log (K : ℝ) ≤ Real.log ((N : ℝ) ^ δ) := Real.log_le_log hKpos hK_le_rpow
        _ = δ * Real.log (N : ℝ) := Real.log_rpow hNpos δ
    have hHK : ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + δ * Real.log (N : ℝ) := by
      have h1 : ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) = (harmonic K : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      rw [h1]
      exact (harmonic_le_one_add_log K).trans (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ) * S (N / k)‖
        ≤ ∑ k ∈ Finset.Icc 1 K, U * (N : ℝ) * (Λ k / (k : ℝ) + 1 / (k : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = U * (N : ℝ) * ((∑ k ∈ Finset.Icc 1 K, Λ k / (k : ℝ)) +
            ∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ U * (N : ℝ) * (2 * Real.log (K : ℝ) + (1 + δ * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add (sum_vonMangoldt_div_le hK1) hHK) (by positivity)
      _ ≤ U * (N : ℝ) * (3 * δ * Real.log (N : ℝ) + 1) := by
          have : 2 * Real.log (K : ℝ) + (1 + δ * Real.log (N : ℝ)) ≤ 3 * δ * Real.log (N : ℝ) + 1 := by
            linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = (3 * δ + 1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']
  -- Bound Part B: m ≤ N / (K + 1) using hSW
  have hPartB : ‖∑ m ∈ Finset.Icc 1 (N / (K + 1)), (((moebius m : ℤ) : ℝ) : ℂ) *
        ((∑ k ∈ Finset.Icc 1 (N / m), (((Λ k - 1 : ℝ)) : ℂ)) -
         (∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ)))‖ ≤
      4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) := by
    have hpsi_sub : ∀ y : ℕ,
        ‖∑ k ∈ Finset.Icc 1 y, (((Λ k - 1 : ℝ)) : ℂ)‖ = |(∑ k ∈ Finset.Icc 1 y, Λ k) - (y : ℝ)| := by
      intro y
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, Finset.sum_sub_distrib]
      simp [Nat.card_Icc]
    have hK_ge_halfd : (N : ℝ) ^ (δ / 2) ≤ (K : ℝ) := by
      have hsq : (N : ℝ) ^ δ = (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have h2le : 2 ≤ (N : ℝ) ^ (δ / 2) := by
        nlinarith [Real.rpow_pos_of_pos hNpos (δ / 2), hsq, hNd]
      have : (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ δ / 2 := by nlinarith [hsq]
      exact this.trans hK_ge_half
    have hK_le_N : (K : ℝ) ≤ (N : ℝ) :=
      hK_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (show δ ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
    have hlog_lb : ∀ z : ℝ, (N : ℝ) ^ (δ / 2) ≤ z → (δ / 2) * Real.log (N : ℝ) ≤ Real.log z := by
      intro z hz
      calc (δ / 2) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (δ / 2)) := (Real.log_rpow hNpos _).symm
        _ ≤ Real.log z := Real.log_le_log (by positivity) hz
    have hsw_K : |(∑ k ∈ Finset.Icc 1 K, Λ k) - (K : ℝ)| ≤
        C_sw * (2 / δ) ^ E * (K : ℝ) / (Real.log (N : ℝ)) ^ E := by
      have h1 := hSW (K : ℝ) hK_ge_halfd hK_le_N
      rw [Nat.floor_natCast] at h1
      have h3 : ((δ / 2) * Real.log (N : ℝ)) ^ E ≤ (Real.log (K : ℝ)) ^ E :=
        Real.rpow_le_rpow (by positivity) (hlog_lb _ hK_ge_halfd) (by linarith)
      calc |(∑ k ∈ Finset.Icc 1 K, Λ k) - (K : ℝ)|
          ≤ C_sw * (K : ℝ) / (Real.log (K : ℝ)) ^ E := h1
        _ ≤ C_sw * (K : ℝ) / ((δ / 2) * Real.log (N : ℝ)) ^ E :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h3
        _ = C_sw * (2 / δ) ^ E * (K : ℝ) / (Real.log (N : ℝ)) ^ E := by
            rw [Real.mul_rpow (by positivity) hlogN_pos.le]
            have hinv : ((δ / 2) ^ E)⁻¹ = (2 / δ) ^ E := by
              rw [← Real.inv_rpow (by positivity), inv_div]
            rw [div_mul_eq_div_div, div_eq_mul_inv (C_sw * (K : ℝ)), hinv]; ring
    have hpt : ∀ m ∈ Finset.Icc 1 (N / (K + 1)),
        ‖(((moebius m : ℤ) : ℝ) : ℂ) *
          ((∑ k ∈ Finset.Icc 1 (N / m), (((Λ k - 1 : ℝ)) : ℂ)) -
           (∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ)))‖ ≤
        2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (1 / (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmhi : m ≤ N / (K + 1) := (Finset.mem_Icc.mp hm).2
      have hK1_le : K + 1 ≤ N / m := by
        have h1' : m * (K + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mp hmhi
        exact (Nat.le_div_iff_mul_le hm1).mpr (by linarith)
      have hNm_ge : (N : ℝ) ^ (δ / 2) ≤ ((N / m : ℕ) : ℝ) :=
        hK_ge_halfd.trans (by exact_mod_cast (show K ≤ N / m by omega))
      have hNm_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N m
      have hNm_le_div : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
      have hK_le_div : (K : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (by exact_mod_cast (show K ≤ N / m by omega) : (K : ℝ) ≤ ((N / m : ℕ) : ℝ)).trans hNm_le_div
      have hsw_Nm : |(∑ k ∈ Finset.Icc 1 (N / m), Λ k) - ((N / m : ℕ) : ℝ)| ≤
          C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E := by
        have h1 := hSW ((N / m : ℕ) : ℝ) hNm_ge hNm_le
        rw [Nat.floor_natCast] at h1
        have h3 : ((δ / 2) * Real.log (N : ℝ)) ^ E ≤ (Real.log ((N / m : ℕ) : ℝ)) ^ E :=
          Real.rpow_le_rpow (by positivity) (hlog_lb _ hNm_ge) (by linarith)
        calc |(∑ k ∈ Finset.Icc 1 (N / m), Λ k) - ((N / m : ℕ) : ℝ)|
            ≤ C_sw * ((N / m : ℕ) : ℝ) / (Real.log ((N / m : ℕ) : ℝ)) ^ E := h1
          _ ≤ C_sw * ((N : ℝ) / (m : ℝ)) / ((δ / 2) * Real.log (N : ℝ)) ^ E :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNm_le_div hCsw.le)
                (by positivity) h3
          _ = C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E := by
              rw [Real.mul_rpow (by positivity) hlogN_pos.le]
              have hinv : ((δ / 2) ^ E)⁻¹ = (2 / δ) ^ E := by
                rw [← Real.inv_rpow (by positivity), inv_div]
              rw [div_mul_eq_div_div, div_eq_mul_inv (C_sw * ((N : ℝ) / (m : ℝ))), hinv]; ring
      have hmu1 : ‖(((moebius m : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hmu1).trans ?_
      refine (norm_sub_le _ _).trans ?_
      rw [hpsi_sub, hpsi_sub]
      have hsw_K' : |(∑ k ∈ Finset.Icc 1 K, Λ k) - (K : ℝ)| ≤
          C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E :=
        hsw_K.trans (by gcongr)
      calc |(∑ k ∈ Finset.Icc 1 (N / m), Λ k) - ((N / m : ℕ) : ℝ)| +
            |(∑ k ∈ Finset.Icc 1 K, Λ k) - (K : ℝ)|
          ≤ C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E +
            C_sw * (2 / δ) ^ E * ((N : ℝ) / (m : ℝ)) / (Real.log (N : ℝ)) ^ E := add_le_add hsw_Nm hsw_K'
        _ = 2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (1 / (m : ℝ)) := by ring
    have hH_le : ∑ m ∈ Finset.Icc 1 (N / (K + 1)), (1 / (m : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      have h1 : ∑ m ∈ Finset.Icc 1 (N / (K + 1)), (1 / (m : ℝ)) = (harmonic (N / (K + 1)) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      rw [h1]
      exact (harmonic_le_one_add_log _).trans (by
        have hle : Real.log ((N / (K + 1) : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
          by_cases h0 : N / (K + 1) = 0
          · simp [h0]; linarith
          · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
              (by exact_mod_cast Nat.div_le_self N (K + 1))
        linarith)
    have hpowE : (Real.log (N : ℝ)) ^ E = (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) := by
      conv_lhs => rw [show E = (E - 1) + 1 by ring]
      rw [Real.rpow_add hlogN_pos, Real.rpow_one]
    calc ‖∑ m ∈ Finset.Icc 1 (N / (K + 1)), (((moebius m : ℤ) : ℝ) : ℂ) *
            ((∑ k ∈ Finset.Icc 1 (N / m), (((Λ k - 1 : ℝ)) : ℂ)) -
             (∑ k ∈ Finset.Icc 1 K, (((Λ k - 1 : ℝ)) : ℂ)))‖
        ≤ ∑ m ∈ Finset.Icc 1 (N / (K + 1)),
            2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (1 / (m : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = 2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E *
            ∑ m ∈ Finset.Icc 1 (N / (K + 1)), (1 / (m : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 2 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ E * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hH_le (by positivity)
      _ = 4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by
          rw [hpowE]; field_simp [hlogN_pos.ne', ne_of_gt (Real.rpow_pos_of_pos hlogN_pos (E - 1))]; ring
      _ ≤ 4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  -- Partial summation on LHS
  have habel := sum_mul_log_abel (fun n => (((moebius n : ℤ) : ℝ) : ℂ)) N (by omega)
  have hSN_eq : S N * (Real.log (N : ℝ) : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, (((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) +
      ∑ n ∈ Finset.Icc 1 (N - 1), S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ) := by
    dsimp only [S]
    linear_combination -habel
  have hlog_step : ∀ n : ℕ, 1 ≤ n →
      0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div (by positivity) hnpos.ne']; congr 1; push_cast; field_simp [hnpos.ne']
    rw [hdiv]
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    exact ⟨Real.log_nonneg (by linarith),
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; rfl)⟩
  have hRem : ‖∑ n ∈ Finset.Icc 1 (N - 1),
        S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖ ≤
      (N : ℝ) ^ (1 - δ) + U * (N : ℝ) := by
    have hM_le_fl : M ≤ ⌊(N : ℝ) ^ (1 - δ)⌋₊ := min_le_right _ _
    calc ‖∑ n ∈ Finset.Icc 1 (N - 1),
            S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
            ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖ := norm_sum_le _ _
      _ = (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n < M),
            ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖) +
          (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M)),
            ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (fun n => n < M) _).symm
      _ ≤ (N : ℝ) ^ (1 - δ) + U * (N : ℝ) := by
          refine add_le_add ?_ ?_
          · have hsub : (Finset.Icc 1 (N - 1)).filter (fun n => n < M) ⊆ Finset.Icc 1 M := by
              intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
            calc ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n < M),
                    ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖
                ≤ ∑ _n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n < M), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
                  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
                  have hl := hlog_step n hn1
                  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl.1]
                  calc ‖S n‖ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
                      ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul (hS_triv n) hl.2 hl.1 (Nat.cast_nonneg n)
                    _ = 1 := by field_simp [hnpos.ne']
              _ ≤ (M : ℝ) := by
                  have hc := Finset.card_le_card hsub
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hc2 : M = (Finset.Icc 1 M).card := by simp [Nat.card_Icc]
                  exact_mod_cast (hc.trans_eq hc2.symm)
              _ ≤ (⌊(N : ℝ) ^ (1 - δ)⌋₊ : ℝ) := by exact_mod_cast hM_le_fl
              _ ≤ (N : ℝ) ^ (1 - δ) := Nat.floor_le (by positivity)
          · calc ∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M)),
                    ‖S n * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) : ℂ)‖
                ≤ ∑ _n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M)), U := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  obtain ⟨hI, hge⟩ := Finset.mem_filter.mp hn
                  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
                  have hnN : n ≤ N := le_trans (Finset.mem_Icc.mp hI).2 (Nat.sub_le N 1)
                  have hnM : n ∈ Finset.Icc M N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
                  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
                  have hl := hlog_step n hn1
                  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl.1]
                  calc ‖S n‖ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
                      ≤ (U * (n : ℝ)) * (1 / (n : ℝ)) :=
                        mul_le_mul (hS_le_U n hnM) hl.2 hl.1 (by positivity)
                    _ = U := by field_simp [hnpos.ne']
              _ ≤ (N : ℝ) * U := by
                  have hc : ((Finset.Icc 1 (N - 1)).filter (fun n => ¬(n < M))).card ≤ N := by
                    have h1 := Finset.card_le_card (Finset.filter_subset (fun n => ¬(n < M)) (Finset.Icc 1 (N - 1)))
                    simp only [Nat.card_Icc] at h1; omega
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hU_nn
              _ = U * (N : ℝ) := by ring
  have hlogsum_le : ‖∑ n ∈ Finset.Icc 1 N,
        (((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)‖ ≤
      1 + (3 * δ + 1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) +
      4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) := by
    have hrew : (∑ n ∈ Finset.Icc 1 N, (((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) =
        -(1 : ℂ) - (-(∑ n ∈ Finset.Icc 1 N, (((moebius n : ℤ) : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) - 1) := by
      ring
    rw [hrew, hconv_sum]
    refine (norm_sub_le (-(1 : ℂ)) _).trans ?_
    rw [norm_neg, norm_one]
    have hAB := (norm_add_le _ _).trans (add_le_add hPartA hPartB)
    linarith
  have h1d_le : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by
    have hsplit : (N : ℝ) ^ (1 - δ) = (N : ℝ) * (N : ℝ) ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
    rw [hsplit]
    have hpow' : (N : ℝ) ^ (-δ) ≤ 1 / (Real.log (N : ℝ)) ^ (E - 1) := by
      rwa [Real.rpow_neg hlogN_pos.le, ← one_div] at hNpow
    calc (N : ℝ) * (N : ℝ) ^ (-δ)
        ≤ (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ (E - 1)) :=
          mul_le_mul_of_nonneg_left hpow' hNpos.le
      _ = (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by ring
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) := by ring
  have hone_le : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) :=
    (Real.one_le_rpow hN1 (by linarith : (0 : ℝ) ≤ 1 - δ)).trans h1d_le
  have hUterm : U * (N : ℝ) = (1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) := by
    field_simp [hlogN_pos.ne']
  have hnorm_lhs : ‖S N * (Real.log (N : ℝ) : ℂ)‖ = ‖S N‖ * Real.log (N : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogN_pos]
  have hSN_bound : ‖S N‖ * Real.log (N : ℝ) ≤
      (3 * δ + 2 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) +
      (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ) * Real.log (N : ℝ) := by
    rw [← hnorm_lhs, hSN_eq]
    refine (norm_add_le _ _).trans ((add_le_add hlogsum_le hRem).trans ?_)
    have halg : 4 * C_sw * (2 / δ) ^ E * (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) * Real.log (N : ℝ) +
        (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) +
        (N : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ (E - 1) =
        (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ) * Real.log (N : ℝ) := by
      ring
    have halg2 : (3 * δ + 1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) +
        (1 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) =
        (3 * δ + 2 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) := by ring
    linarith [h1d_le, hone_le, hUterm, halg, halg2]
  have hcoeff_half : 3 * δ + 2 / Real.log (N : ℝ) ≤ 1 / 2 := by
    have h1 : 2 / Real.log (N : ℝ) ≤ 2 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hNlog
    linarith
  have hFN : F N = ‖S N‖ / (N : ℝ) := by dsimp only [F]; rw [if_neg (by omega), hS_norm_eq]
  rw [hFN, div_le_iff₀ hNpos]
  have hdiv : ‖S N‖ ≤ (1 / 2 : ℝ) * U * (N : ℝ) +
      (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ) := by
    have h1 : ‖S N‖ * Real.log (N : ℝ) ≤
        ((1 / 2 : ℝ) * U * (N : ℝ) +
          (4 * C_sw * (2 / δ) ^ E + 2) / (Real.log (N : ℝ)) ^ (E - 1) * (N : ℝ)) * Real.log (N : ℝ) := by
      refine hSN_bound.trans ?_
      have hUmono : (3 * δ + 2 / Real.log (N : ℝ)) * U * (N : ℝ) * Real.log (N : ℝ) ≤
          (1 / 2 : ℝ) * U * (N : ℝ) * Real.log (N : ℝ) := by gcongr
      linarith
    exact le_of_mul_le_mul_right h1 hlogN_pos
  linarith

/-- Calibration of the contraction iteration count `k` and step parameter `δ`. -/
theorem contraction_iter_params {A : ℝ} (hA : 0 < A) :
    let δ : ℝ := 1 / (32 * (A + 2))
    ∃ L₀ : ℝ, 16 ≤ L₀ ∧
      ∀ x : ℝ, L₀ ≤ Real.log x →
        let k : ℕ := ⌈(A + 1) * Real.log (Real.log x) / Real.log 2⌉₊
        ((1 / 2 : ℝ) ^ k ≤ (Real.log x) ^ (-A)) ∧
        (Real.log x) ^ ((1 : ℝ) / 2) ≤ ((1 - 2 * δ) ^ k) * Real.log x := by
  intro δ
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : 2 * δ ≤ 1 / 2 := by dsimp only [δ]; rw [mul_one_div, div_le_div_iff₀] <;> linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  -- Choose L₀ so that log(L₀) ≥ 2 and (1 - 2δ)^k ≥ (log x)^(-1/2)
  refine ⟨max 16 (Real.exp 4), le_max_left _ _, ?_⟩
  intro x hxL
  have hlogx_ge16 : 16 ≤ Real.log x := (le_max_left 16 _).trans hxL
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_ge4 : 4 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) ((le_max_right 16 _).trans hxL)
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  intro k
  have hk_ge : (A + 1) * Real.log (Real.log x) / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ (A + 1) * Real.log (Real.log x) / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  constructor
  · -- (1/2)^k ≤ (log x)^(-A)
    have h1 : (Real.log x) ^ A ≤ (2 : ℝ) ^ k := by
      have hlog : Real.log ((Real.log x) ^ A) ≤ Real.log ((2 : ℝ) ^ k) := by
        rw [Real.log_rpow hlogx_pos, Real.log_pow]
        have hmul : (A + 1) * Real.log (Real.log x) ≤ (k : ℝ) * Real.log 2 :=
          (div_le_iff₀ hlog2).mp hk_ge
        nlinarith
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hlogx_pos A) (by positivity)).mp hlog
    rw [one_div, inv_pow, Real.rpow_neg hlogx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlogx_pos A) h1
  · -- (1 - 2δ)^k * log x ≥ (log x)^(1/2) <==> (1 - 2δ)^k ≥ (log x)^(-1/2)
    have h12d_pos : 0 < 1 - 2 * δ := by linarith
    have hlog_12d : -4 * δ ≤ Real.log (1 - 2 * δ) := by
      -- For 0 < t ≤ 1/2, log(1 - t) = -log(1 + t/(1-t)) ≥ -t/(1-t) ≥ -2t
      have h1 : 1 - 2 * δ = (1 + 2 * δ / (1 - 2 * δ))⁻¹ := by
        field_simp [h12d_pos.ne']; ring
      rw [h1, Real.log_inv]
      have h2 : Real.log (1 + 2 * δ / (1 - 2 * δ)) ≤ 2 * δ / (1 - 2 * δ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by ring_nf; rfl)
      have h3 : 2 * δ / (1 - 2 * δ) ≤ 4 * δ := by
        rw [div_le_iff₀ h12d_pos]; nlinarith
      linarith
    have hpow_ge : (Real.log x) ^ (-(1 / 2 : ℝ)) ≤ (1 - 2 * δ) ^ k := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hlogx_pos _) (pow_pos h12d_pos k),
        Real.log_rpow hlogx_pos, Real.log_pow]
      have h4dk : 4 * δ * (k : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log x) := by
        have hstep1 : 4 * δ * ((A + 1) * Real.log (Real.log x) / Real.log 2) ≤
            (1 / 4 : ℝ) * Real.log (Real.log x) := by
          have h1 : 4 * δ * (A + 1) / Real.log 2 ≤ 1 / 4 := by
            dsimp only [δ]
            have hA2 : (0 : ℝ) < 32 * (A + 2) := by positivity
            rw [div_le_iff₀ hlog2]
            have hnum : 4 * (1 / (32 * (A + 2))) * (A + 1) ≤ 1 / 8 := by
              rw [show 4 * (1 / (32 * (A + 2))) * (A + 1) = (A + 1) / (8 * (A + 2)) by
                field_simp; ring]
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            nlinarith
          calc 4 * δ * ((A + 1) * Real.log (Real.log x) / Real.log 2)
              = (4 * δ * (A + 1) / Real.log 2) * Real.log (Real.log x) := by ring
            _ ≤ (1 / 4 : ℝ) * Real.log (Real.log x) :=
                mul_le_mul_of_nonneg_right h1 hll_pos.le
        have hstep2 : 4 * δ ≤ (1 / 4 : ℝ) * Real.log (Real.log x) := by
          have : 4 * δ ≤ 1 := by linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left hk_le (show 0 ≤ 4 * δ by positivity)
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hlog_12d (Nat.cast_nonneg k)
      linarith
    calc (Real.log x) ^ ((1 : ℝ) / 2)
        = (Real.log x) ^ (-(1 / 2 : ℝ)) * Real.log x := by
          conv_rhs => rhs; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add hlogx_pos]
          congr 1; norm_num
      _ ≤ (1 - 2 * δ) ^ k * Real.log x :=
          mul_le_mul_of_nonneg_right hpow_ge hlogx_pos.le


end
end Bfi47
