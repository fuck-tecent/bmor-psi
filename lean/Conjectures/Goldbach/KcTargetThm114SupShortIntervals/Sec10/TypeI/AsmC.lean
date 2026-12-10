import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Block (c), assembly lemmas, part C (owner KTc): crude bounds for the singular series,
`0 ≤ S(N) ≤ 2e (L + 2)` and `0 ≤ S_a(N) ≤ 2^ω(a) S(N)`. -/

namespace KcSec10.TypeI

open Finset

/-- `∏_{n ≤ K} h(n) = K - 1` (telescoping). -/
theorem prod_tele (K : ℕ) (hK : 2 ≤ K) :
    ∏ n ∈ Icc 1 K, (if 2 < n then ((n : ℝ) - 1) / ((n : ℝ) - 2) else 1) = (K : ℝ) - 1 := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide]
    norm_num
  | succ K hK ih =>
    rw [prod_Icc_succ_top (by omega), ih, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have h1 : (K : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [show ((K + 1 : ℕ) : ℝ) - 1 = K by push_cast; ring,
      show ((K + 1 : ℕ) : ℝ) - 2 = K - 1 by push_cast; ring]
    field_simp

theorem tprod_factor_mem :
    0 ≤ (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ∧
    (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
  have hf : ∀ p : ℕ, 0 ≤ (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else (1 : ℝ)) ∧
      (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else (1 : ℝ)) ≤ 1 := by
    intro p
    split_ifs with h
    · have : (2 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ p := by exact_mod_cast h.2
        linarith
      have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have h0 : 0 < 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      have h5 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      constructor <;> linarith
    · norm_num
  refine ⟨tprod_nonneg fun p => (hf p).1, tprod_le_of_prod_le' le_rfl fun s => ?_⟩
  exact Finset.prod_le_one₀ (fun p _ => (hf p).1) (fun p _ => (hf p).2)

/-- `∏_{p ∣ N, p > 2} (p-1)/(p-2) ≤ e (L + 2)`. -/
theorem primeFactors_prod_le (N : ℕ) (hN : 3 ≤ N) :
    0 ≤ (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ∧
    (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      Real.exp 1 * (Real.log (N : ℝ) + 2) := by
  set L := Real.log (N : ℝ) with hL
  set f : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 with hfdef
  have hf1 : ∀ p : ℕ, 1 ≤ f p := by
    intro p
    simp only [hfdef]
    split_ifs with h
    · have h2 : (0 : ℝ) < (p : ℝ) - 2 := by
        have : (3 : ℝ) ≤ p := by exact_mod_cast h
        linarith
      rw [le_div_iff₀ h2]; linarith
    · exact le_rfl
  have hf0 : ∀ p, 0 ≤ f p := fun p => le_trans zero_le_one (hf1 p)
  refine ⟨prod_nonneg fun p _ => hf0 p, ?_⟩
  have hN1 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : Real.exp 1 ≤ N := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) this
  set K : ℕ := ⌊L⌋₊ + 3 with hK
  have hKL : L + 2 < (K : ℝ) := by
    have := Nat.lt_floor_add_one L
    push_cast [hK]; linarith
  have hKL' : (K : ℝ) ≤ L + 3 := by
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ L)
    push_cast [hK]; linarith
  rw [← prod_filter_mul_prod_filter_not N.primeFactors (fun p => p ≤ K)]
  -- small primes
  have hsmall : ∏ p ∈ N.primeFactors.filter (fun p => p ≤ K), f p ≤ (K : ℝ) - 1 := by
    have hsub : N.primeFactors.filter (fun p => p ≤ K) ⊆ Icc 1 K := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp1).one_lt.le, hp2⟩
    calc ∏ p ∈ N.primeFactors.filter (fun p => p ≤ K), f p
        = ∏ n ∈ Icc 1 K, (if n ∈ N.primeFactors.filter (fun p => p ≤ K) then f n else 1) := by
          rw [prod_ite_mem, inter_eq_right.mpr hsub]
      _ ≤ ∏ n ∈ Icc 1 K, f n := by
          refine prod_le_prod₀ (fun n _ => by split_ifs <;> [exact hf0 n; exact zero_le_one])
            (fun n _ => by split_ifs <;> [exact le_rfl; exact hf1 n])
      _ = (K : ℝ) - 1 := prod_tele K (by omega)
  -- large primes
  have hlarge : ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ≤ K), f p ≤ Real.exp 1 := by
    set s := N.primeFactors.filter (fun p => ¬ p ≤ K)
    have hLpos : 0 < L := by linarith
    have hfac : ∀ p ∈ s, f p ≤ 1 + 1 / L := by
      intro p hp
      have hpK : K < p := not_le.mp (mem_filter.mp hp).2
      have hp2 : 2 < p := by omega
      have hpr : L + 2 < (p : ℝ) := lt_trans hKL (by exact_mod_cast hpK)
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      simp only [hfdef, ite_eq_left_of_eq_true _ _ (eq_true hp2)]
      rw [div_le_iff₀ h2]
      have : (p : ℝ) - 1 = ((p : ℝ) - 2) + 1 := by ring
      rw [this, add_mul, one_mul]
      have : 1 ≤ 1 / L * ((p : ℝ) - 2) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hLpos]; linarith
      linarith
    have hcard : (s.card : ℝ) ≤ L := by
      have hpow : (K : ℝ) ^ s.card ≤ N := by
        have h1 : (K : ℝ) ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
          rw [← prod_const]
          exact prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => by exact_mod_cast (not_le.mp (mem_filter.mp hp).2).le)
        have h2 : (∏ p ∈ s, p) ∣ N := by
          refine dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) ?_
          exact Nat.prod_primeFactors_dvd N
        have h3 : (∏ p ∈ s, p) ≤ N := Nat.le_of_dvd (by omega) h2
        calc (K : ℝ) ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := h1
          _ = ((∏ p ∈ s, p : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ N := by exact_mod_cast h3
      have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast (show 3 ≤ K by omega)
      have hlogK : 1 ≤ Real.log K := by
        have : Real.exp 1 ≤ K := by have := Real.exp_one_lt_d9; linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log K := Real.log_le_log (Real.exp_pos 1) this
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at this
      nlinarith
    calc ∏ p ∈ s, f p ≤ ∏ p ∈ s, (1 + 1 / L) := prod_le_prod₀ (fun p _ => hf0 p) hfac
      _ = (1 + 1 / L) ^ s.card := prod_const _
      _ ≤ (Real.exp (1 / L)) ^ s.card := by
          gcongr; linarith [Real.add_one_le_exp (1 / L)]
      _ = Real.exp (s.card / L) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp 1 := by
          gcongr; rw [div_le_one hLpos]; exact hcard
  calc (∏ p ∈ N.primeFactors.filter (fun p => p ≤ K), f p) *
        ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ≤ K), f p
      ≤ ((K : ℝ) - 1) * Real.exp 1 :=
        mul_le_mul hsmall hlarge (prod_nonneg fun p _ => hf0 p) (by linarith)
    _ ≤ Real.exp 1 * (L + 2) := by nlinarith [Real.exp_pos 1]

theorem sing_bounds (N : ℕ) (hN : 3 ≤ N) :
    0 ≤ KcThm114.Sing N ∧ KcThm114.Sing N ≤ 2 * Real.exp 1 * (Real.log (N : ℝ) + 2) := by
  obtain ⟨t0, t1⟩ := tprod_factor_mem
  obtain ⟨p0, p1⟩ := primeFactors_prod_le N hN
  unfold KcThm114.Sing
  refine ⟨by positivity, ?_⟩
  calc 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ 2 * 1 * (Real.exp 1 * (Real.log (N : ℝ) + 2)) := by gcongr
    _ = 2 * Real.exp 1 * (Real.log (N : ℝ) + 2) := by ring

theorem sa_bounds (N a : ℕ) (hN : 3 ≤ N) :
    0 ≤ KcThm114.Sa N a ∧ KcThm114.Sa N a ≤ 2 ^ a.primeFactors.card * KcThm114.Sing N := by
  obtain ⟨s0, _⟩ := sing_bounds N hN
  have hfac : ∀ p ∈ a.primeFactors, 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) ∧
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    rcases Nat.eq_or_lt_of_le hp2 with h | h
    · subst h; norm_num
    · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      refine ⟨div_nonneg (by linarith) h2.le, ?_⟩
      rw [div_le_iff₀ h2]; linarith
  unfold KcThm114.Sa
  refine ⟨mul_nonneg s0 (prod_nonneg fun p hp => (hfac p hp).1), ?_⟩
  rw [mul_comm]
  gcongr
  calc ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ∏ p ∈ a.primeFactors, (2 : ℝ) :=
        prod_le_prod₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
    _ = 2 ^ a.primeFactors.card := prod_const _

end KcSec10.TypeI
