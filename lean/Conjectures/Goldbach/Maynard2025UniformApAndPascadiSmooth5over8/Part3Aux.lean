import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SmoothGrh

namespace MaynardPascadi

open Complex Finset ArithmeticFunction
open scoped BigOperators Classical

/-! ### 1. Elementary harmonic, divisor, and totient sum bounds -/

/-- Harmonic sum bound `∑_{k=1}^N 1/k ≤ log N + 1`. -/
theorem sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hratio_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
      have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
      have hEq : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith)]
        ring
      linarith
    linarith

/-- Convergent `1/k²` finite sum bound `∑_{k=1}^N 1/k² ≤ 2`. -/
theorem sum_inv_sq_Icc_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  have haux : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ r hr ihr =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
            1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hr_pos.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)]
          ring
        rw [h1]
        apply div_le_div_of_nonneg_left zero_le_one (mul_pos hr_pos hr1_pos)
        push_cast
        nlinarith
      linarith
  rcases N with _ | m
  · simp
  · have h1 := haux (m + 1) (by omega)
    have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Submultiplicativity of the divisor count `τ(a * b) ≤ τ(a) * τ(b)`. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd.1
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩, Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

theorem filter_dvd_Icc_eq_image (M d : ℕ) (hd : 1 ≤ d) :
    (Finset.Icc 1 M).filter (fun m => d ∣ m) = (Finset.Icc 1 (M / d)).image (fun k => d * k) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hm1, hmM⟩, k, rfl⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this; omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · have := (Nat.le_div_iff_mul_le (by omega)).mp hkM
      linarith

/-- Swapping sums over `(m, d)` with `d ∣ m` and `1 ≤ m ≤ M`. -/
theorem sum_Icc_divisors_eq (M : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors, f d (m / d) =
      ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d), f d k := by
  trans ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if d ∣ m then f d (m / d) else 0)
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hmM⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, filter_dvd_Icc_eq_image M d hd1]
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.mul_div_cancel_left k (by omega)]

/-- Divisor sum bound `∑_{m=1}^M τ(m) ≤ M * (log M + 1)`. -/
theorem sum_card_divisors_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ) := by
    have h0 := sum_Icc_divisors_eq M (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at h0
    exact h0
  rw [h1]
  calc ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, (M : ℝ) / (d : ℝ) := Finset.sum_le_sum fun d _ => Nat.cast_div_le
    _ = (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le M hM) (Nat.cast_nonneg M)

/-- Weighted divisor sum `∑_{m=1}^M τ(m)/m ≤ (log M + 1)^2`. -/
theorem sum_card_divisors_div_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / (m : ℝ) ≤ (Real.log (M : ℝ) + 1) ^ 2 := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / (m : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d), (1 : ℝ) / ((d : ℝ) * (k : ℝ)) := by
    have h0 := sum_Icc_divisors_eq M (fun d k => (1 : ℝ) / ((d : ℝ) * (k : ℝ)))
    rw [← h0]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hEq : ∑ d ∈ m.divisors, (1 : ℝ) / ((d : ℝ) * ((m / d : ℕ) : ℝ)) =
        ∑ _d ∈ m.divisors, (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hcast : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdm
      rw [hcast]
    rw [hEq, Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1]
  have hle : ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d), (1 : ℝ) / ((d : ℝ) * (k : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 (M / d) ⊆ Finset.Icc 1 M :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self M d)
    calc ∑ k ∈ Finset.Icc 1 (M / d), (1 : ℝ) / ((d : ℝ) * (k : ℝ))
        = ∑ k ∈ Finset.Icc 1 (M / d), ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) * (1 / (k : ℝ)) := rfl
  have hS := sum_inv_Icc_le M hM
  have hS_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc _ ≤ (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) := hle
    _ ≤ (Real.log (M : ℝ) + 1) * (Real.log (M : ℝ) + 1) := mul_le_mul hS hS hS_nn (by linarith)
    _ = (Real.log (M : ℝ) + 1) ^ 2 := (sq _).symm

/-- Convergent weighted divisor sum `∑_{m=1}^M τ(m)/m² ≤ 4`. -/
theorem sum_card_divisors_div_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / ((m : ℝ) ^ 2) ≤ 4 := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) / ((m : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d),
        ((1 : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
    have h0 := sum_Icc_divisors_eq M (fun d k => ((1 : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / ((k : ℝ) ^ 2)))
    rw [← h0]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hEq : ∑ d ∈ m.divisors, ((1 : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / (((m / d : ℕ) : ℝ) ^ 2)) =
        ∑ _d ∈ m.divisors, (1 : ℝ) / ((m : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hcast : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdm
      rw [← hcast]; ring
    rw [hEq, Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1]
  have hle : ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d),
        ((1 : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / ((k : ℝ) ^ 2)) ≤
      (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2)) *
        (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_le_self M d)) (fun _ _ _ => by positivity)
  have hS := sum_inv_sq_Icc_le M
  have hS_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc _ ≤ (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2)) *
            (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ 2)) := hle
    _ ≤ 2 * 2 := mul_le_mul hS hS hS_nn (by norm_num)
    _ = 4 := by norm_num

/-- Second moment of the divisor function `∑_{m=1}^M τ(m)² ≤ M * (log M + 1)³`. -/
theorem sum_card_divisors_sq_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3 := by
  have hstep1 : ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors, (d.divisors.card : ℝ) * ((m / d).divisors.card : ℝ) := by
    refine Finset.sum_le_sum fun m _ => ?_
    rw [sq, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hmul := card_divisors_mul_le d (m / d)
    rw [hdm] at hmul
    exact_mod_cast hmul
  rw [sum_Icc_divisors_eq M (fun d k => (d.divisors.card : ℝ) * (k.divisors.card : ℝ))] at hstep1
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hstep2 : ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (M / d),
        (d.divisors.card : ℝ) * (k.divisors.card : ℝ) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) * ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
    have hMd1 : 1 ≤ M / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [← Finset.mul_sum]
    have hinner := sum_card_divisors_Icc_le (M / d) hMd1
    have hlog_le : Real.log ((M / d : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < M / d by omega))
        (by exact_mod_cast Nat.div_le_self M d)
    have hMd_le : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc (d.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 (M / d), (k.divisors.card : ℝ)
        ≤ (d.divisors.card : ℝ) * (((M / d : ℕ) : ℝ) * (Real.log ((M / d : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
      _ ≤ (d.divisors.card : ℝ) * (((M : ℝ) / (d : ℝ)) * (Real.log (M : ℝ) + 1)) := by
          gcongr
      _ = (M : ℝ) * (Real.log (M : ℝ) + 1) * ((d.divisors.card : ℝ) / (d : ℝ)) := by ring
  calc ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2)
      ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) * ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) / (d : ℝ) :=
        hstep1.trans hstep2
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) * (Real.log (M : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_div_le M hM) (by positivity)
    _ = (M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3 := by ring

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self p S)
    have hS : ∀ r ∈ S, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ S, r) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun r hr => (hS r hr).ne_zero
    rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hprod_ne,
      hp.primeFactors, ih hS]
    simp

/-- Upper bound `q / φ(q) ≤ ∑_{d ∣ q} τ(d) / d`. -/
theorem div_totient_le_sum_divisors (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ ∑ d ∈ q.divisors, (d.divisors.card : ℝ) / (d : ℝ) := by
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hmul : (q.totient : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have hnat := Nat.totient_mul_prod_primeFactors q
    have hcast : ((q.totient : ℕ) : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
        (q : ℝ) * ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) hnat
    rw [hcast]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    exact Nat.cast_sub hp1
  have hprod_sub_ne : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hratio : (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' hprod_sub_ne]
    linarith
  rw [hratio]
  have hstep1 : ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ p ∈ q.primeFactors, (1 + 2 / (p : ℝ)) := by
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤ ∏ p ∈ S, (1 + 2 / (p : ℝ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ih =>
        intro hS
        have hp : p.Prime := hS p (Finset.mem_insert_self p s)
        have hs : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hle_p : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
          have h1 : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
            field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
          have h2 : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp2
          linarith
        rw [Finset.prod_insert hps, Finset.prod_insert hps]
        refine mul_le_mul hle_p (ih hs) ?_ (by positivity)
        exact Finset.prod_nonneg fun r hr => by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hs r hr).two_le
          exact div_nonneg (by linarith) (by linarith)
    exact hgen q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_one_add] at hstep1
  refine hstep1.trans ?_
  have hT_primes : ∀ T ∈ q.primeFactors.powerset, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  have hterm : ∀ T ∈ q.primeFactors.powerset,
      (∏ p ∈ T, (2 : ℝ) / (p : ℝ)) ≤
        (((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
    intro T hT
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := by
      have : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT_primes T hT p hp).pos
      exact_mod_cast this
    have hlhs : (∏ p ∈ T, (2 : ℝ) / (p : ℝ)) = ((2 ^ T.card : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
    rw [hlhs]
    refine div_le_div_of_nonneg_right ?_ hprod_pos.le
    have hsub : T.powerset.image (fun U => ∏ p ∈ U, p) ⊆ (∏ p ∈ T, p).divisors := by
      intro d hd
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
      refine Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset U T id (Finset.mem_powerset.mp hU), ?_⟩
      exact (Finset.prod_pos fun p hp => (hT_primes T hT p hp).pos).ne'
    have hinj : Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) (T.powerset : Set (Finset ℕ)) := by
      intro U hU V hV hEq
      dsimp only at hEq
      have hU' := primeFactors_prod_primes (fun p hp => hT_primes T hT p (Finset.mem_powerset.mp hU hp))
      have hV' := primeFactors_prod_primes (fun p hp => hT_primes T hT p (Finset.mem_powerset.mp hV hp))
      rw [← hU', ← hV', hEq]
    have hcard : 2 ^ T.card ≤ (∏ p ∈ T, p).divisors.card := by
      calc 2 ^ T.card = T.powerset.card := (Finset.card_powerset T).symm
        _ = (T.powerset.image (fun U => ∏ p ∈ U, p)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (∏ p ∈ T, p).divisors.card := Finset.card_le_card hsub
    exact_mod_cast hcard
  calc ∑ T ∈ q.primeFactors.powerset, ∏ p ∈ T, (2 : ℝ) / (p : ℝ)
      ≤ ∑ T ∈ q.primeFactors.powerset, (((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ q.primeFactors.powerset.image (fun T => ∏ p ∈ T, p),
          (d.divisors.card : ℝ) / (d : ℝ) := by
        symm
        refine Finset.sum_image fun U hU V hV hEq => ?_
        have hU' := primeFactors_prod_primes (hT_primes U hU)
        have hV' := primeFactors_prod_primes (hT_primes V hV)
        rw [← hU', ← hV', hEq]
    _ ≤ ∑ d ∈ q.divisors, (d.divisors.card : ℝ) / (d : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro d hd
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        exact (Finset.prod_dvd_prod_of_subset T q.primeFactors id (Finset.mem_powerset.mp hT)).trans
          (Nat.prod_primeFactors_dvd q)

/-- Inverse totient sum bound `∑_{q=1}^Q 1/φ(q) ≤ 4 * (log Q + 1)`. -/
theorem sum_inv_totient_Icc_le (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient q : ℝ) ≤ 4 * (Real.log (Q : ℝ) + 1) := by
  have hstep1 : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient q : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
        ((d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / (((q / d : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have h1 := div_totient_le_sum_divisors q hq1
    have h2 : (1 : ℝ) / (Nat.totient q : ℝ) = ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [h2]
    calc ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
        ≤ (∑ d ∈ q.divisors, (d.divisors.card : ℝ) / (d : ℝ)) / (q : ℝ) :=
          div_le_div_of_nonneg_right h1 hq_pos.le
      _ = ∑ d ∈ q.divisors, ((d.divisors.card : ℝ) / (d : ℝ)) / (q : ℝ) := Finset.sum_div _ _ _
      _ = ∑ d ∈ q.divisors, ((d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / ((q / d : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hcast : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hdq
          rw [← hcast]; ring
  rw [sum_Icc_divisors_eq Q (fun d k => ((d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / (k : ℝ)))] at hstep1
  have hstep2 : ∑ d ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (Q / d),
        ((d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / (k : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * (Real.log (Q : ℝ) + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← Finset.mul_sum]
    have hsub : Finset.Icc 1 (Q / d) ⊆ Finset.Icc 1 Q :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self Q d)
    have hsum_k : ∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (k : ℝ) ≤ Real.log (Q : ℝ) + 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_Icc_le Q hQ)
    exact mul_le_mul_of_nonneg_left hsum_k (by positivity)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ); linarith
  calc _ ≤ (∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / ((d : ℝ) ^ 2)) * (Real.log (Q : ℝ) + 1) :=
        hstep1.trans hstep2
    _ ≤ 4 * (Real.log (Q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (sum_card_divisors_div_sq_le Q) hlogQ_nn

/-! ### 2. Subset AP discrepancy clearance via divisor second moment -/

/-- Bounds the `L¹` AP discrepancy of any small subset `R ⊆ [1, N]` using Cauchy-Schwarz and
    `∑ τ(m)² ≤ M (log M + 1)³`. -/
theorem ap_discrepancy_subset_bound (R : Finset ℕ) (N Q : ℕ) (a : ℤ)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : R ⊆ Finset.Icc 1 N) :
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((R.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
    (Q : ℝ) +
      Real.sqrt (2 * (R.card : ℝ)) *
        Real.sqrt (((N + a.natAbs : ℕ) : ℝ) * (Real.log ((N + a.natAbs : ℕ) : ℝ) + 1) ^ 3) +
      4 * (R.card : ℝ) * (Real.log (Q : ℝ) + 1) := by
  have htri : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((R.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
      (∑ q ∈ Finset.Icc 1 Q, ((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) +
      (∑ q ∈ Finset.Icc 1 Q, (R.card : ℝ) / (Nat.totient q : ℝ)) := by
    have h1 : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          ((R.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
        ((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
          (R.card : ℝ) / (Nat.totient q : ℝ) := by
      intro q _
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hcle : ((R.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) ≤ (R.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le R (fun n : ℕ => Nat.Coprime n q)
      have hdiv : ((R.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) ≤
          (R.card : ℝ) / (Nat.totient q : ℝ) :=
        div_le_div_of_nonneg_right hcle (Nat.cast_nonneg _)
      linarith
    calc _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
            (((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
              (R.card : ℝ) / (Nat.totient q : ℝ)) := Finset.sum_le_sum h1
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            (((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) +
              (R.card : ℝ) / (Nat.totient q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := Finset.sum_add_distrib
  have hsecond : ∑ q ∈ Finset.Icc 1 Q, (R.card : ℝ) / (Nat.totient q : ℝ) ≤
      4 * (R.card : ℝ) * (Real.log (Q : ℝ) + 1) := by
    calc ∑ q ∈ Finset.Icc 1 Q, (R.card : ℝ) / (Nat.totient q : ℝ)
        = (R.card : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (R.card : ℝ) * (4 * (Real.log (Q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_Icc_le Q hQ) (Nat.cast_nonneg _)
      _ = 4 * (R.card : ℝ) * (Real.log (Q : ℝ) + 1) := by ring
  have hswap : ∑ q ∈ Finset.Icc 1 Q, ((R.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) =
      ∑ n ∈ R, (((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) := by
    trans ∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ R, (if (q : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun q _ => by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
  set R_eq : Finset ℕ := R.filter (fun n : ℕ => (n : ℤ) = a)
  set R_ne : Finset ℕ := R.filter (fun n : ℕ => (n : ℤ) ≠ a)
  have hpart : ∑ n ∈ R, (((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) =
      (∑ n ∈ R_eq, (((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) +
      (∑ n ∈ R_ne, (((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not R (fun n : ℕ => (n : ℤ) = a)]
  have hReq_card : R_eq.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact_mod_cast (hx'.trans hy'.symm)
  have hReq_sum : ∑ n ∈ R_eq, (((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
      (Q : ℝ) := by
    calc _ ≤ ∑ _n ∈ R_eq, (Q : ℝ) := Finset.sum_le_sum fun n _ => by
            have h1 : ((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card ≤ Q := by
              simpa using Finset.card_filter_le (Finset.Icc 1 Q) _
            exact_mod_cast h1
      _ = (R_eq.card : ℝ) * (Q : ℝ) := by simp
      _ ≤ 1 * (Q : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hReq_card) (Nat.cast_nonneg _)
      _ = (Q : ℝ) := one_mul _
  set M : ℕ := N + a.natAbs
  have hM1 : 1 ≤ M := by omega
  have hRne_tau : ∑ n ∈ R_ne, (((Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤
      ∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hne : (n : ℤ) - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hn).2
    have hsub : (Finset.Icc 1 Q).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆
        (((n : ℤ) - a).natAbs).divisors := by
      intro q hq
      have hqdvd := (Finset.mem_filter.mp hq).2
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hqdvd, Int.natAbs_ne_zero.mpr hne⟩
    exact_mod_cast Finset.card_le_card hsub
  have hcs : (∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 2 ≤
      (R_ne.card : ℝ) * ∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 := by
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq R_ne (fun _ => (1 : ℝ))
      (fun n => ((((n : ℤ) - a).natAbs).divisors.card : ℝ))
    simpa using h0
  set R_pos : Finset ℕ := R_ne.filter (fun n : ℕ => a < (n : ℤ))
  set R_neg : Finset ℕ := R_ne.filter (fun n : ℕ => (n : ℤ) < a)
  have hRne_split : ∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 =
      (∑ n ∈ R_pos, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2) +
      (∑ n ∈ R_neg, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not R_ne (fun n : ℕ => a < (n : ℤ))]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [R_neg, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hnot⟩
      have hne := (Finset.mem_filter.mp hn).2
      exact ⟨hn, lt_of_le_of_ne (le_of_not_gt hnot) hne⟩
    · rintro ⟨hn, hlt⟩
      exact ⟨hn, not_lt.mpr hlt.le⟩
  have hmap_sub : ∀ S : Finset ℕ, S ⊆ R_ne →
      S.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 M := by
    intro S hS m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn_ne := Finset.mem_filter.mp (hS hn)
    have hn_Icc := Finset.mem_Icc.mp (hR hn_ne.1)
    have hpos : 1 ≤ ((n : ℤ) - a).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hn_ne.2))
    have hle : ((n : ℤ) - a).natAbs ≤ M := by
      have h1 : ((n : ℤ) - a).natAbs ≤ ((n : ℤ)).natAbs + (-a).natAbs := Int.natAbs_add_le _ _
      simp only [Int.natAbs_natCast, Int.natAbs_neg] at h1
      omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  have hpos_le : ∑ n ∈ R_pos, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) := by
    have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (R_pos : Set ℕ) := by
      intro x hx y hy hEq
      dsimp only at hEq
      have hx' : a < (x : ℤ) := (Finset.mem_filter.mp hx).2
      have hy' : a < (y : ℤ) := (Finset.mem_filter.mp hy).2
      have h1 : (x : ℤ) - a = (y : ℤ) - a := by
        have hxa : (((x : ℤ) - a).natAbs : ℤ) = (x : ℤ) - a := Int.natAbs_of_nonneg (by omega)
        have hya : (((y : ℤ) - a).natAbs : ℤ) = (y : ℤ) - a := Int.natAbs_of_nonneg (by omega)
        rw [← hxa, ← hya, hEq]
      omega
    rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 2)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hmap_sub R_pos (Finset.filter_subset _ _))
      (fun _ _ _ => sq_nonneg _)
  have hneg_le : ∑ n ∈ R_neg, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) := by
    have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (R_neg : Set ℕ) := by
      intro x hx y hy hEq
      dsimp only at hEq
      have hx' : (x : ℤ) < a := (Finset.mem_filter.mp hx).2
      have hy' : (y : ℤ) < a := (Finset.mem_filter.mp hy).2
      have h1 : a - (x : ℤ) = a - (y : ℤ) := by
        have hxa : (((x : ℤ) - a).natAbs : ℤ) = a - (x : ℤ) := by
          rw [← Int.natAbs_neg, neg_sub]
          exact Int.natAbs_of_nonneg (by omega)
        have hya : (((y : ℤ) - a).natAbs : ℤ) = a - (y : ℤ) := by
          rw [← Int.natAbs_neg, neg_sub]
          exact Int.natAbs_of_nonneg (by omega)
        rw [← hxa, ← hya, hEq]
      omega
    rw [← Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ 2)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hmap_sub R_neg (Finset.filter_subset _ _))
      (fun _ _ _ => sq_nonneg _)
  have hRne_sq : ∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 ≤
      2 * ((M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3) := by
    have hMbd := sum_card_divisors_sq_Icc_le M hM1
    linarith
  have hRne_card : (R_ne.card : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hRne_sum : ∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ≤
      Real.sqrt (2 * (R.card : ℝ)) * Real.sqrt ((M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3) := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1); linarith
    have hRHS_nn : 0 ≤ Real.sqrt (2 * (R.card : ℝ)) *
        Real.sqrt ((M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3) := by positivity
    have hsq : (∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 2 ≤
        (Real.sqrt (2 * (R.card : ℝ)) * Real.sqrt ((M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc _ ≤ (R_ne.card : ℝ) * ∑ n ∈ R_ne, ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 := hcs
        _ ≤ (R.card : ℝ) * (2 * ((M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3)) :=
            mul_le_mul hRne_card hRne_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
        _ = 2 * (R.card : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 1) ^ 3) := by ring
    exact le_of_sq_le_sq hsq hRHS_nn
  linarith

/-! ### 3. Discrete Abel summation and GRH prime interval bounds -/

/-- Discrete Abel summation bound for an antitone nonnegative weight `w` on `Icc (L + 1) U`. -/
theorem norm_sum_Icc_mul_antitone_le {L U : ℕ} (f : ℕ → ℂ) (w : ℕ → ℝ) (B : ℝ)
    (hLU : L < U) (_hB : 0 ≤ B)
    (hw_nn : ∀ n ∈ Finset.Icc (L + 1) U, 0 ≤ w n)
    (hw_anti : ∀ n, L + 1 ≤ n → n < U → w (n + 1) ≤ w n)
    (hS : ∀ t ∈ Finset.Icc (L + 1) U, ‖∑ n ∈ Finset.Icc (L + 1) t, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (L + 1) U, f n * (w n : ℂ)‖ ≤ B * w (L + 1) := by
  let S : ℕ → ℂ := fun t => ∑ n ∈ Finset.Icc (L + 1) t, f n
  have hS_L : S L = 0 := by simp [S]
  have hS_step : ∀ n, L + 1 ≤ n → f n = S n - S (n - 1) := by
    intro n hn
    have hpred : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hpred]
    simp only [S]
    rw [Finset.sum_Icc_succ_top (by omega : L + 1 ≤ (n - 1) + 1)]
    rw [← hpred]; ring
  have hparts : ∀ k : ℕ, L + 1 ≤ k →
      (∑ n ∈ Finset.Icc (L + 1) k, f n * (w n : ℂ)) =
        S k * (w k : ℂ) + ∑ n ∈ Finset.Ico (L + 1) k, S n * (((w n - w (n + 1) : ℝ) : ℂ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [S]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : L + 1 ≤ m + 1), ih,
        Finset.sum_Ico_succ_top hm, hS_step (m + 1) (by omega)]
      simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
      ring
  rw [hparts U (by omega)]
  have hS_bd : ∀ n ∈ Finset.Icc (L + 1) U, ‖S n‖ ≤ B := hS
  have hU_mem : U ∈ Finset.Icc (L + 1) U := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h1 : ‖S U * (w U : ℂ)‖ ≤ B * w U := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn U hU_mem)]
    exact mul_le_mul_of_nonneg_right (hS_bd U hU_mem) (hw_nn U hU_mem)
  have h2 : ‖∑ n ∈ Finset.Ico (L + 1) U, S n * (((w n - w (n + 1) : ℝ) : ℂ))‖ ≤
      B * (w (L + 1) - w U) := by
    have htele : ∑ n ∈ Finset.Ico (L + 1) U, (w n - w (n + 1)) = w (L + 1) - w U := by
      have haux : ∀ k : ℕ, L + 1 ≤ k →
          ∑ n ∈ Finset.Ico (L + 1) k, (w n - w (n + 1)) = w (L + 1) - w k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      exact haux U (by omega)
    calc ‖∑ n ∈ Finset.Ico (L + 1) U, S n * (((w n - w (n + 1) : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Ico (L + 1) U, ‖S n * (((w n - w (n + 1) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico (L + 1) U, B * (w n - w (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : L + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hnU : n < U := (Finset.mem_Ico.mp hn).2
          have hdiff_nn : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn1 hnU)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (hS_bd n (Finset.mem_Icc.mpr ⟨hn1, hnU.le⟩)) hdiff_nn
      _ = B * ∑ n ∈ Finset.Ico (L + 1) U, (w n - w (n + 1)) := (Finset.mul_sum _ _ _).symm
      _ = B * (w (L + 1) - w U) := by rw [htele]
  calc ‖S U * (w U : ℂ) + ∑ n ∈ Finset.Ico (L + 1) U, S n * (((w n - w (n + 1) : ℝ) : ℂ))‖
      ≤ ‖S U * (w U : ℂ)‖ + ‖∑ n ∈ Finset.Ico (L + 1) U, S n * (((w n - w (n + 1) : ℝ) : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ B * w U + B * (w (L + 1) - w U) := add_le_add h1 h2
    _ = B * w (L + 1) := by ring

/-- The count of proper prime powers `p^k ≤ U` (`k ≥ 2`) is at most `2 √U (log U + 2)`. -/
theorem card_proper_prime_powers_le (U : ℕ) (hU : 2 ≤ U) :
    (((Finset.Icc 1 U).filter (fun n : ℕ => ¬ n.Prime ∧ vonMangoldt n ≠ 0)).card : ℝ) ≤
      2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := by
  let S := (Finset.Icc 1 U).filter (fun n : ℕ => ¬ n.Prime ∧ vonMangoldt n ≠ 0)
  have hsub : S ⊆ ((Finset.Icc 2 (Nat.sqrt U)) ×ˢ (Finset.Icc 2 (Nat.log 2 U + 1))).image
      (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hnI, hn_not_p, hΛ⟩ := Finset.mem_filter.mp hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hΛ (vonMangoldt_eq_zero_iff.mpr h)
    obtain ⟨p, k, hp_prime, hk, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_prime
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | m
      · omega
      · exfalso; exact hn_not_p (by simpa using hp)
      · omega
    have hp2 : 2 ≤ p := hp.two_le
    have hpU : p ≤ Nat.sqrt U := by
      rw [Nat.le_sqrt]
      have hsq : p * p ≤ p ^ k := by
        rw [← pow_two]; exact Nat.pow_le_pow_right hp.pos hk2
      exact hsq.trans (Finset.mem_Icc.mp hnI).2
    have hkU : k ≤ Nat.log 2 U + 1 := by
      have h2k : 2 ^ k ≤ U := (Nat.pow_le_pow_left hp2 k).trans (Finset.mem_Icc.mp hnI).2
      have hlog : k ≤ Nat.log 2 U := Nat.le_log_of_pow_le (by norm_num) h2k
      omega
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpU⟩, Finset.mem_Icc.mpr ⟨hk2, hkU⟩⟩, rfl⟩
  have hcard : S.card ≤ Nat.sqrt U * (Nat.log 2 U + 1) := by
    calc S.card ≤ (((Finset.Icc 2 (Nat.sqrt U)) ×ˢ (Finset.Icc 2 (Nat.log 2 U + 1))).image
            (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 2 (Nat.sqrt U)) ×ˢ (Finset.Icc 2 (Nat.log 2 U + 1))).card :=
          Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt U)).card * (Finset.Icc 2 (Nat.log 2 U + 1)).card :=
          Finset.card_product _ _
      _ ≤ Nat.sqrt U * (Nat.log 2 U + 1) := by
          gcongr <;> simp
  have hsqrt : (Nat.sqrt U : ℝ) ≤ Real.sqrt (U : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le U
  have hlog2_le : (Nat.log 2 U : ℝ) ≤ 2 * Real.log (U : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 U) ≤ (U : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : U ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hU_nn : 0 ≤ Real.sqrt (U : ℝ) := Real.sqrt_nonneg _
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega))
  calc (S.card : ℝ) ≤ (Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) := by exact_mod_cast hcard
    _ ≤ Real.sqrt (U : ℝ) * (2 * Real.log (U : ℝ) + 1) := by
        refine mul_le_mul hsqrt (by linarith) (by positivity) hU_nn
    _ ≤ 2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := by nlinarith

set_option maxHeartbeats 800000 in
/-- GRH prime AP discrepancy on `(L, U]` (`2 ≤ L ≤ U`). -/
theorem grh_prime_Icc_ap_error :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (q b L U : ℕ), 1 ≤ q → Nat.Coprime b q → 2 ≤ L → L ≤ U →
      |(((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
        (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)| ≤
      C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
  obtain ⟨C_grh, hC_grh, hGRH⟩ :=
    Conjectures.Goldbach.GrhProgressionError (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)
  refine ⟨8 * C_grh + 16, by positivity, ?_⟩
  intro q b L U hq hb hL hLU
  by_cases hEq : L = U
  · subst hEq
    have hemp : Finset.Icc (L + 1) L = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero,
      abs_zero]
    positivity
  have hlt : L < U := lt_of_le_of_ne hLU hEq
  have hU2 : 2 ≤ U := by omega
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hUR : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU2
  have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hLlog : (1 : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ ((L + 1 : ℕ) : ℝ) := by
      have h3' : (3 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ L + 1 by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3
  have h2qU_log : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) := by
    have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (U : ℝ) := by
      have := Real.exp_one_lt_d9; nlinarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h4
  -- Compare sharp prime count with ∑ Λ(n)/log n on (L, U]
  have hprime_vs_vm : ∀ P : ℕ → Prop,
      |(((Finset.Icc (L + 1) U).filter (fun n : ℕ => n.Prime ∧ P n)).card : ℝ) -
        ∑ n ∈ (Finset.Icc (L + 1) U).filter P, vonMangoldt n / Real.log (n : ℝ)| ≤
      2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := by
    intro P
    have hsplit : ∑ n ∈ (Finset.Icc (L + 1) U).filter P, vonMangoldt n / Real.log (n : ℝ) =
        (((Finset.Icc (L + 1) U).filter (fun n : ℕ => n.Prime ∧ P n)).card : ℝ) +
        ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n : ℕ => ¬ n.Prime ∧ P n),
          vonMangoldt n / Real.log (n : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc (L + 1) U).filter P) Nat.Prime]
      congr 1
      · have hfilt : ((Finset.Icc (L + 1) U).filter P).filter Nat.Prime =
            (Finset.Icc (L + 1) U).filter (fun n : ℕ => n.Prime ∧ P n) := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hfilt]
        trans ∑ _n ∈ (Finset.Icc (L + 1) U).filter (fun n : ℕ => n.Prime ∧ P n), (1 : ℝ)
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hp : n.Prime := (Finset.mem_filter.mp hn).2.1
          rw [vonMangoldt_apply_prime hp, div_self (Real.log_pos (by exact_mod_cast hp.one_lt)).ne']
        · simp
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter]; tauto
    rw [hsplit]
    have hsub_eq : (((Finset.Icc (L + 1) U).filter (fun n : ℕ => n.Prime ∧ P n)).card : ℝ) -
        ((((Finset.Icc (L + 1) U).filter (fun n : ℕ => n.Prime ∧ P n)).card : ℝ) +
          ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n : ℕ => ¬ n.Prime ∧ P n),
            vonMangoldt n / Real.log (n : ℝ)) =
        -(∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n : ℕ => ¬ n.Prime ∧ P n),
          vonMangoldt n / Real.log (n : ℝ)) := by ring
    rw [hsub_eq, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun n hn =>
      div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; exact_mod_cast (show 1 ≤ n by omega))))]
    calc ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n : ℕ => ¬ n.Prime ∧ P n),
            vonMangoldt n / Real.log (n : ℝ)
        ≤ ∑ n ∈ (Finset.Icc 1 U).filter (fun n : ℕ => ¬ n.Prime ∧ vonMangoldt n ≠ 0), (1 : ℝ) := by
          rw [← Finset.sum_filter_of_ne (p := fun n => vonMangoldt n ≠ 0)]
          · refine (Finset.sum_le_sum fun n hn => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one))
            · have hn1 : 2 ≤ n := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
                omega
              have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
              exact (div_le_one hlog_pos).mpr vonMangoldt_le_log
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨⟨by omega, hn.1.1.2⟩, hn.1.2.1, hn.2⟩
          · intro n _ hne h0; simp [h0] at hne
      _ = (((Finset.Icc 1 U).filter (fun n : ℕ => ¬ n.Prime ∧ vonMangoldt n ≠ 0)).card : ℝ) := by simp
      _ ≤ 2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := card_proper_prime_powers_le U hU2
  -- Bound the Abel-summed weighted discrepancy
  let f : ℕ → ℂ := fun n =>
    ((((if n % q = b % q then (1 : ℝ) else 0) - 1 / (Nat.totient q : ℝ)) * vonMangoldt n : ℝ) : ℂ)
  let w : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hB_partial : ∀ t ∈ Finset.Icc (L + 1) U,
      ‖∑ n ∈ Finset.Icc (L + 1) t, f n‖ ≤
        4 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
    intro t ht
    have htL : L ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have htU : t ≤ U := (Finset.mem_Icc.mp ht).2
    have hrange_diff : ∀ g : ℕ → ℝ,
        ∑ n ∈ Finset.Icc (L + 1) t, g n =
          (∑ n ∈ Finset.range (t + 1), g n) - (∑ n ∈ Finset.range (L + 1), g n) := by
      intro g
      have h1 := Finset.sum_range_add_sum_Ico g (show L + 1 ≤ t + 1 by omega)
      have h2 : Finset.Ico (L + 1) (t + 1) = Finset.Icc (L + 1) t := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h2] at h1
      linarith
    have hre : ∑ n ∈ Finset.Icc (L + 1) t, f n =
        (((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % q = b % q), vonMangoldt n) -
            (t : ℝ) / (Nat.totient q : ℝ)) -
          ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % q = b % q), vonMangoldt n) -
            (L : ℝ) / (Nat.totient q : ℝ)) -
          (((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
              (t : ℝ) / (Nat.totient 1 : ℝ)) -
            ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
              (L : ℝ) / (Nat.totient 1 : ℝ))) / (Nat.totient q : ℝ) : ℝ) := by
      simp only [f]
      rw [← Complex.ofReal_sum]
      congr 1
      have hA : ∑ n ∈ Finset.Icc (L + 1) t,
          ((if n % q = b % q then (1 : ℝ) else 0) - 1 / (Nat.totient q : ℝ)) * vonMangoldt n =
          (∑ n ∈ Finset.Icc (L + 1) t, if n % q = b % q then vonMangoldt n else 0) -
          (1 / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc (L + 1) t, vonMangoldt n) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
      rw [hA, hrange_diff (fun n => if n % q = b % q then vonMangoldt n else 0),
        hrange_diff vonMangoldt]
      simp only [Finset.sum_filter, Nat.mod_one, ite_true, Nat.totient_one, Nat.cast_one, div_one]
      ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    have e1 := hGRH q b t (by omega) hb (by omega)
    have e2 := hGRH q b L (by omega) hb hL
    have e3 := hGRH 1 0 t (by omega) (Nat.coprime_one_right 0) (by omega)
    have e4 := hGRH 1 0 L (by omega) (Nat.coprime_one_right 0) hL
    have hmon : ∀ q' X' : ℕ, 1 ≤ q' → q' ≤ q → 2 ≤ X' → X' ≤ U →
        C_grh * Real.sqrt (X' : ℝ) * (Real.log (2 * (q' : ℝ) * (X' : ℝ))) ^ 2 ≤
          C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
      intro q' X' hq'1 hq'q hX'2 hX'U
      have harg : 2 * (q' : ℝ) * (X' : ℝ) ≤ 2 * (q : ℝ) * (U : ℝ) := by
        have hq'R : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'q
        have hX'R : (X' : ℝ) ≤ (U : ℝ) := by exact_mod_cast hX'U
        gcongr
      have hlog_nn : 0 ≤ Real.log (2 * (q' : ℝ) * (X' : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
          have : (2 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'2
          nlinarith)
      have hlog_le : Real.log (2 * (q' : ℝ) * (X' : ℝ)) ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
        Real.log_le_log (by positivity) harg
      have hsq : Real.sqrt (X' : ℝ) ≤ Real.sqrt (U : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hX'U)
      gcongr
    have b1 := e1.trans (hmon q t hq le_rfl (by omega) htU)
    have b2 := e2.trans (hmon q L hq le_rfl hL hLU)
    have b3 := e3.trans (hmon 1 t le_rfl hq (by omega) htU)
    have b4 := e4.trans (hmon 1 L le_rfl hq hL hLU)
    set B := C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hdiv_le : ∀ z : ℝ, |z / (Nat.totient q : ℝ)| ≤ |z| := fun z => by
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
      rw [abs_div, abs_of_pos hphi_pos]
      exact div_le_self (abs_nonneg z) hphi1
    have hstep1 := abs_sub_le
      (((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % q = b % q), vonMangoldt n) -
          (t : ℝ) / (Nat.totient q : ℝ)) -
        ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % q = b % q), vonMangoldt n) -
          (L : ℝ) / (Nat.totient q : ℝ)))
      0
      ((((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
            (t : ℝ) / (Nat.totient 1 : ℝ)) -
          ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
            (L : ℝ) / (Nat.totient 1 : ℝ))) / (Nat.totient q : ℝ))
    have hA1 := abs_sub
      ((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % q = b % q), vonMangoldt n) -
        (t : ℝ) / (Nat.totient q : ℝ))
      ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % q = b % q), vonMangoldt n) -
        (L : ℝ) / (Nat.totient q : ℝ))
    have hA2 := abs_sub
      ((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
        (t : ℝ) / (Nat.totient 1 : ℝ))
      ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
        (L : ℝ) / (Nat.totient 1 : ℝ))
    have hA3 := hdiv_le (((∑ n ∈ (Finset.range (t + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
        (t : ℝ) / (Nat.totient 1 : ℝ)) -
      ((∑ n ∈ (Finset.range (L + 1)).filter (fun k => k % 1 = 0 % 1), vonMangoldt n) -
        (L : ℝ) / (Nat.totient 1 : ℝ)))
    simp only [sub_zero, zero_sub, abs_neg] at hstep1
    linarith
  have habel := norm_sum_Icc_mul_antitone_le f w
    (4 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2)
    hlt (by positivity)
    (fun n hn => div_nonneg zero_le_one (Real.log_nonneg (by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega))))
    (fun n hn _ => by
      dsimp only [w]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      exact one_div_le_one_div_of_le hlog_pos (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)))
    hB_partial
  have hwL : w (L + 1) ≤ 1 := (one_div_le (by linarith) zero_lt_one).mpr (by simpa using hLlog)
  have habel_real : |(∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => n % q = b % q),
        vonMangoldt n / Real.log (n : ℝ)) -
      (∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) / (Nat.totient q : ℝ)| ≤
      4 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
    have hEq : ∑ n ∈ Finset.Icc (L + 1) U, f n * (w n : ℂ) =
        (((∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => n % q = b % q),
            vonMangoldt n / Real.log (n : ℝ)) -
          (∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
      simp only [f, w, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs] at habel
    calc _ ≤ 4 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 * w (L + 1) := habel
      _ ≤ 4 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hwL (by positivity)
      _ = _ := mul_one _
  have hp1 := hprime_vs_vm (fun n => n % q = b % q)
  have hp2 := hprime_vs_vm (fun _ => True)
  simp only [and_true, Finset.filter_true] at hp2
  have hp2_div : |(((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) -
      (∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) / (Nat.totient q : ℝ)| ≤
      2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
    rw [← sub_div, abs_div, abs_of_pos hphi_pos]
    exact (div_le_self (abs_nonneg _) hphi1).trans hp2
  have hlogU_le : Real.log (U : ℝ) + 2 ≤ 3 * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
    have hle : Real.log (U : ℝ) ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    nlinarith
  have hpp_le : 2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) ≤
      6 * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (U : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have htri1 := abs_sub_le
    (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ)
    (∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => n % q = b % q), vonMangoldt n / Real.log (n : ℝ))
    ((((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ))
  have htri2 := abs_sub_le
    (∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => n % q = b % q), vonMangoldt n / Real.log (n : ℝ))
    ((∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) / (Nat.totient q : ℝ))
    ((((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ))
  rw [abs_sub_comm ((∑ n ∈ Finset.Icc (L + 1) U, vonMangoldt n / Real.log (n : ℝ)) / (Nat.totient q : ℝ))] at htri2
  have hp1' : |(((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
      ∑ n ∈ (Finset.Icc (L + 1) U).filter (fun n => n % q = b % q), vonMangoldt n / Real.log (n : ℝ)| ≤
      2 * Real.sqrt (U : ℝ) * (Real.log (U : ℝ) + 2) := by
    refine le_trans (le_of_eq ?_) hp1
    congr 1
    congr 1
    · congr 2; ext n; simp
    · refine Finset.sum_congr (by ext n; simp) (fun _ _ => rfl)
  have hB0 : 0 ≤ Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by positivity
  have hsum_bd : 4 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 +
      12 * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
      (8 * C_grh + 16) * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
    nlinarith
  linarith only [htri1, htri2, hp1', habel_real, hp2_div, hpp_le, hsum_bd]

/-- GRH bound on non-principal Dirichlet character sums over primes in `(L, U]`. -/
theorem grh_prime_Icc_char_bound :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (L U : ℕ),
      χ ≠ 1 → 2 ≤ L → L ≤ U →
      ‖∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C_p * (Nat.totient q : ℝ) * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
  obtain ⟨C_p, hC_p, hAP⟩ := grh_prime_Icc_ap_error
  refine ⟨C_p, hC_p, ?_⟩
  intro q _ χ L U hχ hL hLU
  have hq1 : 1 ≤ q := NeZero.pos q
  set P := (Finset.Icc (L + 1) U).filter Nat.Prime
  set Uq := (Finset.range q).filter (fun b : ℕ => Nat.Coprime b q)
  have hsum_zero : ∑ b ∈ Uq, χ (b : ZMod q) = 0 := by
    have h1 : ∑ b ∈ Uq, χ (b : ZMod q) = ∑ x : ZMod q, χ x := by
      have hbij : ∑ b ∈ Finset.range q, χ (b : ZMod q) = ∑ x : ZMod q, χ x := by
        refine Finset.sum_bij (fun b _ => (b : ZMod q)) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb hEq => by
            have := congrArg ZMod.val hEq
            rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this)
          (fun x _ => ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩)
          (fun _ _ => rfl)
      rw [← hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
      have hncop : ¬ Nat.Coprime b q := fun h => hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
      exact MulChar.map_nonunit χ (fun hu => hncop ((ZMod.isUnit_iff_coprime b q).mp hu))
    rw [h1]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hdecomp : ∑ p ∈ P, χ (p : ZMod q) =
      ∑ b ∈ Uq, χ (b : ZMod q) *
        (((((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
          (P.card : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    have hsplit : ∑ p ∈ P, χ (p : ZMod q) =
        ∑ b ∈ Uq, χ (b : ZMod q) *
          (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℂ) := by
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := P) (t := Finset.range q) (g := fun p => p % q)
        (fun p _ => Finset.mem_range.mpr (Nat.mod_lt p (by omega)))
        (fun p => χ (p : ZMod q))).symm
      rw [hfib]
      have hzero_noncop : ∑ b ∈ Finset.range q,
          ∑ p ∈ P.filter (fun p => p % q = b), χ (p : ZMod q) =
          ∑ b ∈ Uq, ∑ p ∈ P.filter (fun p => p % q = b), χ (p : ZMod q) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
        have hncop : ¬ Nat.Coprime b q := fun h => hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
        refine Finset.sum_eq_zero fun p hp => ?_
        have hmod : p % q = b := (Finset.mem_filter.mp hp).2
        have hncopp : ¬ Nat.Coprime p q := by
          intro hcop
          apply hncop
          rw [← hmod, Nat.Coprime, ← Nat.gcd_rec]
          exact hcop.symm
        exact MulChar.map_nonunit χ (fun hu => hncopp ((ZMod.isUnit_iff_coprime p q).mp hu))
      rw [hzero_noncop]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_lt : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hfilt_eq : P.filter (fun p => p % q = b) =
          (Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q) := by
        ext p
        simp only [P, Finset.mem_filter, Nat.mod_eq_of_lt hb_lt]
        tauto
      rw [hfilt_eq]
      trans ∑ _p ∈ (Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q), χ (b : ZMod q)
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hmod : p % q = b % q := (Finset.mem_filter.mp hp).2.2
        have hzeq : (p : ZMod q) = (b : ZMod q) := (ZMod.natCast_eq_natCast_iff' p b q).mpr hmod
        rw [hzeq]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsplit]
    simp_rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_zero, zero_mul, sub_zero]
  rw [hdecomp]
  calc ‖∑ b ∈ Uq, χ (b : ZMod q) *
          (((((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
            (P.card : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ b ∈ Uq, ‖χ (b : ZMod q) *
          (((((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
            (P.card : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Uq, C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hcop : Nat.Coprime b q := (Finset.mem_filter.mp hb).2
        calc ‖χ (b : ZMod q)‖ *
              |(((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
                (P.card : ℝ) / (Nat.totient q : ℝ)|
            ≤ 1 * (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2) :=
              mul_le_mul (χ.norm_le_one _) (hAP q b L U hq1 hcop hL hLU) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = (Uq.card : ℝ) * (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2) := by simp
    _ = C_p * (Nat.totient q : ℝ) * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
        have hUq : Uq.card = Nat.totient q := by
          rw [Nat.totient_eq_card_coprime]
          congr 1
          ext b
          simp [Uq, Nat.coprime_comm]
        rw [hUq]; ring

/-! ### 4. Primitive-character reduction and Mobius coprimality detection -/

/-- Detecting `Nat.Coprime n k` via the Mobius function over divisors of `k`. -/
theorem coprime_indicator_eq_sum_moebius (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (if Nat.Coprime n k then (1 : ℂ) else 0) =
      ∑ d ∈ k.divisors, if d ∣ n then ((moebius d : ℤ) : ℂ) else 0 := by
  have hg_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  have hfilt : k.divisors.filter (fun d => d ∣ n) = (Nat.gcd n k).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdk, _⟩, hdn⟩
      exact ⟨Nat.dvd_gcd hdn hdk, hg_pos.ne'⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨hdg.trans (Nat.gcd_dvd_right n k), by omega⟩, hdg.trans (Nat.gcd_dvd_left n k)⟩
  rw [← Finset.sum_filter, hfilt]
  have hmob : ∑ d ∈ (Nat.gcd n k).divisors, (moebius d : ℤ) = if Nat.gcd n k = 1 then 1 else 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n k))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    have h2 : ∑ x ∈ (Nat.gcd n k).divisorsAntidiagonal, (moebius x.1 : ℤ) * (zeta x.2 : ℤ) =
        ∑ d ∈ (Nat.gcd n k).divisors, (moebius d : ℤ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℤ) * (zeta b : ℤ))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdiv_pos : 0 < Nat.gcd n k / d :=
        Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hg_pos)
      simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
    rw [← h2]
    exact h1
  rw [← Int.cast_sum, hmob]
  by_cases h : Nat.Coprime n k
  · simp [h, Nat.Coprime]
  · simp [h, Nat.Coprime]

/-- Evaluating an induced character `changeLevel hd ψ` at a natural number `n`. -/
theorem changeLevel_apply_nat {r q : ℕ} (hq : 1 ≤ q) (hd : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    DirichletCharacter.changeLevel hd ψ (n : ZMod q) =
      if Nat.Coprime n (q / r) then ψ (n : ZMod r) else 0 := by
  have hmul : r * (q / r) = q := Nat.mul_div_cancel' hd
  by_cases hnr : Nat.Coprime n r
  · by_cases hnk : Nat.Coprime n (q / r)
    · have hnq : Nat.Coprime n q := hmul ▸ hnr.mul_right hnk
      rw [ite_eq_left_iff.mpr (fun h => absurd hnk h)]
      have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hnq)
      rw [Int.cast_natCast, Int.cast_natCast] at he
      exact he
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnk)]
      have hnq : ¬ Nat.Coprime n q := fun h => hnk ((hmul ▸ h).coprime_mul_left_right)
      exact MulChar.map_nonunit _ (fun hu => hnq ((ZMod.isUnit_iff_coprime n q).mp hu))
  · have hnq : ¬ Nat.Coprime n q := fun h => hnr ((hmul ▸ h).coprime_mul_right_right)
    have h1 : DirichletCharacter.changeLevel hd ψ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (fun hu => hnq ((ZMod.isUnit_iff_coprime n q).mp hu))
    have h2 : ψ (n : ZMod r) = 0 :=
      MulChar.map_nonunit _ (fun hu => hnr ((ZMod.isUnit_iff_coprime n r).mp hu))
    rw [h1, h2]; split_ifs <;> rfl

/-- Splitting a nonnegative sum over non-principal characters mod `q` by conductor `r ∣ q, r ≥ 2`. -/
theorem sum_nonprincipal_le_sum_primitive {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), f χ ≤
      ∑ r ∈ q.divisors.filter (2 ≤ ·),
        if hrdvd : r ∣ q then
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            f (DirichletCharacter.changeLevel hrdvd ψ)
        else 0 := by
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      χ.conductor ∈ q.divisors.filter (2 ≤ ·) := by
    intro χ hχ
    have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
    have hpos : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos q)
    have hne_one : χ.conductor ≠ 1 := by
      intro h1
      have hprim1 : χ.primitiveCharacter = 1 := by
        have : Subsingleton (DirichletCharacter ℂ χ.conductor) := by
          rw [h1]; infer_instance
        exact Subsingleton.elim _ _
      have hχ1 : χ = 1 := by
        rw [← χ.changeLevel_primitiveCharacter, hprim1, map_one]
      exact hne1 hχ1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne q⟩, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrdvd : r ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
  have : NeZero r := ⟨by have := (Finset.mem_filter.mp hr).2; omega⟩
  simp only [hrdvd, dite_true]
  set S_r := ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).filter
    (fun χ => χ.conductor = r)
  set P_r := (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive
  have hmap : ∀ χ ∈ S_r,
      ∃ ψ ∈ P_r, DirichletCharacter.changeLevel hrdvd ψ = χ := by
    intro χ hχ
    have hcond : χ.conductor = r := (Finset.mem_filter.mp hχ).2
    let ψ : DirichletCharacter ℂ r :=
      DirichletCharacter.changeLevel (dvd_of_eq hcond) χ.primitiveCharacter
    have hprim : ψ.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def]
      have hc := DirichletCharacter.conductor_changeLevel χ.primitiveCharacter (dvd_of_eq hcond)
      rw [hc]
      exact hcond.symm ▸ (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive
    have hchg : DirichletCharacter.changeLevel hrdvd ψ = χ := by
      dsimp only [ψ]
      rw [← DirichletCharacter.changeLevel_trans, χ.changeLevel_primitiveCharacter]
    exact ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩, hchg⟩
  have hsub : S_r ⊆ P_r.image (DirichletCharacter.changeLevel hrdvd) := by
    intro χ hχ
    obtain ⟨ψ, hψ, hEq⟩ := hmap χ hχ
    exact Finset.mem_image.mpr ⟨ψ, hψ, hEq⟩
  calc ∑ χ ∈ S_r, f χ
      ≤ ∑ χ ∈ P_r.image (DirichletCharacter.changeLevel hrdvd), f χ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun χ _ _ => hf χ)
    _ ≤ ∑ ψ ∈ P_r, f (DirichletCharacter.changeLevel hrdvd ψ) :=
        Finset.sum_image_le_of_nonneg (fun ψ _ => hf _)

end MaynardPascadi
