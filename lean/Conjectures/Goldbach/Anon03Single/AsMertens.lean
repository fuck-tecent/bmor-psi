import Conjectures.Goldbach.Anon03Single.AsDefs

/- An elementary Mertens lower bound on a moving interval.
   Weight all prime powers first and remove the proper powers at the end.
   The potential below gives a discrete summation by parts estimate. -/

open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace ASingle

private def mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, vonMangoldt d / (d : ℝ)

private lemma floor_identity (n : ℕ) :
    ∑ m ∈ Ioc 0 n, Real.log m =
      ∑ d ∈ Ioc 0 n, ((n / d : ℕ) : ℝ) * vonMangoldt d := by
  have hdiv : ∀ m ∈ Ioc 0 n, m.divisors = (Ioc 0 n).filter (· ∣ m) := by
    intro m hm
    ext d
    have hm' := mem_Ioc.mp hm
    rw [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm'.1, (Nat.le_of_dvd hm'.1 h.1).trans hm'.2⟩,
      h.1⟩, fun h => ⟨h.2, hm'.1.ne'⟩⟩
  calc
    _ = ∑ m ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ m then vonMangoldt d else 0 := by
      refine sum_congr rfl fun m hm => ?_
      rw [← sum_filter, ← hdiv m hm, vonMangoldt_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have he : (Ioc 0 n).filter (d ∣ ·) =
          (range n.succ).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
        ext m
        simp only [mem_filter, mem_Ioc, mem_range]
        omega
      rw [← sum_filter, he, sum_const, Nat.card_multiples', nsmul_eq_mul]

private lemma mass_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - 1 ≤ mass n ∧ mass n ≤ Real.log n + (Real.log 4 + 4) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  constructor
  · apply le_of_mul_le_mul_left _ hn0
    rw [mul_sub, mul_one]
    refine (Real.le_sum_log_nat n).trans ?_
    rw [floor_identity, mass, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (vonMangoldt_nonneg)
  · have hθ := Chebyshev.psi_le_const_mul_self hn0.le
    have hl := Real.sum_log_le' hn'
    rw [Chebyshev.psi, Nat.floor_natCast] at hθ
    rw [Nat.floor_natCast, floor_identity] at hl
    apply le_of_mul_le_mul_left _ hn0
    rw [mass, mul_sum, mul_add, mul_comm (n : ℝ) (Real.log 4 + 4)]
    refine le_trans ?_ (add_le_add hl hθ)
    rw [← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have hf := Nat.lt_floor_add_one ((n : ℝ) / (d : ℝ))
    rw [Nat.floor_div_eq_div] at hf
    calc
      _ = (n : ℝ) / d * vonMangoldt d := by ring
      _ ≤ _ := by simpa only [add_mul, one_mul] using
        mul_le_mul_of_nonneg_right hf.le (vonMangoldt_nonneg (n := d))

private def potential (n : ℕ) : ℝ := Real.log (Real.log n) + (mass n + 2) / Real.log n

private lemma step {n : ℕ} (hn : 2 ≤ n) :
    potential (n+1) - potential n ≤
      vonMangoldt (n+1) / ((n+1 : ℕ) : ℝ) / Real.log (n+1 : ℕ) := by
  have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have h0 := zero_lt_one.trans hx
  have hx' : (n : ℝ) ≤ ↑(n+1 : ℕ) := by simp
  have ha := Real.log_pos hx
  have hb := Real.log_pos (hx.trans_le hx')
  have hab := Real.log_le_log h0 hx'
  have hl : Real.log (n+1 : ℕ) ≤ mass n + 2 := by
    have hinc := Real.log_le_sub_one_of_pos (div_pos (h0.trans_le hx') h0)
    rw [Real.log_div (h0.trans_le hx').ne' h0.ne'] at hinc
    have hratio : ((n+1 : ℕ) : ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ h0, Nat.cast_add, Nat.cast_one]
      linarith
    linarith only [hinc, hratio, (mass_bounds (show 1 ≤ n by omega)).1]
  have hll := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hll
  have haux := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (one_div_le_one_div_of_le ha hab))
  simp only [mul_sub, mul_one_div, div_self hb.ne'] at haux
  have hM : mass (n+1) = mass n + vonMangoldt (n+1) / ((n+1 : ℕ) : ℝ) := by
    simp only [mass, sum_Ioc_succ_top (Nat.zero_le n)]
  unfold potential
  rw [hM, add_right_comm (mass n), add_div]
  linarith only [hll, haux]

private lemma lower_all {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
    potential y - potential x ≤
      ∑ n ∈ Ioc x y, vonMangoldt n / (n:ℝ) / Real.log n := by
  induction y, hy using Nat.le_induction with
  | base => simp [Ioc_eq_empty_of_le (le_refl x)]
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm, ← sub_add_sub_cancel (potential (m+1)) (potential m)
      (potential x), add_comm]
    exact add_le_add ih (step (hx.trans hm))

private lemma square_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      Real.log 2 - C / Real.log x ≤
        ∑ p ∈ (Ioc x (x^2)).filter Nat.Prime, (1:ℝ) / p := by
  obtain ⟨K, hK, hpow⟩ := GoldbachTypeI.qkd
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4 + 6 + K, by positivity, fun x hx => ?_⟩
  have hxx : x ≤ x^2 := by nlinarith
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x from hx)
  have h1 := Real.log_pos hx'
  have h2 := Real.log_pos (show (1:ℝ) < ((x^2:ℕ):ℝ) by exact_mod_cast
    (show 1 < x^2 from lt_of_lt_of_le hx hxx))
  have hlo : Real.log (Real.log (x^2:ℕ)) + 1 ≤ potential (x^2) := by
    unfold potential
    gcongr
    rw [le_div_iff₀ h2]
    linarith only [(mass_bounds (show 1 ≤ x^2 by omega)).1]
  have hhi : potential x ≤ Real.log (Real.log x) + 1 + (Real.log 4 + 6) / Real.log x := by
    unfold potential
    rw [add_assoc, ← div_self h1.ne', ← add_div]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ h1.le)
    linarith only [(mass_bounds (show 1 ≤ x by omega)).2]
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) h1.ne'] at hlo
  let f : ℕ → ℝ := fun n => vonMangoldt n / (n:ℝ) / Real.log n
  have hsum : (∑ n ∈ Ioc x (x^2), f n) ≤
      (∑ p ∈ (Ioc x (x^2)).filter Nat.Prime, (1:ℝ) / p) + K / Real.log x := by
    rw [← sum_filter_add_sum_filter_not (Ioc x (x^2)) Nat.Prime]
    refine add_le_add (le_of_eq (sum_congr rfl ?_)) ?_
    · intro p hp
      have hpr := (mem_filter.mp hp).2
      have hlog := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hpr.one_lt)
      unfold f
      rw [vonMangoldt_apply_prime hpr]
      field_simp
    · refine le_trans ?_ (div_le_div_of_nonneg_right (hpow x (x^2)) h1.le)
      rw [sum_div]
      refine sum_le_sum fun n hn => div_le_div_of_nonneg_left (by positivity) h1 ?_
      exact Real.log_le_log (zero_lt_one.trans hx')
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).1.le)
  unfold f at hsum
  rw [add_div (Real.log 4 + 6)]
  linarith only [hlo, hhi, lower_all hx hxx, hsum]

/- As in ChowlaTypicalLiouvilleCancellation, poolH_mertens (Goldbach-Proofs
   contributors, Apache-2.0, blob 6d5f5662fa76efebf60983b7738117813da85676).
   Here the correction for the prime divisors of H is retained explicitly. -/
private lemma square_to_pool {ε : ℝ} {H : ℕ} (hH : 4 ≤ H) (j x : ℕ)
    (hx : x = ⌊Real.exp (poolBound ε H j)⌋₊) (hx' : 2 ≤ x) :
    (∑ p ∈ (Ioc x (x^2)).filter Nat.Prime, (1:ℝ) / p) ≤
      2 * Real.log H / x + ∑ p ∈ poolH ε H j, (1:ℝ) / p := by
  have hsq : x^2 ≤ ⌊Real.exp (2 * poolBound ε H j)⌋₊ := by
    apply Nat.le_floor
    rw [two_mul, Real.exp_add, ← sq, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hx ▸ Nat.floor_le (Real.exp_nonneg _)) 2
  let S := (Ioc x (x^2)).filter Nat.Prime
  rw [← sum_filter_add_sum_filter_not S (fun p => p ∣ H)]
  refine add_le_add ?_ ?_
  · have hsub : S.filter (fun p => p ∣ H) ⊆ H.primeFactors := by
      intro p hp
      obtain ⟨hm, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hm).2, hd, by omega⟩
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => p ∣ H), (1:ℝ) / x := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.le
      _ = ((S.filter (fun p => p ∣ H)).card:ℝ) / x := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans
        (ChowlaCore.card_primeFactors_le_two_log H hH)) (by positivity)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨hm, hd⟩ := mem_filter.mp hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx ▸ hlo, hhi.trans hsq⟩, hpr, hd⟩

theorem mertens_sharp {ε η : ℝ} (he : 0 < ε) (_he1 : ε < 1) (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ j : ℕ, Real.log 2 - η ≤ ∑ p ∈ poolH ε H j, (1:ℝ) / p := by
  obtain ⟨C, _, hC⟩ := square_lower
  obtain ⟨L, hL, hpow⟩ := exp_rpow_beats_poly (C := 4 / η + 2) (α := 1)
    (c := 1) (β := ε / 8) (by positivity) one_pos (by positivity)
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, ht.eventually_ge_atTop L,
    ht.eventually_ge_atTop (Real.exp (2*C / η))] with H hH hl he' j
  let x := ⌊Real.exp (poolBound ε H j)⌋₊
  have hh := hL.trans hl
  have hlarge : (4 / η + 2) * Real.log H ≤ Real.exp (poolBound ε H j) := by
    have h := hpow (Real.log H) hl
    rw [Real.rpow_one, one_mul] at h
    exact h.trans (Real.exp_le_exp.mpr (poolBound_ge_lo he hH j))
  have hx : 4 / η * Real.log H + Real.log H ≤ (x:ℝ) := by
    have hf : Real.exp (poolBound ε H j) < (x:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf, hlarge, hh]
  have hxL : Real.log H ≤ (x:ℝ) := by
    have h0 : 0 ≤ Real.log H := by linarith only [hh]
    exact (le_add_of_nonneg_left (by positivity)).trans hx
  have hx2 : 2 ≤ x := by
    exact_mod_cast (show (2:ℝ) ≤ x by linarith only [hh, hxL])
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast (show 1 < x from hx2))
  have herr : C / Real.log x ≤ η / 2 := by
    have h := Real.log_le_log (Real.exp_pos _) (he'.trans hxL)
    rw [Real.log_exp, div_le_iff₀ hη] at h
    rw [div_le_iff₀ hlog]
    linarith only [h]
  have hexc : 2 * Real.log H / x ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := (le_add_of_nonneg_right (show 0 ≤ Real.log H by linarith only [hh])).trans hx
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h
    linarith only [h]
  linarith only [hC x hx2, square_to_pool (ε := ε) hH j x rfl hx2, herr, hexc]

theorem mertens {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ j : ℕ, (1/4:ℝ) ≤ ∑ p ∈ poolH ε H j, (1:ℝ) / p := by
  filter_upwards [mertens_sharp he he1 (show (0:ℝ) < 1/4 by norm_num)] with H hH j
  exact le_trans (by linarith only [Real.log_two_gt_d9]) (hH j)

end ASingle
end
