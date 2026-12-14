import Mathlib

/-!
A second moment estimate for the union of a finite block of prime pools.
Only the elementary bound on the number of primes by the interval length
is needed for the rounding errors in the first moment.
-/

noncomputable section
namespace CU.Atypical
open Finset
open scoped Classical

private def mult (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private lemma mult_sum (p H : ℕ) :
    ∑ n ∈ Icc 1 H, mult p n = ((H / p : ℕ) : ℝ) := by
  have eq : (Icc 1 H).filter (fun n => p ∣ n) =
      (range H.succ).filter (fun n => n ≠ 0 ∧ p ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  unfold mult
  rw [sum_boole, eq, Nat.card_multiples']

private lemma mult_pair (H : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Icc 1 H, mult p n * mult q n) ≤
      H * ((1:ℝ) / p * (1 / q)) + (if p = q then H * ((1:ℝ) / p) else 0) := by
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl]
    have h (n : ℕ) : mult p n * mult p n = mult p n := by
      unfold mult
      split <;> norm_num
    simp_rw [h]
    rw [mult_sum, mul_one_div (H:ℝ)]
    exact Nat.cast_div_le.trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right he, add_zero]
    have hc := (Nat.coprime_primes hp hq).mpr he
    have h (n : ℕ) : mult p n * mult q n = mult (p*q) n := by
      have hpq : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
         fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [mult, hpq]
      split_ifs <;> simp_all
    simp_rw [h]
    rw [mult_sum]
    refine Nat.cast_div_le.trans_eq ?_
    rw [Nat.cast_mul, div_mul_div_comm, one_mul, mul_one_div]

private def count (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, mult p n
private def weight (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1:ℝ) / p

private lemma first_moment (H : ℕ) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ H) :
    H * weight P - H ≤ ∑ n ∈ Icc 1 H, count P n := by
  have hc : (P.card:ℝ) ≤ H := by
    have sub : P ⊆ Icc 1 H :=
      fun p h => mem_Icc.mpr ⟨(hp p h).1.pos, (hp p h).2⟩
    exact_mod_cast (card_le_card sub).trans_eq (by simp)
  unfold count weight
  rw [sum_comm, mul_sum]
  refine (sub_le_sub_left hc _).trans ?_
  have ho : (P.card:ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
  rw [ho, ← sum_sub_distrib]
  refine sum_le_sum fun p h => ?_
  rw [mult_sum, mul_one_div, sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast (hp p h).1.pos :
    (0:ℝ) < p), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ H (hp p h).1.pos).le

private lemma second_moment (H : ℕ) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ H) :
    (∑ n ∈ Icc 1 H, count P n ^ 2) ≤ H * weight P ^ 2 + H * weight P := by
  unfold count weight
  simp only [sq, sum_mul_sum]
  rw [sum_comm (s := Icc 1 H)]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  rw [sum_comm]
  refine (sum_le_sum fun q hq => mult_pair H (hp p h).1 (hp q hq).1).trans_eq ?_
  rw [sum_add_distrib]
  simp [h]

private lemma variance (H : ℕ) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ H) :
    (∑ n ∈ Icc 1 H, (count P n - weight P) ^ 2) ≤ 3 * H * weight P := by
  have hw : 0 ≤ weight P := sum_nonneg fun _ _ => by positivity
  have hfirst := mul_le_mul_of_nonneg_left (first_moment H hp) hw
  have hcard : (Icc 1 H).card = H := by simp
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, hcard]
  linarith only [second_moment H hp, hfirst]

theorem miss_bound {H J : ℕ} (hJ : 0 < J) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ H)
    (hs : (J:ℝ) / 8 ≤ ∑ p ∈ P, (1:ℝ) / p) :
    (J:ℝ) * (((Ioo 0 H).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card:ℝ) ≤ 24 * H := by
  let E := (Ioo 0 H).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)
  have hsub : E ⊆ Icc 1 H := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hlo, hhi.le⟩
  have hw : 0 < weight P := lt_of_lt_of_le (by positivity) hs
  have hzero : ∀ n ∈ E, count P n = 0 := by
    intro n hn
    exact sum_eq_zero fun p h => ite_eq_right ((mem_filter.mp hn).2 p h)
  have he : (E.card:ℝ) * weight P ^ 2 ≤ 3 * H * weight P := by
    calc
      _ = ∑ n ∈ E, (count P n - weight P)^2 := by
        rw [sum_congr rfl (fun n hn => by rw [hzero n hn, zero_sub, neg_sq] :
          ∀ n ∈ E, (count P n - weight P)^2 = weight P ^ 2)]
        simp
      _ ≤ ∑ n ∈ Icc 1 H, (count P n - weight P)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := variance H hp
  rw [sq, ← mul_assoc] at he
  have h₁ := le_of_mul_le_mul_right he hw
  have h₂ : (J:ℝ) / 8 ≤ weight P := hs
  change (J:ℝ) * E.card ≤ 24 * H
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) E.card)]

end CU.Atypical
end
