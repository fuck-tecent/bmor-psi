import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.KernelSplit
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.ElementaryBounds

open Finset

namespace GoldbachDenseDivisors

noncomputable section

/-! ### Part 1: Coprime Möbius initial sum and Abel harmonic tail (exponent `4/5`) -/

def mobiusRow (s : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ q ∈ s, ¬ q ∣ n then (ArithmeticFunction.moebius n : ℝ) else 0

def mobiusPrefix (s : Finset ℕ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, mobiusRow s n

private lemma row_insert (s : Finset ℕ) (p n : ℕ) :
    mobiusRow (insert p s) n = if p ∣ n then 0 else mobiusRow s n := by
  classical
  by_cases h : p ∣ n <;> simp [mobiusRow, h]

private lemma row_prime_mul (s : Finset ℕ) (p n : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (hs : ∀ q ∈ s, q.Prime) :
    mobiusRow s (p * n) = -mobiusRow (insert p s) n := by
  classical
  have hmask : (∀ q ∈ s, ¬ q ∣ p * n) ↔ (∀ q ∈ s, ¬ q ∣ n) := by
    constructor
    · intro hall q hq hdiv; exact hall q hq (dvd_mul_of_dvd_right hdiv _)
    · intro hall q hq hdiv
      rcases (hs q hq).dvd_mul.mp hdiv with hqp | hqn
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp
        exact hps (heq ▸ hq)
      · exact hall q hq hqn
  rw [row_insert]
  by_cases hdiv : p ∣ n
  · have hns : ¬ Squarefree (p * n) := fun h =>
      (Nat.squarefree_iff_prime_squarefree.mp h p hp) (Nat.mul_dvd_mul_left p hdiv)
    simp [hdiv, mobiusRow, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  · simp only [hdiv, ite_false, mobiusRow, hmask]
    split_ifs with h
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
            (hp.coprime_iff_not_dvd.mpr hdiv),
          ArithmeticFunction.moebius_apply_prime hp]
      push_cast; ring
    · simp

private lemma prefix_insert (s : Finset ℕ) (p X : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (hs : ∀ q ∈ s, q.Prime) :
    mobiusPrefix (insert p s) X = mobiusPrefix s X + mobiusPrefix (insert p s) (X / p) := by
  classical
  have him : ((Finset.Icc 1 (X / p)).image fun k => p * k) =
      (Finset.Icc 1 X).filter (fun k => p ∣ k) := by
    ext n
    simp only [mem_image, mem_Icc, mem_filter]
    constructor
    · rintro ⟨k, ⟨hk, hkX⟩, rfl⟩
      exact ⟨⟨by nlinarith [hp.pos],
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hkX⟩, dvd_mul_right _ _⟩
    · rintro ⟨⟨hn, hnX⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hnX)⟩, rfl⟩
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hn
  have multi : ∑ n ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k), mobiusRow s n =
      -mobiusPrefix (insert p s) (X / p) := by
    rw [← him, sum_image (by intro x _ y _ hh; exact Nat.eq_of_mul_eq_mul_left hp.pos hh)]
    simp only [row_prime_mul s p _ hp hps hs, sum_neg_distrib, mobiusPrefix]
  have hid : mobiusPrefix s X =
      mobiusPrefix (insert p s) X +
        ∑ n ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k), mobiusRow s n := by
    simp only [mobiusPrefix, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : p ∣ n <;> simp [row_insert, h]
  linarith

private lemma div_contract_45 (p X : ℕ) (hp : p.Prime) :
    ((X / p : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ (3 / 4 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow : (4 / 3 : ℝ) ≤ (p : ℝ) ^ (4 / 5 : ℝ) := by
    have h2 : (4 / 3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h5 : ((4 / 3 : ℝ)) ^ (5 : ℕ) ≤ ((p : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (4 / 5 : ℝ)) 5,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
          show (4 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hp' 4)
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 5 ≠ 0)
    linarith
  have hprod : ((X / p : ℕ) : ℝ) * (p : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self X p
  have hh := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 4 / 5)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ ((X / p : ℕ) : ℝ) ^ (4 / 5 : ℝ) by positivity)]

lemma mobiusPrefix_bound_45 {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ) ^ (4 / 5 : ℝ))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ) :
    |mobiusPrefix s X| ≤ K * 4 ^ s.card * (X : ℝ) ^ (4 / 5 : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => simpa [mobiusPrefix, mobiusRow] using hm X
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (by simp)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (by simp [hq])
    induction X using Nat.strong_induction_on with
    | ind X rec =>
      by_cases hX : X = 0
      · subst X
        simp [mobiusPrefix, Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)]
      · have hx := rec (X / p) (Nat.div_lt_self (by omega) hp.one_lt)
        have ht := ih hs' X
        have hr := prefix_insert s p X hp hps hs'
        rw [Finset.card_insert_of_notMem hps, pow_succ] at hx ⊢
        rw [hr]
        apply (abs_add_le _ _).trans
        have hcontract := mul_le_mul_of_nonneg_left (div_contract_45 p X hp)
          (show 0 ≤ K * (4 : ℝ) ^ s.card * 4 by positivity)
        linarith [show |mobiusPrefix s X| + |mobiusPrefix (insert p s) (X / p)| ≤
          K * 4 ^ s.card * (X : ℝ) ^ (4 / 5 : ℝ) +
            K * (4 ^ s.card * 4) * ((X / p : ℕ) : ℝ) ^ (4 / 5 : ℝ) from add_le_add ht hx]

lemma divisors_card_sq_ge_four_pow (H : ℕ) (hH : H ≠ 0) :
    (4 : ℝ) ^ H.primeFactors.card ≤ (H.divisors.card : ℝ) ^ 2 := by
  have hn : 2 ^ H.primeFactors.card ≤ H.divisors.card := by
    rw [Nat.card_divisors hH, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hH
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hc : (2 : ℝ) ^ H.primeFactors.card ≤ H.divisors.card := by exact_mod_cast hn
  calc
    (4 : ℝ) ^ H.primeFactors.card = ((2 : ℝ) ^ H.primeFactors.card) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ (H.divisors.card : ℝ) ^ 2 := by gcongr

lemma mobiusCoprimePrefix_45 {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ) ^ (4 / 5 : ℝ))
    (H X : ℕ) (hH : H ≠ 0) :
    |∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime H), (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (H.divisors.card : ℝ) ^ 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by
  have hp := mobiusPrefix_bound_45 hK hm H.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) X
  rw [Finset.sum_filter]
  have heq : mobiusPrefix H.primeFactors X = ∑ n ∈ Finset.Icc 1 X,
      if n.Coprime H then (ArithmeticFunction.moebius n : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hiff : (∀ p ∈ H.primeFactors, ¬ p ∣ n) ↔ n.Coprime H := by
      rw [← Nat.disjoint_primeFactors hn0 hH, Finset.disjoint_left]
      constructor
      · intro hh p hpn hpH; exact hh p hpH (Nat.dvd_of_mem_primeFactors hpn)
      · intro hh p hpH hpn
        exact hh (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpH, hpn, hn0⟩) hpH
    unfold mobiusRow
    split_ifs <;> tauto
  rw [← heq]
  exact hp.trans (by gcongr; exact divisors_card_sq_ge_four_pow H hH)

private lemma discreteAbel (f : ℕ → ℝ) (L U : ℕ) (hLU : L ≤ U) :
    let S := fun X => ∑ n ∈ Finset.Icc 1 X, f n
    ∑ n ∈ Finset.Ioc L U, f n / n =
      S U / (U + 1 : ℝ) - S L / (L + 1 : ℝ) +
      ∑ n ∈ Finset.Ioc L U, S n * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) := by
  dsimp only
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb, Finset.sum_Ioc_succ_top hb, ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1)]
    push_cast; ring

lemma abelTailBound_45 (f : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, f n| ≤ D * (X : ℝ) ^ (4 / 5 : ℝ))
    (L U : ℕ) (hL : 1 ≤ L) (hLU : L ≤ U) :
    |∑ n ∈ Finset.Ioc L U, f n / n| ≤ D * (L : ℝ) ^ (-(1 / 5 : ℝ)) * (3 + Real.log (U : ℝ)) := by
  let S := fun X => ∑ n ∈ Finset.Icc 1 X, f n
  let E := D * (L : ℝ) ^ (-(1 / 5 : ℝ))
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have frac {n : ℕ} (hn : L ≤ n) : |S n| / (n : ℝ) ≤ E := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc
      |S n| / (n : ℝ) ≤ D * (n : ℝ) ^ (4 / 5 : ℝ) / (n : ℝ) := by gcongr; exact h n
      _ = D * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [show -(1 / 5 : ℝ) = 4 / 5 - 1 by norm_num, Real.rpow_sub_one hn'.ne']; ring
      _ ≤ E := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < L))
            (by exact_mod_cast hn) (by norm_num)) hD
  have edge {n : ℕ} (hn : L ≤ n) : |S n / (n + 1 : ℝ)| ≤ E := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast (by omega : 0 < n))
      (by linarith)).trans (frac hn)
  have hterm {n : ℕ} (hn : n ∈ Finset.Ioc L U) :
      |S n * (1 / (n : ℝ) - 1 / (n + 1 : ℝ))| ≤ E * (n : ℝ)⁻¹ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hn).1; omega : 0 < n)
    have hs : 1 / (n : ℝ) - 1 / (n + 1 : ℝ) = (1 / (n : ℝ)) * (1 / (n + 1 : ℝ)) := by
      field_simp; ring
    rw [hs, abs_mul, abs_of_nonneg (show 0 ≤ (1 / (n : ℝ)) * (1 / (n + 1 : ℝ)) by positivity),
        ← mul_assoc, ← div_eq_mul_one_div (|S n|) (n : ℝ)]
    apply mul_le_mul (frac (Finset.mem_Ioc.mp hn).1.le) _ (by positivity) epos
    simpa only [one_div] using one_div_le_one_div_of_le hn' (by linarith : (n : ℝ) ≤ n + 1)
  have htotal : |∑ n ∈ Finset.Ioc L U, S n * (1 / (n : ℝ) - 1 / (n + 1 : ℝ))| ≤
      E * (1 + Real.log (U : ℝ)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ n ∈ Finset.Ioc L U, E * (n : ℝ)⁻¹ := Finset.sum_le_sum fun _ hx => hterm hx
      _ = E * ∑ n ∈ Finset.Ioc L U, (n : ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ E * ∑ n ∈ Finset.Icc 1 U, (1 : ℝ) / (n : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ epos
          have hsub : Finset.Ioc L U ⊆ Finset.Icc 1 U := fun k hk => by
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
            exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          simpa only [one_div] using
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ E * (1 + Real.log (U : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_sum_le U) epos
  rw [discreteAbel f L U hLU]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  change |S U / _| + |S L / _| + _ ≤ E * (3 + Real.log (U : ℝ))
  linarith [edge hLU, edge (le_refl L), htotal]

lemma mobiusCoprimeHarmonicClamped_45 {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ) ^ (4 / 5 : ℝ))
    (H L U : ℕ) (hH : H ≠ 0) :
    |∑ n ∈ (Finset.Ioc L U).filter (fun n => n.Coprime H),
      (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)| ≤
      K * (H.divisors.card : ℝ) ^ 2 * ((max 1 L : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) *
        (3 + Real.log ((max 1 U : ℕ) : ℝ)) := by
  by_cases hLU : L ≤ U
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · have hK1 : 1 ≤ K := by simpa using hm 1
      have hτ : (1 : ℝ) ≤ H.divisors.card := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hH⟩)
      have hD : 1 ≤ K * (H.divisors.card : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hK1 (sq_nonneg (H.divisors.card : ℝ))]
      have hlog : 0 ≤ Real.log ((max 1 U : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_max_left 1 U)
      simp only [max_eq_left (Nat.zero_le 1), Nat.cast_one, Real.one_rpow, mul_one]
      have htriv : |∑ n ∈ (Finset.Ioc 0 U).filter (fun n => n.Coprime H),
          (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)| ≤
          1 + Real.log ((max 1 U : ℕ) : ℝ) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ n ∈ (Finset.Ioc 0 U).filter (fun n => n.Coprime H), (1 : ℝ) / (n : ℝ) := by
            apply Finset.sum_le_sum; intro n _
            rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) (Nat.cast_nonneg n)
          _ ≤ ∑ n ∈ Finset.Icc 1 (max 1 U), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn => by
                obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
                exact Finset.mem_Icc.mpr ⟨h1, by omega⟩)
              (fun _ _ _ => by positivity)
          _ ≤ _ := harmonic_sum_le (max 1 U)
      nlinarith [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ 3 + Real.log ((max 1 U : ℕ) : ℝ))]
    · let f : ℕ → ℝ := fun n => if n.Coprime H then (ArithmeticFunction.moebius n : ℝ) else 0
      have hp (X : ℕ) : |∑ n ∈ Finset.Icc 1 X, f n| ≤
          K * (H.divisors.card : ℝ) ^ 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by
        simpa [f, Finset.sum_filter] using mobiusCoprimePrefix_45 hK hm H X hH
      have hrew : (∑ n ∈ (Finset.Ioc L U).filter (fun n => n.Coprime H),
          (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) =
          ∑ n ∈ Finset.Ioc L U, f n / (n : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by dsimp [f]; split_ifs <;> simp
      rw [hrew, max_eq_right (show 1 ≤ L from hL), max_eq_right (show 1 ≤ U by omega)]
      exact abelTailBound_45 f (by positivity) hp L U hL hLU
  · rw [Finset.Ioc_eq_empty_of_le (by omega : U ≤ L), Finset.filter_empty, Finset.sum_empty, abs_zero]
    have hlog : 0 ≤ Real.log ((max 1 U : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_max_left 1 U)
    positivity

private lemma floorPower_15 (a u : ℕ) (ha : 1 ≤ a) (hu : 1 ≤ u) :
    (u : ℝ)⁻¹ * ((max 1 (a / u) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      2 * (u : ℝ)⁻¹ * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ) := by
  let v := max 1 (a / u)
  have hv : 1 ≤ v := le_max_left _ _
  have hh : a ≤ (2 * u) * v := by
    have h := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (a / u))
    have hg : a / u + 1 ≤ 2 * v := by dsimp [v]; omega
    nlinarith [Nat.mul_le_mul_right u hg]
  have hreal : (a : ℝ) / (2 * (u : ℝ)) ≤ (v : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h' : (a : ℝ) ≤ 2 * (u : ℝ) * (v : ℝ) := by exact_mod_cast hh
    linarith
  have hv_le : (v : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 2 * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (a : ℝ) / (2 * (u : ℝ)))
      hreal (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    have h2 : ((a : ℝ) / (2 * (u : ℝ))) ^ (-(1 / 5 : ℝ)) =
        (2 : ℝ) ^ (1 / 5 : ℝ) * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          show 2 * (u : ℝ) / (a : ℝ) = 2 * ((u : ℝ) / (a : ℝ)) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
    have h2le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 5 : ℝ) ≤ 1)
    calc (v : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ) :=
          h2 ▸ h1
      _ ≤ 2 * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
  calc (u : ℝ)⁻¹ * (v : ℝ) ^ (-(1 / 5 : ℝ))
      ≤ (u : ℝ)⁻¹ * (2 * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)
    _ = 2 * (u : ℝ)⁻¹ * ((u : ℝ) / (a : ℝ)) ^ (1 / 5 : ℝ) := by ring

/-! ### Part 2: Divisibility stripping and unified `x`-sum bound -/

lemma dvd_mul_iff_div_gcd_dvd {m a b : ℕ} (hm : 1 ≤ m) :
    m ∣ a * b ↔ m / m.gcd b ∣ a := by
  set d := m.gcd b
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left b hm
  have hdm : d ∣ m := Nat.gcd_dvd_left m b
  have hdb : d ∣ b := Nat.gcd_dvd_right m b
  have hcop : (m / d).Coprime (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
  have hb_eq : b = d * (b / d) := (Nat.mul_div_cancel' hdb).symm
  constructor
  · intro h
    rw [hm_eq, hb_eq] at h
    have h' : d * (m / d) ∣ d * (a * (b / d)) := by
      have : a * (d * (b / d)) = d * (a * (b / d)) := by ring
      rwa [← this]
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hd_pos).mp h')
  · intro h
    rw [hm_eq, hb_eq, show a * (d * (b / d)) = d * (a * (b / d)) by ring]
    exact Nat.mul_dvd_mul_left d (dvd_mul_of_dvd_left h _)

lemma gcd_mul_eq_iff {x₁ x₂ l g : ℕ}
    (hx₂ : 1 ≤ x₂) (hl : 1 ≤ l) (hg : 1 ≤ g) (hgl : g ∣ l) (hx₂g : x₂.gcd l ∣ g) :
    (x₁ * x₂).gcd l = g ↔ (g / x₂.gcd g) ∣ x₁ ∧ (x₁ / (g / x₂.gcd g)).Coprime (l / g) := by
  have hg2_eq : x₂.gcd l = x₂.gcd g :=
    Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left x₂ l) hx₂g)
      (Nat.dvd_gcd (Nat.gcd_dvd_left x₂ g) ((Nat.gcd_dvd_right x₂ g).trans hgl))
  set g₂ := x₂.gcd g
  set g₁ := g / g₂
  set l' := l / g
  set x₂' := x₂ / g₂
  have hg₂_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_right x₂ hg
  have hg₂g : g₂ ∣ g := Nat.gcd_dvd_right x₂ g
  have hg₂x : g₂ ∣ x₂ := Nat.gcd_dvd_left x₂ g
  have hg_eq : g = g₂ * g₁ := (Nat.mul_div_cancel' hg₂g).symm
  have hx₂_eq : x₂ = g₂ * x₂' := (Nat.mul_div_cancel' hg₂x).symm
  have hl_eq : l = g₂ * (g₁ * l') := by
    calc l = g * l' := (Nat.mul_div_cancel' hgl).symm
         _ = g₂ * (g₁ * l') := by rw [hg_eq, mul_assoc]
  have hcop_x₂' : x₂'.Coprime (g₁ * l') := by
    have h1 : x₂.gcd l = g₂ := hg2_eq
    rw [hx₂_eq, hl_eq, Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hg₂_pos (by simpa using h1)
  have hgcd_eq : (x₁ * x₂).gcd l = g₂ * x₁.gcd (g₁ * l') := by
    rw [hx₂_eq, hl_eq, show x₁ * (g₂ * x₂') = g₂ * (x₁ * x₂') by ring, Nat.gcd_mul_left]
    congr 1; exact hcop_x₂'.gcd_mul_right_cancel x₁
  have hg₁_pos : 1 ≤ g₁ := Nat.div_pos (Nat.le_of_dvd hg hg₂g) hg₂_pos
  rw [hgcd_eq, hg_eq]
  constructor
  · intro h
    have h1 : x₁.gcd (g₁ * l') = g₁ := Nat.eq_of_mul_eq_mul_left hg₂_pos h
    have hd : g₁ ∣ x₁ := h1 ▸ Nat.gcd_dvd_left x₁ (g₁ * l')
    refine ⟨hd, ?_⟩
    rw [(Nat.mul_div_cancel' hd).symm, Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hg₁_pos (by simpa using h1)
  · rintro ⟨hd, hcop⟩
    congr 1
    conv_lhs => rw [(Nat.mul_div_cancel' hd).symm]
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

lemma div_gcd_dvd_of_dvd {g M x₂ : ℕ} (hg : 1 ≤ g) (hM : 1 ≤ M) (hgM : g ∣ M) :
    g / g.gcd x₂ ∣ M / M.gcd x₂ := by
  apply (dvd_mul_iff_div_gcd_dvd hg).mp
  exact hgM.trans ((dvd_mul_iff_div_gcd_dvd hM).mpr dvd_rfl)

lemma moebius_mul_eq_ite {u n : ℕ} :
    (ArithmeticFunction.moebius (u * n) : ℝ) =
      if n.Coprime u then (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius n : ℝ)
      else 0 := by
  by_cases hcop : n.Coprime u
  · rw [ite_eq_left hcop,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm]
    push_cast; rfl
  · rw [ite_eq_right hcop]
    have hnot_sq : ¬ Squarefree (u * n) := by
      have hg : u.gcd n ≠ 1 := fun h1 => hcop (Nat.coprime_iff_gcd_eq_one.mpr (by rwa [Nat.gcd_comm]))
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      intro hsq
      exact hp.not_isUnit (hsq p (Nat.mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left u n))
        (hpg.trans (Nat.gcd_dvd_right u n))))
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]

/-- Unified stripped `x`-sum bound with arbitrary interval bounds `L_k < x.1*x.2 ≤ U_k`,
    modulus `g*m₁ ∣ x.1*x.2`, and gcd constraint `(x.1*x.2).gcd l = g`. -/
theorem x_sum_strip_Ioc_bound {K_M : ℝ} (hKM : 0 < K_M)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K_M * (X : ℝ) ^ (4 / 5 : ℝ))
    (N a q J K l g m₁ L_k U_k : ℕ) (B : ℝ)
    (hN : 3 ≤ N) (ha : 1 ≤ a) (hq : 1 ≤ q) (hJ : 1 ≤ J)
    (hl : 1 ≤ l) (hg : 1 ≤ g) (hgl : g ∣ l) (hm₁ : 1 ≤ m₁)
    (hB : 1 ≤ B)
    (hτ1 : ((g * m₁).divisors.card : ℝ) ≤ B)
    (hτ2 : ∀ u : ℕ, 1 ≤ u → u ≤ g * m₁ →
      ((u * (a * q * N) * (l / g)).divisors.card : ℝ) ≤ B) :
    |∑ x ∈ (S_fn N a q J).filter (fun x : ℕ × ℕ =>
        K < x.1 * x.2 ∧ L_k < x.1 * x.2 ∧ x.1 * x.2 ≤ U_k ∧
        (x.1 * x.2).gcd l = g ∧ g * m₁ ∣ x.1 * x.2),
      w_fn x / ((x.1 * x.2 : ℕ) : ℝ)| ≤
      2 * K_M * B ^ 3 * (3 + Real.log (N : ℝ)) ^ 3 *
        (((g * m₁ : ℕ) : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ) / ((g * m₁ : ℕ) : ℝ) := by
  classical
  let M := g * m₁
  have hM : 1 ≤ M := Nat.mul_pos hg hm₁
  have hl'_pos : 1 ≤ l / g := Nat.div_pos (Nat.le_of_dvd hl hgl) hg
  have hN1 : 1 ≤ N := by omega
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  -- Rewrite double sum over x = (x₁, x₂) as outer sum over x₂ ∈ Icc (J+1) N
  let P_x : ℕ → ℕ → Prop := fun x₁ x₂ =>
    x₁ * x₂ ≤ N ∧ (x₁ * x₂).Coprime (a * q * N) ∧
    K < x₁ * x₂ ∧ L_k < x₁ * x₂ ∧ x₁ * x₂ ≤ U_k ∧
    (x₁ * x₂).gcd l = g ∧ M ∣ x₁ * x₂
  have hswap : (∑ x ∈ (S_fn N a q J).filter (fun x : ℕ × ℕ =>
        K < x.1 * x.2 ∧ L_k < x.1 * x.2 ∧ x.1 * x.2 ≤ U_k ∧
        (x.1 * x.2).gcd l = g ∧ M ∣ x.1 * x.2),
      w_fn x / ((x.1 * x.2 : ℕ) : ℝ)) =
      ∑ x₂ ∈ Finset.Icc (J + 1) N, (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
        ∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ => P_x x₁ x₂),
          (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ) := by
    unfold S_fn
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    have hiff : ((x₁ * x₂ ≤ N ∧ (x₁ * x₂).Coprime (a * q * N)) ∧
        K < x₁ * x₂ ∧ L_k < x₁ * x₂ ∧ x₁ * x₂ ≤ U_k ∧ (x₁ * x₂).gcd l = g ∧ M ∣ x₁ * x₂) ↔
        P_x x₁ x₂ := by dsimp only [P_x]; tauto
    by_cases hp : P_x x₁ x₂
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      unfold w_fn; push_cast; ring
    · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
  rw [hswap]
  -- Bound inner x₁ sum for each x₂
  have hinner (x₂ : ℕ) (hx₂m : x₂ ∈ Finset.Icc (J + 1) N) :
      |∑ x₁ ∈ (Finset.Icc (J + 1) N).filter (fun x₁ => P_x x₁ x₂),
        (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)| ≤
      2 * K_M * B ^ 2 * (3 + Real.log (N : ℝ)) *
        ((M.gcd x₂ : ℝ) / (M : ℝ)) * ((M : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ) := by
    have hx₂1 : 1 ≤ x₂ := by have := (Finset.mem_Icc.mp hx₂m).1; omega
    set u := M / M.gcd x₂
    have hu1 : 1 ≤ u := Nat.div_pos (Nat.gcd_le_left x₂ hM) (Nat.gcd_pos_of_pos_left x₂ hM)
    have hu_le_M : u ≤ M := Nat.div_le_self M (M.gcd x₂)
    set g₁ := g / x₂.gcd g
    have hg₁_dvd_u : g₁ ∣ u := by
      change g / x₂.gcd g ∣ M / M.gcd x₂
      rw [Nat.gcd_comm x₂ g]
      exact div_gcd_dvd_of_dvd hg hM (dvd_mul_right g m₁)
    by_cases hcond : x₂.gcd l ∣ g ∧ x₂.Coprime (a * q * N) ∧
        (u / g₁).Coprime (l / g) ∧ u.Coprime (a * q * N)
    · obtain ⟨hx₂g, hx₂N, hug_cop, huN⟩ := hcond
      set L₁ := max J (max (K / x₂) (L_k / x₂))
      set U₁ := min (N / x₂) (U_k / x₂)
      have hL₁_ge_J : J ≤ L₁ := le_max_left _ _
      have hU₁_le_N : U₁ ≤ N := (min_le_left _ _).trans (Nat.div_le_self N x₂)
      have hset : (Finset.Icc (J + 1) N).filter (fun x₁ => P_x x₁ x₂) =
          (Finset.Ioc L₁ U₁).filter (fun x₁ => u ∣ x₁ ∧ (x₁ / u).Coprime (a * q * N * (l / g))) := by
        ext x₁
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, P_x]
        have hK_iff : K < x₁ * x₂ ↔ K / x₂ < x₁ := (Nat.div_lt_iff_lt_mul hx₂1).symm
        have hLk_iff : L_k < x₁ * x₂ ↔ L_k / x₂ < x₁ := (Nat.div_lt_iff_lt_mul hx₂1).symm
        have hN_iff : x₁ * x₂ ≤ N ↔ x₁ ≤ N / x₂ := (Nat.le_div_iff_mul_le hx₂1).symm
        have hUk_iff : x₁ * x₂ ≤ U_k ↔ x₁ ≤ U_k / x₂ := (Nat.le_div_iff_mul_le hx₂1).symm
        have hgcd_iff := gcd_mul_eq_iff hx₂1 hl hg hgl hx₂g (x₁ := x₁)
        have hM_iff := dvd_mul_iff_div_gcd_dvd hM (a := x₁) (b := x₂)
        constructor
        · rintro ⟨⟨hJx, _⟩, hxN, hcopN, hKx, hLx, hUx, hgcd, hMx⟩
          have hL1 : L₁ < x₁ := by
            simp only [L₁, max_lt_iff]
            exact ⟨by omega, hK_iff.mp hKx, hLk_iff.mp hLx⟩
          have hU1 : x₁ ≤ U₁ := le_min (hN_iff.mp hxN) (hUk_iff.mp hUx)
          have hux : u ∣ x₁ := hM_iff.mp hMx
          have hcopl' := (hgcd_iff.mp hgcd).2
          have hquot : x₁ / g₁ = (u / g₁) * (x₁ / u) := by
            conv_lhs => rw [(Nat.mul_div_cancel' hux).symm]
            exact (Nat.div_mul_right_comm hg₁_dvd_u (x₁ / u)).symm
          rw [hquot, Nat.coprime_mul_iff_left] at hcopl'
          have hcopN1 : x₁.Coprime (a * q * N) := (Nat.coprime_mul_iff_left.mp hcopN).1
          exact ⟨⟨hL1, hU1⟩, hux,
            (hcopN1.coprime_dvd_left (Nat.div_dvd_of_dvd hux)).mul_right hcopl'.2⟩
        · rintro ⟨⟨hL1, hU1⟩, hux, hcop⟩
          have hJx : J + 1 ≤ x₁ := by
            have : J < x₁ := lt_of_le_of_lt (le_max_left _ _) hL1; omega
          have hxN : x₁ * x₂ ≤ N := hN_iff.mpr (hU1.trans (min_le_left _ _))
          have hUx : x₁ * x₂ ≤ U_k := hUk_iff.mpr (hU1.trans (min_le_right _ _))
          have hKx : K < x₁ * x₂ := hK_iff.mpr
            (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL1)
          have hLx : L_k < x₁ * x₂ := hLk_iff.mpr
            (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hL1)
          have hx₁_le_N : x₁ ≤ N := (Nat.le_mul_of_pos_right x₁ hx₂1).trans hxN
          have hx₁_eq : x₁ = u * (x₁ / u) := (Nat.mul_div_cancel' hux).symm
          have hcopN1 : x₁.Coprime (a * q * N) := by
            rw [hx₁_eq]
            exact huN.mul_left (hcop.coprime_dvd_right (dvd_mul_right _ _))
          have hcopl' : (x₁ / g₁).Coprime (l / g) := by
            have hquot : x₁ / g₁ = (u / g₁) * (x₁ / u) := by
              conv_lhs => rw [hx₁_eq]
              exact (Nat.div_mul_right_comm hg₁_dvd_u (x₁ / u)).symm
            rw [hquot]
            exact hug_cop.mul_left (hcop.coprime_dvd_right (dvd_mul_left _ _))
          exact ⟨⟨hJx, hx₁_le_N⟩, hxN, hcopN1.mul_left hx₂N, hKx, hLx, hUx,
            hgcd_iff.mpr ⟨hg₁_dvd_u.trans hux, hcopl'⟩, hM_iff.mpr hux⟩
      set P := u * (a * q * N) * (l / g)
      have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.mul_pos hu1 (Nat.mul_pos (Nat.mul_pos ha hq) hN1)) hl'_pos
      have hrew : (∑ x₁ ∈ (Finset.Ioc L₁ U₁).filter (fun x₁ => u ∣ x₁ ∧ (x₁ / u).Coprime (a * q * N * (l / g))),
          (ArithmeticFunction.moebius x₁ : ℝ) / (x₁ : ℝ)) =
          ((ArithmeticFunction.moebius u : ℝ) / (u : ℝ)) *
            ∑ n ∈ (Finset.Ioc (L₁ / u) (U₁ / u)).filter (fun n => n.Coprime P),
              (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum]
        have hbij : (Finset.Ioc L₁ U₁).filter (fun x₁ => u ∣ x₁ ∧ (x₁ / u).Coprime (a * q * N * (l / g))) =
            ((Finset.Ioc (L₁ / u) (U₁ / u)).filter (fun n => n.Coprime (a * q * N * (l / g)))).image (u * ·) := by
          ext x₁
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hlo, hhi⟩, hux, hcop⟩
            refine ⟨x₁ / u, ⟨⟨?_, ?_⟩, hcop⟩, Nat.mul_div_cancel' hux⟩
            · rw [Nat.div_lt_iff_lt_mul hu1, mul_comm, Nat.mul_div_cancel' hux]; exact hlo
            · exact Nat.div_le_div_right hhi
          · rintro ⟨n, ⟨⟨hlo, hhi⟩, hcop⟩, rfl⟩
            refine ⟨⟨?_, ?_⟩, dvd_mul_right u n, by rwa [Nat.mul_div_cancel_left n hu1]⟩
            · rw [Nat.div_lt_iff_lt_mul hu1] at hlo; linarith
            · rw [Nat.le_div_iff_mul_le hu1] at hhi; linarith
        rw [hbij, Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hu1 h)]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hPiff : n.Coprime P ↔ n.Coprime (a * q * N * (l / g)) ∧ n.Coprime u := by
          dsimp only [P]
          simp only [Nat.coprime_mul_iff_right]
          tauto
        by_cases hc1 : n.Coprime (a * q * N * (l / g))
        · by_cases hc2 : n.Coprime u
          · rw [ite_eq_left hc1, ite_eq_left (hPiff.mpr ⟨hc1, hc2⟩), moebius_mul_eq_ite, ite_eq_left hc2]
            push_cast; ring
          · rw [ite_eq_left hc1, ite_eq_right (fun h => hc2 (hPiff.mp h).2), moebius_mul_eq_ite,
                ite_eq_right hc2, zero_div]
        · rw [ite_eq_right hc1, ite_eq_right (fun h => hc1 (hPiff.mp h).1)]
      rw [hset, hrew, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
      have hμu : |(ArithmeticFunction.moebius u : ℝ)| / (u : ℝ) ≤ (u : ℝ)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := u)) (Nat.cast_nonneg u)
      have htail := mobiusCoprimeHarmonicClamped_45 hKM hm P (L₁ / u) (U₁ / u) (by omega)
      have hPτ : (P.divisors.card : ℝ) ≤ B := hτ2 u hu1 hu_le_M
      have hlog_le : Real.log ((max 1 (U₁ / u) : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        have hle : max 1 (U₁ / u) ≤ N := max_le hN1 ((Nat.div_le_self U₁ u).trans hU₁_le_N)
        exact Real.log_le_log (by exact_mod_cast (show 0 < max 1 (U₁ / u) by omega)) (by exact_mod_cast hle)
      have hfp : (u : ℝ)⁻¹ * ((max 1 (L₁ / u) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤
          2 * (u : ℝ)⁻¹ * ((M : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ) := by
        have hmono : ((max 1 (L₁ / u) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤
            ((max 1 (J / u) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) := by
          apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < max 1 (J / u) by omega))
          · exact_mod_cast max_le_max_left 1 (Nat.div_le_div_right hL₁_ge_J)
          · norm_num
        have hstep1 := (mul_le_mul_of_nonneg_left hmono (by positivity)).trans
          (floorPower_15 J u hJ hu1)
        refine hstep1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hu_le_M) (Nat.cast_nonneg J)) (by norm_num)
      have hu_inv : (u : ℝ)⁻¹ = (M.gcd x₂ : ℝ) / (M : ℝ) := by
        have hM_eq : (u : ℝ) * (M.gcd x₂ : ℝ) = (M : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left M x₂)
        have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hu1
        have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
        field_simp [hu0, hM0]
        linarith
      calc
        _ ≤ (u : ℝ)⁻¹ * (K_M * (P.divisors.card : ℝ) ^ 2 *
              ((max 1 (L₁ / u) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) *
              (3 + Real.log ((max 1 (U₁ / u) : ℕ) : ℝ))) :=
            mul_le_mul hμu htail (abs_nonneg _) (by positivity)
        _ = K_M * (P.divisors.card : ℝ) ^ 2 *
              ((u : ℝ)⁻¹ * ((max 1 (L₁ / u) : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) *
              (3 + Real.log ((max 1 (U₁ / u) : ℕ) : ℝ)) := by ring
        _ ≤ K_M * B ^ 2 * (2 * (u : ℝ)⁻¹ * ((M : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ)) *
              (3 + Real.log (N : ℝ)) := by
            have hPsq : (P.divisors.card : ℝ) ^ 2 ≤ B ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hPτ 2
            have hlog3 : 3 + Real.log ((max 1 (U₁ / u) : ℕ) : ℝ) ≤ 3 + Real.log (N : ℝ) := by
              linarith
            have hlog_pos : 0 ≤ 3 + Real.log ((max 1 (U₁ / u) : ℕ) : ℝ) := by
              have : 0 ≤ Real.log ((max 1 (U₁ / u) : ℕ) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast le_max_left 1 (U₁ / u))
              linarith
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hPsq hKM.le) hfp (by positivity) (by positivity))
              hlog3 hlog_pos (by positivity)
        _ = _ := by rw [hu_inv]; ring
    · have hemp : (Finset.Icc (J + 1) N).filter (fun x₁ => P_x x₁ x₂) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x₁ _ hp
        obtain ⟨_, hcopN, _, _, _, hgcd, hMx⟩ := hp
        apply hcond
        have hx₂g : x₂.gcd l ∣ g := by
          rw [← hgcd]
          exact Nat.dvd_gcd ((Nat.gcd_dvd_left x₂ l).trans (dvd_mul_left x₂ x₁)) (Nat.gcd_dvd_right x₂ l)
        have hx₂N : x₂.Coprime (a * q * N) := (Nat.coprime_mul_iff_left.mp hcopN).2
        have hux : u ∣ x₁ := (dvd_mul_iff_div_gcd_dvd hM).mp hMx
        have hcopl' := ((gcd_mul_eq_iff hx₂1 hl hg hgl hx₂g).mp hgcd).2
        have hquot : x₁ / g₁ = (u / g₁) * (x₁ / u) := by
          conv_lhs => rw [(Nat.mul_div_cancel' hux).symm]
          exact (Nat.div_mul_right_comm hg₁_dvd_u (x₁ / u)).symm
        rw [hquot, Nat.coprime_mul_iff_left] at hcopl'
        have huN : u.Coprime (a * q * N) :=
          (Nat.coprime_mul_iff_left.mp hcopN).1.coprime_dvd_left hux
        exact ⟨hx₂g, hx₂N, hcopl'.1, huN⟩
      rw [hemp, Finset.sum_empty, abs_zero]
      positivity
  -- Sum over x₂ ∈ Icc (J+1) N
  have hx2_sum : (∑ x₂ ∈ Finset.Icc (J + 1) N,
      (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * (M.gcd x₂ : ℝ)) ≤
      B * (3 + Real.log (N : ℝ)) ^ 2 := by
    have hstep1 : (∑ x₂ ∈ Finset.Icc (J + 1) N,
        (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * (M.gcd x₂ : ℝ)) ≤
        ∑ c ∈ M.divisors, (c : ℝ) * ∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => c ∣ x₂),
          Real.log (N : ℝ) / (x₂ : ℝ) := by
      have hterm (x₂ : ℕ) (hx₂ : x₂ ∈ Finset.Icc (J + 1) N) :
          (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * (M.gcd x₂ : ℝ) ≤
          ∑ c ∈ M.divisors, if c ∣ x₂ then (c : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) else 0 := by
        have hmem : M.gcd x₂ ∈ M.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left M x₂, Nat.ne_of_gt hM⟩
        have hle_log : ArithmeticFunction.vonMangoldt x₂ ≤ Real.log (N : ℝ) := by
          have hx2N := (Finset.mem_Icc.mp hx₂).2
          have hx2_1 : 1 ≤ x₂ := by have := (Finset.mem_Icc.mp hx₂).1; omega
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hx2_1) (by exact_mod_cast hx2N))
        have hsingle : (M.gcd x₂ : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) ≤
            ∑ c ∈ M.divisors, if c ∣ x₂ then (c : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) else 0 := by
          have := Finset.single_le_sum (f := fun c => if c ∣ x₂ then (c : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) else 0)
            (fun c _ => by split_ifs <;> positivity) hmem
          simpa [Nat.gcd_dvd_right M x₂] using this
        calc (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * (M.gcd x₂ : ℝ)
            = (M.gcd x₂ : ℝ) * (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) := by ring
          _ ≤ (M.gcd x₂ : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_log (Nat.cast_nonneg x₂))
                (Nat.cast_nonneg _)
          _ ≤ _ := hsingle
      calc
        _ ≤ ∑ x₂ ∈ Finset.Icc (J + 1) N, ∑ c ∈ M.divisors,
              if c ∣ x₂ then (c : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) else 0 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ x₂ ∈ Finset.Icc 1 N, ∑ c ∈ M.divisors,
              if c ∣ x₂ then (c : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x₂ hx₂ => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx₂).1; omega,
                (Finset.mem_Icc.mp hx₂).2⟩)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        _ = ∑ c ∈ M.divisors, ∑ x₂ ∈ Finset.Icc 1 N,
              if c ∣ x₂ then (c : ℝ) * (Real.log (N : ℝ) / (x₂ : ℝ)) else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
    have hstep2 : ∀ c ∈ M.divisors,
        (c : ℝ) * (∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => c ∣ x₂), Real.log (N : ℝ) / (x₂ : ℝ)) ≤
        (3 + Real.log (N : ℝ)) ^ 2 := by
      intro c hc
      have hc1 : 1 ≤ c := Nat.pos_of_mem_divisors hc
      have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
      have hbij : (∑ x₂ ∈ (Finset.Icc 1 N).filter (fun x₂ => c ∣ x₂), Real.log (N : ℝ) / (x₂ : ℝ)) =
          (Real.log (N : ℝ) / (c : ℝ)) * ∑ t ∈ Finset.Icc 1 (N / c), (1 : ℝ) / (t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (· / c) (c * ·) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxI, hcx⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hxI).1 hcx) hc1,
            Nat.div_le_div_right (Finset.mem_Icc.mp hxI).2⟩
        · intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hc1 h1, (Nat.le_div_iff_mul_le hc1).mp h2 |> fun h => by rwa [mul_comm]⟩,
            dvd_mul_right c t⟩
        · intro x hx; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
        · intro t _; exact Nat.mul_div_cancel_left t hc1
        · intro x hx
          have hx_eq : (x : ℝ) = (c : ℝ) * ((x / c : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2).symm
          rw [hx_eq]; ring
      rw [hbij, ← mul_assoc, mul_div_cancel₀ _ hc0.ne']
      have hharm : (∑ t ∈ Finset.Icc 1 (N / c), (1 : ℝ) / (t : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
        refine (harmonic_sum_le (N / c)).trans ?_
        rcases Nat.eq_zero_or_pos (N / c) with h0 | hp
        · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
        · apply add_le_add le_rfl
          exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast Nat.div_le_self N c)
      have h1 := mul_le_mul_of_nonneg_left hharm hlogN_nn
      nlinarith
    calc _ ≤ ∑ c ∈ M.divisors, (3 + Real.log (N : ℝ)) ^ 2 :=
          hstep1.trans (Finset.sum_le_sum hstep2)
      _ = (M.divisors.card : ℝ) * (3 + Real.log (N : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ B * (3 + Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hτ1 (by positivity)
  -- Final assembly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x₂ ∈ Finset.Icc (J + 1) N,
          (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) *
            (2 * K_M * B ^ 2 * (3 + Real.log (N : ℝ)) *
              ((M.gcd x₂ : ℝ) / (M : ℝ)) * ((M : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ)) := by
        apply Finset.sum_le_sum
        intro x₂ hx₂
        rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg x₂))]
        exact mul_le_mul_of_nonneg_left (hinner x₂ hx₂)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg x₂))
    _ = (2 * K_M * B ^ 2 * (3 + Real.log (N : ℝ)) * ((M : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ) / (M : ℝ)) *
          ∑ x₂ ∈ Finset.Icc (J + 1) N, (ArithmeticFunction.vonMangoldt x₂ / (x₂ : ℝ)) * (M.gcd x₂ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by ring
    _ ≤ (2 * K_M * B ^ 2 * (3 + Real.log (N : ℝ)) * ((M : ℝ) / (J : ℝ)) ^ (1 / 5 : ℝ) / (M : ℝ)) *
          (B * (3 + Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hx2_sum (by positivity)
    _ = _ := by ring

end

end GoldbachDenseDivisors
