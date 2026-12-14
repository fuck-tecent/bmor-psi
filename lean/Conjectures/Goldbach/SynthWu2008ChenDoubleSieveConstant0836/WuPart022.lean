import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart016
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart017
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart018

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrimePowerCharacters

open AnalyticNumberTheory.LargeSieve


open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

open AnalyticNumberTheory.Sieve



open ArithmeticFunction

noncomputable def liuPanPrimePowerJ9Mass (Q : ℕ) : ℝ :=
  ∑ d ∈ range (Q + 1),
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d

theorem liuPanPrimePowerJ9_term_squarefree (d : ℕ) (hd : Squarefree d) :
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d =
      ∏ p ∈ d.primeFactors, (9 : ℝ) / p := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hd
  have hdprod : d = ∏ p ∈ d.primeFactors, p := by
    have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      Nat.prod_primeFactors_pow_factorization hd0
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hprod
      _ = ∏ p ∈ d.primeFactors, p := by
        apply prod_congr rfl
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree hd
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
          pow_one]
  have hmu : (((moebius d : ℤ) : ℝ) ^ 2) = 1 := by
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd]
    norm_num
  calc
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d =
        (∏ p ∈ d.primeFactors, (9 : ℝ)) /
          (∏ p ∈ d.primeFactors, (p : ℝ)) := by
      rw [hmu, ← prod_const, ← Nat.cast_prod, ← hdprod]
      norm_num
    _ = ∏ p ∈ d.primeFactors, (9 : ℝ) / p := by
      rw [← prod_div_distrib]

theorem liuPanPrimePowerJ9_term_non_squarefree (d : ℕ)
    (hd : ¬Squarefree d) :
    (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d = 0 := by
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  norm_num

theorem liuPanPrimePowerJ9Mass_le_prod_one_add (Q : ℕ) :
    liuPanPrimePowerJ9Mass Q ≤
      ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
        (1 + (9 : ℝ) / p) := by
  unfold liuPanPrimePowerJ9Mass
  calc
    (∑ d ∈ range (Q + 1),
        (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d) =
        ∑ d ∈ range (Q + 1),
          if Squarefree d then
            (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d
          else 0 := by
      apply sum_congr rfl
      intro d hd
      by_cases hds : Squarefree d
      · rw [ite_eq_left hds]
      · rw [ite_eq_right hds, liuPanPrimePowerJ9_term_non_squarefree d hds]
    _ = ∑ d ∈ (range (Q + 1)).filter Squarefree,
        (((moebius d : ℤ) : ℝ) ^ 2) * (9 : ℝ) ^ d.primeFactors.card / d := by
      rw [sum_filter]
    _ = ∑ d ∈ (range (Q + 1)).filter Squarefree,
        ∏ p ∈ d.primeFactors, (9 : ℝ) / p := by
      apply sum_congr rfl
      intro d hd
      exact liuPanPrimePowerJ9_term_squarefree d (mem_filter.mp hd).2
    _ ≤ ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
        (1 + (9 : ℝ) / p) := by
      exact sum_squarefree_prod_primeFactors_le_prod_one_add Q
        (fun p => (9 : ℝ) / p) fun p hp =>
          div_nonneg (by norm_num) (Nat.cast_nonneg p)

theorem liuPanPrimePowerJ9Mass_le_polylog :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
      liuPanPrimePowerJ9Mass Q ≤
        C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hM⟩ :=
    AnalyticNumberTheory.Mertens.mertensSecond_nat
  let K : ℝ :=
    |AnalyticNumberTheory.Mertens.mertensSecondConstant| +
      C₁ / Real.log 2
  let C : ℝ :=
    max (1 / (Real.log 2) ^ (9 : ℝ)) (Real.exp (9 * K))
  have hlog2 : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hC : 0 < C := by
    dsimp [C]
    exact lt_max_of_lt_left
      (div_pos zero_lt_one (Real.rpow_pos_of_pos hlog2 9))
  refine ⟨C, hC, ?_⟩
  intro Q
  by_cases hQ : Q ≤ 1
  · have hmass : liuPanPrimePowerJ9Mass Q ≤ 1 := by
      calc
        liuPanPrimePowerJ9Mass Q ≤
            ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
              (1 + (9 : ℝ) / p) :=
          liuPanPrimePowerJ9Mass_le_prod_one_add Q
        _ = 1 := by
          rw [AnalyticNumberTheory.Mertens.primesUpTo_eq_empty_of_le_one hQ]
          simp
    have hQ2 : (2 : ℕ) ≤ Q + 2 := by omega
    have hlogpow :
        (Real.log 2) ^ (9 : ℝ) ≤
          (Real.log (Q + 2)) ^ (9 : ℝ) := by
      exact Real.rpow_le_rpow (le_of_lt hlog2)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hQ2))
        (by norm_num)
    calc
      liuPanPrimePowerJ9Mass Q ≤ 1 := hmass
      _ = 1 / (Real.log 2) ^ (9 : ℝ) *
          (Real.log 2) ^ (9 : ℝ) := by
        field_simp [(Real.rpow_pos_of_pos hlog2 9).ne']
      _ ≤ 1 / (Real.log 2) ^ (9 : ℝ) *
          (Real.log (Q + 2)) ^ (9 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogpow
          (div_nonneg zero_le_one
            (Real.rpow_nonneg (le_of_lt hlog2) 9))
      _ ≤ C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (le_max_left (1 / (Real.log 2) ^ (9 : ℝ))
            (Real.exp (9 * K)))
          (Real.rpow_nonneg (Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ Q + 2 by omega))) 9)
  · have hQ2 : 2 ≤ Q := by omega
    have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos hQ1
    have hM' :
        |AnalyticNumberTheory.Mertens.primeReciprocalSum Q -
          (Real.log (Real.log (Q : ℝ)) +
            AnalyticNumberTheory.Mertens.mertensSecondConstant)| ≤
          C₁ / Real.log (Q : ℝ) :=
      hM Q hQ2
    have hpRS :
        AnalyticNumberTheory.Mertens.primeReciprocalSum Q ≤
          Real.log (Real.log (Q : ℝ)) + K := by
      have hupper :
          AnalyticNumberTheory.Mertens.primeReciprocalSum Q ≤
            Real.log (Real.log (Q : ℝ)) +
              AnalyticNumberTheory.Mertens.mertensSecondConstant +
                C₁ / Real.log (Q : ℝ) := by
        linarith [(abs_le.mp hM').2]
      have hconst :
          AnalyticNumberTheory.Mertens.mertensSecondConstant ≤
            |AnalyticNumberTheory.Mertens.mertensSecondConstant| :=
        le_abs_self _
      have hquot : C₁ / Real.log (Q : ℝ) ≤ C₁ / Real.log 2 := by
        exact div_le_div_of_nonneg_left (le_of_lt hC₁) hlog2
          (Real.log_le_log (by norm_num) (by exact_mod_cast hQ2))
      dsimp [K]
      linarith
    have hsum :
        (∑ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
          (9 : ℝ) / p) =
          9 * AnalyticNumberTheory.Mertens.primeReciprocalSum Q := by
      unfold AnalyticNumberTheory.Mertens.primeReciprocalSum
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    have hlogle :
        (Real.log (Q : ℝ)) ^ (9 : ℝ) ≤
          (Real.log (Q + 2)) ^ (9 : ℝ) := by
      exact Real.rpow_le_rpow (le_of_lt hlogQ)
        (Real.log_le_log (by positivity)
          (by exact_mod_cast (show Q ≤ Q + 2 by omega)))
        (by norm_num)
    have hu :
        ∀ p : ℕ, 0 ≤ (9 : ℝ) / p := fun p =>
      div_nonneg (by norm_num) (Nat.cast_nonneg p)
    calc
      liuPanPrimePowerJ9Mass Q ≤
          ∏ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
            (1 + (9 : ℝ) / p) :=
        liuPanPrimePowerJ9Mass_le_prod_one_add Q
      _ ≤ Real.exp
          (∑ p ∈ AnalyticNumberTheory.Mertens.primesUpTo Q,
            (9 : ℝ) / p) :=
        Real.prod_one_add_le_exp_sum
          (AnalyticNumberTheory.Mertens.primesUpTo Q) hu
      _ = Real.exp
          (9 * AnalyticNumberTheory.Mertens.primeReciprocalSum Q) := by
        rw [hsum]
      _ ≤ Real.exp (9 * (Real.log (Real.log (Q : ℝ)) + K)) := by
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hpRS (by norm_num))
      _ = Real.exp (9 * K) * (Real.log (Q : ℝ)) ^ (9 : ℝ) := by
        calc
          Real.exp (9 * (Real.log (Real.log (Q : ℝ)) + K)) =
              Real.exp (9 * Real.log (Real.log (Q : ℝ)) + 9 * K) := by
            congr 1
            ring
          _ = Real.exp (9 * Real.log (Real.log (Q : ℝ))) *
                Real.exp (9 * K) := by
            rw [Real.exp_add]
          _ = (Real.log (Q : ℝ)) ^ (9 : ℝ) * Real.exp (9 * K) := by
            rw [show 9 * Real.log (Real.log (Q : ℝ)) =
              Real.log (Real.log (Q : ℝ)) * 9 by ring,
              Real.exp_mul, Real.exp_log hlogQ]
          _ = Real.exp (9 * K) * (Real.log (Q : ℝ)) ^ (9 : ℝ) := by
            ring
      _ ≤ C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
        exact mul_le_mul
          (le_max_right (1 / (Real.log 2) ^ (9 : ℝ))
            (Real.exp (9 * K)))
          hlogle
          (Real.rpow_nonneg (le_of_lt hlogQ) 9)
          (le_of_lt hC)

end MathlibNt.SieveTheory.LiuWeight

end

section

-- Source: MathlibNt.SieveTheory.Distribution.BombieriVinogradov

namespace MathlibNt.SieveTheory.BombieriVinogradov

open Real Finset Filter

open scoped Classical BigOperators

noncomputable def trueLogarithmicIntegral (x : ℝ) : ℝ :=
  LiuWeight.liuLogarithmicIntegral (2 / Real.log 2) x

def primesInAP (x q l : ℕ) : ℕ :=
  ((range (x + 1)).filter (fun p => p.Prime ∧ p ≡ l [MOD q])).card

noncomputable def standardPrimeAPError (x q l : ℕ) : ℝ :=
  (primesInAP x q l : ℝ) - trueLogarithmicIntegral x / Nat.totient q

noncomputable def standardPrimeAPMaxError (x q : ℕ) : ℝ :=
  let S := AnalyticNumberTheory.Sieve.unitResidues q
  if h : S.Nonempty then
    (S.image (fun l => |standardPrimeAPError x q l|)).max'
      (Finset.image_nonempty.mpr h)
  else 0

theorem standardPrimeAPMaxError_one (x : ℕ) :
    standardPrimeAPMaxError x 1 = |standardPrimeAPError x 1 0| := by
  simp [standardPrimeAPMaxError, AnalyticNumberTheory.Sieve.unitResidues]

theorem abs_standardPrimeAPError_le_max {x q l : ℕ}
    (hl : l ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |standardPrimeAPError x q l| ≤ standardPrimeAPMaxError x q := by
  unfold standardPrimeAPMaxError
  dsimp only
  have hS : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty := ⟨l, hl⟩
  rw [dite_eq_left hS]
  exact Finset.le_max' ((AnalyticNumberTheory.Sieve.unitResidues q).image
    (fun l => |standardPrimeAPError x q l|)) _
    (Finset.mem_image.mpr ⟨l, hl, rfl⟩)

noncomputable def standardPrimeAPPrefixMaxError (x q : ℕ) : ℝ :=
  ((range (x + 1)).image (fun y => standardPrimeAPMaxError y q)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

theorem standardPrimeAPMaxError_le_prefixMaxError (x q : ℕ) :
    standardPrimeAPMaxError x q ≤ standardPrimeAPPrefixMaxError x q := by
  unfold standardPrimeAPPrefixMaxError
  exact Finset.le_max'
    ((range (x + 1)).image (fun y => standardPrimeAPMaxError y q)) _
    (Finset.mem_image.mpr ⟨x, by simp, rfl⟩)

theorem standardPrimeAPMaxError_nonneg (x q : ℕ) :
    0 ≤ standardPrimeAPMaxError x q := by
  by_cases hS : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty
  · obtain ⟨l, hl⟩ := hS
    exact (abs_nonneg _).trans (abs_standardPrimeAPError_le_max hl)
  · simp [standardPrimeAPMaxError, hS]

theorem standardPrimeAPPrefixMaxError_nonneg (x q : ℕ) :
    0 ≤ standardPrimeAPPrefixMaxError x q :=
  (standardPrimeAPMaxError_nonneg x q).trans
    (standardPrimeAPMaxError_le_prefixMaxError x q)

def StandardBombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, 2 ≤ N →
        ∑ q ∈ Finset.Icc 1 (LiuWeight.panModulusCutoff N B),
          standardPrimeAPPrefixMaxError N q ≤
            C * (N : ℝ) / Real.log N ^ A

end MathlibNt.SieveTheory.BombieriVinogradov

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrimePowerLargeSieve

open AnalyticNumberTheory.LargeSieve


open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory

open Finset



theorem dirichletCharacter_eq_primitive_mul_coprimeIndicator {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) =
      χ.primitiveCharacter (n : ZMod χ.conductor) *
        (if n.Coprime (q / χ.conductor) then 1 else 0) := by
  have hq : χ.conductor * (q / χ.conductor) = q :=
    Nat.mul_div_cancel' χ.conductor_dvd_level
  by_cases hd : n.Coprime χ.conductor
  · by_cases hr : n.Coprime (q / χ.conductor)
    · have hnq : n.Coprime q := by
        rw [← hq, Nat.coprime_mul_iff_right]
        exact ⟨hd, hr⟩
      rw [ite_eq_left hr]
      simp only [mul_one]
      simpa using
        (χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
          (Nat.isCoprime_iff_coprime.mpr hnq)).symm
    · have hnq : ¬n.Coprime q := by
        rw [← hq, Nat.coprime_mul_iff_right]
        exact fun h => hr h.2
      rw [ite_eq_right hr]
      simp only [mul_zero]
      exact MulChar.map_nonunit χ ((ZMod.isUnit_iff_coprime n q).not.mpr hnq)
  · have hnq : ¬n.Coprime q := by
      rw [← hq, Nat.coprime_mul_iff_right]
      exact fun h => hd h.1
    rw [MulChar.map_nonunit χ ((ZMod.isUnit_iff_coprime n q).not.mpr hnq)]
    rw [MulChar.map_nonunit χ.primitiveCharacter
      ((ZMod.isUnit_iff_coprime n χ.conductor).not.mpr hd)]
    simp

theorem dirichletCharacter_norm_le_one (q : ℕ)
    (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  exact AnalyticNumberTheory.LargeSieve.dirichletChar_norm_le_one q χ a

namespace LiuWeight

open AnalyticNumberTheory.Sieve

theorem panModulusCutoff_sq_le
    (N : ℕ) (B : ℝ) (hN : 3 ≤ N) (hB : 0 ≤ B) :
    panModulusCutoff N B ^ 2 ≤ N := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hlog : (1 : ℝ) ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hNpos).2
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hN)
  have hden : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlog hB
  have hquot : (N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ B ≤
      (N : ℝ) ^ (1 / 2 : ℝ) :=
    div_le_self (Real.rpow_nonneg hNpos.le _) hden
  have hcut : (panModulusCutoff N B : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (by positivity)).trans hquot
  have hsqR : (panModulusCutoff N B : ℝ) ^ 2 ≤ (N : ℝ) := by
    calc
      (panModulusCutoff N B : ℝ) ^ 2 ≤
          ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcut 2
      _ = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
  exact_mod_cast hsqR

end LiuWeight

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.BombieriDavenport

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

theorem character_reducedResidues_bessel {q : ℕ} [NeZero q] (c : ℕ → ℂ) :
    (∑ χ : PrimitiveCharacter q,
        ‖∑ a ∈ reducedResidues q, c a * χ.1 (a : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a ∈ reducedResidues q, ‖c a‖ ^ 2 := by
  classical
  have hsum (χ : DirichletCharacter ℂ q) :
      (∑ x : ZMod q, c x.val * χ x) =
        ∑ a ∈ reducedResidues q, c a * χ (a : ZMod q) := by
    rw [sum_zmod_eq_sum_range, reducedResidues, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    by_cases hcop : Nat.Coprime a q
    · simp [hcop]
    · have hnonunit : ¬ IsUnit (a : ZMod q) := by
        simpa only [ZMod.isUnit_iff_coprime] using hcop
      simp [hcop, χ.map_nonunit hnonunit]
  have hparseval := charParseval_units (fun x : ZMod q => star (c x.val))
  simp_rw [← star_mul, ← star_sum, norm_star] at hparseval
  rw [unitsSum_eq_reducedFracs] at hparseval
  have henergy :
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖c (a : ZMod q).val‖ ^ 2) =
      ∑ a ∈ reducedResidues q, ‖c a‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)]
  simp_rw [hsum] at hparseval
  rw [henergy] at hparseval
  exact (sum_primitive_le_sum_all
    (fun χ => ‖∑ a ∈ reducedResidues q, c a * χ (a : ZMod q)‖ ^ 2)
    (fun _ => sq_nonneg _)).trans_eq hparseval

theorem primitive_interval_gauss_inversion {q : ℕ} [NeZero q]
    (χ : PrimitiveCharacter q) (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ.1⁻¹ (primitiveGaussAddChar q) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ.1 (n : ZMod q)) =
      ∑ a ∈ reducedResidues q, χ.1⁻¹ (a : ZMod q) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n) := by
  let χi : PrimitiveCharacter q :=
    ⟨χ.1⁻¹, by change χ.1⁻¹.conductor = q; rw [DirichletCharacter.conductor_inv]; exact χ.2⟩
  calc
    gaussSum χ.1⁻¹ (primitiveGaussAddChar q) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ.1 (n : ZMod q))
        = ∑ n ∈ Finset.Icc (M + 1) (M + N),
            b n * (χi.1⁻¹ (n : ZMod q) *
              gaussSum χi.1 (primitiveGaussAddChar q)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            simp [χi]
            ring
    _ = ∑ n ∈ Finset.Icc (M + 1) (M + N), b n *
          (∑ a ∈ reducedResidues q,
            χi.1 (a : ZMod q) *
              charReal ((n : ℝ) * (a : ℝ) / (q : ℝ))) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [sum_reducedResidues_eq_invChar_mul_gaussSum χi n]
    _ = ∑ n ∈ Finset.Icc (M + 1) (M + N),
          ∑ a ∈ reducedResidues q,
            b n * (χi.1 (a : ZMod q) *
              charReal ((n : ℝ) * (a : ℝ) / (q : ℝ))) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.mul_sum]
    _ = ∑ a ∈ reducedResidues q, χ.1⁻¹ (a : ZMod q) *
          (∑ n ∈ Finset.Icc (M + 1) (M + N),
            (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            simp [χi]
            ring

noncomputable def primitiveCharacterInvEquiv (q : ℕ) :
    PrimitiveCharacter q ≃ PrimitiveCharacter q where
  toFun χ := ⟨χ.1⁻¹, by change χ.1⁻¹.conductor = q; rw [DirichletCharacter.conductor_inv]; exact χ.2⟩
  invFun χ := ⟨χ.1⁻¹, by change χ.1⁻¹.conductor = q; rw [DirichletCharacter.conductor_inv]; exact χ.2⟩
  left_inv χ := by ext; simp
  right_inv χ := by ext; simp

theorem weighted_primitive_modulus_le_reduced {q : ℕ} [NeZero q]
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
            b n * χ.1 (n : ZMod q)‖ ^ 2 ≤
      ∑ a ∈ reducedResidues q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n‖ ^ 2 := by
  let A : ℕ → ℂ := fun a =>
    ∑ n ∈ Finset.Icc (M + 1) (M + N),
      (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n
  have hB := character_reducedResidues_bessel (q := q) A
  have hterm : ∀ χ : PrimitiveCharacter q,
      (q : ℝ) * ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
        b n * χ.1 (n : ZMod q)‖ ^ 2 =
      ‖∑ a ∈ reducedResidues q, A a * χ.1⁻¹ (a : ZMod q)‖ ^ 2 := by
    intro χ
    have hi := primitive_interval_gauss_inversion χ b M N
    have hn := primitive_gaussSum_norm_sq
      (⟨χ.1⁻¹, by change χ.1⁻¹.conductor = q; rw [DirichletCharacter.conductor_inv]; exact χ.2⟩ : PrimitiveCharacter q)
    have hiNorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hi
    simp only [norm_mul] at hiNorm
    calc
      (q : ℝ) * ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          b n * χ.1 (n : ZMod q)‖ ^ 2 =
          ‖gaussSum χ.1⁻¹ (primitiveGaussAddChar q)‖ ^ 2 *
            ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
              b n * χ.1 (n : ZMod q)‖ ^ 2 := by rw [hn]
      _ = ‖∑ a ∈ reducedResidues q, χ.1⁻¹ (a : ZMod q) * A a‖ ^ 2 := by
        convert hiNorm using 1; ring
      _ = ‖∑ a ∈ reducedResidues q, A a * χ.1⁻¹ (a : ZMod q)‖ ^ 2 := by
        congr 2
        apply Finset.sum_congr rfl
        intro a ha
        ring
  have hsum :
      (q : ℝ) * ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
            b n * χ.1 (n : ZMod q)‖ ^ 2 ≤
        (q.totient : ℝ) * ∑ a ∈ reducedResidues q, ‖A a‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ χ : PrimitiveCharacter q,
          ‖∑ a ∈ reducedResidues q, A a * χ.1⁻¹ (a : ZMod q)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro χ hχ
            exact hterm χ
      _ ≤ _ := by
        have hle :
            (∑ χ : PrimitiveCharacter q,
              ‖∑ a ∈ reducedResidues q, A a * χ.1⁻¹ (a : ZMod q)‖ ^ 2) =
              ∑ χ : PrimitiveCharacter q,
                ‖∑ a ∈ reducedResidues q, A a * χ.1 (a : ZMod q)‖ ^ 2 := by
          exact Fintype.sum_equiv
            (primitiveCharacterInvEquiv q) _ _ (fun χ => by rfl)
        rw [hle]
        exact hB
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  calc
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ.1 (n : ZMod q)‖ ^ 2
        = ((q : ℝ) * ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ.1 (n : ZMod q)‖ ^ 2) /
            (q.totient : ℝ) := by ring
    _ ≤ ((q.totient : ℝ) * ∑ a ∈ reducedResidues q, ‖A a‖ ^ 2) /
          (q.totient : ℝ) := (div_le_div_iff_of_pos_right hφ).mpr hsum
    _ = ∑ a ∈ reducedResidues q, ‖A a‖ ^ 2 := by field_simp
    _ = _ := rfl

theorem sum_reducedResidues_eq_sum_reducedFareyIndices
    {β : Type*} [AddCommMonoid β] (Q : ℕ) (f : ℕ × ℕ → β) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ reducedResidues q, f (q, a)) =
      ∑ qa ∈ reducedFareyIndices Q, f qa := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨q, a⟩
    simp only [Finset.mem_sigma] at hx
    rw [mem_reducedFareyIndices]
    rcases Finset.mem_Icc.mp hx.1 with ⟨hq1, hqQ⟩
    rcases mem_reducedResidues.mp hx.2 with ⟨haq, hcop⟩
    exact ⟨hq1, hqQ, haq, hcop⟩
  · intro x hx y hy hxy
    rcases x with ⟨q, a⟩
    rcases y with ⟨r, b⟩
    cases hxy
    rfl
  · intro qa hqa
    rcases qa with ⟨q, a⟩
    rw [mem_reducedFareyIndices] at hqa
    refine ⟨⟨q, a⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨hqa.1, hqa.2.1⟩,
      mem_reducedResidues.mpr ⟨hqa.2.2.1, hqa.2.2.2⟩⟩
  · intro x hx
    rfl

theorem interval_additive_energy_reindex (b : ℤ → ℂ) (M : ℤ) (N Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ reducedResidues q,
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
        (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n‖ ^ 2) =
      ∑ qa ∈ reducedFareyIndices Q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * reducedFareyPoint qa) : ℂ) * b n‖ ^ 2 := by
  simpa only [reducedFareyPoint, mul_div_assoc] using
    sum_reducedResidues_eq_sum_reducedFareyIndices Q (fun qa =>
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
        (charReal ((n : ℝ) * (qa.2 : ℝ) / (qa.1 : ℝ)) : ℂ) * b n‖ ^ 2)

theorem weighted_primitive_bombieri_davenport (b : ℤ → ℂ) (M : ℤ)
    (N Q : ℕ) (hQ : 0 < Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
            b n * χ.1 (n : ZMod q)‖ ^ 2) ≤
      largeSieveBound N (1 / (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ reducedResidues q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      let : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
      exact weighted_primitive_modulus_le_reduced b M N
    _ = ∑ qa ∈ reducedFareyIndices Q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * reducedFareyPoint qa) : ℂ) * b n‖ ^ 2 := by
      exact interval_additive_energy_reindex b M N Q
    _ ≤ _ := largeSieveReducedFareyIndices M N Q hQ b

theorem weighted_primitive_bombieri_davenport_explicit (b : ℤ → ℂ) (M : ℤ)
    (N Q : ℕ) (hQ : 0 < Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
            b n * χ.1 (n : ZMod q)‖ ^ 2) ≤
      ((N : ℝ) +
        (2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12) *
          (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  have h := weighted_primitive_bombieri_davenport b M N Q hQ
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hOneDiv : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by
    field_simp [hQr]
  have hDivide (x : ℝ) : x / (1 / (Q : ℝ) ^ 2) = x * (Q : ℝ) ^ 2 := by
    field_simp [hQr]
  convert h using 1
  dsimp [largeSieveBound]
  rw [hOneDiv, hDivide]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrefixMaximal

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

def primitiveLargeSieveConstant (N Q : ℕ) : ℝ :=
  (N : ℝ) +
    (2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12) *
      (Q : ℝ) ^ 2

theorem weighted_primitive_bombieri_davenport_explicit' (b : ℤ → ℂ) (M : ℤ)
    (N Q : ℕ) (hQ : 0 < Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
            b n * χ.1 (n : ZMod q)‖ ^ 2) ≤
      primitiveLargeSieveConstant N Q *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  simpa [primitiveLargeSieveConstant] using
    weighted_primitive_bombieri_davenport_explicit b M N Q hQ

theorem primitiveLargeSieveConstant_mono_left {N₁ N₂ Q : ℕ} (hN : N₁ ≤ N₂) :
    primitiveLargeSieveConstant N₁ Q ≤ primitiveLargeSieveConstant N₂ Q := by
  unfold primitiveLargeSieveConstant
  gcongr

theorem norm_finset_sum_sq_le_card_mul_sum_norm_sq
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le s z
  have hsq : ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 := hsq
    _ = (∑ i ∈ s, ‖z i‖ * 1) ^ 2 := by simp
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * ∑ _i ∈ s, (1 : ℝ) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖z i‖) (fun _ => 1)
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
      simp [mul_comm]

open scoped ComplexConjugate in

theorem finiteComplexCauchy
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := by
  let x : EuclideanSpace ℂ ↥s := WithLp.toLp 2 (fun i => conj (a i.1))
  let y : EuclideanSpace ℂ ↥s := WithLp.toLp 2 (fun i => b i.1)
  have hi : inner ℂ x y = ∑ i ∈ s, a i * b i := by
    rw [PiLp.inner_apply]
    simp only [x, y, RCLike.inner_apply]
    rw [Finset.sum_subtype s (fun i => by rfl)]
    apply Finset.sum_congr rfl
    intro i hi
    simp
    ring
  have hx : ‖x‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : ↥s, ‖conj (a i.1)‖ ^ 2) = _
    simp only [Complex.norm_conj]
    rw [Finset.sum_subtype s (fun i => by rfl)]
  have hy : ‖y‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : ↥s, ‖b i.1‖ ^ 2) = _
    rw [Finset.sum_subtype s (fun i => by rfl)]
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hi] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg (∑ i ∈ s, a i * b i)) h 2
  rw [mul_pow, hx, hy] at hsq
  exact hsq

def primitiveCharacterPrefixSquare (b : ℤ → ℂ) (M : ℤ) (y q : ℕ)
    (χ : PrimitiveCharacter q) : ℝ :=
  ‖∑ n ∈ Finset.Icc (M + 1) (M + y), b n * χ.1 (n : ZMod q)‖ ^ 2

def primitiveCharacterPrefixMaxSquare (b : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : PrimitiveCharacter q) : ℝ :=
  ((Finset.range (N + 1)).image
      (fun y => primitiveCharacterPrefixSquare b M y q χ)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

theorem primitiveCharacterPrefixSquare_le_max (b : ℤ → ℂ) (M : ℤ)
    {N y q : ℕ} (hy : y ≤ N) (χ : PrimitiveCharacter q) :
    primitiveCharacterPrefixSquare b M y q χ ≤
      primitiveCharacterPrefixMaxSquare b M N q χ := by
  unfold primitiveCharacterPrefixMaxSquare
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨y, by simpa [Finset.mem_range] using hy, rfl⟩

theorem primitiveCharacterPrefixMaxSquare_nonneg
    (b : ℤ → ℂ) (M : ℤ) (N d : ℕ) (ψ : PrimitiveCharacter d) :
    0 ≤ primitiveCharacterPrefixMaxSquare b M N d ψ := by
  unfold primitiveCharacterPrefixMaxSquare
  have h := Finset.le_max'
    ((Finset.range (N + 1)).image
      (fun y => primitiveCharacterPrefixSquare b M y d ψ))
    (primitiveCharacterPrefixSquare b M 0 d ψ)
    (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
  simpa [primitiveCharacterPrefixSquare] using h

theorem weighted_primitive_prefix_maximal_of_interval_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℤ → ℂ) (M : ℤ) (N Q L D : ℕ) (hQ : 0 < Q)
    (blockStart : ι → ℤ) (blockLength : ι → ℕ)
    (prefixBlocks : ℕ → Finset ι)
    (hdecomp : ∀ y ∈ Finset.range (N + 1), ∀ f : ℤ → ℂ,
      (∑ n ∈ Finset.Icc (M + 1) (M + y), f n) =
        ∑ i ∈ prefixBlocks y,
          ∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i), f n)
    (hcard : ∀ y ∈ Finset.range (N + 1), (prefixBlocks y).card ≤ L)
    (hlength : ∀ i, blockLength i ≤ N)
    (hoverlap :
      (∑ i : ι, ∑ n ∈ Finset.Icc (blockStart i + 1)
          (blockStart i + blockLength i), ‖b n‖ ^ 2) ≤
        (D : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          primitiveCharacterPrefixMaxSquare b M N q χ) ≤
      (L : ℝ) * (D : ℝ) * primitiveLargeSieveConstant N Q *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  have hmax : ∀ q : ℕ, ∀ χ : PrimitiveCharacter q,
      primitiveCharacterPrefixMaxSquare b M N q χ ≤
        (L : ℝ) * ∑ i : ι,
          ‖∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i),
              b n * χ.1 (n : ZMod q)‖ ^ 2 := by
    intro q χ
    unfold primitiveCharacterPrefixMaxSquare
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    unfold primitiveCharacterPrefixSquare
    rw [hdecomp y hy (fun n => b n * χ.1 (n : ZMod q))]
    let z : ι → ℂ := fun i =>
      ∑ n ∈ Finset.Icc (blockStart i + 1)
        (blockStart i + blockLength i), b n * χ.1 (n : ZMod q)
    calc
      ‖∑ i ∈ prefixBlocks y, z i‖ ^ 2 ≤
          ((prefixBlocks y).card : ℝ) *
            ∑ i ∈ prefixBlocks y, ‖z i‖ ^ 2 :=
        norm_finset_sum_sq_le_card_mul_sum_norm_sq (prefixBlocks y) z
      _ ≤ (L : ℝ) * ∑ i ∈ prefixBlocks y, ‖z i‖ ^ 2 := by
        gcongr
        exact_mod_cast hcard y hy
      _ ≤ (L : ℝ) * ∑ i : ι, ‖z i‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg ‖z i‖)
        · positivity
  have hblocks :
      (∑ i : ι, ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : PrimitiveCharacter q,
            ‖∑ n ∈ Finset.Icc (blockStart i + 1)
              (blockStart i + blockLength i),
                b n * χ.1 (n : ZMod q)‖ ^ 2) ≤
        primitiveLargeSieveConstant N Q *
          ∑ i : ι, ∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i), ‖b n‖ ^ 2 := by
    calc
      _ ≤ ∑ i : ι, primitiveLargeSieveConstant (blockLength i) Q *
          ∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i), ‖b n‖ ^ 2 := by
        exact Finset.sum_le_sum fun i _ =>
          weighted_primitive_bombieri_davenport_explicit'
            b (blockStart i) (blockLength i) Q hQ
      _ ≤ ∑ i : ι, primitiveLargeSieveConstant N Q *
          ∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i), ‖b n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right
          (primitiveLargeSieveConstant_mono_left (hlength i))
          (Finset.sum_nonneg fun n hn => sq_nonneg ‖b n‖)
      _ = _ := by rw [Finset.mul_sum]
  calc
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          primitiveCharacterPrefixMaxSquare b M N q χ)
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ : PrimitiveCharacter q,
              ((L : ℝ) * ∑ i : ι,
                ‖∑ n ∈ Finset.Icc (blockStart i + 1)
                  (blockStart i + blockLength i),
                    b n * χ.1 (n : ZMod q)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro q hq
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum fun χ _ => hmax q χ
        · positivity
    _ = (L : ℝ) * ∑ i : ι, ∑ q ∈ Finset.Icc 1 Q,
          ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ : PrimitiveCharacter q,
              ‖∑ n ∈ Finset.Icc (blockStart i + 1)
                (blockStart i + blockLength i),
                  b n * χ.1 (n : ZMod q)‖ ^ 2 := by
        calc
          _ = ∑ q ∈ Finset.Icc 1 Q, (L : ℝ) * ∑ i : ι,
                ((q : ℝ) / (q.totient : ℝ)) *
                  ∑ χ : PrimitiveCharacter q,
                    ‖∑ n ∈ Finset.Icc (blockStart i + 1)
                      (blockStart i + blockLength i),
                        b n * χ.1 (n : ZMod q)‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro q hq
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              ring_nf
          _ = (L : ℝ) * ∑ q ∈ Finset.Icc 1 Q, ∑ i : ι,
                ((q : ℝ) / (q.totient : ℝ)) *
                  ∑ χ : PrimitiveCharacter q,
                    ‖∑ n ∈ Finset.Icc (blockStart i + 1)
                      (blockStart i + blockLength i),
                        b n * χ.1 (n : ZMod q)‖ ^ 2 := by
              rw [Finset.mul_sum]
          _ = _ := by
              congr 1
              rw [Finset.sum_comm]
    _ ≤ (L : ℝ) * (primitiveLargeSieveConstant N Q *
          ∑ i : ι, ∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i), ‖b n‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hblocks (by positivity)
    _ ≤ (L : ℝ) * (primitiveLargeSieveConstant N Q *
          ((D : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2)) := by
        gcongr
        · unfold primitiveLargeSieveConstant
          positivity
    _ = (L : ℝ) * (D : ℝ) * primitiveLargeSieveConstant N Q *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by ring

theorem weighted_primitive_prefix_maximal_of_dyadic_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℤ → ℂ) (M : ℤ) (N Q : ℕ) (hQ : 0 < Q)
    (blockStart : ι → ℤ) (blockLength : ι → ℕ)
    (prefixBlocks : ℕ → Finset ι)
    (hdecomp : ∀ y ∈ Finset.range (N + 1), ∀ f : ℤ → ℂ,
      (∑ n ∈ Finset.Icc (M + 1) (M + y), f n) =
        ∑ i ∈ prefixBlocks y,
          ∑ n ∈ Finset.Icc (blockStart i + 1)
            (blockStart i + blockLength i), f n)
    (hcard : ∀ y ∈ Finset.range (N + 1),
      (prefixBlocks y).card ≤ Nat.log2 N + 1)
    (hlength : ∀ i, blockLength i ≤ N)
    (hoverlap :
      (∑ i : ι, ∑ n ∈ Finset.Icc (blockStart i + 1)
          (blockStart i + blockLength i), ‖b n‖ ^ 2) ≤
        ((Nat.log2 N + 1 : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          primitiveCharacterPrefixMaxSquare b M N q χ) ≤
      (((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) *
        primitiveLargeSieveConstant N Q *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  have h := weighted_primitive_prefix_maximal_of_interval_decomposition
    b M N Q (Nat.log2 N + 1) (Nat.log2 N + 1) hQ
    blockStart blockLength prefixBlocks hdecomp hcard hlength hoverlap
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DyadicPrefixMaximal

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

lemma sum_Ioc_nat_eq_sum_Icc_int (M : ℤ) (a b : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Ioc a b, f (M + n)) = ∑ n ∈ Finset.Icc (M + a + 1) (M + b), f n := by
  refine Finset.sum_bij (fun (n : ℕ) _ => M + (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨han, hnb⟩ := Finset.mem_Ioc.mp hn
    rw [Finset.mem_Icc]
    omega
  · intro n1 _ n2 _ h
    omega
  · intro n hn
    obtain ⟨han, hnb⟩ := Finset.mem_Icc.mp hn
    refine ⟨(n - M).toNat, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      omega
    · omega
  · intro n hn
    rfl

lemma sum_Ioc_telescope_eq (y L : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range L,
        ∑ n ∈ Finset.Ioc ((y / 2^(k+1)) * 2^(k+1)) ((y / 2^k) * 2^k), f n) =
      ∑ n ∈ Finset.Ioc ((y / 2^L) * 2^L) y, f n := by
  induction' L with L ih
  · simp
  · rw [Finset.sum_range_succ, ih, add_comm]
    have h1 : (y / 2^(L+1)) * 2^(L+1) ≤ (y / 2^L) * 2^L := by
      calc
        (y / 2^(L+1)) * 2^(L+1) = (y / (2^L * 2)) * (2^L * 2) := by rw [pow_succ]
        _ = (y / 2^L / 2) * (2 * 2^L) := by rw [Nat.div_div_eq_div_mul, mul_comm (2^L) 2]
        _ = ((y / 2^L / 2) * 2) * 2^L := by rw [mul_assoc]
        _ ≤ (y / 2^L) * 2^L := Nat.mul_le_mul_right (2^L) (Nat.div_mul_le_self (y / 2^L) 2)
    have h2 : (y / 2^L) * 2^L ≤ y := Nat.div_mul_le_self y (2^L)
    rw [← Finset.sum_Ioc_consecutive f h1 h2]

lemma div_mod_two_eq (y k : ℕ) :
    (y / 2^k) = 2 * (y / 2^(k+1)) + (y / 2^k) % 2 := by
  have H1 : y / 2^(k+1) = (y / 2^k) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rw [H1]
  exact (Nat.div_add_mod (y / 2^k) 2).symm

lemma decomp_eq (y N : ℕ) (hy : y ≤ N) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc 0 y, f n) =
      ∑ k ∈ (Finset.range (Nat.log2 N + 1)).filter (fun k => (y / 2^k) % 2 = 1),
        ∑ n ∈ Finset.Ioc ((2 * (y / 2^(k+1))) * 2^k) ((2 * (y / 2^(k+1))) * 2^k + 2^k), f n := by
  have hL : y < 2^(Nat.log2 N + 1) := by
    calc
      y ≤ N := hy
      _ < 2^(Nat.log2 N + 1) := Nat.lt_log2_self
  have h_div_L : y / 2^(Nat.log2 N + 1) = 0 := Nat.div_eq_of_lt hL
  have h_eq1 := sum_Ioc_telescope_eq y (Nat.log2 N + 1) f
  rw [h_div_L] at h_eq1
  simp only [zero_mul] at h_eq1
  rw [← h_eq1]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Nat.log2 N + 1)) (fun k => (y / 2^k) % 2 = 1)]
  have h_zero : ∑ k ∈ (Finset.range (Nat.log2 N + 1)).filter (fun k => ¬((y / 2^k) % 2 = 1)),
      ∑ n ∈ Finset.Ioc ((y / 2^(k+1)) * 2^(k+1)) ((y / 2^k) * 2^k), f n = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 : (y / 2^k) % 2 = 0 := by
      have h_mod := Nat.mod_lt (y / 2^k) (by decide : 0 < 2)
      have h_not := Finset.mem_filter.mp hk |>.2
      omega
    have hk2 : (y / 2^k) * 2^k = (y / 2^(k+1)) * 2^(k+1) := by
      calc
        (y / 2^k) * 2^k = (2 * (y / 2^(k+1)) + 0) * 2^k := by rw [div_mod_two_eq y k, hk1]
        _ = 2 * (y / 2^(k+1)) * 2^k := by rw [add_zero]
        _ = (y / 2^(k+1)) * (2 * 2^k) := by ring
        _ = (y / 2^(k+1)) * 2^(k+1) := by rw [pow_succ, mul_comm 2 (2^k)]
    rw [hk2, Finset.Ioc_eq_empty_of_le (le_refl _)]
    simp
  rw [h_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : (y / 2^k) % 2 = 1 := Finset.mem_filter.mp hk |>.2
  have hk2 : (y / 2^k) * 2^k = (2 * (y / 2^(k+1))) * 2^k + 2^k := by
    calc
      (y / 2^k) * 2^k = (2 * (y / 2^(k+1)) + 1) * 2^k := by rw [div_mod_two_eq y k, hk1]
      _ = (2 * (y / 2^(k+1))) * 2^k + 2^k := by ring
  have hk3 : (y / 2^(k+1)) * 2^(k+1) = (2 * (y / 2^(k+1))) * 2^k := by
    calc
      (y / 2^(k+1)) * 2^(k+1) = (y / 2^(k+1)) * (2 * 2^k) := by rw [pow_succ, mul_comm (2^k) 2]
      _ = 2 * (y / 2^(k+1)) * 2^k := by ring
  rw [hk2, hk3]

lemma decomp_j_lt (y N k : ℕ) (hy : y ≤ N) : 2 * (y / 2^(k+1)) < N + 1 := by
  have hbit := div_mod_two_eq y k
  have hquotient := Nat.div_le_self y (2^k)
  omega

lemma sum_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (S : ι → Finset ℤ) (h_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (T : Finset ℤ) (h_sub : ∀ i ∈ s, S i ⊆ T) (c : ℤ → ℝ) (hc : ∀ n ∈ T, 0 ≤ c n) :
    (∑ i ∈ s, ∑ n ∈ S i, c n) ≤ ∑ n ∈ T, c n := by
  rw [← Finset.sum_biUnion h_disj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    have ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact h_sub i hi hxi
  · intro x hx hnx
    exact hc x hx

theorem weighted_primitive_prefix_maximal
    (b : ℤ → ℂ) (M : ℤ) (N Q : ℕ) (hQ : 0 < Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          primitiveCharacterPrefixMaxSquare b M N q χ) ≤
      (((Nat.log2 N + 1 : ℕ) : ℝ) ^ 2) *
        primitiveLargeSieveConstant N Q *
          ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  let ι := Fin (Nat.log2 N + 1) × Fin (N + 1)
  let blockStart : ι → ℤ := fun i => M + (i.2.val * 2^i.1.val : ℕ)
  let blockLength : ι → ℕ := fun i => if (i.2.val * 2^i.1.val + 2^i.1.val : ℕ) ≤ N then 2^i.1.val else 0
  let prefixBlocks : ℕ → Finset ι := fun y =>
    if hy : y ≤ N then
      ((Finset.range (Nat.log2 N + 1)).filter (fun k => (y / 2^k) % 2 = 1)).attach
        |>.image fun ⟨k, hk⟩ =>
          have hk_lt : k < Nat.log2 N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk |>.1)
          ⟨⟨k, hk_lt⟩, ⟨2 * (y / 2^(k+1)), decomp_j_lt y N k hy⟩⟩
    else ∅

  have hdecomp : ∀ y ∈ Finset.range (N + 1), ∀ f : ℤ → ℂ,
    (∑ n ∈ Finset.Icc (M + 1) (M + y), f n) =
      ∑ i ∈ prefixBlocks y,
        ∑ n ∈ Finset.Icc (blockStart i + 1) (blockStart i + blockLength i), f n := by
    intro y hy f
    have hy2 : y ≤ N := by rw [Finset.mem_range] at hy; omega
    have H1 : (∑ n ∈ Finset.Icc (M + 1) (M + y), f n) = ∑ n ∈ Finset.Ioc 0 y, f (M + n) := by
      simpa only [Nat.cast_zero, add_zero] using (sum_Ioc_nat_eq_sum_Icc_int M 0 y f).symm
    rw [H1]
    have H2 := decomp_eq y N hy2 (fun n => f (M + n))
    rw [H2]
    dsimp [prefixBlocks]
    rw [dite_eq_left hy2]
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro ⟨k, hk⟩ _
      have hk1 : (y / 2^k) % 2 = 1 := Finset.mem_filter.mp hk |>.2
      have hk2 : 2 * (y / 2^(k+1)) * 2^k + 2^k ≤ N := by
        have H : y / 2^k = 2 * (y / 2^(k+1)) + 1 := by
          simpa only [hk1] using div_mod_two_eq y k
        have H2_eq : 2 * (y / 2^(k+1)) * 2^k + 2^k = (y / 2^k) * 2^k := by
          calc
            2 * (y / 2^(k+1)) * 2^k + 2^k = (2 * (y / 2^(k+1)) + 1) * 2^k := by ring
            _ = (y / 2^k) * 2^k := by rw [← H]
        rw [H2_eq]
        exact (Nat.div_mul_le_self y (2^k)).trans hy2
      dsimp [blockStart, blockLength]
      rw [ite_eq_left hk2]
      have h_sum := sum_Ioc_nat_eq_sum_Icc_int M (2 * (y / 2 ^ (k + 1)) * 2 ^ k)
        (2 * (y / 2 ^ (k + 1)) * 2 ^ k + 2 ^ k) f
      push_cast at h_sum
      simpa only [Nat.cast_pow, Nat.cast_ofNat, add_assoc] using h_sum
    · intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      injection hab with h_eq
      injection h_eq with h_eq2
      ext
      exact h_eq2

  have hcard : ∀ y ∈ Finset.range (N + 1), (prefixBlocks y).card ≤ Nat.log2 N + 1 := by
    intro y _
    dsimp [prefixBlocks]
    split_ifs
    · apply le_trans Finset.card_image_le
      apply le_trans Finset.card_attach.le
      apply le_trans (Finset.card_filter_le _ _)
      exact (Finset.card_range _).le
    · simp

  have hlength : ∀ i, blockLength i ≤ N := by
    intro i
    dsimp [blockLength]
    split_ifs with h
    · omega
    · omega

  have hoverlap : (∑ i : ι, ∑ n ∈ Finset.Icc (blockStart i + 1) (blockStart i + blockLength i), ‖b n‖ ^ 2) ≤
        ((Nat.log2 N + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have H : (∑ k : Fin (Nat.log2 N + 1), ∑ j : Fin (N + 1),
      ∑ n ∈ Finset.Icc (blockStart (k, j) + 1) (blockStart (k, j) + blockLength (k, j)), ‖b n‖ ^ 2) ≤
      ∑ k : Fin (Nat.log2 N + 1), ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _

      have hblockEnd_le_start (a b : ℕ) (hab : a < b) :
          (a : ℤ) * 2 ^ k.val + 2 ^ k.val ≤ (b : ℤ) * 2 ^ k.val := by
        have hsucc : a + 1 ≤ b := hab
        have hscaled := Nat.mul_le_mul_right (2 ^ k.val) hsucc
        exact_mod_cast (show a * 2 ^ k.val + 2 ^ k.val ≤ b * 2 ^ k.val by
          simpa only [Nat.add_mul, one_mul] using hscaled)
      apply sum_biUnion_le (Finset.univ) (fun j => Finset.Icc (blockStart (k, j) + 1) (blockStart (k, j) + blockLength (k, j)))
      · intro j1 _ j2 _ hneq
        dsimp [blockStart, blockLength]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2
        split_ifs at hx1 hx2 with h1 h2
        · push_cast at hx1 hx2
          have hlt : j1.val < j2.val ∨ j2.val < j1.val := by
            have : j1.val ≠ j2.val := by intro hh; apply hneq; ext; exact hh
            omega
          cases hlt with
          | inl h_lt =>
            have hsep := hblockEnd_le_start j1.val j2.val h_lt
            omega
          | inr h_lt =>
            have hsep := hblockEnd_le_start j2.val j1.val h_lt
            omega
        · omega
        · omega
        · omega
      · intro j _
        dsimp [blockStart, blockLength]
        split_ifs with h
        · intro x hx
          rw [Finset.mem_Icc] at hx ⊢
          push_cast at hx
          have h1 : 0 ≤ (j.val : ℤ) * (2 ^ k.val : ℤ) := by positivity
          have h2z : (j.val : ℤ) * (2 ^ k.val : ℤ) + (2 ^ k.val : ℤ) ≤ (N : ℤ) := by
            exact_mod_cast h
          omega
        · intro x hx
          rw [Finset.mem_Icc] at hx
          omega
      · intro x _
        positivity
    simpa [Finset.sum_const, nsmul_eq_mul] using H

  exact weighted_primitive_prefix_maximal_of_dyadic_decomposition b M N Q hQ blockStart blockLength prefixBlocks hdecomp hcard hlength hoverlap

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanPrefixReduction

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeI (n u v : ℕ) : ℝ :=
  Sieve.vaughanFirst n u - Sieve.vaughanMiddle n u v

def vaughanTypeII (n u v : ℕ) : ℝ :=
  Sieve.vaughanThird n u v

def vaughanSmall (n v : ℕ) : ℝ :=
  if n ≤ v then ArithmeticFunction.vonMangoldt n else 0

theorem vaughanIdentity_typeI_typeII_small (n u v : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      vaughanTypeI n u v + vaughanTypeII n u v + vaughanSmall n v := by
  have hsplit :
      (∑ d ∈ n.divisors,
          ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ArithmeticFunction.vonMangoldt e) =
        Sieve.vaughanSecond n u v + Sieve.vaughanMiddle n u v := by
    unfold Sieve.vaughanSecond Sieve.vaughanMiddle
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := n.divisors) (p := fun d => u < d)]
    simp only [not_lt]
  have hsecond : Sieve.vaughanSecond n u v =
      vaughanSmall n v - Sieve.vaughanMiddle n u v := by
    have hfull := Sieve.vaughanFullSecondSum n v
    rw [hsplit] at hfull
    have hsum : Sieve.vaughanSecond n u v + Sieve.vaughanMiddle n u v =
        vaughanSmall n v := by
      simpa [vaughanSmall] using hfull
    linarith
  rw [Sieve.vaughanIdentity, hsecond]
  simp only [vaughanTypeI, vaughanTypeII]
  ring

def vaughanLambdaCoeff (b : ℤ → ℂ) (n : ℤ) : ℂ :=
  b n * (ArithmeticFunction.vonMangoldt n.toNat : ℂ)

def vaughanTypeICoeff (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanTypeI n.toNat u v : ℂ)

def vaughanTypeIICoeff (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanTypeII n.toNat u v : ℂ)

def vaughanSmallCoeff (b : ℤ → ℂ) (v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanSmall n.toNat v : ℂ)

theorem vaughanLambdaCoeff_eq (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) :
    vaughanLambdaCoeff b n =
      vaughanTypeICoeff b u v n + vaughanTypeIICoeff b u v n +
        vaughanSmallCoeff b v n := by
  rw [vaughanLambdaCoeff, vaughanTypeICoeff, vaughanTypeIICoeff,
    vaughanSmallCoeff, vaughanIdentity_typeI_typeII_small]
  push_cast
  ring

private theorem wu70_norm_add_add_sq_le_three (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hnorm : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    calc
      ‖x + y + z‖ ≤ ‖x + y‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (‖x‖ + ‖y‖) + ‖z‖ := by gcongr; exact norm_add_le _ _
  have hsq : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcauchy : (‖x‖ + ‖y‖ + ‖z‖) ^ 2 ≤
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖),
      sq_nonneg (‖y‖ - ‖z‖)]
  exact hsq.trans hcauchy

theorem primitiveCharacterPrefixMaxSquare_le_three
    (b bI bII bSmall : ℤ → ℂ) (N q : ℕ) (χ : PrimitiveCharacter q)
    (hdecomp : ∀ n ∈ Finset.Icc (1 : ℤ) N,
      b n = bI n + bII n + bSmall n) :
    primitiveCharacterPrefixMaxSquare b 0 N q χ ≤
      3 * (primitiveCharacterPrefixMaxSquare bI 0 N q χ +
        primitiveCharacterPrefixMaxSquare bII 0 N q χ +
        primitiveCharacterPrefixMaxSquare bSmall 0 N q χ) := by
  unfold primitiveCharacterPrefixMaxSquare
  apply Finset.max'_le
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := by simpa [Finset.mem_range] using hy
  let xI := ∑ n ∈ Finset.Icc (1 : ℤ) y, bI n * χ.1 (n : ZMod q)
  let xII := ∑ n ∈ Finset.Icc (1 : ℤ) y, bII n * χ.1 (n : ZMod q)
  let xSmall := ∑ n ∈ Finset.Icc (1 : ℤ) y, bSmall n * χ.1 (n : ZMod q)
  have hsum :
      (∑ n ∈ Finset.Icc (1 : ℤ) y, b n * χ.1 (n : ZMod q)) =
        xI + xII + xSmall := by
    simp only [xI, xII, xSmall, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hdecomp n]
    · ring
    · rw [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.trans (by exact_mod_cast hyN)⟩
  simp only [primitiveCharacterPrefixSquare, zero_add]
  change ‖∑ n ∈ Finset.Icc (1 : ℤ) (y : ℤ),
      b n * χ.1 (n : ZMod q)‖ ^ 2 ≤ _
  rw [hsum]
  have hI := primitiveCharacterPrefixSquare_le_max bI 0 hyN χ
  have hII := primitiveCharacterPrefixSquare_le_max bII 0 hyN χ
  have hSmall := primitiveCharacterPrefixSquare_le_max bSmall 0 hyN χ
  dsimp [primitiveCharacterPrefixSquare] at hI hII hSmall
  simp only [zero_add] at hI hII hSmall
  refine (wu70_norm_add_add_sq_le_three xI xII xSmall).trans ?_
  gcongr
  · simpa [xI, primitiveCharacterPrefixMaxSquare,
      primitiveCharacterPrefixSquare] using hI
  · simpa [xII, primitiveCharacterPrefixMaxSquare,
      primitiveCharacterPrefixSquare] using hII
  · simpa [xSmall, primitiveCharacterPrefixMaxSquare,
      primitiveCharacterPrefixSquare] using hSmall

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanSmallRangeAndCharacters

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanSmallSupport (N v : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) N).filter (fun n => n.toNat ≤ v)

@[simp]
theorem mem_vaughanSmallSupport {N v : ℕ} {n : ℤ} :
    n ∈ vaughanSmallSupport N v ↔ 1 ≤ n ∧ n ≤ N ∧ n.toNat ≤ v := by
  simp [vaughanSmallSupport, and_assoc]

theorem vaughanSmallCoeff_eq_zero_of_v_lt_toNat
    (b : ℤ → ℂ) (v : ℕ) {n : ℤ} (hn : v < n.toNat) :
    vaughanSmallCoeff b v n = 0 := by
  simp [vaughanSmallCoeff, vaughanSmall, not_le.mpr hn]

theorem vaughanSmallCoeff_eq_of_toNat_le
    (b : ℤ → ℂ) (v : ℕ) {n : ℤ} (hn : n.toNat ≤ v) :
    vaughanSmallCoeff b v n =
      b n * (ArithmeticFunction.vonMangoldt n.toNat : ℂ) := by
  simp [vaughanSmallCoeff, vaughanSmall, hn]

theorem card_vaughanSmallSupport_le (N v : ℕ) :
    (vaughanSmallSupport N v).card ≤ v := by
  have hsub : vaughanSmallSupport N v ⊆ Finset.Icc (1 : ℤ) (v : ℤ) := by
    intro n hn
    rw [mem_vaughanSmallSupport] at hn
    rw [Finset.mem_Icc]
    refine ⟨hn.1, ?_⟩
    have hn0 : 0 ≤ n := by omega
    rw [← Int.toNat_of_nonneg hn0]
    exact_mod_cast hn.2.2
  calc
    (vaughanSmallSupport N v).card ≤ (Finset.Icc (1 : ℤ) (v : ℤ)).card :=
      Finset.card_le_card hsub
    _ = v := by simp

theorem vaughanSmallCoeff_energy_eq_support (b : ℤ → ℂ) (N v : ℕ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) =
      ∑ n ∈ vaughanSmallSupport N v,
        ‖b n‖ ^ 2 * ArithmeticFunction.vonMangoldt n.toNat ^ 2 := by
  calc
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) =
        ∑ n ∈ Finset.Icc (1 : ℤ) N,
          if n.toNat ≤ v then
            ‖b n‖ ^ 2 * ArithmeticFunction.vonMangoldt n.toNat ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hnv : n.toNat ≤ v
      · rw [ite_eq_left hnv, vaughanSmallCoeff_eq_of_toNat_le b v hnv,
          norm_mul, mul_pow]
        simp only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · rw [ite_eq_right hnv, vaughanSmallCoeff_eq_zero_of_v_lt_toNat b v
          (Nat.lt_of_not_ge hnv)]
        simp
    _ = _ := by
      rw [← Finset.sum_filter]
      rfl

theorem vonMangoldt_le_log_v_succ {n : ℤ} {v : ℕ}
    (hn : 1 ≤ n) (hnv : n.toNat ≤ v) :
    ArithmeticFunction.vonMangoldt n.toNat ≤ Real.log ((v + 1 : ℕ) : ℝ) := by
  have hn0 : 0 ≤ n := by omega
  have hnpos : (0 : ℝ) < n.toNat := by
    have : 0 < n.toNat := by omega
    exact_mod_cast this
  have hnv' : (n.toNat : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hnv.trans (Nat.le_succ v))
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.strictMonoOn_log.monotoneOn (by simpa using hnpos)
      (by simp only [Set.mem_Ioi]; positivity) hnv')

theorem vaughanSmallCoeff_energy_le_log_support (b : ℤ → ℂ) (N v : ℕ) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) ≤
      Real.log ((v + 1 : ℕ) : ℝ) ^ 2 *
        ∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2 := by
  rw [vaughanSmallCoeff_energy_eq_support, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [mem_vaughanSmallSupport] at hn
  have hΛ := vonMangoldt_le_log_v_succ hn.1 hn.2.2
  have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n.toNat)
  have hlog0 : 0 ≤ Real.log ((v + 1 : ℕ) : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v))
  have hsq : ArithmeticFunction.vonMangoldt n.toNat ^ 2 ≤
      Real.log ((v + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖b n‖]

theorem vaughanSmallCoeff_energy_le_v_mul_log_sq
    (b : ℤ → ℂ) (N v : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n ∈ vaughanSmallSupport N v, ‖b n‖ ≤ B) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) ≤
      (v : ℝ) * B ^ 2 * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 := by
  have hsupport : (∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2) ≤
      (v : ℝ) * B ^ 2 := by
    calc
      (∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2) ≤
          ∑ _n ∈ vaughanSmallSupport N v, B ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact (sq_le_sq₀ (norm_nonneg _) hB).2 (hb n hn)
      _ = ((vaughanSmallSupport N v).card : ℝ) * B ^ 2 := by simp
      _ ≤ (v : ℝ) * B ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_vaughanSmallSupport_le N v) (sq_nonneg B)
  calc
    (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖vaughanSmallCoeff b v n‖ ^ 2) ≤
        Real.log ((v + 1 : ℕ) : ℝ) ^ 2 *
          ∑ n ∈ vaughanSmallSupport N v, ‖b n‖ ^ 2 :=
      vaughanSmallCoeff_energy_le_log_support b N v
    _ ≤ Real.log ((v + 1 : ℕ) : ℝ) ^ 2 * ((v : ℝ) * B ^ 2) :=
      mul_le_mul_of_nonneg_left hsupport (sq_nonneg _)
    _ = (v : ℝ) * B ^ 2 * Real.log ((v + 1 : ℕ) : ℝ) ^ 2 :=
      mul_comm _ _

noncomputable def nonprincipalCharacters (q : ℕ) :
    Finset (DirichletCharacter ℂ q) :=
  Finset.univ.erase 1

@[simp]
theorem mem_nonprincipalCharacters {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalCharacters q ↔ χ ≠ 1 := by
  simp [nonprincipalCharacters]

theorem sum_allCharacters_eq_principal_add_nonprincipal
    {q : ℕ} {A : Type*} [AddCommMonoid A]
    (F : DirichletCharacter ℂ q → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      F 1 + ∑ χ ∈ nonprincipalCharacters q, F χ := by
  exact (Finset.add_sum_erase Finset.univ F
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))).symm

theorem mem_nonprincipalCharacters_iff_conductor_ne_one
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalCharacters q ↔ χ.conductor ≠ 1 := by
  rw [mem_nonprincipalCharacters]
  exact not_congr DirichletCharacter.eq_one_iff_conductor_eq_one

def conductorChangeLevelError {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℤ → ℂ) (n : ℤ) : ℂ :=
  b n * χ (n : ZMod q) -
    b n * χ.primitiveCharacter (n : ZMod χ.conductor)

theorem conductorChangeLevelError_eq_zero_of_isCoprime
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) {n : ℤ}
    (hn : IsCoprime n q) :
    conductorChangeLevelError χ b n = 0 := by
  unfold conductorChangeLevelError
  rw [χ.primitiveCharacter_apply_of_isCoprime hn]
  ring

theorem characterTerm_eq_conductorPrimitive_add_error
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) (n : ℤ) :
    b n * χ (n : ZMod q) =
      b n * χ.primitiveCharacter (n : ZMod χ.conductor) +
        conductorChangeLevelError χ b n := by
  unfold conductorChangeLevelError
  ring

theorem characterInterval_eq_conductorPrimitive_add_error
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ (n : ZMod q)) =
      (∑ n ∈ Finset.Icc (M + 1) (M + N),
        b n * χ.primitiveCharacter (n : ZMod χ.conductor)) +
      ∑ n ∈ Finset.Icc (M + 1) (M + N),
        conductorChangeLevelError χ b n := by
  calc
    _ = ∑ n ∈ Finset.Icc (M + 1) (M + N),
          (b n * χ.primitiveCharacter (n : ZMod χ.conductor) +
            conductorChangeLevelError χ b n) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact characterTerm_eq_conductorPrimitive_add_error χ b n
    _ = _ := by rw [Finset.sum_add_distrib]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorChangeLevelLedger

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

theorem conductorChangeLevelError_norm_sq_le
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) (n : ℤ) :
    ‖conductorChangeLevelError χ b n‖ ^ 2 ≤ 4 * ‖b n‖ ^ 2 := by
  have hq := χ.norm_le_one (n : ZMod q)
  have hc := χ.primitiveCharacter.norm_le_one (n : ZMod χ.conductor)
  have h₁ : ‖b n * χ (n : ZMod q)‖ ≤ ‖b n‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg (b n)]
  have h₂ : ‖b n * χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ ‖b n‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg (b n)]
  have he : ‖conductorChangeLevelError χ b n‖ ≤ 2 * ‖b n‖ := by
    unfold conductorChangeLevelError
    exact (norm_sub_le _ _).trans (by linarith)
  nlinarith [norm_nonneg (conductorChangeLevelError χ b n), norm_nonneg (b n)]

def conductorErrorPrefixSquare {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℤ → ℂ) (M : ℤ) (y : ℕ) : ℝ :=
  ‖∑ n ∈ Finset.Icc (M + 1) (M + y), conductorChangeLevelError χ b n‖ ^ 2

def conductorErrorPrefixMaxSquare {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) : ℝ :=
  ((Finset.range (N + 1)).image (fun y => conductorErrorPrefixSquare χ b M y)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

def characterPrefixSquare {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℤ → ℂ) (M : ℤ) (y : ℕ) : ℝ :=
  ‖∑ n ∈ Finset.Icc (M + 1) (M + y), b n * χ (n : ZMod q)‖ ^ 2

def characterPrefixMaxSquare {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) : ℝ :=
  ((Finset.range (N + 1)).image (fun y => characterPrefixSquare χ b M y)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

private theorem wu72_norm_add_sq_le_two (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y),
    norm_nonneg x, norm_nonneg y]

theorem characterPrefixMaxSquare_le_conductor_add_error
    {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    characterPrefixMaxSquare χ b M N ≤
      2 * (primitiveCharacterPrefixMaxSquare b M N χ.conductor
          (conductorPrimitiveCharacter χ) +
        conductorErrorPrefixMaxSquare χ b M N) := by
  unfold characterPrefixMaxSquare
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := by simpa [Finset.mem_range] using hy
  rw [characterPrefixSquare, characterInterval_eq_conductorPrimitive_add_error]
  refine (wu72_norm_add_sq_le_two _ _).trans ?_
  gcongr
  · exact primitiveCharacterPrefixSquare_le_max b M hyN
      (conductorPrimitiveCharacter χ)
  · unfold conductorErrorPrefixMaxSquare
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

def nonprincipalConductors (q : ℕ) : Finset ℕ :=
  q.divisors.filter (fun d => 2 ≤ d)

theorem sum_nonprincipal_by_conductor
    {q : ℕ} (hq : 0 < q)
    (F : (d : ℕ) → PrimitiveCharacter d → ℝ) :
    (∑ χ ∈ nonprincipalCharacters q,
        F χ.conductor (conductorPrimitiveCharacter χ)) =
      ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d, F d ψ := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [Finset.sum_sigma' (s := nonprincipalConductors q)
    (t := fun d => Finset.univ) (f := F)]
  let T := (nonprincipalConductors q).sigma
    (fun d => (Finset.univ : Finset (PrimitiveCharacter d)))
  let lift : (p : Σ d, PrimitiveCharacter d) → p ∈ T →
      DirichletCharacter ℂ q := fun p hp =>
    DirichletCharacter.changeLevel
      ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1 |>
        Nat.mem_divisors.mp |>.1) p.2.1
  have lift_injective : ∀ (p p' : Σ d, PrimitiveCharacter d)
      (hp : p ∈ T) (hp' : p' ∈ T), lift p hp = lift p' hp' → p = p' := by
    intro p p' hp hp' h
    rcases p with ⟨d, ψ⟩
    rcases p' with ⟨d', ψ'⟩
    have hdq : d ∣ q :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1 |>
        Nat.mem_divisors.mp |>.1
    have hdq' : d' ∣ q :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp').1).1 |>
        Nat.mem_divisors.mp |>.1
    have hd : d = d' := by
      calc
        d = (lift ⟨d, ψ⟩ hp).conductor := by
          simp only [lift, DirichletCharacter.conductor_changeLevel,
            primitive_conductor]
        _ = (lift ⟨d', ψ'⟩ hp').conductor := congrArg (·.conductor) h
        _ = d' := by
          simp only [lift, DirichletCharacter.conductor_changeLevel,
            primitive_conductor]
    subst d'
    have hψ : ψ = ψ' := by
      apply Subtype.ext
      apply DirichletCharacter.changeLevel_injective hdq
      exact h
    exact congrArg (Sigma.mk d) hψ
  have encode_mem : ∀ χ ∈ nonprincipalCharacters q,
      (⟨χ.conductor, conductorPrimitiveCharacter χ⟩ : Σ d, PrimitiveCharacter d) ∈ T := by
    intro χ hχ
    rw [Finset.mem_sigma]
    refine ⟨?_, Finset.mem_univ _⟩
    change χ.conductor ∈ nonprincipalConductors q
    rw [nonprincipalConductors, Finset.mem_filter]
    refine ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩, ?_⟩
    have hc1 : χ.conductor ≠ 1 :=
      mem_nonprincipalCharacters_iff_conductor_ne_one.mp hχ
    have hcpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
    omega
  have lift_mem : ∀ p (hp : p ∈ T), lift p hp ∈ nonprincipalCharacters q := by
    intro p hp
    rw [mem_nonprincipalCharacters_iff_conductor_ne_one]
    have hdmem : p.1 ∈ nonprincipalConductors q := (Finset.mem_sigma.mp hp).1
    have hd2 : 2 ≤ p.1 := (Finset.mem_filter.mp hdmem).2
    simp only [lift, DirichletCharacter.conductor_changeLevel, primitive_conductor]
    omega
  refine Finset.sum_bij'
    (fun χ hχ => ⟨χ.conductor, conductorPrimitiveCharacter χ⟩)
    lift encode_mem lift_mem ?_ ?_ ?_
  · intro χ hχ
    exact changeLevel_conductorPrimitiveCharacter χ
  · intro p hp
    apply lift_injective _ _ (encode_mem _ (lift_mem p hp)) hp
    exact changeLevel_conductorPrimitiveCharacter (lift p hp)
  · intro χ hχ
    rfl

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorBadPrimeCorrection

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

theorem not_isCoprime_iff_exists_primeFactor_dvd
    {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ¬ IsCoprime n q ↔ ∃ p ∈ q.primeFactors, (p : ℤ) ∣ n := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, ?_, hq.ne'⟩, ?_⟩
    · have hpqz : (p : ℤ) ∣ (q : ℤ) := (Int.dvd_gcd_iff.mp hpg).2
      simpa using (Int.natCast_dvd.mp hpqz)
    · exact (Int.dvd_gcd_iff.mp hpg).1
  · rintro ⟨p, hpq, hpn⟩ hg
    have hp := (Nat.mem_primeFactors.mp hpq).1
    have hpq' : (p : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp hpq).2.1
    have hpg : p ∣ n.gcd q := Int.dvd_gcd hpn hpq'
    rw [hg] at hpg
    exact hp.not_dvd_one hpg

theorem sum_biUnion_le_sum_sum_nonneg
    {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ s.biUnion t, w x) ≤ ∑ a ∈ s, ∑ x ∈ t a, w x := by
  classical

  have hcover : (s.sigma t).image (fun p => p.2) = s.biUnion t := by
    ext x
    simp
  rw [← hcover, Finset.sum_sigma']
  exact Finset.sum_image_le_of_nonneg (fun x _ => hw x)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.VonMangoldtConductorCorrection

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vonMangoldtIntegerCoeff (n : ℤ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n.toNat : ℂ)

def vonMangoldtBadSupport (q N : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) N).filter fun n =>
    ArithmeticFunction.vonMangoldt n.toNat ≠ 0 ∧ ¬ IsCoprime n q

@[simp] theorem mem_vonMangoldtBadSupport {q N : ℕ} {n : ℤ} :
    n ∈ vonMangoldtBadSupport q N ↔
      1 ≤ n ∧ n ≤ N ∧ ArithmeticFunction.vonMangoldt n.toNat ≠ 0 ∧
        ¬ IsCoprime n q := by
  simp [vonMangoldtBadSupport, and_assoc]

def vonMangoldtBadPrimePowers (q N : ℕ) : Finset ℤ :=
  q.primeFactors.biUnion fun p =>
    (Finset.range (Nat.log2 N + 1)).image fun k => ((p ^ (k + 1) : ℕ) : ℤ)

theorem vonMangoldtBadSupport_subset_primePowers
    {q : ℕ} (hq : 0 < q) (N : ℕ) :
    vonMangoldtBadSupport q N ⊆ vonMangoldtBadPrimePowers q N := by
  intro n hn
  rw [mem_vonMangoldtBadSupport] at hn
  have hn0 : 0 ≤ n := by omega
  have hnN : n.toNat ≤ N := by omega
  have hpp : IsPrimePow n.toNat :=
    ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2.1
  obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff _).mp hpp
  obtain ⟨r, hrq, hrn⟩ :=
    (not_isCoprime_iff_exists_primeFactor_dvd hq n).mp hn.2.2.2
  have hr : r.Prime := (Nat.mem_primeFactors.mp hrq).1
  have hrn' : r ∣ n.toNat := by
    rw [← Int.toNat_of_nonneg hn0] at hrn
    exact_mod_cast hrn
  have hrp : r ∣ p := by
    rw [← hpow] at hrn'
    exact hr.dvd_of_dvd_pow hrn'
  have hr_eq : r = p := (Nat.dvd_prime hp).mp hrp |>.resolve_left hr.ne_one
  have htwo : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
  have hkle : k ≤ Nat.log2 N := by
    rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    calc
      2 ^ k ≤ p ^ k := htwo
      _ = n.toNat := hpow
      _ ≤ N := hnN
  rw [vonMangoldtBadPrimePowers, Finset.mem_biUnion]
  refine ⟨p, hr_eq ▸ hrq, Finset.mem_image.mpr ?_⟩
  refine ⟨k - 1, ?_, ?_⟩
  · simp only [Finset.mem_range]
    omega
  · rw [Nat.sub_add_cancel hk]
    calc
      ((p ^ k : ℕ) : ℤ) = (n.toNat : ℤ) := by exact_mod_cast hpow
      _ = n := Int.toNat_of_nonneg hn0

theorem card_primeFactors_le_log2 {q : ℕ} (hq : 0 < q) :
    q.primeFactors.card ≤ Nat.log2 q := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc
    2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p := by
      exact Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

theorem card_vonMangoldtBadSupport_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (vonMangoldtBadSupport q N).card ≤
      q.primeFactors.card * (Nat.log2 N + 1) := by
  calc
    (vonMangoldtBadSupport q N).card ≤ (vonMangoldtBadPrimePowers q N).card :=
      Finset.card_le_card (vonMangoldtBadSupport_subset_primePowers hq N)
    _ ≤ ∑ p ∈ q.primeFactors,
        ((Finset.range (Nat.log2 N + 1)).image
          fun k => ((p ^ (k + 1) : ℕ) : ℤ)).card := by
      unfold vonMangoldtBadPrimePowers
      exact Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ q.primeFactors, (Nat.log2 N + 1) := by
      exact Finset.sum_le_sum fun _ _ =>
        Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = q.primeFactors.card * (Nat.log2 N + 1) := by
      simp [Nat.mul_add]

theorem vonMangoldt_changeLevelError_norm_le
    {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℕ} {n : ℤ}
    (hn : n ∈ Finset.Icc (1 : ℤ) N) :
    ‖conductorChangeLevelError χ vonMangoldtIntegerCoeff n‖ ≤
      if n ∈ vonMangoldtBadSupport q N then 2 * Real.log (N : ℝ) else 0 := by
  by_cases hbad : n ∈ vonMangoldtBadSupport q N
  · rw [ite_eq_left hbad]
    have hn0 : 0 ≤ n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    have hnpos : 0 < n.toNat := by
      have hn1 := (Finset.mem_Icc.mp hn).1
      omega
    have hnN : n.toNat ≤ N := Int.toNat_le.mpr (Finset.mem_Icc.mp hn).2
    have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n.toNat)
    have hΛN : ArithmeticFunction.vonMangoldt n.toNat ≤ Real.log (N : ℝ) := by
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnN))
    have he := conductorChangeLevelError_norm_sq_le χ vonMangoldtIntegerCoeff n
    have hb : ‖vonMangoldtIntegerCoeff n‖ =
        ArithmeticFunction.vonMangoldt n.toNat := by
      simp [vonMangoldtIntegerCoeff, abs_of_nonneg hΛ0]
    rw [hb] at he
    nlinarith only [he, hΛ0, hΛN,
      norm_nonneg (conductorChangeLevelError χ vonMangoldtIntegerCoeff n)]
  · rw [ite_eq_right hbad]
    have hm := Finset.mem_Icc.mp hn
    simp only [mem_vonMangoldtBadSupport, hm.1, hm.2, true_and] at hbad
    rcases not_and_or.mp hbad with hΛ | hcop
    · have hcoeff : vonMangoldtIntegerCoeff n = 0 := by
        simp [vonMangoldtIntegerCoeff, not_not.mp hΛ]
      simp [conductorChangeLevelError, hcoeff]
    · exact le_of_eq (norm_eq_zero.mpr
        (conductorChangeLevelError_eq_zero_of_isCoprime χ _ (not_not.mp hcop)))

theorem vonMangoldt_conductorErrorPrefixSquare_le
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (N : ℕ) {y : ℕ} (hy : y ≤ N) :
    conductorErrorPrefixSquare χ vonMangoldtIntegerCoeff 0 y ≤
      (2 * (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ)) ^ 2 := by
  have hsub : Finset.Icc (1 : ℤ) y ⊆ Finset.Icc (1 : ℤ) N := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (by exact_mod_cast hy)⟩
  have hnorm : ‖∑ n ∈ Finset.Icc (1 : ℤ) y,
      conductorChangeLevelError χ vonMangoldtIntegerCoeff n‖ ≤
      2 * (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Icc (1 : ℤ) y,
          conductorChangeLevelError χ vonMangoldtIntegerCoeff n‖ ≤
          ∑ n ∈ Finset.Icc (1 : ℤ) y,
            ‖conductorChangeLevelError χ vonMangoldtIntegerCoeff n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) y,
          if n ∈ vonMangoldtBadSupport q N then 2 * Real.log (N : ℝ) else 0 := by
        exact Finset.sum_le_sum fun n hn =>
          vonMangoldt_changeLevelError_norm_le χ (hsub hn)
      _ ≤ ((vonMangoldtBadSupport q N).card : ℝ) *
          (2 * Real.log (N : ℝ)) := by
        rw [← Finset.sum_filter]
        calc
          (∑ _n ∈ (Finset.Icc (1 : ℤ) y).filter
              (fun n => n ∈ vonMangoldtBadSupport q N), 2 * Real.log (N : ℝ)) =
              (((Finset.Icc (1 : ℤ) y).filter
                (fun n => n ∈ vonMangoldtBadSupport q N)).card : ℝ) *
                (2 * Real.log (N : ℝ)) := by simp
          _ ≤ ((vonMangoldtBadSupport q N).card : ℝ) *
                (2 * Real.log (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Finset.card_le_card (by
                intro n hn
                exact (Finset.mem_filter.mp hn).2)
            · positivity
      _ ≤ (q.primeFactors.card : ℝ) * (Nat.log2 N + 1 : ℝ) *
          (2 * Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast card_vonMangoldtBadSupport_le hq N
        · positivity
      _ ≤ (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) *
          (2 * Real.log (N : ℝ)) := by
        gcongr
        exact_mod_cast card_primeFactors_le_log2 hq
      _ = _ := by ring
  unfold conductorErrorPrefixSquare
  simpa using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm

theorem vonMangoldt_conductorErrorPrefixMaxSquare_le
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    conductorErrorPrefixMaxSquare χ vonMangoldtIntegerCoeff 0 N ≤
      (2 * (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ)) ^ 2 := by
  unfold conductorErrorPrefixMaxSquare
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  exact vonMangoldt_conductorErrorPrefixSquare_le hq χ N
    (by simpa [Finset.mem_range] using hy)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIBilinear

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

theorem sum_multiples_Icc_reindex {R : Type*} [AddCommMonoid R]
    (F : ℕ → R) {k y : ℕ} (hk : 0 < k) :
    (∑ n ∈ (Finset.Icc 1 y).filter (fun n => k ∣ n), F n) =
      ∑ m ∈ Finset.Icc 1 (y / k), F (k * m) := by
  refine Finset.sum_bij (fun n _ => n / k) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    have hnI := Finset.mem_Icc.mp hn.1
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd hnI.1 hn.2) hk
    · exact Nat.div_le_div_right hnI.2
  · intro n₁ hn₁ n₂ hn₂ h
    rw [Finset.mem_filter] at hn₁ hn₂
    calc
      n₁ = k * (n₁ / k) := (Nat.mul_div_cancel' hn₁.2).symm
      _ = k * (n₂ / k) := by rw [h]
      _ = n₂ := Nat.mul_div_cancel' hn₂.2
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨k * m, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · exact Nat.mul_pos hk hm.1
        · simpa [mul_comm] using (Nat.le_div_iff_mul_le hk).mp hm.2
      · exact dvd_mul_right k m
    · exact Nat.mul_div_cancel_left m hk
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

def vaughanMoebiusCoeff (d : ℕ) : ℂ := ((ArithmeticFunction.moebius d : ℤ) : ℂ)

def vaughanMangoldtCoeff (e : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt e : ℂ)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIDyadicLedger

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeIIRange (N u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun d => u < d)

@[simp] theorem mem_vaughanTypeIIRange {N u d : ℕ} :
    d ∈ vaughanTypeIIRange N u ↔ 0 < d ∧ d ≤ N ∧ u < d := by
  simp [vaughanTypeIIRange, Nat.succ_le_iff, and_assoc]

def vaughanCanonicalDyadicBases (N u : ℕ) : Finset ℕ :=
  (vaughanTypeIIRange N u).image (Nat.log 2)

def vaughanCanonicalDyadicBlock (N u k : ℕ) : Finset ℕ :=
  (vaughanTypeIIRange N u).filter (fun d => Nat.log 2 d = k)

@[simp] theorem mem_vaughanCanonicalDyadicBlock {N u k d : ℕ} :
    d ∈ vaughanCanonicalDyadicBlock N u k ↔
      0 < d ∧ d ≤ N ∧ u < d ∧ Nat.log 2 d = k := by
  simp [vaughanCanonicalDyadicBlock, and_assoc]

theorem mem_vaughanCanonicalDyadicBases_iff {N u k : ℕ} :
    k ∈ vaughanCanonicalDyadicBases N u ↔
      ∃ d ∈ vaughanCanonicalDyadicBlock N u k, True := by
  simp [vaughanCanonicalDyadicBases, vaughanCanonicalDyadicBlock]

theorem vaughanCanonicalDyadicBlock_pow_bounds {N u k d : ℕ}
    (hd : d ∈ vaughanCanonicalDyadicBlock N u k) :
    2 ^ k ≤ d ∧ d < 2 ^ (k + 1) := by
  have hpos : 0 < d := (mem_vaughanCanonicalDyadicBlock.mp hd).1
  have hlog : Nat.log 2 d = k :=
    (mem_vaughanCanonicalDyadicBlock.mp hd).2.2.2
  exact (Nat.log_eq_iff (Or.inr ⟨by omega, hpos.ne'⟩)).mp hlog

theorem sum_vaughanCanonicalDyadicBlock {M : Type*} [AddCommMonoid M]
    (N u : ℕ) (f : ℕ → M) :
    (∑ k ∈ vaughanCanonicalDyadicBases N u,
      ∑ d ∈ vaughanCanonicalDyadicBlock N u k, f d) =
        ∑ d ∈ vaughanTypeIIRange N u, f d := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun d hd => Finset.mem_image.mpr ⟨d, hd, rfl⟩) f

theorem card_vaughanCanonicalDyadicBases_le (N u : ℕ) :
    (vaughanCanonicalDyadicBases N u).card ≤ Nat.log 2 N + 1 := by
  calc
    (vaughanCanonicalDyadicBases N u).card ≤
        (Finset.range (Nat.log 2 N + 1)).card := by
      apply Finset.card_le_card
      intro k hk
      rw [Finset.mem_range]
      rw [vaughanCanonicalDyadicBases, Finset.mem_image] at hk
      obtain ⟨d, hd, rfl⟩ := hk
      have hdN : d ≤ N := (mem_vaughanTypeIIRange.mp hd).2.1
      exact Nat.lt_succ_of_le (Nat.log_monotone hdN)
    _ = Nat.log 2 N + 1 := Finset.card_range _

def vaughanCanonicalDyadicRectangles (N u v : ℕ) : Finset (ℕ × ℕ) :=
  vaughanCanonicalDyadicBases N u ×ˢ vaughanCanonicalDyadicBases N v

theorem card_vaughanCanonicalDyadicRectangles_le (N u v : ℕ) :
    (vaughanCanonicalDyadicRectangles N u v).card ≤ (Nat.log 2 N + 1) ^ 2 := by
  rw [vaughanCanonicalDyadicRectangles, Finset.card_product, pow_two]
  exact Nat.mul_le_mul (card_vaughanCanonicalDyadicBases_le N u)
    (card_vaughanCanonicalDyadicBases_le N v)

def vaughanTypeIIFullAt (n u v : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d => u < d),
    ∑ e ∈ (n / d).divisors.filter (fun e => v < e),
      vaughanMoebiusCoeff d * vaughanMangoldtCoeff e

theorem vaughanTypeIIFullAt_eq_vaughanThird (n u v : ℕ) :
    vaughanTypeIIFullAt n u v = (Sieve.vaughanThird n u v : ℂ) := by
  unfold vaughanTypeIIFullAt Sieve.vaughanThird
    vaughanMoebiusCoeff vaughanMangoldtCoeff
  push_cast
  rfl

theorem vaughanTypeIIFullAt_eq_bounded_rectangular {n N u v : ℕ}
    (hn : 0 < n) (hnN : n ≤ N) :
    vaughanTypeIIFullAt n u v =
      ∑ d ∈ vaughanTypeIIRange N u,
        ∑ e ∈ vaughanTypeIIRange N v,
          if d * e ∣ n then
            vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0 := by
  unfold vaughanTypeIIFullAt
  have hdset : n.divisors.filter (fun d => u < d) =
      (vaughanTypeIIRange N u).filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hud⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      exact ⟨mem_vaughanTypeIIRange.mpr
        ⟨hdpos, (Nat.le_of_dvd hn hdn).trans hnN, hud⟩, hdn⟩
    · rintro ⟨hd, hdn⟩
      exact ⟨⟨hdn, hn.ne'⟩,
        (mem_vaughanTypeIIRange.mp hd).2.2⟩
  rw [hdset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdn : d ∣ n
  · simp only [ite_eq_left hdn]
    have hdpos : 0 < d := (mem_vaughanTypeIIRange.mp hd).1
    have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
    have heset : (n / d).divisors.filter (fun e => v < e) =
        (vaughanTypeIIRange N v).filter (fun e => d * e ∣ n) := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hed, _⟩, hve⟩
        have hmul : d * e ∣ n := (Nat.dvd_div_iff_mul_dvd hdn).mp hed
        have hepos : 0 < e := Nat.pos_of_dvd_of_pos hed hndpos
        have hen : e ≤ n := Nat.le_of_dvd hn ((dvd_mul_left e d).trans hmul)
        exact ⟨mem_vaughanTypeIIRange.mpr ⟨hepos, hen.trans hnN, hve⟩, hmul⟩
      · rintro ⟨he, hmul⟩
        have hed : e ∣ n / d := (Nat.dvd_div_iff_mul_dvd hdn).mpr hmul
        exact ⟨⟨hed, hndpos.ne'⟩,
          (mem_vaughanTypeIIRange.mp he).2.2⟩
    rw [heset, Finset.sum_filter]
  · have hde : ∀ e : ℕ, ¬ d * e ∣ n := by
      intro e h
      exact hdn ((dvd_mul_right d e).trans h)
    simp [hdn, hde]

theorem vaughanTypeIIFullAt_eq_sum_canonical_blocks {n N u v : ℕ}
    (hn : 0 < n) (hnN : n ≤ N) :
    vaughanTypeIIFullAt n u v =
      ∑ k ∈ vaughanCanonicalDyadicBases N u,
        ∑ l ∈ vaughanCanonicalDyadicBases N v,
          ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
            ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
              if d * e ∣ n then
                vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0 := by
  rw [vaughanTypeIIFullAt_eq_bounded_rectangular hn hnN]
  rw [← sum_vaughanCanonicalDyadicBlock N u (fun d =>
    ∑ e ∈ vaughanTypeIIRange N v,
      if d * e ∣ n then
        vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0)]
  apply Finset.sum_congr rfl
  intro k hk

  rw [Finset.sum_comm, ← sum_vaughanCanonicalDyadicBlock N v]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

def vaughanTypeIICanonicalBlockPrefix
    (b : ℕ → ℂ) (y N u v k l q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    b n * χ.1 (n : ZMod q) *
      ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
        ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
          if d * e ∣ n then
            vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0

def vaughanTypeIICanonicalBilinearBlock
    (b : ℕ → ℂ) (y N u v k l q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
    (vaughanMoebiusCoeff d * χ.1 (d : ZMod q)) *
      ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
        (vaughanMangoldtCoeff e * χ.1 (e : ZMod q)) *
          ∑ m ∈ Finset.Icc 1 (y / (d * e)),
            b (d * e * m) * χ.1 (m : ZMod q)

theorem vaughanTypeIICanonicalBlockPrefix_eq_bilinear
    (b : ℕ → ℂ) (y N u v k l q : ℕ) (χ : PrimitiveCharacter q) :
    vaughanTypeIICanonicalBlockPrefix b y N u v k l q χ =
      vaughanTypeIICanonicalBilinearBlock b y N u v k l q χ := by
  unfold vaughanTypeIICanonicalBlockPrefix vaughanTypeIICanonicalBilinearBlock
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hdpos : 0 < d := (mem_vaughanCanonicalDyadicBlock.mp hd).1
  have hepos : 0 < e := (mem_vaughanCanonicalDyadicBlock.mp he).1
  have hkpos : 0 < d * e := Nat.mul_pos hdpos hepos
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  rw [sum_multiples_Icc_reindex
    (fun n => b n * χ.1 (n : ZMod q) *
      (vaughanMoebiusCoeff d * vaughanMangoldtCoeff e)) hkpos]
  apply Finset.sum_congr rfl
  intro m hm
  have hcast : ((d * e * m : ℕ) : ZMod q) =
      (d : ZMod q) * (e : ZMod q) * (m : ZMod q) := by
    simp only [Nat.cast_mul]
  rw [hcast, map_mul, map_mul]
  ring

def vaughanTypeIIFullPrefix
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    b n * χ.1 (n : ZMod q) * vaughanTypeIIFullAt n u v

theorem vaughanTypeIIFullPrefix_eq_sum_canonical_bilinear
    (b : ℕ → ℂ) (y N u v q : ℕ) (χ : PrimitiveCharacter q) (hyN : y ≤ N) :
    vaughanTypeIIFullPrefix b y u v q χ =
      ∑ k ∈ vaughanCanonicalDyadicBases N u,
        ∑ l ∈ vaughanCanonicalDyadicBases N v,
          vaughanTypeIICanonicalBilinearBlock b y N u v k l q χ := by
  calc
    vaughanTypeIIFullPrefix b y u v q χ =
        ∑ n ∈ Finset.Icc 1 y,
          b n * χ.1 (n : ZMod q) *
            (∑ k ∈ vaughanCanonicalDyadicBases N u,
              ∑ l ∈ vaughanCanonicalDyadicBases N v,
                ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
                  ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
                    if d * e ∣ n then
                      vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0) := by
      unfold vaughanTypeIIFullPrefix
      apply Finset.sum_congr rfl
      intro n hn
      rw [vaughanTypeIIFullAt_eq_sum_canonical_blocks
        (Finset.mem_Icc.mp hn).1 ((Finset.mem_Icc.mp hn).2.trans hyN)]
    _ = ∑ k ∈ vaughanCanonicalDyadicBases N u,
          ∑ l ∈ vaughanCanonicalDyadicBases N v,
            vaughanTypeIICanonicalBlockPrefix b y N u v k l q χ := by
      unfold vaughanTypeIICanonicalBlockPrefix
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _ = ∑ k ∈ vaughanCanonicalDyadicBases N u,
          ∑ l ∈ vaughanCanonicalDyadicBases N v,
            vaughanTypeIICanonicalBilinearBlock b y N u v k l q χ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      exact vaughanTypeIICanonicalBlockPrefix_eq_bilinear b y N u v k l q χ

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeILongVariable

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeIShortRange (y u : ℕ) : Finset ℕ := Finset.Icc 1 (min y u)

@[simp] theorem mem_vaughanTypeIShortRange {y u d : ℕ} :
    d ∈ vaughanTypeIShortRange y u ↔ 0 < d ∧ d ≤ y ∧ d ≤ u := by
  simp [vaughanTypeIShortRange, Nat.succ_le_iff]

def vaughanTypeIFirstAt (n u : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ u),
    (((ArithmeticFunction.moebius d : ℤ) : ℂ) * Real.log ((n / d : ℕ) : ℝ))

def vaughanTypeIMiddleAt (n u v : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ u),
    ∑ e ∈ (n / d).divisors.filter (fun e => e ≤ v),
      (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArithmeticFunction.vonMangoldt e : ℂ))

@[simp] theorem vaughanTypeIFirstAt_eq_cast (n u : ℕ) :
    vaughanTypeIFirstAt n u = (Sieve.vaughanFirst n u : ℂ) := by
  unfold vaughanTypeIFirstAt Sieve.vaughanFirst
  push_cast
  rfl

@[simp] theorem vaughanTypeIMiddleAt_eq_cast (n u v : ℕ) :
    vaughanTypeIMiddleAt n u v = (Sieve.vaughanMiddle n u v : ℂ) := by
  unfold vaughanTypeIMiddleAt Sieve.vaughanMiddle
  push_cast
  rfl

private lemma wu115_divisors_filter_eq_shortRange
    {n y u : ℕ} (hn : 0 < n) (hny : n ≤ y) :
    n.divisors.filter (fun d => d ≤ u) =
      (vaughanTypeIShortRange y u).filter (fun d => d ∣ n) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, _⟩, hdu⟩
    have hdpos := Nat.pos_of_dvd_of_pos hdn hn
    exact ⟨mem_vaughanTypeIShortRange.mpr
      ⟨hdpos, (Nat.le_of_dvd hn hdn).trans hny, hdu⟩, hdn⟩
  · rintro ⟨hd, hdn⟩
    exact ⟨⟨hdn, hn.ne'⟩, (mem_vaughanTypeIShortRange.mp hd).2.2⟩

theorem vaughanTypeIFirstAt_eq_bounded {n y u : ℕ} (hn : 0 < n) (hny : n ≤ y) :
    vaughanTypeIFirstAt n u =
      ∑ d ∈ vaughanTypeIShortRange y u,
        if d ∣ n then
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * Real.log ((n / d : ℕ) : ℝ))
        else 0 := by
  unfold vaughanTypeIFirstAt
  rw [wu115_divisors_filter_eq_shortRange hn hny, Finset.sum_filter]

theorem vaughanTypeIMiddleAt_eq_bounded {n y u v : ℕ} (hn : 0 < n) (hny : n ≤ y) :
    vaughanTypeIMiddleAt n u v =
      ∑ d ∈ vaughanTypeIShortRange y u,
        ∑ e ∈ vaughanTypeIShortRange y v,
          if d * e ∣ n then
            (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              (ArithmeticFunction.vonMangoldt e : ℂ))
          else 0 := by
  unfold vaughanTypeIMiddleAt
  rw [wu115_divisors_filter_eq_shortRange hn hny, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdn : d ∣ n
  · simp only [ite_eq_left hdn]
    have hdpos : 0 < d := (mem_vaughanTypeIShortRange.mp hd).1
    have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
    have heset : (n / d).divisors.filter (fun e => e ≤ v) =
        (vaughanTypeIShortRange y v).filter (fun e => d * e ∣ n) := by
      rw [wu115_divisors_filter_eq_shortRange hndpos ((Nat.div_le_self n d).trans hny)]
      simp_rw [Nat.dvd_div_iff_mul_dvd hdn]
    rw [heset, Finset.sum_filter]
  · have hde : ∀ e : ℕ, ¬ d * e ∣ n := by
      intro e h
      exact hdn ((dvd_mul_right d e).trans h)
    simp [hdn, hde]

def vaughanTypeIFirstPrefix
    (b : ℕ → ℂ) (y u q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    b n * χ.1 (n : ZMod q) * vaughanTypeIFirstAt n u

def vaughanTypeIFirstLong
    (b : ℕ → ℂ) (y u q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ d ∈ vaughanTypeIShortRange y u,
    ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ.1 (d : ZMod q)) *
      ∑ m ∈ Finset.Icc 1 (y / d),
        (b (d * m) * Real.log (m : ℝ)) * χ.1 (m : ZMod q))

theorem vaughanTypeIFirstPrefix_eq_long
    (b : ℕ → ℂ) (y u q : ℕ) (χ : PrimitiveCharacter q) :
    vaughanTypeIFirstPrefix b y u q χ = vaughanTypeIFirstLong b y u q χ := by
  unfold vaughanTypeIFirstPrefix vaughanTypeIFirstLong
  calc
    (∑ n ∈ Finset.Icc 1 y, b n * χ.1 (n : ZMod q) * vaughanTypeIFirstAt n u) =
        ∑ n ∈ Finset.Icc 1 y, b n * χ.1 (n : ZMod q) *
          ∑ d ∈ vaughanTypeIShortRange y u,
            if d ∣ n then (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              Real.log ((n / d : ℕ) : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [vaughanTypeIFirstAt_eq_bounded (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2]
    _ = ∑ d ∈ vaughanTypeIShortRange y u,
        ∑ n ∈ Finset.Icc 1 y,
          if d ∣ n then b n * χ.1 (n : ZMod q) *
            (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              Real.log ((n / d : ℕ) : ℝ)) else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos := (mem_vaughanTypeIShortRange.mp hd).1
      rw [← Finset.sum_filter]
      rw [sum_multiples_Icc_reindex
        (fun n => b n * χ.1 (n : ZMod q) *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            Real.log ((n / d : ℕ) : ℝ))) hdpos]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.mul_div_cancel_left m hdpos]
      rw [show ((d * m : ℕ) : ZMod q) = (d : ZMod q) * (m : ZMod q) by
        simp only [Nat.cast_mul], map_mul]
      ring

def vaughanTypeIMiddlePrefix
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    b n * χ.1 (n : ZMod q) * vaughanTypeIMiddleAt n u v

def vaughanTypeIMiddleLong
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ d ∈ vaughanTypeIShortRange y u,
    ∑ e ∈ vaughanTypeIShortRange y v,
      (((((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (ArithmeticFunction.vonMangoldt e : ℂ)) *
          χ.1 (d : ZMod q) * χ.1 (e : ZMod q)) *
        ∑ m ∈ Finset.Icc 1 (y / (d * e)),
          b (d * e * m) * χ.1 (m : ZMod q))

theorem vaughanTypeIMiddlePrefix_eq_long
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) :
    vaughanTypeIMiddlePrefix b y u v q χ =
      vaughanTypeIMiddleLong b y u v q χ := by
  unfold vaughanTypeIMiddlePrefix vaughanTypeIMiddleLong
  calc
    (∑ n ∈ Finset.Icc 1 y, b n * χ.1 (n : ZMod q) * vaughanTypeIMiddleAt n u v) =
        ∑ n ∈ Finset.Icc 1 y, b n * χ.1 (n : ZMod q) *
          ∑ d ∈ vaughanTypeIShortRange y u,
            ∑ e ∈ vaughanTypeIShortRange y v,
              if d * e ∣ n then (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                (ArithmeticFunction.vonMangoldt e : ℂ)) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [vaughanTypeIMiddleAt_eq_bounded (Finset.mem_Icc.mp hn).1
        (Finset.mem_Icc.mp hn).2]
    _ = ∑ d ∈ vaughanTypeIShortRange y u,
        ∑ e ∈ vaughanTypeIShortRange y v,
          ∑ n ∈ Finset.Icc 1 y,
            if d * e ∣ n then b n * χ.1 (n : ZMod q) *
              ((((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                (ArithmeticFunction.vonMangoldt e : ℂ))) else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hdpos := (mem_vaughanTypeIShortRange.mp hd).1
      have hepos := (mem_vaughanTypeIShortRange.mp he).1
      have hde : 0 < d * e := Nat.mul_pos hdpos hepos
      rw [← Finset.sum_filter]
      rw [sum_multiples_Icc_reindex
        (fun n => b n * χ.1 (n : ZMod q) *
          ((((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            (ArithmeticFunction.vonMangoldt e : ℂ)))) hde]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [show ((d * e * m : ℕ) : ZMod q) =
        (d : ZMod q) * (e : ZMod q) * (m : ZMod q) by
          simp only [Nat.cast_mul], map_mul, map_mul]
      ring

def vaughanTypeILongPrefix
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  vaughanTypeIFirstLong b y u q χ - vaughanTypeIMiddleLong b y u v q χ

theorem vaughanTypeIPrefix_eq_long
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) :
    (∑ n ∈ Finset.Icc 1 y,
      b n * χ.1 (n : ZMod q) * (vaughanTypeI n u v : ℂ)) =
      vaughanTypeILongPrefix b y u v q χ := by
  simp only [vaughanTypeI]
  push_cast
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  unfold vaughanTypeILongPrefix
  exact congrArg₂ (· - ·)
    (by simpa [vaughanTypeIFirstPrefix] using
      vaughanTypeIFirstPrefix_eq_long b y u q χ)
    (by simpa [vaughanTypeIMiddlePrefix] using
      vaughanTypeIMiddlePrefix_eq_long b y u v q χ)

def vaughanTypeILongCoeff (b : ℤ → ℂ) (u v : ℕ) (n : ℤ) : ℂ :=
  b n * (vaughanTypeI n.toNat u v : ℂ)

theorem primitiveCharacterPrefixSquare_typeI_eq_long
    (b : ℤ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) :
    primitiveCharacterPrefixSquare (vaughanTypeILongCoeff b u v) 0 y q χ =
      ‖vaughanTypeILongPrefix (fun n => b n) y u v q χ‖ ^ 2 := by
  unfold primitiveCharacterPrefixSquare
  simp only [zero_add]
  have hsum := sum_Ioc_nat_eq_sum_Icc_int 0 0 y
    (fun z => vaughanTypeILongCoeff b u v z * χ.1 (z : ZMod q))
  have hsum' :
      (∑ n ∈ Finset.Ioc 0 y,
        vaughanTypeILongCoeff b u v (n : ℤ) * χ.1 (n : ZMod q)) =
      ∑ z ∈ Finset.Icc (1 : ℤ) y,
        vaughanTypeILongCoeff b u v z * χ.1 (z : ZMod q) := by
    simpa using hsum
  rw [← hsum']
  have hset : Finset.Ioc 0 y = Finset.Icc 1 y := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset]
  rw [← vaughanTypeIPrefix_eq_long (fun n => b n) y u v q χ]
  congr 2
  apply Finset.sum_congr rfl
  intro n hn
  simp only [vaughanTypeILongCoeff, Int.toNat_natCast]
  ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIPrimitiveBilinear

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def vaughanBilinearTensorCoeff
    (β : ℕ → ℂ) (c : ℕ → ℂ) (y d : ℕ) (ES : Finset ℕ) (t : ℤ) : ℂ :=
  ∑ e ∈ ES, ∑ m ∈ Finset.Icc 1 (y / (d * e)),
    if ((e * m : ℕ) : ℤ) = t then β e * c (d * t.toNat) else 0

def vaughanBilinearBlockOn
    (α β : ℕ → ℂ) (c : ℕ → ℂ) (y : ℕ) (DS ES : Finset ℕ)
    (q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ d ∈ DS, (α d * χ.1 (d : ZMod q)) *
    ∑ e ∈ ES, (β e * χ.1 (e : ZMod q)) *
      ∑ m ∈ Finset.Icc 1 (y / (d * e)),
        c (d * e * m) * χ.1 (m : ZMod q)

theorem vaughanBilinearInner_eq_tensor
    (β : ℕ → ℂ) (c : ℕ → ℂ) (y d : ℕ) (ES : Finset ℕ)
    (q : ℕ) (χ : PrimitiveCharacter q) (hd : 0 < d)
    (hES : ∀ e ∈ ES, 0 < e) :
    (∑ e ∈ ES, (β e * χ.1 (e : ZMod q)) *
        ∑ m ∈ Finset.Icc 1 (y / (d * e)),
          c (d * e * m) * χ.1 (m : ZMod q)) =
      ∑ t ∈ Finset.Icc (1 : ℤ) y,
        vaughanBilinearTensorCoeff β c y d ES t * χ.1 (t : ZMod q) := by
  unfold vaughanBilinearTensorCoeff
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have hepos : 0 < e := hES e he
  have hde : 0 < d * e := Nat.mul_pos hd hepos
  have hmI := Finset.mem_Icc.mp hm
  have hem_le : e * m ≤ y := by
    have hdem : d * e * m ≤ y := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Nat.le_div_iff_mul_le hde).mp hmI.2
    exact (Nat.le_mul_of_pos_left (e * m) hd).trans
      (by simpa [mul_assoc] using hdem)
  have hem_pos : 0 < e * m := Nat.mul_pos hepos hmI.1
  have hsingle :
      (∑ t ∈ Finset.Icc (1 : ℤ) y,
        (if ((e * m : ℕ) : ℤ) = t then β e * c (d * t.toNat) else 0) *
          χ.1 (t : ZMod q)) =
        (β e * c (d * (e * m))) * χ.1 ((e * m : ℕ) : ZMod q) := by
    have hem_mem : ((e * m : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ) y :=
      Finset.mem_Icc.mpr
        ⟨by exact_mod_cast hem_pos, by exact_mod_cast hem_le⟩
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left hem_mem]
    simp only [Int.toNat_natCast, Int.cast_natCast]
  rw [hsingle]
  rw [show ((e * m : ℕ) : ZMod q) =
    (e : ZMod q) * (m : ZMod q) by simp only [Nat.cast_mul], map_mul]
  ring_nf

theorem vaughanBilinearBlockOn_eq_tensor
    (α β : ℕ → ℂ) (c : ℕ → ℂ) (y : ℕ) (DS ES : Finset ℕ)
    (q : ℕ) (χ : PrimitiveCharacter q)
    (hDS : ∀ d ∈ DS, 0 < d) (hES : ∀ e ∈ ES, 0 < e) :
    vaughanBilinearBlockOn α β c y DS ES q χ =
      ∑ d ∈ DS, (α d * χ.1 (d : ZMod q)) *
        ∑ t ∈ Finset.Icc (1 : ℤ) y,
          vaughanBilinearTensorCoeff β c y d ES t * χ.1 (t : ZMod q) := by
  unfold vaughanBilinearBlockOn
  apply Finset.sum_congr rfl
  intro d hd
  rw [vaughanBilinearInner_eq_tensor β c y d ES q χ (hDS d hd) hES]

def vaughanBilinearLargeSieveConstant (y Q : ℕ) : ℝ :=
  largeSieveBound y (1 / (Q : ℝ) ^ 2)

theorem vaughanBilinearLargeSieveConstant_eq_explicit
    (y Q : ℕ) (hQ : 0 < Q) :
    vaughanBilinearLargeSieveConstant y Q =
      (y : ℝ) +
        (2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12) *
          (Q : ℝ) ^ 2 := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hOneDiv : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by
    field_simp [hQr]
  have hDivide (x : ℝ) : x / (1 / (Q : ℝ) ^ 2) = x * (Q : ℝ) ^ 2 := by
    field_simp [hQr]
  unfold vaughanBilinearLargeSieveConstant largeSieveBound
  rw [hOneDiv, hDivide]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIActualTensorEnergy

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTensorFiber (y d : ℕ) (ES : Finset ℕ) (t : ℤ) : Finset ℕ :=
  ES.filter fun e => ∃ m ∈ Finset.Icc 1 (y / (d * e)), ((e * m : ℕ) : ℤ) = t

private theorem wu79_tensor_inner_sum_eq_indicator
    (z : ℂ) (y d e : ℕ) (t : ℤ) (he : 0 < e) :
    (∑ m ∈ Finset.Icc 1 (y / (d * e)),
      if ((e * m : ℕ) : ℤ) = t then z else 0) =
      if ∃ m ∈ Finset.Icc 1 (y / (d * e)), ((e * m : ℕ) : ℤ) = t then z else 0 := by
  by_cases h : ∃ m ∈ Finset.Icc 1 (y / (d * e)), ((e * m : ℕ) : ℤ) = t
  · obtain ⟨m, hm, hmt⟩ := h
    rw [ite_eq_left ⟨m, hm, hmt⟩]
    rw [Finset.sum_eq_single m]
    · simp [hmt]
    · intro m' hm' hne
      rw [ite_eq_right]
      intro hm't
      apply hne
      apply Nat.eq_of_mul_eq_mul_left he
      exact_mod_cast hm't.trans hmt.symm
    · intro hmnot
      exact False.elim (hmnot hm)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro m hm
    rw [ite_eq_right]
    exact fun hmt => h ⟨m, hm, hmt⟩

theorem vaughanBilinearTensorCoeff_eq_fiber
    (b : ℕ → ℂ) (y d : ℕ) (ES : Finset ℕ) (t : ℤ)
    (hES : ∀ e ∈ ES, 0 < e) :
    vaughanBilinearTensorCoeff vaughanMangoldtCoeff b y d ES t =
      ∑ e ∈ vaughanTensorFiber y d ES t,
        vaughanMangoldtCoeff e * b (d * t.toNat) := by
  unfold vaughanBilinearTensorCoeff vaughanTensorFiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  rw [wu79_tensor_inner_sum_eq_indicator
    (vaughanMangoldtCoeff e * b (d * t.toNat)) y d e t (hES e he)]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIActualTensorMoment

namespace AnalyticNumberTheory.LargeSieve

open Finset

open scoped BigOperators ArithmeticFunction

noncomputable def divisorSquarePrefix (X : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (1 : ℤ) X, ((t.toNat.divisors.card : ℝ) ^ 2)

def DivisorSquareMomentBound (C : ℝ) : Prop :=
  ∀ X : ℕ, divisorSquarePrefix X ≤
    C * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 3

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ImprimitiveConductorWeightLinear

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def conductorHarmonicFactor (R : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 R, (e : ℝ)⁻¹

theorem conductorHarmonicFactor_nonneg (R : ℕ) :
    0 ≤ conductorHarmonicFactor R := by
  unfold conductorHarmonicFactor
  positivity

private theorem wu75_conductorHarmonicFactor_mono : Monotone conductorHarmonicFactor := by
  intro R S hRS
  unfold conductorHarmonicFactor
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right hRS
  · intro e _ _
    positivity

private theorem wu75_harmonic_step (k : ℕ) (hk : 0 < k) :
    (((k + 1 : ℕ) : ℝ)⁻¹) ≤
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkspos : (0 : ℝ) < k + 1 := by positivity
  have hratio : (0 : ℝ) < (k : ℝ) / (k + 1 : ℝ) := div_pos hkpos hkspos
  have hlog := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div (ne_of_gt hkpos) (ne_of_gt hkspos)] at hlog
  have hid : (k : ℝ) / (k + 1 : ℝ) - 1 = -((k + 1 : ℝ)⁻¹) := by
    field_simp
    ring
  rw [hid] at hlog
  norm_num only [Nat.cast_add, Nat.cast_one] at hlog ⊢
  linarith

theorem conductorHarmonicFactor_le (R : ℕ) :
    conductorHarmonicFactor R ≤ 1 + Real.log (R : ℝ) := by
  induction R with
  | zero => simp [conductorHarmonicFactor]
  | succ R ih =>
      by_cases hR : R = 0
      · subst R; norm_num [conductorHarmonicFactor]
      · rw [conductorHarmonicFactor, Finset.sum_Icc_succ_top (by omega)]
        rw [conductorHarmonicFactor] at ih
        have hs := wu75_harmonic_step R (Nat.pos_of_ne_zero hR)
        norm_num only [Nat.cast_add, Nat.cast_one] at hs ⊢
        linarith

theorem totientRatio_le_card_divisors (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) := by
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  nth_rw 1 [← Nat.sum_totient n]
  rw [Nat.cast_sum, Finset.sum_div]
  calc
    (∑ d ∈ n.divisors, (d.totient : ℝ) / (n.totient : ℝ))
      ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        apply (div_le_one hφ).2
        exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hn)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = (n.divisors.card : ℝ) := by simp

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.BilinearTensorFourthMomentExplicit

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def primitiveBilinearQFactor (Q : ℕ) : ℝ :=
  2 * (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) + 12

lemma one_le_primitiveBilinearQFactor (Q : ℕ) :
    1 ≤ primitiveBilinearQFactor Q := by
  unfold primitiveBilinearQFactor
  have h : 0 ≤ (Nat.ceil (Real.log ((Q : ℝ) ^ 2) / Real.log 2) : ℝ) := by
    positivity
  linarith

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthCofactor

namespace Wu2008DoubleSieve.SeventhEighth

theorem relative_purification {N a b p : ℕ}
    (ha : Nat.Prime a) (hpN : p ≤ N) (hp : Nat.Prime p)
    (hd : a * b ∣ N - p) (hs : Sifted (N * a) ((N - p) / (a * b)) b)
    (hpbad : ¬ p ∣ N) (hasq : ¬ a ^ 2 ∣ N - p) :
    ∀ q : ℕ, Nat.Prime q → q ∣ (N - p) / (a * b) → b ≤ q := by
  intro q hq hqd
  have hqn : q ∣ N - p := by
    rw [← Nat.mul_div_cancel' hd]
    exact hqd.trans (dvd_mul_left _ _)
  have hqN : ¬ q ∣ N := by
    intro h
    have hqp : q ∣ p := by
      simpa only [Nat.sub_sub_self hpN] using Nat.dvd_sub h hqn
    rcases (Nat.dvd_prime hp).mp hqp with h1 | heq
    · exact hq.ne_one h1
    · exact hpbad (heq ▸ h)
  have hqa : ¬ q ∣ a := by
    intro h
    rcases (Nat.dvd_prime ha).mp h with h1 | heq
    · exact hq.ne_one h1
    · subst q
      obtain ⟨k, hk⟩ := hqd
      apply hasq
      refine ⟨b * k, ?_⟩
      rw [← Nat.mul_div_cancel' hd, hk]
      ring
  by_contra hlt
  exact hs q hq ((hq.coprime_iff_not_dvd.mpr hqN).mul_right
    (hq.coprime_iff_not_dvd.mpr hqa)) (by exact_mod_cast (Nat.lt_of_not_ge hlt)) hqd

theorem cofactor_one_or_prime {N a b p : ℕ}
    (hN : 4 ≤ N) (he : Even N) (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hgeom : N ≤ a * b ^ 3)
    (hp : p ∈ sieveCarrier N (a * b) (N * a) b)
    (hpbad : ¬ p ∣ N) (hasq : ¬ a ^ 2 ∣ N - p) :
    (N - p) / (a * b) = 1 ∨
      (Nat.Prime ((N - p) / (a * b)) ∧ b ≤ (N - p) / (a * b)) := by
  classical
  obtain ⟨hpr, hpp, hd, hs⟩ := Finset.mem_filter.mp hp
  have hpN : p ≤ N := by have := Finset.mem_range.mp hpr; omega
  have hn := complement_pos_of_even hN he hpN hpp
  have hm : 0 < (N - p) / (a * b) :=
    Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.mul_pos ha.pos hb.pos)
  have hrough := relative_purification ha hpN hpp hd hs hpbad hasq
  by_cases h1 : (N - p) / (a * b) = 1
  · exact Or.inl h1
  right
  have hprime : Nat.Prime ((N - p) / (a * b)) := by
    by_contra hnp
    have hmin := hrough _ (Nat.minFac_prime h1) (Nat.minFac_dvd _)
    have hsq := Nat.minFac_sq_le_self hm hnp
    have hb2 : b ^ 2 ≤ (N - p) / (a * b) :=
      (Nat.pow_le_pow_left hmin 2).trans hsq
    have hprod := Nat.mul_le_mul_left (a * b) hb2
    rw [Nat.mul_div_cancel' hd] at hprod
    have hid : a * b * b ^ 2 = a * b ^ 3 := by ring
    rw [hid] at hprod
    have := hpp.pos
    omega
  exact ⟨hprime, hrough _ hprime (dvd_refl _)⟩

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: Hf4QuadRationalModel

namespace Hf4Quad.RationalModel

theorem radical :
    (⟨7745966692415/2000000000000,0,0,0,1/2000000000000⟩ : Certificate).Valid
      (fun _ => TerminalE.radical) := by
  simpa [Certificate.Valid, Certificate.cubic] using Model.radical

end Hf4Quad.RationalModel

end
