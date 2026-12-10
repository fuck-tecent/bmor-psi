import Conjectures.Goldbach.KcTargetThm12Existence.RectangleEnd
import Conjectures.Goldbach.KcTargetThm12Existence.RectangleHeight

namespace KcShortRectangle

open Finset Polynomial Real
open scoped Classical

/- Arithmetic estimates adapted from Andrew D. Droll and contributors.
   Copyright 2026 the authors of goldbach-frontier. Apache-2.0.
   Source and notices: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
   Reused via the verified Type2SixCellLossTail/EulerSeries.lean, aeeb8d927. -/
private theorem succ_pow_le_factorial_mul_two_pow (k a : ℕ) :
    (a + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ a := by
  calc
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
      simpa only [show a + k + 1 - k = a + 1 by omega] using
        (a + k).pow_sub_le_descFactorial k
    _ = k.factorial * (a + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (a + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ a := by rw [pow_add]; ac_rfl

private theorem succ_pow_le_prime_pow {k p : ℕ} (hp : 2 ^ k ≤ p) (a : ℕ) :
    (a + 1) ^ k ≤ p ^ a := by
  calc
    (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
    _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

theorem card_divisors_pow_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
    (m.divisors.card : ℝ) ^ k ≤ C * m := by
  let B : ℕ := k.factorial * 2 ^ k
  have hB : 0 < B := Nat.mul_pos k.factorial_pos (pow_pos (by decide) _)
  refine ⟨(B ^ (2 ^ k) : ℕ), Nat.cast_pos.mpr (pow_pos hB _), ?_⟩
  intro m hm
  have hsmall : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (range (2 ^ k)).card :=
        card_le_card fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hbound : m.divisors.card ^ k ≤ B ^ (2 ^ k) * m := by
    rw [Nat.card_divisors hm, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ k then B else 1) * p ^ m.factorization p := by
        apply Finset.prod_le_prod
        intro p hp
        split_ifs with h
        · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          exact (succ_pow_le_factorial_mul_two_pow k _).trans
            (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
        · simpa only [one_mul] using succ_pow_le_prime_pow (not_lt.mp h) (m.factorization p)
      _ = B ^ (m.primeFactors.filter (· < 2 ^ k)).card * m := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization hm]
      _ ≤ B ^ (2 ^ k) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hB hsmall)
  exact_mod_cast hbound

/-- The standard arbitrarily small power bound for the divisor function. -/
theorem exists_card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkinv := (div_lt_iff₀ hε).mp hk
  have hk' : 0 < (k : ℝ) := (one_div_pos.mpr hε).trans hk
  have hle : 1 / (k : ℝ) ≤ ε := (div_le_iff₀ hk').mpr (by simpa [mul_comm] using hkinv.le)
  obtain ⟨C, hC, hbound⟩ := card_divisors_pow_le k
  refine ⟨C ^ (1 / (k : ℝ)), Real.rpow_pos_of_pos hC _, fun m hm => ?_⟩
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
  have hb := Real.rpow_le_rpow (y := C * m)
    (by positivity : 0 ≤ (m.divisors.card : ℝ) ^ k) (hbound m hm) (by positivity : 0 ≤ 1 / (k : ℝ))
  have hkcalc : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hkcalc,
    Real.rpow_one, Real.mul_rpow hC.le (Nat.cast_nonneg _)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm' hle) (by positivity))

/-- Appendix C.5 after the determinant has produced a nontrivial integer relation
of degree at most `d` and coefficient height at most `Q^r`. -/
theorem exists_card_bound_of_integer_relation {I : Type*} (d r : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ (S : Finset I) (x y : I → ℤ)
      (p : ℕ) (_ : p.Prime) (A B : ℤ[X]),
      (A ≠ 0 ∨ B ≠ 0) → A.natDegree ≤ d → B.natDegree ≤ d →
      (∀ i, |(A.coeff i : ℝ)| ≤ Q^r) → (∀ i, |(B.coeff i : ℝ)| ≤ Q^r) →
      Set.InjOn x (↑S : Set I) → (∀ a ∈ S, ∀ b ∈ S, (x a - x b).natAbs < p) →
      ∀ (L U : (ZMod p)[X]) (root : ZMod p), L ≠ 0 →
      L.natDegree ≤ 1 → U.natDegree ≤ 1 → L.eval root = 0 → U.eval root ≠ 0 →
      (∀ a ∈ S, A.eval (x a) * y a + B.eval (x a) = 0) →
      (∀ a ∈ S, L.eval (x a : ZMod p) * (y a : ZMod p) = U.eval (x a : ZMod p)) →
      (S.card : ℝ) ≤ C * Q ^ ε := by
  classical
  let E : ℝ := 2 ^ d * Real.sqrt (d + 1)
  have hsqrt : 1 ≤ Real.sqrt ((d : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg d))
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsqrt
  let M : ℝ := ((2 * d).factorial : ℝ) * E ^ (2 * d)
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (zero_lt_one.trans_le hE) _)
  let s : ℕ := r * (2 * d)
  let δ : ℝ := ε / ((s : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : (s : ℝ) * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨Cδ, hCδ, hdiv⟩ := exists_card_divisors_le_rpow δ hδ
  let K : ℝ := (d : ℝ) * (2 * Cδ * M ^ δ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K + ((d : ℝ) + 1) + d, by positivity, ?_⟩
  intro Q hQ S x y p hp A B hab hdA hdB hcA hcB hx hw L U root hL hdL hdU hr hu hv hm
  let _ : Fact p.Prime := ⟨hp⟩
  have hQε : 1 ≤ Q ^ ε := Real.one_le_rpow hQ hε.le
  obtain hAz | hAz := eq_or_ne A 0
  · have hBz := hab.resolve_left (fun h => h hAz)
    have hcard := (card_le_degree_of_zeros hx hBz (fun a ha => by simpa [hAz] using hv a ha)).trans hdB
    calc
      (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard
      _ ≤ (K + ((d : ℝ) + 1) + d) * Q^ε :=
        (show (d : ℝ) ≤ K + ((d : ℝ) + 1) + d by linarith).trans
          (le_mul_of_one_le_right (by positivity) hQε)
  obtain ⟨G, A', B', hG, hA', hAG, hBG, hrelPrime⟩ := exists_relPrime_quotients hAz
  let Good := S.filter (fun a => G.eval (x a) ≠ 0)
  let Bad := S.filter (fun a => G.eval (x a) = 0)
  have hgsub : Good ⊆ S := Finset.filter_subset _ _
  have hbsub : Bad ⊆ S := Finset.filter_subset _ _
  have hcount : Good.card + Bad.card = S.card := by
    simpa [Good, Bad] using S.card_filter_add_card_filter_not (fun a => G.eval (x a) ≠ 0)
  have hAdvd : A' ∣ A := ⟨G, by simpa [mul_comm] using hAG⟩
  have hBdvd : B' ∣ B := ⟨G, by simpa [mul_comm] using hBG⟩
  have hdA' := (Polynomial.natDegree_le_of_dvd hAdvd hAz).trans hdA
  have hdG : G.natDegree ≤ d :=
    (Polynomial.natDegree_le_of_dvd ⟨A', hAG⟩ hAz).trans hdA
  have hB'zero : B = 0 → B' = 0 := by
    intro hz
    exact (mul_eq_zero.mp (hBG.symm.trans hz)).resolve_left hG
  have hdB' : B'.natDegree ≤ d := by
    by_cases hBz : B = 0
    · simp [hB'zero hBz]
    · exact (Polynomial.natDegree_le_of_dvd hBdvd hBz).trans hdB
  have hbad : Bad.card ≤ d := (card_le_degree_of_zeros (hx.mono hbsub) hG
    (fun a ha => (Finset.mem_filter.mp ha).2)).trans hdG
  have hgoodRelation (a : I) (ha : a ∈ Good) :
      A'.eval (x a) * y a + B'.eval (x a) = 0 := by
    have h := hv a (hgsub ha)
    rw [hAG, hBG, Polynomial.eval_mul, Polynomial.eval_mul, mul_assoc, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left ((Finset.mem_filter.mp ha).2)
  have hgood : (Good.card : ℝ) ≤ (K + ((d : ℝ) + 1)) * Q^ε := by
    by_cases ha0 : A'.natDegree = 0
    · have haC := Polynomial.eq_C_of_natDegree_eq_zero ha0
      have hprimitive (hpc : (p : ℤ) ∣ A'.coeff 0) :
          ∃ j, ¬ (p : ℤ) ∣ B'.coeff j :=
        some_coeff_not_dvd_of_relPrime_constant p hp _ B' (haC ▸ hrelPrime) hpc
      have hconstant := card_le_of_integer_constant_denominator Good x y (A'.coeff 0) B'
        root L U d (hx.mono hgsub) (fun a ha b hb => hw a (hgsub ha) b (hgsub hb))
        hdB' hdL hdU hL hr hu hprimitive
        (fun a ha => by
          have hh := hgoodRelation a ha
          nth_rw 1 [haC] at hh
          simpa only [Polynomial.eval_C] using hh)
        (fun a ha => hm a (hgsub ha))
      have hconstant' : (Good.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hconstant
      exact (hconstant'.trans (le_add_of_nonneg_left hK)).trans
        (le_mul_of_one_le_right (by positivity) hQε)
    · have ha' : 0 < A'.natDegree := Nat.pos_of_ne_zero ha0
      have hcoprime := isCoprime_rat_of_isRelPrime_int hA' hrelPrime
      let D := A'.resultant B'
      obtain ⟨hD, hsize⟩ := card_le_signed_divisors_of_resultant Good x y A' B' ha'
        hcoprime (hx.mono hgsub) hgoodRelation
      change D ≠ 0 at hD
      change Good.card ≤ A'.natDegree * D.divisors.card at hsize
      have hDsize : (D.natAbs : ℝ) ≤ M * Q ^ s := by
        have hH : 1 ≤ E * Q ^ r := one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hQ)
        have hcA' : ∀ i, |(A'.coeff i : ℝ)| ≤ E * Q ^ r := fun i =>
          (integer_factor_coeff_bound hAz hAdvd hdA hcA i).trans_eq (by simp [E, mul_assoc])
        have hcB' : ∀ i, |(B'.coeff i : ℝ)| ≤ E * Q ^ r := by
          by_cases hb0 : B = 0
          · intro i
            simpa [hB'zero hb0] using zero_le_one.trans hH
          · exact fun i => (integer_factor_coeff_bound hb0 hBdvd hdB hcB i).trans_eq
              (by simp [E, mul_assoc])
        calc
          (D.natAbs : ℝ) = |(D : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ ≤ ((2 * d).factorial : ℝ) * (E * Q ^ r) ^ (2 * d) :=
            abs_resultant_le_of_coeff_bounds A' B' d hH hdA' hdB' hcA' hcB'
          _ = M * Q ^ s := by simp [M, s, mul_pow, pow_mul, mul_assoc]
      have hDpow : ((D.natAbs : ℝ)) ^ δ ≤ M ^ δ * Q ^ ε := by
        calc
          _ ≤ (M * Q ^ s) ^ δ := Real.rpow_le_rpow (by positivity) hDsize hδ.le
          _ = M ^ δ * Q ^ ((s : ℝ) * δ) := by
            rw [Real.mul_rpow hM.le (by positivity),
              Real.rpow_mul (zero_le_one.trans hQ), Real.rpow_natCast]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hQ hδε) (by positivity)
      rw [card_signed_divisors] at hsize
      have hsize' : (Good.card : ℝ) ≤ (A'.natDegree : ℝ) * (2 * (D.natAbs.divisors.card : ℝ)) := by
        exact_mod_cast hsize
      calc
        (Good.card : ℝ) ≤ (d : ℝ) * (2 * (D.natAbs.divisors.card : ℝ)) :=
          hsize'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdA') (by positivity))
        _ ≤ (d : ℝ) * (2 * (Cδ * (↑D.natAbs : ℝ) ^ δ)) := by
          gcongr
          exact hdiv _ (by simpa using hD)
        _ ≤ (d : ℝ) * (2 * (Cδ * (M ^ δ * Q ^ ε))) := by gcongr
        _ = K * Q ^ ε := by dsimp [K]; ring
        _ ≤ (K + ((d : ℝ) + 1)) * Q ^ ε :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  calc
    (S.card : ℝ) = (Good.card : ℝ) + Bad.card := by exact_mod_cast hcount.symm
    _ ≤ (K + ((d : ℝ) + 1)) * Q^ε + d := add_le_add hgood (by exact_mod_cast hbad)
    _ ≤ (K + ((d : ℝ) + 1)) * Q^ε + d * Q^ε :=
      (add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg d) hQε))
    _ = (K + ((d : ℝ) + 1) + d) * Q^ε := by ring

end KcShortRectangle
