import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloCounts
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloPrimes

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloCoeffs (Apache-2.0). -/

/-! Arithmetic coefficients of the logarithmic derivative.
At a prime q different from p the residue degree is the order of q modulo p.
Thus the powers contributing at norm q^k are counted by character orthogonality.
The prime p is totally ramified and contributes once at each positive power. -/

open NumberField Ideal Finset
open scoped Classical
noncomputable section
namespace CMGold

section
variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

private lemma isPrimePow_of_vm_ne_zero (hv : vm I ≠ 0) : IsPrimePow I := by
  by_contra h
  exact hv (by rw [vm, dite_eq_right h])

private lemma isPrimePow_absNorm_of_vm_ne_zero (hv : vm I ≠ 0) :
    IsPrimePow (absNorm I) := by
  obtain ⟨P, k, hP, hk, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨q, n, hn, _, hq, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [map_pow, he]
  exact (hq.isPrimePow.pow hn.ne').pow hk.ne'

variable (p : ℕ) [hp : Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]

private lemma idealLayer_vm_data {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hI : I ∈ idealLayer K (q ^ k)) (hv : vm I ≠ 0) :
    ∃ P ∈ idealOver K q, ∃ j : ℕ, P ^ j = I ∧ cycloInertia p q * j = k := by
  obtain ⟨P, j, hP, hj, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have hn := (mem_idealLayer.mp hI).2
  have hm := mem_idealOver_of_prime_pow hq hP hk (dvd_pow_self P hj.ne') hn
  refine ⟨P, hm, j, rfl, Nat.pow_right_injective hq.two_le ?_⟩
  rw [map_pow, absNorm_of_mem_idealOver p hq hm, ← pow_mul] at hn
  exact hn

end

variable (K : Type) [Field K] [NumberField K]

section
variable (p : ℕ) [hp : Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]

private lemma vm_sum_prime_power_dvd {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hd : cycloInertia p q ∣ k) :
    (∑ I ∈ idealLayer K (q ^ k), vm I) =
      ((idealOver K q).card * cycloInertia p q : ℕ) * Real.log (q : ℝ) := by
  obtain ⟨j, hj⟩ := hd
  have hjp : 0 < j := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hj
    exact hk.ne' hj)
  have hsum : (∑ P ∈ idealOver K q, Real.log (absNorm P : ℝ)) =
      ∑ I ∈ idealLayer K (q ^ k), vm I := by
    refine Finset.sum_of_injOn (fun P => P ^ j) ?_ ?_ ?_ ?_
    · intro P hP Q hQ he
      change P ^ j = Q ^ j at he
      have hpP := prime_of_mem_idealOver hq hP
      have hpQ := prime_of_mem_idealOver hq hQ
      have hd : P ∣ Q := hpP.dvd_of_dvd_pow (he ▸ dvd_pow_self P hjp.ne')
      have ha := (hpP.dvd_prime_iff_associated hpQ).mp hd
      exact dvd_antisymm ha.dvd ha.symm.dvd
    · intro P hP
      refine mem_idealLayer.mpr
        ⟨pow_ne_zero _ (prime_of_mem_idealOver hq hP).ne_zero, ?_⟩
      rw [map_pow, absNorm_of_mem_idealOver p hq hP, ← pow_mul, ← hj]
    · intro I hI hne
      by_contra hv
      obtain ⟨P, hP, r, hr, he⟩ := idealLayer_vm_data p hq hk hI hv
      have hrj := Nat.eq_of_mul_eq_mul_left (cycloInertia_pos_of_mem p hq hP) (he.trans hj)
      exact hne ⟨P, hP, hrj ▸ hr⟩
    · intro P hP
      exact (vm_prime_pow (prime_of_mem_idealOver hq hP) hjp).symm
  rw [← hsum]
  have hterm : ∀ P ∈ idealOver K q,
      Real.log (absNorm P : ℝ) = (cycloInertia p q : ℝ) * Real.log (q : ℝ) := by
    intro P hP
    rw [absNorm_of_mem_idealOver p hq hP, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private lemma vm_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    (∑ I ∈ idealLayer K (q ^ k), vm I) =
      ((if cycloInertia p q ∣ k then (if q = 2 then 1 else p.totient) else 0 : ℕ) : ℝ) *
        Real.log (q : ℝ) := by
  by_cases hd : cycloInertia p q ∣ k
  · rw [ite_eq_left hd, vm_sum_prime_power_dvd K p hq hk hd, card_idealOver_mul_inertia K p hq]
  · rw [ite_eq_right hd, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun I hI => ?_
    by_contra hv
    obtain ⟨_, _, j, _, he⟩ := idealLayer_vm_data p hq hk hI hv
    exact hd ⟨j, he.symm⟩

omit [IsCyclotomicExtension {p} ℚ K] in
private lemma character_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ ((q ^ k : ℕ) : ZMod p) =
      ((if cycloInertia p q ∣ k then (if q = 2 then 1 else p.totient) else 0 : ℕ) : ℂ) := by
  by_cases hqp : q = 2
  · subst q
    have hn : ¬ IsUnit ((2 ^ k : ℕ) : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime, hp.out]
      exact fun h => Nat.prime_two.not_dvd_one (h.gcd_eq_one ▸
        Nat.dvd_gcd (dvd_pow_self 2 hk.ne') (by decide : 2 ∣ 8) : 2 ∣ 1)
    have hz (χ : DirichletCharacter ℂ p) : χ ((2 ^ k : ℕ) : ZMod p) = 0 :=
      χ.map_nonunit hn
    simp only [hz, Finset.sum_const_zero, add_zero]
    simp [cycloInertia]
  · have hu : IsUnit ((q ^ k : ℕ) : ZMod p) := by
      rw [Nat.cast_pow]
      exact ((ZMod.isUnit_iff_coprime q p).mpr (hq.coprime_iff_not_dvd.mpr
        (by rw [hp.out]; exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (show q ∣ 2^3 from h)))))).pow _
    have hs := Finset.add_sum_erase (univ : Finset (DirichletCharacter ℂ p))
      (fun χ => χ ((q ^ k : ℕ) : ZMod p)) (mem_univ 1)
    rw [MulChar.one_apply hu, DirichletCharacter.sum_characters_eq] at hs
    rw [hs, Nat.cast_pow, cycloInertia, ite_eq_right hqp, ite_eq_right hqp]
    simp only [orderOf_dvd_iff_pow_eq_one, Nat.cast_ite, Nat.cast_zero]

theorem sum_idealLayer_vm_eq (n : ℕ) :
    (∑ I ∈ idealLayer K n, (vm I : ℂ)) =
      (1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ (n : ZMod p)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨q, k, hq, hk, rfl⟩ := hn
    have hpq := Nat.prime_iff.mpr hq
    rw [← Complex.ofReal_sum, vm_sum_prime_power K p hpq hk,
      character_sum_prime_power p hpq hk, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hpq, Complex.ofReal_mul, Complex.ofReal_natCast]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hv : vm I = 0 := by
      by_contra h
      exact hn ((mem_idealLayer.mp hI).2 ▸ isPrimePow_absNorm_of_vm_ne_zero h)
    rw [hv, Complex.ofReal_zero]

end

/-- Every ideal of norm n divides the principal ideal generated by n. -/
lemma sum_idealLayer_vm_le (n : ℕ) :
    (∑ I ∈ idealLayer K n, vm I) ≤ (deg K : ℝ) * Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [idealLayer_zero]
  have hI : spanI (n : 𝓞 K) ≠ 0 := mt spanI_eq_zero.mp (Nat.cast_ne_zero.mpr hn)
  have hsub : idealLayer K n ⊆ idealDivisors (spanI (n : 𝓞 K)) := by
    intro D hD
    rw [mem_idealDivisors hI, Ideal.dvd_iff_le, ← (mem_idealLayer.mp hD).2]
    exact Ideal.span_singleton_absNorm_le D
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => vm_nonneg I)).trans ?_
  rw [sum_idealDivisors_vm hI, absNorm_spanI, nrm_natCast, Nat.cast_pow, Real.log_pow]

end CMGold
end
