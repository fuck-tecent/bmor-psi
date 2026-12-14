import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Primes

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Zeta
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Factorization of the Dedekind zeta function of `K7 = ℚ(ζ_7)^+` as
`ζ_{K7}(s) = ζ(s) · ∏_{χ ≠ 1, χ(-1) = 1} L(s, χ)` over the two nontrivial even
Dirichlet characters modulo 7, plus analytic properties near `s = 1`. -/

open NumberField Ideal Finset Filter Topology
open scoped Classical

noncomputable section

namespace Shanks7

/-- The two nontrivial even Dirichlet characters modulo `7`. -/
def evenNonTriv7 : Finset (DirichletCharacter ℂ 7) :=
  (Finset.univ : Finset (DirichletCharacter ℂ 7)).filter (fun χ => χ ≠ 1 ∧ χ (-1) = 1)

lemma notMem_one_evenNonTriv7 : (1 : DirichletCharacter ℂ 7) ∉ evenNonTriv7 := by
  simp [evenNonTriv7]

lemma ne_one_of_mem_evenNonTriv7 {χ : DirichletCharacter ℂ 7} (hχ : χ ∈ evenNonTriv7) :
    χ ≠ 1 :=
  (Finset.mem_filter.mp hχ).2.1

private lemma isPrimePow_of_vm_ne_zero {I : Ideal (𝓞 K7)} (hv : CMGold.vm I ≠ 0) :
    IsPrimePow I := by
  by_contra h
  exact hv (by rw [CMGold.vm, dite_eq_right h])

private lemma isPrimePow_absNorm_of_vm_ne_zero {I : Ideal (𝓞 K7)} (hv : CMGold.vm I ≠ 0) :
    IsPrimePow (absNorm I) := by
  obtain ⟨P, k, hP, hk, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨q, n, hn, _, hq, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [map_pow, he]
  exact (hq.isPrimePow.pow hn.ne').pow hk.ne'

private lemma idealLayer_vm_data {I : Ideal (𝓞 K7)} {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hI : I ∈ CMGold.idealLayer K7 (q ^ k)) (hv : CMGold.vm I ≠ 0) :
    ∃ P ∈ CMGold.idealOver K7 q, ∃ j : ℕ, P ^ j = I ∧ shanksInertia q * j = k := by
  obtain ⟨P, j, hP, hj, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have hn := (CMGold.mem_idealLayer.mp hI).2
  have hm := CMGold.mem_idealOver_of_prime_pow hq hP hk (dvd_pow_self P hj.ne') hn
  refine ⟨P, hm, j, rfl, Nat.pow_right_injective hq.two_le ?_⟩
  rw [map_pow, absNorm_of_mem_idealOver hq hm, ← pow_mul] at hn
  exact hn

private lemma vm_sum_prime_power_dvd {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hd : shanksInertia q ∣ k) :
    (∑ I ∈ CMGold.idealLayer K7 (q ^ k), CMGold.vm I) =
      ((CMGold.idealOver K7 q).card * shanksInertia q : ℕ) * Real.log (q : ℝ) := by
  obtain ⟨j, hj⟩ := hd
  have hjp : 0 < j := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hj
    exact hk.ne' hj)
  have hsum : (∑ P ∈ CMGold.idealOver K7 q, Real.log (absNorm P : ℝ)) =
      ∑ I ∈ CMGold.idealLayer K7 (q ^ k), CMGold.vm I := by
    refine Finset.sum_of_injOn (fun P => P ^ j) ?_ ?_ ?_ ?_
    · intro P hP Q hQ he
      change P ^ j = Q ^ j at he
      have hpP := CMGold.prime_of_mem_idealOver hq hP
      have hpQ := CMGold.prime_of_mem_idealOver hq hQ
      have hd' : P ∣ Q := hpP.dvd_of_dvd_pow (he ▸ dvd_pow_self P hjp.ne')
      have ha := (hpP.dvd_prime_iff_associated hpQ).mp hd'
      exact dvd_antisymm ha.dvd ha.symm.dvd
    · intro P hP
      refine CMGold.mem_idealLayer.mpr
        ⟨pow_ne_zero _ (CMGold.prime_of_mem_idealOver hq hP).ne_zero, ?_⟩
      rw [map_pow, absNorm_of_mem_idealOver hq hP, ← pow_mul, ← hj]
    · intro I hI hne
      by_contra hv
      obtain ⟨P, hP, r, hr, he⟩ := idealLayer_vm_data hq hk hI hv
      have hrj := Nat.eq_of_mul_eq_mul_left (shanksInertia_pos q) (he.trans hj)
      exact hne ⟨P, hP, hrj ▸ hr⟩
    · intro P hP
      exact (CMGold.vm_prime_pow (CMGold.prime_of_mem_idealOver hq hP) hjp).symm
  rw [← hsum]
  have hterm : ∀ P ∈ CMGold.idealOver K7 q,
      Real.log (absNorm P : ℝ) = (shanksInertia q : ℝ) * Real.log (q : ℝ) := by
    intro P hP
    rw [absNorm_of_mem_idealOver hq hP, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private lemma vm_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    (∑ I ∈ CMGold.idealLayer K7 (q ^ k), CMGold.vm I) =
      ((if shanksInertia q ∣ k then (if q = 7 then 1 else 3) else 0 : ℕ) : ℝ) *
        Real.log (q : ℝ) := by
  by_cases hd : shanksInertia q ∣ k
  · rw [ite_eq_left hd, vm_sum_prime_power_dvd hq hk hd, card_idealOver_mul_inertia hq]
  · rw [ite_eq_right hd, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun I hI => ?_
    by_contra hv
    obtain ⟨_, _, j, _, he⟩ := idealLayer_vm_data hq hk hI hv
    exact hd ⟨j, he.symm⟩

private lemma even_char_sum_eq (x : ZMod 7) (hx : IsUnit x) :
    1 + ∑ χ ∈ evenNonTriv7, χ x = if x = 1 ∨ x = 6 then (3 : ℂ) else 0 := by
  have heven_all :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 7)).filter (fun χ => χ (-1) = 1), χ x) =
        1 + ∑ χ ∈ evenNonTriv7, χ x := by
    have h1mem : (1 : DirichletCharacter ℂ 7) ∈
        (Finset.univ : Finset (DirichletCharacter ℂ 7)).filter (fun χ => χ (-1) = 1) := by
      simp [MulChar.one_apply (show IsUnit (-1 : ZMod 7) by decide)]
    rw [← Finset.add_sum_erase _ _ h1mem, MulChar.one_apply hx]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext χ
    simp [evenNonTriv7]
  rw [← heven_all]
  have h2 : (2 : ℂ) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 7)).filter
      (fun χ => χ (-1) = 1), χ x =
      (∑ χ : DirichletCharacter ℂ 7, χ x) + ∑ χ : DirichletCharacter ℂ 7, χ (-x) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hneg : χ (-x) = χ (-1) * χ x := by
      rw [← map_mul, neg_one_mul]
    have hsq : χ (-1) ^ 2 = 1 := by
      rw [← map_pow, neg_one_sq, map_one]
    have hpm : χ (-1) = 1 ∨ χ (-1) = -1 := sq_eq_one_iff.mp hsq
    rw [hneg]
    rcases hpm with h1 | hm1
    · rw [ite_eq_left h1, h1]; ring
    · rw [ite_eq_right (by rw [hm1]; norm_num), hm1]; ring
  have htot : (Nat.totient 7 : ℂ) = 6 := by
    rw [show Nat.totient 7 = 6 by decide]; norm_num
  have hs1 : ∑ χ : DirichletCharacter ℂ 7, χ x = if x = 1 then (6 : ℂ) else 0 := by
    rw [DirichletCharacter.sum_characters_eq, htot]
  have hs2 : ∑ χ : DirichletCharacter ℂ 7, χ (-x) = if x = 6 then (6 : ℂ) else 0 := by
    rw [DirichletCharacter.sum_characters_eq, htot]
    have heq : (-x = 1) ↔ (x = 6) := by
      rw [neg_eq_iff_eq_neg, show (-1 : ZMod 7) = 6 by decide]
    simp only [heq]
  rw [hs1, hs2] at h2
  have h16' : (1 : ZMod 7) ≠ 6 := by decide
  have h61' : (6 : ZMod 7) ≠ 1 := by decide
  by_cases h1 : x = 1
  · subst h1
    simp only [h16', ite_true, ite_false, add_zero, true_or] at h2 ⊢
    linear_combination h2 / 2
  · by_cases h6 : x = 6
    · subst h6
      simp only [h61', ite_true, ite_false, zero_add, or_true] at h2 ⊢
      linear_combination h2 / 2
    · simp only [h1, h6, ite_false, add_zero, or_self] at h2 ⊢
      linear_combination h2 / 2

private lemma character_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    1 + ∑ χ ∈ evenNonTriv7, χ ((q ^ k : ℕ) : ZMod 7) =
      ((if shanksInertia q ∣ k then (if q = 7 then 1 else 3) else 0 : ℕ) : ℂ) := by
  by_cases hq7 : q = 7
  · subst q
    have hz : ((7 ^ k : ℕ) : ZMod 7) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 7 hk.ne')
    have : Nontrivial (ZMod 7) := ⟨⟨0, 1, by decide⟩⟩
    have hsum0 : ∑ χ ∈ evenNonTriv7, χ (0 : ZMod 7) = 0 :=
      Finset.sum_eq_zero fun χ _ => MulChar.map_nonunit χ not_isUnit_zero
    simp only [hz, hsum0, add_zero, shanksInertia, ite_true, true_or, one_dvd, Nat.cast_one]
  · have hu : IsUnit ((q ^ k : ℕ) : ZMod 7) := by
      rw [Nat.cast_pow]
      exact ((ZMod.isUnit_iff_coprime q 7).mpr (hq.coprime_iff_not_dvd.mpr
        (mt (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hq7))).pow _
    rw [even_char_sum_eq _ hu, ite_eq_right hq7]
    have hq0 : (q : ZMod 7) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff q 7).mp h0
      exact hq7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp hd).symm
    by_cases hs : (q : ZMod 7) = 1 ∨ (q : ZMod 7) = 6
    · rw [shanksInertia, ite_eq_left (Or.inr hs), ite_eq_left (one_dvd k), Nat.cast_ofNat]
      rw [ite_eq_left]
      rw [Nat.cast_pow]
      rcases hs with h1 | h6
      · left; rw [h1, one_pow]
      · rw [h6]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          rw [← two_mul, pow_mul]
          have : (6 : ZMod 7) ^ 2 = 1 := by decide
          rw [this, one_pow]
        · right
          rw [pow_succ, pow_mul]
          have : (6 : ZMod 7) ^ 2 = 1 := by decide
          rw [this, one_pow, one_mul]
    · push Not at hs
      have hiner : shanksInertia q = 3 := by
        unfold shanksInertia
        exact ite_eq_right (by tauto)
      rw [hiner]
      have hpow_iff : ((q ^ k : ℕ) : ZMod 7) = 1 ∨ ((q ^ k : ℕ) : ZMod 7) = 6 ↔ 3 ∣ k := by
        rw [Nat.cast_pow]
        have h3 : (q : ZMod 7) ^ 3 = 1 ∨ (q : ZMod 7) ^ 3 = 6 := by
          generalize (q : ZMod 7) = a at hq0 hs ⊢
          fin_cases a
          · exact (hq0 rfl).elim
          · exact (hs.1 rfl).elim
          · left; decide
          · right; decide
          · left; decide
          · right; decide
          · exact (hs.2 rfl).elim
        have h1_not : (q : ZMod 7) ^ 1 ≠ 1 ∧ (q : ZMod 7) ^ 1 ≠ 6 := by
          rw [pow_one]; exact hs
        have h2_not : (q : ZMod 7) ^ 2 ≠ 1 ∧ (q : ZMod 7) ^ 2 ≠ 6 := by
          generalize (q : ZMod 7) = a at hq0 hs ⊢
          fin_cases a
          · exact (hq0 rfl).elim
          · exact (hs.1 rfl).elim
          · exact ⟨by decide, by decide⟩
          · exact ⟨by decide, by decide⟩
          · exact ⟨by decide, by decide⟩
          · exact ⟨by decide, by decide⟩
          · exact (hs.2 rfl).elim
        have h66 : (6 : ZMod 7) * 6 = 1 := by decide
        have h6_mul_not : ∀ x : ZMod 7, x ≠ 1 → x ≠ 6 → ¬ (6 * x = 1 ∨ 6 * x = 6) := by
          intro x hx1 hx6 h
          rcases h with h | h
          · apply hx6
            calc x = 1 * x := (one_mul x).symm
              _ = (6 * 6) * x := by rw [h66]
              _ = 6 * (6 * x) := by ring
              _ = 6 := by rw [h, mul_one]
          · apply hx1
            calc x = 1 * x := (one_mul x).symm
              _ = (6 * 6) * x := by rw [h66]
              _ = 6 * (6 * x) := by ring
              _ = 1 := by rw [h, h66]
        have hrem : (q : ZMod 7) ^ k = ((q : ZMod 7) ^ 3) ^ (k / 3) * (q : ZMod 7) ^ (k % 3) := by
          conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul]
        have h3pow : ((q : ZMod 7) ^ 3) ^ (k / 3) = 1 ∨ ((q : ZMod 7) ^ 3) ^ (k / 3) = 6 := by
          rcases h3 with h | h
          · left; rw [h, one_pow]
          · rw [h]
            rcases Nat.even_or_odd (k / 3) with ⟨m, hm⟩ | ⟨m, hm⟩
            · left; rw [hm, ← two_mul, pow_mul, show (6 : ZMod 7) ^ 2 = 1 by decide, one_pow]
            · right; rw [hm, pow_succ, pow_mul, show (6 : ZMod 7) ^ 2 = 1 by decide, one_pow, one_mul]
        rw [hrem]
        have hmod3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod3 with hm0 | hm1 | hm2
        · have hd3 : 3 ∣ k := Nat.dvd_of_mod_eq_zero hm0
          rw [hm0, pow_zero, mul_one]
          exact ⟨fun _ => hd3, fun _ => h3pow⟩
        · have hnd3 : ¬ 3 ∣ k := by omega
          rw [hm1]
          refine ⟨fun h => False.elim ?_, fun h => (hnd3 h).elim⟩
          rcases h3pow with h31 | h36
          · rw [h31, one_mul] at h
            rcases h with h | h
            · exact h1_not.1 h
            · exact h1_not.2 h
          · rw [h36] at h
            exact h6_mul_not _ h1_not.1 h1_not.2 h
        · have hnd3 : ¬ 3 ∣ k := by omega
          rw [hm2]
          refine ⟨fun h => False.elim ?_, fun h => (hnd3 h).elim⟩
          rcases h3pow with h31 | h36
          · rw [h31, one_mul] at h
            rcases h with h | h
            · exact h2_not.1 h
            · exact h2_not.2 h
          · rw [h36] at h
            exact h6_mul_not _ h2_not.1 h2_not.2 h
      by_cases h3 : 3 ∣ k
      · rw [ite_eq_left h3, ite_eq_left (hpow_iff.mpr h3), Nat.cast_ofNat]
      · rw [ite_eq_right h3, ite_eq_right (mt hpow_iff.mp h3), Nat.cast_zero]

/-- Exact von Mangoldt identity for `K7 = ℚ(ζ_7)^+`. -/
theorem sum_idealLayer_vm_eq_shanks (n : ℕ) :
    (∑ I ∈ CMGold.idealLayer K7 n, (CMGold.vm I : ℂ)) =
      (1 + ∑ χ ∈ evenNonTriv7, χ (n : ZMod 7)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨q, k, hq, hk, rfl⟩ := hn
    have hpq := Nat.prime_iff.mpr hq
    rw [← Complex.ofReal_sum, vm_sum_prime_power hpq hk,
      character_sum_prime_power hpq hk, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hpq, Complex.ofReal_mul, Complex.ofReal_natCast]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hv : CMGold.vm I = 0 := by
      by_contra h
      exact hn ((CMGold.mem_idealLayer.mp hI).2 ▸ isPrimePow_absNorm_of_vm_ne_zero h)
    rw [hv, Complex.ofReal_zero]

/-- The entire factor `L(s, χ) · L(s, χ̄)` of `ζ_{K7}(s)`. -/
def shanksFactor (s : ℂ) : ℂ :=
  ∏ χ ∈ evenNonTriv7, χ.LFunction s

/-- The meromorphic Dedekind zeta function `ζ(s) · L(s, χ) · L(s, χ̄)` of `K7`. -/
def shanksZeta (s : ℂ) : ℂ :=
  riemannZeta s * shanksFactor s

def shanksVmCoeff (n : ℕ) : ℂ :=
  ∑ I ∈ CMGold.idealLayer K7 n, (CMGold.vm I : ℂ)

lemma shanksFactor_differentiable : Differentiable ℂ shanksFactor :=
  Differentiable.fun_finsetProd fun _ hχ =>
    DirichletCharacter.differentiable_LFunction (ne_one_of_mem_evenNonTriv7 hχ)

lemma shanksFactor_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : shanksFactor s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun χ hχ =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl (ne_one_of_mem_evenNonTriv7 hχ)) hs

lemma shanksZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : shanksZeta s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) (shanksFactor_ne_zero_of_one_le_re hs.le)

lemma shanksZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ shanksZeta s :=
  (differentiableAt_riemannZeta hs).mul (shanksFactor_differentiable s)

lemma shanksZeta_meromorphic : Meromorphic shanksZeta := by
  intro s
  by_cases hs : s = 1
  · subst s
    refine MeromorphicAt.fun_mul ?_ (shanksFactor_differentiable.analyticAt 1).meromorphicAt
    refine ⟨2, ?_⟩
    have he : (fun z : ℂ => (z - 1) ^ 2 • riemannZeta z) =
        fun z => (z - 1) * DirichletCharacter.LFunctionTrivChar₁ 1 z := by
      funext z
      by_cases hz : z = 1
      · simp [hz]
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
        smul_eq_mul, sq, mul_assoc]
    rw [he]
    exact ((differentiable_id.sub (differentiable_const (1 : ℂ))).mul
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).analyticAt 1
  · have hd : DifferentiableOn ℂ shanksZeta {z | z ≠ 1} :=
      fun _ hz => (shanksZeta_differentiableAt hz).differentiableWithinAt
    exact (hd.analyticAt (isOpen_ne.mem_nhds hs)).meromorphicAt

private lemma one_factor_bound7 (χ : DirichletCharacter ℂ 7) (hχ : χ ≠ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖χ.LFunction s‖ ≤ C * (‖s‖ + 2) ^ ε := by
  obtain ⟨C, hC, hc⟩ := OAI.LargePrimeGaps.character_line_bounds
    (by positivity : 0 < ε / 2) (by linarith only [hε1])
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C * ((7 : ℝ) + 2) ^ ε, by positivity, fun s hs => ?_⟩
  have h := (hc 7 χ ‖s‖).1 s hs (by rw [abs_norm]; linarith [norm_nonneg s])
  rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal hχ (zero_lt_one.trans_le hs),
    abs_norm, mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0), Real.mul_rpow (by positivity)
    (by positivity), ← mul_assoc] at h
  exact h

private lemma prod_factor_bound7 (T : Finset (DirichletCharacter ℂ 7)) (hT : 1 ∉ T)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re →
      ‖∏ χ ∈ T, χ.LFunction s‖ ≤ C * (‖s‖ + 2) ^ ε := by
  induction T using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1, zero_lt_one, fun s _ => ?_⟩
    rw [prod_empty, norm_one, one_mul]
    exact Real.one_le_rpow (by linarith [norm_nonneg s]) hε.le
  | @insert χ T hmem ih =>
    have hn : χ ≠ 1 := fun h => hT (h ▸ mem_insert_self χ T)
    have ht : 1 ∉ T := fun h => hT (mem_insert_of_mem h)
    have he : 0 < ε / 2 := by positivity
    have he' : ε / 2 ≤ 1 := by linarith only [hε1]
    obtain ⟨C, hC, hc⟩ := one_factor_bound7 χ hn he he'
    obtain ⟨D, hD, hd⟩ := ih ht he he'
    refine ⟨C * D, mul_pos hC hD, fun s hs => ?_⟩
    rw [prod_insert hmem, norm_mul]
    refine (mul_le_mul (hc s hs) (hd s hs) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), add_halves]

lemma shanksFactor_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖shanksFactor s‖ ≤ C * (‖s‖ + 2) ^ ε :=
  prod_factor_bound7 evenNonTriv7 notMem_one_evenNonTriv7 hε hε1

private lemma LFunction_atTop7 (χ : DirichletCharacter ℂ 7) :
    Tendsto (fun x : ℝ => χ.LFunction x) atTop (𝓝 1) := by
  have h := LSeries.tendsto_atTop ((χ.LSeriesSummable_of_one_lt_re
    (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  rw [Nat.cast_one, map_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (DirichletCharacter.LFunction_eq_LSeries χ (s := x) hx).symm

lemma shanksZeta_tendsto_atTop :
    Tendsto (fun x : ℝ => shanksZeta x) atTop (𝓝 1) := by
  have hζ : Tendsto (fun x : ℝ => riemannZeta x) atTop (𝓝 1) := by
    have h := LSeries.tendsto_atTop ((LSeriesSummable_one_iff.mpr
      (by norm_num : 1 < (2 : ℂ).re)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact LSeries_one_eq_riemannZeta (s := x) hx
  have hc : Tendsto (fun x : ℝ => shanksFactor x) atTop (𝓝 1) := by
    simpa only [shanksFactor, Finset.prod_const_one] using tendsto_finsetProd
      (f := fun χ : DirichletCharacter ℂ 7 => fun x : ℝ => χ.LFunction x)
      (a := fun _ => 1) evenNonTriv7 (fun χ _ => LFunction_atTop7 χ)
  simpa only [shanksZeta, one_mul] using hζ.mul hc

private lemma logDeriv_shanksFactor {s : ℂ} (hs : 1 < s.re) :
    logDeriv shanksFactor s =
      ∑ χ ∈ evenNonTriv7, logDeriv χ.LFunction s := by
  refine logDeriv_fun_prod ?_ ?_
  · exact fun χ hχ => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (.inl (ne_one_of_mem_evenNonTriv7 hχ)) hs.le
  · exact fun _ hχ => DirichletCharacter.differentiable_LFunction (ne_one_of_mem_evenNonTriv7 hχ) s

private lemma LSeries_twisted_vm7 (χ : DirichletCharacter ℂ 7) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod 7) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv χ.LFunction s := by
  rw [logDeriv_apply, ← neg_div, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

private lemma shanksVmCoeff_eq :
    shanksVmCoeff = (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) +
      ∑ χ ∈ evenNonTriv7,
        fun n : ℕ => χ (n : ZMod 7) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  funext n
  rw [shanksVmCoeff, sum_idealLayer_vm_eq_shanks n, Pi.add_apply, Finset.sum_apply, add_mul,
    one_mul, Finset.sum_mul]

lemma LSeriesSummable_shanksVmCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable shanksVmCoeff s := by
  rw [shanksVmCoeff_eq]
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).add
    (LSeriesSummable.sum fun χ _ => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)

lemma LSeries_shanksVmCoeff_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries shanksVmCoeff s = -logDeriv shanksZeta s := by
  have hs' : s ≠ 1 := by intro h; simp [h] at hs
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hχ : ∀ χ ∈ evenNonTriv7,
      LSeriesSummable (fun n : ℕ => χ (n : ZMod 7) * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    fun χ _ => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have h1 : LSeries shanksVmCoeff s =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s +
        ∑ χ ∈ evenNonTriv7,
          LSeries (fun n : ℕ => χ (n : ZMod 7) * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [shanksVmCoeff_eq, LSeries_add hΛ (LSeriesSummable.sum hχ), LSeries_sum hχ]
  have h2 : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv riemannZeta s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply, neg_div]
  have h3 : (∑ χ ∈ evenNonTriv7,
        LSeries (fun n : ℕ => χ (n : ZMod 7) * (ArithmeticFunction.vonMangoldt n : ℂ)) s) =
      -logDeriv shanksFactor s := by
    rw [logDeriv_shanksFactor hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun χ _ => LSeries_twisted_vm7 χ hs
  have hmul : logDeriv shanksZeta s =
      logDeriv riemannZeta s + logDeriv shanksFactor s := by
    unfold shanksZeta
    exact logDeriv_fun_mul s (riemannZeta_ne_zero_of_one_lt_re hs)
      (shanksFactor_ne_zero_of_one_le_re hs.le) (differentiableAt_riemannZeta hs')
      (shanksFactor_differentiable s)
  rw [h1, h2, h3, hmul, neg_add]

private lemma qRepCount_abscissa7 {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (fun n => (CMGold.qRepCount K7 n : ℂ)) < (s.re : EReal) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := fun n => (CMGold.qRepCount K7 n : ℂ)) (x := 1) fun _ hx =>
      CMGold.LSeriesSummable_qRepCount K7 hx
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

lemma shanksVmCoeff_conv_qRepCount :
    LSeries.convolution shanksVmCoeff (fun n => (CMGold.qRepCount K7 n : ℂ)) =
      LSeries.logMul (fun n => (CMGold.qRepCount K7 n : ℂ)) := by
  funext n
  have h := CMGold.idealLayer_conv (K := K7) (fun D : Ideal (𝓞 K7) => (CMGold.vm D : ℂ)) (fun _ => 1) n
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold shanksVmCoeff CMGold.qRepCount LSeries.logMul
  rw [h]
  have he : ∀ I ∈ CMGold.idealLayer K7 n,
      (∑ D ∈ CMGold.idealDivisors I, (CMGold.vm D : ℂ)) = Complex.log (n : ℂ) := by
    intro I hI
    obtain ⟨hne, hn⟩ := CMGold.mem_idealLayer.mp hI
    rw [← Complex.ofReal_sum, CMGold.sum_idealDivisors_vm hne, hn,
      Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma LSeries_qRepCount_atTop7 :
    Tendsto (fun x : ℝ => LSeries (fun n => (CMGold.qRepCount K7 n : ℂ)) x) atTop (𝓝 1) := by
  have h := LSeries.tendsto_atTop ((qRepCount_abscissa7
    (s := 2) (by norm_num)).trans (EReal.coe_lt_top _))
  rwa [CMGold.qRepCount_one, Nat.cast_one] at h

private lemma LSeries_qRepCount_im7 {x : ℝ} (hx : 1 < x) :
    (LSeries (fun n => (CMGold.qRepCount K7 n : ℂ)) (x : ℂ)).im = 0 := by
  rw [LSeries, Complex.im_tsum (CMGold.LSeriesSummable_qRepCount K7 (s := x) hx)]
  refine (tsum_congr (g := fun _ : ℕ => (0 : ℝ)) (fun n => ?_)).trans (by simp)
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_im]

private lemma LSeries_qRepCount_deriv7 {s : ℂ} (hs : 1 < s.re) :
    deriv (LSeries (fun n => (CMGold.qRepCount K7 n : ℂ))) s =
      logDeriv shanksZeta s * LSeries (fun n => (CMGold.qRepCount K7 n : ℂ)) s := by
  rw [LSeries_deriv (qRepCount_abscissa7 hs), ← shanksVmCoeff_conv_qRepCount,
    LSeries_convolution' (LSeriesSummable_shanksVmCoeff hs) (CMGold.LSeriesSummable_qRepCount K7 hs),
    LSeries_shanksVmCoeff_eq_neg_logDeriv hs, neg_mul, neg_neg]

/-- `LSeries (qRepCount K7) s = shanksZeta s` for `Re s > 1`. -/
theorem LSeries_qRepCount_eq_shanksZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (CMGold.qRepCount K7 n : ℂ)) s = shanksZeta s := by
  let G := LSeries (fun n => (CMGold.qRepCount K7 n : ℂ))
  let U := {z : ℂ | 1 < z.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 1).isPreconnected
  have hG : ∀ z ∈ U, DifferentiableAt ℂ G z :=
    fun _ hz => (LSeries_hasDerivAt (qRepCount_abscissa7 hz)).differentiableAt
  have hF : ∀ z ∈ U, DifferentiableAt ℂ shanksZeta z := by
    intro z hz
    apply shanksZeta_differentiableAt
    intro he
    exact (show (1 : ℝ) < (1 : ℂ).re from he ▸ hz).false
  have hne : ∀ z ∈ U, shanksZeta z ≠ 0 := fun _ hz => shanksZeta_ne_zero_of_one_lt_re hz
  have hD : DifferentiableOn ℂ (G / shanksZeta) U :=
    fun z hz => ((hG z hz).div (hF z hz) (hne z hz)).differentiableWithinAt
  have hzero : Set.EqOn (deriv (G / shanksZeta)) 0 U := by
    intro z hz
    rw [deriv_div (hG z hz) (hF z hz) (hne z hz), Pi.zero_apply]
    unfold G
    rw [LSeries_qRepCount_deriv7 hz, logDeriv_apply, mul_right_comm,
      div_mul_cancel₀ _ (hne z hz), mul_comm, sub_self, zero_div]
  obtain ⟨c, hc⟩ := hopen.exists_is_const_of_deriv_eq_zero hconn hD hzero
  have hlim : Tendsto (fun x : ℝ => (G / shanksZeta) x) atTop (𝓝 1) := by
    have ht := LSeries_qRepCount_atTop7.div shanksZeta_tendsto_atTop one_ne_zero
    rw [div_one] at ht
    exact ht
  have hc1 : c = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (hc x hx).symm
  exact (div_eq_one_iff_eq (hne s hs)).mp ((hc s hs).trans hc1)

theorem dedekindZeta_eq_shanksZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K7 s = shanksZeta s := by
  rw [← CMGold.LSeries_qRepCount_eq_dedekindZeta, LSeries_qRepCount_eq_shanksZeta hs]

theorem shanksFactor_one_eq_residue :
    shanksFactor 1 = (dedekindZeta_residue K7 : ℂ) := by
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (1 : ℝ)) (s := Set.Ioi 1)).tendsto
  have hlim' : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => (show 1 < x from hx).ne' (by exact_mod_cast (show (x : ℂ) = 1 from he))
  have h := (riemannZeta_residue_one.comp hlim').mul
    ((shanksFactor_differentiable 1).continuousAt.tendsto.comp hlim)
  rw [one_mul] at h
  refine tendsto_nhds_unique_of_eventuallyEq h (tendsto_sub_one_mul_dedekindZeta_nhdsGT K7) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change ((x : ℂ) - 1) * riemannZeta x * shanksFactor x = ((x : ℂ) - 1) * dedekindZeta K7 x
  rw [dedekindZeta_eq_shanksZeta (s := x) hx, shanksZeta, mul_assoc]

private lemma entire_real_of_real_right {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hr : ∀ x : ℝ, 1 < x → (f x).im = 0) (x : ℝ) : (f x).im = 0 := by
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => (f t).im) Set.univ := by
    intro t _
    have h : AnalyticAt ℝ f (Complex.ofRealCLM t) :=
      (hf.analyticAt _).restrictScalars
    exact (Complex.imCLM.analyticAt _).fun_comp (h.fun_comp (Complex.ofRealCLM.analyticAt t))
  have he : (fun t : ℝ => (f t).im) =ᶠ[𝓝 (2 : ℝ)] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
    exact hr t ht
  exact congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) x

private lemma riemannZeta_im_real {x : ℝ} (hx : x ≠ 1) : (riemannZeta (x : ℂ)).im = 0 := by
  have he : ∀ t : ℝ, t ≠ 1 →
      (DirichletCharacter.LFunctionTrivChar₁ 1 (t : ℂ)).im =
        (t - 1) * (riemannZeta (t : ℂ)).im := by
    intro t ht
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne (by exact_mod_cast ht),
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    simp [Complex.mul_im]
  have hr : ∀ t : ℝ, 1 < t → (DirichletCharacter.LFunctionTrivChar₁ 1 (t : ℂ)).im = 0 := by
    intro t ht
    rw [he t ht.ne', riemannZeta_im_eq_zero_of_one_lt ht, mul_zero]
  have h := entire_real_of_real_right (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) hr x
  rw [he x hx] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hx)

lemma shanksFactor_one_pos : 0 < (shanksFactor 1).re ∧ (shanksFactor 1).im = 0 := by
  rw [shanksFactor_one_eq_residue]
  exact ⟨dedekindZeta_residue_pos K7, Complex.ofReal_im _⟩

lemma shanksFactor_im (x : ℝ) : (shanksFactor x).im = 0 := by
  refine entire_real_of_real_right shanksFactor_differentiable ?_ x
  intro t ht
  have h : (shanksZeta t).im = 0 := by
    rw [← LSeries_qRepCount_eq_shanksZeta (s := t) ht]
    exact LSeries_qRepCount_im7 ht
  have hn : riemannZeta (t : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (s := t) ht
  have he : shanksFactor t = shanksZeta t / riemannZeta t :=
    (eq_div_iff hn).mpr (mul_comm _ _)
  rw [he, Complex.div_im, h, riemannZeta_im_eq_zero_of_one_lt ht, zero_mul, mul_zero,
    zero_div, sub_zero]

theorem shanksZeta_residue_one :
    Tendsto (fun s => (s - 1) * shanksZeta s) (𝓝[≠] 1) (𝓝 (shanksFactor 1)) := by
  have h := riemannZeta_residue_one.mul
    ((shanksFactor_differentiable 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ)))
  simpa only [shanksZeta, mul_assoc, one_mul] using h

theorem shanksZeta_re_neg_near_one :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (shanksZeta (β : ℂ)).im = 0 ∧ (shanksZeta (β : ℂ)).re < 0 := by
  have hc : Continuous (fun x : ℝ => (shanksFactor (x : ℂ)).re) :=
    Complex.continuous_re.comp (shanksFactor_differentiable.continuous.comp Complex.continuous_ofReal)
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < (shanksFactor (x : ℂ)).re :=
    hc.continuousAt.tendsto.eventually (lt_mem_nhds (by simpa using shanksFactor_one_pos.1))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let β₀ := max (99 / 100 : ℝ) (1 - δ / 2)
  refine ⟨β₀, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ]), fun β hβ0 hβ1 => ?_⟩
  have hβ99 : 99 / 100 ≤ β := le_trans (le_max_left _ _) hβ0
  have hdist : dist β 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hβ1])]
    linarith only [le_trans (le_max_right _ _) hβ0, hδ]
  rw [shanksZeta, Complex.mul_im, Complex.mul_re, riemannZeta_im_real hβ1.ne, shanksFactor_im β,
    mul_zero, zero_mul, zero_mul, zero_add, sub_zero]
  exact ⟨rfl, mul_neg_of_neg_of_pos (OAI.LargePrimeGaps.zeta_re_neg_near_one hβ99 hβ1)
    (hball hdist)⟩

end Shanks7
end
