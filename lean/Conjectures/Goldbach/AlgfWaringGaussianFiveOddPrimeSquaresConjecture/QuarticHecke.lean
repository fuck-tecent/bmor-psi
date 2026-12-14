import Mathlib
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPrimes
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloCounts
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAnalytic

section

/- Arithmetic of the exceptional rational prime 2 for the Gaussian field.
   All degrees here are over the ordinary rational integers. -/
open NumberField Ideal IsCyclotomicExtension.Rat Finset
open scoped Classical
noncomputable section
namespace CMGold.Quartic

class Four (p : ℕ) : Prop extends NeZero p where
  eq_four : p = 4

instance : Four 4 where
  eq_four := rfl

variable (p : ℕ) [hp : Four p]

def inertia (q : ℕ) : ℕ := if q = 2 then 1 else orderOf (q : ZMod p)

include hp in
lemma prime_not_dvd {q : ℕ} (hq : q.Prime) (h : q ≠ 2) : ¬q ∣ p := by
  rw [hp.eq_four, show (4 : ℕ) = 2 ^ 2 by rfl]
  exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))

include hp in
lemma prime_inertia {K : Type} [Field K] [NumberField K]
    [hK : IsCyclotomicExtension {p} ℚ K] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(q : ℤ)})] :
    inertia p q = P.inertiaDeg ℤ := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases h : q = 2
  · subst q
    have h₄ := hp.eq_four
    subst p
    rw [inertia, ite_eq_left rfl, inertiaDeg_eq_of_prime_pow 2 1 K P]
  · rw [inertia, ite_eq_right h, inertiaDeg_eq_of_not_dvd q K P (prime_not_dvd p hq h)]

include hp in
lemma count_inertia (K : Type) [Field K] [NumberField K]
    [hK : IsCyclotomicExtension {p} ℚ K] {q : ℕ} (hq : q.Prime) :
    ((span {(q : ℤ)}).primesOver (𝓞 K)).ncard * inertia p q =
      if q = 2 then 1 else p.totient := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases h : q = 2
  · subst q
    have h₄ := hp.eq_four
    subst p
    rw [ncard_primesOver_of_prime_pow 2 1 K, inertia, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  · have hd := prime_not_dvd p hq h
    let := IsCyclotomicExtension.isGalois {p} ℚ K
    have hm := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (span {(q : ℤ)}) (𝓞 K) Gal(K/ℚ)
    rw [ramificationIdxIn_eq_of_not_dvd q K hd, inertiaDegIn_eq_of_not_dvd q K hd, one_mul,
      IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank p K] at hm
    rw [inertia, ite_eq_right h, ite_eq_right h]
    exact hm

include hp in
lemma sum_nontrivial_prime_pow {q k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ ((q ^ k : ℕ) : ZMod p) =
      ((if inertia p q ∣ k then (if q = 2 then 1 else p.totient) else 0 : ℕ) : ℂ) := by
  by_cases h : q = 2
  · subst q
    have hn : ¬ IsUnit ((2^k : ℕ) : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime, hp.eq_four]
      intro hc
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (dvd_pow_self 2 hk.ne') (by decide : 2 ∣ 4) hc
    rw [Finset.sum_eq_zero (fun χ _ => MulChar.map_nonunit χ hn)]
    simp [inertia]
  · have hu : IsUnit ((q ^ k : ℕ) : ZMod p) := by
      rw [Nat.cast_pow]
      exact ((ZMod.isUnit_iff_coprime q p).mpr (hq.coprime_iff_not_dvd.mpr
        (prime_not_dvd p hq h))).pow _
    have hs := Finset.add_sum_erase (univ : Finset (DirichletCharacter ℂ p))
      (fun χ => χ ((q ^ k : ℕ) : ZMod p)) (mem_univ 1)
    rw [MulChar.one_apply hu, DirichletCharacter.sum_characters_eq] at hs
    rw [hs, Nat.cast_pow, inertia, ite_eq_right h, ite_eq_right h]
    simp only [orderOf_dvd_iff_pow_eq_one, Nat.cast_ite, Nat.cast_zero]

lemma level_two_unique (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 2
  rw [Nat.card_eq_fintype_card, Nat.totient_prime Nat.prime_two] at hc
  exact (Fintype.card_le_one_iff.mp (by rw [hc])) χ 1

include hp in
lemma primitive {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have h₄ := hp.eq_four
  subst p
  have hd := χ.conductor_dvd_level
  have he : χ.conductor = 1 ∨ χ.conductor = 2 ∨ χ.conductor = 4 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    generalize χ.conductor = n at *
    interval_cases n <;> first | decide | contradiction
  rcases he with h | h | h
  · exact (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)).elim
  · have hf : χ.FactorsThrough 2 := h ▸ χ.factorsThrough_conductor
    obtain ⟨hd', ψ, he⟩ := hf
    rw [level_two_unique ψ, DirichletCharacter.changeLevel_one] at he
    exact (hχ he).elim
  · exact h

end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  CycloCoeffs (sha256 3bb0b1af3cb30d7d)
  CycloPrimes (sha256 4261bb86f7a406a3)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Ideal Finset
open scoped Classical
noncomputable section
namespace CMGold.Quartic

section
variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

section
variable (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {q : ℕ} {P : Ideal (𝓞 K)}

lemma gauss_inertia_eq (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    inertia p q = P.inertiaDeg ℤ := by
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  exact prime_inertia p hq P

lemma gauss_inertia_pos (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    0 < inertia p q := by
  have := ((mem_idealOver hq).mp hP).1
  rw [gauss_inertia_eq p hq hP]
  exact Ideal.inertiaDeg_pos P ℤ

lemma gauss_absnorm (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    absNorm P = q ^ inertia p q := by
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  rw [gauss_inertia_eq p hq hP]
  exact (Ideal.pow_inertiaDeg q P).symm

end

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

variable (p : ℕ) [hp : Four p] [IsCyclotomicExtension {p} ℚ K]

private lemma idealLayer_vm_data {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hI : I ∈ idealLayer K (q ^ k)) (hv : vm I ≠ 0) :
    ∃ P ∈ idealOver K q, ∃ j : ℕ, P ^ j = I ∧ inertia p q * j = k := by
  obtain ⟨P, j, hP, hj, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have hn := (mem_idealLayer.mp hI).2
  have hm := mem_idealOver_of_prime_pow hq hP hk (dvd_pow_self P hj.ne') hn
  refine ⟨P, hm, j, rfl, Nat.pow_right_injective hq.two_le ?_⟩
  rw [map_pow, gauss_absnorm p hq hm, ← pow_mul] at hn
  exact hn

end

variable (K : Type) [Field K] [NumberField K]

section
variable (p : ℕ) [hp : Four p] [IsCyclotomicExtension {p} ℚ K]

private lemma vm_sum_prime_power_dvd {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hd : inertia p q ∣ k) :
    (∑ I ∈ idealLayer K (q ^ k), vm I) =
      ((idealOver K q).card * inertia p q : ℕ) * Real.log (q : ℝ) := by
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
      rw [map_pow, gauss_absnorm p hq hP, ← pow_mul, ← hj]
    · intro I hI hne
      by_contra hv
      obtain ⟨P, hP, r, hr, he⟩ := idealLayer_vm_data p hq hk hI hv
      have hrj := Nat.eq_of_mul_eq_mul_left (gauss_inertia_pos p hq hP) (he.trans hj)
      exact hne ⟨P, hP, hrj ▸ hr⟩
    · intro P hP
      exact (vm_prime_pow (prime_of_mem_idealOver hq hP) hjp).symm
  rw [← hsum]
  have hterm : ∀ P ∈ idealOver K q,
      Real.log (absNorm P : ℝ) = (inertia p q : ℝ) * Real.log (q : ℝ) := by
    intro P hP
    rw [gauss_absnorm p hq hP, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private lemma vm_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    (∑ I ∈ idealLayer K (q ^ k), vm I) =
      ((if inertia p q ∣ k then (if q = 2 then 1 else p.totient) else 0 : ℕ) : ℝ) *
        Real.log (q : ℝ) := by
  by_cases hd : inertia p q ∣ k
  · rw [ite_eq_left hd, vm_sum_prime_power_dvd K p hq hk hd, idealOver_card K hq, count_inertia p K hq]
  · rw [ite_eq_right hd, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun I hI => ?_
    by_contra hv
    obtain ⟨_, _, j, _, he⟩ := idealLayer_vm_data p hq hk hI hv
    exact hd ⟨j, he.symm⟩

theorem sum_idealLayer_vm_eq (n : ℕ) :
    (∑ I ∈ idealLayer K n, (vm I : ℂ)) =
      (1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ (n : ZMod p)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨q, k, hq, hk, rfl⟩ := hn
    have hpq := Nat.prime_iff.mpr hq
    rw [← Complex.ofReal_sum, vm_sum_prime_power K p hpq hk,
      sum_nontrivial_prime_pow p hpq hk, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hpq, Complex.ofReal_mul, Complex.ofReal_natCast]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hv : vm I = 0 := by
      by_contra h
      exact hn ((mem_idealLayer.mp hI).2 ▸ isPrimePow_absNorm_of_vm_ne_zero h)
    rw [hv, Complex.ofReal_zero]

end

end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  CycloPNT (sha256 4f4e8e58e0dafcbf)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

/- Adapted from zc635, QGold5HeckeL1 (Apache-2.0).
The error term now contains all nontrivial characters modulo p. -/
open NumberField Finset Filter OAI.LargePrimeGaps
open scoped Classical
noncomputable section
namespace CMGold.Quartic

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Four p]
  [hK : IsCyclotomicExtension {p} ℚ K]

private lemma idealVm_prefix (X : ℕ) :
    ((∑ I ∈ idealBall K X, vm I : ℝ) : ℂ) =
      primeCharacterPrefix (X : ℝ) (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
          primeCharacterPrefix (X : ℝ) χ := by
  rw [Complex.ofReal_sum, sum_idealBall_eq_sum_norm]
  simp_rw [sum_idealLayer_vm_eq K p]
  unfold primeCharacterPrefix
  rw [Nat.floor_natCast, Finset.sum_comm, ← Finset.sum_add_distrib,
    show Finset.Icc 1 X = Finset.Ioc 0 X from Finset.Icc_succ_left_eq_Ioc _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  rw [h1, add_mul, Finset.sum_mul]

private lemma idealVm_error (X : ℕ) :
    (((∑ I ∈ idealBall K X, vm I) - (X : ℝ) : ℝ) : ℂ) =
      primeCharacterError (X : ℝ) (1 : DirichletCharacter ℂ 1) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
          primeCharacterError (X : ℝ) χ := by
  have hχ : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
      primeCharacterError (X : ℝ) χ = primeCharacterPrefix (X : ℝ) χ := by
    intro χ h
    rw [primeCharacterError, ite_eq_right (Finset.mem_erase.mp h).1, sub_zero]
  rw [Complex.ofReal_sub, idealVm_prefix K p, Finset.sum_congr rfl hχ,
    primeCharacterError, ite_eq_left rfl]
  ring

include hp hK in
/-- Prime ideal theorem with a saving of any fixed positive power of the logarithm. -/
theorem cyclo_prime_ideal_theorem (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ I ∈ idealBall K X, vm I) - (X : ℝ)| ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := OAI.LargePrimeGaps.siegelWalfisz B 1 hB zero_lt_one
  let T := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  refine extend_log_bound (fun X => (∑ I ∈ idealBall K X, vm I) - (X : ℝ)) B
    (M := (1 + (T.card : ℝ)) * M) (by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (p : ℝ))] with X hx hlog
  change (p : ℝ) ≤ Real.log (X : ℝ) at hlog
  have h1 : 1 ≤ (p : ℝ) := by rw [hp.eq_four]; norm_num
  have hsw1 := hSW (X : ℝ) hx 1 zero_lt_one (by
    rw [Real.rpow_one, Nat.cast_one]
    exact h1.trans hlog) 1 DirichletCharacter.isPrimitive_one_level_one
  have hsw : ∀ χ ∈ T, ‖primeCharacterError (X : ℝ) χ‖ ≤
      M * (X : ℝ) * (Real.log (X : ℝ)) ^ (-B) := by
    intro χ hχ
    have hprim : χ.IsPrimitive :=
      primitive p (Finset.mem_erase.mp hχ).1
    exact hSW (X : ℝ) hx p (by rw [hp.eq_four]; decide) (by rw [Real.rpow_one]; exact hlog) χ hprim
  have hsum := (norm_sum_le T (fun χ => primeCharacterError (X : ℝ) χ)).trans
    (Finset.sum_le_card_nsmul T _ _ hsw)
  rw [nsmul_eq_mul] at hsum
  rw [← Real.norm_eq_abs, ← Complex.norm_real, idealVm_error K p X]
  refine (norm_add_le _ _).trans ((add_le_add hsw1 hsum).trans ?_)
  rw [Real.rpow_neg (Real.log_pos (hx₀.trans_le hx)).le, div_eq_mul_inv]
  exact le_of_eq (by ring)

end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  SWRiesz (sha256 ff656aad0c3e78ed)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical FourierTransform
noncomputable section
namespace CMGold.Quartic

private structure RieszData (K : Type) [Field K] [NumberField K] where
  P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop
  hnorm : ∀ D ξ, P D ξ → ∀ I, ‖ξ I‖ ≤ 1
  hana : ∀ D ξ, P D ξ → ∀ s : ℂ, 1 ≤ s.re →
      AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s
  hb : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D ξ, P D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        C * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ))

variable {K : Type} [Field K] [NumberField K]

private def qLogRieszVertical (ξ : Ideal (𝓞 K) →*₀ ℂ) (σ t : ℝ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + 2 * Real.pi * t * I)

private lemma qLogRieszVertical_contDiff (w : RieszData K)
    {T : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : w.P T ξ)
    {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (qLogRieszVertical ξ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    w.hana T ξ hξ _ (by simp; exact hσ)
  convert OAI.LargePrimeGaps.vertical_contDiff h using 1
  ext t; dsimp only [qLogRieszVertical]; congr 1; ring

private lemma qLogRieszVertical_iteratedDeriv (w : RieszData K)
    {T : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : w.P T ξ)
    {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (qLogRieszVertical ξ σ) t =
      ((2 : ℂ) * Real.pi * I) ^ n *
        iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + 2 * Real.pi * t * I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    w.hana T ξ hξ _ (by simp; exact hσ)
  have heq : qLogRieszVertical ξ σ =
      fun t : ℝ => OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp only [qLogRieszVertical]; congr 1; ring
  simpa only [heq, mul_assoc, mul_comm, mul_left_comm] using
    congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t

private lemma qLogRieszVertical_bound (w : RieszData K) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, w.P T ξ → 1 ≤ T → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (qLogRieszVertical ξ σ) t‖ ≤
          (D * T ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by
  obtain ⟨D, hD, hb⟩ := w.hb n
  refine ⟨(2 * Real.pi) ^ n * D, by positivity, fun T ξ hξ hT σ t hσ hσ2 => ?_⟩
  have heq : (σ : ℂ) + 2 * Real.pi * t * I = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [qLogRieszVertical_iteratedDeriv w hξ hσ n t, norm_mul, norm_pow, heq]
  have hc : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [hc]
  have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
    dsimp only [OAI.LargePrimeGaps.decayMajorant]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith only [abs_nonneg t, Real.pi_gt_three]
  calc (2 * Real.pi) ^ n *
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ))
          ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
      ≤ (2 * Real.pi) ^ n * (D * T ^ (1 / 2 : ℝ) *
          (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb T ξ hξ σ (2 * Real.pi * t) hσ hσ2) (by positivity)
    _ ≤ (2 * Real.pi) ^ n * (D * T ^ (1 / 2 : ℝ) *
          OAI.LargePrimeGaps.decayMajorant t) := by gcongr
    _ = ((2 * Real.pi) ^ n * D * T ^ (1 / 2 : ℝ)) *
          OAI.LargePrimeGaps.decayMajorant t := by ring

private lemma qLogRieszVertical_integrable (w : RieszData K)
    {T : ℝ} {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : w.P T ξ) (hT : 1 ≤ T)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    Integrable (iteratedDeriv n (qLogRieszVertical ξ σ)) := by
  obtain ⟨D, _hD, hb⟩ := qLogRieszVertical_bound w n
  exact OAI.LargePrimeGaps.integrable_of_decay_bound
    ((qLogRieszVertical_contDiff w hξ hσ).continuous_iteratedDeriv n (by simp))
    (hb T ξ hξ hT σ · hσ hσ2)

private lemma qLogRiesz_mellinInv_bound (w : RieszData K) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, w.P T ξ → 1 ≤ T → ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x)‖ ≤
          D * T ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
  obtain ⟨D, hD, hb⟩ := qLogRieszVertical_bound w n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨D * (|J| + 1), by dsimp only [J]; positivity, fun T ξ hξ hT σ x hσ hσ2 hx => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hi := qLogRieszVertical_integrable w hξ hT hσ hσ2
  have hg := qLogRieszVertical_contDiff w hξ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (qLogRieszVertical ξ σ) t‖) ≤
      D * T ^ (1 / 2 : ℝ) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hg.continuous_iteratedDeriv n (by simp)) (hb T ξ hξ hT σ · hσ hσ2)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg hi n hb' (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
  have heq : -(Real.log (1 / x)) = Real.log x := by simp
  rw [heq]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (qLogRieszVertical ξ σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith only [le_abs_self J]
  have hfac : 0 ≤ D * T ^ (1 / 2 : ℝ) := by positivity
  calc x ^ σ * ‖𝓕⁻ (qLogRieszVertical ξ σ) (Real.log x)‖
      ≤ x ^ σ * (D * T ^ (1 / 2 : ℝ) * J / |Real.log x| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (D * T ^ (1 / 2 : ℝ) * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]; gcongr
    _ = D * (|J| + 1) * T ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by ring

private lemma qPrimeRiesz_mellinInv {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    OAI.LargePrimeGaps.rieszSum (qPrimeCoeff ξ) x =
      mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x) := by
  have hf_eq : ∀ t : ℝ,
      LSeries (qPrimeCoeff ξ) ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1)) =
        OAI.LargePrimeGaps.logRiesz (qLFunction ξ) ((σ : ℂ) + t * I) := by
    intro t
    have hre : (1 : ℝ) < ((σ : ℂ) + t * I).re := by simp [hσ]
    have hev : qLFunction ξ =ᶠ[𝓝 ((σ : ℂ) + t * I)] LSeries (qDirCoeff ξ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show ((σ : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
      exact qLFunction_eq_LSeries hξ hz
    dsimp only [OAI.LargePrimeGaps.logRiesz]
    rw [hev.deriv_eq, qLFunction_eq_LSeries hξ hre, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ hre]
  rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx (qPrimeCoeff ξ)
    (LSeriesSummable_qPrimeCoeff hξ (by simpa using hσ))]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hf_eq t]

private lemma qPrimeWeighted_error_bound (w : RieszData K) (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T ξ, w.P T ξ → 1 ≤ T → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖ ≤
          D * T ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  obtain ⟨D, hD, hb⟩ := qLogRiesz_mellinInv_bound w ⌈a⌉₊
  refine ⟨D * Real.exp 1, by positivity, fun T ξ hξ hT x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0,
    qPrimeRiesz_mellinInv (w.hnorm T ξ hξ) hσ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) (1 / x)‖
      ≤ x * (D * T ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ ⌈a⌉₊) :=
        mul_le_mul_of_nonneg_left (hb T ξ hξ hT _ x hσ.le hσ2 hx) hx0.le
    _ = D * Real.exp 1 * T ^ (1 / 2 : ℝ) * x ^ 2 *
          (Real.log x) ^ (-(⌈a⌉₊ : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]
        ring
    _ ≤ D * Real.exp 1 * T ^ (1 / 2 : ℝ) * x ^ 2 *
          (Real.log x) ^ (-a) := by
        have hn : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        gcongr

private lemma sum_idealBall_vm_eq_sum_qPrimeCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (X : ℕ) :
    ∑ J ∈ idealBall K X, (vm J : ℂ) * ξ J = ∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n := by
  rw [sum_idealBall_eq_sum_norm, show Finset.Icc 1 X = Finset.Ioc 0 X from
    Finset.Icc_succ_left_eq_Ioc _ _]
  rfl

/-- Uniform prime sum bound for a family with analytic logarithmic
derivatives and integrable decay on the closed strip. -/
theorem cyclo_sw_of_riesz (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    (P : ℝ → (Ideal (𝓞 K) →*₀ ℂ) → Prop)
    (hnorm : ∀ D ξ, P D ξ → ∀ I, ‖ξ I‖ ≤ 1)
    (hana : ∀ D ξ, P D ξ → ∀ s : ℂ, 1 ≤ s.re →
      AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D ξ, P D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        C * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ D ξ, P D ξ → 1 ≤ D → D ≤ (Real.log (X : ℝ))^A →
        ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  let w : RieszData K := ⟨P, hnorm, hana, hb⟩
  obtain ⟨D, hD, hb⟩ := qPrimeWeighted_error_bound w (A + 2 * B + 2)
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := cyclo_prime_ideal_theorem K p 1 zero_lt_one
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * B + 2) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 5 * D + 4 * (deg K : ℝ)
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX T ξ hξ hT hT_le
  have hnormξ := hnorm T ξ hξ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ idealBall K X, (vm z : ℂ) * ξ z‖ ≤
        ∑ z ∈ idealBall K X, vm z := by
      calc ‖∑ z ∈ idealBall K X, (vm z : ℂ) * ξ z‖
          ≤ ∑ z ∈ idealBall K X, ‖(vm z : ℂ) * ξ z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ idealBall K X, vm z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg z)]
            exact mul_le_of_le_one_right (vm_nonneg z) (hnormξ z)
    have hpsiX : ∑ z ∈ idealBall K X, vm z ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ idealBall K X, (vm z : ℂ) * ξ z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpower, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpower
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let k : ℝ := B + 2
    let a : ℝ := A + 2 * B + 2
    let Q : ℝ := T ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ k
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < k := by dsimp only [k]; linarith only [hB]
    have hapos : 0 < a := by dsimp only [a]; linarith only [hA, hB]
    have hpK : 0 < L ^ k := Real.rpow_pos_of_pos hL0 k
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ k := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hKh : L ^ k ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (show k ≤ 2 * B + 2 by dsimp only [k]; linarith only [hB])).trans hpower
    have hh1 : 1 ≤ h := (le_div_iff₀ hpK).2 (by simpa using hKh)
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hy2 : x + h ≤ 2 * x := by linarith only [hhx]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
    have hLy2 : Real.log (x + h) ≤ 2 * L := by
      calc Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hx1, hh0])
            (by nlinarith only [hx2, hy2])
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; norm_num
    have hQ_le : Q ≤ L ^ A := by
      have hq : Q ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      rw [Real.rpow_one] at hq
      exact hq.trans hT_le
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb T ξ hξ hT x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb T ξ hξ hT (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖qPrimeCoeff ξ n‖ ≤ 2 * (deg K : ℝ) * L := by
      intro n hn
      have hn0 : 0 < (n : ℝ) := by
        have := (Finset.mem_Ioc.1 hn).1
        exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hXpos, hh0])).1 (Finset.mem_Ioc.1 hn).2
      have h1 := norm_qPrimeCoeff_le hnormξ n
      have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (deg K))
      linarith only [h1, hmul]
    have hu := OAI.LargePrimeGaps.prefix_unsmoothing hXpos.le hh0 (show 0 ≤ 2 * (deg K : ℝ) * L by positivity)
      (qPrimeCoeff ξ) 0 hcoeff
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, Nat.floor_natCast] at hu
    rw [sum_idealBall_vm_eq_sum_qPrimeCoeff ξ X]
    have htail : (h + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * x * L ^ (-B) := by
      have h1 : (h + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * h * L := by
        linarith only [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ (deg K : ℝ) * L by positivity)]
      have h2 : 4 * (deg K : ℝ) * h * L = 4 * (deg K : ℝ) * x * L ^ (-(B + 1)) := by
        dsimp only [h, k]
        rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        calc 4 * (deg K : ℝ) * (x * L ^ (-(B + 2))) * L = 4 * (deg K : ℝ) * x * (L ^ (-(B + 2)) * L ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 4 * (deg K : ℝ) * x * L ^ (-(B + 1)) := by rw [← Real.rpow_add hL0]; congr 2; ring
      have h3 : L ^ (-(B + 1)) ≤ L ^ (-B) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      calc (h + 1) * (2 * (deg K : ℝ) * L) ≤ 4 * (deg K : ℝ) * x * L ^ (-(B + 1)) := h2 ▸ h1
        _ ≤ 4 * (deg K : ℝ) * x * L ^ (-B) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h ≤ 5 * D * x * L ^ (-B) := by
      calc (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h
          ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := by
            refine div_le_div_of_nonneg_right ?_ hh0.le
            linarith only [hEx, hEy]
        _ ≤ (5 * D * (L ^ A) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 5 * D * x * (L ^ A * L ^ (-a) * L ^ k) := by
            dsimp only [h]; field_simp [hXpos.ne', hpK.ne']
        _ = 5 * D * x * L ^ (-B) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
            congr 2; dsimp only [a, k]; ring
    calc ‖∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff ξ n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff ξ) x‖) / h + (h + 1) * (2 * (deg K : ℝ) * L) := hu
      _ ≤ 5 * D * x * L ^ (-B) + 4 * (deg K : ℝ) * x * L ^ (-B) := (add_le_add herr htail)
      _ = Cbig * x / L ^ B := by
          dsimp only [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

end CMGold.Quartic
end

end
