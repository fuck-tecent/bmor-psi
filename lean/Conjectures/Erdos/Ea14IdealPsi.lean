import Mathlib
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis
import Conjectures.Erdos.Beal55SplitPrimeEstimate.ExplicitFormula

/-!
# Chebyshev `ψ_K(X)` Estimate for Ideal Prime Powers

Derives `Conjectures.Erdos.Ea14IdealPsi` directly from
`Beal55Split.chebyshev_psi_estimate` by identifying the double sum over prime ideals
`I` and exponents `j` with `∑ m ≤ ⌊X⌋₊, Beal55Split.idealVonMangoldt K m`.
-/

open scoped BigOperators NumberField Classical
open Finset NumberField OAI.NumberTheory.Transcendence.Arith

namespace Ea14IdealPsiAux

/-- Equality between the prime-ideal power sum and the arithmetic sum of `idealVonMangoldt K`. -/
lemma ideal_psi_eq_sum_idealVonMangoldt (K : Type) [Field K] [NumberField K] (N : ℕ) :
    let S : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le N).toFinset
    let P := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
    (∑ I ∈ P, ∑ j ∈ Finset.Icc 1 N,
      if I.absNorm ^ j ≤ N then Real.log (I.absNorm : ℝ) else 0) =
    ∑ m ∈ Finset.range (N + 1), Beal55Split.idealVonMangoldt K m := by
  intro S P
  let B : Finset (Ideal (𝓞 K) × ℕ) :=
    (P ×ˢ Finset.Icc 1 N).filter (fun IJ => IJ.1.absNorm ^ IJ.2 ≤ N)
  let proj : Ideal (𝓞 K) × ℕ → ℕ := fun IJ => IJ.1.absNorm ^ IJ.2
  have hdouble : (∑ I ∈ P, ∑ j ∈ Finset.Icc 1 N,
        if I.absNorm ^ j ≤ N then Real.log (I.absNorm : ℝ) else 0) =
      ∑ IJ ∈ B, Real.log (IJ.1.absNorm : ℝ) := by
    symm
    dsimp only [B]
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hdouble]
  have hmaps : ∀ IJ ∈ B, proj IJ ∈ Finset.range (N + 1) := fun IJ hIJ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hIJ).2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) hmaps]
  refine Finset.sum_congr rfl fun m hmRange => ?_
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmRange)
  by_cases hm : IsPrimePow m
  · have hp : m.minFac.Prime := Nat.minFac_prime hm.ne_one
    set p := m.minFac
    set r := m.factorization p
    have hm_eq : m = p ^ r := by
      obtain ⟨q, k, hq, hk, rfl⟩ := hm
      have hqp : q.Prime := Nat.prime_iff.mpr hq
      have hmf : (q ^ k).minFac = q := by
        have h1 : (q ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hqp.one_lt (by omega)).ne'
        exact (Nat.prime_dvd_prime_iff_eq h1 hqp).mp (h1.dvd_of_dvd_pow (Nat.minFac_dvd _))
      simp [p, r, hmf, hqp.factorization_self]
    have hr_pos : 1 ≤ r := by
      by_contra hlt
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hm_eq
      exact hm.ne_one hm_eq
    have hrhs : Beal55Split.idealVonMangoldt K m =
        ∑ v ∈ (pPlaces K p).filter (fun v => v.f ∣ r), (v.f : ℝ) * Real.log (p : ℝ) := by
      unfold Beal55Split.idealVonMangoldt
      simp only [hm, ↓reduceIte, Finset.sum_filter]
      rfl
    rw [hrhs]
    symm
    refine Finset.sum_nbij (fun v => (v.asIdeal, r / v.f)) ?_ ?_ ?_ ?_
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hres : v.resPrime.val = p := mem_pPlaces.mp hv'.1
      have hdvd : v.f ∣ r := hv'.2
      have hq_pos : 1 ≤ r / v.f := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) v.f_pos
      have habs_eq : v.asIdeal.absNorm = p ^ v.f := by rw [v.absNorm_eq, hres]
      have hpow_eq : v.asIdeal.absNorm ^ (r / v.f) = m := by
        rw [habs_eq, ← pow_mul, Nat.mul_div_cancel' hdvd, ← hm_eq]
      have habs_ge2 : 2 ≤ v.asIdeal.absNorm := by
        rw [habs_eq]
        exact hp.two_le.trans (Nat.le_self_pow v.f_pos.ne' p)
      have habs_le : v.asIdeal.absNorm ≤ N := by
        calc
          v.asIdeal.absNorm ≤ v.asIdeal.absNorm ^ (r / v.f) := Nat.le_self_pow (by omega) _
          _ = m := hpow_eq
          _ ≤ N := hm_le
      have hq_le : r / v.f ≤ N := by
        calc
          r / v.f ≤ 2 ^ (r / v.f) := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ v.asIdeal.absNorm ^ (r / v.f) := Nat.pow_le_pow_left habs_ge2 _
          _ = m := hpow_eq
          _ ≤ N := hm_le
      have hvS : v.asIdeal ∈ S := by
        dsimp only [S]
        rw [Set.Finite.mem_toFinset]
        exact habs_le
      have hvP : v.asIdeal ∈ P := Finset.mem_filter.mpr ⟨hvS, v.ne_bot, v.isPrime⟩
      have hvB : (v.asIdeal, r / v.f) ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvP, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩,
          hpow_eq.le.trans hm_le⟩
      exact Finset.mem_filter.mpr ⟨hvB, hpow_eq⟩
    · intro v₁ _ v₂ _ heq
      exact IsDedekindDomain.HeightOneSpectrum.ext (Prod.mk.inj heq).1
    · intro IJ hIJ
      have hIJ' := Finset.mem_filter.mp (Finset.mem_coe.mp hIJ)
      have hIJ_B := Finset.mem_filter.mp hIJ'.1
      have hIJ_prod := Finset.mem_product.mp hIJ_B.1
      have hI_P := Finset.mem_filter.mp hIJ_prod.1
      have hj_Icc := Finset.mem_Icc.mp hIJ_prod.2
      let v : FinPlace K := ⟨IJ.1, hI_P.2.2, hI_P.2.1⟩
      have hpow_m : v.resPrime.val ^ (v.f * IJ.2) = p ^ r := by
        have h1 : proj IJ = m := hIJ'.2
        dsimp only [proj] at h1
        change v.asIdeal.absNorm ^ IJ.2 = m at h1
        rw [v.absNorm_eq, ← pow_mul] at h1
        exact h1.trans hm_eq
      have hres : v.resPrime.val = p := by
        have hd : v.resPrime.val ∣ p ^ r := by
          rw [← hpow_m]
          exact dvd_pow_self _ (Nat.mul_ne_zero v.f_pos.ne' (by omega))
        exact (Nat.prime_dvd_prime_iff_eq v.resPrime.prop hp).mp (v.resPrime.prop.dvd_of_dvd_pow hd)
      rw [hres] at hpow_m
      have hexp : v.f * IJ.2 = r := Nat.pow_right_injective hp.two_le hpow_m
      have hdvd : v.f ∣ r := ⟨IJ.2, hexp.symm⟩
      have hdiv : r / v.f = IJ.2 := by rw [← hexp, Nat.mul_div_cancel_left _ v.f_pos]
      refine ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_pPlaces.mpr hres, hdvd⟩), ?_⟩
      exact Prod.ext rfl hdiv
    · intro v hv
      have hres : v.resPrime.val = p := mem_pPlaces.mp (Finset.mem_filter.mp hv).1
      rw [v.absNorm_eq, hres, Nat.cast_pow, Real.log_pow]
  · have hzero : Beal55Split.idealVonMangoldt K m = 0 := by
      unfold Beal55Split.idealVonMangoldt
      simp [hm]
    rw [hzero]
    refine Finset.sum_eq_zero fun IJ hIJ => ?_
    exfalso
    have hIJ' := Finset.mem_filter.mp hIJ
    have hIJ_B := Finset.mem_filter.mp hIJ'.1
    have hIJ_prod := Finset.mem_product.mp hIJ_B.1
    have hI_P := Finset.mem_filter.mp hIJ_prod.1
    have hj_Icc := Finset.mem_Icc.mp hIJ_prod.2
    let v : FinPlace K := ⟨IJ.1, hI_P.2.2, hI_P.2.1⟩
    apply hm
    rw [← hIJ'.2]
    change IsPrimePow (v.asIdeal.absNorm ^ IJ.2)
    rw [v.absNorm_eq, ← pow_mul]
    exact v.resPrime.prop.isPrimePow.pow (Nat.mul_ne_zero v.f_pos.ne' (by omega))

end Ea14IdealPsiAux

theorem Conjectures.Erdos.Ea14IdealPsi : (
by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K] (X : ℝ), 3 ≤ X →
    let d := (Module.finrank ℚ K : ℝ)
    let D := Real.log |(NumberField.discr K : ℝ)|
    let S : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le ⌊X⌋₊).toFinset
    let P := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
    let ψ := ∑ I ∈ P, ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      if I.absNorm ^ j ≤ ⌊X⌋₊ then Real.log (I.absNorm : ℝ) else 0
    |ψ - X| ≤ C * Real.sqrt X * (Real.log (2*X) * D + d * Real.log (2*X)^2)
) := by
  classical
  obtain ⟨C₀, hC₀_pos, hpsi⟩ := Beal55Split.chebyshev_psi_estimate
  refine ⟨C₀ + 1, by linarith, fun K _ _ X hX => ?_⟩
  intro d D S P ψ
  have hX_pos : 0 < X := by linarith
  have hN_ge3 : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hN_ge2 : 2 ≤ ⌊X⌋₊ := by omega
  have hN_le_X : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hX_lt_N1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hN_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
  have hpsi_eq : ψ = ∑ m ∈ Finset.range (⌊X⌋₊ + 1), Beal55Split.idealVonMangoldt K m := by
    have h := Ea14IdealPsiAux.ideal_psi_eq_sum_idealVonMangoldt K ⌊X⌋₊
    convert h
  have hbd_N : |ψ - (⌊X⌋₊ : ℝ)| ≤
      C₀ * Real.sqrt (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) * (d * Real.log (⌊X⌋₊ : ℝ) + D) := by
    rw [hpsi_eq]
    exact hpsi K ⌊X⌋₊ hN_ge2
  have hfrac : |(⌊X⌋₊ : ℝ) - X| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsq_le : Real.sqrt (⌊X⌋₊ : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hN_le_X
  have hlogN_nn : 0 ≤ Real.log (⌊X⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊X⌋₊))
  have hlog_le : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log (2 * X) := Real.log_le_log hN_pos (by linarith)
  have hlog2X_ge1 : 1 ≤ Real.log (2 * X) := by
    have he : Real.exp 1 ≤ 2 * X := le_trans Real.exp_one_lt_d9.le (by linarith)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr he
  have hsqX_ge1 : 1 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) hX_pos.le]; linarith
  have hd_ge1 : 1 ≤ d := by
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hD_nn : 0 ≤ D := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this
  have hmain_le : C₀ * Real.sqrt (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) * (d * Real.log (⌊X⌋₊ : ℝ) + D) ≤
      C₀ * Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) := by
    have h1 : Real.sqrt (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) ≤ Real.sqrt X * Real.log (2 * X) :=
      mul_le_mul hsq_le hlog_le hlogN_nn (Real.sqrt_nonneg X)
    have h2 : d * Real.log (⌊X⌋₊ : ℝ) + D ≤ d * Real.log (2 * X) + D := by nlinarith
    have h3 : (Real.sqrt (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ)) * (d * Real.log (⌊X⌋₊ : ℝ) + D) ≤
        (Real.sqrt X * Real.log (2 * X)) * (d * Real.log (2 * X) + D) :=
      mul_le_mul h1 h2 (by nlinarith) (mul_nonneg (Real.sqrt_nonneg X) (by linarith))
    have h4 := mul_le_mul_of_nonneg_left h3 hC₀_pos.le
    calc
      C₀ * Real.sqrt (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ) * (d * Real.log (⌊X⌋₊ : ℝ) + D)
        = C₀ * ((Real.sqrt (⌊X⌋₊ : ℝ) * Real.log (⌊X⌋₊ : ℝ)) * (d * Real.log (⌊X⌋₊ : ℝ) + D)) := by ring
      _ ≤ C₀ * ((Real.sqrt X * Real.log (2 * X)) * (d * Real.log (2 * X) + D)) := h4
      _ = C₀ * Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) := by ring
  have hone_le : (1 : ℝ) ≤ Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) := by
    have hsq_log : 1 ≤ Real.log (2 * X) ^ 2 := by nlinarith
    have hinner : 1 ≤ Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2 := by nlinarith
    nlinarith
  have htri : |ψ - X| ≤ |ψ - (⌊X⌋₊ : ℝ)| + |(⌊X⌋₊ : ℝ) - X| := by
    have heq : ψ - X = (ψ - (⌊X⌋₊ : ℝ)) + ((⌊X⌋₊ : ℝ) - X) := by ring
    rw [heq]; exact abs_add_le _ _
  calc
    |ψ - X| ≤ C₀ * Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) + 1 := by linarith
    _ ≤ C₀ * Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) +
          Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) := by linarith
    _ = (C₀ + 1) * Real.sqrt X * (Real.log (2 * X) * D + d * Real.log (2 * X) ^ 2) := by ring
