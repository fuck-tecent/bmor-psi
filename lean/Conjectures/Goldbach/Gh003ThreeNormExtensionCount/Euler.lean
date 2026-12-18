import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Monics
import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Series
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Adapted for arbitrary finite fields from WeilLFunction by CGandGameEngineLearner
in goldbach-proofs, revision a072e191a07007f91e275db3e3d1749b639c61e7,
Apache-2.0, via BlomerPascadi2026BilinearKloostermanExceptional. -/
namespace GHThree
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

lemma prod_irred_coeff_eq_Lcoeff {K : ℕ} (w : F[X] →* ℂ) :
    ∀ n ≤ K,
      PowerSeries.coeff n
          (∏ P ∈ irredMonicsUpTo F K,
            (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹) =
        Lcoeff w n := by
  let I := irredMonicsUpTo F K
  let f : F[X] → PowerSeries ℂ := fun P =>
    (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹
  let g : F[X] → PowerSeries ℂ := fun P =>
    ∑ r ∈ Finset.range (K + 1),
      PowerSeries.C ((w P) ^ r) * PowerSeries.X ^ (r * P.natDegree)
  have hdvd : PowerSeries.X ^ (K + 1) ∣ (∏ P ∈ I, f P - ∏ P ∈ I, g P) := by
    refine dvd_X_pow_prod_congr I f g K fun P hP => ?_
    rw [mem_irredMonicsUpTo] at hP
    have hPpos : 1 ≤ P.natDegree := natDegree_pos_of_monic_irred hP.1 hP.2.1
    exact one_sub_inv_sub_trunc (w P) hPpos
  intro n hn
  have hcoeff_eq : PowerSeries.coeff n (∏ P ∈ I, f P) = PowerSeries.coeff n (∏ P ∈ I, g P) := by
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_of_le hn)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hcoeff_eq]
  have hprod_g : (∏ P ∈ I, g P) =
      (∏ P : I, ∑ r : Fin (K + 1),
        PowerSeries.C ((w P.1) ^ (r : ℕ)) *
          PowerSeries.X ^ ((r : ℕ) * P.1.natDegree)) := by
    rw [← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun P _ => ?_
    dsimp [g]
    exact (Fin.sum_univ_eq_sum_range _ (K + 1)).symm
  rw [hprod_g, Fintype.prod_sum]
  have hterm : ∀ r : I → Fin (K + 1),
      (∏ P : I, PowerSeries.C ((w P.1) ^ (r P : ℕ)) *
          PowerSeries.X ^ ((r P : ℕ) * P.1.natDegree)) =
        PowerSeries.monomial (∑ P : I, (r P : ℕ) * P.1.natDegree)
          (w (∏ P : I, P.1 ^ (r P : ℕ))) := by
    intro r
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hP_prod : (∏ P : I, (w P.1) ^ (r P : ℕ)) =
        w (∏ P : I, P.1 ^ (r P : ℕ)) := by
      rw [map_prod]
      simp only [map_pow]
    rw [hP_prod, ← PowerSeries.monomial_eq_C_mul_X_pow]
  simp_rw [hterm, map_sum, PowerSeries.coeff_monomial, eq_comm (a := n)]
  let S_r := (Finset.univ : Finset (I → Fin (K + 1))).filter
    fun r => ∑ P : I, (r P : ℕ) * P.1.natDegree = n
  have hsum_flt : (∑ r : I → Fin (K + 1),
      if ∑ P : I, (r P : ℕ) * P.1.natDegree = n then
        w (∏ P : I, P.1 ^ (r P : ℕ))
      else 0) = ∑ r ∈ S_r, w (∏ P : I, P.1 ^ (r P : ℕ)) := by
    rw [← Finset.sum_filter]
  rw [hsum_flt]
  unfold Lcoeff
  refine Finset.sum_bij (fun r hr => fun i : Fin n => (∏ P : I, P.1 ^ (r P : ℕ)).coeff (i : ℕ))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hcoeff
    have hd1 : (∏ P : I, P.1 ^ (r₁ P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r₁ P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr₁).2
    have hd2 : (∏ P : I, P.1 ^ (r₂ P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r₂ P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr₂).2
    have hm1 : (∏ P : I, P.1 ^ (r₁ P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo).mp P.2).1.pow _
    have hm2 : (∏ P : I, P.1 ^ (r₂ P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo).mp P.2).1.pow _
    have hpol_eq : (∏ P : I, P.1 ^ (r₁ P : ℕ)) = (∏ P : I, P.1 ^ (r₂ P : ℕ)) := by
      have he1 := eq_monicOfVec hm1
      have he2 := eq_monicOfVec hm2
      rw [hd1] at he1
      rw [hd2] at he2
      rw [he1, he2, hcoeff]
    have hnf : ∀ (r : I → Fin (K + 1)) (P : I),
        (UniqueFactorizationMonoid.normalizedFactors (∏ Q : I, Q.1 ^ (r Q : ℕ))).count P.1 =
          (r P : ℕ) := by
      intro r P
      let M : Multiset F[X] :=
        ∑ Q ∈ (Finset.univ : Finset I), Multiset.replicate (r Q : ℕ) Q.1
      have hM_prod : M.prod = ∏ Q : I, Q.1 ^ (r Q : ℕ) := by
        dsimp [M]
        rw [Multiset.prod_sum]
        simp [Multiset.prod_replicate]
      have hM_irred : ∀ R ∈ M, Irreducible R := by
        intro R hR
        rw [Multiset.mem_sum] at hR
        obtain ⟨Q, _, hRQ⟩ := hR
        rw [Multiset.mem_replicate] at hRQ
        rw [hRQ.2]
        exact ((mem_irredMonicsUpTo).mp Q.2).2.1
      have hM_nf : UniqueFactorizationMonoid.normalizedFactors M.prod = M := by
        rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq M hM_irred]
        conv_rhs => rw [← Multiset.map_id M]
        refine Multiset.map_congr rfl fun R hR => ?_
        rw [Multiset.mem_sum] at hR
        obtain ⟨Q, _, hRQ⟩ := hR
        rw [Multiset.mem_replicate] at hRQ
        rw [hRQ.2, ((mem_irredMonicsUpTo).mp Q.2).1.normalize_eq_self]
        rfl
      rw [← hM_prod, hM_nf]
      dsimp [M]
      rw [Multiset.count_sum']
      rw [Finset.sum_eq_single P]
      · simp
      · intro Q _ hQP
        have hQne : Q.1 ≠ P.1 := fun heq => hQP (Subtype.ext heq)
        simp [Multiset.count_replicate, hQne]
      · intro hP_mem
        exact absurd (Finset.mem_univ P) hP_mem
    ext P
    rw [← hnf r₁ P, hpol_eq, hnf r₂ P]
  · intro v _
    set g := monicOfVec n v
    have hgm : g.Monic := monicOfVec_monic n v
    have hgd : g.natDegree = n := monicOfVec_natDegree n v
    let nf := UniqueFactorizationMonoid.normalizedFactors g
    have hnf_prod : nf.prod = g := by
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hgm.ne_zero, hgm.normalize_eq_self]
    have hnf_in : ∀ P ∈ nf, P ∈ I := by
      intro P hP
      have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hPn : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
      have hPm : P.Monic := (Polynomial.normalize_eq_self_iff_monic hPi.ne_zero).mp hPn
      have hPdvd : P ∣ g := by
        rw [← hnf_prod]
        exact Multiset.dvd_prod hP
      have hPle : P.natDegree ≤ n := by
        rw [← hgd]
        exact Polynomial.natDegree_le_of_dvd hPdvd hgm.ne_zero
      exact (mem_irredMonicsUpTo).mpr ⟨hPm, hPi, hPle.trans hn⟩
    have hcount_le : ∀ P : I, nf.count P.1 < K + 1 := by
      intro P
      have hPpos : 1 ≤ P.1.natDegree :=
        natDegree_pos_of_monic_irred ((mem_irredMonicsUpTo).mp P.2).1
          ((mem_irredMonicsUpTo).mp P.2).2.1
      have hpow_dvd : P.1 ^ (nf.count P.1) ∣ g := by
        rw [← hnf_prod, ← Multiset.prod_replicate]
        exact Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)
      have hdeg_le : (nf.count P.1) * P.1.natDegree ≤ n := by
        rw [← natDegree_pow, ← hgd]
        exact Polynomial.natDegree_le_of_dvd hpow_dvd hgm.ne_zero
      have hle_n : nf.count P.1 ≤ n :=
        (Nat.le_mul_of_pos_right _ hPpos).trans hdeg_le
      omega
    let r : I → Fin (K + 1) := fun P => ⟨nf.count P.1, hcount_le P⟩
    have hr_nf : (∏ P : I, P.1 ^ (r P : ℕ)) = g := by
      have hM_eq : nf = ∑ P ∈ (Finset.univ : Finset I), Multiset.replicate (r P : ℕ) P.1 := by
        ext R
        rw [Multiset.count_sum']
        by_cases hR : R ∈ nf
        · let P₀ : I := ⟨R, hnf_in R hR⟩
          rw [Finset.sum_eq_single P₀]
          · simp [r, P₀]
          · intro Q _ hQP
            have hQne : Q.1 ≠ R := fun heq => hQP (Subtype.ext heq)
            simp [Multiset.count_replicate, hQne]
          · intro h0
            exact absurd (Finset.mem_univ P₀) h0
        · rw [Multiset.count_eq_zero.mpr hR]
          symm
          refine Finset.sum_eq_zero fun Q _ => ?_
          by_cases hQR : Q.1 = R
          · subst hQR
            simp [r, Multiset.count_eq_zero.mpr hR]
          · simp [Multiset.count_replicate, hQR]
      rw [← hnf_prod, hM_eq, Multiset.prod_sum]
      simp [Multiset.prod_replicate]
    have hr_deg : ∑ P : I, (r P : ℕ) * P.1.natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo).mp P.2).1.pow _).ne_zero
      rw [← hgd, ← hr_nf, natDegree_prod _ _ hm]
      simp only [natDegree_pow]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_deg⟩, ?_⟩
    rw [hr_nf]
    ext i
    exact monicOfVec_coeff n v i
  · intro r hr
    have hm1 : (∏ P : I, P.1 ^ (r P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo).mp P.2).1.pow _
    have hd1 : (∏ P : I, P.1 ^ (r P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr).2
    have heq := eq_monicOfVec hm1
    rw [hd1] at heq
    rw [← heq]

lemma log_coeff {k : ℕ} (hk : 1 ≤ k) (w : F[X] →* ℂ) (Lps : PowerSeries ℂ)
    (hLps0 : PowerSeries.constantCoeff Lps ≠ 0)
    (hc : ∀ n, PowerSeries.coeff n Lps = Lcoeff w n) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative Lps * Lps⁻¹) =
      ∑ P ∈ irredMonicsDividing F k, (P.natDegree : ℂ) * w P ^ (k / P.natDegree) := by
  let Eps : PowerSeries ℂ := ∏ P ∈ irredMonicsUpTo F k,
    (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹
  have hEps0 : PowerSeries.constantCoeff Eps ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
    rw [mem_irredMonicsUpTo] at hP
    have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
    rw [PowerSeries.constantCoeff_inv]
    simp [hPpos]
  have hdvd : PowerSeries.X ^ (k + 1) ∣ (Eps - Lps) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero]
    rw [hc, prod_irred_coeff_eq_Lcoeff w n (Nat.lt_succ_iff.mp hn)]
  have hlog_eq := coeff_logDeriv_congr_of_X_pow_dvd hEps0 hLps0 hdvd k le_rfl
  rw [← hlog_eq]
  dsimp [Eps]
  rw [logDeriv_finset_prod]
  · have hinv : ∀ P ∈ irredMonicsUpTo F k,
        PowerSeries.X *
            PowerSeries.derivative
              (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹ *
            ((1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹)⁻¹ =
          -(PowerSeries.X *
            PowerSeries.derivative
              (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree) *
            (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹) := by
      intro P hP
      rw [mem_irredMonicsUpTo] at hP
      have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
      refine logDeriv_inv_eq ?_
      simp [hPpos]
    rw [Finset.sum_congr rfl hinv, map_sum]
    have hterm : ∀ P ∈ irredMonicsUpTo F k,
        PowerSeries.coeff k
            (-(PowerSeries.X *
              PowerSeries.derivative
                (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree) *
              (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree)⁻¹)) =
          if P.natDegree ∣ k then
            (P.natDegree : ℂ) * (w P) ^ (k / P.natDegree)
          else 0 := by
      intro P hP
      rw [mem_irredMonicsUpTo] at hP
      have hPpos : 1 ≤ P.natDegree := natDegree_pos_of_monic_irred hP.1 hP.2.1
      exact coeff_one_sub_inv_mul_deriv (w P) hPpos hk
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext P
    rw [Finset.mem_filter, mem_irredMonicsUpTo, mem_irredMonicsDividing hk]
    constructor
    · rintro ⟨⟨hm, hi, _⟩, hd⟩; exact ⟨hm, hi, hd⟩
    · rintro ⟨hm, hi, hd⟩; exact ⟨⟨hm, hi, Nat.le_of_dvd hk hd⟩, hd⟩
  · intro P hP
    rw [mem_irredMonicsUpTo] at hP
    have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
    rw [PowerSeries.constantCoeff_inv]
    simp [hPpos]

end
end GHThree
