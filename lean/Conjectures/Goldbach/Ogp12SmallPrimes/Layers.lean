import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMobiusHecke
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay MaynardClassChar
open scoped Classical nonZeroDivisors
noncomputable section

private lemma absNorm_prime_dvd_of_dvd {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (_hP : Prime P) {n : ℕ} (hdvd : P.absNorm ∣ n) :
    P ∣ Ideal.span {(n : 𝓞 K)} := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hmem : (P.absNorm : 𝓞 K) ∈ P := Ideal.absNorm_mem P
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

private lemma qRepCount_prime_pow_le (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    qRepCount K (p ^ k) ≤ (k + 1) ^ Module.finrank ℚ K := by
  let S := (idealDivisors (Ideal.span {(p : 𝓞 K)})).filter (fun P => Prime P)
  have hp0 : (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by
    intro h
    have h1 : (p : 𝓞 K) = 0 := Ideal.span_singleton_eq_bot.mp h
    exact Nat.cast_ne_zero.mpr hp.ne_zero h1
  have hScard : S.card ≤ Module.finrank ℚ K := by
    have hprod_dvd : (∏ P ∈ S, P) ∣ Ideal.span {(p : 𝓞 K)} := by
      refine Finset.prod_dvd_of_coprime ?_ (fun P hP => (mem_idealDivisors hp0).mp (mem_filter.mp hP).1)
      intro P hP Q hQ hne
      have hPp := (mem_filter.mp hP).2
      have hQp := (mem_filter.mp hQ).2
      have hPmax := (Ideal.isPrime_of_prime hPp).isMaximal hPp.ne_zero
      have hQmax := (Ideal.isPrime_of_prime hQp).isMaximal hQp.ne_zero
      change IsCoprime P Q
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      have h1 : P = P ⊔ Q := hPmax.eq_of_le hnt le_sup_left
      have h2 : Q = P ⊔ Q := hQmax.eq_of_le hnt le_sup_right
      exact hne (h1.trans h2.symm)
    have hnorm := map_dvd Ideal.absNorm hprod_dvd
    rw [map_prod, show Ideal.span {(p : 𝓞 K)} = spanI (p : 𝓞 K) from rfl, absNorm_spanI,
      nrm_natCast, deg_eq] at hnorm
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hnorm
    have hge : p ^ S.card ≤ ∏ P ∈ S, P.absNorm := by
      calc p ^ S.card = ∏ _P ∈ S, p := by rw [prod_const]
        _ ≤ ∏ P ∈ S, P.absNorm := by
          refine Finset.prod_le_prod fun P hP => ?_
          have hPp := (mem_filter.mp hP).2
          have hd := map_dvd Ideal.absNorm ((mem_idealDivisors hp0).mp (mem_filter.mp hP).1)
          rw [show Ideal.span {(p : 𝓞 K)} = spanI (p : 𝓞 K) from rfl, absNorm_spanI,
            nrm_natCast] at hd
          have hPgt : 2 ≤ P.absNorm := two_le_absNorm_of_prime hPp
          obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hd
          have he1 : 1 ≤ e := by
            by_contra h0
            have : e = 0 := by omega
            subst this; rw [pow_zero] at he; omega
          rw [he]
          exact Nat.le_self_pow (by omega) p
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hge.trans hle)
  let f : Ideal (𝓞 K) → (S → Fin (k + 1)) := fun I P =>
    ⟨min k ((UniqueFactorizationMonoid.normalizedFactors I).count P.1), by omega⟩
  have hinj : Set.InjOn f (idealLayer K (p ^ k)) := by
    intro I hI J hJ heq
    obtain ⟨hI0, hIn⟩ := mem_idealLayer.mp hI
    obtain ⟨hJ0, hJn⟩ := mem_idealLayer.mp hJ
    have hmem_S (A : Ideal (𝓞 K)) (hA0 : A ≠ 0) (hAn : A.absNorm = p ^ k)
        (P : Ideal (𝓞 K)) (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors A) :
        P ∈ S ∧ (UniqueFactorizationMonoid.normalizedFactors A).count P ≤ k := by
      have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hPA : P ∣ A := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hPnorm : P.absNorm ∣ p ^ k := hAn ▸ map_dvd Ideal.absNorm hPA
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hPnorm
      have hPgt : 2 ≤ P.absNorm := two_le_absNorm_of_prime hPp
      have he1 : 1 ≤ e := by
        by_contra h0
        have : e = 0 := by omega
        subst this; rw [pow_zero] at he; omega
      have hPdvd : P ∣ Ideal.span {(p : 𝓞 K)} := by
        have hPmin : P ∣ Ideal.span {((p ^ e : ℕ) : 𝓞 K)} := by
          rw [← he]; exact absNorm_prime_dvd_of_dvd hPp (dvd_refl _)
        rw [Nat.cast_pow, ← Ideal.span_singleton_pow] at hPmin
        exact hPp.dvd_of_dvd_pow hPmin
      have hPS : P ∈ S := mem_filter.mpr ⟨(mem_idealDivisors hp0).mpr hPdvd, hPp⟩
      have hcnt : (UniqueFactorizationMonoid.normalizedFactors A).count P ≤ k := by
        have hpow_dvd : P ^ (UniqueFactorizationMonoid.normalizedFactors A).count P ∣ A := by
          have hsub : Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors A).count P) P ≤
              UniqueFactorizationMonoid.normalizedFactors A :=
            Multiset.le_iff_count.mpr fun Q => by
              by_cases hQ : Q = P
              · subst hQ; rw [Multiset.count_replicate_self]
              · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hQ)]; exact Nat.zero_le _
          have h1 := Multiset.prod_dvd_prod_of_le hsub
          rw [Multiset.prod_replicate] at h1
          exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hA0).dvd
        have hnd := map_dvd Ideal.absNorm hpow_dvd
        rw [map_pow, hAn] at hnd
        have hle := Nat.le_of_dvd (pow_pos hp.pos k) hnd
        have hpe : p ^ (UniqueFactorizationMonoid.normalizedFactors A).count P ≤
            P.absNorm ^ (UniqueFactorizationMonoid.normalizedFactors A).count P := by
          apply Nat.pow_le_pow_left
          rw [he]; exact Nat.le_self_pow (by omega) p
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hpe.trans hle)
      exact ⟨hPS, hcnt⟩
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I =
        UniqueFactorizationMonoid.normalizedFactors J := by
      ext P
      by_cases hPS : P ∈ S
      · have hval := congrArg Fin.val (congrFun heq ⟨P, hPS⟩)
        dsimp only [f] at hval
        have hI_le : (UniqueFactorizationMonoid.normalizedFactors I).count P ≤ k := by
          by_cases hm : P ∈ UniqueFactorizationMonoid.normalizedFactors I
          · exact (hmem_S I hI0 hIn P hm).2
          · rw [Multiset.count_eq_zero.mpr hm]; omega
        have hJ_le : (UniqueFactorizationMonoid.normalizedFactors J).count P ≤ k := by
          by_cases hm : P ∈ UniqueFactorizationMonoid.normalizedFactors J
          · exact (hmem_S J hJ0 hJn P hm).2
          · rw [Multiset.count_eq_zero.mpr hm]; omega
        rwa [min_eq_right hI_le, min_eq_right hJ_le] at hval
      · have hI0' : P ∉ UniqueFactorizationMonoid.normalizedFactors I :=
          fun hm => hPS (hmem_S I hI0 hIn P hm).1
        have hJ0' : P ∉ UniqueFactorizationMonoid.normalizedFactors J :=
          fun hm => hPS (hmem_S J hJ0 hJn P hm).1
        rw [Multiset.count_eq_zero.mpr hI0', Multiset.count_eq_zero.mpr hJ0']
    have hassoc : Associated I J := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hI0
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hJ0
      rw [hnf_eq] at h1
      exact h1.symm.trans h2
    exact dvd_antisymm hassoc.dvd hassoc.symm.dvd
  unfold qRepCount
  calc
    (idealLayer K (p ^ k)).card ≤ Fintype.card (S → Fin (k + 1)) := by
      have := Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
      simpa using this
    _ = (k + 1) ^ S.card := by simp
    _ ≤ (k + 1) ^ Module.finrank ℚ K := Nat.pow_le_pow_right (by omega) hScard

lemma repCount_divisors (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (n : ℕ) : qRepCount K n ≤ n.divisors.card ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [qRepCount, idealLayer_zero]
  | prime_pow p k hp =>
    rw [Nat.divisors_prime_pow hp, card_map, card_range, ← hK]
    exact qRepCount_prime_pow_le K hp k
  | coprime m n _ _ hc hm hn =>
    have he := qDirCoeff_mul_coprime (idealOne K) hc
    simp only [qDirCoeff_idealOne] at he
    have hmul : qRepCount K (m * n) = qRepCount K m * qRepCount K n := by exact_mod_cast he
    rw [hmul, hc.card_divisors_mul, mul_pow]
    exact Nat.mul_le_mul hm hn

lemma norm_Mu_layer (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) : ‖qMuCoeff ξ n‖ ≤ tau n ^ 2 := by
  refine (Ogp12DiagonalWeighted_aux.norm_qMuCoeff_le hξ n).trans ?_
  unfold tau
  exact_mod_cast repCount_divisors K hK n

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
