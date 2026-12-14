import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.Weyl1916PolynomialExponentialSumInequality

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardPureNorm

open NumberField Finset

variable (K : Type*) [Field K] [NumberField K]

theorem primes_above_card_le (p : Ideal ℤ) [p.IsPrime] :
    (p.primesOver (𝓞 K)).ncard ≤ Module.finrank ℚ K := by
  classical
  let := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) p).fintype
  calc
    _ = Fintype.card (p.primesOver (𝓞 K)) := (Set.fintypeCard_eq_ncard _).symm
    _ = ∑ _P : p.primesOver (𝓞 K), (1 : ℕ) := by simp
    _ ≤ ∑ P : p.primesOver (𝓞 K), P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
      exact Finset.sum_le_sum fun P _ => Nat.mul_pos (P.1.ramificationIdx_pos ℤ) (P.1.inertiaDeg_pos ℤ)
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
    _ = _ := NumberField.RingOfIntegers.rank K

private theorem rational_prime_le_sqrt (Y : ℕ) (P : Ideal (𝓞 K))
    (hP : P.IsPrime) (hnz : P ≠ ⊥) (hY : P.absNorm ≤ Y) (hnp : ¬P.absNorm.Prime) :
    (P.under ℤ).absNorm.Prime ∧ (P.under ℤ).absNorm ≤ Y.sqrt := by
  let p := (P.under ℤ).absNorm
  let : NeZero P := ⟨hnz⟩
  have hp : p.Prime := Nat.absNorm_under_prime P
  have hpower : p ^ P.inertiaDeg ℤ = P.absNorm := Ideal.pow_inertiaDeg p P
  have hf₀ := P.inertiaDeg_pos ℤ
  have hf₁ : P.inertiaDeg ℤ ≠ 1 := by
    intro h
    rw [h, pow_one] at hpower
    exact hnp (hpower ▸ hp)
  refine ⟨hp, Nat.le_sqrt'.mpr ?_⟩
  exact ((Nat.pow_le_pow_right hp.pos (show 2 ≤ P.inertiaDeg ℤ by omega)).trans_eq hpower).trans hY

theorem nonlinear_prime_ideals_card_le (Y : ℕ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime ∧ P.absNorm ≤ Y ∧ ¬P.absNorm.Prime) :
    S.card ≤ Module.finrank ℚ K * Y.sqrt := by
  classical
  let T := (Finset.Icc 1 Y.sqrt).filter Nat.Prime
  let below := fun P : Ideal (𝓞 K) => (P.under ℤ).absNorm
  have hmap : Set.MapsTo below (S : Set (Ideal (𝓞 K))) (T : Set ℕ) := by
    intro P hP
    obtain ⟨hnz, hp, hY, hnp⟩ := hS P hP
    obtain ⟨hpr, hbound⟩ := rational_prime_le_sqrt K Y P hp hnz hY hnp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hbound⟩,hpr⟩
  have hfiber (p : ℕ) (hp : p ∈ T) : (S.filter (fun P => below P = p)).card ≤ Module.finrank ℚ K := by
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpr : p.Prime := (mem_filter.mp hp).2
    let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hpr)
    have hsub : ((S.filter (fun P => below P = p) : Finset _) : Set (Ideal (𝓞 K))) ⊆ I.primesOver (𝓞 K) := by
      intro P hP
      obtain ⟨hPS, heq⟩ := Finset.mem_filter.mp hP
      refine ⟨(hS P hPS).2.1, ?_⟩
      unfold I
      rw [← heq]
      exact Int.liesOver_span_absNorm P
    exact (Set.ncard_coe_finset _).symm.trans_le ((Set.ncard_le_ncard hsub
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) I)).trans (primes_above_card_le K I))
  have hT : T.card ≤ Y.sqrt := by simpa [T] using Finset.card_filter_le (Finset.Icc 1 Y.sqrt) Nat.Prime
  calc
    S.card = ∑ p ∈ T, (S.filter (fun P => below P = p)).card := Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _p ∈ T, Module.finrank ℚ K := Finset.sum_le_sum hfiber
    _ = Module.finrank ℚ K * T.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hT

end MaynardPureNorm

namespace MaynardIdealDivisors

open NumberField Finset UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

private noncomputable def below (P : Ideal (𝓞 K)) : ℕ := (P.under ℤ).absNorm

private theorem fiber_le (S : Finset (Ideal (𝓞 K)))
    (h : ∀ P ∈ S, P.IsPrime) (p : ℕ) (hp : p.Prime) :
    (S.filter (fun P => below K P = p)).card ≤ Module.finrank ℚ K := by
  classical
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  let _ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hsub : (↑(S.filter (fun P => below K P = p)) : Set (Ideal (𝓞 K))) ⊆ J.primesOver (𝓞 K) := by
    intro P hP
    obtain ⟨hPS,he⟩ := mem_filter.mp hP
    refine ⟨h P hPS,?_⟩
    unfold J; rw [←he]
    exact Int.liesOver_span_absNorm P
  exact (Set.ncard_coe_finset _).symm.trans_le ((Set.ncard_le_ncard hsub
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) J)).trans (MaynardPureNorm.primes_above_card_le K J))

private theorem count_bound {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : P ∈ normalizedFactors I) :
    (normalizedFactors I).count P ≤ I.absNorm.factorization (below K P) := by
  classical
  have hp := prime_of_normalized_factor P hP
  let _ : NeZero P := ⟨hp.ne_zero⟩
  let _ : P.IsPrime := Ideal.isPrime_of_prime hp
  have hprime : (below K P).Prime := Nat.absNorm_under_prime P
  have hn : I.absNorm ≠ 0 := fun hn => hI (Ideal.absNorm_eq_zero_iff.mp hn)
  apply (hprime.pow_dvd_iff_le_factorization hn).mp
  have hrep : Multiset.replicate ((normalizedFactors I).count P) P ≤ normalizedFactors I :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hdiv := Multiset.prod_dvd_prod_of_le hrep
  rw [Multiset.prod_replicate, associated_iff_eq.mp (prod_normalizedFactors hI)] at hdiv
  have hnorm := map_dvd Ideal.absNorm hdiv
  rw [map_pow] at hnorm
  exact (pow_dvd_pow_of_dvd (Int.absNorm_under_dvd_absNorm P) _).trans hnorm

private theorem below_mem {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : P ∈ normalizedFactors I) :
    below K P ∈ I.absNorm.primeFactors := by
  let _ : NeZero P := ⟨(prime_of_normalized_factor P hP).ne_zero⟩
  let _ : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI).mp hP |>.1
  have hdiv : P ∣ I := Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff hI).mp hP).2
  exact Nat.mem_primeFactors.mpr ⟨Nat.absNorm_under_prime P,
    (Int.absNorm_under_dvd_absNorm P).trans (map_dvd Ideal.absNorm hdiv),
    fun hh => hI (Ideal.absNorm_eq_zero_iff.mp hh)⟩

theorem ideal_divisors_bound (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Nat.card {J : Ideal (𝓞 K) // J ∣ I} ≤ I.absNorm.divisors.card ^ Module.finrank ℚ K := by
  classical
  let S := (normalizedFactors I).toFinset
  let N := I.absNorm
  let Dv := {J : Ideal (𝓞 K) // J ∣ I}
  let B := fun p => N.factorization p + 1
  have hnon (J : Dv) : (J.1 : Ideal (𝓞 K)) ≠ 0 := by
    intro hj
    have h := J.2
    rw [hj,zero_dvd_iff] at h
    exact hI h
  have hle (J : Dv) : normalizedFactors J.1 ≤ normalizedFactors I :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (hnon J) hI).mp J.2
  let code : Dv → ((P : ↥S) → Fin (B (below K P.1))) := fun J P =>
    ⟨(normalizedFactors J.1).count P.1,
      Nat.lt_succ_of_le ((Multiset.count_le_of_le _ (hle J)).trans (count_bound K hI (Multiset.mem_toFinset.mp P.2)))⟩
  have hinj : Function.Injective code := by
    intro J L he
    apply Subtype.ext
    rw [←associated_iff_eq.mp (prod_normalizedFactors (hnon J)),←associated_iff_eq.mp (prod_normalizedFactors (hnon L))]
    congr 1
    apply Multiset.ext.mpr
    intro P
    by_cases hp : P ∈ S
    · exact congrArg Fin.val (congrFun he ⟨P,hp⟩)
    · have hJ : P ∉ normalizedFactors J.1 := fun h => hp (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hle J) h))
      have hL : P ∉ normalizedFactors L.1 := fun h => hp (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hle L) h))
      exact (Multiset.count_eq_zero_of_notMem hJ).trans (Multiset.count_eq_zero_of_notMem hL).symm
  have hmap (P : Ideal (𝓞 K)) (hp : P ∈ S) : below K P ∈ N.primeFactors :=
    below_mem K hI (Multiset.mem_toFinset.mp hp)
  have hprime (P : Ideal (𝓞 K)) (hp : P ∈ S) : P.IsPrime :=
    ((Ideal.mem_normalizedFactors_iff hI).mp (Multiset.mem_toFinset.mp hp)).1
  have hN : N ≠ 0 := fun hh => hI (Ideal.absNorm_eq_zero_iff.mp hh)
  calc
    _ ≤ Nat.card ((P : ↥S) → Fin (B (below K P.1))) := Nat.card_le_card_of_injective code hinj
    _ = ∏ P ∈ S, B (below K P) := by
      simp
      exact Finset.prod_attach S (fun P => B (below K P))
    _ = ∏ p ∈ N.primeFactors, (B p)^((S.filter (fun P => below K P = p)).card) := by
      rw [← Finset.prod_fiberwise_of_maps_to' hmap]
      simp
    _ ≤ ∏ p ∈ N.primeFactors, (B p)^(Module.finrank ℚ K) := by
      apply Finset.prod_le_prod
      intro p hp
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (fiber_le K S hprime p (Nat.prime_of_mem_primeFactors hp))
    _ = _ := by rw [Finset.prod_pow, Nat.card_divisors hN]

theorem ideal_divisors_finite (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : Finite {J : Ideal (𝓞 K) // J ∣ I} := by
  classical
  let _ : Fintype (Ideal (𝓞 K))ˣ := Fintype.ofSubsingleton 1
  let _ := UniqueFactorizationMonoid.fintypeSubtypeDvd I hI
  infer_instance

theorem ideal_divisors_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (Nat.card {J : Ideal (𝓞 K) // J ∣ I} : ℝ) ≤ C * (I.absNorm : ℝ)^ε := by
  let r := Module.finrank ℚ K
  have hr : 0 < r := Module.finrank_pos
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  let δ := ε / (r : ℝ)
  have hδ : 0 < δ := div_pos hε hrr
  obtain ⟨C,hC,hτ⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hδ
  refine ⟨C^r,pow_pos hC _,?_⟩
  intro I hI
  have hN : 0 < I.absNorm := Nat.pos_of_ne_zero (fun hh => hI (Ideal.absNorm_eq_zero_iff.mp hh))
  calc
    _ ≤ (I.absNorm.divisors.card : ℝ)^r := by exact_mod_cast ideal_divisors_bound K I hI
    _ ≤ (C*(I.absNorm : ℝ)^δ)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ _ hN) _
    _ = _ := by rw [mul_pow, ←Real.rpow_mul_natCast (Nat.cast_nonneg _), show δ*(r : ℝ)=ε from div_mul_cancel₀ _ hrr.ne']

end MaynardIdealDivisors
