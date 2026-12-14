import Mathlib

namespace Conjectures.Goldbach.Anon12Artin_aux.Different

open NumberField Module UniqueFactorizationMonoid
open scoped Pointwise

variable (K : Type) [Field K] [NumberField K]

def traceKernel (I : Ideal ℤ) : Ideal (𝓞 K) where
  toAddSubmonoid := {
    carrier := {x | ∀ y, Algebra.trace ℤ (𝓞 K) (x*y) ∈ I}
    zero_mem' := by simp, add_mem' := by
      intro x y hx hy z
      rw [add_mul,map_add]
      exact I.add_mem (hx z) (hy z) }
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul,mul_comm r,mul_assoc]
    exact hx (r*y)

lemma stable (I : Ideal ℤ) (σ : Gal(K/ℚ)) {x : 𝓞 K} (hx : x ∈ traceKernel K I) :
    σ • x ∈ traceKernel K I := by
  let emb := MulSemiringAction.toAlgEquiv ℤ (𝓞 K) σ
  intro y
  change Algebra.trace ℤ (𝓞 K) (emb x * y) ∈ I
  have he : emb x * y = emb (x * emb.symm y) := by rw [map_mul,emb.apply_symm_apply]
  rw [he,Algebra.trace_eq_of_algEquiv]
  exact hx _

lemma proper (I : Ideal ℤ) (hn : (finrank ℚ K : ℤ) ∉ I) : traceKernel K I ≠ ⊤ := by
  intro he
  have hone : 1 ∈ traceKernel K I := he.symm ▸ Submodule.mem_top
  have h := (show ∀ y, Algebra.trace ℤ (𝓞 K) (1*y) ∈ I from hone) 1
  have ht := Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) (1 : ℤ)
  rw [map_one,nsmul_one,RingOfIntegers.rank] at ht
  rw [one_mul,ht] at h
  exact hn h

variable [IsGalois ℚ K]

lemma different_limit (q a : ℕ) (hq : q.Prime) (ha : ¬ q^a ∣ finrank ℚ K)
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(q : ℤ)})] :
    ¬ (P ^ P.ramificationIdx ℤ)^a ∣ differentIdeal ℤ (𝓞 K) := by
  classical
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : Fact q.Prime := ⟨hq⟩
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)
  have hm : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  obtain ⟨Q,hcop,hfact⟩ := Ideal.eq_prime_pow_mul_coprime hm P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hm] at hfact
  have hmul : (P ^ P.ramificationIdx ℤ)^a * Q^a = (p^a).map (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.map_pow,hfact,mul_pow]
  have hn : (finrank ℚ K : ℤ) ∉ p^a := by
    unfold p
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact_mod_cast ha
  intro hdiv
  have hle : Q^a ≤ traceKernel K (p^a) := by
    intro x hx y
    by_contra hnot
    have ht : Algebra.intTrace ℤ (𝓞 K) (x*y) ∉ p^a := by
      rw [Algebra.intTrace_eq_trace]
      exact hnot
    exact not_dvd_differentIdeal_of_intTrace_notMem ℤ _ _ hmul (x*y)
      ((Q^a).mul_mem_right y hx) ht hdiv
  obtain ⟨M,hmax,hsub⟩ := Ideal.exists_le_maximal _ (proper K _ hn)
  have hqm : Q ≤ M := Ideal.IsPrime.le_of_pow_le (hle.trans hsub)
  have hqmem : (algebraMap ℤ (𝓞 K)) (q : ℤ) ∈ M := by
    have hle' : p.map (algebraMap ℤ (𝓞 K)) ≤ M := hfact.trans_le (Ideal.mul_le_right.trans hqm)
    exact hle' (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _)))
  have : M.LiesOver p := (Ideal.liesOver_span_iff hmax.isPrime.ne_top
    (Nat.prime_iff_prime_int.mp hq)).mpr hqmem
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P M Gal(K/ℚ)
  have hP : traceKernel K (p^a) ≤ P := by
    intro x hx
    apply (Ideal.smul_mem_pointwise_smul_iff (a := σ)).mp
    rw [hσ]
    exact hsub (stable K _ σ hx)
  have hQP : Q ≤ P := Ideal.IsPrime.le_of_pow_le (hle.trans hP)
  rw [sup_eq_left.mpr hQP] at hcop
  exact (inferInstance : P.IsPrime).ne_top hcop

lemma different_support (c : ℕ) (hc : 0 < c)
    (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr K → q ∣ c) :
    differentIdeal ℤ (𝓞 K) ∣ (Ideal.span {(c : 𝓞 K)}) ^ finrank ℚ K := by
  classical
  let D := differentIdeal ℤ (𝓞 K)
  let J := Ideal.span {(c : 𝓞 K)}
  let n := finrank ℚ K
  have hD : D ≠ 0 := differentIdeal_ne_bot
  have hJ : J ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hc.ne')
  apply (dvd_iff_normalizedFactors_le_normalizedFactors hD (pow_ne_zero n hJ)).mpr
  apply Multiset.le_iff_count.mpr
  intro P
  by_cases hmem : P ∈ normalizedFactors D
  · have hprime : Prime P := prime_of_normalized_factor P hmem
    have : P.IsPrime := Ideal.isPrime_of_prime hprime
    have : P.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
    obtain ⟨q,f,hf,hqP,hq,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hmem))
    unfold D at hnorm
    rw [hN,NumberField.absNorm_differentIdeal K (𝓞 K)] at hnorm
    have hqc := hs q hq (Int.natAbs_dvd_natAbs.mp ((dvd_pow_self q hf.ne').trans hnorm))
    let p := Ideal.span {(q : ℤ)}
    have : Fact q.Prime := ⟨hq⟩
    have : P.LiesOver p := (Ideal.liesOver_span_iff (inferInstance : P.IsPrime).ne_top
      (Nat.prime_iff_prime_int.mp hq)).mpr (by simpa only [map_natCast] using hqP)
    have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)
    have hm : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
    have hle : p.map (algebraMap ℤ (𝓞 K)) ∣ J := by
      unfold p J
      rw [Ideal.dvd_iff_le,Ideal.map_span,Set.image_singleton,map_natCast]
      exact Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast hqc)
    have hcount := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero n hm) (pow_ne_zero n hJ)).mp
        (pow_dvd_pow_of_dvd hle n)) P
    refine le_trans ?_ hcount
    rw [normalizedFactors_pow, Multiset.count_nsmul,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hm, Nat.mul_comm]
    have hnot : ¬ q^n ∣ n := Nat.not_dvd_of_pos_of_lt finrank_pos
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hq.two_le _))
    apply le_of_not_ge
    intro hbad
    apply different_limit K q n hq hnot P
    rw [← pow_mul]
    obtain ⟨Q,_,hQ⟩ := Ideal.eq_prime_pow_mul_coprime hD P
    exact (pow_dvd_pow P hbad).trans ⟨Q,hQ⟩
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact Nat.zero_le _

lemma discr_support (c : ℕ) (hc : 0 < c)
    (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr K → q ∣ c) :
    (discr K).natAbs ≤ (c ^ finrank ℚ K) ^ finrank ℚ K := by
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (different_support K c hc hs))
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), map_pow, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hnorm
  exact Nat.le_of_dvd (by positivity) hnorm

end Conjectures.Goldbach.Anon12Artin_aux.Different
