import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229

/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
The action and invariant-ring arguments are adapted from OpenAI/math,
https://github.com/OpenAI/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
as ported in
Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2,
OAI/NumberTheory/Transcendence/Arith/RingOfIntegers.lean and
OAI/NumberTheory/Transcendence/Arith/Place/Unramified.lean.
The prime above the given ideal is obtained
directly by going up, and the congruence is stated in the residue ring below.
-/

namespace CubicUncond

open NumberField

theorem exists_frob (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ∃ Q : Ideal (NumberField.RingOfIntegers L), Q.IsPrime ∧
      Q.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) =
        v.asIdeal ∧
      ∃ σ : L ≃ₐ[K] L, ∀ x : NumberField.RingOfIntegers L,
        σ • x - x ^ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) ∈ Q := by
  obtain ⟨Q, _, hQ, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    v.asIdeal (⊥ : Ideal (𝓞 L)) (by rw [Ideal.under_bot]; exact bot_le)
  have hne : Q ≠ ⊥ := by
    intro he
    rw [he, Ideal.under_bot] at hcomap
    exact v.ne_bot hcomap.symm
  let : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
  let : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) := ⟨fun g a x => by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]⟩
  let invariant := Algebra.isInvariant_of_isGalois (𝓞 K) K L (𝓞 L)
  let : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply (𝓞 K) g b).trans
        (congrArg (fun z : 𝓞 L => (z : L)) (hb g))⟩
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  refine ⟨Q, hQ, hcomap, σ, fun x => ?_⟩
  rw [← hcomap]
  exact hσ x

end CubicUncond

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from alexivy for Goldbach-Proofs, distributed under the Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74f874a9df17a7f0a7f4c67391967b03e6c8456f

# Action of arithmetic Frobenius on cyclotomic roots

The argument in §6 of the proof of `exists_entire_nonvanishing_artin_twist` in
`Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ArtinNonvanishing`,
by alexivy is isolated as an algebraic lemma
for any Frobenius lift, independently of the construction of an L-function.
-/

namespace CubicUncond

open AlpogeCubic229
open scoped BigOperators Classical NumberField Polynomial Topology

noncomputable section

/-- At a prime away from the modulus, inertia fixes the cyclotomic generator
and an arithmetic Frobenius lift raises it to the norm of the prime. -/
theorem good_frob_spec (K : Type) [Field K] [NumberField K] (q : ℕ) [NeZero q]
    [NeZero (q : K)] (hirr : Irreducible (Polynomial.cyclotomic q K))
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (Q : Ideal (NumberField.RingOfIntegers (CyclotomicField q K)))
    (hQ : Q.comap (algebraMap (NumberField.RingOfIntegers K)
      (NumberField.RingOfIntegers (CyclotomicField q K))) = v.asIdeal)
    (σ : CyclotomicField q K ≃ₐ[K] CyclotomicField q K)
    (hσ : ∀ x : NumberField.RingOfIntegers (CyclotomicField q K),
      σ • x - x ^ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) ∈ Q)
    (hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) q) :
    let e_gal := IsCyclotomicExtension.autEquivPow (CyclotomicField q K) hirr
    (∀ τ ∈ Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K), e_gal τ = 1) ∧
      (e_gal σ : ZMod q) = (Ideal.absNorm v.asIdeal : ZMod q) := by
  intro e_gal
  let ζL : CyclotomicField q K := IsCyclotomicExtension.zeta q K (CyclotomicField q K)
  have hζ_prim : IsPrimitiveRoot ζL q := IsCyclotomicExtension.zeta_spec q K (CyclotomicField q K)
  have hζ_int_Z : IsIntegral ℤ ζL := hζ_prim.isIntegral (NeZero.pos q)
  let ζO : NumberField.RingOfIntegers (CyclotomicField q K) := ⟨ζL, hζ_int_Z⟩
  have hζO_pow : ζO ^ q = 1 := by
    apply Subtype.ext
    change (ζL ^ q : CyclotomicField q K) = 1
    exact hζ_prim.pow_eq_one
  have hζ_inj : ∀ a b : ℕ, ζO ^ a - ζO ^ b ∈ Q → (a : ZMod q) = (b : ZMod q) := by
    intro a b hab
    by_contra hne
    have hmod : ∀ n : ℕ, ζO ^ n = ζO ^ (n % q) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hζO_pow, one_pow, one_mul]
    rw [hmod a, hmod b] at hab
    set r1 := a % q
    set r2 := b % q
    have hr1 : r1 < q := Nat.mod_lt a (NeZero.pos q)
    have hr2 : r2 < q := Nat.mod_lt b (NeZero.pos q)
    have hr_ne : r1 ≠ r2 := by
      intro h; apply hne; rw [ZMod.natCast_eq_natCast_iff]; exact h
    have hpoly := X_pow_sub_one_eq_prod_range (NeZero.pos q) hζ_prim
    have hderiv := congrArg Polynomial.derivative hpoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_prod_finset] at hderiv
    have heval := congrArg (Polynomial.eval (ζL ^ r1)) hderiv
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Polynomial.coe_evalRingHom, map_sum] at heval
    simp only [Polynomial.coe_evalRingHom] at heval
    have hsum_single : (∑ i ∈ Finset.range q,
        Polynomial.eval (ζL ^ r1) ((∏ j ∈ (Finset.range q).erase i,
          (Polynomial.X - Polynomial.C (ζL ^ j))) *
            Polynomial.derivative (Polynomial.X - Polynomial.C (ζL ^ i)))) =
        ∏ j ∈ (Finset.range q).erase r1, (ζL ^ r1 - ζL ^ j) := by
      rw [Finset.sum_eq_single r1]
      · rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j _ => by simp
      · intro i _ hne_i
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hzero : (∏ j ∈ (Finset.range q).erase i, Polynomial.eval (ζL ^ r1) (Polynomial.X - Polynomial.C (ζL ^ j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_range.mpr hr1⟩) (by simp)
        rw [hzero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr1) hnot
    rw [hsum_single] at heval
    have hq_mem_Q : (q : NumberField.RingOfIntegers (CyclotomicField q K)) * (ζO ^ r1) ^ (q - 1) ∈ Q := by
      have hlift : (q : NumberField.RingOfIntegers (CyclotomicField q K)) * (ζO ^ r1) ^ (q - 1) =
          ∏ j ∈ (Finset.range q).erase r1, (ζO ^ r1 - ζO ^ j) := by
        apply FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers (CyclotomicField q K))
          (CyclotomicField q K)
        simp only [map_mul, map_natCast, map_pow, map_prod, map_sub]
        exact heval
      rw [hlift]
      have hr2_mem : r2 ∈ (Finset.range q).erase r1 :=
        Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_range.mpr hr2⟩
      rw [← Finset.mul_prod_erase _ _ hr2_mem]
      exact Q.mul_mem_right _ hab
    have hq_in_Q : (q : NumberField.RingOfIntegers (CyclotomicField q K)) ∈ Q := by
      have hmul := Q.mul_mem_right (ζO ^ r1) hq_mem_Q
      have hpow_q : ((ζO ^ r1) ^ (q - 1)) * (ζO ^ r1) = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le), ← pow_mul, mul_comm, pow_mul,
          hζO_pow, one_pow]
      simpa [mul_assoc, hpow_q] using hmul
    have hq_in_v : (q : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
      rw [← hQ, Ideal.mem_comap, map_natCast]
      exact hq_in_Q
    have hdvd_v : v.asIdeal ∣ Ideal.span {(q : NumberField.RingOfIntegers K)} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hq_in_v)
    have hdvd_norm : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {(q : NumberField.RingOfIntegers K)}) := by
      obtain ⟨J, hJ⟩ := hdvd_v
      rw [hJ, map_mul]; exact dvd_mul_right _ _
    have habs_q : Ideal.absNorm (Ideal.span {(q : NumberField.RingOfIntegers K)}) =
        q ^ Module.finrank ℚ K := by
      rw [Ideal.absNorm_span_singleton]
      have hnormQ : Algebra.norm ℚ ((q : ℕ) : K) = ((q : ℚ) ^ Module.finrank ℚ K) := by
        simpa using Algebra.norm_algebraMap (R := ℚ) (S := K) ((q : ℕ) : ℚ)
      have hnormZ : Algebra.norm ℤ (q : NumberField.RingOfIntegers K) = (q : ℤ) ^ Module.finrank ℚ K := by
        have h1 : ((Algebra.norm ℤ (q : NumberField.RingOfIntegers K) : ℤ) : ℚ) =
            Algebra.norm ℚ ((q : ℕ) : K) :=
          Algebra.coe_norm_int (K := K) (q : NumberField.RingOfIntegers K)
        rw [hnormQ] at h1
        exact_mod_cast h1
      rw [hnormZ, Int.natAbs_pow, Int.natAbs_natCast]
    rw [habs_q] at hdvd_norm
    have hcop_pow : Nat.Coprime (Ideal.absNorm v.asIdeal) (q ^ Module.finrank ℚ K) :=
      hcop.pow_right _
    have h1 : Ideal.absNorm v.asIdeal = 1 :=
      Nat.eq_one_of_dvd_one (hcop_pow ▸ Nat.dvd_gcd dvd_rfl hdvd_norm)
    have h2 := two_le_absNorm_heightOne K v
    omega
  have hinert_triv : ∀ τ ∈ Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K),
      e_gal τ = 1 := by
    intro τ hτ
    have hτ_mem : τ • ζO - ζO ∈ Q := (Ideal.mem_inertia.mp hτ) ζO
    have hτ_pow : τ • ζO = ζO ^ (e_gal τ : ZMod q).val := by
      apply Subtype.ext
      change τ ζL = ζL ^ (e_gal τ : ZMod q).val
      exact IsCyclotomicExtension.autEquivPow_spec (CyclotomicField q K) hirr τ
    rw [hτ_pow] at hτ_mem
    have h1 : ((e_gal τ : ZMod q).val : ZMod q) = ((1 : ℕ) : ZMod q) := by
      simpa using hζ_inj (e_gal τ : ZMod q).val 1 (by simpa using hτ_mem)
    have heq1 : e_gal τ = 1 := Units.ext (by simpa [ZMod.natCast_zmod_val] using h1)
    exact heq1
  have hσ_val : (e_gal σ : ZMod q) = (Ideal.absNorm v.asIdeal : ZMod q) := by
    have hσ_mem : σ • ζO - ζO ^ (Ideal.absNorm v.asIdeal) ∈ Q := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hσ ζO
    have hσ_pow : σ • ζO = ζO ^ (e_gal σ : ZMod q).val := by
      apply Subtype.ext
      change σ ζL = ζL ^ (e_gal σ : ZMod q).val
      exact IsCyclotomicExtension.autEquivPow_spec (CyclotomicField q K) hirr σ
    rw [hσ_pow] at hσ_mem
    have h1 := hζ_inj (e_gal σ : ZMod q).val (Ideal.absNorm v.asIdeal) hσ_mem
    simpa [ZMod.natCast_zmod_val] using h1
  exact ⟨hinert_triv, hσ_val⟩

end
end CubicUncond

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from alexivy for Goldbach-Proofs, distributed under the Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74f874a9df17a7f0a7f4c67391967b03e6c8456f

# Product of norm twists, with all primes over the modulus deleted

The grouping by fibres and Galois group cardinality calculation adapt §4 of
`exists_entire_nonvanishing_artin_twist` in
`Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ArtinNonvanishing`,
by alexivy. We work with Dirichlet characters themselves, and compare
imprimitive Euler factors on both sides.
-/

namespace CubicUncond

open AlpogeCubic229
open scoped BigOperators Classical NumberField Polynomial Topology

noncomputable section

/-- If the cyclotomic polynomial stays irreducible over `K`, multiplying all
norm twists over `K` gives the principal twist over its cyclotomic extension. -/
theorem cyclotomic_euler_product (K : Type) [Field K] [NumberField K]
    (q : ℕ) [NeZero q] (hirr : Irreducible (Polynomial.cyclotomic q K))
    (s : ℂ) (L : DirichletCharacter ℂ q → ℂ) (Z : ℂ)
    (hL : ∀ χ : DirichletCharacter ℂ q, HasProd
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        (1 - χ (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (L χ))
    (hZ : HasProd
      (fun w : IsDedekindDomain.HeightOneSpectrum
          (NumberField.RingOfIntegers (CyclotomicField q K)) =>
        (1 - (1 : DirichletCharacter ℂ q) (Ideal.absNorm w.asIdeal) *
          (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹) Z) :
    letI : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
    (∏ χ : DirichletCharacter ℂ q, L χ) = Z := by
  let : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  have : NeZero (q : K) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  have : IsGalois K (CyclotomicField q K) :=
    IsCyclotomicExtension.isGalois {q} K (CyclotomicField q K)
  let e_gal : (CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ≃* (ZMod q)ˣ :=
    IsCyclotomicExtension.autEquivPow (CyclotomicField q K) hirr
  let : Fintype ((ZMod q)ˣ →* ℂˣ) := Fintype.ofFinite _
  -- Every subgroup of Gal(CyclotomicField q K / K) is normal because Gal ≃* (ZMod q)ˣ is abelian
  have hgal_normal : ∀ H : Subgroup (CyclotomicField q K ≃ₐ[K] CyclotomicField q K), H.Normal := by
    intro H
    refine ⟨fun n hn g => ?_⟩
    have hcomm : g * n * g⁻¹ = n := by
      apply e_gal.injective
      rw [map_mul, map_mul, map_inv, mul_comm (e_gal g) (e_gal n), mul_assoc, mul_inv_cancel, mul_one]
    rwa [hcomm]
  have hLHS : HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      ∏ χ : DirichletCharacter ℂ q,
        (1 - χ (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (∏ χ : DirichletCharacter ℂ q, L χ) :=
    hasProd_prod fun χ _ => hL χ
  let π : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q K)) →
      IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) := fun w =>
    ⟨w.asIdeal.comap (algebraMap (NumberField.RingOfIntegers K)
        (NumberField.RingOfIntegers (CyclotomicField q K))),
      Ideal.IsPrime.comap _, by
        intro h0
        have hbot : w.asIdeal = ⊥ :=
          Ideal.eq_bot_of_under_eq_bot (R := NumberField.RingOfIntegers K) h0
        exact w.ne_bot hbot⟩
  have hfib_fin : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      Set.Finite {w : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers (CyclotomicField q K)) | π w = v} := by
    intro v
    have hfin : (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).Finite :=
      Algebra.QuasiFinite.finite_primesOver v.asIdeal
    refine Set.Finite.of_finite_image (f := fun w => w.asIdeal) ?_
      (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)
    refine hfin.subset ?_
    rintro P ⟨w, hw, rfl⟩
    exact ⟨w.isPrime, ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw).symm⟩⟩
  let fiber : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) →
      Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q K))) :=
    fun v => (hfib_fin v).toFinset
  have hRHS := hasProd_of_finite_fibers π fiber (fun _ _ => Set.Finite.mem_toFinset _) hZ
  refine hLHS.unique (hRHS.congr_fun ?_)
  intro v
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  congr 1
  have hcop_iff : ∀ w ∈ fiber v,
      Nat.Coprime (Ideal.absNorm w.asIdeal) q ↔ Nat.Coprime (Ideal.absNorm v.asIdeal) q := by
    intro w hw
    have hwv : π w = v := (Set.Finite.mem_toFinset _).mp hw
    have : w.asIdeal.IsPrime := w.isPrime
    have : w.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hwv).symm⟩
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.coprime_pow_left_iff (w.asIdeal.inertiaDeg_pos (NumberField.RingOfIntegers K))]
  by_cases hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) q
  case neg =>
    -- At these primes all the factors on both sides have been deleted.
    have hvan : ∀ (n : ℕ), ¬ n.Coprime q → ∀ χ : DirichletCharacter ℂ q, χ n = 0 := by
      intro n hn χ
      exact χ.map_nonunit (by rw [ZMod.isUnit_iff_coprime]; exact hn)
    have hbad := hvan _ hcop
    simp only [hbad, zero_mul, sub_zero, Finset.prod_const_one]
    symm
    refine Finset.prod_eq_one fun w hw => ?_
    rw [hvan _ (mt (hcop_iff w hw).mp hcop) 1, zero_mul, sub_zero]
  -- At a good prime the local character product is (1 - z^f)^g.
  have hunit : ∀ w ∈ fiber v, (1 : DirichletCharacter ℂ q) (Ideal.absNorm w.asIdeal) = 1 :=
    fun w hw => MulChar.one_apply
      ((ZMod.isUnit_iff_coprime _ _).mpr ((hcop_iff w hw).mpr hcop))
  obtain ⟨Q, hQ_prime, hQ_over, σ, hσ⟩ := exists_frob K (CyclotomicField q K) v
  obtain ⟨hI, hσ_val⟩ := good_frob_spec K q hirr v Q hQ_over σ hσ hcop
  let I_A : Subgroup (ZMod q)ˣ :=
    (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).map e_gal.toMonoidHom
  let σ_A : (ZMod q)ˣ := e_gal σ
  have hP_rewrite :
      (∏ χ : DirichletCharacter ℂ q,
        (1 - χ (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      ∏ ψ : (ZMod q)ˣ →* ℂˣ, if ∀ u ∈ I_A, ψ u = 1 then
        1 - (ψ σ_A : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1 := by
    refine Fintype.prod_equiv MulChar.equivToUnitHom _ _ fun χ => ?_
    have hfix : ∀ u ∈ I_A, MulChar.equivToUnitHom χ u = 1 := by
      rintro _ ⟨τ, hτ, rfl⟩
      change MulChar.equivToUnitHom χ (e_gal τ) = 1
      rw [show e_gal τ = 1 from hI τ hτ, map_one]
    rw [ite_eq_left hfix, MulChar.coe_equivToUnitHom,
      show (σ_A : ZMod q) = (Ideal.absNorm v.asIdeal : ZMod q) from hσ_val]
  rw [hP_rewrite]
  rw [prod_abelian_local_factors I_A σ_A ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))]
  have : Q.IsPrime := hQ_prime
  have : Q.LiesOver v.asIdeal := ⟨hQ_over.symm⟩
  have : (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).Normal :=
    hgal_normal _
  let eqvQ : ((CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ⧸
      Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) ≃* ((ZMod q)ˣ ⧸ I_A) :=
    QuotientGroup.congr (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) I_A e_gal rfl
  have hord_eq : orderOf (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A) =
      Q.inertiaDeg (NumberField.RingOfIntegers K) := by
    have h1 : (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A) = eqvQ (QuotientGroup.mk σ) := rfl
    rw [h1, MulEquiv.orderOf_eq]
    exact orderOf_frob_mod_inertia v Q hQ_prime hQ_over σ hσ
  have hfund : (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard *
      Nat.card (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) *
      Q.inertiaDeg (NumberField.RingOfIntegers K) =
      Nat.card (CyclotomicField q K ≃ₐ[K] CyclotomicField q K) :=
    Ideal.ncard_primesOver_mul_card_inertia_mul_finrank
      (G := CyclotomicField q K ≃ₐ[K] CyclotomicField q K) v.asIdeal Q
  have hcard_Q : Nat.card ((ZMod q)ˣ ⧸ I_A) =
      (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard *
        Q.inertiaDeg (NumberField.RingOfIntegers K) := by
    have h1 : Nat.card ((ZMod q)ˣ ⧸ I_A) =
        Nat.card ((CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ⧸
          Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) :=
      (Nat.card_congr eqvQ.toEquiv).symm
    have h2 := (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).card_eq_card_quotient_mul_card_subgroup
    have hI_pos : 0 < Nat.card (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) :=
      Nat.card_pos
    rw [h1]
    have hmul : Nat.card ((CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ⧸
          Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) *
        Nat.card (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) =
        ((v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard *
          Q.inertiaDeg (NumberField.RingOfIntegers K)) *
        Nat.card (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) := by
      rw [← h2, ← hfund]; ring
    exact Nat.eq_of_mul_eq_mul_right hI_pos hmul
  have hf_pos : 0 < Q.inertiaDeg (NumberField.RingOfIntegers K) := by
    let : Fintype ((ZMod q)ˣ ⧸ I_A) := Fintype.ofFinite _
    rw [← hord_eq]; exact orderOf_pos (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A)
  have hg_eq : Nat.card ((ZMod q)ˣ ⧸ I_A) / orderOf (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A) =
      (fiber v).card := by
    rw [hord_eq, hcard_Q, Nat.mul_div_cancel _ hf_pos]
    have hset : (fiber v : Set (IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers (CyclotomicField q K)))) = {w | π w = v} :=
      Set.Finite.coe_toFinset _
    have hbij_card : (fiber v).card =
        (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard := by
      rw [← Set.ncard_coe_finset, hset]
      have himg : IsDedekindDomain.HeightOneSpectrum.asIdeal '' {w | π w = v} =
          v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K)) := by
        ext P
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.isPrime, ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw).symm⟩⟩
        · rintro ⟨hP_prime, hP_over⟩
          have halg_inj : Function.Injective (algebraMap (NumberField.RingOfIntegers K)
              (NumberField.RingOfIntegers (CyclotomicField q K))) :=
            fun x y h => Subtype.ext ((algebraMap K (CyclotomicField q K)).injective (congrArg Subtype.val h))
          have hP_ne_bot : P ≠ ⊥ := by
            intro hbot
            apply v.ne_bot
            rw [hP_over.over, hbot]
            exact Ideal.comap_bot_of_injective _ halg_inj
          refine ⟨⟨P, hP_prime, hP_ne_bot⟩, ?_, rfl⟩
          apply IsDedekindDomain.HeightOneSpectrum.ext
          exact hP_over.over.symm
      rw [← himg]
      exact (Set.ncard_image_of_injective _ IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).symm
    exact hbij_card.symm
  rw [hg_eq, hord_eq]
  have hterm : ∀ w ∈ fiber v,
      (1 - (1 : DirichletCharacter ℂ q) (Ideal.absNorm w.asIdeal) *
        (Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) =
        (1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ Q.inertiaDeg (NumberField.RingOfIntegers K)) := by
    intro w hw
    have hwv : π w = v := (Set.Finite.mem_toFinset _).mp hw
    have : w.asIdeal.IsPrime := w.isPrime
    have : w.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hwv).symm⟩
    have hf_eq : w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) =
        Q.inertiaDeg (NumberField.RingOfIntegers K) := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg (G := CyclotomicField q K ≃ₐ[K] CyclotomicField q K)
          v.asIdeal w.asIdeal,
        Ideal.inertiaDegIn_eq_inertiaDeg (G := CyclotomicField q K ≃ₐ[K] CyclotomicField q K)
          v.asIdeal Q]
    have habs : Ideal.absNorm w.asIdeal =
        (Ideal.absNorm v.asIdeal) ^ Q.inertiaDeg (NumberField.RingOfIntegers K) := by
      rw [← hf_eq]; exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
    rw [hunit w hw, one_mul, habs]
    congr 1
    have hpow_cp : ∀ k : ℕ, (((Ideal.absNorm v.asIdeal) ^ k : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast, ih]
    exact hpow_cp _
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

end
end CubicUncond

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from alexivy for Goldbach-Proofs, distributed under the Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74f874a9df17a7f0a7f4c67391967b03e6c8456f

# Zero-free norm twists from ERH alone

The finite correction and its holomorphicity argument adapt `LK_star_one_ne_zero`
in `Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ArtinNonvanishing`.
Here we apply that argument to the product of the whole family. Only the
already established continuation on `2 / 3 < s.re` is needed.
-/

namespace CubicUncond

open AlpogeCubic229
open scoped BigOperators Classical NumberField Polynomial Topology

noncomputable section

/-- On the half-plane of continuation, the product of the regularized twists
is the pole-removed zeta function of the cyclotomic extension times finitely
many nonzero correction factors. In particular, each twist is zero-free there. -/
theorem regularized_twist_ne_zero (K : Type) [Field K] [NumberField K]
    (q : ℕ) [NeZero q] (hirr : Irreducible (Polynomial.cyclotomic q K))
    (L F : DirichletCharacter ℂ q → ℂ → ℂ)
    (hL : ∀ (χ : DirichletCharacter ℂ q) (w : ℂ), 1 < w.re → HasProd
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        (1 - χ (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))⁻¹) (L χ w))
    (hF : ∀ χ, DifferentiableOn ℂ (F χ) {s : ℂ | 2 / 3 < s.re})
    (hreg : ∀ (χ : DirichletCharacter ℂ q) (w : ℂ), 1 < w.re →
      F χ w = (if χ = 1 then w - 1 else 1) * L χ w)
    (χ : DirichletCharacter ℂ q) (hERH : ERHHyp) {s : ℂ} (hs : 2 / 3 < s.re) :
    F χ s ≠ 0 := by
  let : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  obtain ⟨Z, S_bad, hZ_diff, hZ_ne0, hprod, hZ_eq⟩ :=
    principal_euler_factor_identity (CyclotomicField q K) q hERH
  let G : ℂ → ℂ := fun s => Z s * ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 2 / 3 < s.re} :=
    hZ_diff.differentiableOn.mul (differentiableOn_finset_prod S_bad _ _ fun v _ => by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOne (CyclotomicField q K) v; omega)
      exact ((differentiable_const 1).sub fun w =>
        ((hasDerivAt_id w).neg.const_cpow (Or.inl hne)).differentiableAt).differentiableOn)
  have hprod_diff : DifferentiableOn ℂ (fun w => ∏ ψ, F ψ w) {w : ℂ | 2 / 3 < w.re} :=
    differentiableOn_finset_prod Finset.univ F _ (fun ψ _ => hF ψ)
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → (∏ ψ, F ψ w) = G w := by
    intro w hw
    have hχ := cyclotomic_euler_product K q hirr w (fun ψ => L ψ w) _
      (fun ψ => hL ψ w hw) (hprod w hw)
    have hp : (∏ ψ : DirichletCharacter ℂ q, if ψ = 1 then w - 1 else 1) = w - 1 :=
      Fintype.prod_ite_eq' (1 : DirichletCharacter ℂ q) (fun _ => w - 1)
    dsimp only [G]
    rw [Finset.prod_congr rfl (fun ψ (_ : ψ ∈ Finset.univ) => hreg ψ w hw),
      Finset.prod_mul_distrib, hp, hχ, hZ_eq w hw, mul_assoc]
  have heq := eqOn_halfPlane_of_eq_re_gt_one hprod_diff hG_diff heq_gt1 s hs
  suffices hnonzero : (∏ ψ, F ψ s) ≠ 0 from
    Finset.prod_ne_zero_iff.mp hnonzero χ (Finset.mem_univ χ)
  rw [heq]
  refine mul_ne_zero (hZ_ne0 s (by linarith)) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne (CyclotomicField q K) v))
  have hge2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOne (CyclotomicField q K) v
  have hlt1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hpos (-s), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  intro h0
  have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  linarith

/-- The cubic norm twists are zero-free throughout the half-plane of continuation. -/
theorem FK_hol_ne_zero (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (hERH : ERHHyp) {s : ℂ} (hs : (2 / 3 : ℝ) < s.re) :
    FK_hol q chi s ≠ 0 := by
  refine regularized_twist_ne_zero K229 q (irreducible_cyclotomic_K229 q)
    (fun ψ => LSeries (aK_chi q ψ)) (FK_hol q)
    (fun ψ _ hw => hasProd_LSeries_aK_chi ψ hw)
    (differentiableOn_FK_hol q) ?_ chi hERH hs
  intro ψ w hw
  unfold FK_hol
  split_ifs with h
  · exact LK_star_eq_mul_LSeries q ψ hw
  · rw [one_mul, LK_ext_eq_LSeries h hw]

/-- The rational twists are zero-free throughout the half-plane of continuation. -/
theorem Frat_hol_ne_zero (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (hERH : ERHHyp) {s : ℂ} (hs : (2 / 3 : ℝ) < s.re) :
    Frat_hol q chi s ≠ 0 := by
  refine regularized_twist_ne_zero ℚ q (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
    (fun ψ => LSeries (aRat_chi q ψ)) (Frat_hol q)
    (fun ψ _ hw => hasProd_LSeries_aRat_chi ψ hw)
    (differentiableOn_Frat_hol q) ?_ chi hERH hs
  intro ψ w hw
  unfold Frat_hol
  split_ifs with h
  · exact Lrat_star_eq_mul_LSeries q ψ hw
  · rw [one_mul, Lrat_ext_eq_LSeries h hw]

end
end CubicUncond
