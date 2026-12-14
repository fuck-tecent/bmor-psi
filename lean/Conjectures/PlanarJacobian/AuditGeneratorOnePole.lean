import Conjectures.PlanarJacobian.AuditGeneratorOnePole.FibrePrimes
import Conjectures.PlanarJacobian.HamiltonianCoordinateIterateTest

/- The auxiliary modules adapt the local and valuation arguments of
Daniil Kiselev, https://doi.org/10.5281/zenodo.24946576, sections 2 and 5.
Here we use local nilpotence in place of denominator descent for the inverse.
No assertion about the regularity of t on the entire plane is needed. -/

namespace PJOnePole
open Polynomial

variable {k : Type*} [Field k]

-- A representation in K[t] need not have its coefficients in k[P].
-- Differentiation takes place in the fraction field, but each iterate is in A.
private theorem killed_of_representation (P : Poly2 k) (t : FunField k)
    (H : (baseField P)[X]) (hH : H.natDegree = 0)
    (step : ∀ (z : Poly2 k) (r : (baseField P)[X]),
      algebraMap (Poly2 k) (FunField k) z = aeval t r →
      algebraMap (Poly2 k) (FunField k) (jac P z) = aeval t (derivative r * H))
    (z : Poly2 k) (r : (baseField P)[X])
    (hz : algebraMap (Poly2 k) (FunField k) z = aeval t r) :
    ∃ n : ℕ, (jac P)^[n] z = 0 := by
  induction hn : r.natDegree using Nat.strong_induction_on generalizing z r with
  | ind n ih =>
    have he := step z r hz
    by_cases h : r.natDegree = 0
    · refine ⟨1, ?_⟩
      change jac P z = 0
      apply IsFractionRing.injective (Poly2 k) (FunField k)
      rw [he, eq_C_of_natDegree_eq_zero h, derivative_C, zero_mul, map_zero, map_zero]
    have hlt : (derivative r * H).natDegree < n := by
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [hH, Nat.add_zero, ← hn]
      exact natDegree_derivative_lt h
    obtain ⟨m, hm⟩ := ih _ hlt (jac P z) (derivative r * H) he rfl
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩

-- The Hamiltonian speed H of t is polynomial in t. It divides a nonzero
-- constant there, so it has degree zero, even when t has a denominator.
private theorem killed_of_prime_fibres [CharZero k] [IsAlgClosed k] {P Q : Poly2 k}
    (hu : IsKeller P Q) (hirr : ∀ c : k, Irreducible (P - MvPolynomial.C c))
    {t : FunField k}
    (htop : IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) P, t} = ⊤)
    {f : (baseField P)[X]} (hf : algebraMap (Poly2 k) (FunField k) Q = aeval t f)
    (z : Poly2 k) : ∃ n : ℕ, (jac P)^[n] z = 0 := by
  let emb := algebraMap (Poly2 k) (FunField k)
  have hind := algebraicIndependent_of_isKeller hu
  have hP : Transcendental k P := by simpa using hind.transcendental 0
  have hQ : Transcendental (baseField P) (emb Q) :=
    transcendental_baseField_of_algebraicIndependent hind
  have htop' := adjoin_generator_eq_top htop
  have ht := transcendental_generator htop' hQ
  have ht0 : t ≠ 0 := fun e => ht (e.symm ▸ isAlgebraic_zero)
  have hpos : 1 ≤ f.natDegree := by
    by_contra! h
    have h0 : f.natDegree = 0 := by omega
    apply hQ
    change IsAlgebraic (baseField P) (algebraMap (Poly2 k) (FunField k) Q)
    rw [hf, eq_C_of_natDegree_eq_zero h0, aeval_C]
    exact isAlgebraic_algebraMap _
  have htloc := AS_generator ht0 hf hpos
  have rep := fun {u : FunField k} (h : AS P u) =>
    mem_polys_of_AS hP hirr htop' ht htloc h
  obtain ⟨a, N, hN, ha⟩ := htloc
  let v := emb (jac P a) / emb (aeval P N)
  have hv : v * emb (aeval P N) = emb (jac P a) :=
    div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental hP hN)
  obtain ⟨H, hH⟩ := rep (u := v) ⟨jac P a, N, hN, hv⟩
  have step (w : Poly2 k) (r : (baseField P)[X]) (hw : emb w = aeval t r) :
      emb (jac P w) = aeval t (derivative r * H) := by
    rw [map_mul, ← hH]
    exact jac_eq_derivative_mul hP hN ha hv hw
  obtain ⟨c, hc, hj⟩ := (isKeller_iff P Q).mp hu
  have ident : derivative f * H = C (algebraMap k (baseField P) c) := by
    apply (transcendental_iff_injective.mp ht)
    rw [← step Q f hf, hj, aeval_C, ← IsScalarTower.algebraMap_apply,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hunit : IsUnit (derivative f * H) := by
    rw [ident]
    exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k (baseField P))).map Polynomial.C
  have hdeg := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right hunit)
  obtain ⟨r, hr⟩ := rep (AS_poly hP z)
  exact killed_of_representation P t H hdeg step z r hr

end PJOnePole

open PJOnePole in
theorem Conjectures.PlanarJacobian.AuditGeneratorOnePole : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let L := FractionRing A
    let emb := algebraMap A L
    ∀ P Q : A, IsUnit (J P Q) →
    let K := IntermediateField.adjoin k ({emb P} : Set L)
    ∀ t : L, IntermediateField.adjoin k ({emb P, t} : Set L) = ⊤ →
    ∀ f : Polynomial K, emb Q = Polynomial.aeval t f → Inv ![P,Q]) := by
  intro k _ _ _ A X J Inv L emb P Q hJ K t ht f hf
  have hK : IsKeller P Q := hJ
  have hirr := fibres_irreducible_of_generator hK ht hf
  apply HCIReverse.inverse_of_test P Q hJ
  intro i
  exact killed_of_prime_fibres hK hirr ht hf (X i)
