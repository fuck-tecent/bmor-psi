import Conjectures.PlanarJacobian.AuditLaurentTwoPoles.LaurentGlobal
import Conjectures.PlanarJacobian.AuditLaurentTwoPoles.LaurentLocal

/- The support modules adapt the valuation lemmas of Daniil Kiselev,
https://doi.org/10.5281/zenodo.24946576, section 6. We test the multiplier
at horizontal primes directly and use the constant term at the origin. -/

namespace PJOnePole
open Polynomial

variable {k : Type*} [Field k] [CharZero k]

-- A polynomial with no vertical prime divisors cannot become a unit
-- after inverting nonzero polynomials in P unless it was a unit already.
private theorem unit_of_no_vertical [IsAlgClosed k] {P H J : Poly2 k}
    (hP : Transcendental k P) (hJ : IsUnit J) {x : FunField k} (hx : AS P x)
    (he : algebraMap (Poly2 k) (FunField k) H * x = algebraMap (Poly2 k) (FunField k) J)
    (hn : ∀ q, Prime q → q ∣ H → Horizontal P q) : IsUnit H := by
  have hH : H ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at he
    exact (hJ.map (algebraMap (Poly2 k) (FunField k))).ne_zero he.symm
  by_contra h
  obtain ⟨q, hi, hd⟩ := WfDvdMonoid.exists_irreducible_factor h hH
  have hq := hi.prime
  have hreg := Mq_of_AS hP hq (hn q hq hd) hx
  have hvan := mq_mul_left hq hreg (mq_poly hq hd)
  rw [mul_comm, he] at hvan
  obtain ⟨u, rfl⟩ := hJ
  have hbad := mq_mul_left hq (Mq_poly hq (↑u⁻¹)) hvan
  rw [← map_mul, Units.inv_mul, map_one] at hbad
  exact not_mq_one hq hbad

-- With constant multiplier the identity would hold in K[X]. Evaluating
-- at zero gives zero on the left and a nonzero multiple of p(0) on the right.
private theorem nonunit_of_constant_term {P H J : Poly2 k} (hJ : IsUnit J)
    {t : FunField k} (htr : Transcendental (baseField P) t)
    {n : ℕ} (hn : 1 ≤ n) {p : (baseField P)[X]} (hp : p.eval 0 ≠ 0)
    (he : algebraMap (Poly2 k) (FunField k) J * t ^ n =
          algebraMap (Poly2 k) (FunField k) H * aeval t (euler n p)) : ¬ IsUnit H := by
  intro hu
  obtain ⟨j, _, hj⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hJ
  obtain ⟨b, hb, hH⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  let ι := algebraMap k (baseField P)
  have hc (a : k) : aeval t (C (ι a)) =
      algebraMap (Poly2 k) (FunField k) (MvPolynomial.C a) := by
    rw [aeval_C, ← IsScalarTower.algebraMap_apply,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hpoly : C (ι j) * X ^ n = C (ι b) * euler n p := by
    apply (transcendental_iff_injective.mp htr)
    rw [map_mul, map_mul, hc, hc, map_pow, aeval_X, ← hj, ← hH]
    exact he
  have hz := congrArg (fun g : (baseField P)[X] => g.eval 0) hpoly
  have hn0 : n ≠ 0 := by omega
  simp only [euler, eval_mul, eval_pow, eval_X, eval_C, eval_sub, zero_pow hn0,
    mul_zero, zero_mul, zero_sub] at hz
  exact (mul_ne_zero (hb.map ι).ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) hp))) hz.symm

private theorem exclude_laurent [IsAlgClosed k] {P Q : Poly2 k}
    (hK : IsKeller P Q) (t : FunField k) (n : ℕ) (p : (baseField P)[X])
    (hn : 1 ≤ n) (hdeg : n < p.natDegree) (hp : p.eval 0 ≠ 0)
    (he : algebraMap (Poly2 k) (FunField k) Q * t ^ n = aeval t p) : False := by
  have hp0 : p.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have hP : Transcendental k P := by
    simpa using (algebraicIndependent_of_isKeller hK).transcendental 0
  have ht0 := laurent_ne_zero hn hp0 he
  have htr := laurent_transcendental hK hn hp0 he
  obtain ⟨A, B, N, S, hN, hS, ha, hb, hvert⟩ := laurent_all_vertical hn hdeg hp0 ht0 he
  obtain ⟨H, hH⟩ := dvd_jac_self_of_all_vertical hK hvert
  have hid := laurent_keller_identity hK hn he hN ha hH
  apply nonunit_of_constant_term hK htr hn hp hid
  have ht : AS P t := ⟨A, N, hN, ha⟩
  have hti : AS P t⁻¹ := ⟨B, S, hS, hb⟩
  apply unit_of_no_vertical (H := H) hP hK
    (AS_mul hP (AS_aeval hP ht (euler n p)) (AS_pow hP hti n))
  · rw [← mul_assoc, euler, ← hid, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one]
  · intro q hq hd c hc
    apply false_of_vertical hK ht0 hn hdeg hp0 he hq hd hc hid
    intro V hk hF θ hθ hz
    exact crit_value_mem_laurent hK htr he hid V hk hF
      (Algebra.IsAlgebraic.isAlgebraic θ) hθ hz

end PJOnePole

theorem Conjectures.PlanarJacobian.AuditLaurentTwoPoles : (by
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
    ¬ ∃ (t : L) (n : ℕ) (f : Polynomial K),
      1 ≤ n ∧ n < f.natDegree ∧ f.eval 0 ≠ 0 ∧
      emb Q * t ^ n = Polynomial.aeval t f) := by
  intro k _ _ _ A X J Inv L emb P Q hJ K
  rintro ⟨t, n, f, hn, hdeg, hp, he⟩
  exact PJOnePole.exclude_laurent (P := P) (Q := Q) hJ t n f hn hdeg hp he
