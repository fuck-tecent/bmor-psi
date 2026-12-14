import Mathlib

open Polynomial

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.AgfHighdegZzetaNineInertTwoAndRamifiedThree : (by
  classical
  exact
    let Φ₉ : Polynomial ℤ := Polynomial.X ^ 6 + Polynomial.X ^ 3 + 1
    let I₉ : Ideal (Polynomial ℤ) := Ideal.span {Φ₉}
    (Polynomial.eval 1 Φ₉ = 3) ∧
    (Irreducible (Polynomial.map (Int.castRingHom (ZMod 2)) Φ₉)) ∧
    (Prime (Ideal.Quotient.mk I₉ (Polynomial.C 2)))) := by
  have hΦ : (X ^ 6 + X ^ 3 + 1 : ℤ[X]) = cyclotomic 9 ℤ := by
    rw [show 9 = 3 ^ (1 + 1) from rfl, cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hirr : Irreducible (cyclotomic 9 (ZMod 2)) := by
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (n := 9) (by decide) dvd_rfl
    rw [natDegree_cyclotomic, show Nat.totient 9 = 6 by decide]
    symm
    apply (orderOf_eq_iff (by decide : 0 < 6)).2
    constructor
    · decide
    · intro m hm hm'
      interval_cases m <;> decide
  dsimp only
  refine ⟨by norm_num, by rw [hΦ, map_cyclotomic]; exact hirr, ?_⟩
  rw [hΦ]
  let f := cyclotomic 9 ℤ
  let I : Ideal ℤ := Ideal.span {2}
  change Prime (AdjoinRoot.of f 2)
  have hn : AdjoinRoot.of f 2 ≠ 0 := by
    have hd : f.degree ≠ 0 := by
      intro h
      have he : f.natDegree = 0 := by simp [natDegree, h]
      rw [show f = cyclotomic 9 ℤ from rfl, natDegree_cyclotomic] at he
      exact (by decide : Nat.totient 9 ≠ 0) he
    exact (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero hd)).mpr (by decide)
  have hp : Prime (f.map (Ideal.Quotient.mk I)) := by
    let e : (ℤ ⧸ I) ≃+* ZMod 2 := Int.quotientSpanEquivZMod 2
    apply (MulEquiv.prime_iff (Polynomial.mapEquiv e)).mp
    rw [mapEquiv_apply, map_map, show f = cyclotomic 9 ℤ from rfl, map_cyclotomic]
    exact hirr.prime
  apply (Ideal.span_singleton_prime hn).mp
  have hm : I.map (AdjoinRoot.of f) = Ideal.span {AdjoinRoot.of f 2} := by
    rw [show I = Ideal.span {(2 : ℤ)} from rfl, Ideal.map_span, Set.image_singleton]
  rw [← hm, ← Ideal.Quotient.isDomain_iff_prime]
  apply (MulEquiv.isDomain_iff (AdjoinRoot.quotEquivQuotMap f I).toRingEquiv.toMulEquiv).mpr
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
