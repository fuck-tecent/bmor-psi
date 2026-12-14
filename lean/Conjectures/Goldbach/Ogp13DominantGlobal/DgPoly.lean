import Conjectures.Goldbach.Anon13Eventual.ApDefs

/- The common integer denominator argument is adapted from
   Conjectures.Goldbach.Anon13Eventual.ApZero (Apache-2.0).
   We include a zero coordinate so the polynomial always has positive degree. -/
namespace DG
open Polynomial Finset

private theorem tuple_alg {ι : Type} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) : IsAlgebraic ℤ z := by
  have h : ∀ i, IsAlgebraic ℤ (z i) :=
    fun i => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hz i)
  choose P hP hroot using h
  refine ⟨∏ i, P i, prod_ne_zero_iff.mpr fun i _ => hP i, ?_⟩
  funext i
  let π := Pi.evalAlgHom ℤ (fun _ : ι => ℂ) i
  change π (aeval z (∏ j, P j)) = 0
  rw [← aeval_algHom_apply, map_prod]
  exact prod_eq_zero (mem_univ i) (hroot i)

private theorem char_of_integral {ι : Type} [Nonempty ι] (z : ι → ℂ)
    (hz : IsIntegral ℤ z) : ∃ c : List ℤ, 0 < c.length ∧
      ∀ i, aeval (z i) (AP.charP c) = 0 := by
  let p := minpoly ℤ z
  let c := (List.range p.natDegree).map fun j => -p.coeff j
  have hc : c.length = p.natDegree := by simp [c]
  have hp : p.Monic := minpoly.monic hz
  have hv : aeval z p = 0 := minpoly.aeval ℤ z
  rw [aeval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_smul] at hv
  refine ⟨c, hc.symm ▸ minpoly.natDegree_pos hz, ?_⟩
  intro i
  have hi := congrFun hv i
  simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply,
    Pi.zero_apply, zsmul_eq_mul] at hi
  simp only [AP.charP, hc, map_sub, map_pow, map_sum, map_mul, aeval_X,
    map_intCast]
  have hsum : (∑ j ∈ range p.natDegree, (c.getD j 0 : ℂ) * z i ^ j) =
      -(∑ j ∈ range p.natDegree, (p.coeff j : ℂ) * z i ^ j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h : j < c.length := hc.symm ▸ mem_range.mp hj
    rw [List.getD_eq_getElem c 0 h]
    simp [c]
  rw [hsum, sub_neg_eq_add, add_comm]
  exact hi

theorem exists_poly {m : ℕ} (a w : Fin m → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    ∃ (b : ℕ) (c : List ℤ), 0 < b ∧ 0 < c.length ∧ ∀ i,
      Polynomial.aeval ((b : ℂ) * a i) (AP.charP c) = 0 ∧
      Polynomial.aeval ((b : ℂ) * w i) (AP.charP c) = 0 := by
  let z : Option (Fin m ⊕ Fin m) → ℂ := fun i => Option.elim i 0 (Sum.elim a w)
  have hz : ∀ i, IsAlgebraic ℚ (z i) := by
    rintro (_ | (i | i))
    · exact isAlgebraic_zero
    · exact ha i
    · exact hw i
  obtain ⟨d, hd, hu⟩ := (tuple_alg z hz).exists_integral_multiple
  have h : IsIntegral ℤ ((d.natAbs : ℤ) • z) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 d with hpos | hneg
    · rwa [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hneg, neg_smul]
      exact hu.neg
  obtain ⟨c,hc,hroot⟩ := char_of_integral _ h
  refine ⟨d.natAbs, c, Int.natAbs_pos.mpr hd, hc, fun i => ?_⟩
  constructor
  · simpa only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, z, Option.elim, Sum.elim] using hroot (some (.inl i))
  · simpa only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, z, Option.elim, Sum.elim] using hroot (some (.inr i))

end DG
