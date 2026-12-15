import Conjectures.Goldbach.FnsTwistsAtTwo.AbsoluteQuadraticInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.NormalizedRatio
import Conjectures.Goldbach.FnsTwistsAtTwo.RadicalBase

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates RadicalBase
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private theorem referenceLevel_even (i : Fin 4) : Even (referenceRootLevel i) := by
  fin_cases i <;> decide

private theorem approximateLevel_even (j : Fin 13) : Even (approximateRootLevel j) := by
  fin_cases j <;> decide

theorem referenceRoot_ne_zero (v : Valuation L Γ₀) {B : RadicalBasis L} (hv : Values v B)
    (i : Fin 4) : (referenceRoot i).eval B ≠ 0 :=
  (map_ne_zero v).mp ((referenceRoot_valuation hv i).symm ▸ pow_ne_zero _ hv.pi_pos.ne')

theorem approximateRoot_ne_zero (v : Valuation L Γ₀) {B : RadicalBasis L} (hv : Values v B)
    (i : Fin 13) : (approximateRoot i).eval B ≠ 0 :=
  (map_ne_zero v).mp ((approximateRoot_valuation hv i).symm ▸ pow_ne_zero _ hv.pi_pos.ne')

/-- The positive square-defect certificates identify the character of each
approximate quartic root with that of its reference class. -/
theorem fixes_sqrt_ratio_to_reference (v : Valuation L Γ₀) (h2 : v 2 < 1) (B : RadicalBasis L)
    (j : Fin 13) (g : L ≃ₐ[ℚ] L) (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1)
    (hfix : ∀ z ∈ radicalField B, g z = z) {r : L}
    (hr : r ^ 2 = (approximateRoot j).eval B / (referenceRoot (comparisonClass j)).eval B) : g r = r := by
  let a := approximateRootLevel j
  let b := referenceRootLevel (comparisonClass j)
  let x := (approximateRoot j).eval B
  let y := (referenceRoot (comparisonClass j)).eval B
  let z := (positiveWitness j).eval B
  have hv := Values.of_two (R := B) (v := v) h2
  have hπ : B.pi ≠ 0 := (map_ne_zero v).mp hv.pi_pos.ne'
  have hy := referenceRoot_valuation hv (comparisonClass j)
  have he : v (normalizedRatio x y B.pi a b - z ^ 2) ≤ v (2 : L) ^ 2 := by
    rw [normalized_ratio_sub_square v hπ hy,
      div_le_iff₀ (pow_pos hv.pi_pos _), hv.two, ← pow_mul, ← pow_add,
      show 4 * 2 + max a b = max a b + 8 by omega]
    exact positive_square_defect hv j
  exact fixes_sqrt_of_normalized_ratio v h2 g hres hπ (hfix _ (pi_mem B))
    (hfix _ (expression_mem B _)) (hfix _ (expression_mem B _)) (hfix _ (expression_mem B _))
    (approximateLevel_even j) (referenceLevel_even _) (approximateRoot_valuation hv j) hy he hr

private theorem reference_ordered_classes_separated (v : Valuation L Γ₀) (h2 : v 2 < 1)
    (B : RadicalBasis L) {i j : Fin 4} (hij : i < j) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      (∀ z ∈ radicalField B, g z = z) ∧
      (∀ r, r ^ 2 = (referenceRoot i).eval B / (referenceRoot j).eval B → g r = -r) := by
  obtain ⟨k, hk⟩ := negative_pair_covers i j hij
  let a := referenceRootLevel i
  let b := referenceRootLevel j
  let x := (referenceRoot i).eval B
  let y := (referenceRoot j).eval B
  let z := (negativeWitness k).eval B
  let N := negativeDefect k
  let ρ := v B.pi
  have hv := Values.of_two (R := B) (v := v) h2
  have hπ : B.pi ≠ 0 := (map_ne_zero v).mp hv.pi_pos.ne'
  have hx := referenceRoot_valuation hv i
  have hy := referenceRoot_valuation hv j
  have hx₀ := referenceRoot_ne_zero v hv i
  have hy₀ := referenceRoot_ne_zero v hv j
  have hnum : v (x * B.pi ^ (b - a) - z ^ 2 * (y * B.pi ^ (a - b))) = ρ ^ (max a b + N) := by
    have h := negative_square_defect hv k
    rw [hk] at h
    exact h
  let D := normalizedRatio x y B.pi a b
  have hD : v (D - z ^ 2) = ρ ^ N := by
    dsimp only [D]
    rw [normalized_ratio_sub_square v hπ hy, hnum, pow_add,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hv.pi_pos.ne')]
  have hDv : v D = 1 := by
    obtain ⟨hA, hB⟩ := normalized_terms_valuation v hx hy
    dsimp only [D, normalizedRatio]
    rw [v.map_div, hA, hB, div_self (pow_ne_zero _ hv.pi_pos.ne')]
  have hNz : 0 < N := by obtain ⟨m, hm⟩ := (odd_negative_defect k).1; change 0 < negativeDefect k; omega
  have hzu : v z = 1 := by
    have h := pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one hNz
    rw [pow_zero, ← hD] at h
    have hclose : v (z ^ 2 - D) < v D := by rw [← neg_sub D, v.map_neg, hDv]; exact h
    have he := v.map_eq_of_sub_lt hclose
    rw [map_pow, hDv] at he
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp he
  have hdef : v (2 * z) ^ 2 < v (D - z ^ 2) := by
    rw [map_mul, hzu, mul_one, hv.two, ← pow_mul, hD]
    exact pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (odd_negative_defect k).2
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq D two_pos
  have hbound : v (2 * z) ^ 2 < v (w ^ 2 - z ^ 2) := hw.symm ▸ hdef
  obtain ⟨hsmall, hs⟩ := quadratic_square_value_of_large_defect v hbound
  let F := radicalField B
  have hF : FiniteDimensional ℚ F := by
    apply IntermediateField.finiteDimensional_adjoin
    exact fun x _ => IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have : NumberField F := NumberField.of_module_finite ℚ F
  let q : F := ⟨D, div_mem (mul_mem (expression_mem B _) (pow_mem (pi_mem B) _))
    (mul_mem (expression_mem B _) (pow_mem (pi_mem B) _))⟩
  let zF : F := ⟨z, expression_mem B _⟩
  have hval (f : F) (hf : f ≠ 0) : ∃ n : ℤ, v (algebraMap F L f) = ρ ^ n :=
    radical_field_value h2 f.property ((map_ne_zero (algebraMap F L)).mpr hf)
  have hs' : v (w - algebraMap F L zF) ^ 2 = ρ ^ (N : ℤ) := by
    change v (w - z) ^ 2 = ρ ^ (N : ℤ)
    simpa only [zpow_natCast, hw, hD] using hs
  obtain ⟨g₀, hgw, hgres⟩ := exists_absolute_quadratic_inertia v h2 F hv.pi_pos hv.pi_lt_one hval
    (D := q) (a₀ := zF) hw (by exact_mod_cast (odd_negative_defect k).1) hs' hsmall
  let g := g₀.restrictScalars ℚ
  have hfix (z : L) (hz : z ∈ F) : g z = z := g₀.commutes (⟨z, hz⟩ : F)
  refine ⟨g, hgres, hfix, fun r hr => ?_⟩
  let c := B.pi ^ (b / 2) / B.pi ^ (a / 2)
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hπ) (pow_ne_zero _ hπ)
  have hgc : g c = c := hfix _ (div_mem (pow_mem (pi_mem B) _) (pow_mem (pi_mem B) _))
  have hrc : (r * c) ^ 2 = w ^ 2 := by
    rw [mul_pow, hr, hw]
    change (x / y) * c ^ 2 = normalizedRatio x y B.pi a b
    rw [normalized_ratio_eq_mul_square (referenceLevel_even i) (referenceLevel_even j) hπ]
  have hh : g (r * c) = -(r * c) := by
    obtain he | he := sq_eq_sq_iff_eq_or_eq_neg.mp hrc
    · exact he.symm ▸ hgw
    · rw [he, map_neg, show g w = -w from hgw]
  rw [map_mul, hgc, ← neg_mul] at hh
  exact mul_right_cancel₀ hc hh

/-- Different reference classes have different inertia characters over the
radical field supplied by the finite certificates. -/
theorem reference_classes_separated (v : Valuation L Γ₀) (h2 : v 2 < 1) (B : RadicalBasis L)
    {i j : Fin 4} (hij : i ≠ j) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      (∀ z ∈ radicalField B, g z = z) ∧
      (∀ r, r ^ 2 = (referenceRoot i).eval B / (referenceRoot j).eval B → g r = -r) := by
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact reference_ordered_classes_separated v h2 B hl
  · obtain ⟨g, hg, hfix, hneg⟩ := reference_ordered_classes_separated v h2 B hl
    refine ⟨g, hg, hfix, fun r hr => ?_⟩
    have hi : (r⁻¹) ^ 2 = (referenceRoot j).eval B / (referenceRoot i).eval B := by
      rw [inv_pow, hr, inv_div]
    have hh := hneg _ hi
    rwa [map_inv₀, ← inv_neg, inv_inj] at hh

end Conjectures.Goldbach.FnsTwistsAtTwoAux
