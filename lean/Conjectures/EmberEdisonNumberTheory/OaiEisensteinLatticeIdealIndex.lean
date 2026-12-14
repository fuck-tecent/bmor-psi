import Mathlib

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original modules DirichletL/Hecke/IdealBridge and DirichletL/CubicSieve/ResidualSectors.
SPDX-License-Identifier: Apache-2.0.
Reprove the norm formula by a determinant to use only the relevant Mathlib dependencies. -/

noncomputable section

namespace OAI.SevenEighths.PortedEisenstein

open NumberField
open scoped Classical

abbrev K := CyclotomicField 3 ℚ
abbrev O := RingOfIntegers K

private instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
private instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

private theorem primitiveRoot : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K

abbrev omega : O := primitiveRoot.toInteger

private def powerBasis : PowerBasis ℤ O := primitiveRoot.integralPowerBasis

private theorem powerBasis_dim : powerBasis.dim = 2 := by
  simp [powerBasis, Nat.totient_prime Nat.prime_three]

private def intBasis : Module.Basis (Fin 2) ℤ O :=
  powerBasis.basis.reindex (finCongr powerBasis_dim)

private theorem basis_zero : intBasis 0 = 1 := by
  rw [intBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change powerBasis.gen ^ 0 = 1
  exact pow_zero _

private theorem basis_one : intBasis 1 = omega := by
  rw [intBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change powerBasis.gen ^ 1 = omega
  rw [pow_one]
  exact primitiveRoot.integralPowerBasis_gen

abbrev coordinate (a b : ℤ) : O := (a : O) + (b : O) * omega

private theorem repr_zero (a b : ℤ) : intBasis.repr (coordinate a b) 0 = a := by
  have h : coordinate a b = a • intBasis 0 + b • intBasis 1 := by
    rw [basis_zero, basis_one]
    simp [zsmul_eq_mul]
  rw [h]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self_apply]
  norm_num

private theorem repr_one (a b : ℤ) : intBasis.repr (coordinate a b) 1 = b := by
  have h : coordinate a b = a • intBasis 0 + b • intBasis 1 := by
    rw [basis_zero, basis_one]
    simp [zsmul_eq_mul]
  rw [h]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self_apply]
  norm_num

theorem coordinate_bijective : Function.Bijective (fun n : ℤ × ℤ => coordinate n.1 n.2) := by
  constructor
  · intro m n h
    exact Prod.ext (by simpa only [repr_zero] using congrArg (fun x => intBasis.repr x 0) h)
      (by simpa only [repr_one] using congrArg (fun x => intBasis.repr x 1) h)
  · intro x
    refine ⟨(intBasis.repr x 0, intBasis.repr x 1), ?_⟩
    simpa only [Fin.sum_univ_two, basis_zero, basis_one, zsmul_eq_mul, mul_one] using
      intBasis.sum_repr x

def coordinateEquiv : (ℤ × ℤ) ≃ O := Equiv.ofBijective _ coordinate_bijective

private theorem mul_omega (a b : ℤ) : coordinate a b * omega = coordinate (-b) (a - b) := by
  have hω : omega ^ 2 = -omega - 1 := IsCyclotomicExtension.Rat.Three.eta_sq primitiveRoot
  calc
    coordinate a b * omega = (a : O) * omega + (b : O) * omega ^ 2 := by
      unfold coordinate
      ring
    _ = _ := by
      rw [hω]
      unfold coordinate
      push_cast
      ring

private theorem norm_coordinates (a b : ℤ) : Algebra.norm ℤ (coordinate a b) = a ^ 2 - a * b + b ^ 2 := by
  rw [Algebra.norm_eq_matrix_det intBasis, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, basis_zero, basis_one, mul_one, mul_omega,
    repr_zero, repr_one]
  ring

theorem absNorm_span_coordinates (a b : ℤ) :
    (Ideal.absNorm (Ideal.span {coordinate a b}) : ℝ) =
      (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  have hpos : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  rw [Ideal.absNorm_span_singleton, norm_coordinates, ← Int.cast_natCast,
    Int.natAbs_of_nonneg hpos]
  push_cast <;> rfl

private theorem unit_in_torsion (u : Oˣ) : u ∈ NumberField.Units.torsion K := by
  have hrank : NumberField.Units.rank K = 0 := by
    dsimp only [NumberField.Units.rank]
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 3) K (by decide),
      zero_add, IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two (n := 3)]
    rfl
  obtain ⟨⟨t, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have hempty : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) = ∅ := by
    rw [Finset.univ_eq_empty_iff, hrank]
    infer_instance
  rw [hempty, Finset.prod_empty, mul_one] at hu
  exact hu.symm ▸ t.property

private def unitsEquivTorsion : Oˣ ≃ NumberField.Units.torsion K where
  toFun u := ⟨u, unit_in_torsion u⟩
  invFun t := t.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem units_card : Nat.card Oˣ = 6 := by
  rw [Nat.card_congr unitsEquivTorsion]
  change NumberField.Units.torsionOrder K = 6
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 3)]
  decide

abbrev NonzeroIdeal := {I : Ideal O // I ≠ 0}
abbrev NonzeroElement := {z : O // z ≠ 0}

private def generator (I : Ideal O) : O := Submodule.IsPrincipal.generator I

private theorem span_generator (I : Ideal O) : Ideal.span {generator I} = I :=
  Submodule.IsPrincipal.span_singleton_generator I

private theorem generator_ne_zero (I : NonzeroIdeal) : generator I.val ≠ 0 := by
  intro h
  have hs := span_generator I.val
  rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at hs
  exact I.property hs.symm

private theorem span_unit_generator (u : Oˣ) (I : NonzeroIdeal) :
    Ideal.span {u.val * generator I.val} = I.val := by
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, span_generator]

private def generatorWithUnit (p : Oˣ × NonzeroIdeal) : NonzeroElement :=
  ⟨p.1.val * generator p.2.val, mul_ne_zero p.1.ne_zero (generator_ne_zero p.2)⟩

private theorem generatorWithUnit_bijective : Function.Bijective generatorWithUnit := by
  constructor
  · intro p q h
    have he : p.1.val * generator p.2.val = q.1.val * generator q.2.val := congrArg Subtype.val h
    have hi : p.2 = q.2 := by
      apply Subtype.ext
      simpa only [span_unit_generator] using congrArg (fun z : O => Ideal.span {z}) he
    have hu : p.1 = q.1 := by
      apply Units.ext
      rw [hi] at he
      exact mul_right_cancel₀ (generator_ne_zero q.2) he
    exact Prod.ext hu hi
  · intro z
    let I : NonzeroIdeal := ⟨Ideal.span {z.val}, Ideal.span_singleton_eq_bot.not.mpr z.property⟩
    have ha : Associated (generator I.val) z.val :=
      Ideal.span_singleton_eq_span_singleton.mp (span_generator I.val)
    obtain ⟨u, hu⟩ := ha
    refine ⟨(u, I), Subtype.ext ?_⟩
    change u.val * generator I.val = z.val
    simpa only [mul_comm] using hu

private def unitsTimesIdealsEquiv : Oˣ × NonzeroIdeal ≃ NonzeroElement :=
  Equiv.ofBijective generatorWithUnit generatorWithUnit_bijective

theorem tsum_eq_six_mul_ideal_tsum (f : O → ℂ) (g : Ideal O → ℂ)
    (hf : Summable f) (hzero : f 0 = 0) (hfg : ∀ z : O, f z = g (Ideal.span {z})) :
    (∑' z : O, f z) = 6 * ∑' I : Ideal O, g I := by
  letI : Finite Oˣ := Finite.of_injective unitsEquivTorsion unitsEquivTorsion.injective
  letI : Fintype Oˣ := Fintype.ofFinite Oˣ
  have hGzero : g 0 = 0 := by
    simpa only [Ideal.span_singleton_zero, Ideal.zero_eq_bot, hzero] using (hfg 0).symm
  have hf_eq : (∑' z : NonzeroElement, f z.val) = ∑' z : O, f z := by
    apply tsum_subtype_eq_of_support_subset (f := f) (s := {z : O | z ≠ 0})
    intro z hz h
    exact hz (h ▸ hzero)
  have hg_eq : (∑' I : NonzeroIdeal, g I.val) = ∑' I : Ideal O, g I := by
    apply tsum_subtype_eq_of_support_subset (f := g) (s := {I : Ideal O | I ≠ 0})
    intro I hg h
    exact hg (h ▸ hGzero)
  have he : (∑' z : NonzeroElement, f z.val) =
      ∑' p : Oˣ × NonzeroIdeal, f (p.1.val * generator p.2.val) :=
    (unitsTimesIdealsEquiv.tsum_eq (fun z : NonzeroElement => f z.val)).symm
  have hsum : Summable (fun p : Oˣ × NonzeroIdeal => f (p.1.val * generator p.2.val)) :=
    unitsTimesIdealsEquiv.summable_iff.mpr (hf.subtype _)
  have hterm (u : Oˣ) (I : NonzeroIdeal) : f (u.val * generator I.val) = g I.val := by
    rw [hfg, span_unit_generator]
  have hcard : Fintype.card Oˣ = 6 := by simpa only [Nat.card_eq_fintype_card] using units_card
  rw [← hf_eq, he, hsum.tsum_prod]
  simp only [hterm, hg_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  norm_num

end OAI.SevenEighths.PortedEisenstein

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinLatticeIdealIndex :
    let K := CyclotomicField 3 ℚ
    let O := NumberField.RingOfIntegers K
    letI : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
    let ω : O := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger
    (Function.Bijective (fun n : ℤ × ℤ => (n.1 : O) + (n.2 : O) * ω)) ∧
    (∀ a b : ℤ, (Ideal.absNorm (Ideal.span {(a : O) + (b : O) * ω}) : ℝ) =
      (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ∧
    (∀ (f : O → ℂ) (g : Ideal O → ℂ), Summable f → f 0 = 0 →
      (∀ z : O, f z = g (Ideal.span {z})) →
      (∑' z : O, f z) = 6 * ∑' I : Ideal O, g I) := by
  refine ⟨OAI.SevenEighths.PortedEisenstein.coordinate_bijective,
    OAI.SevenEighths.PortedEisenstein.absNorm_span_coordinates, ?_⟩
  intro f g hf hzero hfg
  exact OAI.SevenEighths.PortedEisenstein.tsum_eq_six_mul_ideal_tsum f g hf hzero hfg
