import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Tactic.Field
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T40

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti 12f052f135ad64b77f5eb238c44a85138a7b175d.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.Algebra.Polynomial.QuadraticDiscriminant
section
open Polynomial
section
theorem discrim_eq_sq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b c : R) :
    discrim a b c = b ^ 2 := by
  have h4 : (4 : R) = 0 := by linear_combination (2 : R) * h2
  rw [discrim]
  linear_combination -(a * c) * h4
namespace Polynomial
theorem derivative_quadratic {R : Type*} [CommSemiring R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) = 2 * C a * X + C b := by
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
  ring
theorem sq_derivative_quadratic_sub_mul_eq_C_discrim {R : Type*} [CommRing R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) ^ 2
      - 4 * C a * (C a * X ^ 2 + C b * X + C c) = C (discrim a b c) := by
  rw [derivative_quadratic, discrim]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring
theorem separable_quadratic_of_isUnit_discrim {R : Type*} [CommRing R] {a b c : R}
    (h : IsUnit (discrim a b c)) : (C a * X ^ 2 + C b * X + C c).Separable := by
  set P := C a * X ^ 2 + C b * X + C c
  have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
    sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
  have hinv : C ((h.unit⁻¹ : Rˣ) : R) * C (discrim a b c) = 1 := by
    rw [← C_mul, h.val_inv_mul, C_1]
  rw [separable_def]
  exact ⟨-(C ((h.unit⁻¹ : Rˣ) : R) * 4 * C a), C ((h.unit⁻¹ : Rˣ) : R) * derivative P,
    by linear_combination C ((h.unit⁻¹ : Rˣ) : R) * hid + hinv⟩
theorem separable_quadratic_iff_discrim_ne_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable ↔ discrim a b c ≠ 0 := by
  set P := C a * X ^ 2 + C b * X + C c with hP
  have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
    sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
  constructor
  · intro hsep hdisc
    rw [hdisc, map_zero] at hid
    have hdvd : P ∣ derivative P ^ 2 := ⟨4 * C a, by linear_combination hid⟩
    exact not_isUnit_of_natDegree_pos P (by rw [hP, natDegree_quadratic ha]; norm_num)
      (((separable_def P).mp hsep).pow_right.isUnit_of_dvd' dvd_rfl hdvd)
  · exact fun hdisc ↦ separable_quadratic_of_isUnit_discrim (isUnit_iff_ne_zero.mpr hdisc)
theorem splits_quadratic_iff_exists_root {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ x, a * x ^ 2 + b * x + c = 0 := by
  set p := C a * X ^ 2 + C b * X + C c with hp
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hdeg]; norm_num))
    refine ⟨x, ?_⟩
    simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    linear_combination hx
  · rintro ⟨x, hx⟩
    refine Splits.of_natDegree_eq_two hdeg (x := x) ?_
    simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination hx
theorem splits_quadratic_iff_isSquare {k : Type*} [Field k] [NeZero (2 : k)] {a b c : k}
    (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ IsSquare (discrim a b c) := by
  rw [splits_quadratic_iff_exists_root ha]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨2 * a * x + b, by rw [discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c)
      (x := x) (by linear_combination hx)]; ring⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, by rw [hs]⟩
    exact ⟨x, by linear_combination hx⟩
theorem splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero {k : Type*} [Field k]
    (h2 : (2 : k) = 0) {a b c : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ z, b ^ 2 * (z ^ 2 + z) = a * c := by
  rw [splits_quadratic_iff_exists_root ha]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a * x / b, ?_⟩
    field_simp
    linear_combination hx - c * h2
  · rintro ⟨z, hz⟩
    refine ⟨b * z / a, ?_⟩
    field_simp
    linear_combination hz + a * c * h2
theorem splits_quadratic_of_discrim_eq_zero {k : Type*} [Field k] [PerfectField k] {a b c : k}
    (ha : a ≠ 0) (hd : discrim a b c = 0) : (C a * X ^ 2 + C b * X + C c).Splits := by
  set p := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  have hsep : ¬ p.Separable := by
    rw [separable_quadratic_iff_discrim_ne_zero ha, not_not]
    exact hd
  have hroots : p.roots ≠ 0 := fun h0 ↦ hsep (PerfectField.separable_of_irreducible
    ((irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 h0))
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hroots
  exact Splits.of_natDegree_eq_two hdeg (mem_roots'.1 hx).2
theorem exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero {k : Type*} [Field k]
    [PerfectField k] {a b c : k} (ha : a ≠ 0) (hd : discrim a b c = 0) :
    ∃ x, a * x ^ 2 + b * x + c = 0 ∧ 2 * a * x + b = 0 := by
  obtain ⟨x, hx⟩ := (splits_quadratic_iff_exists_root ha).1
    (splits_quadratic_of_discrim_eq_zero ha hd)
  refine ⟨x, hx, pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
  rw [← discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c) (by linear_combination hx),
    hd]
theorem card_rootSet_quadratic_of_discrim_eq_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0)
    (hs : (C a * X ^ 2 + C b * X + C c).Splits) (hd : discrim a b c = 0) :
    Fintype.card ((C a * X ^ 2 + C b * X + C c).rootSet k) = 1 := by
  set p := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hs' : (p.map (algebraMap k k)).Splits := by rwa [Algebra.algebraMap_self, map_id]
  have hne : Fintype.card (p.rootSet k) ≠ 2 := by
    rw [← hdeg, Ne, card_rootSet_eq_natDegree_iff_of_splits hp0 hs',
      separable_quadratic_iff_discrim_ne_zero ha, not_not]
    exact hd
  have hle : Fintype.card (p.rootSet k) ≤ 2 := by
    rw [← hdeg, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_rootSet_le p k
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree hp0, hdeg]; decide)
  have hpos : 0 < Fintype.card (p.rootSet k) :=
    Fintype.card_pos_iff.2 ⟨⟨x, mem_rootSet.2 ⟨hp0, by simpa using hx⟩⟩⟩
  omega
end Polynomial
namespace TauCeti
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem quadratic_pos_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    0 < (C a * X ^ 2 + C b * X + C c).eval x ↔ 0 < a := by
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    simp only [discrim, zero_mul, mul_zero, sub_zero] at hd
    nlinarith [sq_nonneg b]
  have hsq : ∀ s : R, discrim a b c ≠ s ^ 2 := by
    intro s hs
    exact (not_le.mpr hd) (by rw [hs]; exact sq_nonneg s)
  have hne : a * x ^ 2 + b * x + c ≠ 0 := by
    simpa only [sq] using quadratic_ne_zero_of_discrim_ne_sq hsq x
  constructor
  · intro hx
    rcases lt_or_gt_of_ne ha0 with ha | ha
    · have hnonneg := nonneg_of_discrim_le_zero (a := -a) (b := -b) (c := -c)
        (by simpa only [neg_pos] using ha)
        (by simpa only [discrim_neg] using hd.le) x 1
      simp only [one_pow, mul_one] at hnonneg
      nlinarith
    · exact ha
  · intro ha
    have hnonneg := nonneg_of_discrim_le_zero ha hd.le x 1
    simp only [one_pow, mul_one] at hnonneg
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
theorem quadratic_neg_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    (C a * X ^ 2 + C b * X + C c).eval x < 0 ↔ a < 0 := by
  have h := quadratic_pos_iff_of_discrim_neg (a := -a) (b := -b) (c := -c)
    (by simpa only [discrim_neg] using hd) x
  have heq : (C (-a) * X ^ 2 + C (-b) * X + C (-c)).eval x =
      -(C a * X ^ 2 + C b * X + C c).eval x := by
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  simpa only [heq, neg_pos] using h
end TauCeti
end
end

-- TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
section
open IsLocalRing Polynomial
section
namespace TauCeti.IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem isUnit_two_mul_add_of_isUnit_sq_add_four_mul {a b t : R} (hd : IsUnit (a ^ 2 + 4 * b))
    (ht : t ^ 2 + a * t - b ∈ maximalIdeal R) : IsUnit (2 * t + a) := by
  by_contra h
  rw [← mem_nonunits_iff, ← mem_maximalIdeal] at h
  refine (mem_maximalIdeal _).1 ?_ hd
  rw [show a ^ 2 + 4 * b = (2 * t + a) ^ 2 - 4 * (t ^ 2 + a * t - b) by ring]
  exact sub_mem (Ideal.pow_mem_of_mem _ h 2 two_pos) (Ideal.mul_mem_left _ 4 ht)
variable [PerfectField (ResidueField R)]
theorem exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal {a b : R}
    (h : a ^ 2 + 4 * b ∈ maximalIdeal R) :
    ∃ s : R, a + 2 * s ∈ maximalIdeal R ∧ b - s * a - s ^ 2 ∈ maximalIdeal R := by
  have hd : discrim 1 (residue R a) (-residue R b) = 0 := by
    rw [discrim, ← (residue_eq_zero_iff _).2 h]
    simp only [map_add, map_pow, map_mul, map_ofNat]
    ring
  obtain ⟨x, hx, hx'⟩ :=
    exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero one_ne_zero hd
  obtain ⟨s, rfl⟩ := residue_surjective x
  refine ⟨s, (residue_eq_zero_iff _).1 ?_, (residue_eq_zero_iff _).1 ?_⟩
  · simp only [map_add, map_mul, map_ofNat]
    linear_combination hx'
  · simp only [map_sub, map_mul, map_pow]
    linear_combination -hx
end TauCeti.IsLocalRing
namespace TauCeti.HenselianLocalRing
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
theorem exists_quadratic_root_of_isUnit_discriminant {a b t : R}
    (hd : IsUnit (a ^ 2 + 4 * b)) (ht : t ^ 2 + a * t - b ∈ maximalIdeal R) :
    ∃ s : R, s ^ 2 + a * s - b = 0 ∧ s - t ∈ maximalIdeal R ∧ IsUnit (2 * s + a) := by
  let f : R[X] := X ^ 2 + C a * X - C b
  have hmon : f.Monic := by
    dsimp [f]
    monicity!
  have hf₀ : f.eval t ∈ maximalIdeal R := by simpa [f] using ht
  have hf₁ : IsUnit (f.derivative.eval t) := by
    simpa [f, one_add_one_eq_two] using
      TauCeti.IsLocalRing.isUnit_two_mul_add_of_isUnit_sq_add_four_mul hd ht
  obtain ⟨s, hs, hst⟩ := HenselianLocalRing.is_henselian f hmon t hf₀ hf₁
  have heq : s ^ 2 + a * s - b = 0 := by simpa [f] using hs.eq_zero
  exact ⟨s, heq, hst, TauCeti.IsLocalRing.isUnit_two_mul_add_of_isUnit_sq_add_four_mul hd
    (by rw [heq]; exact zero_mem _)⟩
end TauCeti.HenselianLocalRing
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Henselian
section
section
open IsLocalRing Polynomial
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] [HenselianLocalRing R] {W : Affine R}
theorem exists_nonsingular_residue_eq {x₀ y₀ : R}
    (h : (W.map (residue R)).Nonsingular (residue R x₀) (residue R y₀)) :
    ∃ x y : R, W.Nonsingular x y ∧ residue R x = residue R x₀ ∧ residue R y = residue R y₀ := by
  have hns {x y : R} (he : W.Equation x y) (hx : residue R x = residue R x₀)
      (hy : residue R y = residue R y₀) : W.Nonsingular x y := by
    rw [← hx, ← hy] at h
    simp only [Nonsingular, map_polynomialX, map_polynomialY, map_mapRingHom_evalEval] at h
    exact ⟨he, h.2.imp (fun hr h0 ↦ hr (by rw [h0, map_zero]))
      (fun hr h0 ↦ hr (by rw [h0, map_zero]))⟩
  rw [nonsingular_iff'] at h
  obtain ⟨he, hX | hY⟩ := h
  ·
    rw [equation_iff'] at he
    set g : R[X] := X ^ 3 + C W.a₂ * X ^ 2 + C (W.a₄ - W.a₁ * y₀) * X +
      C (W.a₆ - y₀ ^ 2 - W.a₃ * y₀) with hg
    have hgm : g.Monic := by rw [hg]; monicity!
    obtain ⟨x, hx, hxx₀⟩ := HenselianLocalRing.is_henselian g hgm x₀
      (by
        rw [← residue_eq_zero_iff, ← neg_eq_zero, ← he]
        simp [hg]
        ring)
      (by
        rw [← residue_ne_zero_iff_isUnit, ← neg_ne_zero]
        convert hX using 1
        simp [hg, derivative_pow, map_ofNat]
        ring)
    have hres : residue R x = residue R x₀ := by
      rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine ⟨x, y₀, hns ?_ hres rfl, hres, rfl⟩
    rw [equation_iff', ← neg_eq_zero, ← hx.eq_zero]
    simp [hg]
    ring
  ·
    rw [equation_iff'] at he
    set f : R[X] := X ^ 2 + C (W.a₁ * x₀ + W.a₃) * X -
      C (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) with hf
    have hfm : f.Monic := by rw [hf]; monicity!
    obtain ⟨y, hy, hyy₀⟩ := HenselianLocalRing.is_henselian f hfm y₀
      (by
        rw [← residue_eq_zero_iff, ← he]
        simp [hf]
        ring)
      (by
        rw [← residue_ne_zero_iff_isUnit]
        convert hY using 1
        simp [hf, derivative_pow, map_ofNat]
        ring)
    have hres : residue R y = residue R y₀ := by
      rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    refine ⟨x₀, y, hns ?_ rfl hres, rfl, hres⟩
    rw [equation_iff', ← hy.eq_zero]
    simp [hf]
    ring
end WeierstrassCurve.Affine
namespace WeierstrassCurve
theorem exists_translate_a₃_eq_zero_and_a₄_eq_zero {R : Type*} [CommRing R]
    [HenselianLocalRing R] (W : WeierstrassCurve R) (h₃ : W.a₃ ∈ maximalIdeal R)
    (h₄ : W.a₄ ∈ maximalIdeal R) (hb₂ : IsUnit W.b₂) :
    ∃ r t : R, r ∈ maximalIdeal R ∧ t ∈ maximalIdeal R ∧
      (VariableChange.mk 1 r 0 t • W).a₃ = 0 ∧ (VariableChange.mk 1 r 0 t • W).a₄ = 0 := by
  have h0 {a : R} (ha : a ∈ maximalIdeal R) : residue R a = 0 := (residue_eq_zero_iff _).2 ha
  simp only [variableChange_a₃, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul]
  have hb₄ : W.b₄ ∈ maximalIdeal R := (residue_eq_zero_iff _).1 (by simp [b₄, h0 h₃, h0 h₄])
  obtain ⟨r, hr, hr𝔪⟩ := Polynomial.exists_isRoot_sub_mem (J := maximalIdeal R)
    (C 6 * X ^ 2 + C W.b₂ * X + C W.b₄) (a₀ := 0) (by simpa using hb₄)
    (by simpa using hb₂.map (Ideal.Quotient.mk (maximalIdeal R)))
  have hr' : 6 * r ^ 2 + W.b₂ * r + W.b₄ = 0 := by simpa using hr.eq_zero
  rw [b₂, b₄] at hr'
  rw [sub_zero] at hr𝔪
  by_cases h2 : IsUnit (2 : R)
  ·
    obtain ⟨i, hi⟩ := h2.exists_right_inv
    have e₃ : W.a₃ + W.a₁ * r + 2 * (-(W.a₃ + W.a₁ * r) * i) = 0 := by
      linear_combination (-(W.a₃ + W.a₁ * r)) * hi
    refine ⟨r, -(W.a₃ + W.a₁ * r) * i, hr𝔪,
      (residue_eq_zero_iff _).1 (by simp [h0 h₃, h0 hr𝔪]), by linear_combination e₃, ?_⟩
    refine h2.mul_right_eq_zero.1 ?_
    linear_combination hr' - W.a₁ * e₃
  ·
    have h2𝔪 : (2 : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 h2
    have ha₁ : IsUnit W.a₁ := by
      have hsq : W.a₁ ^ 2 = W.b₂ - 2 * (2 * W.a₂) := by rw [b₂]; ring
      rw [← residue_ne_zero_iff_isUnit] at hb₂ ⊢
      refine fun ha0 ↦ hb₂ ?_
      have := congrArg (residue R) hsq
      rw [map_pow, ha0, map_sub, h0 ((maximalIdeal R).mul_mem_right _ h2𝔪)] at this
      simpa using this.symm
    obtain ⟨j, hj⟩ := ha₁.exists_right_inv
    have e₄ : W.a₄ + 2 * W.a₂ * r - W.a₁ * ((W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2) * j) +
        3 * r ^ 2 = 0 := by
      linear_combination (-(W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2)) * hj
    refine ⟨r, (W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2) * j, hr𝔪,
      (residue_eq_zero_iff _).1 (by simp [h0 h₄, h0 hr𝔪]), ?_, by linear_combination e₄⟩
    refine ha₁.mul_right_eq_zero.1 ?_
    linear_combination hr' - 2 * e₄
theorem exists_tangentQuadratic_eq_zero {R : Type*} [CommRing R] [HenselianLocalRing R]
    (W : WeierstrassCurve R) (hb₂ : IsUnit W.b₂) {t₀ : R}
    (ht₀ : t₀ ^ 2 + W.a₁ * t₀ - W.a₂ ∈ maximalIdeal R) :
    ∃ α : R, α ^ 2 + W.a₁ * α - W.a₂ = 0 ∧ α - t₀ ∈ maximalIdeal R := by
  have h0 := (residue_eq_zero_iff _).2 ht₀
  simp only [map_sub, map_add, map_mul, map_pow] at h0
  obtain ⟨α, hα, hαt⟩ := HenselianLocalRing.is_henselian (X ^ 2 + C W.a₁ * X - C W.a₂)
    (by monicity!) t₀
    (by
      rw [← residue_eq_zero_iff]
      simpa using h0)
    (by
      have hd : (derivative (X ^ 2 + C W.a₁ * X - C W.a₂)).eval t₀ = 2 * t₀ + W.a₁ := by
        simp [one_add_one_eq_two]
      have hb := (residue_ne_zero_iff_isUnit _).2 hb₂
      simp only [b₂, map_add, map_mul, map_pow, map_ofNat] at hb
      rw [hd, ← residue_ne_zero_iff_isUnit]
      intro h1
      simp only [map_add, map_mul, map_ofNat] at h1
      apply hb
      linear_combination (2 * residue R t₀ + residue R W.a₁) * h1 - 4 * h0)
  exact ⟨α, by simpa using hα.eq_zero, hαt⟩
theorem associated_a₆_Δ_of_a₃_eq_zero_of_a₄_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    {W : WeierstrassCurve R} (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ ∈ maximalIdeal R)
    (hb₂ : IsUnit W.b₂) : Associated W.a₆ W.Δ := by
  have hw : IsUnit (W.b₂ ^ 3 + 432 * W.a₆) := by
    rw [← residue_ne_zero_iff_isUnit]
    simpa [(residue_eq_zero_iff _).2 h₆] using (residue_ne_zero_iff_isUnit _).2 hb₂
  refine ⟨-hw.unit, ?_⟩
  rw [Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero h₃ h₄, Units.val_neg, IsUnit.unit_spec]
  ring
theorem exists_equation_mem_maximalIdeal_of_a₃_eq_zero_of_a₄_eq_zero {R : Type*}
    [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)] (W : WeierstrassCurve R)
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (h₆ : W.a₆ ∈ maximalIdeal R) (hb₂ : IsUnit W.b₂)
    (hroot : ∀ t : ResidueField R, t ^ 2 + residue R W.a₁ * t - residue R W.a₂ ≠ 0) {z : R}
    (hΔ : Associated (z ^ 2) W.Δ) :
    ∃ x y : R, x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R ∧ W.toAffine.Equation x y := by
  obtain ⟨u, hu⟩ := hΔ.trans (associated_a₆_Δ_of_a₃_eq_zero_of_a₄_eq_zero h₃ h₄ h₆ hb₂).symm
  set A : R := ↑u
  have hA : W.a₆ = z ^ 2 * A := hu.symm
  have hz : z ∈ maximalIdeal R :=
    (maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem 2 <|
      (Ideal.mul_unit_mem_iff_mem _ u.isUnit).1 (hu ▸ h₆)
  have : Fact (∀ r : ResidueField R, r ^ 2 ≠ residue R W.a₂ + residue R W.a₁ * r) :=
    ⟨fun r hr ↦ hroot (-r) (by linear_combination hr)⟩
  have : Finite (QuadraticAlgebra (ResidueField R) (residue R W.a₂) (residue R W.a₁)) :=
    Module.finite_of_finite (ResidueField R)
  obtain ⟨q, hq⟩ := @FiniteField.norm_surjective (ResidueField R)
    (QuadraticAlgebra (ResidueField R) (residue R W.a₂) (residue R W.a₁)) _ _
    QuadraticAlgebra.instAlgebra _ (residue R A)
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def] at hq
  obtain ⟨X₀, hX₀⟩ := residue_surjective q.im
  obtain ⟨Y₀, hY₀⟩ := residue_surjective q.re
  obtain ⟨X, Y, hXY, -, -⟩ := TauCeti.HenselianLocalRing.exists_conic_eq
    (A := A) (X₀ := X₀) (Y₀ := Y₀) (by rwa [← b₂]) hz
    u.isUnit (by
      refine (residue_eq_zero_iff _).1 ?_
      simp only [map_sub, map_add, map_mul, map_pow, (residue_eq_zero_iff _).2 hz, hX₀, hY₀]
      linear_combination hq)
  refine ⟨z * X, z * Y, (maximalIdeal R).mul_mem_right _ hz, (maximalIdeal R).mul_mem_right _ hz,
    ?_⟩
  rw [Affine.equation_iff]
  linear_combination z ^ 2 * hXY + z * Y * h₃ - z * X * h₄ - hA
theorem exists_equation_mem_maximalIdeal_of_tangentQuadratic_no_roots {R : Type*} [CommRing R]
    [HenselianLocalRing R] [Finite (ResidueField R)] (W : WeierstrassCurve R)
    (h₃ : W.a₃ ∈ maximalIdeal R) (h₄ : W.a₄ ∈ maximalIdeal R) (h₆ : W.a₆ ∈ maximalIdeal R)
    (hroot : ∀ t : ResidueField R, t ^ 2 + residue R W.a₁ * t - residue R W.a₂ ≠ 0) {z : R}
    (hΔ : Associated (z ^ 2) W.Δ) :
    ∃ x y : R, x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R ∧ W.toAffine.Equation x y := by
  have h0 {a : R} (ha : a ∈ maximalIdeal R) : residue R a = 0 := (residue_eq_zero_iff _).2 ha
  have hb₂ : IsUnit W.b₂ := by
    by_contra hb
    obtain ⟨s, -, hs⟩ :=
      TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
        (a := W.a₁) (b := W.a₂) (by simpa only [b₂] using (mem_maximalIdeal _).2 hb)
    refine hroot (residue R s) ?_
    have hs0 := h0 hs
    simp only [map_sub, map_mul, map_pow] at hs0
    linear_combination -hs0
  obtain ⟨r, t, hr, ht, h₃', h₄'⟩ := W.exists_translate_a₃_eq_zero_and_a₄_eq_zero h₃ h₄ hb₂
  obtain ⟨x, y, hx, hy, hE⟩ :=
    (VariableChange.mk 1 r 0 t • W).exists_equation_mem_maximalIdeal_of_a₃_eq_zero_of_a₄_eq_zero
      h₃' h₄' ((residue_eq_zero_iff _).1 (by simp [variableChange_a₆, h0 hr, h0 ht, h0 h₆]))
      (by
        rw [← residue_ne_zero_iff_isUnit]
        simpa [variableChange_b₂, h0 hr] using (residue_ne_zero_iff_isUnit _).2 hb₂)
      (fun s ↦ by
        have ha₂ : residue R (VariableChange.mk 1 r 0 t • W).a₂ = residue R W.a₂ := by
          simp [variableChange_a₂, h0 hr]
        simpa [variableChange_a₁, ha₂] using hroot s)
      (by rwa [variableChange_translate_Δ])
  refine ⟨x + r, y + t, add_mem hx hr, add_mem hy ht, ?_⟩
  simpa using (Affine.variableChange_equation W (VariableChange.mk 1 r 0 t) x y).2 hE
end WeierstrassCurve
end
end

-- TauCeti.LinearAlgebra.Unimodular
section
section
open scoped TensorProduct
namespace Module.IsUnimodular
theorem one_tmul {R S M : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] {m : M}
    (hm : Module.IsUnimodular R m) : Module.IsUnimodular S (1 ⊗ₜ[R] m : S ⊗[R] M) := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hm
  exact Module.isUnimodular_of_apply_eq_one
    (f := (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp (φ.baseChange S))
    (by simp [hφ])
end Module.IsUnimodular
section Semiring
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
theorem Module.IsUnimodular.map_linearEquiv {N : Type*} [AddCommMonoid N] [Module R N]
    {m : M} (hm : Module.IsUnimodular R m) (e : M ≃ₗ[R] N) :
    Module.IsUnimodular R (e m) := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
  exact Module.isUnimodular_of_apply_eq_one (f := f.comp e.symm.toLinearMap) (by simp [hf])
@[simp]
theorem LinearEquiv.isUnimodular_apply_iff {N : Type*} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) {m : M} :
    Module.IsUnimodular R (e m) ↔ Module.IsUnimodular R m :=
  ⟨fun hm ↦ by simpa using hm.map_linearEquiv e.symm, fun hm ↦ hm.map_linearEquiv e⟩
@[simp]
theorem Units.isUnimodular_smul_iff (c : Rˣ) {m : M} :
    Module.IsUnimodular R (c • m) ↔ Module.IsUnimodular R m := by
  have forward (c : Rˣ) {m : M} (hm : Module.IsUnimodular R m) :
      Module.IsUnimodular R (c • m) := by
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
    exact Module.isUnimodular_of_apply_eq_one
      (f := (LinearMap.mulRight R (↑c⁻¹ : R)).comp f) (by
        simp [LinearMap.mulRight_apply, Units.smul_def, hf])
  exact ⟨fun h ↦ by simpa using forward c⁻¹ h, forward c⟩
theorem IsUnit.isUnimodular_pi {ι : Type*} {v : ι → R} {i : ι} (hi : IsUnit (v i)) :
    Module.IsUnimodular R v :=
  Module.isUnimodular_of_apply_eq_one
    (f := (LinearMap.mulRight R (↑hi.unit⁻¹ : R)).comp (LinearMap.proj i)) (by simp)
theorem Module.isUnimodular_mk_one (v : M) : Module.IsUnimodular R ((v, 1) : M × R) :=
  Module.isUnimodular_of_apply_eq_one (f := LinearMap.snd R M R) rfl
theorem Module.Basis.isUnimodular {ι : Type*} (b : Module.Basis ι R M) (i : ι) :
    Module.IsUnimodular R (b i) :=
  Module.isUnimodular_of_apply_eq_one (f := b.coord i) (by simp)
theorem MonoidAlgebra.isUnimodular_single {ι : Type*} (i : ι) :
    Module.IsUnimodular R (MonoidAlgebra.single i (1 : R)) :=
  (MonoidAlgebra.basis ι R).isUnimodular i
end Semiring
theorem Matrix.isUnimodular_apply_of_isUnit_det {R m : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] {σ : Matrix m m R} (hσ : IsUnit σ.det) (l : m) :
    Module.IsUnimodular R (σ l) := by
  refine Module.isUnimodular_of_apply_eq_one
    (f := (LinearMap.proj l).comp (Matrix.vecMulLinear σ⁻¹)) ?_
  have hone : (σ * σ⁻¹) l l = 1 := by rw [Matrix.mul_nonsing_inv _ hσ, Matrix.one_apply_eq]
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hone
namespace TauCeti.Module
theorem isUnimodular_iff_exists_isUnit {R ι : Type*} [Semiring R] [IsLocalRing R]
    [IsDedekindFiniteMonoid R] [Finite ι]
    {v : ι → R} : Module.IsUnimodular R v ↔ ∃ i, IsUnit (v i) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.isUnimodular_pi⟩
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp h
  classical
  have := Fintype.ofFinite ι
  rw [LinearMap.pi_apply_eq_sum_univ] at hf
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hf ▸ isUnit_one)
  exact ⟨i, isUnit_of_mul_isUnit_left hi⟩
end TauCeti.Module
namespace TauCeti
variable {R ι : Type*} [CommSemiring R]
theorem exists_forall_eq_mul_of_mul_eq_mul {a b : ι → R}
    (ha : Ideal.span (Set.range a) = ⊤) (hab : ∀ i j, b i * a j = b j * a i) :
    ∃ u : R, ∀ j, b j = u * a j := by
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (ha ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span (Set.range a))
  refine ⟨s.sum fun i r ↦ r * b i, fun j ↦ ?_⟩
  calc b j = (s.sum fun i r ↦ r • a i) * b j := by rw [hs, one_mul]
    _ = (s.sum fun i r ↦ r * b i) * a j := by
      simp only [Finsupp.sum_mul, smul_eq_mul, mul_assoc, hab, mul_comm (a _)]
theorem forall_mul_eq_mul_iff_exists_units {a b : ι → R}
    (ha : Ideal.span (Set.range a) = ⊤) (hb : Ideal.span (Set.range b) = ⊤) :
    (∀ i j, b i * a j = b j * a i) ↔ ∃ c : Rˣ, ∀ i, b i = c * a i := by
  constructor
  · intro hab
    obtain ⟨u, hu⟩ := exists_forall_eq_mul_of_mul_eq_mul ha hab
    obtain ⟨v, hv⟩ := exists_forall_eq_mul_of_mul_eq_mul hb fun i j ↦ by
      rw [mul_comm, hab j i, mul_comm]
    obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hb ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span (Set.range b))
    have huv : u * v = 1 := by
      calc u * v = u * v * (t.sum fun i r ↦ r • b i) := by rw [ht, mul_one]
        _ = t.sum fun i r ↦ r • b i := by
          simp only [Finsupp.mul_sum, smul_eq_mul]
          refine Finsupp.sum_congr fun i _ ↦ ?_
          rw [mul_left_comm, mul_assoc, ← hv, ← hu]
        _ = 1 := ht
    exact ⟨⟨u, v, huv, by rw [mul_comm, huv]⟩, hu⟩
  · rintro ⟨c, hc⟩ i j
    rw [hc i, hc j, mul_right_comm, mul_assoc]
end TauCeti
namespace Module.IsUnimodular
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
theorem span_singleton_eq_iff {v : M} (hv : Module.IsUnimodular R v) (w : M) :
    R ∙ v = R ∙ w ↔ ∃ c : Rˣ, c • v = w := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (h.symm ▸ Submodule.mem_span_singleton_self w)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
      (h ▸ Submodule.mem_span_singleton_self v)
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hv
    have hab : b * a = 1 := by
      have heq := congrArg f hb
      rw [← ha, map_smul, map_smul] at heq
      simpa [hf] using heq
    exact ⟨⟨a, b, by simpa [mul_comm] using hab, hab⟩, ha⟩
  · rintro ⟨c, rfl⟩
    exact (Submodule.span_singleton_group_smul_eq R c v).symm
end Module.IsUnimodular
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
section
section
open IsLocalRing
namespace WeierstrassCurve.Affine.Point
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [WeierstrassCurve.IsIntegral v.valuationSubring W]
noncomputable def reduction : W.Point → Projective.PointClass (ResidueField v.valuationSubring)
  | 0 => ⟦![0, 1, 0]⟧
  | some x y h =>
    if hx : v x ≤ 1 then
      ⟦![residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩,
        residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩, 1]⟧
    else ⟦![0, 1, 0]⟧
@[simp]
theorem reduction_zero : reduction v (0 : W.Point) = ⟦![0, 1, 0]⟧ := (rfl)
@[simp]
theorem reduction_some_of_valuation_le_one {x y : F} (h : W.Nonsingular x y) (hx : v x ≤ 1) :
    reduction v (some x y h) = ⟦![residue _ ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩,
      residue _ ⟨y, (v.mem_valuationSubring_iff y).mpr
        (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩, 1]⟧ := by
  simp [reduction, hx]
@[simp]
theorem reduction_some_of_one_lt {x y : F} (h : W.Nonsingular x y) (hx : 1 < v x) :
    reduction v (some x y h) = ⟦![0, 1, 0]⟧ := by
  simp [reduction, hx.not_ge]
theorem reduction_some_eq_mk {x y : F} (h : W.Nonsingular x y) {X Y Z : v.valuationSubring}
    (hX : (X : F) = x * Z) (hY : (Y : F) = y * Z) (hu : IsUnit X ∨ IsUnit Y ∨ IsUnit Z) :
    reduction v (some x y h) = ⟦![residue _ X, residue _ Y, residue _ Z]⟧ := by
  have hle : ∀ a : v.valuationSubring, v a ≤ 1 := fun a ↦ (v.mem_valuationSubring_iff _).mp a.2
  have isUnit_iff : ∀ {a : v.valuationSubring}, IsUnit a ↔ v a = 1 :=
    (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one
  rcases le_or_gt (v x) 1 with hx | hx
  ·
    have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
    set a : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
    set b : v.valuationSubring := ⟨y, (v.mem_valuationSubring_iff y).mpr hy⟩
    have hXa : X = a * Z := Subtype.ext hX
    have hYb : Y = b * Z := Subtype.ext hY
    have hZ : IsUnit Z := by
      by_contra hZ
      have hZ1 : v Z < 1 := lt_of_le_of_ne (hle Z) (isUnit_iff.not.mp hZ)
      have hlt : ∀ c : v.valuationSubring, v (c * Z : v.valuationSubring) < 1 := fun c ↦ by
        rw [Subring.coe_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle c)) hZ1
      rcases hu with hX' | hY' | hZ'
      · exact (hlt a).ne (hXa ▸ isUnit_iff.mp hX')
      · exact (hlt b).ne (hYb ▸ isUnit_iff.mp hY')
      · exact hZ hZ'
    rw [reduction_some_of_valuation_le_one v h hx, hXa, hYb, map_mul, map_mul,
      ← Projective.smul_eq _ (hZ.map (residue v.valuationSubring))]
    congr 1
    ext i
    fin_cases i <;> simp [mul_comm, a, b]
  ·
    rw [reduction_some_of_one_lt v h hx]
    have hxy := valuation_x_lt_valuation_y v h.left hx
    have hY1 : v (Y : F) ≤ 1 := hle Y
    have hZ1 : v (Z : F) < 1 := by
      by_contra hZ
      rw [not_lt] at hZ
      rw [hY, map_mul] at hY1
      exact absurd hY1 (not_le.mpr (lt_of_lt_of_le (hx.trans hxy) (le_mul_of_one_le_right' hZ)))
    have hX1 : v (X : F) < 1 := by
      rw [hX, map_mul]
      rcases eq_or_ne (v (Z : F)) 0 with h0 | h0
      · rw [h0, mul_zero]; exact zero_lt_one
      · refine lt_of_lt_of_le ?_ hY1
        rw [hY, map_mul]
        exact mul_lt_mul_of_pos_right hxy (zero_lt_iff.mpr h0)
    have hYu : IsUnit Y := by
      rcases hu with hX' | hY' | hZ'
      · exact absurd (isUnit_iff.mp hX') hX1.ne
      · exact hY'
      · exact absurd (isUnit_iff.mp hZ') hZ1.ne
    rw [(residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hX1),
      (residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr hZ1),
      ← Projective.smul_eq _ (hYu.map (residue v.valuationSubring))]
    congr 1
    ext i
    fin_cases i <;> simp
theorem exists_isUnimodular_toProjective_point_eq (P : W.Point) :
    ∃ X : Fin 3 → v.valuationSubring,
      (integralModel v.valuationSubring W).toProjective.Equation X ∧
        Module.IsUnimodular v.valuationSubring X ∧
          P.toProjective.point = ⟦algebraMap v.valuationSubring F ∘ X⟧ := by
  have heq (X : Fin 3 → v.valuationSubring) :
      (integralModel v.valuationSubring W).toProjective.Equation X ↔
        W.toProjective.Equation (algebraMap v.valuationSubring F ∘ X) := by
    rw [← (integralModel v.valuationSubring W).toProjective.map_equation
      (IsFractionRing.injective v.valuationSubring F)]
    exact Iff.of_eq (congrArg (fun W' : WeierstrassCurve F ↦ W'.toProjective.Equation _)
      (baseChange_integralModel_eq v.valuationSubring W))
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨![0, 1, 0], Projective.equation_zero, IsUnit.isUnimodular_pi (i := 1) (by simp), ?_⟩
    simp [toProjective, ← zero_def, Projective.Point.fromAffine_zero, Projective.Point.zero_point,
      Projective.comp_fin3]
  rcases le_or_gt (v x) 1 with hx | hx
  ·
    have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
    set X : Fin 3 → v.valuationSubring := ![⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩,
      ⟨y, (v.mem_valuationSubring_iff y).mpr hy⟩, 1]
    have hι : algebraMap v.valuationSubring F ∘ X = ![x, y, 1] := by
      simp [X, Projective.comp_fin3]
    refine ⟨X, (heq X).mpr ?_, IsUnit.isUnimodular_pi (i := 2) (by simp [X]), ?_⟩
    · rw [hι, Projective.equation_some]
      exact h.left
    · simp only [hι, toProjective, Projective.Point.fromAffine_some, Projective.Point.mk_point]
  ·
    have hxy := valuation_x_lt_valuation_y v h.left hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact absurd (v.map_zero ▸ hxy) (not_lt_of_ge zero_le)
    have hxy' : v (x / y) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hxy.le zero_le
    have hy' : v (1 / y) ≤ 1 := by
      rw [map_div₀, map_one]
      exact div_le_one_of_le₀ (hx.trans hxy).le zero_le
    set X : Fin 3 → v.valuationSubring := ![⟨x / y, (v.mem_valuationSubring_iff _).mpr hxy'⟩, 1,
      ⟨1 / y, (v.mem_valuationSubring_iff _).mpr hy'⟩]
    have hι : algebraMap v.valuationSubring F ∘ X = y⁻¹ • ![x, y, 1] := by
      ext i
      fin_cases i <;> simp [X, div_eq_inv_mul, hy]
    have hu : IsUnit y⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hy)
    refine ⟨X, (heq X).mpr ?_, IsUnit.isUnimodular_pi (i := 1) (by simp [X]), ?_⟩
    · rw [hι, Projective.equation_smul _ hu, Projective.equation_some]
      exact h.left
    · simp only [hι, Projective.smul_eq _ hu, toProjective, Projective.Point.fromAffine_some,
        Projective.Point.mk_point]
theorem reduction_eq_mk {P : W.Point} {X : Fin 3 → v.valuationSubring}
    (hX : Module.IsUnimodular v.valuationSubring X)
    (hP : P.toProjective.point = ⟦algebraMap v.valuationSubring F ∘ X⟧) :
    reduction v P = ⟦residue v.valuationSubring ∘ X⟧ := by
  obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hX
  rcases P with _ | ⟨x, y, h⟩
  ·
    simp only [toProjective, ← zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point] at hP
    obtain ⟨u, hu⟩ := Quotient.exact hP.symm
    have hX₀ : X 0 = 0 := Subtype.ext (by simpa using (congrFun hu 0).symm)
    have hX₂ : X 2 = 0 := Subtype.ext (by simpa using (congrFun hu 2).symm)
    have hX₁ : IsUnit (X 1) := by
      fin_cases i
      · exact absurd (hX₀ ▸ hi) not_isUnit_zero
      · exact hi
      · exact absurd (hX₂ ▸ hi) not_isUnit_zero
    have hres : residue v.valuationSubring ∘ X = residue v.valuationSubring (X 1) • ![0, 1, 0] := by
      ext j
      fin_cases j <;> simp [hX₀, hX₂]
    rw [← zero_def, reduction_zero, hres, Projective.smul_eq _ (hX₁.map _)]
  ·
    obtain ⟨u, hu⟩ := Quotient.exact hP.symm
    have hXj (j : Fin 3) : (X j : F) = u * ![x, y, 1] j := by
      simpa [Units.smul_def] using (congrFun hu j).symm
    rw [reduction_some_eq_mk v h (X := X 0) (Y := X 1) (Z := X 2)
      (by rw [hXj, hXj]; simp [mul_comm]) (by rw [hXj, hXj]; simp [mul_comm])
      (by fin_cases i <;> simp_all)]
    congr 1
    ext j
    fin_cases j <;> rfl
theorem reduction_eq_zero_iff (P : W.Point) :
    reduction v P = ⟦![0, 1, 0]⟧ ↔ P = 0 ∨ 1 < v P.xCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← zero_def]
  · rcases le_or_gt (v x) 1 with hx | hx
    · simp only [reduction_some_of_valuation_le_one v h hx, xCoord_some, hx.not_gt, or_false]
      exact ⟨fun h0 ↦ (Projective.not_equiv_of_Z_eq_zero_right one_ne_zero rfl
        (Quotient.exact h0)).elim, fun h0 ↦ nomatch h0⟩
    · simp [reduction_some_of_one_lt v h hx, hx]
theorem equation_of_reduction_eq {P : W.Point} {Q : Fin 3 → ResidueField v.valuationSubring}
    (hQ : reduction v P = ⟦Q⟧) :
    ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective.Equation
      Q := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, reduction_zero] at hQ
    exact (Projective.equation_of_equiv (Quotient.exact hQ)).mp Projective.equation_zero
  · rcases le_or_gt (v x) 1 with hx | hx
    · rw [reduction_some_of_valuation_le_one v h hx] at hQ
      refine (Projective.equation_of_equiv (Quotient.exact hQ)).mp ?_
      rw [Projective.equation_some]
      have hM := h.left
      rw [← baseChange_integralModel_eq v.valuationSubring W] at hM
      exact (((integralModel v.valuationSubring W).toAffine.map_equation
        (IsFractionRing.injective v.valuationSubring F) ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
        ⟨y, (v.mem_valuationSubring_iff y).mpr
          (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩).mp hM).map _
    · rw [reduction_some_of_one_lt v h hx] at hQ
      exact (Projective.equation_of_equiv (Quotient.exact hQ)).mp Projective.equation_zero
@[simp]
theorem reduction_neg (P : W.Point) :
    reduction v (-P) =
      ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toProjective.negMap
        (reduction v P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, neg_zero, reduction_zero,
      Projective.negMap_of_Z_eq_zero Projective.nonsingular_zero rfl]
  · rw [neg_some]
    rcases le_or_gt (v x) 1 with hx | hx
    · set M := integralModel v.valuationSubring W
      set c : v.valuationSubring := -⟨y, (v.mem_valuationSubring_iff y).mpr
        (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩ -
          M.a₁ * ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩ - M.a₃
      have hc : ((c : v.valuationSubring) : F) = W.negY x y * 1 := by
        simp [c, Affine.negY, M]
      rw [reduction_some_eq_mk v _ (X := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩) (Y := c)
        (Z := 1) (by simp) hc (Or.inr (Or.inr isUnit_one)),
        reduction_some_of_valuation_le_one v h hx, Projective.negMap_eq]
      congr 1
      ext i
      fin_cases i <;> simp [Projective.neg, Projective.negY, c, M]
    · rw [reduction_some_of_one_lt v _ hx, reduction_some_of_one_lt v h hx,
        Projective.negMap_of_Z_eq_zero Projective.nonsingular_zero rfl]
end WeierstrassCurve.Affine.Point
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
section
private theorem productUnderMorphism {R S H : Type*} [Mul R] [Mul S] [FunLike H R S]
    [MulHomClass H R S] (f : H) (x y : R) : f (x * y) = f x * f y := map_mul f x y
private abbrev integralElementOver (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (x : K) : Prop := IsIntegral R x
section
namespace WeierstrassCurve
namespace VariableChange
variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
private theorem isIntegral_r_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) : integralElementOver R D.r := by
  have hb₆ : (↑D.u : K) ^ 6 * W₂.b₆
      = W₁.b₆ + 2 * D.r * W₁.b₄ + D.r ^ 2 * W₁.b₂ + 4 * D.r ^ 3 := by
    rw [← hD, variableChange_b₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  have hb₈ : (↑D.u : K) ^ 8 * W₂.b₈
      = W₁.b₈ + 3 * D.r * W₁.b₆ + 3 * D.r ^ 2 * W₁.b₄ + D.r ^ 3 * W₁.b₂ + 3 * D.r ^ 4 := by
    rw [← hD, variableChange_b₈]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine ⟨.X ^ 4 + (.C (-(W₁.integralModel R).b₄) * .X ^ 2
      + .C (-(2 * (W₁.integralModel R).b₆) - u₀ ^ 6 * (W₂.integralModel R).b₆) * .X
      + .C (u₀ ^ 8 * (W₂.integralModel R).b₈ - (W₁.integralModel R).b₈)),
    Polynomial.monic_X_pow_add (by compute_degree!), ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [map_add, map_sub, map_neg, productUnderMorphism, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  rw [integralModel_b₄_eq R W₁, integralModel_b₆_eq R W₁, integralModel_b₈_eq R W₁,
    integralModel_b₆_eq R W₂, integralModel_b₈_eq R W₂, hau]
  linear_combination hb₈ - D.r * hb₆
private theorem isIntegral_s_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    integralElementOver R D.s := by
  have ha₂ : (↑D.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - D.s * W₁.a₁ + 3 * D.r - D.s ^ 2 := by
    rw [← hD, variableChange_a₂]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine IsIntegral.of_sq_add_mul_add_eq_zero (b := algebraMap R K (W₁.integralModel R).a₁)
    (c := algebraMap R K (u₀ ^ 2 * (W₂.integralModel R).a₂
      - (W₁.integralModel R).a₂ - 3 * rR)) isIntegral_algebraMap isIntegral_algebraMap ?_
  simp only [map_sub, productUnderMorphism, map_pow, map_ofNat]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₂_eq R W₂, hau, hrR]
  linear_combination ha₂
private theorem isIntegral_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    integralElementOver R D.t := by
  have ha₆ : (↑D.u : K) ^ 6 * W₂.a₆ = W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3
      - D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [← hD, variableChange_a₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R K ((W₁.integralModel R).a₃ + rR * (W₁.integralModel R).a₁))
    (c := algebraMap R K (u₀ ^ 6 * (W₂.integralModel R).a₆
      - ((W₁.integralModel R).a₆ + rR * (W₁.integralModel R).a₄
        + rR ^ 2 * (W₁.integralModel R).a₂ + rR ^ 3)))
    isIntegral_algebraMap isIntegral_algebraMap ?_
  simp only [map_add, map_sub, productUnderMorphism, map_pow]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₃_eq R W₁,
    integralModel_a₄_eq R W₁, integralModel_a₆_eq R W₁, integralModel_a₆_eq R W₂, hau, hrR]
  linear_combination ha₆
section Descent
variable [IsIntegrallyClosedIn R K]
theorem isInteger_r_s_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) :
    IsLocalization.IsInteger R D.r ∧ IsLocalization.IsInteger R D.s ∧
      IsLocalization.IsInteger R D.t := by
  obtain ⟨rR, hrR⟩ :=
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_r_of_smul_eq R D hD u₀ hau)
  exact ⟨⟨rR, hrR⟩,
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_s_of_smul_eq R D hD u₀ hau rR hrR),
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_t_of_smul_eq R D hD u₀ hau rR hrR)⟩
theorem exists_baseChange_eq_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : Rˣ)
    (hau : algebraMap R K ↑u₀ = ↑D.u) : ∃ C₀ : VariableChange R, C₀.baseChange K = D := by
  obtain ⟨⟨rR, hrR⟩, ⟨sR, hsR⟩, ⟨tR, htR⟩⟩ := isInteger_r_s_t_of_smul_eq R D hD (↑u₀) hau
  exact ⟨⟨u₀, rR, sR, tR⟩, VariableChange.ext (Units.ext hau) hrR hsR htR⟩
end Descent
end VariableChange
theorem exists_smul_isIntegral (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, IsIntegral R (C • W) := by
  let _ := (IsFractionRing.injective R K).isDomain
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hb₀ : algebraMap R K (b : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have key : ∀ (i : Fin 5) (n : ℕ), IsLocalization.IsInteger R
      (algebraMap R K (b : R) ^ (n + 1) * ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆] i) := by
    intro i n
    have hi := hb i
    rw [Algebra.smul_def] at hi
    rw [pow_succ, mul_assoc]
    exact IsLocalization.isInteger_mul ⟨(b : R) ^ n, by rw [map_pow]⟩ hi
  refine ⟨⟨(Units.mk0 _ hb₀)⁻¹, 0, 0, 0⟩, isIntegral_of_exists_lift R ?_ ?_ ?_ ?_ ?_⟩
  · simpa [IsLocalization.IsInteger, variableChange_a₁] using key 0 0
  · simpa [IsLocalization.IsInteger, variableChange_a₂] using key 1 1
  · simpa [IsLocalization.IsInteger, variableChange_a₃] using key 2 2
  · simpa [IsLocalization.IsInteger, variableChange_a₄] using key 3 3
  · simpa [IsLocalization.IsInteger, variableChange_a₆] using key 4 5
theorem isIntegral_smul_of_exists_lift {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] {W : WeierstrassCurve K} [IsIntegral R W] {C : VariableChange K}
    (hu : ∃ u : R, algebraMap R K u = ↑C.u⁻¹) (hr : ∃ r : R, algebraMap R K r = C.r)
    (hs : ∃ s : R, algebraMap R K s = C.s) (ht : ∃ t : R, algebraMap R K t = C.t) :
    IsIntegral R (C • W) := by
  obtain ⟨V, rfl⟩ := ‹IsIntegral R W›.integral
  obtain ⟨u, hu⟩ := hu
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  refine isIntegral_of_exists_lift R ⟨u * (V.a₁ + 2 * s), ?_⟩
    ⟨u ^ 2 * (V.a₂ - s * V.a₁ + 3 * r - s ^ 2), ?_⟩ ⟨u ^ 3 * (V.a₃ + r * V.a₁ + 2 * t), ?_⟩
    ⟨u ^ 4 * (V.a₄ - s * V.a₃ + 2 * r * V.a₂ - (t + r * s) * V.a₁ + 3 * r ^ 2 - 2 * s * t), ?_⟩
    ⟨u ^ 6 * (V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - t * V.a₃ - t ^ 2 - r * t * V.a₁), ?_⟩ <;>
  simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, baseChange, map_ofNat, hu, hr, hs, ht]
private theorem baseChange_smul_integralModel (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    (C • W.integralModel R)⁄K = C.baseChange K • W := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, VariableChange.baseChange, map_variableChange]
instance isIntegral_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    IsIntegral R (C.baseChange K • W) :=
  ⟨⟨C • W.integralModel R, (baseChange_smul_integralModel R W C).symm⟩⟩
theorem integralModel_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (C : VariableChange R) : (C.baseChange K • W).integralModel R = C • W.integralModel R :=
  map_injective (FaithfulSMul.algebraMap_injective R K) <|
    (baseChange_integralModel_eq R _).trans (baseChange_smul_integralModel R W C).symm
theorem IsIntegral.of_isScalarTower {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R K] [Algebra R S] [Algebra S K] [IsScalarTower R S K] (W : WeierstrassCurve K)
    [IsIntegral R W] : IsIntegral S W :=
  ⟨(integralModel R W).map (algebraMap R S),
    (((integralModel R W).map_baseChange (Algebra.ofId S K)).trans
      (baseChange_integralModel_eq R W)).symm⟩
theorem integralModel_eq_of_baseChange_eq {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] {W : WeierstrassCurve K} [IsIntegral R W]
    {W₀ : WeierstrassCurve R} (h : W₀.baseChange K = W) : integralModel R W = W₀ :=
  map_injective (FaithfulSMul.algebraMap_injective R K)
    ((baseChange_integralModel_eq R W).trans h.symm)
instance isIntegral_baseChange_of_isScalarTower {R S K : Type*} [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    (W : WeierstrassCurve R) : IsIntegral S (W.baseChange K) :=
  ⟨W.map (algebraMap R S), (W.map_baseChange (Algebra.ofId S K)).symm⟩
@[simp]
theorem integralModel_baseChange_eq_map {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K] [FaithfulSMul S K]
    (W : WeierstrassCurve R) :
    integralModel S (W.baseChange K) = W.map (algebraMap R S) :=
  integralModel_eq_of_baseChange_eq (W.map_baseChange (Algebra.ofId S K))
@[simp]
theorem integralModel_baseChange_self {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
    [FaithfulSMul R K] (W : WeierstrassCurve R) :
    (W.baseChange K).integralModel R = W :=
  integralModel_eq_of_baseChange_eq rfl
section BaseChange
variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Algebra R K] [Algebra R S]
theorem baseChange_map_integralModel [CommRing L] [Algebra S L] [Algebra K L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] :
    ((integralModel R W).map (algebraMap R S)).baseChange L = W.baseChange L := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, baseChange, map_map, map_map, hRS]
theorem IsIntegral.baseChange [Field L] [Algebra S L] [Algebra K L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.baseChange L) :=
  ⟨(integralModel R W).map (algebraMap R S), (baseChange_map_integralModel hRS W).symm⟩
theorem integralModel_baseChange [Field L] [Algebra S L] [Algebra K L] [FaithfulSMul S L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] [IsIntegral S (W.baseChange L)] :
    integralModel S (W.baseChange L) = (integralModel R W).map (algebraMap R S) :=
  integralModel_eq_of_baseChange_eq (baseChange_map_integralModel hRS W)
end BaseChange
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
section
section
namespace WeierstrassCurve.Projective
variable {F : Type*} [Field F] {W : Projective F}
theorem equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero (hΔ : W.Δ ≠ 0) {P : Fin 3 → F}
    (hP : P ≠ 0) : W.Equation P ↔ W.Nonsingular P := by
  refine ⟨fun h ↦ ?_, And.left⟩
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := X_eq_zero_of_Z_eq_zero h hz
    have hy : P 1 ≠ 0 := fun hy ↦ hP (funext fun k ↦ by fin_cases k <;> assumption)
    rw [nonsingular_of_Z_eq_zero hz]
    exact ⟨h, Or.inr (by simpa [hx] using hy)⟩
  · rw [nonsingular_of_Z_ne_zero hz, ← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
      ← equation_of_Z_ne_zero hz]
    exact h
theorem equation_iff_nonsingular_of_ne_zero [W.IsElliptic] {P : Fin 3 → F} (hP : P ≠ 0) :
    W.Equation P ↔ W.Nonsingular P :=
  equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero (W.coe_Δ' ▸ W.Δ'.ne_zero) hP
theorem ne_zero_of_nonsingular {R : Type*} [CommRing R] {W' : Projective R} {P : Fin 3 → R}
    (hP : W'.Nonsingular P) : P ≠ 0 :=
  fun h ↦ by simp [h, nonsingular_iff] at hP
section LocalRing
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] {W' : Projective R}
theorem nonsingular_map_of_nonsingular_map_residue {P : Fin 3 → R} (hP : W'.Equation P)
    (h : (W'.map (residue R)).Nonsingular (residue R ∘ P)) {S : Type*} [CommRing S]
    [Nontrivial S] (f : R →+* S) : (W'.map f).Nonsingular (f ∘ P) := by
  have key (p : MvPolynomial (Fin 3) R)
      (hp : MvPolynomial.eval (residue R ∘ P) (p.map (residue R)) ≠ 0) :
      MvPolynomial.eval (f ∘ P) (p.map f) ≠ 0 := by
    rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at hp ⊢
    exact (((residue_ne_zero_iff_isUnit _).mp hp).map f).ne_zero
  refine ⟨hP.map f, ?_⟩
  have h := h.right
  simp only [map_polynomialX, map_polynomialY, map_polynomialZ] at h ⊢
  exact h.imp (key _) (Or.imp (key _) (key _))
end LocalRing
end WeierstrassCurve.Projective
end
end
