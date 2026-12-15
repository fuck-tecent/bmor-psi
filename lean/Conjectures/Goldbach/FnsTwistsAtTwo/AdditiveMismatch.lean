import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveCharacters

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates RadicalBase AdditiveRootCases QuarticSeparation
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- A Frey model together with a selected root and the bounds used in the additive
inertia comparison. -/
structure AdditiveFreyModel (v : Valuation L Γ₀) (B : RadicalBasis L) where
  a : ℤ
  b : ℤ
  d : ℤ
  s : ℤ
  index : Fin 13
  twist_dvd : d ∣ 6
  sign : s = 1 ∨ s = -1
  parity : Odd (a ^ 2 + b ^ 3) ∨ Odd b
  disc_bound : v (2 : L) ^ 3 ≤ v ((a : L) ^ 2 + (b : L) ^ 3)
  selected : LocalRoot v B a b ((s : L) * (approximateRoot index).eval B) (approximateRootLevel index)

namespace AdditiveFreyModel

variable {v : Valuation L Γ₀} {B : RadicalBasis L}

abbrev curve (M : AdditiveFreyModel v B) := freyCurve M.a M.b M.d

abbrev root (M : AdditiveFreyModel v B) : L := M.selected.resolvent.root M.selected.index

def xCoord (M : AdditiveFreyModel v B) : L := (M.d : L) * M.root

def classIndex (M : AdditiveFreyModel v B) : Fin 4 := twistClass M.index M.d

theorem twist_ne_zero (M : AdditiveFreyModel v B) : M.d ≠ 0 :=
  ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) M.twist_dvd

theorem xCoord_ne_zero (M : AdditiveFreyModel v B) (h2 : v 2 < 1) : M.xCoord ≠ 0 :=
  mul_ne_zero (by exact_mod_cast M.twist_ne_zero) (M.selected.root_ne_zero h2)

theorem good_model (M : AdditiveFreyModel v B) (h2 : v 2 < 1) :
    HasSupersingularModel v M.curve ∧ (M.curve.baseChange L).Δ ≠ 0 :=
  frey_supersingular_of_disc_bound v h2 M.twist_ne_zero M.disc_bound

def slope (M : AdditiveFreyModel v B) (y : L) : L :=
  (3 * M.xCoord ^ 2 + 3 * (M.d : L) ^ 2 * (M.b : L)) / (2 * y)

theorem slope_sq (M : AdditiveFreyModel v B) {y : L}
    (hy : (M.curve.toAffine.baseChange L).Nonsingular M.xCoord y)
    (ht : (3 : ℕ) • Point.some M.xCoord y hy = 0) : M.slope y ^ 2 = 3 * M.xCoord :=
  (frey_three_slope_square hy ht).2

theorem exists_three_point (M : AdditiveFreyModel v B) (h2 : v 2 < 1) :
    ∃ y, ∃ hy : (M.curve.toAffine.baseChange L).Nonsingular M.xCoord y,
      (3 : ℕ) • Point.some M.xCoord y hy = 0 := by
  obtain ⟨y, hy, -, ht⟩ := frey_three_point_of_quartic
    (M.selected.resolvent.quartic_zero M.selected.index) (M.good_model h2).2
  exact ⟨y, hy, ht⟩

/-- On the projective kernel, fixing one slope is equivalent to fixing all the
three-torsion on the curve. -/
theorem all_three_fixed_iff_slope_fixed (M : AdditiveFreyModel v B) (h2 : v 2 < 1)
    (g : L ≃ₐ[ℚ] L) (hroot : ∀ i, g (M.selected.resolvent.root i) = M.selected.resolvent.root i)
    {y : L} (hy : (M.curve.toAffine.baseChange L).Nonsingular M.xCoord y)
    (ht : (3 : ℕ) • Point.some M.xCoord y hy = 0) :
    (∀ P : GeometricPoint M.curve, (3 : ℕ) • P = 0 →
      Point.map (W' := M.curve.toAffine) g.toAlgHom P = P) ↔ g (M.slope y) = M.slope y := by
  let f := Point.map (W' := M.curve.toAffine) g.toAlgHom
  have hx : g M.xCoord = M.xCoord := by
    simp only [xCoord, map_mul, map_intCast, hroot]
  have hnum : g (3 * M.xCoord ^ 2 + 3 * (M.d : L) ^ 2 * (M.b : L)) =
      3 * M.xCoord ^ 2 + 3 * (M.d : L) ^ 2 * (M.b : L) := by
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat, hx]
  have hsy := frey_three_slope_square hy ht
  have hsl := M.slope_sq hy ht
  have hm : M.slope y ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, zero_eq_mul] at hsl
    exact (M.xCoord_ne_zero h2) (hsl.resolve_left (by norm_num))
  constructor
  · intro hfix
    have hfixP := hfix (Point.some M.xCoord y hy) ht
    rw [Point.map_some, Point.some.injEq] at hfixP
    have hyfix : g y = y := hfixP.2
    simp only [slope, map_div₀, hnum, map_mul, map_ofNat, hyfix]
  · intro hfix
    have hrel : M.slope y * (2 * y) = 3 * M.xCoord ^ 2 + 3 * (M.d : L) ^ 2 * (M.b : L) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsy.1)
    have hh := congrArg g hrel
    rw [map_mul, hfix, hnum, ← hrel, map_mul, map_ofNat] at hh
    have hyfix : g y = y := mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ hm hh)
    have hPfix : f (Point.some M.xCoord y hy) = Point.some M.xCoord y hy := by
      rw [show f = Point.map (W' := M.curve.toAffine) g.toAlgHom from rfl, Point.map_some, Point.some.injEq]
      exact ⟨hx, hyfix⟩
    exact fun P hP => fixes_three_of_signs f
      (frey_three_action_signs M.twist_ne_zero M.selected.resolvent g hroot)
      (Point.some_ne_zero hy) ht hPfix hP

end AdditiveFreyModel

/-- A congruence between additive Frey models identifies the twist classes in the
certificate table. -/
theorem additive_models_class_eq (v : Valuation L Γ₀) (h2 : v 2 < 1) (B : Realization L)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (M N : AdditiveFreyModel v B.basis)
    (hfit : TorsionCongruent p M.curve N.curve) : M.classIndex = N.classIndex := by
  by_contra hne
  have hv := Values.of_two (R := B.basis) (v := v) h2
  obtain ⟨g, hres, hfix, hneg⟩ := reference_classes_separated v h2 B.basis hne
  let RM := (referenceRoot M.classIndex).eval B.basis
  let RN := (referenceRoot N.classIndex).eval B.basis
  have hRM := referenceRoot_ne_zero v hv M.classIndex
  have hRN := referenceRoot_ne_zero v hv N.classIndex
  obtain ⟨rM, hrM⟩ := IsAlgClosed.exists_pow_nat_eq (M.xCoord / RM) two_pos
  obtain ⟨rN, hrN⟩ := IsAlgClosed.exists_pow_nat_eq (N.xCoord / RN) two_pos
  have hrM₀ : rM ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hrM
    exact div_ne_zero (M.xCoord_ne_zero h2) hRM hrM.symm
  have hrN₀ : rN ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hrN
    exact div_ne_zero (N.xCoord_ne_zero h2) hRN hrN.symm
  have hgrM := fixes_sqrt_actual_to_class v h2 B M.twist_dvd M.sign M.index M.selected M.parity
    g hres hfix hrM
  have hgrN := fixes_sqrt_actual_to_class v h2 B N.twist_dvd N.sign N.index N.selected N.parity
    g hres hfix hrN
  have hroots (A : AdditiveFreyModel v B.basis) : ∀ i, g (A.selected.resolvent.root i) = A.selected.resolvent.root i :=
    local_root_fixed v h2 A.selected A.parity g hres (hfix _ (pi_mem _))
      (hfix _ (mul_mem ((radicalField B.basis).intCast_mem A.s) (expression_mem _ _)))
  obtain ⟨yM, hyM, htM⟩ := M.exists_three_point h2
  obtain ⟨yN, hyN, htN⟩ := N.exists_three_point h2
  have hmM := M.slope_sq hyM htM
  have hmN := N.slope_sq hyN htN
  have hM₀ : M.slope yM ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hmM
    exact mul_ne_zero (by norm_num) (M.xCoord_ne_zero h2) hmM.symm
  have hN₀ : N.slope yN ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hmN
    exact mul_ne_zero (by norm_num) (N.xCoord_ne_zero h2) hmN.symm
  have hThree (A : AdditiveFreyModel v B.basis) :=
    frey_inertia_fixes_three_iff v h2 hp hp₃ (A.good_model h2).1 (A.good_model h2).2 g hres
  have hsgn : g (M.slope yM) = M.slope yM ↔ g (N.slope yN) = N.slope yN :=
    (M.all_three_fixed_iff_slope_fixed h2 g (hroots M) hyM htM).symm.trans ((hThree M).symm.trans
      ((fixes_torsion_iff hfit g).trans ((hThree N).trans
        (N.all_three_fixed_iff_slope_fixed h2 g (hroots N) hyN htN))))
  let w := (M.slope yM * rN) / (N.slope yN * rM)
  have hw₀ : w ≠ 0 := div_ne_zero (mul_ne_zero hM₀ hrN₀) (mul_ne_zero hN₀ hrM₀)
  have hw : w ^ 2 = RM / RN := by
    dsimp only [w]
    rw [div_pow, mul_pow, mul_pow, hmM, hmN, hrM, hrN]
    field_simp [M.xCoord_ne_zero h2, N.xCoord_ne_zero h2]
  have hs (A : AdditiveFreyModel v B.basis) (y : L) (h : A.slope y ^ 2 = 3 * A.xCoord) :
      g (A.slope y) = A.slope y ∨ g (A.slope y) = -A.slope y := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, h]
    simp only [AdditiveFreyModel.xCoord, map_mul, map_intCast, map_ofNat, hroots A]
  have hgw : g w = w := by
    rcases hs M yM hmM with hh | hh
    · simp only [w, map_div₀, map_mul, hgrM, hgrN, hh, hsgn.mp hh]
    · have hh' : g (N.slope yN) = -N.slope yN := by
        rcases hs N yN hmN with h | h
        · exact (hM₀ (by linear_combination ((hsgn.mpr h).symm.trans hh) / 2)).elim
        · exact h
      simp only [w, map_div₀, map_mul, hgrM, hgrN, hh, hh', neg_mul, neg_div_neg_eq]
  exact hw₀ (by linear_combination (hgw.symm.trans (hneg w hw)) / 2)

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
