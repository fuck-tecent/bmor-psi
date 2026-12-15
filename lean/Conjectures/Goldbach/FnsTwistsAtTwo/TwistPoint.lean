import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionChange

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

section Scaling

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private def freyTwistScale (u : Kˣ) : VariableChange K := ⟨u, 0, 0, 0⟩

private lemma freyTwistScale_x (u : Kˣ) (x : K) : changeX (freyTwistScale u) x = x / (u : K) ^ 2 := by
  simp [freyTwistScale, changeX]

private lemma freyTwistScale_y (u : Kˣ) (x y : K) :
    changeY (freyTwistScale u) x y = y / (u : K) ^ 3 := by
  simp [freyTwistScale, changeY]

private theorem scale_points_intertwines_fixed (u : Kˣ) {E F : WeierstrassCurve k}
    (hC : freyTwistScale u • E.baseChange K = F.baseChange K)
    (g : K ≃ₐ[k] K) (hg : g (u : K) = (u : K)) (P : (E.toAffine.baseChange K).Point) :
    changePointBetween (freyTwistScale u) hC (Point.map (W' := E.toAffine) g.toAlgHom P) =
      Point.map (W' := F.toAffine) g.toAlgHom (changePointBetween (freyTwistScale u) hC P) := by
  cases P with
  | zero => simp only [← Point.zero_def, map_zero]
  | some x y h =>
    rw [Point.map_some, changePointBetween_some, changePointBetween_some, Point.map_some, Point.some.injEq]
    constructor
    · simp only [freyTwistScale_x, map_div₀, map_pow, AlgEquiv.coe_toAlgHom, hg]
    · simp only [freyTwistScale_y, map_div₀, map_pow, AlgEquiv.coe_toAlgHom, hg]

private theorem scale_points_intertwines_neg (u : Kˣ) {E F : WeierstrassCurve k}
    (hC : freyTwistScale u • E.baseChange K = F.baseChange K)
    (h₁ : (F.baseChange K).a₁ = 0) (h₃ : (F.baseChange K).a₃ = 0)
    (g : K ≃ₐ[k] K) (hg : g (u : K) = -(u : K)) (P : (E.toAffine.baseChange K).Point) :
    changePointBetween (freyTwistScale u) hC (Point.map (W' := E.toAffine) g.toAlgHom P) =
      -(Point.map (W' := F.toAffine) g.toAlgHom (changePointBetween (freyTwistScale u) hC P)) := by
  cases P with
  | zero => simp only [← Point.zero_def, map_zero, neg_zero]
  | some x y h =>
    have hNeg (x y : K) : (F.toAffine.baseChange K).negY x y = -y := by
      simp only [negY, h₁, h₃, zero_mul, sub_zero]
    have hCube : (-(u : K)) ^ 3 = -((u : K) ^ 3) := by ring
    rw [Point.map_some, changePointBetween_some, changePointBetween_some, Point.map_some,
      Point.neg_some, Point.some.injEq]
    constructor
    · simp only [freyTwistScale_x, map_div₀, map_pow, AlgEquiv.coe_toAlgHom, hg, neg_sq]
    · rw [hNeg]
      simp only [freyTwistScale_y, map_div₀, map_pow, AlgEquiv.coe_toAlgHom, hg, hCube, div_neg, neg_neg]

end Scaling

private abbrev L := AlgebraicClosure ℚ

private lemma freyCurve_baseChange (a b d : ℤ) : (freyCurve a b d).baseChange L =
    ⟨0, 0, 0, 3 * ((d : L) ^ 2 * (b : L)), -2 * ((d : L) ^ 3 * (a : L))⟩ := by
  ext <;> norm_num [freyCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

private lemma freyTwistScale_smul (a b : ℤ) {d d₀ : ℤ} (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) :
    freyTwistScale u • (freyCurve a b d).baseChange L = (freyCurve a b d₀).baseChange L := by
  have h₂ : (d : L) ^ 2 = (u : L) ^ 4 * (d₀ : L) ^ 2 := by rw [← hu, mul_pow, ← pow_mul]
  have h₃ : (d : L) ^ 3 = (u : L) ^ 6 * (d₀ : L) ^ 3 := by rw [← hu, mul_pow, ← pow_mul]
  rw [freyCurve_baseChange a b d, freyCurve_baseChange a b d₀]
  ext <;> simp [freyTwistScale, variableChange_def, Units.val_inv_eq_inv_val]
  · rw [h₂]
    field_simp
  · rw [h₃]
    field_simp

/-- Scaling by a square root of `d / d₀` identifies the two Frey twists over `L`. -/
abbrev freyTwistPointEquiv (a b : ℤ) {d d₀ : ℤ} (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) :
    GeometricPoint (freyCurve a b d) ≃+ GeometricPoint (freyCurve a b d₀) :=
  changePointBetween (freyTwistScale u) (freyTwistScale_smul a b u hu)

/-- A Galois element fixing the square root commutes with the twist equivalence. -/
theorem freyTwistPointEquiv_intertwines_fixed (a b : ℤ) {d d₀ : ℤ} (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) (g : L ≃ₐ[ℚ] L) (hg : g (u : L) = (u : L))
    (P : GeometricPoint (freyCurve a b d)) :
    freyTwistPointEquiv a b u hu (Point.map (W' := (freyCurve a b d).toAffine) g.toAlgHom P) =
      Point.map (W' := (freyCurve a b d₀).toAffine) g.toAlgHom (freyTwistPointEquiv a b u hu P) :=
  scale_points_intertwines_fixed u (freyTwistScale_smul a b u hu) g hg P

/-- Conjugating the square root changes the sign in the intertwining relation. -/
theorem freyTwistPointEquiv_intertwines_neg (a b : ℤ) {d d₀ : ℤ} (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) (g : L ≃ₐ[ℚ] L) (hg : g (u : L) = -(u : L))
    (P : GeometricPoint (freyCurve a b d)) :
    freyTwistPointEquiv a b u hu (Point.map (W' := (freyCurve a b d).toAffine) g.toAlgHom P) =
      -(Point.map (W' := (freyCurve a b d₀).toAffine) g.toAlgHom (freyTwistPointEquiv a b u hu P)) := by
  exact scale_points_intertwines_neg u (freyTwistScale_smul a b u hu)
    (congrArg WeierstrassCurve.a₁ (freyCurve_baseChange a b d₀))
    (congrArg WeierstrassCurve.a₃ (freyCurve_baseChange a b d₀)) g hg P

private lemma fourth_fixes_twist_scale {d d₀ : ℤ} (hd₀ : d₀ ≠ 0) (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) (g : L ≃ₐ[ℚ] L) : (g ^ 4) (u : L) = (u : L) := by
  have hd₀' : (d₀ : L) ≠ 0 := by exact_mod_cast hd₀
  have hu_sq : (g (u : L)) ^ 2 = (u : L) ^ 2 := by
    apply mul_right_cancel₀ hd₀'
    calc
      (g (u : L)) ^ 2 * (d₀ : L) = g ((u : L) ^ 2 * (d₀ : L)) := by
        rw [map_mul, map_pow, map_intCast]
      _ = (u : L) ^ 2 * (d₀ : L) := by rw [hu, map_intCast]
  have hgg : g (g (u : L)) = (u : L) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  calc
    (g ^ 4) (u : L) = ((g ^ 2) ^ 2) (u : L) := by rw [← pow_mul]
    _ = g (g (g (g (u : L)))) := by simp only [pow_two, AlgEquiv.mul_apply]
    _ = (u : L) := by rw [hgg, hgg]

private def torsionEquivOfPointEquiv (p : ℕ) {E F : WeierstrassCurve ℚ}
    (e : GeometricPoint E ≃+ GeometricPoint F) : torsion p E ≃+ torsion p F where
  toFun P := ⟨e P.val, by
    change (p : ℤ) • e P.val = 0
    rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩
  invFun Q := ⟨e.symm Q.val, by
    change (p : ℤ) • e.symm Q.val = 0
    rw [← map_zsmul, show (p : ℤ) • Q.val = 0 from Q.property, map_zero]⟩
  left_inv P := Subtype.ext (e.symm_apply_apply P.val)
  right_inv Q := Subtype.ext (e.apply_symm_apply Q.val)
  map_add' P Q := Subtype.ext (e.map_add P.val Q.val)

private theorem torsion_equiv_intertwines (p : ℕ) {E F : WeierstrassCurve ℚ}
    (e : GeometricPoint E ≃+ GeometricPoint F) (g : L ≃ₐ[ℚ] L)
    (he : ∀ P : GeometricPoint E, e (Point.map (W' := E.toAffine) g.toAlgHom P) =
      Point.map (W' := F.toAffine) g.toAlgHom (e P)) (P : torsion p E) :
    torsionEquivOfPointEquiv p e (torsionAction p E g P) =
      torsionAction p F g (torsionEquivOfPointEquiv p e P) :=
  Subtype.ext (he P.val)

private theorem torsion_equiv_intertwines_neg (p : ℕ) {E F : WeierstrassCurve ℚ}
    (e : GeometricPoint E ≃+ GeometricPoint F) (g : L ≃ₐ[ℚ] L)
    (he : ∀ P : GeometricPoint E, e (Point.map (W' := E.toAffine) g.toAlgHom P) =
      -(Point.map (W' := F.toAffine) g.toAlgHom (e P))) (P : torsion p E) :
    torsionEquivOfPointEquiv p e (torsionAction p E g P) =
      -(torsionAction p F g (torsionEquivOfPointEquiv p e P)) :=
  Subtype.ext (he P.val)

/-- The change between two Frey twists restricted to p-torsion. -/
abbrev freyTwistTorsionEquiv (p : ℕ) (a b : ℤ) {d d₀ : ℤ} (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) :
    torsion p (freyCurve a b d) ≃+ torsion p (freyCurve a b d₀) :=
  torsionEquivOfPointEquiv p (freyTwistPointEquiv a b u hu)

/-- The signed intertwining relation on the torsion subgroups of two twists. -/
theorem freyTwistTorsionEquiv_intertwines_neg (p : ℕ) (a b : ℤ) {d d₀ : ℤ} (u : Lˣ)
    (hu : (u : L) ^ 2 * (d₀ : L) = (d : L)) (g : L ≃ₐ[ℚ] L) (hg : g (u : L) = -(u : L))
    (P : torsion p (freyCurve a b d)) :
    freyTwistTorsionEquiv p a b u hu (torsionAction p (freyCurve a b d) g P) =
      -(torsionAction p (freyCurve a b d₀) g (freyTwistTorsionEquiv p a b u hu P)) :=
  torsion_equiv_intertwines_neg p (freyTwistPointEquiv a b u hu) g
    (freyTwistPointEquiv_intertwines_neg a b u hu g hg) P

/-- Two nonzero Frey twists have a torsion equivalence commuting with every fourth power
in the absolute Galois group. -/
theorem exists_frey_twist_torsion_equiv_fourth (p : ℕ) (a b : ℤ) {d d₀ : ℤ}
    (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) :
    ∃ e : torsion p (freyCurve a b d) ≃+ torsion p (freyCurve a b d₀),
      ∀ (g : L ≃ₐ[ℚ] L) P, e (torsionAction p (freyCurve a b d) (g ^ 4) P) =
        torsionAction p (freyCurve a b d₀) (g ^ 4) (e P) := by
  have hd' : (d : L) ≠ 0 := by exact_mod_cast hd
  have hd₀' : (d₀ : L) ≠ 0 := by exact_mod_cast hd₀
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((d : L) / (d₀ : L)) (n := 2) (by decide)
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hw
    exact div_ne_zero hd' hd₀' hw.symm
  let u : Lˣ := Units.mk0 w hw₀
  have hu : (u : L) ^ 2 * (d₀ : L) = (d : L) := by
    change w ^ 2 * (d₀ : L) = (d : L)
    rw [hw, div_mul_cancel₀ _ hd₀']
  refine ⟨freyTwistTorsionEquiv p a b u hu, fun g P => ?_⟩
  exact torsion_equiv_intertwines p (freyTwistPointEquiv a b u hu) (g ^ 4)
    (freyTwistPointEquiv_intertwines_fixed a b u hu (g ^ 4) (fourth_fixes_twist_scale hd₀ u hu g)) P

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
