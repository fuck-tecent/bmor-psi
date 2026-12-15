import Conjectures.Goldbach.FnsTwistsAtTwo.InertiaAction
import Conjectures.Goldbach.FnsTwistsAtTwo.ThreeTorsionPoints
import Conjectures.Goldbach.FnsTwistsAtTwo.ResolventAction

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine QuarticSeparation
open scoped Classical

noncomputable section

private abbrev L := AlgebraicClosure ℚ

theorem frey_baseChange_short {K : Type*} [Field K] [Algebra ℚ K] (a b d : ℤ) :
    (freyCurve a b d).baseChange K =
      shortModel (3 * (d : K) ^ 2 * (b : K)) (-2 * (d : K) ^ 3 * (a : K)) := by
  ext <;> simp only [freyCurve, shortModel, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, map_mul, map_ofNat, map_pow, map_neg, map_intCast, mul_assoc]

private theorem frey_three_quartic {a b d : ℤ} (hd : d ≠ 0) {x y : L}
    (hxy : ((freyCurve a b d).toAffine.baseChange L).Nonsingular x y)
    (ht : (3 : ℕ) • Point.some x y hxy = 0) :
    quartic (a : L) (b : L) (x / (d : L)) = 0 := by
  have hW := frey_baseChange_short (K := L) a b d
  have hdL : (d : L) ≠ 0 := by exact_mod_cast hd
  let W := (freyCurve a b d).baseChange L
  change W.toAffine.Nonsingular x y at hxy
  have ht' : ∃ h : (shortModel (3 * (d : L) ^ 2 * (b : L))
      (-2 * (d : L) ^ 3 * (a : L))).toAffine.Nonsingular x y,
      (3 : ℕ) • Point.some x y h = 0 := by
    rw [← hW]
    exact ⟨hxy, ht⟩
  obtain ⟨hxy', hthree⟩ := ht'
  have hq := (three_torsion_iff hxy' (three_torsion_slope_square hxy' hthree).1).mp hthree
  unfold quartic
  field_simp
  linear_combination hq / 3

theorem frey_three_point_of_quartic {a b d : ℤ} {z : L} (hq : quartic (a : L) (b : L) z = 0)
    (hΔ : ((freyCurve a b d).baseChange L).Δ ≠ 0) :
    ∃ y, ∃ hxy : ((freyCurve a b d).toAffine.baseChange L).Nonsingular ((d : L) * z) y,
      y ≠ 0 ∧ (3 : ℕ) • Point.some ((d : L) * z) y hxy = 0 := by
  change ∃ y, ∃ hxy : ((freyCurve a b d).baseChange L).toAffine.Nonsingular ((d : L) * z) y,
    y ≠ 0 ∧ (3 : ℕ) • Point.some ((d : L) * z) y hxy = 0
  rw [frey_baseChange_short] at hΔ ⊢
  apply three_torsion_of_quartic_root hΔ
  unfold quartic at hq
  field_simp
  linear_combination (d : L) ^ 4 * hq

theorem frey_three_slope_square {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    {a b d : ℤ} {x y : K}
    (hxy : ((freyCurve a b d).toAffine.baseChange K).Nonsingular x y)
    (ht : (3 : ℕ) • Point.some x y hxy = 0) :
    y ≠ 0 ∧ ((3 * x ^ 2 + 3 * (d : K) ^ 2 * (b : K)) / (2 * y)) ^ 2 = 3 * x := by
  have hW := frey_baseChange_short (K := K) a b d
  have ht' : ∃ h : (shortModel (3 * (d : K) ^ 2 * (b : K))
      (-2 * (d : K) ^ 3 * (a : K))).toAffine.Nonsingular x y,
      (3 : ℕ) • Point.some x y h = 0 := by
    rw [← hW]
    exact ⟨hxy, ht⟩
  obtain ⟨h, hh⟩ := ht'
  exact three_torsion_slope_square h hh

theorem frey_three_action_signs {a b d : ℤ} (hd : d ≠ 0)
    (R : Resolvent (a : L) (b : L)) (g : L ≃ₐ[ℚ] L)
    (hfix : ∀ i, g (R.root i) = R.root i) (P : GeometricPoint (freyCurve a b d))
    (hP : (3 : ℕ) • P = 0) :
    let G := Point.map (W' := (freyCurve a b d).toAffine) g.toAlgHom
    G P = P ∨ G P = -P := by
  let E := (freyCurve a b d).toAffine
  let G := Point.map (W' := E) g.toAlgHom
  cases P with
  | zero => exact Or.inl (map_zero G)
  | some x y hxy =>
    have hdL : (d : L) ≠ 0 := by exact_mod_cast hd
    obtain ⟨i, hi⟩ := (R.quartic_zero_iff _).mp (frey_three_quartic hd hxy hP)
    have he : x = (d : L) * R.root i := by
      rw [div_eq_iff hdL] at hi
      simpa only [mul_comm] using hi
    have hx : g x = x := by
      conv_lhs => rw [he]
      rw [map_mul, map_intCast, hfix i, ← he]
    have hGxy : (E.baseChange L).Nonsingular (g x) (g y) :=
      (E.baseChange_nonsingular g.toAlgHom.injective ..).mpr hxy
    have hy := Y_eq_of_X_eq hGxy.1 hxy.1 hx
    change G (Point.some x y hxy) = Point.some x y hxy ∨
      G (Point.some x y hxy) = -Point.some x y hxy
    rw [Point.map_some, Point.neg_some, Point.some.injEq, Point.some.injEq]
    exact hy.imp (fun heq => ⟨hx, heq⟩) (fun heq => ⟨hx, heq⟩)

theorem frey_three_square_moves_of_roots_move {a b d : ℤ} (hd : d ≠ 0)
    (R : Resolvent (a : L) (b : L)) (g : L ≃ₐ[ℚ] L)
    (hmove : ∀ i, g (R.root i) ≠ R.root i) (hΔ : ((freyCurve a b d).baseChange L).Δ ≠ 0) :
    ∃ P : GeometricPoint (freyCurve a b d), (3 : ℕ) • P = 0 ∧
      Point.map (W' := (freyCurve a b d).toAffine) (g * g).toAlgHom P ≠ P := by
  let E := (freyCurve a b d).toAffine
  let G := Point.map (W' := E) g.toAlgHom
  have hm (Q : (E.baseChange L).Point) (hQ : Q ≠ 0) (h3 : (3 : ℕ) • Q = 0) :
      G Q ≠ Q ∧ G Q ≠ -Q := by
    cases Q with
    | zero => exact (hQ rfl).elim
    | some x y hxy =>
      obtain ⟨i, hi⟩ := (R.quartic_zero_iff _).mp (frey_three_quartic hd hxy h3)
      have hx : g x ≠ x := by
        intro hx
        apply hmove i
        rw [← hi, map_div₀, hx, map_intCast]
      dsimp only [G]
      rw [Point.map_some, Point.neg_some]
      exact ⟨fun h => hx (Point.some.inj h).1, fun h => hx (Point.some.inj h).1⟩
  obtain ⟨y, hxy, -, ht⟩ := frey_three_point_of_quartic (R.quartic_zero 0) (d := d) hΔ
  refine ⟨Point.some _ _ hxy, ht, ?_⟩
  rw [point_map_mul]
  exact square_moves_three_of_projective G hm (Point.some_ne_zero hxy) ht

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
