import Conjectures.Goldbach.FnsTwistsAtTwo.PotentialInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.SemilinearChange

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

private def supersingularCurve (s : K) : WeierstrassCurve K := ⟨s, 0, 1, 0, 0⟩

variable (v : Valuation K Γ₀)

private theorem supersingular_unit_discriminant (h2 : v 2 < 1) {s : K} (hs : v s < 1) :
    v (supersingularCurve s).Δ = 1 := by
  have h3 : v (3 : K) = 1 := by rw [show (3 : K) = 1 + 2 by ring, v.map_one_add_of_lt h2]
  have h27 : v (27 : K) = 1 := by rw [show (27 : K) = 3 ^ 3 by ring, map_pow, h3, one_pow]
  have hs3 : v (s ^ 3) < 1 := by
    simpa only [map_pow, one_pow] using pow_lt_pow_left₀ hs zero_le (by decide : 3 ≠ 0)
  have hd : (supersingularCurve s).Δ = s ^ 3 - 27 := by
    simp [supersingularCurve, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [hd, v.map_sub_eq_of_lt_right (h27.symm ▸ hs3), h27]

private theorem supersingular_integral_coeffs {s : K} (hs : v s < 1) :
    let W := supersingularCurve s
    v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1 := by
  simp [supersingularCurve, hs.le]

private theorem supersingular_coords_integral (h2 : v 2 < 1) {s : K} (hs : v s < 1)
    {n : ℕ} (hn : Odd n) {x y : K} (hxy : (supersingularCurve s).toAffine.Nonsingular x y)
    (hP : n • Point.some x y hxy = 0) : v x ≤ 1 ∧ v y ≤ 1 := by
  have hx := valuation_x_le_one_of_odd_torsion v hn h2 hs.le
    (by simp [supersingularCurve]) (by simp [supersingularCurve])
    (by simp [supersingularCurve]) (by simp [supersingularCurve]) hxy hP
  exact ⟨hx, integral_y_of_integral_x v hxy.1 hx hs.le (by simp [supersingularCurve])
    (by simp [supersingularCurve]) (by simp [supersingularCurve]) (by simp [supersingularCurve])⟩

private theorem supersingular_close (h2 : v 2 < 1) {s : K} (hs : v s < 1)
    {n : ℕ} (hn : Odd n) {x y x' y' : K}
    (hxy : (supersingularCurve s).toAffine.Nonsingular x y)
    (hxy' : (supersingularCurve s).toAffine.Nonsingular x' y')
    (hP : n • Point.some x y hxy = 0) (hP' : n • Point.some x' y' hxy' = 0)
    (hx : v (x - x') < 1) (hy : v (y - y') < 1) :
    Point.some x y hxy = Point.some x' y' hxy' := by
  exact odd_torsion_eq_of_close v hn h2 hs (by simp [supersingularCurve])
    (by simp [supersingularCurve]) (by simp [supersingularCurve])
    (by simp [supersingularCurve]) hxy hxy' hP hP' hx hy

private theorem residue_eq_of_valuation (x y : v.valuationSubring) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ v ((x : K) - (y : K)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
  rfl

private theorem residue_zero_of_valuation (x : v.valuationSubring) (hx : v (x : K) < 1) :
    IsLocalRing.residue _ x = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr hx)

private theorem supersingular_residue_equation {s : K} (hs : v s < 1)
    (x y : v.valuationSubring) (hxy : (supersingularCurve s).toAffine.Equation (x : K) (y : K)) :
    IsLocalRing.residue _ y ^ 2 + IsLocalRing.residue _ y = IsLocalRing.residue _ x ^ 3 := by
  let S : v.valuationSubring := ⟨s, hs.le⟩
  have he : y ^ 2 + S * x * y + y = x ^ 3 := by
    apply Subtype.ext
    simpa [supersingularCurve] using ((supersingularCurve s).toAffine.equation_iff _ _).mp hxy
  simpa only [map_add, map_mul, map_pow, residue_zero_of_valuation v S hs, zero_mul, add_zero]
    using congrArg (IsLocalRing.residue v.valuationSubring) he

/-- For a curve with a model reducing to `y²+y=x³`, an inertia element fixing three
distinct affine points of odd torsion fixes every point of odd torsion. -/
theorem supersingular_fixed_by_inertia_of_three (h2 : v 2 < 1) (E : WeierstrassCurve k)
    (C : VariableChange K) {s : K} (hC : C • E.baseChange K = ⟨s, 0, 1, 0, 0⟩)
    (hs : v s < 1) (g : K ≃ₐ[k] K) (hres : ∀ z : K, v z ≤ 1 → v (g z - z) < 1)
    {n : ℕ} (hn : Odd n) (x y : Fin 3 → K)
    (hxy : ∀ i, (E.toAffine.baseChange K).Nonsingular (x i) (y i))
    (ht : ∀ i, n • Point.some (x i) (y i) (hxy i) = 0)
    (hi : Function.Injective fun i => (x i, y i))
    (hfix : ∀ i, g (x i) = x i ∧ g (y i) = y i)
    {m : ℕ} (hm : Odd m) {P : (E.toAffine.baseChange K).Point} (hP : m • P = 0) :
    Point.map (W' := E.toAffine) g.toAlgHom P = P := by
  let V := supersingularCurve s
  let D := conjugateModelChange C g
  let e := changePointBetween C (show C • E.baseChange K = V from hC)
  let A := v.valuationSubring
  let red := IsLocalRing.residue A
  have hs' : v (g s) < 1 := by
    simpa only [sub_add_cancel] using v.map_add_lt (hres s hs.le) hs
  have hD : D • supersingularCurve (g s) = V := by
    have he := conjugateModelChange_smul C E g
    rw [hC] at he
    have heq : (⟨s, 0, 1, 0, 0⟩ : WeierstrassCurve K).map g.toRingHom =
        supersingularCurve (g s) := by ext <;> simp [WeierstrassCurve.map, supersingularCurve]
    rw [heq] at he
    exact he
  obtain ⟨hu, hr, hds, ht'⟩ := integral_change_of_good_models v D hD
    (supersingular_integral_coeffs v hs') (supersingular_integral_coeffs v hs)
    (supersingular_unit_discriminant v h2 hs') (supersingular_unit_discriminant v h2 hs)
  let U : A := ⟨D.u, hu.le⟩
  let R : A := ⟨D.r, hr⟩
  let S : A := ⟨D.s, hds⟩
  let T : A := ⟨D.t, ht'⟩
  have h2red : (2 : IsLocalRing.ResidueField A) = 0 := by
    have h := residue_zero_of_valuation v (2 : A) h2
    simpa only [map_ofNat] using h
  have hreduce (x y : K)
      {X Y X' Y' : A} (hx : (X : K) = changeX C x) (hy : (Y : K) = changeY C x y)
      (hx' : (X' : K) = changeX C (g x)) (hy' : (Y' : K) = changeY C (g x) (g y)) :
      red U ^ 2 * red X' + red R = red X ∧
        red U ^ 3 * red Y' + red U ^ 2 * red S * red X' + red T = red Y := by
    have hGx : v (g (X : K)) ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le (hres _ X.property).le X.property
    have hGy : v (g (Y : K)) ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le (hres _ Y.property).le Y.property
    let GX : A := ⟨g (X : K), hGx⟩
    let GY : A := ⟨g (Y : K), hGy⟩
    obtain ⟨hGX, hGY⟩ := conjugateModelChange_coordinates C g x y
    have ex : U ^ 2 * X' + R = GX := by
      apply Subtype.ext
      change (D.u : K) ^ 2 * (X' : K) + D.r = g (X : K)
      rw [hx, hx']
      exact hGX.symm
    have ey : U ^ 3 * Y' + U ^ 2 * S * X' + T = GY := by
      apply Subtype.ext
      change (D.u : K) ^ 3 * (Y' : K) + (D.u : K) ^ 2 * D.s * (X' : K) + D.t = g (Y : K)
      rw [hy, hx', hy']
      exact hGY.symm
    have hrx : red GX = red X := (residue_eq_of_valuation v GX X).mpr (hres _ X.property)
    have hry : red GY = red Y := (residue_eq_of_valuation v GY Y).mpr (hres _ Y.property)
    exact ⟨by simpa only [map_add, map_mul, map_pow, hrx] using congrArg red ex,
      by simpa only [map_add, map_mul, map_pow, hry] using congrArg red ey⟩
  let hxyn (i : Fin 3) : V.toAffine.Nonsingular (changeX C (x i)) (changeY C (x i) (y i)) := by
    rw [show V = (⟨s, 0, 1, 0, 0⟩ : WeierstrassCurve K) from rfl, ← hC]
    exact (changePointNonsingular C (E.baseChange K) (x i) (y i)).mp (hxy i)
  have htn (i : Fin 3) : n • Point.some (changeX C (x i)) (changeY C (x i) (y i)) (hxyn i) = 0 := by
    have he := congrArg e (ht i)
    rw [map_nsmul, map_zero, changePointBetween_some] at he
    exact he
  let X (i : Fin 3) : A := ⟨_, (supersingular_coords_integral v h2 hs hn (hxyn i) (htn i)).1⟩
  let Y (i : Fin 3) : A := ⟨_, (supersingular_coords_integral v h2 hs hn (hxyn i) (htn i)).2⟩
  let Q (i : Fin 3) := (red (X i), red (Y i))
  have ho (i : Fin 3) : (Q i).2 ^ 2 + (Q i).2 = (Q i).1 ^ 3 :=
    supersingular_residue_equation v hs (X i) (Y i) (hxyn i).1
  have hQi : Function.Injective Q := by
    intro i j hij
    have hx := (residue_eq_of_valuation v (X i) (X j)).mp (congrArg Prod.fst hij)
    have hy := (residue_eq_of_valuation v (Y i) (Y j)).mp (congrArg Prod.snd hij)
    have he := supersingular_close v h2 hs hn (hxyn i) (hxyn j) (htn i) (htn j) hx hy
    apply hi
    have he' : Point.some (x i) (y i) (hxy i) = Point.some (x j) (y j) (hxy j) := by
      apply e.injective
      simpa only [e, changePointBetween_some] using he
    exact Prod.ext (Point.some.inj he').1 (Point.some.inj he').2
  have hQf (i : Fin 3) : red U ^ 2 * (Q i).1 + red R = (Q i).1 ∧
      red U ^ 3 * (Q i).2 + red U ^ 2 * red S * (Q i).1 + red T = (Q i).2 :=
    hreduce (x i) (y i) (X := X i) (Y := Y i) (X' := X i) (Y' := Y i)
      rfl rfl (by rw [(hfix i).1]) (by rw [(hfix i).1, (hfix i).2])
  obtain ⟨hU, hR, hS, hT⟩ := change_eq_identity_of_three_fixed h2red
    (ho 0) (ho 1) (ho 2) (hQi.ne (by decide : (0 : Fin 3) ≠ 1))
    (hQi.ne (by decide : (0 : Fin 3) ≠ 2)) (hQi.ne (by decide : (1 : Fin 3) ≠ 2))
    (hQf 0) (hQf 1) (hQf 2)
  let G := Point.map (W' := E.toAffine) g.toAlgHom
  cases P with
  | zero => exact map_zero G
  | some px py hp =>
    have hGP : m • G (Point.some px py hp) = 0 := by rw [← map_nsmul, hP, map_zero]
    have htP : m • e (Point.some px py hp) = 0 := by rw [← map_nsmul, hP, map_zero]
    have htGP : m • e (G (Point.some px py hp)) = 0 := by rw [← map_nsmul, hGP, map_zero]
    apply e.injective
    change e (G (Point.some px py hp)) = e (Point.some px py hp)
    simp only [G, e, Point.map_some, changePointBetween_some] at htP htGP ⊢
    obtain ⟨hx, hy⟩ := supersingular_coords_integral v h2 hs hm _ htP
    obtain ⟨hx', hy'⟩ := supersingular_coords_integral v h2 hs hm _ htGP
    let XP : A := ⟨_, hx⟩
    let YP : A := ⟨_, hy⟩
    let XG : A := ⟨_, hx'⟩
    let YG : A := ⟨_, hy'⟩
    obtain ⟨hxr, hyr⟩ := hreduce px py (X := XP) (Y := YP) (X' := XG) (Y' := YG) rfl rfl rfl rfl
    have hxc : red XG = red XP := by simpa [hU, hR] using hxr
    have hyc : red YG = red YP := by simpa [hU, hS, hT] using hyr
    exact supersingular_close v h2 hs hm _ _ htGP htP
      ((residue_eq_of_valuation v XG XP).mp hxc) ((residue_eq_of_valuation v YG YP).mp hyc)

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
