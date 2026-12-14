import Mathlib.GroupTheory.FiniteAbelian.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D01
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M10
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T43

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.EllipticCurve.Reduction.RationalHom
section
noncomputable section
open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson.CM Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine
theorem map_evalEval {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : R[X][Y])
    (x y : R) : f (p.evalEval x y) = (p.map (mapRingHom f)).evalEval (f x) (f y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalEval_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [Polynomial.evalEval, eval_monomial, Polynomial.map_monomial]
section ProjectivePoints
variable {k : Type*} [Field k] {W : Affine k}
theorem exists_eq_some_of_toProjective_point_eq (R : W.Point) {A B C : k} (hC : C ≠ 0)
    (h : R.toProjective.point = ⟦![A, B, C]⟧) :
    ∃ h' : W.Nonsingular (A / C) (B / C), R = .some (A / C) (B / C) h' := by
  rcases R with _ | ⟨x, y, hxy⟩
  · exfalso
    simp only [Point.toProjective, ← Point.zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point] at h
    exact hC ((Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mp (by simp))
  · simp only [Point.toProjective, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    have e := Quotient.exact h
    have hX := Projective.X_eq_of_equiv e
    have hY := Projective.Y_eq_of_equiv e
    have hx : A / C = x := by
      rw [div_eq_iff hC]; simpa using hX.symm
    have hy : B / C = y := by
      rw [div_eq_iff hC]; simpa using hY.symm
    rw [hx, hy]
    exact ⟨hxy, rfl⟩
theorem eq_zero_of_toProjective_point_eq (R : W.Point) {A B : k}
    (h : R.toProjective.point = ⟦![A, B, 0]⟧) : R = 0 := by
  rcases R with _ | ⟨x, y, hxy⟩
  · rfl
  · exfalso
    simp only [Point.toProjective, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    exact one_ne_zero ((Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mpr (by simp))
theorem toProjective_point_injective {R₁ R₂ : W.Point}
    (h : R₁.toProjective.point = R₂.toProjective.point) : R₁ = R₂ := by
  rcases R₁ with _ | ⟨x, y, hxy⟩ <;> rcases R₂ with _ | ⟨x', y', hxy'⟩
  · rfl
  · exfalso
    simp only [Point.toProjective, ← Point.zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    have := (Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mp (by simp)
    simp at this
  · exfalso
    simp only [Point.toProjective, ← Point.zero_def, Projective.Point.fromAffine_zero,
      Projective.Point.zero_point, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    exact one_ne_zero ((Projective.Z_eq_zero_of_equiv (Quotient.exact h)).mpr (by simp))
  · simp only [Point.toProjective, Projective.Point.fromAffine_some,
      Projective.Point.mk_point] at h
    have e := Quotient.exact h
    have hX := Projective.X_eq_of_equiv e
    have hY := Projective.Y_eq_of_equiv e
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, mul_one,
      Matrix.cons_val_one] at hX hY
    subst hX hY
    rfl
end ProjectivePoints
end WeierstrassCurve.Affine
namespace AddMonoidHom
theorem exists_comp_eq_of_ker_le {G H L : Type*} [AddGroup G] [AddGroup H] [AddGroup L]
    (f : G →+ H) (hf : Function.Surjective f) (g : G →+ L) (hg : ∀ P, f P = 0 → g P = 0) :
    ∃ ν : H →+ L, ∀ P, ν (f P) = g P :=
  ⟨AddMonoidHom.liftOfSurjective f hf ⟨g, fun P hP ↦ hg P hP⟩, fun P ↦ by simp⟩
end AddMonoidHom
namespace WeierstrassCurve.Affine.IsRationalHom
variable {K Γ₀ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) [DecidableEq (ResidueField v.valuationSubring)]
  [HenselianLocalRing v.valuationSubring] [IsAlgClosed (ResidueField v.valuationSubring)]
  {W : Affine K} [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]
variable (W) in
abbrev redCurve : Affine (ResidueField v.valuationSubring) :=
  ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
def redVec (G : Fin 3 → v.valuationSubring[X][Y]) (a b : ResidueField v.valuationSubring) :
    Fin 3 → ResidueField v.valuationSubring :=
  fun i ↦ ((G i).map (mapRingHom (residue v.valuationSubring))).evalEval a b
def IsRedData (μ : W.Point →+ W.Point) (G : Fin 3 → v.valuationSubring[X][Y]) (B : Set K) :
    Prop :=
  B.Finite ∧ (∀ i, (G i).natDegree ≤ 1) ∧
    (∃ i, (G i).map (mapRingHom (residue v.valuationSubring)) ≠ 0) ∧
    ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B → ∃ (x' y' : K) (h' : W.Nonsingular x' y'),
      μ (.some x y h) = .some x' y' h' ∧
        ∀ a b : v.valuationSubring, (a : K) = x → (b : K) = y →
          (((G 0).evalEval a b : v.valuationSubring) : K) =
            x' * (((G 2).evalEval a b : v.valuationSubring) : K) ∧
          (((G 1).evalEval a b : v.valuationSubring) : K) =
            y' * (((G 2).evalEval a b : v.valuationSubring) : K)
omit [DecidableEq (ResidueField v.valuationSubring)] [HenselianLocalRing v.valuationSubring]
  [IsAlgClosed (ResidueField v.valuationSubring)]
  [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic] in
theorem exists_isRedData {μ : W.Point →+ W.Point} {nX dX nY dY : K[X][Y]} {B : Set K}
    (hB : B.Finite) (hex : ∃ (x y : K), ∃ _ : W.Nonsingular x y, x ∉ B)
    (h : ∀ (x y : K) (h : W.Nonsingular x y), x ∉ B →
      dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧
        ∃ h' : W.Nonsingular (nX.evalEval x y / dX.evalEval x y)
            (nY.evalEval x y / dY.evalEval x y), μ (.some x y h) = .some _ _ h') :
    ∃ G, IsRedData v μ G B := by
  classical
  obtain ⟨x₀, y₀, h₀, hx₀⟩ := hex
  obtain ⟨F', hF'ev, hF'deg, hne⟩ : ∃ F' : Fin 3 → K[X][Y],
      (∀ i x y, W.Equation x y →
        (F' i).evalEval x y = (![nX * dY, nY * dX, dX * dY] i).evalEval x y) ∧
      (∀ i, (F' i).natDegree ≤ 1) ∧ ∃ i, F' i ≠ 0 := by
    refine ⟨fun i ↦ ![nX * dY, nY * dX, dX * dY] i %ₘ W.polynomial,
      fun i x y hxy ↦ evalEval_modByMonic_polynomial W _ hxy,
      fun i ↦ natDegree_modByMonic_polynomial_le W _, 2, fun h0 ↦ ?_⟩
    have e := evalEval_modByMonic_polynomial W (![nX * dY, nY * dX, dX * dY] 2) h₀.left
    simp only at h0
    rw [h0] at e
    obtain ⟨hdX, hdY, -⟩ := h x₀ y₀ h₀ hx₀
    refine mul_ne_zero hdX hdY ?_
    simpa [evalEval_mul] using e.symm
  obtain ⟨c, G, hc, hG, i₀, hi₀⟩ :=
    ValuationSubring.exists_integral_scaling v.valuationSubring F' hne
  have hinj : Function.Injective (mapRingHom v.valuationSubring.subtype) :=
    Polynomial.map_injective _ Subtype.val_injective
  refine ⟨G, hB, fun i ↦ ?_, ⟨i₀, hi₀⟩, fun x y hxy hx ↦ ?_⟩
  · calc (G i).natDegree
        = ((G i).map (mapRingHom v.valuationSubring.subtype)).natDegree :=
          (natDegree_map_eq_of_injective hinj _).symm
      _ = (C (C c) * F' i).natDegree := by rw [hG i]
      _ ≤ (F' i).natDegree := natDegree_C_mul_le _ _
      _ ≤ 1 := hF'deg i
  · obtain ⟨hdX, hdY, h', hμ⟩ := h x y hxy hx
    refine ⟨_, _, h', hμ, fun a b ha hb ↦ ?_⟩
    have ev : ∀ i, (((G i).evalEval a b : v.valuationSubring) : K) =
        c * (![nX * dY, nY * dX, dX * dY] i).evalEval x y := by
      intro i
      calc (((G i).evalEval a b : v.valuationSubring) : K)
          = v.valuationSubring.subtype ((G i).evalEval a b) := rfl
        _ = (C (C c) * F' i).evalEval (v.valuationSubring.subtype a)
              (v.valuationSubring.subtype b) := by
          rw [← hG i]; exact map_evalEval _ _ _ _
        _ = c * (![nX * dY, nY * dX, dX * dY] i).evalEval x y := by
          rw [show v.valuationSubring.subtype a = x from ha,
            show v.valuationSubring.subtype b = y from hb, evalEval_mul, evalEval_C,
            hF'ev i x y hxy.left]
          simp
    rw [ev 0, ev 1, ev 2]
    have e0 : ![nX * dY, nY * dX, dX * dY] 0 = nX * dY := rfl
    have e1 : ![nX * dY, nY * dX, dX * dY] 1 = nY * dX := rfl
    have e2 : ![nX * dY, nY * dX, dX * dY] 2 = dX * dY := rfl
    rw [e0, e1, e2]
    simp only [evalEval_mul]
    constructor <;> field_simp
omit [HenselianLocalRing v.valuationSubring] [IsAlgClosed (ResidueField v.valuationSubring)] in
theorem exists_bad_set {μ : W.Point →+ W.Point} {G : Fin 3 → v.valuationSubring[X][Y]}
    {B : Set K} (hG : IsRedData v μ G B) :
    ∃ Bκ : Set (ResidueField v.valuationSubring), Bκ.Finite ∧
      ∀ (P : W.Point) (a b : ResidueField v.valuationSubring)
        (hab : (redCurve v W).Nonsingular a b),
        Point.reductionHom v P = .some a b hab → a ∉ Bκ →
          (Point.reductionHom v (μ P)).toProjective.point = ⟦redVec v G a b⟧ := by
  classical
  obtain ⟨hBfin, hdeg, ⟨i₀, hi₀⟩, hrat⟩ := hG
  have hp : ((G i₀).map (mapRingHom (residue v.valuationSubring))).natDegree ≤ 1 :=
    natDegree_map_le.trans (hdeg i₀)
  have h0 := finite_setOf_evalEval_eq_zero (redCurve v W) hi₀ hp
  have hSfin : {P : W.Point | P = 0 ∨ Point.xCoord P ∈ B}.Finite :=
    ((finite_points_xCoord_mem W hBfin).insert 0).subset fun P hP ↦ by
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, hP.resolve_left h0⟩
  refine ⟨{x | ∃ y, (redCurve v W).Equation x y ∧
      ((G i₀).map (mapRingHom (residue v.valuationSubring))).evalEval x y = 0} ∪
    Point.xCoord '' (Point.reductionHom v '' {P : W.Point | P = 0 ∨ Point.xCoord P ∈ B}),
    h0.union ((hSfin.image _).image _), ?_⟩
  intro P a b hab hP ha
  simp only [Set.mem_union, not_or] at ha
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero] at hP
    exact absurd hP nofun
  by_cases hx : v x ≤ 1
  swap
  · rw [Point.reductionHom_some_of_one_lt v h (not_le.mp hx)] at hP
    exact absurd hP nofun
  have hxB : x ∉ B := fun hxB ↦ ha.2
    ⟨Point.reductionHom v (Point.some x y h),
      ⟨Point.some x y h, Or.inr (by rw [Point.xCoord_some]; exact hxB), rfl⟩,
      by rw [hP, Point.xCoord_some]⟩
  obtain ⟨x', y', h', hμP, hXY⟩ := hrat x y h hxB
  have hns := (some_mem_nonsingularReduction_iff v h hx).mp (by simp)
  rw [Point.reductionHom_some_of_valuation_le_one v h hx hns] at hP
  obtain ⟨rfl, rfl⟩ := Point.some.inj hP
  have hne0 := fun h0 ↦ ha.1 ⟨_, hab.left, h0⟩
  set a₀ : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩ with ha₀
  set b₀ : v.valuationSubring := ⟨y, (v.mem_valuationSubring_iff y).mpr
    (valuation_y_le_one_of_valuation_x_le_one v h.left hx)⟩ with hb₀
  have hunit : IsUnit ((G i₀).evalEval a₀ b₀) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_evalEval (residue v.valuationSubring)]
    exact hne0
  have hu : IsUnit ((G 0).evalEval a₀ b₀) ∨ IsUnit ((G 1).evalEval a₀ b₀) ∨
      IsUnit ((G 2).evalEval a₀ b₀) := by
    have : ∀ i : Fin 3, IsUnit ((G i).evalEval a₀ b₀) → IsUnit ((G 0).evalEval a₀ b₀) ∨
        IsUnit ((G 1).evalEval a₀ b₀) ∨ IsUnit ((G 2).evalEval a₀ b₀) := by
      intro i hi
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    exact this i₀ hunit
  obtain ⟨hX, hY⟩ := hXY a₀ b₀ rfl rfl
  rw [hμP, Point.reductionHom_toProjective_point,
    Point.reduction_some_eq_mk v h' hX hY hu]
  congr 1
  funext i
  fin_cases i
  · exact map_evalEval (residue v.valuationSubring) (G 0) a₀ b₀
  · exact map_evalEval (residue v.valuationSubring) (G 1) a₀ b₀
  · exact map_evalEval (residue v.valuationSubring) (G 2) a₀ b₀
omit [DecidableEq K] [DecidableEq (ResidueField v.valuationSubring)]
  [HenselianLocalRing v.valuationSubring] in
theorem exists_point_xCoord_notMem {Bκ : Set (ResidueField v.valuationSubring)} (hB : Bκ.Finite) :
    ∃ (a b : ResidueField v.valuationSubring) (_hab : (redCurve v W).Nonsingular a b), a ∉ Bκ := by
  classical
  have := infinite_point (redCurve v W)
  obtain ⟨Q, hQ⟩ := (finite_compl_good (redCurve v W) hB).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, not_not] at hQ
  obtain ⟨a, b, h, -, ha⟩ := hQ
  exact ⟨a, b, h, ha⟩
theorem reductionHom_map_eq_zero {μ : W.Point →+ W.Point} {G : Fin 3 → v.valuationSubring[X][Y]}
    {B : Set K} (hG : IsRedData v μ G B) (P : W.Point) (hP : Point.reductionHom v P = 0) :
    Point.reductionHom v (μ P) = 0 := by
  obtain ⟨Bκ, hBκ, hcompat⟩ := exists_bad_set v hG
  obtain ⟨a, b, hab, ha⟩ := exists_point_xCoord_notMem v (W := W) hBκ
  obtain ⟨Q, hQ⟩ := Point.reductionHom_surjective v (Point.some a b hab)
  have hPQ : Point.reductionHom v (P + Q) = .some a b hab := by
    rw [map_add, hP, zero_add, hQ]
  have h1 := hcompat Q a b hab hQ ha
  have h2 := hcompat (P + Q) a b hab hPQ ha
  have h3 : Point.reductionHom v (μ (P + Q)) = Point.reductionHom v (μ Q) :=
    toProjective_point_injective (h2.trans h1.symm)
  rw [map_add, map_add] at h3
  simpa using h3
theorem isRationalHom_of_isRedData {μ : W.Point →+ W.Point} {G : Fin 3 → v.valuationSubring[X][Y]}
    {B : Set K} (hG : IsRedData v μ G B)
    (ν : (redCurve v W).Point →+ (redCurve v W).Point)
    (hν : ∀ P, ν (Point.reductionHom v P) = Point.reductionHom v (μ P)) : IsRationalHom ν := by
  obtain ⟨Bκ, hBκ, hcompat⟩ := exists_bad_set v hG
  obtain ⟨-, hdeg, -, -⟩ := hG
  have key : ∀ a b (hab : (redCurve v W).Nonsingular a b), a ∉ Bκ →
      (ν (.some a b hab)).toProjective.point = ⟦redVec v G a b⟧ := by
    intro a b hab ha
    obtain ⟨P, hP⟩ := Point.reductionHom_surjective v (Point.some a b hab)
    rw [← hP, hν]
    exact hcompat P a b hab hP ha
  have hvec : ∀ a b, redVec v G a b = ![redVec v G a b 0, redVec v G a b 1, redVec v G a b 2] := by
    intro a b
    funext i
    fin_cases i <;> rfl
  by_cases hA : ∀ a b, (redCurve v W).Equation a b → redVec v G a b 2 = 0
  · have hν0 : ν = 0 := by
      refine addMonoidHom_ext_of_good (redCurve v W) hBκ ν 0 fun Q hQ ↦ ?_
      obtain ⟨a, b, hab, rfl, ha⟩ := hQ
      have e := key a b hab ha
      rw [hvec a b, hA a b hab.left] at e
      exact eq_zero_of_toProjective_point_eq _ e
    rw [hν0]
    exact isRationalHom_zero
  · push Not at hA
    obtain ⟨a₁, b₁, h₁, hne⟩ := hA
    have hG2 : (G 2).map (mapRingHom (residue v.valuationSubring)) ≠ 0 := fun h0 ↦
      hne (by simp [redVec, h0])
    have hp2 : ((G 2).map (mapRingHom (residue v.valuationSubring))).natDegree ≤ 1 :=
      natDegree_map_le.trans (hdeg 2)
    have h02 := finite_setOf_evalEval_eq_zero (redCurve v W) hG2 hp2
    refine of_ratFunOn (B := Bκ ∪ {x | ∃ y, (redCurve v W).Equation x y ∧
      ((G 2).map (mapRingHom (residue v.valuationSubring))).evalEval x y = 0})
      (hBκ.union h02)
      (fX := fun x y ↦ redVec v G x y 0 / redVec v G x y 2)
      (fY := fun x y ↦ redVec v G x y 1 / redVec v G x y 2)
      ⟨_, _, fun x y hxy hx ↦ ⟨fun h0 ↦ hx (Or.inr ⟨y, hxy.left, h0⟩), rfl⟩⟩
      ⟨_, _, fun x y hxy hx ↦ ⟨fun h0 ↦ hx (Or.inr ⟨y, hxy.left, h0⟩), rfl⟩⟩ ?_
    intro x y hxy hx
    have hx2 : redVec v G x y 2 ≠ 0 := fun h0 ↦ hx (Or.inr ⟨y, hxy.left, h0⟩)
    have e := key x y hxy (fun h0 ↦ hx (Or.inl h0))
    rw [hvec x y] at e
    exact exists_eq_some_of_toProjective_point_eq _ hx2 e
theorem exists_reduction {μ : W.Point →+ W.Point} (hμ : IsRationalHom μ) :
    ∃ ν : ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point →+
        ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.Point,
      IsRationalHom ν ∧ ∀ P, ν (Point.reductionHom v P) = Point.reductionHom v (μ P) := by
  rcases hμ with rfl | ⟨nX, dX, nY, dY, B, hB, h⟩
  · exact ⟨0, isRationalHom_zero, fun P ↦ by simp⟩
  have hex : ∃ (x y : K), ∃ _ : W.Nonsingular x y, x ∉ B := by
    have : Infinite (redCurve v W).Point := infinite_point _
    have : Infinite W.Point := Infinite.of_surjective _ (Point.reductionHom_surjective v)
    obtain ⟨P, hP⟩ := ((finite_points_xCoord_mem W hB).insert 0).infinite_compl.nonempty
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd (Set.mem_insert _ _) hP
    · exact ⟨x, y, hxy, fun hx ↦ hP (Set.mem_insert_of_mem _ ⟨nofun, by rwa [Point.xCoord_some]⟩)⟩
  obtain ⟨G, hG⟩ := exists_isRedData v hB hex h
  obtain ⟨ν, hν⟩ := AddMonoidHom.exists_comp_eq_of_ker_le (Point.reductionHom v)
    (Point.reductionHom_surjective v) ((Point.reductionHom v).comp μ)
    (fun P hP ↦ reductionHom_map_eq_zero v hG P hP)
  exact ⟨ν, isRationalHom_of_isRedData v hG ν hν, hν⟩
end WeierstrassCurve.Affine.IsRationalHom
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Reduction
section
noncomputable section
namespace RamanujanPetersson.CM
open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
theorem exists_reduced_rationalHom {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)] (E : WeierstrassCurve K)
    (E₁ : WeierstrassCurve v.valuationSubring) (C : VariableChange K)
    (hC : C • E = E₁.map v.valuationSubring.subtype)
    (hΔ : (E₁.map (residue v.valuationSubring)).Δ ≠ 0)
    {β : E.toAffine.Point →+ E.toAffine.Point} (hβ : IsRationalHom β) (a b : ℤ)
    (hrel : ∀ P, β (β P) - a • β P + b • P = 0) :
    ∃ (W : WeierstrassCurve (ResidueField v.valuationSubring)) (_ : W.IsElliptic)
      (ν : W.toAffine.Point →+ W.toAffine.Point),
      IsRationalHom ν ∧ ∀ P, ν (ν P) - a • ν P + b • P = 0 := by
  classical
  have hC' : C • E = E₁⁄K := hC.trans (by ext <;> rfl)
  have hint : WeierstrassCurve.IsIntegral v.valuationSubring (C • E) := ⟨⟨E₁, hC'⟩⟩
  have hmodel : integralModel v.valuationSubring (C • E) = E₁ :=
    WeierstrassCurve.map_injective (Subtype.val_injective)
      ((baseChange_integralModel_eq v.valuationSubring (C • E)).trans hC')
  have : (integralModel v.valuationSubring (C • E)).IsElliptic := by
    rw [hmodel]
    refine ⟨?_⟩
    rw [WeierstrassCurve.map_Δ] at hΔ
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hΔ
  let ι := Point.addEquivVariableChange E C
  let μ : (C • E).toAffine.Point →+ (C • E).toAffine.Point :=
    (ι.symm.toAddMonoidHom.comp β).comp ι.toAddMonoidHom
  have hμ : IsRationalHom μ :=
    (isRationalHom_addEquivVariableChange E C).comp
      (hβ.comp (isRationalHom_addEquivVariableChange_symm E C))
  have hμrel : ∀ P, μ (μ P) - a • μ P + b • P = 0 := by
    intro P
    have h := congrArg ι.symm (hrel (ι P))
    simp only [map_add, map_sub, map_zsmul, map_zero, AddEquiv.symm_apply_apply] at h
    simpa [μ] using h
  have := ValuationSubring.isAlgClosed_residueField' v.valuationSubring
  obtain ⟨ν, hν, hcomm⟩ := hμ.exists_reduction v
  refine ⟨_, inferInstance, ν, hν, fun Q => ?_⟩
  obtain ⟨P, rfl⟩ := Point.reductionHom_surjective v (W := (C • E).toAffine) Q
  have e : ν (ν (Point.reductionHom v P)) - a • ν (Point.reductionHom v P) +
      b • Point.reductionHom v P = Point.reductionHom v (μ (μ P) - a • μ P + b • P) := by
    rw [map_add, map_sub, map_zsmul, map_zsmul, hcomm, hcomm]
  rw [e, hμrel, map_zero]
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Vanish
section
noncomputable section
namespace RamanujanPetersson.CM
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
  (E : WeierstrassCurve.Affine k) [E.IsElliptic]
omit [DecidableEq k] in
theorem coordinateRing_mk_eq_zero_of_vanish {B : Set k} (hB : B.Finite) (p : k[X][Y])
    (h : ∀ x y, E.Equation x y → x ∉ B → p.evalEval x y = 0) :
    CoordinateRing.mk E p = 0 := by
  by_contra hz
  set z := CoordinateRing.mk E p with hzdef
  set zL : E.FunctionField := algebraMap E.CoordinateRing E.FunctionField z
  have hfin := TauCeti.Place.finite_setOf_ord_ne_zero
    (WeierstrassCurve.Affine.isFunctionField (W := E)) zL
  have : Infinite k := IsAlgClosed.instInfinite
  choose y hy using exists_point_x E
  let S := {q : k × k | E.Equation q.1 q.2 ∧ q.1 ∉ B}
  have : Infinite S := by
    have hinfx : Infinite {x : k // x ∉ B} := (hB.infinite_compl).to_subtype
    refine Infinite.of_injective
      (fun x : {x : k // x ∉ B} => (⟨(x.1, y x.1), (hy x.1).1, x.2⟩ : S)) ?_
    intro a b hab
    have := congrArg (fun q : S => q.1.1) hab
    exact Subtype.ext this
  have hfin' := hfin.to_subtype
  have : Finite S := by
    refine Finite.of_injective
      (fun q : S => (⟨TauCeti.Place.ofPrime k E.FunctionField
        (CoordinateRing.pointPlace q.2.1), ?_⟩ :
          {P : TauCeti.Place k E.FunctionField | P.ord zL ≠ 0}))
      ?_
    · have hq := q.2
      have hmem : z ∈ (CoordinateRing.pointPlace q.2.1).asIdeal := by
        rw [CoordinateRing.pointPlace_asIdeal, hzdef]
        have := CoordinateRing.mk_mem_XYIdeal_iff (W := E) (x := q.1.1) (y := Polynomial.C q.1.2)
          (by have := q.2.1; rw [Affine.Equation] at this
              simpa [Polynomial.evalEval, Polynomial.eval_C] using this) p
        rw [this]
        simpa [Polynomial.evalEval, Polynomial.eval_C] using h _ _ q.2.1 q.2.2
      have hpos := (TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem k E.FunctionField
        (CoordinateRing.pointPlace q.2.1) hz).mpr hmem
      exact hpos.ne'
    · intro a b hab
      have h1 := TauCeti.Place.ofPrime_injective k E.FunctionField (congrArg Subtype.val hab)
      rw [CoordinateRing.pointPlace_eq_iff] at h1
      exact Subtype.ext (Prod.ext h1.1 h1.2)
  exact not_finite S
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Generic
section
noncomputable section
namespace RamanujanPetersson.CM
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
variable {k : Type*} [Field k] (E : WeierstrassCurve.Affine k)
def eqPoly (nX dX nY dY : k[X][Y]) : k[X][Y] :=
  nY ^ 2 * dX ^ 3 + C (C E.a₁) * nX * nY * dX ^ 2 * dY + C (C E.a₃) * nY * dX ^ 3 * dY -
    (nX ^ 3 * dY ^ 2 + C (C E.a₂) * nX ^ 2 * dX * dY ^ 2 + C (C E.a₄) * nX * dX ^ 2 * dY ^ 2 +
      C (C E.a₆) * dX ^ 3 * dY ^ 2)
theorem eqPoly_eval {K : Type*} [Field K] [Algebra k K] (ψ : k[X][Y] →+* K)
    (hψ : ∀ a : k, ψ (C (C a)) = algebraMap k K a) (nX dX nY dY : k[X][Y])
    (hb : ψ dX ≠ 0) (hd : ψ dY ≠ 0) :
    ψ (eqPoly E nX dX nY dY) = 0 ↔
      (ψ nY / ψ dY) ^ 2 + algebraMap k K E.a₁ * (ψ nX / ψ dX) * (ψ nY / ψ dY) +
        algebraMap k K E.a₃ * (ψ nY / ψ dY) =
      (ψ nX / ψ dX) ^ 3 + algebraMap k K E.a₂ * (ψ nX / ψ dX) ^ 2 +
        algebraMap k K E.a₄ * (ψ nX / ψ dX) + algebraMap k K E.a₆ := by
  simp only [eqPoly, map_add, map_sub, map_mul, map_pow, hψ]
  have key : ψ nY ^ 2 * ψ dX ^ 3 + algebraMap k K E.a₁ * ψ nX * ψ nY * ψ dX ^ 2 * ψ dY +
      algebraMap k K E.a₃ * ψ nY * ψ dX ^ 3 * ψ dY -
      (ψ nX ^ 3 * ψ dY ^ 2 + algebraMap k K E.a₂ * ψ nX ^ 2 * ψ dX * ψ dY ^ 2 +
        algebraMap k K E.a₄ * ψ nX * ψ dX ^ 2 * ψ dY ^ 2 +
        algebraMap k K E.a₆ * ψ dX ^ 3 * ψ dY ^ 2) =
      ψ dX ^ 3 * ψ dY ^ 2 * ((ψ nY / ψ dY) ^ 2 + algebraMap k K E.a₁ * (ψ nX / ψ dX) *
        (ψ nY / ψ dY) + algebraMap k K E.a₃ * (ψ nY / ψ dY) -
        ((ψ nX / ψ dX) ^ 3 + algebraMap k K E.a₂ * (ψ nX / ψ dX) ^ 2 +
          algebraMap k K E.a₄ * (ψ nX / ψ dX) + algebraMap k K E.a₆)) := by
    field_simp
  rw [key, mul_eq_zero, sub_eq_zero]
  simp [hb, hd]
section
variable [IsAlgClosed k] [DecidableEq k] [E.IsElliptic]
def evGen : k[X][Y] →+* E.FunctionField :=
  (algebraMap E.CoordinateRing E.FunctionField).comp (CoordinateRing.mk E)
omit [IsAlgClosed k] [DecidableEq k] [E.IsElliptic] in
theorem evGen_C_C (a : k) : evGen E (C (C a)) = algebraMap k E.FunctionField a :=
  algebraMap_mk_C_C E a
def Rep (ν : E.Point →+ E.Point) (B : Set k) (nX dX nY dY : k[X][Y]) : Prop :=
  ∀ x y (h : E.Nonsingular x y), x ∉ B → dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧
    ∃ h', ν (.some x y h) = .some (nX.evalEval x y / dX.evalEval x y)
      (nY.evalEval x y / dY.evalEval x y) h'
omit [DecidableEq k] in
theorem exists_good_point {B : Set k} (hB : B.Finite) : ∃ x y, E.Nonsingular x y ∧ x ∉ B := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨x, hx⟩ := hB.infinite_compl.nonempty
  obtain ⟨y, hy⟩ := exists_point_x E x
  exact ⟨x, y, hy, hx⟩
theorem evGen_denominators_ne_zero {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) :
    evGen E dX ≠ 0 ∧ evGen E dY ≠ 0 := by
  obtain ⟨x, y, hxy, hx⟩ := exists_good_point E hB
  obtain ⟨h1, h2, -⟩ := H x y hxy hx
  have key : ∀ d : k[X][Y], d.evalEval x y ≠ 0 → evGen E d ≠ 0 := by
    intro d hd h0
    apply hd
    have : CoordinateRing.mk E d = 0 := by
      have := (IsFractionRing.injective E.CoordinateRing E.FunctionField)
        (a₁ := CoordinateRing.mk E d) (a₂ := 0) (by simpa [evGen] using h0)
      exact this
    have := evalEval_eq_of_mk_eq E hxy.1 (p := d) (q := 0) (by rw [this, map_zero])
    simpa using this
  exact ⟨key _ h1, key _ h2⟩
def evPt (x y : k) : k[X][Y] →+* k :=
  (Polynomial.evalRingHom x).comp (Polynomial.evalRingHom (Polynomial.C y))
omit [IsAlgClosed k] [DecidableEq k] in
theorem evPt_apply (x y : k) (p : k[X][Y]) : evPt x y p = p.evalEval x y := rfl
theorem equation_generic {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) :
    (E⁄E.FunctionField).toAffine.Equation (evGen E nX / evGen E dX) (evGen E nY / evGen E dY) := by
  obtain ⟨hb, hd⟩ := evGen_denominators_ne_zero E hB H
  have hz : CoordinateRing.mk E (eqPoly E nX dX nY dY) = 0 := by
    refine coordinateRing_mk_eq_zero_of_vanish E hB _ fun x y hxy hx => ?_
    have hns : E.Nonsingular x y := equation_iff_nonsingular.mp hxy
    obtain ⟨h1, h2, h', -⟩ := H x y hns hx
    have := (eqPoly_eval E (evPt x y) (fun a => by simp [evPt]) nX dX nY dY
      (by simpa [evPt_apply] using h1) (by simpa [evPt_apply] using h2)).mpr
    rw [evPt_apply] at this
    apply this
    have := h'.1
    rw [equation_iff] at this
    simpa [evPt_apply] using this
  have hz' : evGen E (eqPoly E nX dX nY dY) = 0 := by simp [evGen, hz]
  have := (eqPoly_eval E (evGen E) (evGen_C_C E) nX dX nY dY hb hd).mp hz'
  rw [equation_iff]
  simpa [WeierstrassCurve.baseChange] using this
end
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Reduce
section
noncomputable section
namespace RamanujanPetersson.CM
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
  (E : WeierstrassCurve.Affine k) [E.IsElliptic]
open scoped Classical in
def genPoint {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) :
    (E⁄E.FunctionField).toAffine.Point :=
  .some (evGen E nX / evGen E dX) (evGen E nY / evGen E dY)
    (equation_iff_nonsingular.mp (equation_generic E hB H))
open scoped Classical in
theorem reduction_genPoint {ν : E.Point →+ E.Point} {B : Set k} (hB : B.Finite)
    {nX dX nY dY : k[X][Y]} (H : Rep E ν B nX dX nY dY) (x y : k) (hxy : E.Nonsingular x y)
    (hx : x ∉ B) :
    reductionOfDegreeEqOne E (E.pointEquivDegreeOnePlace (.some x y hxy)).2 (genPoint E hB H) =
      Point.equivBaseChangeSelf E (ν (.some x y hxy)) := by
  obtain ⟨h1, h2, h', hν⟩ := H x y hxy hx
  obtain ⟨hb, hd⟩ := evGen_denominators_ne_zero E hB H
  have hw : (E.pointEquivDegreeOnePlace (.some x y hxy)).1 =
      TauCeti.Place.ofPrime k E.FunctionField (CoordinateRing.pointPlace hxy.1) :=
    coe_pointEquivDegreeOnePlace_some E hxy
  have key : ∀ (nU dU : k[X][Y]), dU.evalEval x y ≠ 0 → evGen E dU ≠ 0 →
      (E.pointEquivDegreeOnePlace (.some x y hxy)).1.valuation
        (evGen E nU / evGen E dU - algebraMap k E.FunctionField (nU.evalEval x y / dU.evalEval x y))
        < 1 := by
    intro nU dU hU hU'
    rw [hw, TauCeti.Place.valuation_ofPrime]
    have hp0 : (nU - C (C (nU.evalEval x y / dU.evalEval x y)) * dU).evalEval x y = 0 := by
      simp only [evalEval_sub, evalEval_mul, evalEval_C, eval_C]
      field_simp
      ring
    have := CoordinateRing.valuation_pointPlace_div_lt_one E.FunctionField hxy.1 hU hp0
    convert this using 2
    change _ = evGen E (nU - C (C (nU.evalEval x y / dU.evalEval x y)) * dU) / evGen E dU
    rw [map_sub, map_mul, evGen_C_C]
    field_simp
  have hred := reductionOfDegreeEqOne_some E (E.pointEquivDegreeOnePlace (.some x y hxy)).2
    (x := evGen E nX / evGen E dX) (y := evGen E nY / evGen E dY)
    (equation_iff_nonsingular.mp (equation_generic E hB H))
    (key nX dX h1 hb) (key nY dY h2 hd)
  rw [hν, Point.equivBaseChangeSelf_some]
  exact hred
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge
section
noncomputable section
namespace RamanujanPetersson.CM
open WeierstrassCurve.Affine
theorem exists_hom_pointMap_eq_of_isRationalHom {k : Type*} [Field k] [IsAlgClosed k]
    [DecidableEq k] (W : WeierstrassCurve k) [W.IsElliptic]
    {ν : W.toAffine.Point →+ W.toAffine.Point} (hν : WeierstrassCurve.Affine.IsRationalHom ν) :
    ∃ f : TauCeti.Isogeny.Hom W.toAffine W.toAffine, ∀ P, f.pointMap P = ν P := by
  rcases hν with h0 | ⟨nX, dX, nY, dY, B, hB, hrep⟩
  · exact ⟨0, fun P => by rw [h0]; simp⟩
  classical
  let E := W.toAffine
  have H : Rep E ν B nX dX nY dY := hrep
  set T := genPoint E hB H with hT
  have hwinf : (TauCeti.Place.infinity E).degree = 1 := TauCeti.Place.degree_infinity
  set c := reductionOfDegreeEqOne E hwinf T with hc
  have hmem : T - Point.baseChange (W' := E) k E.FunctionField c ∈
      polePoints E (TauCeti.Place.infinity E) := sub_reductionOfDegreeEqOne_mem_polePoints E hwinf T
  set f := TauCeti.Isogeny.Hom.ofPolePoint (W₁ := E) (W₂ := E)
    ⟨T - Point.baseChange (W' := E) k E.FunctionField c, hmem⟩ with hf
  have hftaut : f.tautologicalPoint = T - Point.baseChange (W' := E) k E.FunctionField c :=
    TauCeti.Isogeny.Hom.tautologicalPoint_ofPolePoint _
  refine ⟨f, ?_⟩
  have hgood : ∀ P ∈ Good E B, f.pointMap P = ν P - (Point.equivBaseChangeSelf E).symm c := by
    rintro _ ⟨x, y, h, rfl, hx⟩
    rw [TauCeti.Isogeny.Hom.pointMap_eq_iff,
      ← reductionOfDegreeEqOne_eq_iff E (E.pointEquivDegreeOnePlace (.some x y h)).2, hftaut,
      map_sub, reductionOfDegreeEqOne_baseChange, reduction_genPoint E hB H x y h hx, map_sub,
      AddEquiv.apply_symm_apply]
  have hg : ∀ P ∈ Good E B, (ν - f.pointMapHom) P = (Point.equivBaseChangeSelf E).symm c := by
    intro P hP
    rw [AddMonoidHom.sub_apply, TauCeti.Isogeny.Hom.pointMapHom_apply, hgood P hP]
    abel
  have hc' : (Point.equivBaseChangeSelf E).symm c = 0 := const_eq_zero_of_good E hB _ _ hg
  have hzero : ν - f.pointMapHom = 0 :=
    addMonoidHom_ext_of_good E hB _ _ (fun P hP => by rw [hg P hP, hc']; rfl)
  intro P
  have := congrArg (fun g => g P) hzero
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.zero_apply, TauCeti.Isogeny.Hom.pointMapHom_apply,
    sub_eq_zero] at this
  exact this.symm
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.HomRelation
section
noncomputable section
namespace RamanujanPetersson.CM
theorem hom_relation_of_pointMap {F : Type*} [Field F] [IsSepClosed F] [DecidableEq F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] (f : TauCeti.Isogeny.Hom W W) (a b : ℤ)
    (h : ∀ P, f.pointMap (f.pointMap P) - a • f.pointMap P + b • P = 0) :
    f * f - a • f + b • (1 : TauCeti.Isogeny.Hom W W) = 0 := by
  refine TauCeti.Isogeny.Hom.ext_pointMap_of_prime_zsmul_eq_zero fun _ _ _ P _ => ?_
  rw [TauCeti.Isogeny.Hom.zero_pointMap]
  simp only [TauCeti.Isogeny.Hom.add_pointMap, TauCeti.Isogeny.Hom.sub_pointMap,
    TauCeti.Isogeny.Hom.zsmul_pointMap, TauCeti.Isogeny.Hom.mul_def,
    TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.Hom.one_def,
    TauCeti.Isogeny.Hom.id_pointMap]
  exact h P
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CharZero
section
section
namespace RamanujanPetersson
theorem exists_reduction_cm (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t c : ℤ) (q : ℕ)
    (ht : t ^ 2 < 4 * (q : ℤ)) (_hm : ¬ (p : ℤ) ∣ c ^ 2 + t * c + q) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (_ : DecidableEq κ)
      (W : WeierstrassCurve κ) (_ : W.IsElliptic) (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (q : ℤ)) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
  classical
  set E := (CM.cmLattice ht).weierstrassCurve
  obtain ⟨β, hβ, hrel⟩ := CM.exists_rationalHom_cm ht c
  have hjE : IsIntegral ℤ E.j := CM.isIntegral_j_cmLattice ht
  obtain ⟨B, hjB, hchar⟩ := CM.exists_valuationSubring_mem_charP p E.j hjE
  set v := B.valuation
  have hvB : v.valuationSubring = B := B.valuationSubring_valuation
  rw [← hvB] at hjB hchar
  have hκ : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    ValuationSubring.isAlgClosed_residueField' _
  have hp := (Fact.out : p.Prime)
  have h2 : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) p 2).not.mpr
      (fun h => by have := Nat.le_of_dvd two_pos h; omega)
    exact_mod_cast this
  have h3 : (3 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) p 3).not.mpr
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  obtain ⟨E₁, C, hC, hΔ⟩ := CM.exists_goodModel v.valuationSubring h2 h3 E hjB
  obtain ⟨W, hW, ν, hν, hνrel⟩ := CM.exists_reduced_rationalHom v E E₁ C hC hΔ hβ _ _ hrel
  obtain ⟨f, hf⟩ := CM.exists_hom_pointMap_eq_of_isRationalHom W hν
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, hκ, hchar, inferInstance,
    W, hW, f, ?_⟩
  exact CM.hom_relation_of_pointMap f _ _ (fun P => by simpa only [hf] using hνrel P)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.Ordinary
section
section
namespace RamanujanPetersson
theorem exists_c_not_dvd (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) (t : ℤ) :
    ∃ c : ℤ, ¬ (p : ℤ) ∣ c ^ 2 + t * c + (p : ℤ) ^ n := by
  have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ (by omega)
  by_cases h1 : (p : ℤ) ∣ 1 ^ 2 + t * 1 + (p : ℤ) ^ n
  · refine ⟨2, fun h2 => ?_⟩
    have a1 : (p : ℤ) ∣ 1 + t := by
      have := (dvd_add_left hpn).1 (by simpa using h1 : (p : ℤ) ∣ (1 + t) + (p : ℤ) ^ n)
      exact this
    have a2 : (p : ℤ) ∣ 4 + 2 * t := by
      have := (dvd_add_left hpn).1 (by simpa [add_assoc, mul_comm] using h2 :
        (p : ℤ) ∣ (4 + 2 * t) + (p : ℤ) ^ n)
      exact this
    have a3 : (p : ℤ) ∣ 2 := by
      have e : (2 : ℤ) = (4 + 2 * t) - 2 * (1 + t) := by ring
      rw [e]; exact dvd_sub a2 (dvd_mul_of_dvd_right a1 2)
    have := Int.le_of_dvd (by norm_num) a3
    omega
  · exact ⟨1, h1⟩
theorem exists_traceFrob_eq_of_ordinary (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  obtain ⟨c, hc⟩ := exists_c_not_dvd p hp5 n hn t
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cm p hp5 t c (p ^ n)
    (by exact_mod_cast ht) (by exact_mod_cast hc)
  exact exists_traceFrob_eq_of_endomorphism p hp5 n hn t hpt ht W c γ (by exact_mod_cast hγ)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
section
noncomputable section
namespace RamanujanPetersson
open Finset
abbrev EndF {F : Type*} [Field F] (x : F × F) : Type _ :=
  TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine
def frobEnd {F : Type*} [Field F] [Finite F] (x : F × F) : EndF x :=
  TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny _)
open scoped Classical in
def endIndex {F : Type*} [Field F] [Finite F] (x : F × F) : ℕ :=
  if _ : (shortW x.1 x.2).IsElliptic then
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ {frobEnd x})).toAddSubgroup.index
  else 0
def primFormCount (N : ℤ) : ℕ :=
  #{x ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N |
    IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N ∧
      Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1}
theorem hurwitzPrim_eq (N : ℤ) (hN : 0 < N) :
    hurwitzPrim N = 2 * (primFormCount N : ℚ) / unitCount N := by
  by_cases h3 : N = 3
  · subst h3
    have e1 : hurwitzPrim 3 = 1 / 3 := by decide +kernel
    have e2 : primFormCount 3 = 1 := by decide +kernel
    rw [e1, e2]; norm_num [unitCount]
  by_cases h4 : N = 4
  · subst h4
    have e1 : hurwitzPrim 4 = 1 / 2 := by decide +kernel
    have e2 : primFormCount 4 = 1 := by decide +kernel
    rw [e1, e2]; norm_num [unitCount]
  have hu : (unitCount N : ℚ) = 2 := by simp [unitCount, h3, h4]
  have hw : ∀ x ∈ Finset.filter (fun x : ℤ × ℤ × ℤ => IsReducedForm x.1 x.2.1 x.2.2 ∧
      4 * x.1 * x.2.2 - x.2.1 ^ 2 = N ∧ Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1)
      (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N),
      hurwitzWeight x.1 x.2.1 x.2.2 = 1 := by
    rintro ⟨a, b, c⟩ hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨-, hred, hdisc, hg⟩ := hx
    dsimp only at hred hdisc hg ⊢
    have ha := hred.1
    unfold hurwitzWeight
    split_ifs with c1 c2
    · exfalso
      obtain ⟨h1, h2⟩ := c1
      subst h1; subst h2
      simp only [Int.gcd_self, Nat.cast_natAbs, Int.cast_abs, Int.cast_eq] at hg
      rw [abs_of_pos ha, Int.gcd_self] at hg
      have : a = 1 := by omega
      subst this; apply h3; linarith
    · exfalso
      obtain ⟨h1, h2⟩ := c2
      subst h1; subst h2
      simp only [Int.gcd_zero, Nat.cast_natAbs, Int.cast_abs, Int.cast_eq] at hg
      rw [abs_of_pos ha, Int.gcd_self] at hg
      have : a = 1 := by omega
      subst this; apply h4; linarith
    · rfl
  rw [hu, hurwitzPrim, Finset.sum_congr rfl hw, primFormCount]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring
theorem endIndex_spec (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) [(shortW x.1 x.2).IsElliptic]
    (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2)) :
    0 < endIndex x ∧
      ((endIndex x : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) ∧
      Nat.card (EndF x)ˣ =
        unitCount ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (endIndex x : ℤ) ^ 2) := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob (shortW x.1 x.2) = (shortW x.1 x.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hW : (shortW x.1 x.2).IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← htr]; exact hpt
  have hend : endIndex x =
      (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  rw [hend]
  set t := traceFrob (shortW x.1 x.2) with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := shortW x.1 x.2)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd x * frobEnd x = (t : EndF x) * frobEnd x - ((p ^ n : ℕ) : EndF x) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x.1 x.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd x)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd x) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd x)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd x))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  rw [hind]
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
  have hsq : ((c.natAbs : ℕ) : ℤ) ^ 2 = c ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have hq' : (4 * (p : ℤ) ^ n - t ^ 2) = c ^ 2 * (4 * m - s ^ 2) := by
    have := hdq; push_cast at this; exact this
  refine ⟨hcpos, ?_, ?_⟩
  · rw [hsq, hq']; exact dvd_mul_right _ _
  · rw [hsq, hq', Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hc)]
    have := card_units_quadOrder (R := TauCeti.OrdinaryEnd hW) ω s m hω hN hb
    rw [← this]
    exact Nat.card_congr (Units.mapEquiv ε.toMulEquiv).toEquiv.symm
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.Action
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
abbrev EPts (W : WeierstrassCurve F) : Type _ :=
  (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point
def endAct (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* AddMonoid.End (EPts W) where
  toFun α := (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
  map_one' := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (1 : Hom W.toAffine W.toAffine)
      (algebraMap F (AlgebraicClosure F))).pointMapHom P = P
    rw [Hom.one_def, Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]
  map_mul' α β := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (α * β) (algebraMap F (AlgebraicClosure F))).pointMapHom P =
      (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
        ((β.map (algebraMap F (AlgebraicClosure F))).pointMapHom P)
    rw [Hom.mul_def, Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.pointMapHom_apply, Hom.comp_pointMap]
  map_zero' := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (0 : Hom W.toAffine W.toAffine)
      (algebraMap F (AlgebraicClosure F))).pointMapHom P = 0
    rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]
  map_add' α β := by
    refine AddMonoidHom.ext fun P => ?_
    change (Hom.map (α + β) (algebraMap F (AlgebraicClosure F))).pointMapHom P =
      (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom P +
        (β.map (algebraMap F (AlgebraicClosure F))).pointMapHom P
    rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.add_pointMap]
omit [DecidableEq F] in
theorem endAct_apply (W : WeierstrassCurve F) [W.IsElliptic] (α : Hom W.toAffine W.toAffine)
    (P : EPts W) : endAct W α P = (α.map (algebraMap F (AlgebraicClosure F))).pointMap P :=
  Hom.pointMapHom_apply _ _
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.DescentSep
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
  (V : WeierstrassCurve.Affine K) [V.IsElliptic]
theorem exists_isogeny_comp_mulBy_eq_of_separable (N : ℕ) (hN : (N : K) ≠ 0)
    (hN0 : ((N : ℕ) : ℤ) ≠ 0)
    (ψ : Isogeny V V) [Algebra.IsSeparable ψ.fieldPullback.fieldRange V.FunctionField]
    (h : ∀ P : V.Point, N • P = 0 → (Hom.ofIsogeny ψ).pointMap P = 0) :
    ∃ γ : Isogeny V V, γ.comp (mulByIntIsogenyOfNeZero V hN0) = ψ := by
  have hsep : Algebra.IsSeparable (mulByIntIsogenyOfNeZero V hN0).fieldPullback.fieldRange
      V.FunctionField := by
    unfold mulByIntIsogenyOfNeZero
    exact (isSeparable_mulByIntIsogeny_iff V _).2 (by exact_mod_cast hN)
  have hcard :
      Nat.card (mulByIntIsogenyOfNeZero V hN0).ker = (mulByIntIsogenyOfNeZero V hN0).degree :=
    (mulByIntIsogenyOfNeZero V hN0).card_ker_eq_degree
  have hle : (mulByIntIsogenyOfNeZero V hN0).ker ≤ ψ.ker := by
    intro P hP
    rw [mem_ker_mulByIntIsogenyOfNeZero_iff] at hP
    obtain ⟨Q, rfl⟩ := (Point.equivBaseChangeSelf V).surjective P
    have hQ : N • Q = 0 := by
      apply (Point.equivBaseChangeSelf V).injective
      rw [map_nsmul, map_zero]
      simpa using hP
    rw [Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact h Q hQ
  obtain ⟨γ, hγ, -⟩ := (existsUnique_comp_eq_iff_ker_le hcard ψ).2 hle
  exact ⟨γ, hγ⟩
omit [DecidableEq K] [IsSepClosed K] in
theorem ofIsogeny_mulByIntIsogenyOfNeZero' (n : ℤ) (hn : n ≠ 0) :
    Hom.ofIsogeny (mulByIntIsogenyOfNeZero V hn) = n • Hom.id V := by
  unfold mulByIntIsogenyOfNeZero
  exact ofIsogeny_mulByIntIsogeny V _
theorem exists_hom_comp_mulBy_eq_of_separable (N : ℕ) (hN : (N : K) ≠ 0)
    (hN0 : ((N : ℕ) : ℤ) ≠ 0) (g : Hom V V) (hg : g ≠ 0)
    [Algebra.IsSeparable (Hom.toIsogeny hg).fieldPullback.fieldRange V.FunctionField]
    (h : ∀ P : V.Point, N • P = 0 → g.pointMap P = 0) :
    ∃ γ : Hom V V, g = γ.comp (((N : ℕ) : ℤ) • Hom.id V) := by
  have h' : ∀ P : V.Point, N • P = 0 → (Hom.ofIsogeny (Hom.toIsogeny hg)).pointMap P = 0 := by
    intro P hP
    rw [Hom.ofIsogeny_toIsogeny hg]
    exact h P hP
  obtain ⟨γ, hγ⟩ := exists_isogeny_comp_mulBy_eq_of_separable V N hN hN0 (Hom.toIsogeny hg) h'
  refine ⟨Hom.ofIsogeny γ, ?_⟩
  have := congrArg Hom.ofIsogeny hγ
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogenyOfNeZero',
    Hom.ofIsogeny_toIsogeny hg] at this
  exact this.symm
theorem exists_hom_comp_mulBy_eq (N : ℕ) (hN : (N : K) ≠ 0) (hN0 : ((N : ℕ) : ℤ) ≠ 0)
    (ψ : Hom V V) (h : ∀ P : V.Point, N • P = 0 → ψ.pointMap P = 0) :
    ∃ γ : Hom V V, ψ = γ.comp (((N : ℕ) : ℤ) • Hom.id V) := by
  by_cases hψ : ψ.pullbackDifferential (invariantDifferential V) = 0
  · have hs : ((-(N : ℤ) : ℤ) : K) ≠ 0 := by simpa using hN
    have hg0 := Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero hψ 1 (-(N : ℤ)) hs
    have := (Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero hψ
      1 (-(N : ℤ)) hg0).2 hs
    have hgeq : (1 : ℤ) • ψ - (-(N : ℤ)) • Hom.id V = ψ + ((N : ℕ) : ℤ) • Hom.id V := by simp
    obtain ⟨γ, hγ⟩ := exists_hom_comp_mulBy_eq_of_separable V N hN hN0
      ((1 : ℤ) • ψ - (-(N : ℤ)) • Hom.id V) hg0 (fun P hP => by
        rw [hgeq, Hom.add_pointMap, Hom.zsmul_pointMap, Hom.id_pointMap, h P hP]
        simp [hP])
    refine ⟨γ - Hom.id V, ?_⟩
    rw [Hom.sub_comp, Hom.id_comp, ← hγ, hgeq]
    abel
  · have hψ0 : ψ ≠ 0 := by
      rintro rfl
      exact hψ (by simp)
    have : Algebra.IsSeparable (Hom.toIsogeny hψ0).fieldPullback.fieldRange V.FunctionField := by
      rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
        Hom.ofIsogeny_toIsogeny]
      exact hψ
    exact exists_hom_comp_mulBy_eq_of_separable V N hN hN0 ψ hψ0 h
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.DescentGalois
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  (W : WeierstrassCurve F) [W.IsElliptic]
theorem exists_hom_map_eq_of_comp_mulBy (n : ℤ) (hn : n ≠ 0)
    (β : Hom W.toAffine W.toAffine)
    (γK : Hom (W.toAffine.map (algebraMap F K)) (W.toAffine.map (algebraMap F K)))
    (h : β.map (algebraMap F K) = γK.comp (n • Hom.id _)) :
    ∃ γ : Hom W.toAffine W.toAffine, γ.map (algebraMap F K) = γK := by
  classical
  rcases eq_or_ne γK 0 with rfl | hγ
  · exact ⟨0, Hom.zero_map _⟩
  obtain ⟨χ, rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny γK).resolve_left hγ
  set φ := mulByIntIsogenyOfNeZero W.toAffine hn with hφ
  have hφK : Hom.ofIsogeny (φ.map (algebraMap F K)) = n • Hom.id _ := by
    rw [← Hom.ofIsogeny_map, hφ, ofIsogeny_mulByIntIsogenyOfNeZero', Hom.map_zsmul, Hom.id_map]
  rw [← hφK, Hom.ofIsogeny_comp_ofIsogeny] at h
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [Hom.zero_map] at h
    exact Hom.ofIsogeny_ne_zero _ h.symm
  obtain ⟨β', rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny β).resolve_left hβ0
  rw [Hom.ofIsogeny_map] at h
  have hβ' : β'.map (algebraMap F K) = χ.comp (φ.map (algebraMap F K)) :=
    Hom.ofIsogeny_injective h
  have hfixed : ∀ σ : K ≃ₐ[F] K, χ.galoisConj W W σ = χ := by
    intro σ
    have h1 : (β'.map (algebraMap F K)).galoisConj W W σ = β'.map (algebraMap F K) :=
      galoisConj_map_algebraMap W W β' σ
    have h2 : (φ.map (algebraMap F K)).galoisConj W W σ = φ.map (algebraMap F K) :=
      galoisConj_map_algebraMap W W φ σ
    have h3 := galoisConj_comp W W W χ (φ.map (algebraMap F K)) σ
    have h4 : (χ.galoisConj W W σ).comp (φ.map (algebraMap F K)) =
        χ.comp (φ.map (algebraMap F K)) :=
      (congrArg (fun x => (χ.galoisConj W W σ).comp x) h2.symm).trans (h3.symm.trans
        ((congrArg (fun x => x.galoisConj W W σ) hβ'.symm).trans (h1.trans hβ')))
    exact comp_right_inj.1 h4
  obtain ⟨χ0, hχ0, -⟩ := (existsUnique_map_eq_iff_galoisFixed W W χ).2 hfixed
  exact ⟨Hom.ofIsogeny χ0, by rw [Hom.ofIsogeny_map, hχ0]⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.Descent
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
theorem hom_comp_right_cancel {K : Type*} [Field K] {V : WeierstrassCurve.Affine K}
    [V.IsElliptic] {f : Hom V V} (hf : f ≠ 0) {g₁ g₂ : Hom V V}
    (h : g₁.comp f = g₂.comp f) : g₁ = g₂ := by
  have : (g₁ - g₂).comp f = 0 := by rw [Hom.sub_comp, h, sub_self]
  rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 hf
variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
omit [Finite F] [DecidableEq F] in
theorem exists_eq_comp_mulBy_of_torsion_le_ker
    (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : (N : AlgebraicClosure F) ≠ 0)
    (ψ : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))))
    (h : ∀ P : EPts W, N • P = 0 → ψ.pointMap P = 0) :
    ∃! γ : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))),
      ψ = γ.comp (((N : ℕ) : ℤ) • Hom.id _) := by
  have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hN
    have : N = 0 := by exact_mod_cast h0
    simp [this]
  obtain ⟨γ, hγ⟩ := exists_hom_comp_mulBy_eq (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
    N hN hN0 ψ h
  refine ⟨γ, hγ, fun γ' hγ' => ?_⟩
  have hne : (((N : ℕ) : ℤ) • Hom.id (W.toAffine.map (algebraMap F (AlgebraicClosure F)))) ≠ 0 := by
    rw [← ofIsogeny_mulByIntIsogenyOfNeZero' _ _ hN0]
    exact Hom.ofIsogeny_ne_zero _
  exact hom_comp_right_cancel hne (hγ'.symm.trans hγ)
omit [DecidableEq F] in
theorem exists_eq_nsmul_of_torsion_pointMap_eq_zero
    (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : (N : AlgebraicClosure F) ≠ 0)
    (β : Hom W.toAffine W.toAffine) (h : ∀ P : EPts W, N • P = 0 → endAct W β P = 0) :
    ∃ γ : Hom W.toAffine W.toAffine, β = N • γ := by
  classical
  have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hN
    have : N = 0 := by exact_mod_cast h0
    simp [this]
  obtain ⟨γK, hγK, -⟩ := exists_eq_comp_mulBy_of_torsion_le_ker W N hN
    (β.map (algebraMap F (AlgebraicClosure F))) (fun P hP => by
      rw [← endAct_apply]; exact h P hP)
  obtain ⟨γ, hγ⟩ := exists_hom_map_eq_of_comp_mulBy W ((N : ℕ) : ℤ) hN0 β γK hγK
  refine ⟨γ, Hom.map_injective (algebraMap F (AlgebraicClosure F)) ?_⟩
  change β.map (algebraMap F (AlgebraicClosure F)) = (N • γ).map (algebraMap F (AlgebraicClosure F))
  rw [hγK, ← hγ, ← natCast_zsmul γ N, Hom.map_zsmul, Hom.comp_zsmul, Hom.comp_id]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.SSEnd
section
noncomputable section
open TauCeti.Isogeny
namespace RamanujanPetersson.SS
variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]
theorem frobenius_notMem_range_of_sq_lt (ht : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)) :
    Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) := by
  rintro ⟨n, hn⟩
  have hdeg := congrArg Hom.degree hn
  rw [Hom.degree_ofIsogeny, degree_frobeniusIsogeny, ← zsmul_one, Hom.one_def, Hom.degree_zsmul,
    Hom.degree_id, mul_one] at hdeg
  have hch := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny (W := W.toAffine)
  rw [← hn, ← Hom.mul_def, ← zsmul_one n, Hom.one_def] at hch
  have hq : (Nat.card F : ℤ) = n ^ 2 := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hdeg
    simpa [Int.natAbs_sq] using this.symm
  have hcast : ((n * n : ℤ) : Hom W.toAffine W.toAffine) =
      ((W.frobeniusTrace * n - Nat.card F : ℤ) : Hom W.toAffine W.toAffine) := by
    push_cast
    simp only [← Hom.one_def, zsmul_eq_mul, nsmul_eq_mul, mul_one] at hch
    exact hch
  have hint := Int.cast_injective hcast
  have hpos : 0 < Nat.card F := Nat.card_pos
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hq
    omega
  have h2 : W.frobeniusTrace = 2 * n := by
    have : n * (2 * n - W.frobeniusTrace) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · linarith
  nlinarith
theorem commute_frobenius (f : Hom W.toAffine W.toAffine) :
    Commute f (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) := by
  have := Hom.frobenius_comp f
  exact (show _ * _ = _ * _ by rw [Hom.mul_def, Hom.mul_def]; exact this.symm)
theorem exists_zsmul_mem_adjoin_of_notMem
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ f : Hom W.toAffine W.toAffine,
      N • f ∈ Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)} := by
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  set a := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) π 1
  set v : Hom W.toAffine W.toAffine := 2 • π - a • 1 with hv_def
  have hv : v.dual = -v := Hom.dual_two_nsmul_sub_polar_smul_one π
  have hv₀ : v ≠ 0 := by
    intro h
    have hli := (linearIndependent_one_ofIsogeny_frobeniusIsogeny_iff W.toAffine).2 hπ
    have := LinearIndependent.pair_iff.1 hli (-a) 2 (by
      rw [← h, hv_def, two_zsmul, two_nsmul, neg_smul]; abel)
    omega
  refine ⟨4 * v.degree,
    mul_ne_zero four_ne_zero (Nat.cast_ne_zero.2 ((v.degree_eq_zero_iff).not.2 hv₀)), fun f ↦ ?_⟩
  set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  set u : Hom W.toAffine W.toAffine := 2 • f - t • 1 with hu_def
  have hu : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  have huv : u * v = v * u := by
    have hc := commute_frobenius W f
    have h1 : Commute (2 • f) (2 • π) := (hc.smul_left 2).smul_right 2
    have h2 : Commute (t • (1 : Hom W.toAffine W.toAffine)) (2 • π) :=
      ((Commute.one_left _).smul_left t).smul_right 2
    have h3 : Commute (2 • f) (a • (1 : Hom W.toAffine W.toAffine)) :=
      ((Commute.one_right _).smul_right a).smul_left 2
    have h4 : Commute (t • (1 : Hom W.toAffine W.toAffine)) (a • (1 : Hom W.toAffine W.toAffine)) :=
      ((Commute.one_left _).smul_left t).smul_right a
    exact ((h1.sub_left h2).sub_right (h3.sub_left h4))
  have h2 := Hom.mul_self_eq_neg_degree_of_dual_eq_neg (x := u + v)
    (by rw [Hom.dual_add, hu, hv, neg_add])
  rw [add_mul, mul_add, mul_add, ← huv, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu,
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv] at h2
  set e : ℤ := u.degree + v.degree - (u + v).degree
  have he : 2 • (u * v) = e • 1 := by
    rw [two_nsmul, sub_smul, add_smul]
    linear_combination (norm := abel_nf) h2
  have key : (2 * (v.degree : ℤ)) • u = -(e • v) := by
    have h3 := congrArg (· * v) he
    simp only [smul_mul_assoc, mul_assoc, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv, mul_neg,
      mul_smul_comm, mul_one, one_mul] at h3
    rw [← h3, smul_neg, neg_neg, mul_smul, two_zsmul, two_nsmul]
  have hf : (4 * (v.degree : ℤ)) • f = (2 * v.degree * t) • 1 - e • v := by
    rw [sub_eq_add_neg, ← key, hu_def]
    module
  rw [hf]
  have hπ' : π ∈ Algebra.adjoin ℤ {π} := Algebra.subset_adjoin rfl
  exact sub_mem (zsmul_mem (one_mem _) _) (zsmul_mem (sub_mem (nsmul_mem hπ' 2)
    (zsmul_mem (one_mem _) _)) _)
theorem hom_mul_comm (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (f g : Hom W.toAffine W.toAffine) : f * g = g * f := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_of_notMem W hπ
  have hc : Commute (N • g) (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) :=
    (commute_frobenius W g).smul_left N
  have h1 : Commute (N • f) (N • g) :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (h f) hc).symm
  have h2 : (N * N) • (f * g) = (N * N) • (g * f) := by
    have := h1.eq
    rw [smul_mul_smul_comm, smul_mul_smul_comm] at this
    exact this
  exact smul_right_injective _ (mul_ne_zero hN hN) h2
theorem module_finite_hom (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Module.Finite ℤ (Hom W.toAffine W.toAffine) := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_of_notMem W hπ
  let g : Hom W.toAffine W.toAffine →ₗ[ℤ] Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}) :=
    (N • LinearMap.id).codRestrict _ h
  have hg : Function.Injective g := fun f f' hff' ↦
    smul_right_injective _ hN (congrArg Subtype.val hff')
  have : Module.Finite ℤ (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)})) := by
    rw [toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny]
    exact Module.Finite.span_of_finite ℤ (Set.toFinite _)
  exact Module.Finite.of_injective g hg
theorem finrank_hom (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Module.finrank ℤ (Hom W.toAffine W.toAffine) = 2 := by
  have := module_finite_hom W hπ
  have h2 := (finrank_adjoin_ofIsogeny_frobeniusIsogeny_eq_two_iff W.toAffine).2 hπ
  rw [← Subalgebra.finrank_toSubmodule] at h2
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_of_notMem W hπ
  let g : Hom W.toAffine W.toAffine →ₗ[ℤ] Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}) :=
    (N • LinearMap.id).codRestrict _ h
  have hg : Function.Injective g := fun f f' hff' ↦
    smul_right_injective _ hN (congrArg Subtype.val hff')
  exact le_antisymm (h2 ▸ LinearMap.finrank_le_finrank_of_injective hg)
    (h2 ▸ Submodule.finrank_le _)
end RamanujanPetersson.SS
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.PrimePower
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [Fact p.Prime] [ExpChar F p]
  [DecidableEq (AlgebraicClosure F)]
theorem charP_of_expChar_fact {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [h : ExpChar K p] :
    CharP K p := by
  rcases h with h | ⟨hp⟩
  · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
  · assumption
omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem natCast_ne_zero_alg (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := by
  intro h
  have : ExpChar (AlgebraicClosure F) p :=
    expChar_of_injective_algebraMap (algebraMap F _).injective p
  have : CharP (AlgebraicClosure F) p := charP_of_expChar_fact
  have := (CharP.cast_eq_zero_iff (AlgebraicClosure F) p ℓ).1 h
  exact hℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 this).symm
omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem exists_basis_hom_of_sq_lt_pp (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    ∃ e₁ e₂ : Hom W.toAffine W.toAffine,
      ∀ f : Hom W.toAffine W.toAffine, ∃! c : ℤ × ℤ, f = c.1 • e₁ + c.2 • e₂ := by
  classical
  have hπ := SS.frobenius_notMem_range_of_sq_lt W (by rwa [Nat.card_eq_fintype_card])
  have := SS.module_finite_hom W hπ
  have : Module.Free ℤ (Hom W.toAffine W.toAffine) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ (Hom W.toAffine W.toAffine) (SS.finrank_hom W hπ)
  have key : ∀ c0 c1 : ℤ,
      b.repr (c0 • b 0 + c1 • b 1) = Finsupp.single 0 c0 + Finsupp.single 1 c1 := by
    intro c0 c1
    rw [map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  refine ⟨b 0, b 1, fun f => ⟨(b.repr f 0, b.repr f 1), ?_, ?_⟩⟩
  · have := b.sum_repr f
    rw [Fin.sum_univ_two] at this
    exact this.symm
  · rintro ⟨c0, c1⟩ hc
    simp only at hc
    have h := congrArg b.repr hc
    rw [key] at h
    have h0 := congrArg (fun g => g 0) h
    have h1 := congrArg (fun g => g 1) h
    simp at h0 h1
    exact Prod.ext h0.symm h1.symm
omit [DecidableEq F] in
theorem exists_generator_prime (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ∃ P : EPts W, ℓ • P = 0 ∧
      ∀ Q : EPts W, ℓ • Q = 0 → ∃ α : Hom W.toAffine W.toAffine, endAct W α P = Q := by
  classical
  have hchar : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := natCast_ne_zero_alg ℓ hℓ
  obtain ⟨e₁, e₂, hb⟩ := exists_basis_hom_of_sq_lt_pp W ht
  have hcard : Nat.card (Cyc.tors (EPts W) ℓ) = ℓ ^ 2 := by
    have := (W.toAffine.map (algebraMap F (AlgebraicClosure F))).natCard_setOf_zsmul_eq_zero
      (n := (ℓ : ℤ)) (by simpa using hchar)
    rw [show Nat.card (Cyc.tors (EPts W) ℓ) = Nat.card {R : EPts W | (ℓ : ℤ) • R = 0} from
      Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
        simp only [Cyc.mem_tors, natCast_zsmul, Set.mem_ofPred_eq]))]
    rw [this, Int.natAbs_natCast]
  exact Cyc.exists_cyclic_of_saturated (endAct W) hcard e₁ e₂ hb (fun r hr =>
    exists_eq_nsmul_of_torsion_pointMap_eq_zero W ℓ hchar r hr)
omit [Fintype F] [DecidableEq F] in
theorem epts_divisible (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) (hℓ : ℓ ≠ 0) (Q : EPts W) :
    ∃ y : EPts W, ℓ • y = Q := by
  have hne : ((ℓ : ℕ) : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F)))) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  obtain ⟨y, hy⟩ := Hom.pointMap_surjective hne Q
  exact ⟨y, by rwa [← nsmul_one, Hom.nsmul_pointMap, Hom.one_def, Hom.id_pointMap] at hy⟩
omit [DecidableEq F] in
theorem exists_generator_prime_pow (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (k : ℕ) :
    ∃ P : EPts W, (ℓ ^ k) • P = 0 ∧
      ∀ Q : EPts W, (ℓ ^ k) • Q = 0 → ∃ α : Hom W.toAffine W.toAffine, endAct W α P = Q := by
  obtain ⟨v, hv0, hv⟩ := exists_generator_prime W ht ℓ hℓ
  exact Cyc.exists_cyclic_pow (endAct W) ℓ (epts_divisible W ℓ (Fact.out : ℓ.Prime).ne_zero)
    hv0 hv k
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.LocalTate
section
noncomputable section
namespace RamanujanPetersson
theorem sq_lt_four_card_of_isOrdinary {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [ExpChar F p] (W : WeierstrassCurve F) [W.IsElliptic] (hW : W.IsOrdinary p) :
    W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
  have := Fintype.ofFinite F
  have : CharP F p := (TauCeti.CompatE.expChar_prime_iff (R := F) Fact.out).1 ‹_›
  have hle := W.frobeniusTrace_sq_le_four_mul_card
  refine lt_of_le_of_ne hle fun heq => ?_
  have hndvd := (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace (p := p) (W := W)).1 hW
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have hcard : (Nat.card F : ℤ) = (p : ℤ) ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hn]; push_cast; rfl
  have hp : (p : ℤ) ∣ W.frobeniusTrace ^ 2 := by
    rw [heq, hcard]
    exact Dvd.dvd.mul_left (dvd_pow_self _ n.pos.ne') _
  exact hndvd ((Nat.prime_iff_prime_int.1 Fact.out).dvd_of_dvd_pow hp)
theorem exists_generator_torsion {F : Type*} [Field F] [Finite F] {p : ℕ}
    [Fact p.Prime] [ExpChar F p] (hp5 : 5 ≤ p) (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) (N : ℕ) (hN0 : 0 < N) (hN : N.Coprime p)
    [DecidableEq (AlgebraicClosure F)] :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W
      (by rw [← Nat.card_eq_fintype_card]; exact sq_lt_four_card_of_isOrdinary W hW) ℓ hne
      (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Bridge.OrderBasis
section
noncomputable section
namespace RamanujanPetersson
theorem exists_basis_endF (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) :
    ∃ (ω : TauCeti.OrdinaryEnd hW) (s m : ℤ),
      (∀ z : TauCeti.OrdinaryEnd hW, ∃! uv : ℤ × ℤ, z = (uv.1 : TauCeti.OrdinaryEnd hW) +
        (uv.2 : TauCeti.OrdinaryEnd hW) * ω) ∧
      ω ^ 2 = (s : TauCeti.OrdinaryEnd hW) * ω - (m : TauCeti.OrdinaryEnd hW) ∧
      (endIndex x : ℤ) ^ 2 * (4 * m - s ^ 2) =
        4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2 := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob (shortW x.1 x.2) = (shortW x.1 x.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [htr]; exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  have hend : endIndex x =
      (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  rw [hend]
  set t := traceFrob (shortW x.1 x.2) with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := shortW x.1 x.2)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd x * frobEnd x = (t : EndF x) * frobEnd x - ((p ^ n : ℕ) : EndF x) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x.1 x.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd x)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd x) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd x)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd x))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  refine ⟨ω, s, m, fun z => ?_, hω, ?_⟩
  · obtain ⟨uv, h1⟩ := hb.2 z
    refine ⟨uv, h1.symm, fun uv' h2 => hb.1 ?_⟩
    rw [h1]; exact h2.symm
  · rw [hind, Int.natCast_natAbs, sq_abs]
    have := hdq; push_cast at this; linarith
end RamanujanPetersson
end
end
