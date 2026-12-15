import Conjectures.Goldbach.FnsTwistsAtTwo.GoodTwistInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.InertiaAction
import Conjectures.Goldbach.FnsTwistsAtTwo.QuadraticTwistsAtTwo
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalTorsion

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

/-- A square of a Galois element fixes the square root used in the twist equivalence. -/
theorem freyTwistTorsionEquiv_intertwines_square (p : ℕ) (a b : ℤ) {d d₀ : ℤ}
    (hd₀ : d₀ ≠ 0) (u : Lˣ) (hu : (u : L) ^ 2 * (d₀ : L) = (d : L))
    (g : L ≃ₐ[ℚ] L) (P : torsion p (freyCurve a b d)) :
    freyTwistTorsionEquiv p a b u hu (torsionAction p (freyCurve a b d) (g * g) P) =
      torsionAction p (freyCurve a b d₀) (g * g) (freyTwistTorsionEquiv p a b u hu P) := by
  have hd₀' : (d₀ : L) ≠ 0 := by exact_mod_cast hd₀
  have hs : (g (u : L)) ^ 2 = (u : L) ^ 2 := by
    apply mul_right_cancel₀ hd₀'
    calc
      (g (u : L)) ^ 2 * (d₀ : L) = g ((u : L) ^ 2 * (d₀ : L)) := by
        rw [map_mul, map_pow, map_intCast]
      _ = (u : L) ^ 2 * (d₀ : L) := by rw [hu, map_intCast]
  have hgg : (g * g) (u : L) = (u : L) := by
    rw [AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  exact Subtype.ext (freyTwistPointEquiv_intertwines_fixed a b u hu (g * g) hgg P.val)

theorem exists_frey_twist_torsion_equiv_square (p : ℕ) (a b : ℤ) {d d₀ : ℤ}
    (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) :
    ∃ e : torsion p (freyCurve a b d) ≃+ torsion p (freyCurve a b d₀),
      ∀ (g : L ≃ₐ[ℚ] L) P, e (torsionAction p (freyCurve a b d) (g * g) P) =
        torsionAction p (freyCurve a b d₀) (g * g) (e P) := by
  have hd' : (d : L) ≠ 0 := by exact_mod_cast hd
  have hd₀' : (d₀ : L) ≠ 0 := by exact_mod_cast hd₀
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((d : L) / (d₀ : L)) (n := 2) two_pos
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hw
    exact div_ne_zero hd' hd₀' hw.symm
  let u : Lˣ := Units.mk0 w hw₀
  have hu : (u : L) ^ 2 * (d₀ : L) = (d : L) := by
    change w ^ 2 * (d₀ : L) = (d : L)
    rw [hw, div_mul_cancel₀ _ hd₀']
  exact ⟨freyTwistTorsionEquiv p a b u hu,
    fun g P => freyTwistTorsionEquiv_intertwines_square p a b hd₀ u hu g P⟩

private theorem nonzero_fixed_torsion_iff {p : ℕ} {E F : WeierstrassCurve ℚ} (g : L ≃ₐ[ℚ] L)
    (u : torsion p E →+ torsion p F) (hu : Function.Bijective u)
    (he : ∀ P, u (torsionAction p E g P) = torsionAction p F g (u P)) :
    (∃ P : torsion p E, P ≠ 0 ∧ torsionAction p E g P = P) ↔
      ∃ Q : torsion p F, Q ≠ 0 ∧ torsionAction p F g Q = Q := by
  constructor
  · rintro ⟨P, hP, hfix⟩
    refine ⟨u P, fun h => hP (hu.injective (h.trans u.map_zero.symm)), ?_⟩
    rw [← he, hfix]
  · rintro ⟨Q, hQ, hfix⟩
    obtain ⟨P, rfl⟩ := hu.surjective Q
    refine ⟨P, ?_, hu.injective ?_⟩
    · intro h
      rw [h, map_zero] at hQ
      exact hQ rfl
    · rw [he, hfix]

theorem TorsionCongruent.nonzero_fixed_iff {p : ℕ} {E F : WeierstrassCurve ℚ}
    (h : TorsionCongruent p E F) (g : L ≃ₐ[ℚ] L) :
    (∃ P : torsion p E, P ≠ 0 ∧ torsionAction p E g P = P) ↔
      ∃ Q : torsion p F, Q ≠ 0 ∧ torsionAction p F g Q = Q := by
  obtain ⟨u, hu, he⟩ := h
  exact nonzero_fixed_torsion_iff g u hu (he g)

theorem frey_twists_nonzero_fixed_square_iff (p : ℕ) (a b : ℤ) {d d₀ : ℤ}
    (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) (g : L ≃ₐ[ℚ] L) :
    (∃ P : torsion p (freyCurve a b d), P ≠ 0 ∧
      torsionAction p (freyCurve a b d) (g * g) P = P) ↔
    ∃ P : torsion p (freyCurve a b d₀), P ≠ 0 ∧
      torsionAction p (freyCurve a b d₀) (g * g) P = P := by
  obtain ⟨e, he⟩ := exists_frey_twist_torsion_equiv_square p a b hd hd₀
  exact nonzero_fixed_torsion_iff (g * g) e.toAddMonoidHom e.bijective (he g)

/-- A nonzero point fixed by an automorphism square transfers across a rational model
change and then to every nonzero Frey twist. -/
theorem exists_nonzero_fixed_on_frey_twist_of_model {p : ℕ} {a b d d₀ : ℤ}
    (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) (C : VariableChange ℚ) {E : WeierstrassCurve ℚ}
    (hC : C • freyCurve a b d₀ = E) (g : L ≃ₐ[ℚ] L)
    (hE : ∃ P : torsion p E, P ≠ 0 ∧ torsionAction p E (g * g) P = P) :
    ∃ Q : torsion p (freyCurve a b d), Q ≠ 0 ∧
      torsionAction p (freyCurve a b d) (g * g) Q = Q := by
  have hcong : TorsionCongruent p (freyCurve a b d₀) E := by
    simpa only [hC] using rational_change_torsion_congruent p C (freyCurve a b d₀)
  exact (frey_twists_nonzero_fixed_square_iff p a b hd hd₀ g).mpr
    ((hcong.nonzero_fixed_iff (g * g)).mpr hE)

private theorem goodCurve_has_nonzero_prime_torsion {p : ℕ} (hp : p.Prime) (A B : ℤ) :
    ∃ P : torsion p (goodCurve A B), P ≠ 0 := by
  let E : WeierstrassCurve ℤ := ⟨0, 0, 1, A, B⟩
  let W := (goodCurve A B).baseChange L
  have hmod : (Int.castRingHom (ZMod 2)) E.Δ = 1 := by
    have h : ∀ a b : ZMod 2, (⟨0, 0, 1, a, b⟩ : WeierstrassCurve (ZMod 2)).Δ = 1 := by
      decide
    rw [← map_Δ]
    simpa only [E, WeierstrassCurve.map, map_zero, map_one, Int.coe_castRingHom] using
      h (A : ZMod 2) (B : ZMod 2)
  have hδ : E.Δ ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hmod
    exact zero_ne_one hmod
  have hW : W = E.map (Int.castRingHom L) := by
    ext <;> norm_num [W, E, goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have : W.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, hW, map_Δ]
    intro he
    apply hδ
    exact (RingHom.injective_int (Int.castRingHom L)) (he.trans (map_zero (Int.castRingHom L)).symm)
  let C : VariableChange L := ⟨1, 0, 0, -1 / 2⟩
  let V := C • W
  have h₁ : V.toAffine.a₁ = 0 := by
    norm_num [V, C, W, variableChange_a₁, goodCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map]
  have h₃ : V.toAffine.a₃ = 0 := by
    norm_num [V, C, W, variableChange_a₃, goodCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map]
  obtain ⟨P, hP, hPt⟩ := exists_nonzero_prime_torsion h₁ h₃ hp
  let e := changePointEquiv C W
  have hKill : p • e.symm P = 0 := by rw [← map_nsmul, hPt, map_zero]
  refine ⟨ofTorsionPoint (E := goodCurve A B) (e.symm P) hKill, ?_⟩
  intro h
  have he : e.symm P = 0 := congrArg Subtype.val h
  exact hP (e.symm.injective (he.trans e.symm.map_zero.symm))

/-- A good model at two has a nonzero odd prime torsion point fixed by every
residue-trivial element. -/
theorem good_exists_nonzero_fixed_torsion {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (h2 : v (2 : L) < 1) {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (A B : ℤ) (g : L ≃ₐ[ℚ] L) (hg : ∀ z : L, v z ≤ 1 → v (g z - z) < 1) :
    ∃ P : torsion p (goodCurve A B), P ≠ 0 ∧ torsionAction p (goodCurve A B) g P = P := by
  obtain ⟨P, hP⟩ := goodCurve_has_nonzero_prime_torsion hp A B
  exact ⟨P, hP, good_torsion_fixed_of_residue_trivial v h2 hpodd g hg P⟩

/-- The smooth affine locus of a nodal model supplies a nonzero fixed prime torsion point. -/
theorem nodal_exists_nonzero_fixed_torsion {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (h2 : v (2 : L) < 1) {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {E : WeierstrassCurve ℚ} (ha₁ : E.a₁ = 1) (ha₃ : E.a₃ = 0) (hΔ : (E.baseChange L).Δ ≠ 0)
    (ha₂ : v (E.baseChange L).a₂ ≤ 1) (ha₄ : v (E.baseChange L).a₄ < 1)
    (ha₆ : v (E.baseChange L).a₆ < 1)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ z : L, v z ≤ 1 → v (g z - z) < 1) :
    ∃ P : torsion p E, P ≠ 0 ∧ torsionAction p E g P = P := by
  let W := E.baseChange L
  have hW : W = ⟨1, W.a₂, 0, W.a₄, W.a₆⟩ := by
    ext <;> simp [W, WeierstrassCurve.baseChange, WeierstrassCurve.map, ha₁, ha₃]
  have hLift : ∃ (x y : L) (h : W.toAffine.Nonsingular x y),
      p • Point.some x y h = 0 ∧ v x = 1 ∧ v y ≤ 1 := by
    rw [hW]
    exact exists_nodal_prime_torsion v h2 hp hpodd (hW ▸ hΔ) ha₂ ha₄ ha₆
  obtain ⟨x, y, h, hPt, hx, hy⟩ := hLift
  let P : torsion p E := ofTorsionPoint (Point.some x y h) hPt
  refine ⟨P, fun hP => Point.some_ne_zero h (congrArg Subtype.val hP), ?_⟩
  exact Subtype.ext (residue_trivial_fixes_nodal_odd_torsion v h2 hpodd ha₁ ha₃ ha₂
    ha₄.le ha₆.le g hg h hPt hx hy)

theorem exists_nonzero_fixed_square_frey_good_twist
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (h2 : v (2 : L) < 1) {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {a b d d₀ A B : ℤ} (hd : d ≠ 0) (hd₀ : d₀ ≠ 0)
    (C : VariableChange ℚ) (hC : C • freyCurve a b d₀ = goodCurve A B)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ z : L, v z ≤ 1 → v (g z - z) < 1) :
    ∃ P : torsion p (freyCurve a b d), P ≠ 0 ∧
      torsionAction p (freyCurve a b d) (g * g) P = P := by
  apply exists_nonzero_fixed_on_frey_twist_of_model hd hd₀ C hC g
  exact good_exists_nonzero_fixed_torsion v h2 hp hpodd A B (g * g)
    (residue_trivial_at_product v g g hg hg)

theorem exists_nonzero_fixed_square_frey_nodal_twist
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (h2 : v (2 : L) < 1) {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {a b d d₀ : ℤ} (hd : d ≠ 0) (hd₀ : d₀ ≠ 0)
    (C : VariableChange ℚ) {E : WeierstrassCurve ℚ} (hC : C • freyCurve a b d₀ = E)
    (ha₁ : E.a₁ = 1) (ha₃ : E.a₃ = 0) (hΔ : (E.baseChange L).Δ ≠ 0)
    (ha₂ : v (E.baseChange L).a₂ ≤ 1) (ha₄ : v (E.baseChange L).a₄ < 1)
    (ha₆ : v (E.baseChange L).a₆ < 1)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ z : L, v z ≤ 1 → v (g z - z) < 1) :
    ∃ P : torsion p (freyCurve a b d), P ≠ 0 ∧
      torsionAction p (freyCurve a b d) (g * g) P = P := by
  apply exists_nonzero_fixed_on_frey_twist_of_model hd hd₀ C hC g
  exact nodal_exists_nonzero_fixed_torsion v h2 hp hpodd ha₁ ha₃ hΔ ha₂ ha₄ ha₆ (g * g)
    (residue_trivial_at_product v g g hg hg)

end Conjectures.Goldbach.FnsTwistsAtTwoAux
