import Conjectures.Goldbach.FnsTwistsAtTwo.SupersingularInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.ThreeTorsionPoints
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Conjectures.Goldbach.FnsTwistsAtTwo.QuarticSeparation

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

variable {K k Γ₀ : Type*} [Field K] [Field k] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The point-form criterion for trivial inertia on a supersingular model. -/
theorem supersingular_fixed_of_three_points (v : Valuation K Γ₀) (h2 : v 2 < 1)
    (E : WeierstrassCurve k) (C : VariableChange K) {s : K}
    (hC : C • E.baseChange K = ⟨s, 0, 1, 0, 0⟩) (hs : v s < 1)
    (g : K ≃ₐ[k] K) (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1)
    {n : ℕ} (hn : Odd n) (Q : Fin 3 → (E.toAffine.baseChange K).Point)
    (hQi : Function.Injective Q) (hQ₀ : ∀ i, Q i ≠ 0) (ht : ∀ i, n • Q i = 0)
    (hfix : ∀ i, Point.map (W' := E.toAffine) g.toAlgHom (Q i) = Q i)
    {m : ℕ} (hm : Odd m) {P : (E.toAffine.baseChange K).Point} (hP : m • P = 0) :
    Point.map (W' := E.toAffine) g.toAlgHom P = P := by
  have ha (i : Fin 3) : ∃ x y, ∃ h : (E.toAffine.baseChange K).Nonsingular x y,
      Q i = Point.some x y h := by
    cases he : Q i with
    | zero => exact (hQ₀ i he).elim
    | some x y hy => exact ⟨x, y, hy, rfl⟩
  choose x y h hQ using ha
  refine supersingular_fixed_by_inertia_of_three v h2 E C hC hs g hres hn x y h ?_ ?_ ?_ hm hP
  · intro i
    rw [← hQ i]
    exact ht i
  · intro i j he
    apply hQi
    rw [hQ i, hQ j, Point.some.injEq]
    exact Prod.ext_iff.mp he
  · intro i
    have hfi := hfix i
    rw [hQ i, Point.map_some, Point.some.injEq] at hfi
    exact hfi

/-- If a residue-trivial automorphism fixes one nonzero point of prime torsion of
order greater than three, it fixes every odd torsion point on this model. -/
theorem supersingular_fixed_of_one_prime_point (v : Valuation K Γ₀) (h2 : v 2 < 1)
    (E : WeierstrassCurve k) (C : VariableChange K) {s : K}
    (hC : C • E.baseChange K = ⟨s, 0, 1, 0, 0⟩) (hs : v s < 1)
    (g : K ≃ₐ[k] K) (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1)
    {n : ℕ} (hn : n.Prime) (hlarge : 3 < n) {Q : (E.toAffine.baseChange K).Point}
    (hQ : Q ≠ 0) (ht : n • Q = 0) (hfix : Point.map (W' := E.toAffine) g.toAlgHom Q = Q)
    {m : ℕ} (hm : Odd m) {P : (E.toAffine.baseChange K).Point} (hP : m • P = 0) :
    Point.map (W' := E.toAffine) g.toAlgHom P = P := by
  let q (i : Fin 3) := (i.val + 1) • Q
  have horder : addOrderOf Q = n :=
    ((Nat.dvd_prime hn).mp (addOrderOf_dvd_of_nsmul_eq_zero ht)).resolve_left
      (fun h => hQ (AddMonoid.addOrderOf_eq_one_iff.mp h))
  have hlt (i : Fin 3) : i.val + 1 < n := by have := i.isLt; omega
  have hi : Function.Injective q := by
    intro i j h
    apply Fin.ext
    have he : (i.val + 1) % addOrderOf Q = (j.val + 1) % addOrderOf Q :=
      nsmul_inj_mod.mp h
    rw [horder, Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)] at he
    omega
  have hne (i : Fin 3) : q i ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [horder] at hd
    have hzero := Nat.eq_zero_of_dvd_of_lt hd (hlt i)
    omega
  have hkill (i : Fin 3) : n • q i = 0 := by
    dsimp only [q]
    rw [← mul_nsmul, mul_comm, mul_nsmul, ht, nsmul_zero]
  have hfixq (i : Fin 3) : Point.map (W' := E.toAffine) g.toAlgHom (q i) = q i := by
    dsimp only [q]
    rw [map_nsmul, hfix]
  exact supersingular_fixed_of_three_points v h2 E C hC hs g hres
    (hn.odd_of_ne_two (by omega)) q hi hne hkill hfixq hm hP

/-- A residue-trivial automorphism fixing three-torsion fixes all odd torsion on
a potentially supersingular short curve. -/
theorem supersingular_fixed_of_three_torsion [CharZero K] [IsAlgClosed K]
    (v : Valuation K Γ₀) (h2 : v 2 < 1) (E : WeierstrassCurve k) (C : VariableChange K)
    {s A B : K} (hW : E.baseChange K = shortModel A B) (hΔ : (shortModel A B).Δ ≠ 0)
    (hC : C • E.baseChange K = ⟨s, 0, 1, 0, 0⟩) (hs : v s < 1)
    (g : K ≃ₐ[k] K) (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1)
    (hfix : ∀ Q : (E.toAffine.baseChange K).Point, (3 : ℕ) • Q = 0 →
      Point.map (W' := E.toAffine) g.toAlgHom Q = Q)
    {m : ℕ} (hm : Odd m) {P : (E.toAffine.baseChange K).Point} (hP : m • P = 0) :
    Point.map (W' := E.toAffine) g.toAlgHom P = P := by
  let a := -B / 2
  let b := A / 3
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + b ^ 3) (n := 3) (by decide)
  have hη₀ : η ≠ 0 := by
    intro h
    apply hΔ
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hη
    simp only [shortModel, Δ, b₂, b₄, b₆, b₈]
    dsimp [a, b] at hη
    linear_combination 1728 * hη
  let q : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hq : q.degree ≠ 0 := by
    rw [show q.degree = 2 by dsimp only [q]; compute_degree <;> norm_num]
    decide
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root q hq
  have hz : ζ ^ 2 + ζ + 1 = 0 := by simpa [Polynomial.IsRoot, q] using hζ
  obtain ⟨R, hRη, hRζ⟩ := QuarticSeparation.exists_resolvent hη hz
  have hζne : ζ ^ 2 ≠ ζ := by
    intro h
    have h' : ζ * (ζ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h1
    · rw [h0] at hz
      norm_num at hz
    · rw [sub_eq_zero.mp h1] at hz
      norm_num at hz
  have h01 : R.root 0 ≠ R.root 1 := by
    intro he
    have hrr : R.r₁ + R.r₂ = 0 := by
      simp [QuarticSeparation.Resolvent.root] at he
      linear_combination he / 2
    have hsq : R.r₁ ^ 2 = R.r₂ ^ 2 := by rw [add_eq_zero_iff_eq_neg.mp hrr, neg_sq]
    rw [R.r₁_sq, R.r₂_sq, hRη, hRζ] at hsq
    exact hζne (mul_right_cancel₀ hη₀ (add_left_cancel hsq.symm))
  have hroot (i : Fin 4) :
      ∃ y, ∃ h : (shortModel A B).toAffine.Nonsingular (R.root i) y,
        y ≠ 0 ∧ (3 : ℕ) • Point.some (R.root i) y h = 0 := by
    have hh := R.quartic_zero i
    apply three_torsion_of_quartic_root hΔ
    dsimp [QuarticSeparation.quartic, a, b] at hh
    convert hh using 1
    ring
  obtain ⟨y₀, hy₀, hy₀ne, ht₀⟩ := hroot 0
  obtain ⟨y₁, hy₁, -, ht₁⟩ := hroot 1
  let e : (shortModel A B).toAffine.Point ≃+ (E.toAffine.baseChange K).Point := by
    rw [show E.toAffine.baseChange K = (shortModel A B).toAffine from congrArg toAffine hW]
  let Q₀ := e (Point.some (R.root 0) y₀ hy₀)
  let Q₁ := e (Point.some (R.root 1) y₁ hy₁)
  have hQ₀ : Q₀ ≠ 0 := fun he => Point.some_ne_zero hy₀ (e.injective (he.trans e.map_zero.symm))
  have hQ₁ : Q₁ ≠ 0 := fun he => Point.some_ne_zero hy₁ (e.injective (he.trans e.map_zero.symm))
  have hn₀₀ : Q₀ ≠ -Q₀ := by
    intro he
    change e (Point.some (R.root 0) y₀ hy₀) = -e (Point.some (R.root 0) y₀ hy₀) at he
    rw [← e.map_neg] at he
    have hin := e.injective he
    rw [Point.neg_some, Point.some.injEq] at hin
    apply hy₀ne
    have heq := hin.2
    change y₀ = -y₀ - 0 * R.root 0 - 0 at heq
    linear_combination heq / 2
  have hn₀₁ : Q₀ ≠ Q₁ := fun he => h01 (Point.some.inj (e.injective he)).1
  have hn₀₁' : -Q₀ ≠ Q₁ := by
    intro he
    change -e (Point.some (R.root 0) y₀ hy₀) = e (Point.some (R.root 1) y₁ hy₁) at he
    rw [← e.map_neg] at he
    have he' := e.injective he
    rw [Point.neg_some] at he'
    exact h01 (Point.some.inj he').1
  let Q : Fin 3 → (E.toAffine.baseChange K).Point := ![Q₀, -Q₀, Q₁]
  have hQi : Function.Injective Q := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [Q] at he ⊢ <;> aesop
  have hQne (i : Fin 3) : Q i ≠ 0 := by fin_cases i <;> simp [Q, hQ₀, hQ₁]
  have hQ₀t : (3 : ℕ) • Q₀ = 0 := by dsimp only [Q₀]; rw [← map_nsmul, ht₀, e.map_zero]
  have hQ₁t : (3 : ℕ) • Q₁ = 0 := by dsimp only [Q₁]; rw [← map_nsmul, ht₁, e.map_zero]
  have hQt (i : Fin 3) : (3 : ℕ) • Q i = 0 := by
    fin_cases i <;> simp [Q, hQ₀t, hQ₁t]
  exact supersingular_fixed_of_three_points v h2 E C hC hs g hres
    (by decide : Odd (3 : ℕ)) Q hQi hQne hQt (fun i => hfix _ (hQt i)) hm hP

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux
