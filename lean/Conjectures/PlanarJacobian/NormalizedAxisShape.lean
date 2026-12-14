import Mathlib

namespace NormalizedAxisShapeProof

noncomputable def ax {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) : Polynomial k :=
  MvPolynomial.eval₂ Polynomial.C (![Polynomial.X, 0] : Fin 2 → Polynomial k) P

theorem deriv_ax {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) :
    (ax P).derivative = ax (MvPolynomial.pderiv 0 P) := by
  classical
  unfold ax
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;>
      simp [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, Polynomial.derivative_mul, hp]
    ring

private theorem eval_ax {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) (x : k) :
    (ax P).eval x = MvPolynomial.eval (![x,0] : Fin 2 → k) P := by
  change Polynomial.evalRingHom x (MvPolynomial.eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have hc : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id k := by
    ext a
    simp
  rw [hc]
  change MvPolynomial.eval _ P = MvPolynomial.eval _ P
  congr 2
  funext i
  fin_cases i <;> simp

theorem eval_zero_ax {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) :
    (ax P).eval 0 = MvPolynomial.constantCoeff P := by
  rw [eval_ax]
  have he : (![0,0] : Fin 2 → k) = 0 := by funext i; fin_cases i <;> rfl
  rw [he,MvPolynomial.eval_zero]

theorem eval_one_ax {k : Type*} [Field k] (P : MvPolynomial (Fin 2) k) :
    (ax P).eval 1 = MvPolynomial.eval (![1,0] : Fin 2 → k) P :=
  eval_ax P 1

open Polynomial

theorem factor_at_zero_one {k : Type*} [Field k] (p : Polynomial k)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    ∃ u : Polynomial k, p = Polynomial.X * (1 - Polynomial.X) * u ∧
      u.eval 0 = p.derivative.eval 0 := by
  have hx : X ∣ p := by simpa using (dvd_iff_isRoot.mpr h0 : X - C 0 ∣ p)
  obtain ⟨q, hq⟩ := hx
  have hq1 : q.eval 1 = 0 := by simpa [hq] using h1
  obtain ⟨v, hv⟩ := (dvd_iff_isRoot.mpr hq1 : X - C 1 ∣ q)
  have h : p = X * (1 - X) * (-v) := by rw [hq, hv, C_1]; ring
  refine ⟨-v, h, ?_⟩
  rw [h, derivative_mul, derivative_mul]
  simp

end NormalizedAxisShapeProof

open NormalizedAxisShapeProof in
theorem Conjectures.PlanarJacobian.NormalizedAxisShape : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let restrict : (Fin 2 → k) → (Fin 2 → k) → A → Polynomial k := fun a v P =>
      MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P
    let Normal : (Fin 2 → A) → Prop := fun F =>
      (∀ i, MvPolynomial.constantCoeff (F i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (MvPolynomial.pderiv j (F i)) =
        if i = j then 1 else 0)
    let Eval : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) :=
      fun F a i => MvPolynomial.eval a (F i)
    ∀ F : Fin 2 → A, Normal F → J (F 0) (F 1) = 1 → Eval F ![1, 0] = 0 →
    let ax := restrict (![0, 0] : Fin 2 → k) (![1, 0] : Fin 2 → k)
    let B : Fin 2 → Polynomial k := fun i => ax (MvPolynomial.pderiv 1 (F i))
    let t : Polynomial k := Polynomial.X
    ∃ U : Fin 2 → Polynomial k,
      (∀ i, ax (F i) = t * (1 - t) * U i) ∧
      (fun i => (U i).eval 0) = (![1, 0] : Fin 2 → k) ∧
      (fun i => (B i).eval 0) = (![0, 1] : Fin 2 → k) ∧
      (ax (F 0)).derivative * B 1 - (ax (F 1)).derivative * B 0 = 1) := by
  classical
  intro k _ _
  dsimp only
  intro F normal jac collision
  have axisVars :
      (fun j : Fin 2 => Polynomial.C ((![0, 0] : Fin 2 → k) j) +
        Polynomial.C ((![1, 0] : Fin 2 → k) j) * (Polynomial.X : Polynomial k)) =
        (![Polynomial.X, 0] : Fin 2 → Polynomial k) := by
    funext j
    fin_cases j <;> simp
  simp only [axisVars]
  change ∃ U : Fin 2 → Polynomial k,
    (∀ i, ax (F i) = (Polynomial.X : Polynomial k) * (1 - Polynomial.X) * U i) ∧
    (fun i => (U i).eval 0) = ![1, 0] ∧
    (fun i => (ax (MvPolynomial.pderiv 1 (F i))).eval 0) = ![0, 1] ∧
    (ax (F 0)).derivative * ax (MvPolynomial.pderiv 1 (F 1)) -
    (ax (F 1)).derivative * ax (MvPolynomial.pderiv 1 (F 0)) = 1
  have ends (i : Fin 2) := congrFun collision i
  have factors (i : Fin 2) := factor_at_zero_one (ax (F i))
    ((eval_zero_ax _).trans (normal.1 i)) ((eval_one_ax _).trans (ends i))
  choose U hU hder using factors
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · funext i
    rw [hder, deriv_ax, eval_zero_ax, normal.2 i 0]
    fin_cases i <;> rfl
  · funext i
    rw [eval_zero_ax, normal.2 i 1]
    fin_cases i <;> rfl
  · rw [deriv_ax, deriv_ax]
    let φ := MvPolynomial.eval₂Hom Polynomial.C (![Polynomial.X, 0] : Fin 2 → Polynomial k)
    change φ (MvPolynomial.pderiv 0 (F 0)) * φ (MvPolynomial.pderiv 1 (F 1)) -
      φ (MvPolynomial.pderiv 0 (F 1)) * φ (MvPolynomial.pderiv 1 (F 0)) = 1
    rw [mul_comm (φ (MvPolynomial.pderiv 0 (F 1)))]
    rw [← map_mul, ← map_mul, ← map_sub, jac, map_one]
