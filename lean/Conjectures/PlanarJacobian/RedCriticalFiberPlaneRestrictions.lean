import Mathlib

open MvPolynomial in
set_option maxHeartbeats 1800000 in
private lemma critical_substitution {n : ℕ} (z : Fin n → ℂ)
    (h u v w : MvPolynomial (Fin n) ℂ)
    (hh : eval z h = 2) (hu : eval z u = 0)
    (hv : eval z v = -1/2) (hw : eval z w = 1/2) :
    let x := u^3+h*v
    let y := -u^2+h*w
    let s := 2*u^3*v+3*u^4*w+h*(v^2-3*u^2*w^2)+h^2*w^3
    let F := h - (-2*s^2*x+3*s*y^2-3*s^3*y) - 1
    eval z F = -1 ∧ ∀ i, eval z (pderiv i F) = 0 := by
  intro x y s F
  have hx : eval z x = -1 := by norm_num [x, hh, hu, hv]
  have hy : eval z y = 1 := by norm_num [y, hh, hu, hw]
  have hs : eval z s = 1 := by norm_num [s, hh, hu, hv, hw]
  constructor
  · norm_num [F, hh, hs, hx, hy]
  intro i
  have h2 : pderiv i (2 : MvPolynomial (Fin n) ℂ) = 0 := by
    simpa using (pderiv i : Derivation ℂ _ (MvPolynomial (Fin n) ℂ)).map_natCast 2
  have h3 : pderiv i (3 : MvPolynomial (Fin n) ℂ) = 0 := by
    simpa using (pderiv i : Derivation ℂ _ (MvPolynomial (Fin n) ℂ)).map_natCast 3
  simp only [F, map_sub, map_add, map_neg, pderiv_mul, pderiv_pow, pderiv_one,
    h2, h3, map_mul, map_zero, map_pow, map_natCast, map_ofNat, hx, hy, hs]
  simp only [s, x, y, map_sub, map_add, map_neg, pderiv_mul, pderiv_pow,
    h2, h3, map_mul, map_zero, map_pow, map_natCast, map_ofNat, hh, hu, hv, hw]
  norm_num
  ring

open MvPolynomial in
set_option maxHeartbeats 1600000 in
theorem Conjectures.PlanarJacobian.RedCriticalFiberPlaneRestrictions : (by
  classical
  exact
    let c : Fin 4 → ℂ := ![2, 0, -1/2, 1/2]
    let h : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
    let u : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
    let v : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
    let w : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
    let x := u^3+h*v
    let y := -u^2+h*w
    let s := 2*u^3*v+3*u^4*w+h*(v^2-3*u^2*w^2)+h^2*w^3
    let F := h - (-2*s^2*x+3*s*y^2-3*s^3*y) - 1
    MvPolynomial.eval c F = -1 ∧
    (∀ i, MvPolynomial.eval c (MvPolynomial.pderiv i F) = 0) ∧
    (∀ G : Fin 4 → MvPolynomial (Fin 4) ℂ, G 0 = F →
      Matrix.det (fun i j : Fin 4 => MvPolynomial.eval c (MvPolynomial.pderiv j (G i))) = 0) ∧
    ∀ a b : Fin 4 → ℂ,
      let f : MvPolynomial (Fin 2) ℂ := MvPolynomial.bind₁ (fun i =>
        MvPolynomial.C (c i) + MvPolynomial.C (a i)*MvPolynomial.X 0 +
        MvPolynomial.C (b i)*MvPolynomial.X 1) F
      ∀ g : MvPolynomial (Fin 2) ℂ,
        MvPolynomial.eval (fun _ => 0) (MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
         MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g) = 0) := by
  intro c h u v w x y s F
  have hc : eval c F = -1 ∧ ∀ i, eval c (pderiv i F) = 0 :=
    critical_substitution c h u v w (by rw [show h = X 0 from rfl, eval_X]; rfl)
      (by rw [show u = X 1 from rfl, eval_X]; rfl)
      (by rw [show v = X 2 from rfl, eval_X]; rfl)
      (by rw [show w = X 3 from rfl, eval_X]; rfl)
  refine ⟨hc.1, hc.2, ?_, ?_⟩
  · intro G hG
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    change eval c (pderiv j (G 0)) = 0
    rw [hG]
    exact hc.2 j
  intro a b f g
  let l : Fin 4 → MvPolynomial (Fin 2) ℂ := fun i =>
    C (c i) + C (a i)*X 0 + C (b i)*X 1
  have hl (i : Fin 4) : eval (fun _ => 0) (l i) = c i := by simp [l]
  have hz : ∀ i, eval (fun _ => 0) (pderiv i f) = 0 := by
    change ∀ i, eval (fun _ => 0) (pderiv i (bind₁ l F)) = 0
    simpa only [F, x, y, s, h, u, v, w, map_sub, map_add, map_mul, map_neg,
      map_pow, map_one, map_ofNat, bind₁_X_right] using
      (critical_substitution (fun _ => 0) (l 0) (l 1) (l 2) (l 3)
      (hl 0) (hl 1) (hl 2) (hl 3)).2
  rw [map_sub, map_mul, map_mul, hz, hz, zero_mul, zero_mul, sub_zero]
