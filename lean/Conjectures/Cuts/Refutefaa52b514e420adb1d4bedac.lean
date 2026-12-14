import Mathlib

theorem Conjectures.Cuts.Refutefaa52b514e420adb1d4bedac : ¬ (by
  classical
  exact ∀ (m r T k : ℕ), 0 < k →
    ∀ (source : Fin r → Bool) (A : Fin T → Fin r → Matrix (Fin m) (Fin m) ℂ)
      (weight : Fin T → ℂ) (w v : Fin k → Fin r) (i j : Fin m),
      let lifted := fun (t : Fin T) (a : Fin r) (x y : Bool × Fin m) =>
        if x.1 = source a ∧ y.1 = !(source a) then A t a x.2 y.2 else 0
      let product := fun (t : Fin T) (u : Fin k → Fin r) =>
        (List.ofFn (fun a => A t (u a))).prod
      let liftedProduct := fun (t : Fin T) (u : Fin k → Fin r) =>
        (List.ofFn (fun a =>
          (lifted t (u a) : Matrix (Bool × Fin m) (Bool × Fin m) ℂ))).prod
      Finset.sum Finset.univ (fun c : Bool => Finset.sum Finset.univ (fun d : Bool =>
        ‖Finset.sum Finset.univ (fun t : Fin T =>
          weight t * (liftedProduct t w) (c, i) (d, j) *
            star ((liftedProduct t v) (c, i) (d, j)))‖)) ≤
        ‖Finset.sum Finset.univ (fun t : Fin T =>
          weight t * (product t w) i j * star ((product t v) i j))‖) := by
  classical
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
  have hbad := h 2 1 1 2 (by decide) (fun _ => false) (fun _ _ => A)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) 0 1
  norm_num [List.ofFn_succ, Fintype.sum_bool, Fin.sum_univ_one, A, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.mul_apply, Pi.one_apply] at hbad
