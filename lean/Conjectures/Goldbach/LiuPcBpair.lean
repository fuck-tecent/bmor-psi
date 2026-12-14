import Mathlib

theorem Conjectures.Goldbach.LiuPcBpair : (by
  classical
  exact
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    ∀ W a (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n),
     let z := term W a n χ
     Summable (fun γ => ‖z γ‖) →
     ((‖∑' γ : ℝ, z γ‖^2:ℝ):ℂ) = ∑' p : ℝ × ℝ, z p.1 * star (z p.2)) := by
  intro _f term _K _main W a n _ χ z hz
  have h : Summable (fun γ => ‖star (z γ)‖) := by simpa using hz
  rw [← tsum_mul_tsum_of_summable_norm hz h, ← tsum_star]
  simp [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
