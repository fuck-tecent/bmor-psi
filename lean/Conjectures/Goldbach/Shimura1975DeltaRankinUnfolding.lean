import Mathlib
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Assemble

theorem Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let G := fun s : ℂ => Complex.Gammaℝ (s+1) * Complex.Gammaℝ (s+11) * Complex.Gammaℝ (s+12)
    let xi := fun s : ℂ => 1 + s * (s-1) * completedRiemannZeta₀ s
    let delta := fun z : ℂ => ∑' n : ℕ, (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z)
    let theta := fun (z : ℂ) (u : ℝ) => ∑' w : ℤ × ℤ,
      if w = (0,0) then (0 : ℝ) else
        Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))
    let E := fun (z s : ℂ) => (1 + s * (s-1) *
      (∫ u : ℝ in Set.Ioi 1, (theta z u : ℂ) * ((u : ℂ)^(s-1) + (u : ℂ)^(-s)))) / 2
    let dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}
    let kernel := fun (s z : ℂ) => ((z.im^10 * ‖delta z‖^2 : ℝ) : ℂ) * E z s
    let R := fun s : ℂ => (2 : ℂ)^13 * (∫ z in dom, kernel s z)
    ∀ s : ℂ, 1 < s.re →
      MeasureTheory.IntegrableOn (kernel s) dom ∧
      ∃ l : ℂ, HasProd (fac s) l ∧ R s = xi s * G s * l) := by
  exact fun _ hs => DeltaRankin.result hs
