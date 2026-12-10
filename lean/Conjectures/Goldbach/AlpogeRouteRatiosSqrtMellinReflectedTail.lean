import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail.Integral

open Set Filter MeasureTheory Complex

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let k : ℝ := 5/4
    let A := fun x : ℝ => (1+x)^2/k+2*(1+x)/k^2+2/k^3
    ∀ (q : ℕ), 3 ≤ q → ∀ (η T : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ T →
      ∀ (m₀ m₁ : ℂ),
        let f := fun p : ℝ × ℝ =>
          let s := point η p.1
          let t := point η p.2
          W s t * (m₀*X q 0 s*X q 0 t + m₁*X q 1 s*X q 1 t) * K q s t
        MeasureTheory.Integrable f ∧
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
          128 * Real.pi * Real.exp 24 * (20 : ℝ)^(-2-2*η) *
            ((q : ℝ)/Real.pi)^(-2*η) * (‖m₀‖+‖m₁‖) * B q (2*η) *
            (1+1/(2*η)) * (1/(2*η)+8/7) * Real.exp (-k*T) * A 0 * A T) := by
  dsimp only
  intro q hq η T hη hη' hT m₀ m₁
  have hSinc (x : ℝ) :
      (if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))) =
        Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x=1
    · simp [hx]
    · rw [ite_eq_right hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp_rw [hSinc]
  have hArg (s t : ℂ) : (2:ℂ)-s-t = 2-(s+t) := by ring
  have hTail (s t : ℂ) :
      (∏' p:ℕ, if p.Prime ∧ ¬p∣q then
        ((1-(p:ℂ)^(-s-t))*(1-(p:ℂ)^(-(1-t)-t)-(p:ℂ)^(-(1-s)-s)+(p:ℂ)^(-s-t))) /
          ((1-(p:ℂ)^(-(1-t)-t))*(1-(p:ℂ)^(-(1-s)-s))) else 1) =
      ExteriorKernelProof.tail q (s+t) := by
    unfold ExteriorKernelProof.tail
    apply tprod_congr
    intro p
    by_cases hp : p.Prime ∧ ¬p∣q
    · rw [ite_eq_left hp,ite_eq_left hp]
      unfold ExteriorEulerBound.flash
      rw [show -s-t = -(s+t) by ring,show -(1-t)-t = (-1:ℂ) by ring,
        show -(1-s)-s = (-1:ℂ) by ring,Complex.cpow_neg_one,one_div]
      ring
    · rw [ite_eq_right hp,ite_eq_right hp]
  simp_rw [hArg,hTail]
  have h := SqrtReflected.finish q (by omega) η T hη hη' hT m₀ m₁
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  · rfl
  · unfold SqrtReflected.scale ReflectedExteriorCompose.budget
      ExteriorKernelProof.divisorBudget SqrtReflected.A
    rw [show (24:ℝ)=4+20 by norm_num,Real.exp_add]
    ring
