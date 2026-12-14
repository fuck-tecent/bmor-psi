import Mathlib
import Main

open Filter Topology

theorem Conjectures.Cuts.Refutea4aff4bfa70155d52bcc7afa : ¬ (by
  classical
  exact let g := fun y : ℝ =>
      ((∫ t : ℝ, (Real.exp (-Real.cosh (6*t)) : ℂ) *
        Complex.exp (-((t*y : ℝ) : ℂ)*Complex.I)).re)/(2*Real.pi)
    let V := fun (m : ℕ) (w : ℝ → ℝ) (y : ℝ) =>
      ∫ s : ℝ, g (y-s)/g 0 * (Real.sinc (5*(y-s)))^m *
        ((m : ℝ)/(4*Real.pi))*Real.sinc ((m : ℝ)*(y-s)/4) *
        Real.exp (s/4)*w (Real.exp s)
    let U := fun (m : ℕ) (w : ℝ → ℝ) =>
      let A := fun x : ℝ => (x ^ (-(1/2) : ℝ)) * (V m w (Real.log x))^2
      fun x => A x / (∫ y in Set.Ioi (0 : ℝ), A y)
    let Q := fun (N : ℕ) (w : ℝ → ℝ) (B : ℝ) =>
      let l := Real.log (Real.log (N : ℝ))
      let m := ⌊Real.log l / 16⌋₊
      let T := B + Real.log (8*l)
      let R := Real.exp (10*l^2/Real.log l)
      (∑ d ∈ N.divisors, if hd : d ≠ 0 then
        letI : NeZero d := ⟨hd⟩
        if 1 < d ∧ (N : ℝ)/(d : ℝ) ≤ R then
          ∑ χ : DirichletCharacter ℂ d, if χ.IsPrimitive then
            (χ (-1 : ZMod d)).re *
              ‖∑' t : ℝ, let z : ℂ := 1/2 + (t : ℂ)*Complex.I
                if |t| ≤ T ∧ χ.LFunction z = 0 then
                  (analyticOrderNatAt χ.LFunction z : ℂ) *
                    (N : ℂ)^((t : ℂ)*Complex.I) *
                    (∫ x in Set.Ioi (0 : ℝ), (U m w x : ℂ)*(x : ℂ)^(z-1))
                else 0‖^2
          else 0
        else 0
      else 0)/(N : ℝ)
    (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
      χ.IsPrimitive → 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
      ∃ (B : ℝ) (w : ℝ → ℝ), 0 < B ∧ (ContDiff ℝ ⊤ w ∧ HasCompactSupport w ∧
      Function.support w ⊆ Set.Ioo (42/100 : ℝ) (58/100) ∧ (∫ x : ℝ, (w x)^2) = 1) ∧
        (∀ x, w (1-x) = w x) ∧
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
          (Real.log (Real.log (N : ℝ)))^(-(1/6) : ℝ) ≤ |1 + Q N w B|) := by
  intro h
  obtain ⟨_, w, _, ⟨ha, _, hs, hi⟩, _⟩ :=
    h (fun d _ χ z hχ => LFunction_eq_zero_re_of_isPrimitive d χ hχ z)
  have hz : w =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 42/100 by norm_num)] with x hx
    change w x = 0
    by_contra hne
    exact (not_lt_of_ge hx.le) (hs (show x ∈ Function.support w from hne)).1
  have he : w = 0 := ha.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const hz
  rw [he] at hi
  norm_num at hi
