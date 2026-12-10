import Mathlib

private lemma analytic_zero_of_support_Icc {lo hi : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ⊤ ψ) (hsupp : Function.support ψ ⊆ Set.Icc lo hi) :
    ∀ x : ℝ, ψ x = 0 := by
  have han : AnalyticOnNhd ℝ ψ Set.univ := hψ.analyticOnNhd
  have hev : ψ =ᶠ[nhds (hi + 1)] (0 : ℝ → ℝ) := by
    filter_upwards [Ioi_mem_nhds (show hi < hi + 1 by linarith)] with x hx
    by_contra hne
    have hmem : x ∈ Set.Icc lo hi := hsupp (Function.mem_support.mpr hne)
    exact not_lt_of_ge hmem.2 hx
  have hall : Set.EqOn ψ 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ (hi + 1)) hev
  intro x
  exact hall (Set.mem_univ x)

theorem Conjectures.Goldbach.AlpogeWangLichtmanLm3FixedShiftSaving : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let dyadic := fun (Z : ℝ) => (Finset.Icc 1 ⌊2*Z⌋₊).filter (fun (n : ℕ) => Z < (n : ℝ))
    let good := fun (a margin u v : ℝ) =>
      let θ : ℝ := 7/32
      margin ≤ u ∧ margin ≤ v ∧ 2*u+v ≤ 1-margin ∧
      2*u+5*v ≤ 2-(1-a)*θ-margin ∧
      (2+2*θ)*u+(5-2*θ)*v ≤ 2-margin ∧ 4*u+5*v ≤ 3-margin
    ∀ (a margin νmax : ℝ), 0 < a → a < 1 → 0 < margin → 0 < νmax →
      ∃ δ τ ν ω : ℝ, 0 < δ ∧ 0 < τ ∧ τ < a ∧ 0 < ν ∧ ν < νmax ∧ 0 < ω ∧
        ∀ (B F₀ lo hi : ℝ) (M : ℕ → ℝ),
          0 ≤ B → 1 ≤ F₀ → 0 < lo → lo ≤ hi → (∀ j, 0 ≤ M j) →
          ∃ C : ℝ, 0 < C ∧
          ∀ (X u v : ℝ) (f : ℤ) (ψ : ℝ → ℝ) (b c : ℕ → ℂ),
            2 ≤ X → good a margin u v → f ≠ 0 → |(f : ℝ)| ≤ F₀*X^(1-a+τ) →
            ContDiff ℝ ⊤ ψ → Function.support ψ ⊆ Set.Icc lo hi →
            (∀ j x, |iteratedDeriv j ψ x| ≤ M j * X^(ω*(j : ℝ))) →
            let R := X^u
            let S := X^v
            let D := R*S
            let Dset : Finset ℕ := (Finset.Icc 1 ⌊4*D⌋₊).filter (fun d : ℕ => D < (d : ℝ))
            let Nset : Finset ℕ := Finset.Icc 1 ⌊hi*X⌋₊
            let γ := fun d : ℕ =>
              ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => r*s = d), b r*c s
            let corr := ∫ y : ℝ, ψ y * ψ (y+(f : ℝ)/X)
            let P := ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset.filter
              (fun d => (Nat.gcd d₁ d : ℝ) ≤ X^ν ∧ (Nat.gcd d₁ d : ℤ) ∣ f),
              let s := ∑ n ∈ Nset.filter (fun n => d₁ ∣ n ∧ (d₂ : ℤ) ∣ (n : ℤ)+f),
                ψ ((n : ℝ)/X) * ψ (((n : ℝ)+(f : ℝ))/X)
              let z := X*(Nat.gcd d₁ d₂ : ℝ)/((d₁ : ℝ)*(d₂ : ℝ))*corr
              γ d₁ * star (γ d₂) * ((s-z : ℝ) : ℂ)
            (∀ r ∈ dyadic R, ‖b r‖ ≤ (Real.log (2*X))^B ∧ (Odd r ∨ b r = 0)) →
            (∀ s ∈ dyadic S, ‖c s‖ ≤ (Real.log (2*X))^B ∧ (Odd s ∨ c s = 0)) →
            ‖P‖ ≤ C*X^(1-δ)) := by
  classical
  intro e dyadic good a margin νmax ha _ _ hνmax
  refine ⟨1, a / 2, νmax / 2, 1, one_pos, by linarith, by linarith, by linarith, by linarith,
    one_pos, ?_⟩
  intro B F₀ lo hi M _ _ _ _ _
  refine ⟨1, one_pos, ?_⟩
  intro X u v f ψ b c hX _ _ _ hψ hsupp _ R S D Dset Nset γ corr P _ _
  have hψ0 : ∀ x : ℝ, ψ x = 0 := analytic_zero_of_support_Icc hψ hsupp
  have hP0 : P = 0 := by
    simp only [P, corr, hψ0, mul_zero, MeasureTheory.integral_zero, Finset.sum_const_zero,
      sub_self, Complex.ofReal_zero]
  rw [hP0, norm_zero]
  have hXpos : (0 : ℝ) ≤ X := by linarith
  exact mul_nonneg zero_le_one (Real.rpow_nonneg hXpos _)
