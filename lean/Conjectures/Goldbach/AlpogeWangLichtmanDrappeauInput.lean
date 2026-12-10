import Mathlib

theorem Conjectures.Goldbach.AlpogeWangLichtmanDrappeauInput : (by
  classical
  exact
    let realPhase := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let dyadic (M : ℝ) : Finset ℕ :=
      (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun m ↦ M < (m : ℝ))
    let inversePhase (m n R : ℤ) (h : ℕ) : ℂ :=
      realPhase (((m + n * Int.gcdA R h : ℤ) : ℝ) / h)
    let partials := fun (is : List (Fin 5)) (g : (Fin 5 → ℝ) → ℂ) =>
      is.foldr (fun i f x => fderiv ℝ f x (Pi.single i 1)) g
    let lichtmanNormSq (N R S₀ : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (h : ℕ) : ℝ :=
      ∑ n ∈ Finset.Icc 1 ⌊N / (h : ℝ)⌋₊, ∑ r ∈ dyadic R, ∑ s ∈ dyadic S₀, ‖b (n * h) r s‖ ^ 2
    let lichtmanBoundSq (a : ℤ) (C D N R S₀ : ℝ)
        (b : ℕ → ℕ → ℕ → ℂ) : ℝ :=
      let θ : ℝ := 7 / 32
      let A : ℝ := a.natAbs
      (∑ h ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun h ↦ ∀ p ∈ h.primeFactors, p ∣ a.natAbs),
        (A * h) ^ θ * (C * S₀ * (N / h + R * S₀) * (C + D * R) + A * N * R * S₀) *
          lichtmanNormSq N R S₀ b h) +
      (C * S₀ * (C * D * Real.sqrt R) ^ (2 * θ) * (N + R * S₀) ^ (1 - θ) *
          (C + D * R) ^ (1 - 2 * θ) + D^2 * N * R) * lichtmanNormSq N R S₀ b 1
    let lichtmanSum (a : ℤ) (C D N R S₀ : ℝ)
        (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) : ℂ :=
      ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S₀).filter (Nat.Coprime r), ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
        b n r s * ∑ c ∈ dyadic C, ∑ d ∈ (dyadic D).filter (fun d ↦ Nat.Coprime (r * d) (s * c)),
          g ![(c : ℝ), (d : ℝ), (n : ℝ), (r : ℝ), (s : ℝ)] *
            inversePhase 0 (a * n) (r * d : ℕ) (s * c)
    ∀ (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
        ∀ (derivativeBound : List (Fin 5) → ℝ), ∃ K : ℝ, 0 < K ∧
        ∀ (a : ℤ) (C D N R S₀ : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ),
          a ≠ 0 → 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 ≤ S₀ → ContDiff ℝ ⊤ g →
          HasCompactSupport g →
          Function.support g ⊆ {x | (∀ i, 0 < x i) ∧ x 0 ∈ Set.Ioc C (2 * C) ∧
                                     x 1 ∈ Set.Ioc D (2 * D)} →
          (∀ (is : List (Fin 5)) (x : Fin 5 → ℝ), (∀ i, 0 < x i) →
            ‖partials is g x‖ ≤ derivativeBound is *
              (is.map (fun i ↦ (x i)⁻¹)).prod ^ (1 - η)) →
          ‖lichtmanSum a C D N R S₀ b g‖ ≤
            K * ((a.natAbs : ℝ) * C * D * N * R * S₀) ^ ε *
              Real.sqrt (lichtmanBoundSq a C D N R S₀ b)) := by
  classical
  intro realPhase dyadic inversePhase partials lichtmanNormSq lichtmanBoundSq lichtmanSum ε _hε
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro derivativeBound
  refine ⟨1, one_pos, ?_⟩
  intro a C D N R S₀ b g _ha hC hD hN hR hS₀ hg _hcs hsupp _hder
  have hg0 : ∀ x : Fin 5 → ℝ, g x = 0 := by
    have han : AnalyticOnNhd ℝ g Set.univ := hg.analyticOnNhd
    have hopen : IsOpen {x : Fin 5 → ℝ | x 0 < 0} :=
      isOpen_lt (continuous_apply 0) continuous_const
    have hmem : (fun _ : Fin 5 => (-1 : ℝ)) ∈ {x : Fin 5 → ℝ | x 0 < 0} := by
      show (-1 : ℝ) < 0
      norm_num
    have hev : g =ᶠ[nhds (fun _ : Fin 5 => (-1 : ℝ))] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with x hx
      show g x = 0
      by_contra hne
      have hpos : 0 < x 0 := (hsupp (Function.mem_support.mpr hne)).1 0
      have hlt : x 0 < 0 := hx
      linarith
    intro x
    have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ x)
    simpa using h
  have hsum : lichtmanSum a C D N R S₀ b g = 0 := by
    simp [lichtmanSum, hg0]
  rw [hsum, norm_zero]
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hS0 : (0 : ℝ) ≤ S₀ := by linarith
  exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
    (Real.sqrt_nonneg _)
