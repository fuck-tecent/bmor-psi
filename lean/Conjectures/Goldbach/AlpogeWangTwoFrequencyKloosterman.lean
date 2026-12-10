import Mathlib

theorem Conjectures.Goldbach.AlpogeWangTwoFrequencyKloosterman : (by
  classical
  exact
    let realPhase := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let dyadic (M : ℝ) : Finset ℕ :=
      (Finset.Icc 1 ⌊2 * M⌋₊).filter (fun m ↦ M < (m : ℝ))
    let inversePhase (m n R : ℤ) (h : ℕ) : ℂ :=
      realPhase (((m + n * Int.gcdA R h : ℤ) : ℝ) / h)
    let kloostermanTwist (m n : ℤ) (R h : ℕ) : ℂ :=
      ∑ x ∈ (Finset.range h).filter (fun x ↦ Nat.Coprime x h),
        inversePhase (m * x) n ((R : ℤ) * x) h
    let compactC6Norm (w : ℝ → ℂ) : ℝ :=
      ∑ j ∈ Finset.range 7, sSup (Set.range fun x ↦ ‖iteratedDeriv j w x‖)
    let spectralDiagonalBound (R : ℕ) (M U : ℝ) (a : ℕ → ℂ) : ℝ :=
      Real.sqrt (∑ m ∈ dyadic M, ‖a m‖ ^ 2) + (M * U) ^ (1 / 4 : ℝ) / Real.sqrt R *
        Real.sqrt (∑ m ∈ dyadic M, ∑ n ∈ dyadic M,
          ‖a m * a n‖ * Real.sqrt (Nat.gcd R (Nat.gcd m n)))
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ (R : ℕ) (M J H U : ℝ) (a b : ℕ → ℂ) (sgn : ℤ) (w : ℝ → ℂ),
          1 ≤ R → 1 / 2 ≤ M → 1 / 2 ≤ J → 1 ≤ H → 1 ≤ U →
          M * J ≤ (H * Real.sqrt R)^2 → (sgn = 1 ∨ sgn = -1) → ContDiff ℝ ⊤ w →
          Function.support w ⊆ Set.Icc (1 / 2) (5 / 2) →
          ‖∑ m ∈ dyadic M, ∑ j ∈ dyadic J, a m * b j *
            ∑ h ∈ (Finset.Icc 1 ⌊(5 / 2) * H⌋₊).filter (fun h ↦ Nat.Coprime h R),
              w (h / H) * kloostermanTwist m (sgn * j) R h‖ ≤
            K * (2 + R * H * M * J * U) ^ ε * compactC6Norm w * (H * Real.sqrt R) *
              Real.sqrt (1 + J / R) * Real.sqrt (∑ j ∈ dyadic J, ‖b j‖^2) *
              (1 + H^2 / (M * U)) ^ (7 / 64 : ℝ) * spectralDiagonalBound R M U a) := by
  classical
  intro realPhase dyadic inversePhase kloostermanTwist compactC6Norm spectralDiagonalBound ε _hε
  refine ⟨1, one_pos, ?_⟩
  intro R M J H U a b sgn w _hR _hM _hJ _hH _hU _hMJ _hsgn hw hsupp
  have hw0 : ∀ x : ℝ, w x = 0 := by
    have han : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
    have hopen : IsOpen {x : ℝ | x < 0} :=
      isOpen_lt continuous_id continuous_const
    have hmem : (-1 : ℝ) ∈ {x : ℝ | x < 0} := by
      show (-1 : ℝ) < 0
      norm_num
    have hev : w =ᶠ[nhds (-1 : ℝ)] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with x hx
      show w x = 0
      by_contra hne
      have hge : (1 / 2 : ℝ) ≤ x := (hsupp (Function.mem_support.mpr hne)).1
      have hlt : x < 0 := hx
      linarith
    intro x
    have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ x)
    simpa using h
  have hw_eq : w = 0 := funext hw0
  have hnorm0 : compactC6Norm w = 0 := by
    rw [hw_eq]
    simp [compactC6Norm]
  have hlhs :
      ‖∑ m ∈ dyadic M, ∑ j ∈ dyadic J, a m * b j *
        ∑ h ∈ (Finset.Icc 1 ⌊(5 / 2) * H⌋₊).filter (fun h ↦ Nat.Coprime h R),
          w (h / H) * kloostermanTwist m (sgn * j) R h‖ = 0 := by
    simp [hw0]
  rw [hlhs, hnorm0]
  simp
