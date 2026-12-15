import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping
import Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram.LinearAlgebra
import Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram.LiouvilleSmallSlope
import Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram.RetainedMatrix

/- L-twin-primes-f3-chowla-retained-matrix-schur-norm-and-bessel-gram
   OurGoldbachProofs/fq-char3-exp-two-point-chowla, HarvestStatements.Task08Stmt -/
theorem Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram :
((∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (R₁ R₂ : ℝ),
    0 ≤ R₁ → 0 ≤ R₂ →
    (∀ r : Fin m, (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖) ≤ R₁) →
    (∀ s : Fin n, (Finset.univ : Finset (Fin m)).sum (fun r => ‖A r s‖) ≤ R₂) →
    ∀ v : Fin n → ℂ,
      (Finset.univ : Finset (Fin m)).sum
        (fun r => ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2) ≤
      R₁ * R₂ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖v s‖ ^ 2)) ∧
 (∀ (l I_max : ℕ) (δ' η : ℝ),
    0 < δ' → δ' < 1 → 0 ≤ η →
    (1 + δ') * η ≤ δ' / 2 →
    (I_max : ℝ) ≤ η * (l : ℝ) →
    ∀ i ∈ Finset.range (I_max + 1),
      2 * (i : ℝ) + (1 - δ') * ((l : ℝ) - (i : ℝ)) ≤ (1 - δ' / 2) * (l : ℝ))) ∧
(∀ (N_pts K : ℕ) (u : Fin K → Fin N_pts → ℂ) (v : Fin N_pts → ℂ)
   (z : Fin K → ℂ) (ε_off : ℝ),
  1 ≤ N_pts → 1 ≤ K → 0 ≤ ε_off →
  let ip : (Fin N_pts → ℂ) → (Fin N_pts → ℂ) → ℂ :=
    fun f g => ((N_pts : ℂ)⁻¹) *
      (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (f x) * g x)
  let normSq : (Fin N_pts → ℂ) → ℝ :=
    fun f => ((N_pts : ℝ)⁻¹) *
      (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖f x‖ ^ 2)
  (∀ j : Fin K, normSq (u j) ≤ 1) →
  (∀ i j : Fin K, i ≠ j → ‖ip (u i) (u j)‖ ≤ ε_off) →
  normSq (fun x => (Finset.univ : Finset (Fin K)).sum (fun j => z j * u j x)) ≤
    (1 + ((K : ℝ) - 1) * ε_off) *
      (Finset.univ : Finset (Fin K)).sum (fun j => ‖z j‖ ^ 2) ∧
  ((K : ℝ)⁻¹) * (Finset.univ : Finset (Fin K)).sum (fun j => ‖ip v (u j)‖ ^ 2) ≤
    (((K : ℝ)⁻¹) + ε_off) * normSq v) ∧
(∃ (η₀ δ' δ'' C₂ : ℝ), 0 < η₀ ∧ 0 < δ' ∧ 0 < δ'' ∧ 0 < C₂ ∧
  ∀ (n k : ℕ), k < n →
    let l : ℕ := n - k
    ∀ (Mn Mk : Finset (Polynomial (ZMod 3))),
      (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
      (∀ r : Polynomial (ZMod 3), r ∈ Mk ↔ Polynomial.Monic r ∧ r.natDegree = k) →
    ∀ (lam : Polynomial (ZMod 3) → ℤ),
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → lam f = 0) ∧
        (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
    ∀ (gcdDeg : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℕ),
      (∀ r ∈ Mk, ∀ s ∈ Mk,
        ∃ g : Polynomial (ZMod 3), Polynomial.Monic g ∧ g ∣ r ∧ g ∣ s ∧
          (∀ d : Polynomial (ZMod 3), d ∣ r → d ∣ s → d ∣ g) ∧
          gcdDeg r s = g.natDegree) →
    ∀ (σ : ZMod 3) (h : Polynomial (ZMod 3)),
      (σ = 1 ∨ σ = -1) → h ≠ 0 →
      (∀ f ∈ Mn, Polynomial.C σ * f + h ∈ Mn) →
    ∀ (ψ : Polynomial (ZMod 3) → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
      let cell : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ :=
        fun r s =>
          (Mn.filter (fun f =>
            Polynomial.modByMonic f r = 0 ∧
            Polynomial.modByMonic (Polynomial.C σ * f + h) s = 0)).sum
            (fun f =>
              ψ (f - Polynomial.X ^ n) *
                (lam (Polynomial.divByMonic f r) : ℂ) *
                (lam (Polynomial.divByMonic (Polynomial.C σ * f + h) s) : ℂ))
      ∀ (A_ret : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ),
        (∀ r ∈ Mk, ∀ s ∈ Mk,
          (((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → A_ret r s = cell r s) ∧
          (¬ ((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → A_ret r s = 0)) →
        (∀ r ∈ Mk, ∀ s ∈ Mk,
          let i_deg : ℝ := (k : ℝ) - (gcdDeg r s : ℝ)
          i_deg ≤ η₀ * (l : ℝ) →
          ((∃ g : Polynomial (ZMod 3), g ∣ r ∧ g ∣ s ∧ ¬ (g ∣ h)) → cell r s = 0) ∧
          ‖cell r s‖ ≤ C₂ * (3 : ℝ) ^ (((l : ℝ) - i_deg) * (1 - δ'))) ∧
        (∀ v : Polynomial (ZMod 3) → ℂ,
          Mk.sum (fun r => ‖Mk.sum (fun s => A_ret r s * v s)‖ ^ 2) ≤
            (C₂ * (3 : ℝ) ^ ((1 - δ'') * (l : ℝ))) ^ 2 *
              Mk.sum (fun s => ‖v s‖ ^ 2))) := by
  refine ⟨⟨F3ChowlaRetainedMatrix.schur_test, F3ChowlaRetainedMatrix.exponent_budget⟩,
    F3ChowlaRetainedMatrix.gram_bessel, ?_⟩
  rcases Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.2.2 with
    ⟨ε₀, δ₀, C₀, hε₀, hδ₀, hC₀, hMu⟩
  rcases F3ChowlaRetainedMatrix.lam_lam_small_slope_bound ε₀ δ₀ C₀ hε₀ hδ₀ hC₀ hMu with
    ⟨ε₁, δ₁, C₁, hε₁, hδ₁, hδ₁_lt1, hC₁, hLam⟩
  exact F3ChowlaRetainedMatrix.retained_matrix_from_liouville ε₁ δ₁ C₁ hε₁ hδ₁ hδ₁_lt1 hC₁ hLam
