import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFinal

/-!
A two-stage dispersion argument for the ordered short bilinear window.
We first subtract the progression at the smaller modulus and retain the
difference variable during a second application of Cauchy–Schwarz.
The two possibilities for the common divisor give a spectral sum and a
complete sum, respectively. The smaller modulus term uses the public GRH
prime-interval estimate after separating the prime variables.
-/

theorem Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli : (by
  classical
  exact ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X : ℕ, 2 ≤ X ∧
    ∀ (x D Q U y i j : ℕ), X ≤ x → 0 < D → 0 < Q → 0 < U →
    x ≤ y → 2*y ≤ 3*x → (i = 2 ∨ i = 3) →
    1 ≤ j → i+j ≤ 7 →
    let L := Real.log (x : ℝ)
    let t := fun p : ℕ => Real.log (p : ℝ) / L
    14868/100000 ≤ t D → t D ≤ 151/1000 →
    500001/1000000 ≤ t (D*Q) → t (D*Q) ≤ 547/1000 →
    1/2-t D/2-2/100000 ≤ t U → t U ≤ 435/1000 →
    ∀ (A B E F : ℕ) (lo hi : Fin i → ℕ) (l h : Fin j → ℕ)
      (wt : ℕ → ℝ), (∀ e, |wt e| ≤ 1) →
    let P := fun a b : ℕ => (Finset.Ico a b).filter Nat.Prime
    let coeff := fun (k : ℕ) (a b : Fin k → ℕ) (z : ℕ) =>
      (((Fintype.piFinset (fun c : Fin k =>
        (P (a c) (b c)).filter (fun p => 676/10000 ≤ t p))).filter
        (fun u => (∏ c,u c) = z)).card : ℝ)
    |∑ s ∈ P D (2*D), ∑ b ∈ P A B, ∑ c ∈ P E F,
      ∑ e ∈ Finset.Icc 1 (2*x),
      if s < b ∧ b < c ∧ t e ≤ 27/1000 ∧ Q ≤ b*c*e ∧ b*c*e < 2*Q ∧
        Nat.Coprime (s*b*c*e) (2*x) then
        wt e * ∑ n ∈ Finset.Ico U (2*U), ∑ m ∈ Finset.Icc 1 (2*x),
          if x ≤ m*n ∧ m*n < y then
            coeff i lo hi n * coeff j l h m *
              ((if Nat.ModEq (s*b*c*e) (m*n) (2*x) then 1 else 0) -
               (if Nat.Coprime (m*n) (s*b*c*e) then
                 1/(Nat.totient (s*b*c*e) : ℝ) else 0)) else 0
      else 0| ≤ K*(x : ℝ)/L^C) := by
  classical
  intro C _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    ((Tri.final_at.and (Tri.absorb C)).and (Filter.eventually_ge_atTop 2))
  refine ⟨1, one_pos, X, (hX X le_rfl).2, ?_⟩
  intro x D Q U y i j hXx hd hq hu hy hy' _ _ hij _ _ h₁ h₂ h₃ h₄ h₅ h₆ A B E F lo hi l h wt hw
  obtain ⟨⟨hfinal,hlog⟩,hx⟩ := hX x hXx
  have hs := Tri.scale_of_log hx hd hq hu h₁ h₂ h₃ h₄ h₅ h₆
  have hh := (hfinal hs ⟨hy,hy'⟩ hij A B E F lo hi l h wt hw).trans hlog
  dsimp only
  rw [one_mul, ← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero,
    apply_ite (Complex.ofReal)]
  exact hh
