import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.FSFinish

theorem Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex : (by
  classical
  exact ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ →
    let S₀ := fun v : Fin (k+1) → ℝ =>
      (∀ i, δ ≤ v i) ∧ (∑ i, v i) = 1 ∧ ∀ j, (∑ i, A j i * v i) ≤ c j
    (∀ (v : Fin (k+1) → ℝ) (σ : Equiv.Perm (Fin (k+1))),
      S₀ v ↔ S₀ (fun i => v (σ i))) →
    let lift := fun (w : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then w ⟨i.val,h⟩ else 1-∑ j : Fin k, w j
    let G : Set (Fin k → ℝ) := {w | S₀ (lift w)}
    let μ := (∫ w in G, (∏ i : Fin (k+1), lift w i)⁻¹) / (Nat.factorial (k+1) : ℝ)
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      let N := 2*x
      let L := Real.log (x : ℝ)
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0
      let I := (Finset.Ioc (x/2) x).filter (fun n =>
        Squarefree n ∧ ∃ p : Fin (k+1) → ℕ, Function.Injective p ∧
          (∏ i, p i)=n ∧ (∀ i, (p i).Prime) ∧
          S₀ (fun i => Real.log (p i : ℝ) / Real.log (n : ℝ)))
      let Z := (x : ℝ)/(2*L)
      |(I.card : ℝ)/Z-μ| ≤ ε ∧ |(∑ n ∈ I, b n)/Z-μ| ≤ ε ∧
        (∑ n ∈ I, a n)/Z ≤ 4*μ+ε) := by
  exact PrimeSimplex.complete
