import Conjectures.Goldbach.B22SeparatedInteriorOffsetsRecovery.Part7

open Finset MeasureTheory

namespace Conjectures.Goldbach

set_option maxRecDepth 2048 in
theorem B22SeparatedInteriorOffsetsRecovery : ((by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let interior := fun n : ℕ =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y))
          (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
      n ∈ exceptional (2 ^ k) → ‖interior n‖ ≤ e * (n : ℝ)) → (by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ))) := by
  change B22SeparatedInteriorOffsetsRecoveryProof.B22InteriorOffsetsExceptional → B22SeparatedInteriorOffsetsRecoveryProof.B22Separated
  exact B22SeparatedInteriorOffsetsRecoveryProof.b22Separated_iff_interiorOffsets_exceptional.mpr

end Conjectures.Goldbach
