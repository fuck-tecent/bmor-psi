import Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery.Finish

theorem Conjectures.Goldbach.B22PrimeNonzeroInteriorRecovery : (by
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
    let A := fun n : ℕ => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let Atom := Σ _ : ℕ, Σ _ : ℕ, ℕ
    let weight := fun (f : ℕ → ℕ → ℝ) (a : Atom) => ((-μ a.2.2 * f a.2.1 (a.1 / a.2.1) : ℝ) : ℂ)
    let selected := fun (n : ℕ) (r t : Atom) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let AF := ArithmeticFunction
    let M := (ArithmeticFunction.moebius : AF ℝ)
    let mangoldt : AF ℝ := ArithmeticFunction.vonMangoldt
    let zeta : AF ℝ := (ArithmeticFunction.zeta : AF ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show AF ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let choose := fun {α : Type} (P : Prop) (x y : α) => @ite α P (Classical.propDecidable P) x y
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n, ∑ t ∈ A n,
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (weight u r *
            weight v t * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show AF ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      choose (goodPhysical n (a * k)) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      choose (¬s ∣ a * k) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Atom) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          choose (near n r s) 0
            (weight (offMark n r s) a *
              weight (offMark n s r) b)) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n).filter (fun a => a.1 = x),
        ∑ b ∈ (A n).filter (fun b => b.1 = y), pairWeight n a b
    let floorLow := fun n : ℕ => ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
    let floorEdge := fun n : ℕ => ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
    let lowPhysical := fun n x y : ℕ =>
      let level := (floorLow n)
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := floorEdge n
      m ≤ level ∨ 2 * n - level ≤ m
    let exceptional := fun X : ℕ =>
      (@Finset.filter ℕ Even Nat.instDecidablePredEven (Finset.Icc X (2 * X))).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬close n (B₁ n) (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n (floorLow n) (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        choose (P x y) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let goodRest := fun n a j : ℕ =>
      choose (goodPhysical n (a * j)) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n, ∑ b ∈ A n,
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
          (weight (goodRest n) a *
            weight (goodRest n) b * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let small := fun P : ℝ → ℕ → Prop =>
      ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k → n ∈ exceptional (2 ^ k) → P e n
    let exactTask : Prop :=
      small fun e n =>
        ‖choose (twicePrime n)
            (totalValue n (fun x y => logInteriorCut n x y ∧ x + y = n)) 0‖ ≤ e * (n : ℝ)
    let nonzeroTask := small fun e n => ‖choose (twicePrime n) (independent n) 0‖ ≤ e * (n : ℝ)
    let otherTask : Prop :=
      small fun e n =>
        ‖choose (twicePrime n) 0
            (totalValue n (logInteriorCut n))‖ ≤ e * (n : ℝ)
    let parentTask : Prop :=
      small fun e n =>
        ‖totalValue n (interiorCut n)‖ ≤ e * (n : ℝ)
    exactTask → nonzeroTask → otherTask → parentTask) := by
  exact GBNZ.recovery
