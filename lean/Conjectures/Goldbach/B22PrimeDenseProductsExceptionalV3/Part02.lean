import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part01

namespace B22V3Proof

/- Source unit FrozenQuantGoal.lean -/
section UnitFrozenQuantGoal
/- Extra target. Only the quantifiers, S = ∅, and the rate at the end
differ from the input. See code/quant_goal.py. Only Mathlib is imported. -/
noncomputable section
def FrozenQuantGoal (k : ℕ) (C : ℝ) : Prop := by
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
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋
    let ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
    let goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩
    let convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)
    let commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d
    let interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))
    let totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
    ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p →
      let n := 2 * p
      letI : Fact p.Prime := ⟨hp⟩
      let target := 2 * p
      let modulus := ratioModulus target
      letI : NeZero modulus := ⟨Nat.succ_ne_zero _⟩
      let leftPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (k * (Label target a : ZMod modulus))
      let rightPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (-(k * (Label target a : ZMod modulus)))
      let carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))
      let inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        let m := i * p + u.val
        if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
          carryPhase l u * ∑ a ∈ (A target (B₁ target) (B₂ target)).filter (fun a => a.1 = 1 * m),
            ((-μ a.2.2 * goodRest target a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
        else 0
      let input := inputAt (fun m => ⌊(target : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)
      let transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
        (∑ u : ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)
      let sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
        let h : ℤ := (u.val : ℤ) + shift
        if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
      let sheet := fun t : ℕ =>
        sheetAt (fun z => totalGate target (t * p + z)) (((t * p : ℕ) : ℤ) - (target : ℤ))
      let kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, sheet t u * ν u
      let row := fun (d i j : ℕ) (k : ZMod modulus) (l : ZMod (2 * p + 1))
          (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
        ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
          jacobiSum χ (ν * χ⁻¹)
      let block := fun (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
          (G : ℕ → ℕ → ℕ → ℕ → ZMod modulus → ZMod (2 * p + 1) → ℂ) =>
        ∑ k : ZMod modulus, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
          ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
            ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l
      ∃ (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
        (S : Finset (DirichletCharacter ℂ p)),
        (∑ k : ZMod modulus, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ target : ℝ) ∧
        (∀ c ∈ Finset.range 2, (∑ l : ZMod (2 * p + 1), ‖γ c l‖) ≤ 3 + Real.log (2 * p + 1 : ℕ)) ∧
        (∀ a ∈ A target (B₁ target) (B₂ target), ∀ b ∈ A target (B₁ target) (B₂ target),
          (@ite ℂ (¬selected target a b) (@instDecidableNot _ (Classical.propDecidable (selected target a b))) 1 0) =
            ∑ k : ZMod modulus, β k * leftPhase k a.2.1 * rightPhase k b.2.1) ∧
        (∀ c ∈ Finset.range 2, ∀ u v : ZMod p, (if (u.val + v.val) / p = c then (1 : ℂ) else 0) =
          ∑ l : ZMod (2 * p + 1), γ c l * carryPhase l u * carryPhase l v) ∧
        (independent target = block β γ fun d i j c k l =>
          ∑ ν : DirichletCharacter ℂ p, row d i j k l ν Finset.univ * kernelCoeff (i + j + c) ν) ∧
        1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
        S = ∅ ∧
        ‖block β γ (fun d i j c k l =>
          ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) *
            kernelCoeff (i + j + c) ν)‖ ≤ (n : ℝ) * (C / (1 + Real.log n)^k)
end
end UnitFrozenQuantGoal

/- Source unit FrozenEmpty.lean -/
section UnitFrozenEmpty
/- The Empty type inserts the single conjunct S = ∅ into the v2 type.
   The FiniteAll type asks for the finite part including S = ∅ for every prime. -/
noncomputable section
def FrozenEmpty : Prop := by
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
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋
    let ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
    let goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩
    let convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)
    let commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d
    let interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))
    let totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
    ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
      n ∈ exceptional (2 ^ k) →
      ∀ p : ℕ, ∀ hp : p.Prime, n = 2 * p →
      letI : Fact p.Prime := ⟨hp⟩
      let target := 2 * p
      let modulus := ratioModulus target
      letI : NeZero modulus := ⟨Nat.succ_ne_zero _⟩
      let leftPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (k * (Label target a : ZMod modulus))
      let rightPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (-(k * (Label target a : ZMod modulus)))
      let carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))
      let inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        let m := i * p + u.val
        if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
          carryPhase l u * ∑ a ∈ (A target (B₁ target) (B₂ target)).filter (fun a => a.1 = 1 * m),
            ((-μ a.2.2 * goodRest target a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
        else 0
      let input := inputAt (fun m => ⌊(target : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)
      let transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
        (∑ u : ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)
      let sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
        let h : ℤ := (u.val : ℤ) + shift
        if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
      let sheet := fun t : ℕ =>
        sheetAt (fun z => totalGate target (t * p + z)) (((t * p : ℕ) : ℤ) - (target : ℤ))
      let kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, sheet t u * ν u
      let row := fun (d i j : ℕ) (k : ZMod modulus) (l : ZMod (2 * p + 1))
          (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
        ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
          jacobiSum χ (ν * χ⁻¹)
      let block := fun (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
          (G : ℕ → ℕ → ℕ → ℕ → ZMod modulus → ZMod (2 * p + 1) → ℂ) =>
        ∑ k : ZMod modulus, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
          ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
            ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l
      ∃ (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
        (S : Finset (DirichletCharacter ℂ p)),
        (∑ k : ZMod modulus, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ target : ℝ) ∧
        (∀ c ∈ Finset.range 2, (∑ l : ZMod (2 * p + 1), ‖γ c l‖) ≤ 3 + Real.log (2 * p + 1 : ℕ)) ∧
        (∀ a ∈ A target (B₁ target) (B₂ target), ∀ b ∈ A target (B₁ target) (B₂ target),
          (@ite ℂ (¬selected target a b) (@instDecidableNot _ (Classical.propDecidable (selected target a b))) 1 0) =
            ∑ k : ZMod modulus, β k * leftPhase k a.2.1 * rightPhase k b.2.1) ∧
        (∀ c ∈ Finset.range 2, ∀ u v : ZMod p, (if (u.val + v.val) / p = c then (1 : ℂ) else 0) =
          ∑ l : ZMod (2 * p + 1), γ c l * carryPhase l u * carryPhase l v) ∧
        (independent target = block β γ fun d i j c k l =>
          ∑ ν : DirichletCharacter ℂ p, row d i j k l ν Finset.univ * kernelCoeff (i + j + c) ν) ∧
        1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
        S = ∅ ∧
        ‖block β γ (fun d i j c k l =>
          ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) *
            kernelCoeff (i + j + c) ν)‖ ≤ e * (n : ℝ)

def FrozenFiniteAll : Prop := by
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
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋
    let ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
    let goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩
    let convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)
    let commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d
    let interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))
    let totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
    ∀ p : ℕ, ∀ hp : p.Prime,
      let n := 2 * p
      letI : Fact p.Prime := ⟨hp⟩
      let target := 2 * p
      let modulus := ratioModulus target
      letI : NeZero modulus := ⟨Nat.succ_ne_zero _⟩
      let leftPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (k * (Label target a : ZMod modulus))
      let rightPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (-(k * (Label target a : ZMod modulus)))
      let carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))
      let inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        let m := i * p + u.val
        if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
          carryPhase l u * ∑ a ∈ (A target (B₁ target) (B₂ target)).filter (fun a => a.1 = 1 * m),
            ((-μ a.2.2 * goodRest target a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
        else 0
      let input := inputAt (fun m => ⌊(target : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)
      let transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
        (∑ u : ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)
      let sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
        let h : ℤ := (u.val : ℤ) + shift
        if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
      let sheet := fun t : ℕ =>
        sheetAt (fun z => totalGate target (t * p + z)) (((t * p : ℕ) : ℤ) - (target : ℤ))
      let kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, sheet t u * ν u
      let row := fun (d i j : ℕ) (k : ZMod modulus) (l : ZMod (2 * p + 1))
          (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
        ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
          jacobiSum χ (ν * χ⁻¹)
      let block := fun (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
          (G : ℕ → ℕ → ℕ → ℕ → ZMod modulus → ZMod (2 * p + 1) → ℂ) =>
        ∑ k : ZMod modulus, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
          ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
            ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l
      ∃ (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
        (S : Finset (DirichletCharacter ℂ p)),
        (∑ k : ZMod modulus, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ target : ℝ) ∧
        (∀ c ∈ Finset.range 2, (∑ l : ZMod (2 * p + 1), ‖γ c l‖) ≤ 3 + Real.log (2 * p + 1 : ℕ)) ∧
        (∀ a ∈ A target (B₁ target) (B₂ target), ∀ b ∈ A target (B₁ target) (B₂ target),
          (@ite ℂ (¬selected target a b) (@instDecidableNot _ (Classical.propDecidable (selected target a b))) 1 0) =
            ∑ k : ZMod modulus, β k * leftPhase k a.2.1 * rightPhase k b.2.1) ∧
        (∀ c ∈ Finset.range 2, ∀ u v : ZMod p, (if (u.val + v.val) / p = c then (1 : ℂ) else 0) =
          ∑ l : ZMod (2 * p + 1), γ c l * carryPhase l u * carryPhase l v) ∧
        (independent target = block β γ fun d i j c k l =>
          ∑ ν : DirichletCharacter ℂ p, row d i j k l ν Finset.univ * kernelCoeff (i + j + c) ν) ∧
        1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
        S = ∅
end
end UnitFrozenEmpty

/- Source unit MobiusHyperbola.lean -/
section UnitMobiusHyperbola
/- A finite route from ordinary Möbius cancellation to the harmonic sum.
   No step here uses a Dirichlet series or an Abel limit. -/
noncomputable section
namespace B22Mob
open Finset Filter
open scoped Classical

def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def part (X : ℕ) : ℝ := ∑ d ∈ Icc 1 X, mu d
def harm (X : ℕ) : ℝ := ∑ d ∈ Icc 1 X, mu d / d

theorem mu_le (j : ℕ) : |mu j| ≤ 1 := by
  rw [mu,← Int.cast_abs,ArithmeticFunction.abs_moebius]
  split <;> norm_num

lemma multiples {R : Type*} [AddCommMonoid R] (n d : ℕ) (hd : 0 < d) (f : ℕ → R) :
    (∑ m ∈ Icc 1 n, if d ∣ m then f m else 0) = ∑ j ∈ Icc 1 (n/d), f (d*j) := by
  rw [← sum_filter]
  refine sum_bij' (fun m _ => m/d) (fun j _ => d*j) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hr,h⟩ := mem_filter.mp hm
    have hp := (mem_Icc.mp hr).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp h) hd,
      Nat.div_le_div_right (mem_Icc.mp hr).2⟩
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd ha,
      (mul_comm d j).trans_le ((Nat.le_div_iff_mul_le hd).mp hb)⟩,dvd_mul_right _ _⟩
  · exact fun m hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
  · exact fun j _ => Nat.mul_div_cancel_left _ hd
  · exact fun m hm => congrArg f (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm

end B22Mob
end
end UnitMobiusHyperbola

/- Source unit MobiusSaving.lean -/
section UnitMobiusSaving
noncomputable section
namespace B22Mob
open Finset Filter

lemma div_round (N d : ℕ) (hd : 0 < d) :
    |(N:ℝ) / d - ((N/d : ℕ) : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
  apply sub_le_iff_le_add'.mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  rw [add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := N) hd).le

lemma sum_one_div_le (X : ℕ) :
    (∑ k ∈ Icc 1 X, (1:ℝ) / k) ≤ 1 + Real.log X := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log X

end B22Mob
end
end UnitMobiusSaving

/- Source unit MobiusRecurrence.lean -/
section UnitMobiusRecurrence
noncomputable section
namespace B22Mob
open Finset Filter

def restricted (X r : ℕ) : ℝ := ∑ d ∈ Icc 1 X, if r ∣ d then mu d / d else 0

lemma restricted_large {X r : ℕ} (h : X < r) : restricted X r = 0 := by
  apply sum_eq_zero
  intro d hd
  exact ite_eq_right (fun H => (not_le_of_gt h)
    ((Nat.le_of_dvd (mem_Icc.mp hd).1 H).trans (mem_Icc.mp hd).2))

lemma restricted_one (X : ℕ) : restricted X 1 = harm X := by simp [restricted,harm]

lemma mu_square {p d : ℕ} (hp : p.Prime) (h : p*p ∣ d) : mu d = 0 := by
  have hs : ¬Squarefree d := fun hh => Nat.squarefree_iff_prime_squarefree.mp hh p hp h
  simp [mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

lemma restricted_square {p s : ℕ} (hp : p.Prime) (h : p ∣ s) (X : ℕ) :
    restricted X (p*s) = 0 := by
  apply sum_eq_zero
  intro d _
  by_cases hd : p*s ∣ d
  · rw [ite_eq_left hd,mu_square hp (dvd_trans (mul_dvd_mul_left p h) hd),zero_div]
  · exact ite_eq_right hd

lemma mu_prime {p j : ℕ} (hp : p.Prime) (h : ¬p ∣ j) : mu (p*j) = -mu j := by
  unfold mu
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr h),ArithmeticFunction.moebius_apply_prime hp]
  simp

theorem recurse {p s : ℕ} (hp : p.Prime) (hs : ¬p ∣ s) (X : ℕ) :
    restricted X (p*s) = (restricted (X/p) (p*s) - restricted (X/p) s) / p := by
  have insert : restricted X (p*s) =
      ∑ d ∈ Icc 1 X, if p ∣ d then (if p*s ∣ d then mu d / d else 0) else 0 := by
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : p*s ∣ d
    · rw [ite_eq_left (dvd_trans (dvd_mul_right _ _) hd)]
    · simp [hd]
  rw [insert,multiples X p hp.pos,restricted,restricted,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.mul_dvd_mul_iff_left hp.pos]
  by_cases hj : p ∣ j
  · have he : p*s ∣ j ↔ s ∣ j := ⟨dvd_of_mul_left_dvd,
      fun h => (hp.coprime_iff_not_dvd.mpr hs).mul_dvd_of_dvd_of_dvd hj h⟩
    simp [mu_square hp (mul_dvd_mul_left p hj),he]
  · have hn : ¬p*s ∣ j := fun h => hj (dvd_trans (dvd_mul_right _ _) h)
    rw [ite_eq_right hn,mu_prime hp hj,Nat.cast_mul]
    split <;> ring

end B22Mob
end
end UnitMobiusRecurrence

/- Source unit ShortRational.lean -/
section UnitShortRational
/- Rational frequencies, including the principal one, with explicit endpoint error. -/
noncomputable section
namespace B22Mob
open Finset Filter
open scoped Classical

def short (U a : ℕ) : ℝ := -(∑ d ∈ Icc 1 U, if d ∣ a then mu d else 0)
def first (U N : ℕ) (z : ℂ) : ℂ := ∑ a ∈ Icc 1 N, (short U a : ℂ) * z^a

lemma short_divisors (U a : ℕ) (ha : 1 ≤ a) :
    short U a = -(∑ d ∈ a.divisors.filter (fun d => d ≤ U), mu d) := by
  have e : (Icc 1 U).filter (fun d => d ∣ a) = a.divisors.filter (fun d => d ≤ U) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h.1),h.2⟩,h.1.1⟩⟩
  rw [short,← sum_filter,e]

lemma geom_short {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : z^q = 1) (hz' : z ≠ 1) (N : ℕ) :
    ‖∑ j ∈ Icc 1 N, z^j‖ ≤ q := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hz (show q ≠ 0 by omega)
  have hh : z^(N % q) = z^N := by
    calc
      _ = z^(N % q + q * (N/q)) := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have h : (∑ j ∈ range N, z^j) = ∑ j ∈ range (N % q), z^j := by
    rw [geom_sum_eq hz',geom_sum_eq hz',hh]
  rw [show Icc 1 N = Ico 1 (N+1) by ext j; simp, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel,pow_add,pow_one,← mul_sum,h,norm_mul,hn,one_mul]
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,hn,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt N hq).le

lemma one_divisor {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : z^q = 1) (N d : ℕ) (hd : 1 ≤ d) :
    ‖-(∑ a ∈ Icc 1 N, if d ∣ a then (mu d : ℂ) * z^a else 0) +
      (N:ℂ) * (↑(if orderOf z ∣ d then mu d / d else 0 : ℝ) : ℂ)‖ ≤ q := by
  rw [multiples N d hd (fun a => (mu d:ℂ)*z^a)]
  simp only [pow_mul,← mul_sum]
  have hm : ‖(mu d : ℂ)‖ ≤ 1 := by simpa using mu_le d
  by_cases h : orderOf z ∣ d
  · simp only [ite_eq_left h,orderOf_dvd_iff_pow_eq_one.mp h,one_pow,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    have e : -((mu d : ℂ) * ((N/d : ℕ):ℂ)) + (N:ℂ) * ↑(mu d/d) =
        (mu d:ℂ) * (↑((N:ℝ)/d - ((N/d : ℕ):ℝ)) : ℂ) := by push_cast; ring
    simp only [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h' := mul_le_mul (mu_le d) (div_round N d hd) (abs_nonneg _) zero_le_one
    apply h'.trans
    simpa using (show (1:ℝ) ≤ q by exact_mod_cast hq)
  · have hk : (z^d)^q = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
    simp only [ite_eq_right h,Complex.ofReal_zero,mul_zero,add_zero,norm_neg,norm_mul]
    simpa only [one_mul] using mul_le_mul hm
      (geom_short hq hk (mt orderOf_dvd_iff_pow_eq_one.mpr h) (N/d)) (norm_nonneg _) zero_le_one

theorem first_error {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : z^q = 1) (U N : ℕ) :
    ‖first U N z + (N:ℂ) * (restricted U (orderOf z) : ℂ)‖ ≤ (U:ℝ)*q := by
  have e : first U N z =
      ∑ d ∈ Icc 1 U, -(∑ a ∈ Icc 1 N, if d ∣ a then (mu d : ℂ) * z^a else 0) := by
    simp only [first,short,Complex.ofReal_neg,Complex.ofReal_sum,apply_ite,
      Complex.ofReal_zero,neg_mul,sum_mul,ite_mul,zero_mul,← sum_neg_distrib]
    rw [sum_comm]
  rw [e,restricted,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun d hd => one_divisor hq hz N d (mem_Icc.mp hd).1)).trans
  simp [Nat.card_Icc]

end B22Mob
end
end UnitShortRational

/- Source unit ShortAbel.lean -/
section UnitShortAbel
noncomputable section
namespace B22Mob
open Finset Filter
open scoped Classical

lemma first_bound {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : z^q = 1) (U N : ℕ) :
    ‖first U N z‖ ≤ N * |restricted U (orderOf z)| + U * (q:ℝ) := by
  have h := norm_sub_le (first U N z + (N:ℂ) * (restricted U (orderOf z) : ℂ))
    ((N:ℂ) * (restricted U (orderOf z) : ℂ))
  rw [add_sub_cancel_right,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h
  exact h.trans ((add_le_add_left (first_error hq hz _ _) _).trans (le_of_eq (add_comm _ _)))

lemma abel_bound {f g : ℕ → ℂ} {l r : ℕ} {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hd : ∀ i, ‖f (i+1) - f i‖ ≤ D)
    (hg : ∀ i, i ≤ r → ‖∑ j ∈ range (i+1), g j‖ ≤ B) :
    ‖∑ i ∈ Ioc l r, f i * g i‖ ≤ (2 + r*D) * B := by
  by_cases h : l < r
  · simp_rw [← smul_eq_mul, sum_Ioc_by_parts f g h, smul_eq_mul]
    have he (i j : ℕ) (hj : j ≤ r) :
        ‖f i * (∑ a ∈ range (j+1), g a)‖ ≤ B := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hf i) (hg _ hj) (norm_nonneg _) zero_le_one
    apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (he _ _ le_rfl) (he _ _ h.le))) (norm_sum_le _ _))
    have hc : (↑(Ioc l (r-1)).card : ℝ) ≤ r := by
      rw [Nat.card_Ioc]
      exact_mod_cast (by omega : r-1-l ≤ r)
    apply le_trans (add_le_add (le_refl _) (sum_le_card_nsmul _ _ (D*B) ?_))
    · rw [nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hD hB)]
    · intro i hi
      rw [norm_mul]
      exact mul_le_mul (hd _) (hg _ ((mem_Ioc.mp hi).2.trans (Nat.sub_le _ _))) (norm_nonneg _) hD
  · rw [Ioc_eq_empty_of_le (le_of_not_gt h),sum_empty,norm_zero]
    positivity

theorem short_abel {z v : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : z^q = 1) (hv : ‖v‖ = 1)
    (U l r : ℕ) :
    ‖∑ a ∈ Ioc l r, (short U a : ℂ) * (z*v)^a‖ ≤
      (2 + r * ‖v-1‖) * (r * |restricted U (orderOf z)| + U * (q:ℝ)) := by
  let g := fun a : ℕ => if a = 0 then (0:ℂ) else (short U a : ℂ) * z^a
  have hg (i : ℕ) (hi : i ≤ r) :
      ‖∑ j ∈ range (i+1), g j‖ ≤ r * |restricted U (orderOf z)| + U * (q:ℝ) := by
    have he : (∑ j ∈ range (i+1), g j) = first U i z := by
      have hs : range (i+1) = insert 0 (Icc 1 i) := by ext x; simp; omega
      rw [hs,sum_insert (by simp),show g 0 = 0 by simp [g],zero_add]
      exact sum_congr rfl fun j hj => ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hj).1)
    rw [he]
    apply (first_bound hq hz U i).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (abs_nonneg _)) _
  have hv' (i : ℕ) : ‖v^i‖ ≤ 1 := by simp [norm_pow,hv]
  have hd (i : ℕ) : ‖v^(i+1) - v^i‖ ≤ ‖v-1‖ := by
    rw [pow_succ,← mul_sub_one,norm_mul,norm_pow,hv,one_pow,one_mul]
  have h := abel_bound (l := l) (f := fun i => v^i) (by positivity) (norm_nonneg (v-1)) hv' hd hg
  apply le_trans (le_of_eq (congrArg norm ?_)) h
  refine sum_congr rfl fun i hi => ?_
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.zero_le l |>.trans_lt (mem_Ioc.mp hi).1)
  simp only [mul_pow,g,hi0,ite_false]
  ring

end B22Mob
end
end UnitShortAbel

/- Source unit FrozenDefs.lean -/
section UnitFrozenDefs
/- Generated from the frozen JSON by code/freeze.py. The final type is copied verbatim. -/
noncomputable section
open scoped Classical
namespace B22V2


def E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

def U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊

def B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

def B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2

def W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

def μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)

def A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n

def I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume

def selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)

def M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

def mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt

def zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

def trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩

def cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊

def D := fun (n a : ℕ) => Nat.sqrt (cap n / a)

def R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k

def G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0

def F := fun n : ℕ => G n (R n) (R n)

def Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊

def goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m

def marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n

def mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0

def goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0

def offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0

def near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius

def pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0

def physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b

def closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n

def lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level

def endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m

def exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)

def twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p

def logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)

def logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊

def close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J

def largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n

def interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)

def widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)

def gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)

def logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)

def totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0

def Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋

def ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1

def goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0

def independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0

def independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))

def divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩

def convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)

def commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d

def interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))

def totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)

variable (p : ℕ) [Fact p.Prime]

def target := 2 * p

def modulus := ratioModulus (target p)

instance : NeZero (modulus p) := ⟨Nat.succ_ne_zero _⟩

def leftPhase := fun (k : ZMod (modulus p)) (a : ℕ) =>
        ZMod.stdAddChar (k * (Label (target p) a : ZMod (modulus p)))

def rightPhase := fun (k : ZMod (modulus p)) (a : ℕ) =>
        ZMod.stdAddChar (-(k * (Label (target p) a : ZMod (modulus p))))

def carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))

def inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        let m := i * p + u.val
        if u ≠ 0 ∧ m ∈ Finset.Icc 1 (target p) ∧ d ∣ m ∧ P m then
          (carryPhase p) l u * ∑ a ∈ (A (target p) (B₁ (target p)) (B₂ (target p))).filter (fun a => a.1 = 1 * m),
            ((-μ a.2.2 * goodRest (target p) a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
        else 0

def input := (inputAt p) (fun m => ⌊((target p) : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)

def transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
        (∑ u : ZMod p, (input p) d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)

def sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
        let h : ℤ := (u.val : ℤ) + shift
        if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I (target p) h else 0

def sheet := fun t : ℕ =>
        (sheetAt p) (fun z => totalGate (target p) (t * p + z)) (((t * p : ℕ) : ℤ) - ((target p) : ℤ))

def kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, (sheet p) t u * ν u

def row := fun (d i j : ℕ) (k : ZMod (modulus p)) (l : ZMod (2 * p + 1))
          (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
        ∑ χ ∈ T, (transform p) d i ((leftPhase p) k) l χ * (transform p) d j ((rightPhase p) k) l (ν * χ⁻¹) *
          jacobiSum χ (ν * χ⁻¹)

def block := fun (β : ZMod (modulus p) → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
          (G : ℕ → ℕ → ℕ → ℕ → ZMod (modulus p) → ZMod (2 * p + 1) → ℂ) =>
        ∑ k : ZMod (modulus p), β k * ∑ d ∈ Finset.Icc 1 (target p), commonCoeff (Y (target p) ^ 2) d *
          ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
            ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l

def fullBlock (β : ZMod (modulus p) → ℂ) (γ : ℕ → ZMod (2*p+1) → ℂ) :=
  block p β γ fun d i j c k l =>
    ∑ ν : DirichletCharacter ℂ p, row p d i j k l ν Finset.univ * kernelCoeff p (i+j+c) ν

def denseBlock (β : ZMod (modulus p) → ℂ) (γ : ℕ → ZMod (2*p+1) → ℂ) :=
  block p β γ fun d i j c k l =>
    ∑ ν ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)),
      row p d i j k l ν ((Finset.univ.erase 1).erase ν) * kernelCoeff p (i+j+c) ν

end B22V2
end
end UnitFrozenDefs

/- Source unit FrozenGates.lean -/
section UnitFrozenGates
/- Explicit instantiation of the Fourier witnesses and integer gates. -/
noncomputable section
namespace B22V2
open Finset
open scoped Classical

abbrev Atom := Σ _ : ℕ, Σ _ : ℕ, ℕ
def pool (n : ℕ) := A n (B₁ n) (B₂ n)
def wt (n : ℕ) (a : Atom) : ℂ := ((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ)
def ratio (n : ℕ) (a b : Atom) : ℂ :=
  @ite ℂ (¬selected n a b) (@instDecidableNot _ (Classical.propDecidable _)) 1 0
def low (n : ℕ) := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
def gcdLevel (n : ℕ) := ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊

lemma pool_facts {n : ℕ} {a : Atom} (ha : a ∈ pool n) :
    a.1 ∈ Icc 1 n ∧ a.2.1 ∈ Icc 1 (B₂ n) ∧ a.2.1 ∣ a.1 := by
  obtain ⟨hm,ha'⟩ := mem_sigma.mp ha
  have hu := mem_filter.mp (mem_sigma.mp ha').1
  have hne := Nat.ne_zero_of_mem_divisors hu.1
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne,Nat.le_of_lt_succ (mem_range.mp hm)⟩,
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu.1,hu.2.2.1⟩, Nat.dvd_of_mem_divisors hu.1⟩

variable {p : ℕ}
abbrev Beta (p : ℕ) := ZMod (modulus p) → ℂ
abbrev Gamma (p : ℕ) := ℕ → ZMod (2*p+1) → ℂ

def ratioOK (p : ℕ) (β : Beta p) : Prop :=
  ∀ a ∈ pool (target p), ∀ b ∈ pool (target p),
    ratio (target p) a b = ∑ k, β k * leftPhase p k a.2.1 * rightPhase p k b.2.1

def carryOK (p : ℕ) [Fact p.Prime] (γ : Gamma p) : Prop :=
  ∀ c ∈ range 2, ∀ u v : ZMod p, (if (u.val + v.val) / p = c then (1 : ℂ) else 0) =
    ∑ l, γ c l * carryPhase p l u * carryPhase p l v

theorem gates (p : ℕ) [hp' : Fact p.Prime] :
    ∃ (β : Beta p) (γ : Gamma p),
    (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ (target p) : ℝ) ∧
    (∀ c ∈ range 2, (∑ l, ‖γ c l‖) ≤ 3 + Real.log (2*p+1 : ℕ)) ∧
    ratioOK p β ∧ carryOK p γ := by
  have hn : (1 : ℝ) ≤ (target p : ℝ) := by
    have h := hp'.out.pos
    exact_mod_cast (show 1 ≤ target p by unfold target; omega)
  have hq : 0 < B₂ (target p) := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/3)
  have hT : 1 ≤ Real.exp ((1 + Real.log (target p)) ^ (3/50 : ℝ)) := by
    have hl := Real.log_nonneg hn
    exact Real.one_le_exp_iff.mpr (Real.rpow_nonneg (by linarith) _)
  obtain ⟨β,hβ,r⟩ := B22Finite.ratio_witness _ hq _ hT
  obtain ⟨γ,hγ,s⟩ := B22Finite.carry_witness p
  refine ⟨β,γ,hβ,hγ,?_,s⟩
  intro a ha b hb
  have h := r _ (pool_facts ha).2.1 _ (pool_facts hb).2.1
  simpa only [ratio,selected,Nat.cast_max,Nat.cast_min] using! h

lemma floor_power_lt (P : 8 ≤ p) (a : ℝ) (ha : a ≤ 1/2) :
    ⌊(target p : ℝ) ^ a⌋₊ < p := by
  have h : (8 : ℝ) ≤ p := by exact_mod_cast P
  have h₁ : (target p : ℝ) = 2 * p := by simp [target]
  have h₂ : (1 : ℝ) ≤ (target p : ℝ) := by linarith
  apply (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h₂ ha)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_lt (by positivity) (by positivity)]
  nlinarith

lemma gcdLevel_bounds (P : 8 ≤ p) : 2 ≤ gcdLevel (target p) ∧ gcdLevel (target p) < p := by
  refine ⟨?_,floor_power_lt P _ (by norm_num)⟩
  have h₁ : (16 : ℝ) ≤ target p := by exact_mod_cast (show 16 ≤ target p by unfold target; omega)
  apply Nat.le_floor
  calc
    (↑(2 : ℕ) : ℝ) = (16 : ℝ) ^ (1/4 : ℝ) := by
      rw [show (16:ℝ) = 2 ^ (4:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    _ ≤ (target p : ℝ) ^ (1/4 : ℝ) := Real.rpow_le_rpow (by norm_num) h₁ (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

lemma wt_zero (P : 8 ≤ p) {a : Atom} (ha : a ∈ pool (target p)) (hz : p ∣ a.1) :
    wt (target p) a = 0 := by
  have hv : p ∣ a.1.gcd (target p) := Nat.dvd_gcd hz (dvd_mul_left _ _)
  have hg : 0 < a.1.gcd (target p) :=
    Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (pool_facts ha).1).1
  have hY : Y (target p) < p := floor_power_lt P _ (by norm_num)
  have hbad : ¬goodPhysical (target p) a.1 := fun h =>
    (not_le_of_gt hY) ((Nat.le_of_dvd hg hv).trans h.1)
  simp [wt,goodRest,Nat.mul_div_cancel' (pool_facts ha).2.2,hbad]

end B22V2
end
end UnitFrozenGates

/- Source unit ShortFrozen.lean -/
section UnitShortFrozen
/- Specialization to the floor and the sign of the exponential in the frozen input. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

def logs (n : ℕ) : ℝ := 1 + Real.log n

lemma logs_ge (n : ℕ) : 1 ≤ logs n := by
  exact le_add_of_nonneg_right (Real.log_natCast_nonneg n)

lemma U_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ U n := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma E_norm (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma E_add (s t : ℝ) : E (s+t) = E s * E t := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma E_pow (s : ℝ) (a : ℕ) : E s ^ a = E (a*s) := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma E_nat (a : ℕ) : E a = 1 := by
  have he : E 1 = 1 := by simp [E]
  simpa [he] using (E_pow 1 a).symm

lemma E_small (t : ℝ) : ‖E t - 1‖ ≤ 4*Real.pi*|t| := by
  let x : ℂ := ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have he : ‖x‖ = 2 * Real.pi * |t| := by
    simp [x,abs_of_pos Real.pi_pos]
  by_cases h : ‖x‖ ≤ 1
  · apply (Complex.norm_exp_sub_one_le h).trans
    rw [he]; exact le_of_eq (by ring)
  · apply (norm_sub_le _ _).trans
    rw [E_norm,norm_one]
    linarith

end B22V2
end
end UnitShortFrozen

/- Source unit ShortSlices.lean -/
section UnitShortSlices
/- Restoring the strict ratio condition before estimating the left input.
The interval predicate P can be the whole line or a half-open sheet strip. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

def IntervalOn (P : ℕ → Prop) : Prop :=
  ∀ ⦃a b c : ℕ⦄, a ≤ b → b ≤ c → P a → P c → P b

lemma interval_all : IntervalOn (fun _ => True) := fun _ _ _ _ _ _ _ => trivial

lemma interval_strip (t p y : ℕ) :
    IntervalOn (fun x => t*p ≤ x + y ∧ x + y < (t+1)*p) := by
  intro x b z h h' hx hz
  omega

lemma interval_eq {s : Finset ℕ} (h : s.Nonempty)
    (hpos : ∀ a ∈ s, 0 < a) (hconv : IntervalOn (· ∈ s)) :
    s = Ioc (s.min' h - 1) (s.max' h) := by
  have hm := s.min'_mem h
  have hx := hpos _ hm
  ext b
  rw [mem_Ioc]
  constructor
  · intro hb
    have h₁ := s.min'_le _ hb
    exact ⟨by omega,s.le_max' _ hb⟩
  · intro hb
    exact hconv (show s.min' h ≤ b by omega) hb.2 hm (s.max'_mem h)

def cutRatio (n : ℕ) := Real.exp ((logs n) ^ (3/50:ℝ))
def apart (n a b : ℕ) : Prop :=
  cutRatio n * (a:ℝ) < b ∨ cutRatio n * (b:ℝ) < a

lemma cutRatio_ge (n : ℕ) : 1 ≤ cutRatio n :=
  Real.one_le_exp_iff.mpr (Real.rpow_nonneg (by linarith [logs_ge n]) _)

lemma apart_exclusive (n a b : ℕ) (h : cutRatio n * (a:ℝ) < b) :
    ¬cutRatio n * (b:ℝ) < a := by
  have ha := le_mul_of_one_le_left (Nat.cast_nonneg a) (cutRatio_ge n)
  have hb := le_mul_of_one_le_left (Nat.cast_nonneg b) (cutRatio_ge n)
  linarith

lemma ratio_apart (n : ℕ) (a b : Atom) :
    ratio n a b = if apart n a.2.1 b.2.1 then 1 else 0 := by
  have ht := cutRatio_ge n
  have h : ¬ selected n a b ↔ apart n a.2.1 b.2.1 := by
    unfold selected
    rw [← Nat.cast_max, ← Nat.cast_min]
    change ¬ ((max a.2.1 b.2.1 : ℕ) : ℝ) ≤
        cutRatio n * ((min a.2.1 b.2.1 : ℕ) : ℝ) ↔ _
    rw [not_le,apart]
    rcases le_total a.2.1 b.2.1 with hab|hba
    · rw [max_eq_right hab,min_eq_left hab]
      have hb := le_mul_of_one_le_left (Nat.cast_nonneg b.2.1) ht
      have hf : ¬ cutRatio n * (b.2.1:ℝ) < a.2.1 :=
        not_lt.mpr (le_trans (by exact_mod_cast hab) hb)
      simp [hf]
    · rw [max_eq_left hba,min_eq_right hba]
      have ha := le_mul_of_one_le_left (Nat.cast_nonneg a.2.1) ht
      have hf : ¬ cutRatio n * (a.2.1:ℝ) < b.2.1 :=
        not_lt.mpr (le_trans (by exact_mod_cast hba) ha)
      simp [hf]
  unfold ratio
  exact if_congr h rfl rfl

def aRange (n m : ℕ) := Ioc (B₁ n) (min (B₂ n) (n/m))
def mRange (n : ℕ) := Ioc (U n) (n / B₁ n)
def shortTone (n m q c : ℕ) (τ : ℝ) (a : ℕ) :=
  (short (U n) a : ℂ) * E ((a:ℝ)*m*((c:ℝ)/q + τ/n))

end B22V2
end
end UnitShortSlices

/- Source unit FrozenRest.lean -/
section UnitFrozenRest
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

def divCount (x : ℕ) : ℝ := x.divisors.card

lemma divCount_nonneg (x : ℕ) : 0 ≤ divCount x := Nat.cast_nonneg _

lemma residual (f : ArithmeticFunction ℝ) (D x : ℕ) :
    (f - trunc f D) x = if D < x then f x else 0 := by
  change f x - (if x ≤ D then f x else 0) = _
  by_cases h : x ≤ D <;> simp [h]

theorem rest_expand (n a m : ℕ) :
    R n a m =
      ∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors,
        if D n a < j ∧ D n a < v then mu j * mangoldt v else 0 := by
  let F := M - trunc M (D n a)
  let G := mangoldt - trunc mangoldt (D n a)
  change ((F * G) * zeta) m = _
  rw [mul_assoc,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i k => F i * (G * zeta) k)]
  refine sum_congr rfl fun j _ => ?_
  unfold zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [F,G]
  rw [residual,residual]
  have hm : M j = mu j := rfl
  rw [hm]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,and_comm]

lemma rest_mass {n m : ℕ} (hm : m ≤ n) :
    (∑ j ∈ m.divisors, ∑ v ∈ (m/j).divisors, |mu j * mangoldt v|) ≤
      divCount m * logs n := by
  have hl : 0 ≤ logs n := zero_le_one.trans (logs_ge _)
  unfold divCount
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  simp_rw [abs_mul,show ∀ v, |mangoldt v| = mangoldt v from fun _ =>
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,← mul_sum]
  unfold mangoldt
  rw [ArithmeticFunction.vonMangoldt_sum]
  by_cases h : m / j = 0
  · simpa [h] using hl
  have hle : ((m/j : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.div_le_self m j).trans hm
  have hp : (0 : ℝ) < ((m/j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  apply (mul_le_of_le_one_left (Real.log_natCast_nonneg (m/j)) (mu_le _)).trans
  exact (Real.log_le_log hp hle).trans (le_add_of_nonneg_left zero_le_one)

lemma rest_abs {n m : ℕ} (a : ℕ) (hm : m ≤ n) :
    |R n a m| ≤ divCount m * logs n := by
  rw [rest_expand]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (rest_mass hm)
  refine sum_le_sum fun j _ => le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun v _ => ?_)
  split <;> simp only [abs_zero,le_refl,abs_nonneg]

def fixedLong (n m b q c : ℕ) (τ : ℝ) (P : ℕ → Prop) : ℂ :=
  ∑ a ∈ aRange n m, if P (a*m) ∧ apart n a b then
      (R n a m : ℂ) * shortTone n m q c τ a else 0


end B22V2
end
end UnitFrozenRest

/- Source unit DivisorAverages.lean -/
section UnitDivisorAverages
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma logs_pos (n : ℕ) : 0 < logs n := lt_of_lt_of_le zero_lt_one (logs_ge _)

lemma logs_mono {a n : ℕ} (h : a ≤ n) : logs a ≤ logs n := by
  by_cases ha : a = 0
  · simpa [ha,logs] using logs_ge n
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast h)) _

lemma div_filter {x n : ℕ} (h : x ∈ Icc 1 n) :
    (Icc 1 n).filter (fun a => a ∣ x) = x.divisors := by
  obtain ⟨hx,hn⟩ := mem_Icc.mp h
  ext a
  rw [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun t => ⟨t.2,by omega⟩, fun t =>
    ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr t),(Nat.le_of_dvd hx t.1).trans hn⟩,t.1⟩⟩

lemma div_swap {α : Type*} [AddCommMonoid α] (n : ℕ) (g : ℕ → ℕ → α) :
    (∑ x ∈ Icc 1 n, ∑ d ∈ x.divisors, g x d) =
    ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 (n/d), g (d*k) d := by
  have he (x : ℕ) (hx : x ∈ Icc 1 n) :
      (∑ d ∈ x.divisors, g x d) = ∑ d ∈ Icc 1 n, if d ∣ x then g x d else 0 := by
    rw [← sum_filter,div_filter hx]
  rw [sum_congr rfl he,sum_comm]
  exact sum_congr rfl fun d hd => multiples n d (mem_Icc.mp hd).1 fun x => g x d

lemma divCount_swap (X : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 X, divCount x * f x) =
    ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d*k) := by
  simpa [divCount] using div_swap X (fun x _ => f x)

theorem divCount_sum (X : ℕ) :
    (∑ m ∈ Icc 1 X, divCount m) ≤ (X:ℝ) * logs X := by
  have h : (∑ m ∈ Icc 1 X, divCount m) = ∑ d ∈ Icc 1 X, ((X/d : ℕ) : ℝ) := by
    simpa [Nat.card_Icc] using divCount_swap X (fun _ => (1:ℝ))
  rw [h]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_one_div_le X) (Nat.cast_nonneg X))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => by rw [← mul_div_assoc,mul_one]; exact Nat.cast_div_le

theorem divCount_harm (X : ℕ) :
    (∑ m ∈ Icc 1 X, divCount m / m) ≤ logs X ^ 2 := by
  have h : (∑ m ∈ Icc 1 X, divCount m / m) =
      ∑ d ∈ Icc 1 X, (1 / (d:ℝ)) * ∑ k ∈ Icc 1 (X/d), (1:ℝ)/k := by
    simp_rw [mul_sum]
    simpa only [Nat.cast_mul,mul_inv_rev,div_eq_mul_inv,mul_comm,mul_one,one_mul] using divCount_swap X (fun x => (1:ℝ)/x)
  rw [h,sq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (sum_one_div_le X) (logs_pos X).le)
  rw [sum_mul]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    ((sum_one_div_le _).trans (logs_mono (Nat.div_le_self X d))) (by positivity)

theorem mRange_div (n : ℕ) :
    (∑ m ∈ mRange n, divCount m) ≤ ((n / B₁ n : ℕ) : ℝ) * logs n := by
  apply le_trans _ ((divCount_sum (n / B₁ n)).trans
    (mul_le_mul_of_nonneg_left (logs_mono (Nat.div_le_self _ _)) (by positivity)))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => divCount_nonneg _)
  exact fun m hm => mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2⟩

theorem mRange_harm (n : ℕ) :
    (∑ m ∈ mRange n, divCount m / m) ≤ logs n ^ 2 := by
  apply le_trans _ (divCount_harm n)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => div_nonneg (divCount_nonneg _) (by positivity))
  exact fun m hm => mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1,
    (mem_Ioc.mp hm).2.trans (Nat.div_le_self _ _)⟩

end B22V2
end
end UnitDivisorAverages

/- Source unit FrozenPool.lean -/
section UnitFrozenPool
/- Exact reindexing of the frozen sigma type, keeping all short divisor labels. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma B₁_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ B₁ n := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

def labelsD (n a : ℕ) := a.divisors.filter (· ≤ U n)
def longFirst (n : ℕ) : Finset Atom :=
   (mRange n).sigma (fun m => (aRange n m).sigma (fun a => labelsD n a))

lemma mem_pool_iff (n x a d : ℕ) :
    (⟨x,a,d⟩ : Atom) ∈ pool n ↔
    x ≤ n ∧ a ∈ x.divisors ∧ B₁ n < a ∧ a ≤ B₂ n ∧ U n < x / a ∧ d ∈ labelsD n a := by
  simp only [pool,A,mem_sigma,mem_range,mem_filter,Nat.lt_succ_iff,labelsD,and_assoc]

lemma mem_long_iff (n m a d : ℕ) :
    (⟨m,a,d⟩ : Atom) ∈ longFirst n ↔
    U n < m ∧ m ≤ n / B₁ n ∧ B₁ n < a ∧ a ≤ B₂ n ∧ a ≤ n/m ∧ d ∈ labelsD n a := by
  simp only [longFirst,mRange,aRange,mem_sigma,mem_Ioc,le_min_iff,and_assoc]

lemma mRange_mem {n m : ℕ} (hm : m ∈ mRange n) : 1 ≤ m ∧ m ≤ n :=
  ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans (Nat.div_le_self n _)⟩

lemma aRange_mem {n m a : ℕ} (ha : a ∈ aRange n m) : 1 ≤ a ∧ a*m ≤ n := by
  have h := mem_Ioc.mp ha
  exact ⟨(Nat.zero_le _).trans_lt h.1,(Nat.mul_le_mul_right m (h.2.trans
    (min_le_right _ _))).trans (Nat.div_mul_le_self n m)⟩

theorem sum_pool {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n) (f : Atom → α) :
    (∑ t ∈ pool n, f t) =
    ∑ m ∈ mRange n, ∑ a ∈ aRange n m, ∑ d ∈ labelsD n a, f ⟨a*m,a,d⟩ := by
  let i := fun t : Atom => (⟨t.1/t.2.1,t.2⟩ : Atom)
  let j := fun t : Atom => (⟨t.2.1*t.1,t.2⟩ : Atom)
  suffices hh : (∑ t ∈ pool n, f t) = ∑ t ∈ longFirst n, f (j t) by
    simpa only [longFirst,sum_sigma,j] using hh
  refine sum_bij' (fun t _ => i t) (fun t _ => j t) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,a,d⟩ ht
    obtain ⟨hx,hd,hl,hr,hu,hd'⟩ := (mem_pool_iff _ _ _ _).mp ht
    have hm : 0 < x / a := (Nat.zero_le _).trans_lt hu
    exact (mem_long_iff _ _ _ _).mpr ⟨hu,(Nat.div_le_div_right hx).trans
      (Nat.div_le_div_left hl.le (B₁_pos hn)),hl,hr,
      (Nat.le_div_iff_mul_le hm).mpr ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).trans_le hx),hd'⟩
  · rintro ⟨m,a,d⟩ ht
    obtain ⟨hu,_,hl,hr,ham,hd⟩ := (mem_long_iff _ _ _ _).mp ht
    have ha : 0 < a := (Nat.zero_le _).trans_lt hl
    have hm : 0 < m := (Nat.zero_le _).trans_lt hu
    exact (mem_pool_iff _ _ _ _).mpr ⟨(Nat.le_div_iff_mul_le hm).mp ham,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos ha hm).ne'⟩,
      hl,hr,by simpa only [Nat.mul_div_cancel_left _ ha] using hu,hd⟩
  · rintro ⟨x,a,d⟩ ht
    have h := (mem_pool_iff _ _ _ _).mp ht
    simp only [j,i,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h.2.1)]
  · rintro ⟨m,a,d⟩ ht
    have ha : 0 < a := (Nat.zero_le _).trans_lt ((mem_long_iff _ _ _ _).mp ht).2.2.1
    simp only [j,i,Nat.mul_div_cancel_left _ ha]
  · rintro ⟨x,a,d⟩ ht
    have h := (mem_pool_iff _ _ _ _).mp ht
    simp only [j,i,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h.2.1)]

theorem labelsD_sum {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (∑ d ∈ labelsD n a, -μ d) = short (U n) a := by
  have hh : labelsD n a = (Icc 1 (U n)).filter (· ∣ a) := by
    ext d
    simp only [labelsD,mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h.1),h.2⟩,h.1.1⟩
    · intro h
      exact ⟨⟨h.2,by omega⟩,h.1.2⟩
  rw [hh,sum_neg_distrib,sum_filter]
  rfl

def bare (n : ℕ) (a : Atom) : ℂ := ((-μ a.2.2 * R n a.2.1 (a.1/a.2.1) : ℝ) : ℂ)

def leftSum (n : ℕ) (b : Atom) (θ : ℝ) (P : ℕ → Prop) : ℂ :=
  ∑ a ∈ pool n, if P a.1 then
    ratio n a b * bare n a * E ((a.1:ℝ)*θ) else 0

theorem leftSum_eq {n : ℕ} (hn : 1 ≤ n) (b : Atom) (q c : ℕ) (τ : ℝ) (P : ℕ → Prop) :
    leftSum n b ((c:ℝ)/q+τ/n) P = ∑ m ∈ mRange n, fixedLong n m b.2.1 q c τ P := by
  unfold leftSum
  rw [sum_pool hn]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a ha => ?_
  have hp := (aRange_mem ha).1
  simp only [ratio_apart,bare,Nat.mul_div_cancel_left _ hp,Complex.ofReal_mul,
    Nat.cast_mul,shortTone]
  by_cases h : P (a*m) ∧ apart n a b.2.1
  · simp only [h.1,h.2,true_and,ite_true,one_mul,← sum_mul,← Complex.ofReal_sum,labelsD_sum hp]
    ring
  · rw [ite_eq_right h]
    exact sum_eq_zero fun d _ => by
      by_cases hp' : P (a*m)
      · simp [hp',show ¬apart n a b.2.1 from fun hh => h ⟨hp',hh⟩]
      · simp [hp']

end B22V2
end
end UnitFrozenPool

/- Source unit FoldedEstimate.lean -/
section UnitFoldedEstimate
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma quotient_scale {n : ℕ} (hn : 1 ≤ n) :
    ((n/B₁ n : ℕ) : ℝ) * U n ≤ 2 * (n:ℝ) ^ (13/16:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hb : (1:ℝ) ≤ B₁ n := by exact_mod_cast B₁_pos hn
  have hb' : (n:ℝ)^(1/4:ℝ)/2 ≤ B₁ n := by
    have ht : (n:ℝ)^(1/4:ℝ) < (B₁ n:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hu : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ((n:ℝ) / ((n:ℝ)^(1/4:ℝ)/2)) * (n:ℝ)^(1/16:ℝ) :=
      mul_le_mul (Nat.cast_div_le.trans (div_le_div_of_nonneg_left hp.le
        (by positivity) hb')) hu (by positivity) (by positivity)
    _ = _ := by
      rw [show (13/16:ℝ) = (1-1/4)+1/16 by norm_num,Real.rpow_add hp,Real.rpow_sub hp,Real.rpow_one]
      ring

lemma labelsD_mass {n m a : ℕ} (hm : m ≤ n) (ha : 1 ≤ a) :
    (∑ d ∈ labelsD n a, ‖bare n ⟨a*m,a,d⟩‖) ≤ divCount a * (divCount m * logs n) := by
  have hr := rest_abs a hm
  have hmass := (abs_nonneg _).trans hr
  unfold divCount
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (· ≤ U n) a.divisors)
    (fun _ _ _ => hmass))
  refine sum_le_sum fun d _ => ?_
  simp only [bare,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,Nat.mul_div_cancel_left _ ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans hr

lemma divCount_a (n m : ℕ) :
    (∑ a ∈ aRange n m, divCount a) ≤ (n:ℝ) / m * logs n := by
  have hl := logs_pos n
  apply le_trans _ ((divCount_sum (n/m)).trans
    (mul_le_mul Nat.cast_div_le (logs_mono (Nat.div_le_self n m)) (logs_pos _).le (by positivity)))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => divCount_nonneg _)
  exact fun a ha => mem_Icc.mpr ⟨(aRange_mem ha).1,(mem_Ioc.mp ha).2.trans (min_le_right _ _)⟩

theorem bare_mass {n : ℕ} (hn : 1 ≤ n) : (∑ a ∈ pool n, ‖bare n a‖) ≤ (n:ℝ) * (logs n)^4 := by
  have hl := logs_pos n
  rw [sum_pool hn]
  have he : (n:ℝ) * logs n ^ 4 = (n:ℝ) * (logs n)^2 * (logs n)^2 := by ring
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mRange_harm n) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  apply (sum_le_sum fun a ha => labelsD_mass (mRange_mem hm).2 (aRange_mem ha).1).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (divCount_a n m)
    (mul_nonneg (divCount_nonneg m) hl.le)).trans
  exact le_of_eq (by ring)

end B22V2
end
end UnitFoldedEstimate

/- Source unit DivisorMoment.lean -/
section UnitDivisorMoment
/- Harmonic moments by a positive divisor swap. This slightly widens
the logs in (15), still with a large margin for the prime target. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

lemma divCount_mul (a b : ℕ) :
    divCount (a*b) ≤ divCount a * divCount b := by
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1*x.2) := by
    intro x hx
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hx
    obtain ⟨i,j,hi,hj,he⟩ := Nat.dvd_mul.mp hd
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi,ha⟩,Nat.mem_divisors.mpr ⟨hj,hb⟩⟩,he⟩
  have h' := (card_le_card h).trans card_image_le
  rw [card_product] at h'
  unfold divCount
  exact_mod_cast h'

lemma divCount_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : divCount a ≤ divCount b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb h))

theorem harmonic_moment (k n : ℕ) :
    (∑ x ∈ Icc 1 n, divCount x ^ k / (x:ℝ)) ≤ (logs n) ^ (2^k : ℕ) := by
  induction k generalizing n with
  | zero => simpa [logs] using sum_one_div_le n
  | succ k ih =>
    have he (x : ℕ) : divCount x ^ (k+1) / (x:ℝ) = divCount x * (divCount x ^ k / x) := by ring
    simp_rw [he]
    rw [divCount_swap n (fun x => divCount x ^ k / x),pow_succ (2:ℕ),pow_mul,sq]
    have hl := logs_pos n
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih n) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    have hd := divCount_nonneg d
    have hx := (ih (n/d)).trans (pow_le_pow_left₀ (logs_pos _).le
      (logs_mono (Nat.div_le_self n d)) _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ divCount d ^ k / d))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (divCount_nonneg _) (divCount_mul d j) _)
      (by positivity)

theorem moment_sum (k n : ℕ) :
    (∑ x ∈ Icc 1 n, divCount x ^ k) ≤ (n:ℝ) * logs n ^ (2^k : ℕ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_moment k n) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hd := divCount_nonneg x
  have hle : (x:ℝ) ≤ n := Nat.cast_le.mpr (mem_Icc.mp hx).2
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x from (mem_Icc.mp hx).1)
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

def atPos (n x : ℕ) := (pool n).filter (fun a => a.1=x)
def rawMass (n x : ℕ) := ∑ a ∈ atPos n x, ‖bare n a‖
def massTop (n x : ℕ) := divCount x ^ 3 * logs n

lemma massTop_nonneg (n x : ℕ) : 0 ≤ massTop n x :=
  mul_nonneg (pow_nonneg (divCount_nonneg _) _) (logs_pos _).le

lemma mass_positive (n x : ℕ) : 0 ≤ rawMass n x := sum_nonneg fun _ _ => norm_nonneg _

lemma pos_count (n x : ℕ) : ((atPos n x).card:ℝ) ≤ divCount x ^ 2 := by
  have h : (atPos n x).card ≤ (x.divisors ×ˢ x.divisors).card := by
    refine card_le_card_of_injOn (fun t => (t.2.1,t.2.2)) ?_ ?_
    · rintro ⟨i,a,d⟩ ht
      obtain ⟨hi,rfl⟩ := mem_filter.mp ht
      obtain ⟨_,ha,_,_,_,hd⟩ := (mem_pool_iff _ _ _ _).mp hi
      have h : d ∈ i.divisors := Nat.divisors_subset_of_dvd
        (Nat.ne_zero_of_mem_divisors ha) (Nat.dvd_of_mem_divisors ha) (mem_filter.mp hd).1
      exact mem_product.mpr ⟨ha,h⟩
    · rintro ⟨i,a,d⟩ ht ⟨j,b,e⟩ hs h
      have hi : i = x := (mem_filter.mp ht).2
      have hj : j = x := (mem_filter.mp hs).2
      change (a,d) = (b,e) at h
      cases h
      rw [hi,hj]
  rw [card_product] at h
  unfold divCount
  rw [sq]
  exact_mod_cast h

lemma mass_bound (n x : ℕ) : rawMass n x ≤ massTop n x := by
  have h := mul_nonneg (divCount_nonneg x) (logs_pos n).le
  unfold rawMass massTop
  rw [pow_succ,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pos_count n x) h)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  subst x
  obtain ⟨hx,_,hd⟩ := pool_facts h₁
  have hx' := mem_Icc.mp hx
  have hle := (Nat.div_le_self a.1 a.2.1).trans hx'.2
  have h' := divCount_dvd (show a.1 ≠ 0 by omega) (Nat.div_dvd_of_dvd hd)
  simp only [bare,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le a.2.2)).trans
    ((rest_abs _ hle).trans (mul_le_mul_of_nonneg_right h' (logs_pos _).le))

theorem massTop_energy (n : ℕ) :
    (∑ x ∈ Icc 1 n, massTop n x ^ 2) ≤ (n:ℝ) * (logs n)^66 := by
  simp only [massTop,mul_pow,← pow_mul]
  rw [← sum_mul]
  have h := mul_le_mul_of_nonneg_right (moment_sum 6 n) (sq_nonneg (logs n))
  convert h using 1
  norm_num
  ring

theorem mass_energy (n : ℕ) :
    (∑ x ∈ Icc 1 n, rawMass n x ^ 2) ≤ (n:ℝ) * (logs n)^66 :=
  le_trans (sum_le_sum fun x _ =>
    pow_le_pow_left₀ (mass_positive n x) (mass_bound _ _) _) (massTop_energy _)

lemma sum_atPos {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Atom → α) :
    (∑ a ∈ pool n, f a) = ∑ x ∈ Icc 1 n, ∑ a ∈ atPos n x, f a := by
  simp only [atPos,sum_filter]
  rw [sum_comm (s := Icc 1 n)]
  exact sum_congr rfl fun a ha => by simp [(pool_facts ha).1]

lemma rawMass_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ Icc 1 n, rawMass n x) ≤ n * (logs n)^4 := by
  rw [show (∑ x ∈ Icc 1 n, rawMass n x) = ∑ a ∈ pool n, ‖bare n a‖ from
      (sum_atPos n (fun a => ‖bare n a‖)).symm]
  exact bare_mass hn

end B22V2
end
end UnitDivisorMoment

/- Source unit ArcIntegral.lean -/
section UnitArcIntegral
/- The frozen integral and a closed-interval cover. The q=1 intervals are
separate on the line, and no disjointness is needed for these upper bounds. -/
noncomputable section
namespace B22V2
open Finset MeasureTheory
open scoped Classical

def numerators (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)

def arc (r : ℝ) (q a : ℕ) :=
  Set.Icc ((a:ℝ)/q-r) ((a:ℝ)/q+r)

def arcs (Q : ℕ) (r : ℕ → ℝ) :=
  ⋃ q ∈ Icc 1 Q, ⋃ a ∈ numerators q, arc (r q) q a

lemma mem_arcs {s : ℝ} {Q : ℕ} {r : ℕ → ℝ} :
    s ∈ arcs Q r ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |s-(a:ℝ)/q| ≤ r q := by
  simp only [arcs,Set.mem_iUnion,mem_Icc,numerators,mem_filter,mem_range,Nat.lt_succ_iff,
    arc,Set.mem_Icc,abs_le]
  constructor
  · rintro ⟨q,⟨h₁,h₂⟩,a,⟨h₃,h₄⟩,hl,hr⟩
    exact ⟨q,a,h₁,h₂,h₃,h₄,by constructor <;> linarith⟩
  · rintro ⟨q,a,h₁,h₂,h₃,h₄,hl,hr⟩
    exact ⟨q,⟨h₁,h₂⟩,a,⟨h₃,h₄⟩,by constructor <;> linarith⟩

lemma arcs_measurable (Q : ℕ) (r : ℕ → ℝ) : MeasurableSet (arcs Q r) := by
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro q _
  exact MeasurableSet.biUnion (Set.to_countable _) (fun _ _ => measurableSet_Icc)

lemma arcs_finite (Q : ℕ) (r : ℕ → ℝ) : volume (arcs Q r) ≠ ⊤ := by
  apply measure_biUnion_ne_top (Icc 1 Q).finite_toSet
  intro q _
  apply measure_biUnion_ne_top (numerators q).finite_toSet
  intro a _
  simp [arc,Real.volume_Icc]

lemma W_arcs (n : ℕ) : W n = arcs (B₂ n) (fun q => (H n:ℝ)/(q*n:ℝ)) := by
  ext x
  exact mem_arcs.symm

lemma measurable_W (n : ℕ) : MeasurableSet (W n) := by
  rw [W_arcs]; exact arcs_measurable _ _

lemma volume_arcs {Q : ℕ} {r : ℕ → ℝ} {B : ℝ}
    (hr : ∀ q ∈ Icc 1 Q, 0 ≤ r q)
    (hb : ∀ q ∈ Icc 1 Q, (q:ℝ) * r q ≤ B) :
    volume.real (arcs Q r) ≤ Q * (4*B) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  have hQ : (Q:ℝ) * (4*B) = ∑ _q ∈ Icc 1 Q, 4*B := by simp [Nat.card_Icc]
  rw [hQ]
  refine sum_le_sum fun q hq => ?_
  apply (measureReal_biUnion_finset_le _ _).trans
  have he : (∑ a ∈ numerators q, volume.real (arc (r q) q a)) =
      ((numerators q).card : ℝ)*(2*r q) := by
    simp_rw [arc,Real.volume_real_Icc,show ∀ a : ℕ,
        (a:ℝ)/q + r q - ((a:ℝ)/q-r q) = 2*r q by intro a; ring,
      max_eq_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hr q hq))]
    simp
  rw [he]
  have hc : (numerators q).card ≤ 2 * q := by
    apply (card_filter_le _ _).trans
    rw [card_range]
    have := (mem_Icc.mp hq).1
    omega
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mul_nonneg (by norm_num) (hr q hq))).trans
  push_cast
  linarith [hb q hq]

lemma W_volume {n : ℕ} (hn : 1 ≤ n) :
    volume.real (W n) ≤ B₂ n * (4*((H n:ℝ)/n)) := by
  rw [W_arcs]
  apply volume_arcs (fun q _ => by positivity)
  intro q hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
  have hp' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  exact le_of_eq (by field_simp)

lemma E_cont : Continuous E := by unfold E; fun_prop

lemma int_E (h : ℤ) : E h = 1 := by
  unfold E
  push_cast
  rw [show 2 * (Real.pi:ℂ) * (h:ℂ) * Complex.I = (h:ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma integral_E (h : ℤ) :
    (∫ x in (0:ℝ)..1, E ((h:ℝ)*x)) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · simp [hh,E,intervalIntegral.integral_const]
  let c := ((2 * Real.pi * (h:ℝ) : ℝ):ℂ) * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have he : (fun x : ℝ => E ((h:ℝ)*x)) = (fun x : ℝ => Complex.exp (c*x)) := by
    funext x
    unfold E c
    push_cast
    ring_nf
  rw [he,integral_exp_mul_complex hc,Complex.ofReal_zero,Complex.ofReal_one,mul_zero,mul_one,
    Complex.exp_zero,show Complex.exp c = 1 from int_E h,sub_self,zero_div,ite_eq_right hh]

lemma partial_E (s : Set ℝ) (hs : MeasurableSet s) (h : ℤ) :
    IntervalIntegrable (s.indicator (fun x => E ((h:ℝ)*x))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact IntegrableOn.indicator ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((E_cont.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 1)) hs

def major (n : ℕ) (h : ℤ) := ∫ x in (0:ℝ)..1, (W n).indicator (fun t => E ((h:ℝ)*t)) x

theorem complement_formula (n : ℕ) (h : ℤ) :
    I n h = (if h = 0 then 1 else 0) - major n h := by
  rw [eq_sub_iff_add_eq]
  unfold I major
  rw [← intervalIntegral.integral_add (partial_E _ (measurable_W n).compl h)
     (partial_E _ (measurable_W n) h)]
  have he := Set.indicator_compl_add_self (W n) (fun x => E ((h:ℝ)*x))
  simpa only [← Pi.add_apply,he] using
    (show (∫ x in (0:ℝ)..1, ((W n)ᶜ.indicator (fun t => E ((h:ℝ)*t)) +
      (W n).indicator (fun t => E ((h:ℝ)*t))) x) = _ by rw [he,integral_E])

theorem major_volume {n : ℕ} (hn : 1 ≤ n) (h : ℤ) :
    ‖major n h‖ ≤ B₂ n * (4*((H n:ℝ)/n)) := by
  unfold major
  rw [intervalIntegral.integral_of_le zero_le_one,integral_indicator (measurable_W n),
      Measure.restrict_restrict (measurable_W n)]
  apply (norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_Ioc_lt_top (μ := volume)))
    (fun x _ => (E_norm _).le)).trans
  rw [one_mul]
  have hf : volume (W n) ≠ ⊤ := by rw [W_arcs]; exact arcs_finite _ _
  exact (measureReal_mono Set.inter_subset_left hf).trans (W_volume hn)

end B22V2
end
end UnitArcIntegral

/- Source unit DirichletL1.lean -/
section UnitDirichletL1
/- An integrable pointwise majorant for an arbitrary consecutive
frequency interval of length at most p, uniformly in its starting point. -/
noncomputable section
namespace B22V2
open MeasureTheory Finset B22Finite
open scoped Classical

lemma chord_real {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 1) :
    4 * min x (1-x) ≤ ‖E x - 1‖ := by
  have aux {y : ℝ} (hy : 0 ≤ y) (hy' : 2*y ≤ 1) :
      2*y ≤ Real.sin (Real.pi*y) := by
    have h := Real.le_sin_mul (x := 2*y) (by positivity) hy'
    rwa [show Real.pi/2*(2*y)=Real.pi*y by ring] at h
  have hs : 2 * min x (1-x) ≤ Real.sin (Real.pi*x) := by
    by_cases h : x ≤ 1-x
    · rw [min_eq_left h]
      exact aux h₁ (by linarith)
    · rw [min_eq_right (le_of_not_ge h)]
      have he := aux (y := 1-x) (by linarith) (by linarith)
      rwa [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.sin_pi_sub] at he
  have he : E x = Complex.exp (Complex.I * (↑(2*(Real.pi*x)):ℂ)) := by
    unfold E; push_cast; ring_nf
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_trans (by linarith : 4 * min x (1-x) ≤ 2 * Real.sin (Real.pi*x)) (le_abs_self _)

def dMajor (p : ℕ) (x : ℝ) :=
  2 * (((p:ℝ)⁻¹+x)⁻¹ + ((p:ℝ)⁻¹+(1-x))⁻¹)

lemma dMajor_ge {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (ha : A ≤ p) (hb : A * ‖E x-1‖ ≤ 2) :
    A ≤ dMajor p x := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p from hp)
  have hm : 0 ≤ min x (1-x) := le_min h₀ (by linarith)
  have hm' := mul_le_mul_of_nonneg_left (chord_real h₀ h₁) hA
  have hi : A * (p:ℝ)⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv,div_le_one hp']
  have h : A ≤ 2 * ((p:ℝ)⁻¹ + min x (1-x))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith
  apply h.trans
  unfold dMajor
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total x (1-x) with hx | hx
  · rw [min_eq_left hx]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (add_nonneg (by positivity) (by linarith)))
  · rw [min_eq_right hx]
    exact le_add_of_nonneg_left (by positivity)

lemma dMajor_parts {p : ℕ} (hp : 1 ≤ p) :
    IntervalIntegrable (fun x : ℝ => ((p:ℝ)⁻¹ + x)⁻¹) volume 0 1 ∧
    IntervalIntegrable (fun x : ℝ => ((p:ℝ)⁻¹ + (1-x))⁻¹) volume 0 1 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p from hp)
  constructor
  · apply ContinuousOn.intervalIntegrable
    apply (continuous_const.add continuous_id').continuousOn.inv₀
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact (add_pos_of_pos_of_nonneg (inv_pos.mpr hp') hx.1).ne'
  · apply ContinuousOn.intervalIntegrable
    apply (continuous_const.add (continuous_const.sub continuous_id')).continuousOn.inv₀
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact (add_pos_of_pos_of_nonneg (inv_pos.mpr hp') (sub_nonneg.mpr hx.2)).ne'

lemma dMajor_integrable {p : ℕ} (hp : 1 ≤ p) : IntervalIntegrable (dMajor p) volume 0 1 :=
  ((dMajor_parts hp).1.add (dMajor_parts hp).2).const_mul _

lemma integral_dMajor {p : ℕ} (hp : 1 ≤ p) :
    (∫ x in (0:ℝ)..1, dMajor p x) = 4*Real.log ((p:ℝ)+1) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p from hp)
  let a := (p:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr hp'
  have he : (∫ x in (0:ℝ)..1, (a+x)⁻¹) = Real.log ((p:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_add_left (fun y => y⁻¹) a,add_zero,
        integral_inv (by rw [Set.uIcc_of_le (by linarith : a ≤ a+1)]
                         exact fun h => (not_le.mpr ha) h.1)]
    congr 1
    unfold a
    field_simp
    ring
  have he' : (∫ x in (0:ℝ)..1, (a+(1-x))⁻¹) = Real.log ((p:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => (a+y)⁻¹) 1,sub_self,sub_zero,he]
  unfold dMajor
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (dMajor_parts hp).1 (dMajor_parts hp).2,he,he']
  ring

lemma positive_interval {s : Finset ℕ} (h : s.Nonempty)
    (hpos : ∀ a ∈ s, 0 < a) (hc : IntervalOn (· ∈ s)) :
    s = Ico (s.min' h) (s.max' h + 1) := by
  have he := interval_eq h hpos hc
  have hm := hpos _ (s.min'_mem h)
  apply he.trans
  ext a
  rw [mem_Ioc,mem_Ico]
  omega

lemma geom_interval {s : Finset ℕ}
    (hpos : ∀ a ∈ s, 0 < a) (hc : IntervalOn (· ∈ s)) (x : ℝ) :
    ‖∑ j ∈ s, E x ^ j‖ * ‖E x-1‖ ≤ 2 := by
  by_cases h : s.Nonempty
  · have hl := s.min'_le _ (s.max'_mem h)
    rw [positive_interval h hpos hc]
    exact geom_upper _ (E_norm _) (by omega)
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma geom_shift_norm {s : Finset ℕ} (k : ℤ) (x : ℝ) :
    ‖∑ j ∈ s, E (((((j:ℤ)+k:ℤ):ℝ))*x)‖ = ‖∑ j ∈ s, E x ^ j‖ := by
  have he (j : ℕ) :
      E (((((j:ℤ)+k:ℤ):ℝ))*x) = E x ^ j * E ((k:ℝ)*x) := by
    push_cast
    rw [add_mul,E_add,E_pow]
  simp_rw [he,← sum_mul,norm_mul,E_norm,mul_one]

theorem interval_I_bound (n : ℕ) {p : ℕ} (hp : 1 ≤ p) {s : Finset ℕ}
    (hs : s ⊆ range p) (hpos : ∀ a ∈ s, 0 < a) (hc : IntervalOn (· ∈ s)) (k : ℤ) :
    ‖∑ j ∈ s, I n ((j:ℤ)+k)‖ ≤ 4 * Real.log ((p:ℝ)+1) := by
  let f := fun j : ℕ => (W n)ᶜ.indicator (fun x => E (((((j:ℤ)+k:ℤ):ℝ))*x))
  have hint (j : ℕ) (_ : j ∈ s) : IntervalIntegrable (f j) volume 0 1 :=
    partial_E _ (measurable_W n).compl _
  change ‖∑ j ∈ s, ∫ x in (0:ℝ)..1, f j x‖ ≤ _
  rw [← intervalIntegral.integral_finsetSum hint,← integral_dMajor hp]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (dMajor_integrable hp)
  apply Filter.Eventually.of_forall
  intro x hx
  have hbound : ‖∑ j ∈ s, E x ^ j‖ ≤ dMajor p x := by
    apply dMajor_ge hp hx.1.le hx.2 (norm_nonneg _) _ (geom_interval hpos hc _)
    apply (norm_sum_le _ _).trans
    simpa [E_norm] using (show (s.card:ℝ) ≤ p by exact_mod_cast (card_le_card hs).trans (card_range p).le)
  by_cases hx' : x ∈ (W n)ᶜ
  · simp only [f,Set.indicator_of_mem hx',geom_shift_norm]
    exact hbound
  · simp only [f,Set.indicator_of_notMem hx',sum_const_zero,norm_zero]
    exact (norm_nonneg _).trans hbound

end B22V2
end
end UnitDirichletL1

/- Source unit FrozenInteger.lean -/
section UnitFrozenInteger
/- The gap excludes zero. The residue excludes exactly the large GCD condition. -/
noncomputable section
namespace B22V2
open Finset
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

lemma gcd_residue (P : 8 ≤ p) (m : ℕ) :
    ((m : ℤ) - (target p : ℤ)).natAbs.gcd (target p) ≤ gcdLevel (target p) ↔
      (m : ZMod p) ≠ 0 := by
  let h := ((m : ℤ) - (target p : ℤ)).natAbs
  have hn : p ∣ target p := dvd_mul_left _ _
  have hd : p ∣ h ↔ p ∣ m := by
    have h' : (p : ℤ) ∣ (target p : ℤ) := Int.natCast_dvd_natCast.mpr hn
    unfold h
    rw [← Int.natCast_dvd, dvd_sub_left h', Int.natCast_dvd_natCast]
  obtain ⟨ht,hs⟩ := gcdLevel_bounds P
  rw [ne_eq,ZMod.natCast_eq_zero_iff,← hd]
  change h.gcd (target p) ≤ _ ↔ _
  constructor
  · intro hg hz
    have pos : 0 < target p := Nat.mul_pos (by decide) hp.out.pos
    have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right h pos) (Nat.dvd_gcd hz hn)
    omega
  · intro hz
    have hc := hp.out.coprime_iff_not_dvd.mpr hz
    rw [Nat.gcd_comm, target, hc.gcd_mul_right_cancel]
    exact (Nat.gcd_le_left _ (by decide : 0 < 2)).trans ht

lemma physical_test (P : 8 ≤ p) (x y : ℕ) :
    logInteriorCut (target p) x y ∧ x+y ≠ target p ↔
      low (target p) < x ∧ low (target p) < y ∧ ((x+y : ℕ) : ZMod p) ≠ 0 ∧
        totalGate (target p) (x+y) := by
  rw [← gcd_residue P]
  unfold logInteriorCut gcdCut widerCut interiorCut largeGcd close closeOffset
    lowPhysical endpoint totalGate interiorGap low gcdLevel
  dsimp only
  omega

lemma sheet_zero (t : ℕ) : sheet p t 0 = 0 := by simp [sheet,sheetAt]

lemma sheet_integer (m : ℕ) :
    sheet p (m/p) (m : ZMod p) =
    if (m : ZMod p) ≠ 0 ∧ totalGate (target p) m
      then I (target p) ((m : ℤ) - (target p : ℤ)) else 0 := by
  have eq : m / p * p + (m : ZMod p).val = m := by
    rw [ZMod.val_natCast, mul_comm, Nat.div_add_mod]
  have he : ((m : ZMod p).val : ℤ) + (((m / p * p : ℕ) : ℤ) - (target p : ℤ)) =
      (m : ℤ) - (target p : ℤ) := by omega
  unfold sheet sheetAt
  dsimp only
  simp only [eq,he]
  by_cases h : totalGate (target p) m
  · have hne : (m : ℤ) - (target p : ℤ) ≠ 0 := by
      have hgap := h.2.2
      omega
    simp [h,hne]
  · simp [h]

lemma half_join (x y : ℕ) :
    x / p + y / p + ((x : ZMod p).val + (y : ZMod p).val) / p = (x+y)/p := by
  have eq : ((x : ZMod p).val + (y : ZMod p).val) + (x / p + y / p) * p = x+y := by
    rw [ZMod.val_natCast,ZMod.val_natCast,add_mul,mul_comm (x/p),mul_comm (y/p)]
    have hx := Nat.mod_add_div x p
    have hy := Nat.mod_add_div y p
    omega
  rw [add_comm, ← Nat.add_mul_div_right _ _ hp.out.pos,eq]

lemma position_eq (i m : ℕ) (u : ZMod p) :
    m / p = i ∧ (m : ZMod p) = u ↔ m = i*p + u.val := by
  constructor
  · rintro ⟨rfl,rfl⟩
    rw [mul_comm, ZMod.val_natCast,Nat.div_add_mod]
  · rintro rfl
    constructor
    · rw [add_comm,Nat.add_mul_div_right _ _ hp.out.pos,Nat.div_eq_of_lt u.val_lt,zero_add]
    · simp

end B22V2
end
end UnitFrozenInteger

/- Source unit FrozenFold.lean -/
section UnitFrozenFold
/- Match the two integer halves to the character sums, still allowing repeated labels. -/
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

def valid (p : ℕ) (a : Atom) : Prop := (a.1 : ZMod p) ≠ 0 ∧ low (target p) < a.1
def active (p : ℕ) := (pool (target p)).filter (valid p)
def half (p i : ℕ) := (active p).filter (fun a => a.1 / p = i)
def res (p : ℕ) (a : Atom) := (a.1 : ZMod p)

variable {p : ℕ} [hp : Fact p.Prime]

lemma half_mem {i : ℕ} {a : Atom} (h : a ∈ half p i) :
    a ∈ pool (target p) ∧ res p a ≠ 0 ∧ a.1 / p = i :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp (mem_filter.mp h).1).2.1,
    (mem_filter.mp h).2⟩

lemma active_lt {a : Atom} (h : a ∈ active p) : a.1 / p ∈ range 2 := by
  have hpos := (mem_Icc.mp (pool_facts (mem_filter.mp h).1).1).2
  have hn := (mem_filter.mp h).2.1
  rw [mem_range,Nat.div_lt_iff_lt_mul hp.out.pos]
  apply lt_of_le_of_ne hpos
  rintro he
  exact hn ((ZMod.natCast_eq_zero_iff _ _).mpr (he ▸ dvd_mul_left _ _))

lemma half_sum (f : Atom → ℂ) :
    (∑ i ∈ range 2, ∑ a ∈ half p i, f a) = ∑ a ∈ active p, f a := by
  simp only [half,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => by simp [active_lt ha]

lemma input_exact (i d : ℕ) (z : ZMod (modulus p) → ℕ → ℂ)
    (k : ZMod (modulus p)) (l : ZMod (2*p+1)) :
    input p d i (z k) l =
      labelledInput (half p i) (res p) (fun a => a.1) (wt (target p))
        (fun a j => z j a.2.1) (fun u j => carryPhase p j u) k d l := by
  funext u
  let m := i*p+u.val
  unfold input inputAt
  dsimp only
  simp only [one_mul,mul_sum,ite_sum_zero]
  unfold labelledInput collectAt half active
  simp only [sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have hcond : (u ≠ 0 ∧ m ∈ Icc 1 (target p) ∧ d ∣ m ∧ low (target p) < m) ∧ a.1 = m ↔
      valid p a ∧ a.1 / p = i ∧ res p a = u ∧ d ∣ a.1 := by
    constructor
    · rintro ⟨⟨hu,_,hd,hlo⟩,he⟩
      have h := (position_eq i a.1 u).mpr he
      exact ⟨⟨by rw [h.2]; exact hu,he.symm ▸ hlo⟩,h.1,h.2,he.symm ▸ hd⟩
    · rintro ⟨⟨hu,hlo⟩,hi,hr,hd⟩
      have he : a.1 = m := (position_eq i a.1 u).mp ⟨hi,hr⟩
      exact ⟨⟨hr ▸ (show res p a ≠ 0 from hu),he ▸ (pool_facts ha).1,he ▸ hd,he ▸ hlo⟩,he⟩
  simp only [atomWeight,ite_mul,zero_mul,one_mul,← ite_and]
  simp only [m,low] at hcond
  by_cases h : valid p a ∧ a.1 / p = i ∧ res p a = u ∧ d ∣ a.1
  · rw [ite_eq_left (and_comm.mp (hcond.mpr h)),ite_eq_left h,h.2.2.1]
    exact mul_comm _ _
  · rw [ite_eq_right (mt (and_comm.trans hcond).mp h),ite_eq_right h]

def characters (p : ℕ) [Fact p.Prime] := (univ.erase (1 : X p))
def joined (p : ℕ) [Fact p.Prime] (b : Bool) (β : Beta p) (γ : Gamma p) :=
  block p β γ fun d i j c k l =>
    sheetBlock b (characters p) (input p d i (leftPhase p k) l)
      (input p d j (rightPhase p k) l) (sheet p (i+j+c))

def term (p : ℕ) [Fact p.Prime] (b : Bool) (a a' : Atom) : ℂ :=
  (if a.1.gcd a'.1 ≤ Y (target p) ^ 2 then (1 : ℂ) else 0) * ratio (target p) a a' *
    wt (target p) a * wt (target p) a' *
    sheetPair b (characters p) (sheet p ((a.1+a'.1)/p)) (res p a) (res p a')

omit hp in
lemma block_halves (β : Beta p) (γ : Gamma p)
    (F : ℕ → ℕ → ℕ → ℕ → ZMod (modulus p) → ZMod (2*p+1) → ℂ) :
    block p β γ F = ∑ i ∈ range 2, ∑ j ∈ range 2,
      foldGates β γ (target p) (Y (target p)^2) (fun k d c l => F d i j c k l) := by
  unfold block foldGates
  simp_rw [swapPair (Icc 1 (target p)) (range 2) (range 2),
    swapPair (univ : Finset (ZMod (modulus p))) (range 2) (range 2)]
  rfl

end B22V2
end
end UnitFrozenFold

/- Source unit FrozenRecovery.lean -/
section UnitFrozenRecovery
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {β : Beta p} {γ : Gamma p}

lemma fixed_halves (b : Bool) (i j : ℕ) (hβ : ratioOK p β) (hγ : carryOK p γ) :
    foldGates β γ (target p) (Y (target p)^2) (fun k d c l =>
      sheetBlock b (characters p) (input p d i (leftPhase p k) l)
        (input p d j (rightPhase p k) l) (sheet p (i+j+c))) =
      ∑ a ∈ half p i, ∑ a' ∈ half p j, term p b a a' := by
  have nz (k : ℕ) (a : Atom) (ha : a ∈ half p k) : res p a ≠ 0 := (half_mem ha).2.1
  have rangeA (a : Atom) (ha : a ∈ half p i) : 0 < a.1 ∧ a.1 ≤ target p :=
    mem_Icc.mp (pool_facts (half_mem ha).1).1
  simp_rw [input_exact i _ (leftPhase p),input_exact j _ (rightPhase p)]
  rw [labelled_recovery b (characters p) (by simp [characters]) (half p i) (half p j)
    β γ (target p) (Y (target p)^2) (res p) (res p) (fun a => a.1) (fun a => a.1)
    (wt (target p)) (wt (target p)) (ratio (target p))
    (fun a k => leftPhase p k a.2.1) (fun a k => rightPhase p k a.2.1)
    (fun u l => carryPhase p l u) (fun c => sheet p (i+j+c))
    (nz i) (nz j) (fun _ => sheet_zero _) rangeA
    (fun a ha a' ha' => (hβ _ (half_mem ha).1 _ (half_mem ha').1).symm)
    (fun c hc s t => (hγ c hc s t).symm)]
  refine sum_congr rfl fun a ha => sum_congr rfl fun a' ha' => ?_
  have he := half_join (p := p) a.1 a'.1
  rw [(half_mem ha).2.2,(half_mem ha').2.2] at he
  unfold term res
  rw [he]

theorem recover_both (b : Bool) (hβ : ratioOK p β) (hγ : carryOK p γ) :
    joined p b β γ = ∑ a ∈ active p, ∑ a' ∈ active p, term p b a a' := by
  unfold joined
  rw [block_halves]
  simp_rw [fixed_halves b _ _ hβ hγ]
  rw [← half_sum (p := p) (fun a => ∑ a' ∈ active p, term p b a a')]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => half_sum (term p b a)

end B22V2
end
end UnitFrozenRecovery

/- Source unit FrozenFinite.lean -/
section UnitFrozenFinite
/- Unconditional finite part of v2. Neither the exceptional set nor any asymptotic
   estimate is a hypothesis of the identity. -/
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {β : Beta p} {γ : Gamma p}

def raw (n : ℕ) (a b : Atom) : ℂ :=
  if (a.1.gcd b.1 ≤ Y n ^ 2 ∧ (logInteriorCut n a.1 b.1 ∧ a.1+b.1 ≠ n)) ∧ ¬selected n a b
  then wt n a * wt n b * I n ((a.1 : ℤ) + b.1 - n) else 0

theorem independent_raw (n : ℕ) :
    independent n = ∑ a ∈ pool n, ∑ b ∈ pool n, raw n a b := by
  unfold independent independentAt
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold raw wt
  split_ifs <;> rfl

lemma raw_term (P : 8 ≤ p) {a b : Atom} (ha : a ∈ pool (target p)) (hb : b ∈ pool (target p)) :
    raw (target p) a b =
      if valid p a then (if valid p b then term p false a b else 0) else 0 := by
  by_cases hu : (a.1 : ZMod p) = 0
  · have hz := wt_zero P ha ((ZMod.natCast_eq_zero_iff _ _).mp hu)
    simp [raw,valid,hu,hz]
  by_cases hv : (b.1 : ZMod p) = 0
  · have hz := wt_zero P hb ((ZMod.natCast_eq_zero_iff _ _).mp hv)
    simp [raw,valid,hv,hz]
  have ht : sheet p ((a.1+b.1)/p) (res p a + res p b) =
      if ((a.1+b.1 : ℕ) : ZMod p) ≠ 0 ∧ totalGate (target p) (a.1+b.1)
        then I (target p) ((a.1:ℤ) + b.1 - (target p : ℤ)) else 0 := by
    simpa only [res,Nat.cast_add] using sheet_integer (p := p) (a.1+b.1)
  simp only [raw,term,sheetPair,Bool.false_eq_true,ite_false,ht,ratio,valid,
    ite_mul,mul_ite,one_mul,zero_mul,mul_zero,← ite_and]
  apply if_congr _ rfl rfl
  rw [physical_test P]
  tauto

theorem full_identity (P : 8 ≤ p) (hβ : ratioOK p β) (hγ : carryOK p γ) :
    independent (target p) = fullBlock p β γ := by
  change independent (target p) = joined p false β γ
  rw [recover_both _ hβ hγ,independent_raw]
  simp only [active,sum_filter,ite_sum_zero]
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => raw_term P ha hb

def projectedValue (p : ℕ) [Fact p.Prime] := ∑ a ∈ active p, ∑ a' ∈ active p, term p true a a'

theorem projected_identity (hβ : ratioOK p β) (hγ : carryOK p γ) :
    denseBlock p β γ = projectedValue p :=
  recover_both true hβ hγ

def Witness (p : ℕ) [Fact p.Prime] (E : Beta p → Gamma p → Finset (X p) → Prop) : Prop :=
  ∃ (β : Beta p) (γ : Gamma p) (S : Finset (X p)),
    (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ (target p) : ℝ) ∧
    (∀ c ∈ range 2, (∑ l, ‖γ c l‖) ≤ 3 + Real.log (2*p+1 : ℕ)) ∧
    ratioOK p β ∧ carryOK p γ ∧ independent (target p) = fullBlock p β γ ∧
    1 ∉ S ∧ (S.card : ℝ) ≤ (target p : ℝ) ^ (1/6 : ℝ) ∧ E β γ S

theorem with_empty (P : 8 ≤ p) (E : Beta p → Gamma p → Finset (X p) → Prop)
    (H : ∀ β γ, ratioOK p β → carryOK p γ → E β γ ∅) :
    Witness p E := by
  obtain ⟨β,γ,hb,hg,hβ,hγ⟩ := gates p
  refine ⟨β,γ,∅,hb,hg,hβ,hγ,full_identity P hβ hγ,notMem_empty _,?_,H _ _ hβ hγ⟩
  rw [card_empty,Nat.cast_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem finite_v2 : FrozenFiniteGoal := by
  change ∀ q : ℕ, ∀ hq : q.Prime, 8 ≤ q →
    letI : Fact q.Prime := ⟨hq⟩
    Witness q (fun _ _ S => S = ∅)
  intro q hq h
  let _ : Fact q.Prime := ⟨hq⟩
  exact with_empty h _ (fun _ _ _ _ => rfl)

end B22V2
end
end UnitFrozenFinite

/- Source unit FrozenProjection.lean -/
section UnitFrozenProjection
/- The product projection removes exactly the character 1 when the deletion set is empty.
   The terms with x+y ≡ 0 survive the projection through its two marginal corrections. -/
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

lemma projection_all (w : ZMod p → ℂ) (hw : w 0 = 0) (z : ZMod p) :
    wproj univ w z = w z := by
  by_cases hz : z = 0
  · simp [wproj,hz,hw,MulChar.map_zero]
  unfold wproj ker
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  have h (u : ZMod p) :
      (∑ χ : X p, χ u * χ⁻¹ z) = if z = u then ((p-1 : ℕ) : ℂ) else 0 := by
    exact (sum_congr rfl fun (χ : X p) _ => mul_comm (χ u) (χ⁻¹ z)).trans (orth hz u)
  simp_rw [← mul_sum,h]
  simp [denom_ne (p := p)]

lemma projection_erase (w : ZMod p → ℂ) (hw : w 0 = 0) (z : ZMod p) :
    wproj (characters p) w z =
      w z - ker w 1 * (1 : X p) z / ((p-1 : ℕ) : ℂ) := by
  unfold characters wproj
  rw [sum_erase_eq_sub (mem_univ (1 : X p)),sub_div,inv_one]
  rw [← projection_all w hw z]
  rfl

def principalK (p : ℕ) [Fact p.Prime] (t : ℕ) : ℂ :=
  ((p:ℂ)-2) / ((p-1 : ℕ) : ℂ)^2 * kernelCoeff p t 1

def correctionK (p : ℕ) [Fact p.Prime] (t : ℕ) (u v : ZMod p) : ℂ :=
  let m := ((p-1 : ℕ) : ℂ)
  (sheet p t u + sheet p t v)/m +
    (if u+v = 0 then kernelCoeff p t 1 / m else 0) - 3 * kernelCoeff p t 1 / m^2

theorem projection_point (t : ℕ) (u v : ZMod p) (hu : u ≠ 0) (hv : v ≠ 0) :
    sheetPair true (characters p) (sheet p t) u v =
      sheet p t (u+v) - principalK p t + correctionK p t u v := by
  have hm := denom_ne (p := p)
  have he : (p:ℂ) = ((p-1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hp.out.one_lt.le,Nat.cast_one, sub_add_cancel]
  have hk : kernelCoeff p t 1 = ker (sheet p t) 1 := rfl
  simp only [sheetPair,ite_true,pointKernel,principalK,correctionK,hk,
    projection_erase _ (sheet_zero _),MulChar.one_apply (isUnit_iff_ne_zero.mpr hu),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hv),mul_one,he]
  by_cases hz : u + v = 0
  · simp only [hz,ite_true,sheet_zero,MulChar.map_zero,mul_zero,zero_div]
    field_simp
    ring
  · rw [ite_eq_right hz,MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]
    field_simp
    ring

def mass (p : ℕ) (a b : Atom) :=
  (if a.1.gcd b.1 ≤ Y (target p)^2 then (1:ℂ) else 0) * ratio (target p) a b *
    wt (target p) a * wt (target p) b

def physicalSum (p : ℕ) (H : ℕ → ZMod p → ZMod p → ℂ) :=
  ∑ a ∈ active p, ∑ b ∈ active p, mass p a b * H ((a.1+b.1)/p) (res p a) (res p b)

def principal (p : ℕ) [Fact p.Prime] := physicalSum p (fun t _ _ => principalK p t)
def correction (p : ℕ) [Fact p.Prime] := physicalSum p (correctionK p)

theorem projection_formula (P : 8 ≤ p) :
    projectedValue p = independent (target p) - principal p + correction p := by
  have hI : independent (target p) = ∑ a ∈ active p, ∑ b ∈ active p, term p false a b := by
    rw [independent_raw]
    simp only [active,sum_filter,ite_sum_zero]
    exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => raw_term P ha hb
  rw [hI]
  simp only [projectedValue,principal,correction,physicalSum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hu : res p a ≠ 0 := (mem_filter.mp ha).2.1
  have hv : res p b ≠ 0 := (mem_filter.mp hb).2.1
  unfold term mass
  rw [projection_point _ _ _ hu hv,mul_add,mul_sub]
  rfl

end B22V2
end
end UnitFrozenProjection

/- Source unit SheetBounds.lean -/
section UnitSheetBounds
/- On each frozen sheet the included residues form at most two intervals.
Both pieces keep all endpoint conventions of totalGate. -/
noncomputable section
namespace B22V2
open Finset B22Finite
open scoped Classical

def edge (n : ℕ) := ⌊(n:ℝ)^(4/5:ℝ)⌋₊
def sheetPiece (p t : ℕ) (lower : Bool) : Finset ℕ :=
  (range p).filter (fun j => 0 < j ∧ edge (target p) < t*p+j ∧
    t*p+j < 2*target p-edge (target p) ∧
    if lower then t*p+j+interiorGap (target p) < target p
      else target p+interiorGap (target p) < t*p+j)

lemma sheet_interval (p t : ℕ) (b : Bool) : IntervalOn (· ∈ sheetPiece p t b) := by
  intro x y z h h' hx hz
  cases b <;> simp only [sheetPiece,mem_filter,mem_range,Bool.false_eq_true,ite_false,ite_true] at *
    <;> omega

variable {p : ℕ} [hp : Fact p.Prime]

lemma ite_parts (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (x : ℂ) (he : a ↔ b ∨ c) (hd : b → ¬ c) :
    (if a then x else 0) = (if b then x else 0) + (if c then x else 0) := by
  by_cases h : b
  · simp [he,h,hd h]
  · simp [he,h]

theorem kernel_two (t : ℕ) :
    kernelCoeff p t 1 =
      (∑ j ∈ sheetPiece p t true, I (target p) ((j:ℤ)+((t*p:ℕ):ℤ)-(target p:ℤ))) +
      (∑ j ∈ sheetPiece p t false, I (target p) ((j:ℤ)+((t*p:ℕ):ℤ)-(target p:ℤ))) := by
  change ker (sheet p t) 1 = _
  rw [ker_one _ (sheet_zero _),← range_to_zmod]
  simp only [sheetPiece,sum_filter,Bool.false_eq_true,ite_true,ite_false,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hz : (j:ZMod p) ≠ 0 ↔ 0 < j := by
    rw [ne_eq,← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hj']
    omega
  simp only [sheet,sheetAt,ZMod.val_natCast_of_lt hj',hz,totalGate,edge,← add_sub_assoc]
  apply ite_parts <;> omega

theorem kernel_bound (t : ℕ) :
    ‖kernelCoeff p t 1‖ ≤ 8 * logs (target p) := by
  have hh (b : Bool) :
      ‖∑ j ∈ sheetPiece p t b, I (target p) ((j:ℤ)+((t*p:ℕ):ℤ)-(target p:ℤ))‖ ≤
      4 * Real.log ((p:ℝ)+1) := by
    simp only [add_sub_assoc]
    exact interval_I_bound _ hp.out.pos (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2.1) (sheet_interval p t b) _
  have ht : (p:ℝ)+1 ≤ target p := by
    unfold target
    exact_mod_cast (show p+1 ≤ 2*p by have := hp.out.pos; omega)
  have he : Real.log ((p:ℝ)+1) ≤ logs (target p) :=
    (Real.log_le_log (by positivity) ht).trans (le_add_of_nonneg_left zero_le_one)
  rw [kernel_two]
  apply (norm_add_le _ _).trans
  linarith [hh true, hh false]

lemma denom_real (p : ℕ) [h : Fact p.Prime] :
    ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub h.out.one_lt.le,Nat.cast_one]

lemma prime_ge_two (p : ℕ) [h : Fact p.Prime] : (2:ℝ) ≤ p := by exact_mod_cast h.out.two_le

lemma target_real (p : ℕ) : (target p:ℝ) = 2 * (p:ℝ) := by simp [target]
lemma target_pos (p : ℕ) [h : Fact p.Prime] : 1 ≤ target p := by
  unfold target; have := h.out.pos; omega

theorem principalK_bound (t : ℕ) :
    ‖principalK p t‖ ≤ 32 * logs (target p) / (target p:ℝ) := by
  have hp2 := prime_ge_two p
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hpos' : 0 < (target p:ℝ) := by rw [target_real]; linarith
  have hL := logs_pos (target p)
  have he : ‖(p:ℂ)-2‖ = (p:ℝ)-2 := by
    rw [show (p:ℂ)-2 = (((p:ℝ)-2:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [principalK,norm_mul,norm_div,norm_pow,he,Complex.norm_natCast,denom_real]
  apply (mul_le_mul_of_nonneg_left (kernel_bound _)
    (div_nonneg (by linarith) (sq_nonneg ((p:ℝ)-1)))).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos hpos) hpos',target_real]
  have hx : ((p:ℝ)-2)*8*(2*p) ≤ 32*((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-1)]
  convert mul_le_mul_of_nonneg_right hx hL.le using 1 <;> ring

theorem sheet_bound (t : ℕ) (u : ZMod p) :
    ‖sheet p t u‖ ≤ B₂ (target p) * (4*((H (target p):ℝ)/(target p:ℝ))) := by
  unfold sheet sheetAt
  dsimp only
  split
  next h =>
    rw [complement_formula,ite_eq_right h.2.2,zero_sub,norm_neg]
    exact major_volume (target_pos p) _
  next => rw [norm_zero]; positivity

end B22V2
end
end UnitSheetBounds

/- Source unit FrozenReduction.lean -/
section UnitFrozenReduction
/- Exact end of the reduction. Each analytic input below is a hypothesis of an
   implication. Nothing declares the estimates themselves as axioms. -/
noncomputable section
namespace B22V2
open Finset B22Finite Filter
open scoped Classical

def lastBlock (p : ℕ) [Fact p.Prime] (β : Beta p) (γ : Gamma p) (S : Finset (X p)) :=
  block p β γ fun d i j c k l =>
    ∑ ν ∈ (univ.erase (1 : X p)) \ S, row p d i j k l ν ((univ.erase 1).erase ν) *
      kernelCoeff p (i+j+c) ν

def required (n p : ℕ) [Fact p.Prime] (e : ℝ) : Prop :=
  ∃ (β : Beta p) (γ : Gamma p) (S : Finset (X p)),
    (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ (target p) : ℝ) ∧
    (∀ c ∈ range 2, (∑ l, ‖γ c l‖) ≤ 3 + Real.log (2*p+1 : ℕ)) ∧
    ratioOK p β ∧ carryOK p γ ∧ independent (target p) = fullBlock p β γ ∧
    1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1/6 : ℝ) ∧ ‖lastBlock p β γ S‖ ≤ e*(n : ℝ)

theorem empty_value {p : ℕ} [Fact p.Prime] {β : Beta p} {γ : Gamma p}
    (hβ : ratioOK p β) (hγ : carryOK p γ) : lastBlock p β γ ∅ = projectedValue p := by
  simpa only [lastBlock,sdiff_empty,denseBlock] using projected_identity hβ hγ

def Sublinear (f : ∀ p : ℕ, [Fact p.Prime] → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, N ≤ 2*p →
    letI : Fact p.Prime := ⟨hp⟩
    ‖f p‖ ≤ e * (target p : ℝ)

theorem from_physical (h : Sublinear projectedValue) : FrozenV2Goal := by
  change ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2^k →
    n ∈ exceptional (2^k) → ∀ p : ℕ, ∀ hp : p.Prime, n = 2*p →
      letI : Fact p.Prime := ⟨hp⟩
      required n p e
  intro e he
  obtain ⟨N,hN⟩ := h e he
  refine ⟨max N 16,?_⟩
  intro k n hk hn p hp hn'
  subst n
  let _ : Fact p.Prime := ⟨hp⟩
  have hx : 2^k ≤ 2*p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
  apply with_empty (p := p) (by omega) (fun β γ S => ‖lastBlock p β γ S‖ ≤ e * (target p : ℝ))
  intro β γ hβ hγ
  rw [empty_value hβ hγ]
  exact hN p hp (by omega)

def independentPrime (p : ℕ) [Fact p.Prime] := independent (target p)

theorem from_three
    (hI : Sublinear independentPrime)
    (hP : Sublinear principal) (hR : Sublinear correction) : FrozenV2Goal := by
  apply from_physical
  intro e he
  have h3 : 0 < e/3 := by linarith
  obtain ⟨i,hi⟩ := hI _ h3
  obtain ⟨j,hj⟩ := hP _ h3
  obtain ⟨k,hk⟩ := hR _ h3
  refine ⟨max 16 (max i (max j k)),?_⟩
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  have h₁ : ‖independent (target p)‖ ≤ e/3 * (target p : ℝ) := hi p hp (by omega)
  have h₂ := hj p hp (by omega)
  have h₃ := hk p hp (by omega)
  rw [projection_formula (by omega)]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  linarith

end B22V2
end
end UnitFrozenReduction

/- Source unit FoldedPair.lean -/
section UnitFoldedPair
/- This is a sum of actual unstarred inputs. No arbitrary short phases survive. -/
noncomputable section
namespace B22V2
open Finset B22Mob
open scoped Classical

def pairTone (n : ℕ) (θ : ℝ) (P : ℕ → ℕ → Prop) : ℂ :=
  ∑ a ∈ pool n, ∑ b ∈ pool n, if P a.1 b.1 then
      ratio n a b * bare n a * bare n b * E (((a.1:ℝ)+b.1-n)*θ) else 0

def allTone (n : ℕ) (θ : ℝ) : ℂ := pairTone n θ (fun _ _ => True)

def strip (p t x y : ℕ) := t*p ≤ x+y ∧ x+y < (t+1)*p

def fullPrincipal (p : ℕ) [Fact p.Prime] :=
  ∑ t ∈ range 4, principalK p t * pairTone (target p) 0 (strip p t)

lemma pairTone_eq (n : ℕ) (θ : ℝ) (P : ℕ → ℕ → Prop) :
    pairTone n θ P = ∑ b ∈ pool n,
      leftSum n b θ (fun x => P x b.1) * bare n b * E (((b.1:ℝ)-n)*θ) := by
  unfold pairTone leftSum
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a.1 b.1
  · rw [ite_eq_left h,ite_eq_left h,
      show ((a.1:ℝ)+b.1-n)*θ = (a.1:ℝ)*θ+((b.1:ℝ)-n)*θ by ring,E_add]
    ring
  · simp [h]

theorem fullPrincipal_eq (p : ℕ) [hp : Fact p.Prime] :
    fullPrincipal p = ∑ a ∈ pool (target p), ∑ b ∈ pool (target p),
      if a.1+b.1 < 4*p then ratio (target p) a b * bare (target p) a * bare (target p) b *
        principalK p ((a.1+b.1)/p) else 0 := by
  simp only [fullPrincipal,pairTone,mul_sum,mul_zero,show E 0 = 1 by simp [E],mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have he (t : ℕ) : strip p t a.1 b.1 ↔ (a.1+b.1)/p = t := by
    rw [strip,← Nat.le_div_iff_mul_le hp.out.pos,← Nat.div_lt_iff_lt_mul hp.out.pos]
    omega
  simp only [he,mul_ite,mul_zero]
  simp [mem_range,Nat.div_lt_iff_lt_mul hp.out.pos,mul_comm]

end B22V2
end
end UnitFoldedPair

/- Source unit SmallErrors.lean -/
section UnitSmallErrors
/- Asymptotic bookkeeping with a single cutoff for every prime target. -/
noncomputable section
namespace B22V2
open Filter Topology Asymptotics B22Mob
open scoped Classical

def powError (k : ℕ) (a : ℝ) (n : ℕ) : ℝ := logs n ^ k / (n:ℝ) ^ a

lemma logs_tendsto : Tendsto logs atTop atTop :=
  tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma powError_limit (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (powError k a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := h.const_mul ((2:ℝ)^k)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with n
    have hl := logs_pos n
    unfold powError
    positivity
  · have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hh.eventually (eventually_ge_atTop 1)] with n hn
    change (1:ℝ) ≤ Real.log n at hn
    change (1+Real.log n)^k / (n:ℝ)^a ≤ 2^k * (Real.log n ^ (k:ℝ) / (n:ℝ)^a)
    rw [Real.rpow_natCast,← mul_div_assoc,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)

lemma target_tendsto : Tendsto target atTop atTop :=
  tendsto_atTop_mono (fun p => show p ≤ target p by unfold target; omega) tendsto_id

abbrev PrimeExpr := ∀ p : ℕ, [Fact p.Prime] → ℂ
def primeBound (f : PrimeExpr) (E : ℕ → ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ‖f p‖ ≤ (target p:ℝ) * E (target p)

theorem sublinear_of_bound {f : PrimeExpr} {E : ℕ → ℝ}
    (hb : primeBound f E) (he : Tendsto E atTop (𝓝 0)) : Sublinear f := by
  intro ε hε
  have hu := (he.comp target_tendsto).eventually (ge_mem_nhds hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.and hu)
  refine ⟨2*N,?_⟩
  intro p hp h
  obtain ⟨h₁,h₂⟩ := hN p (by omega)
  rw [mul_comm ε]
  exact (h₁ hp).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))

theorem Sublinear.add {f g : PrimeExpr} (a : Sublinear f) (b : Sublinear g) :
    Sublinear (fun p _ => f p + g p) := by
  intro ε hε
  obtain ⟨A,hA⟩ := a (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := b (ε/2) (by positivity)
  refine ⟨max A B,?_⟩
  intro p hp h
  have h₁ := hA p hp (by omega)
  have h₂ := hB p hp (by omega)
  apply (norm_add_le _ _).trans
  linarith

theorem Sublinear.of_diff {f g : PrimeExpr} (a : Sublinear g)
    (b : Sublinear (fun p _ => f p - g p)) : Sublinear f := by
  have h := b.add a
  simpa only [sub_add_cancel] using h


end B22V2
end
end UnitSmallErrors

end B22V3Proof
