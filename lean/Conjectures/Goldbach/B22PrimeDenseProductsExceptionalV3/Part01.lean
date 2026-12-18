import Mathlib

namespace B22V3Proof

/- Source unit FrozenGoals.lean -/
section UnitFrozenGoals
/- No local definitions or proofs imported. The first target replaces the
last inequality by S = ∅ and asks directly for all primes p ≥ 8.
The body of the second target is the original statement, byte for byte. -/
noncomputable section
def FrozenFiniteGoal : Prop := by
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
    ∀ p : ℕ, ∀ hp : p.Prime, 8 ≤ p →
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

def FrozenV2Goal : Prop := by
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
        ‖block β γ (fun d i j c k l =>
          ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) *
            kernelCoeff (i + j + c) ν)‖ ≤ e * (n : ℝ)
end
end UnitFrozenGoals

/- Source unit B22Finite.lean -/
section UnitB22Finite
/-!
# B22 v2. Finite identities only

Finite proofs for the accompanying local note. Includes both Fourier gate witnesses,
the divisor sieve, Jacobi normalization, the projected point-pair formula,
the phase examples, the imprimitive lifting identity and the target operator.
The theorem labelled_recovery handles both the full and projected character
sums on a fixed pair of halves, allowing repeated input labels.
Additional checks cover restricted degrees, Vaughan splitting, the varying cutoff,
the one- and two-step Gram bounds and the integer determinants of the resonance geometry.
Further sections cover the arithmetic of merging two prime labels, the support
separation and the divisibility and translation constraints on composed paths.
The final section checks the actual carry and the finite Fourier shift of (178).
No analytic asymptotic or complete project statement is asserted here.
Toolchain 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace B22Finite
noncomputable section
open Finset
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

abbrev X (p : ℕ) := DirichletCharacter ℂ p

def tr (f : ZMod p → ℂ) (χ : X p) : ℂ :=
  (∑ x : ZMod p, f x * χ⁻¹ x) / ((p - 1 : ℕ) : ℂ)

def ker (w : ZMod p → ℂ) (ν : X p) : ℂ :=
  ∑ z : ZMod p, w z * ν z

def syn (A : X p → ℂ) (x : ZMod p) : ℂ :=
  ∑ χ : X p, A χ * χ x

def rows (A B K : X p → ℂ) : ℂ :=
  ∑ ν : X p, (∑ χ : X p, A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹)) * K ν

def physical (f g w : ZMod p → ℂ) : ℂ :=
  ∑ x : ZMod p, ∑ y : ZMod p, f x * g y * w (x + y)

lemma denom_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.sub_ne_zero_of_lt hp.out.one_lt)

lemma orth {u : ZMod p} (hu : u ≠ 0) (x : ZMod p) :
    (∑ χ : X p, χ⁻¹ u * χ x) = if u = x then ((p - 1 : ℕ) : ℂ) else 0 := by
  simpa only [MulChar.inv_apply', Nat.totient_prime hp.out] using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr hu) x)

theorem inversion (f : ZMod p → ℂ) (hf : f 0 = 0) : syn (tr f) = f := by
  funext x
  unfold syn tr
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, mul_assoc]
  rw [sum_comm]
  have term (u : ZMod p) :
      (∑ χ : X p, f u * (χ⁻¹ u * χ x)) =
        if u = x then f u * ((p - 1 : ℕ) : ℂ) else 0 := by
    by_cases hu : u = 0
    · simp [hu,hf]
    rw [← mul_sum, orth hu]
    split <;> simp
  simp_rw [term]
  simp [denom_ne (p := p)]

lemma jacFiber (χ ψ : X p) (z : ZMod p) (hz : z ≠ 0) :
    (∑ x : ZMod p, χ x * ψ (z - x)) = jacobiSum χ ψ * (χ * ψ) z := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ z hz) (fun x => χ x * ψ (z - x))]
  rw [jacobiSum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change χ (z * x) * ψ (z - z * x) = χ x * ψ (1 - x) * (χ * ψ) z
  rw [← mul_one_sub, map_mul, map_mul, MulChar.mul_apply]
  ring

lemma pairChars (χ ψ : X p) (w : ZMod p → ℂ) (hw : w 0 = 0) :
    physical (⇑χ) (⇑ψ) w = jacobiSum χ ψ * ker w (χ * ψ) := by
  have changeY (x : ZMod p) :
      (∑ y : ZMod p, χ x * ψ y * w (x + y)) =
      ∑ z : ZMod p, χ x * ψ (z - x) * w z := by
    rw [← (Equiv.subRight x).sum_comp (fun y => χ x * ψ y * w (x + y))]
    simp [Equiv.subRight]
  unfold physical ker
  simp_rw [changeY]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · simp [hz,hw]
  rw [← sum_mul, jacFiber χ ψ z hz]
  ring

lemma rows_expanded (A B K : X p → ℂ) :
    rows A B K =
      ∑ χ : X p, ∑ ψ : X p, A χ * B ψ * jacobiSum χ ψ * K (χ * ψ) := by
  unfold rows
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight χ)
    (fun ν => A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹) * K ν)]
  simp [mul_comm χ, Equiv.mulRight]

private lemma switch4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]

theorem synth_rows (A B : X p → ℂ) (w : ZMod p → ℂ) (hw : w 0 = 0) :
    rows A B (ker w) = physical (syn A) (syn B) w := by
  rw [rows_expanded]
  simp_rw [mul_assoc (A _ * B _), ← pairChars _ _ w hw]
  unfold physical syn
  simp only [mul_sum, sum_mul]
  rw [switch4]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_
  ring

/-- The untrimmed row sum. The vanishing at zero includes the principal character convention. -/
theorem full_recovery (f g w : ZMod p → ℂ)
    (hf : f 0 = 0) (hg : g 0 = 0) (hw : w 0 = 0) :
    rows (tr f) (tr g) (ker w) = physical f g w := by
  rw [synth_rows _ _ _ hw, inversion f hf, inversion g hg]

/- Projection of the kernel and removal of the two input means. -/

def cut (D : Finset (X p)) (A : X p → ℂ) (χ : X p) : ℂ :=
  if χ ∈ D then A χ else 0

def off (A : X p → ℂ) (χ : X p) : ℂ :=
  if χ = 1 then 0 else A χ

def wproj (D : Finset (X p)) (w : ZMod p → ℂ) (z : ZMod p) : ℂ :=
  (∑ ν ∈ D, ker w ν * ν⁻¹ z) / ((p - 1 : ℕ) : ℂ)

def center (f : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  f x - tr f 1 * (1 : X p) x

def dense (D : Finset (X p)) (A B K : X p → ℂ) : ℂ :=
  ∑ ν ∈ D, (∑ χ ∈ (univ.erase (1 : X p)).erase ν,
    A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹)) * K ν

lemma orthK (ν η : X p) :
    (∑ z : ZMod p, η⁻¹ z * ν z) = if η = ν then ((p - 1 : ℕ) : ℂ) else 0 := by
  simp only [← MulChar.mul_apply]
  by_cases he : η = ν
  · rw [ite_eq_left he, he, inv_mul_cancel, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  · rw [ite_eq_right he]
    exact MulChar.sum_eq_zero_of_ne_one (mt inv_mul_eq_one.mp he)

lemma ker_wproj (D : Finset (X p)) (w : ZMod p → ℂ) :
    ker (wproj D w) = cut D (ker w) := by
  funext ν
  unfold ker wproj cut
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, mul_assoc]
  rw [sum_comm]
  have step (η : X p) :
      (∑ z : ZMod p, ker w η * (η⁻¹ z * ν z)) =
      if η = ν then ker w η * ((p - 1 : ℕ) : ℂ) else 0 := by
    rw [← mul_sum, orthK]
    split <;> simp
  simp_rw [step]
  simp [denom_ne (p := p),ite_div,ker]

lemma center_synth (f : ZMod p → ℂ) (hf : f 0 = 0) :
    syn (off (tr f)) = center f := by
  funext x
  have h (χ : X p) : off (tr f) χ * χ x =
      tr f χ * χ x - (if χ = 1 then tr f 1 * (1 : X p) x else 0) := by
    by_cases hχ : χ = 1 <;> simp [off, hχ]
  unfold syn center
  simp_rw [h, sum_sub_distrib]
  have h' := congrFun (inversion f hf) x
  unfold syn at h'
  rw [h']
  simp

lemma erase_pair (ν : X p) (A B J : X p → ℂ) :
    (∑ χ : X p, off A χ * off B (ν * χ⁻¹) * J χ) =
      ∑ χ ∈ (univ.erase (1 : X p)).erase ν, A χ * B (ν * χ⁻¹) * J χ := by
  have step (χ : X p) :
      off A χ * off B (ν * χ⁻¹) * J χ =
        if χ ≠ 1 ∧ χ ≠ ν then A χ * B (ν * χ⁻¹) * J χ else 0 := by
    by_cases h1 : χ = 1
    · simp [h1,off]
    by_cases h2 : χ = ν
    · simp [h2,off]
    have hn : ν * χ⁻¹ ≠ 1 := by simpa [mul_inv_eq_one] using Ne.symm h2
    simp [h1,h2,hn,off]
  simp_rw [step]
  rw [← sum_filter]
  congr 1
  ext χ
  simp [and_comm]

lemma rows_cut (D : Finset (X p)) (A B K : X p → ℂ) :
    rows (off A) (off B) (cut D K) = dense D A B K := by
  unfold rows dense cut
  simp_rw [show ∀ ν : X p, (∑ χ : X p,
    off A χ * off B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹)) =
    (∑ χ ∈ (univ.erase (1 : X p)).erase ν, A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹))
    from fun ν => erase_pair ν A B (fun χ => jacobiSum χ (ν * χ⁻¹))]
  simp only [mul_ite, mul_zero, ← sum_filter]
  simp

/-- The exact projected scalar, with one arbitrary common output set D. -/
theorem projected_recovery (D : Finset (X p)) (f g w : ZMod p → ℂ)
    (hf : f 0 = 0) (hg : g 0 = 0) :
    dense D (tr f) (tr g) (ker w) = physical (center f) (center g) (wproj D w) := by
  have h0 : wproj D w 0 = 0 := by
    unfold wproj
    rw [sum_eq_zero (fun ν _ => by rw [MulChar.map_zero, mul_zero]), zero_div]
  rw [← rows_cut, ← ker_wproj, synth_rows _ _ _ h0,
      center_synth f hf, center_synth g hg]

/- Gauss phases and the unnormalised group convolution. -/
def ph (χ : X p) : ℂ := gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ)

lemma root_ne : (Real.sqrt p : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'

lemma card_ne : ((Fintype.card (ZMod p) : ℕ) : ℂ) ≠ 0 := by
  rw [ZMod.card]
  exact_mod_cast hp.out.ne_zero

lemma gauss_abs {χ : X p} (hχ : χ ≠ 1) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p := by
  have h := gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p)
  rw [← star_gaussSum_eq, ZMod.card] at h
  have hh := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul,norm_star,Complex.norm_natCast,← sq] at hh
  rw [← hh,Real.sqrt_sq (norm_nonneg _)]

theorem ph_abs {χ : X p} (hχ : χ ≠ 1) : ‖ph χ‖ = 1 := by
  rw [ph,norm_div,gauss_abs hχ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_self (Complex.ofReal_ne_zero.mp (root_ne (p := p)))

lemma jac_ph {χ ψ : X p} (hν : χ*ψ ≠ 1) :
    jacobiSum χ ψ = (Real.sqrt p : ℂ) * ph χ * ph ψ / ph (χ*ψ) := by
  have h := gaussSum_ne_zero_of_nontrivial card_ne hν (ZMod.isPrimitive_stdAddChar p)
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum card_ne hν
    (ZMod.isPrimitive_stdAddChar p)]
  unfold ph
  have h' := root_ne (p := p)
  field_simp

def twist (A : X p → ℂ) (χ : X p) : ℂ := off A χ * ph χ

def conv (A B : X p → ℂ) (ν : X p) : ℂ :=
  ∑ χ : X p, A χ * B (ν * χ⁻¹)

/-- Formula (9), with no extra factor of the order of the character group. -/
theorem dense_conv (D : Finset (X p)) (hD : 1 ∉ D) (A B K : X p → ℂ) :
    dense D A B K =
    (Real.sqrt p : ℂ) * ∑ ν ∈ D, (K ν / ph ν) * conv (twist A) (twist B) ν := by
  unfold dense conv
  rw [mul_sum]
  refine sum_congr rfl fun ν hν => ?_
  have hn : ν ≠ 1 := by intro e; exact hD (e ▸ hν)
  rw [← erase_pair ν A B (fun χ => jacobiSum χ (ν * χ⁻¹)), sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  have he : χ * (ν * χ⁻¹) = ν := by rw [mul_left_comm,mul_inv_cancel,mul_one]
  have hx : χ * (ν * χ⁻¹) ≠ 1 := by rwa [he]
  rw [jac_ph hx,he]
  unfold twist
  ring

/- The factors in the two Parseval formulae. -/
lemma norm_as_mul (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [Complex.ofReal_pow, mul_comm]
  exact (Complex.mul_conj' z).symm

lemma parseval_syn (A : X p → ℂ) :
    ∑ x : ZMod p, ‖syn A x‖^2 =
      ((p - 1 : ℕ) : ℝ) * ∑ χ : X p, ‖A χ‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [norm_as_mul]
  have h (x : ZMod p) : star (syn A x) * syn A x =
      ∑ η : X p, ∑ ν : X p, (star (A η) * A ν) * (η⁻¹ x * ν x) := by
    unfold syn
    rw [star_sum, sum_mul]
    refine sum_congr rfl fun η _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [star_mul,MulChar.star_apply']
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun η _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, orthK]
  simp [mul_comm]

theorem parseval_left (f : ZMod p → ℂ) (hf : f 0 = 0) :
    (∑ χ : X p, ‖tr f χ‖^2) =
      (∑ x : ZMod p, ‖f x‖^2) / ((p - 1 : ℕ) : ℝ) := by
  have h := parseval_syn (tr f)
  rw [inversion f hf] at h
  have hn : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  rw [eq_div_iff hn, mul_comm]
  exact h.symm

theorem parseval_kernel (w : ZMod p → ℂ) (hw : w 0 = 0) :
    (∑ ν : X p, ‖ker w ν‖^2) =
      ((p - 1 : ℕ) : ℝ) * ∑ x : ZMod p, ‖w x‖^2 := by
  have h := parseval_left w hw
  have step (ν : X p) : tr w ν = ker w ν⁻¹ / ((p - 1 : ℕ) : ℂ) := rfl
  have hn : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  simp_rw [step, norm_div,Complex.norm_natCast,div_pow] at h
  rw [← sum_div] at h
  have hinv : (∑ ν : X p, ‖ker w ν⁻¹‖^2) = ∑ ν : X p, ‖ker w ν‖^2 :=
    Equiv.sum_comp (Equiv.inv (X p)) (fun ν => ‖ker w ν‖^2)
  rw [hinv] at h
  field_simp at h
  simpa [mul_comm] using h

/- Additive Parseval over an arbitrary positive modulus. -/
section Composite
variable {q : ℕ} [NeZero q]

def af (f : ZMod q → ℂ) (k : ZMod q) : ℂ :=
  ∑ x : ZMod q, f x * ZMod.stdAddChar (k * x)

lemma ortha (t : ZMod q) :
    (∑ k : ZMod q, ZMod.stdAddChar (t * k)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

lemma af_parseval (f : ZMod q → ℂ) :
    (∑ t : ZMod q, ‖af f t‖^2) = (q : ℝ) * ∑ x : ZMod q, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [norm_as_mul]
  have step (t : ZMod q) : star (af f t) * af f t =
      ∑ x : ZMod q, ∑ y : ZMod q, star (f x) * f y * ZMod.stdAddChar ((y-x)*t) := by
    unfold af
    rw [star_sum,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [star_mul, show (y-x)*t = -(t*x)+t*y by ring, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, starRingEnd_apply]
    ring
  simp_rw [step]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,ortha, sub_eq_zero]
  simp [mul_comm]

/-- Multiplication by two has kernel of size at most two, also for even composite q. -/
lemma double_ker {v : ZMod q} (hv : 2 * v = 0) :
    v = 0 ∨ v = (↑(q / 2) : ZMod q) := by
  have h : (↑(2*v.val) : ZMod q) = 0 := by simpa using hv
  obtain ⟨b,hb⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hb' : b < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [← hb]
    have hv' := v.val_lt
    omega
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · left
    rw [Nat.mul_zero] at hb
    have hv' : v.val = 0 := by omega
    simpa [hv'] using (ZMod.natCast_zmod_val v).symm
  · right
    rw [Nat.mul_one] at hb
    have hv' : v.val = q/2 := by omega
    nth_rw 1 [← ZMod.natCast_zmod_val v]
    rw [hv']

lemma double_fiber (a : ZMod q) (ha : IsUnit a) (z : ZMod q) :
    (univ.filter (fun v : ZMod q => a * 2 * v = z)).card ≤ 2 := by
  by_cases h : ∃ x : ZMod q, a * 2 * x = z
  · obtain ⟨x,hx⟩ := h
    have sub : (univ.filter (fun v : ZMod q => a * 2 * v = z)) ⊆
        ({x, (↑(q/2) : ZMod q) + x} : Finset (ZMod q)) := by
      intro v hv
      have e := (mem_filter.mp hv).2
      have hz : 2 * (v-x) = 0 := by
        rw [mul_sub]
        apply sub_eq_zero.mpr
        apply ha.mul_left_cancel
        rwa [← mul_assoc, ← mul_assoc, hx]
      rcases double_ker hz with h0|h1
      · simp [sub_eq_zero.mp h0]
      · simp [sub_eq_iff_eq_add.mp h1]
    refine (card_le_card sub).trans ?_
    exact (card_insert_le _ _).trans (by simp)
  · push Not at h
    simp [h]

lemma double_sum (a : ZMod q) (ha : IsUnit a) (F : ZMod q → ℝ) (h : ∀ z, 0 ≤ F z) :
    (∑ v : ZMod q, F (a * 2 * v)) ≤ 2 * ∑ z : ZMod q, F z := by
  calc
    _ = ∑ v : ZMod q, ∑ z : ZMod q, if a * 2 * v = z then F z else 0 := by simp
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast double_fiber a ha z) (h z)

lemma af_shift (χ : X q) (b : ZMod q) (v : ZMod q) (hv : IsUnit v) :
    χ v * af (⇑χ) (b*v) = af (⇑χ) b := by
  simp only [af, mul_sum, ← mul_assoc, ← map_mul]
  exact Fintype.sum_bijective _ hv.unit.mulLeft_bijective _ _ fun x => by
    simp only [IsUnit.unit_spec,mul_assoc]

/-- A conductor-free estimate for the numerator in (51), valid for every character. -/
theorem target_gauss_sq (χ : X q) (a : ZMod q) (ha : IsUnit a) :
    ‖af (⇑χ) (a * 2)‖ ^ 2 ≤ 2 * (q : ℝ) := by
  have pos : 0 < ∑ v : ZMod q, ‖χ v‖^2 := by
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,by simp⟩
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ v : ZMod q, ‖af (⇑χ) (a * 2)‖ ^ 2 * ‖χ v‖ ^ 2 := mul_sum _ _ _
    _ ≤ ∑ v : ZMod q, ‖af (⇑χ) (a * 2 * v)‖ ^ 2 := by
      refine sum_le_sum fun v _ => ?_
      by_cases h : IsUnit v
      · have hnorm : ‖χ v‖ = 1 := χ.unit_norm_eq_one h.unit
        have eq := congrArg (fun z : ℂ => ‖z‖) (af_shift χ (a*2) v h)
        simp only [norm_mul,hnorm,one_mul] at eq
        simp [eq,hnorm]
      · rw [χ.map_nonunit h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
        exact sq_nonneg _
    _ ≤ 2 * ∑ z : ZMod q, ‖af (⇑χ) z‖ ^ 2 :=
      double_sum a ha (fun z => ‖af (⇑χ) z‖ ^ 2) (fun _ => sq_nonneg _)
    _ = _ := by rw [af_parseval,mul_assoc]

theorem target_gauss_prime (χ : X q) (hqp : q < p) :
    ‖af (⇑χ) (-(↑(2*p) : ZMod q))‖ ^ 2 ≤ 2 * (q : ℝ) := by
  have h : IsUnit (p : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, hp.out.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (NeZero.pos _) hqp
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm,← neg_mul]
  exact target_gauss_sq χ _ h.neg

end Composite

/- Phase obstruction, with positive additive characters.
   In (21) one uses our r = -1 and s = ±1. -/
def tone (r x : ZMod p) : ℂ := ZMod.stdAddChar (r*x)
def test (r x : ZMod p) : ℂ :=
  tone r x + (((p-1 : ℕ) : ℂ))⁻¹ -
    (if x = 0 then 1 + (((p-1 : ℕ) : ℂ))⁻¹ else 0)

lemma test_zero (r : ZMod p) : test r 0 = 0 := by
  simp [test,tone,AddChar.map_zero_eq_one]

lemma test_sum {r : ZMod p} (hr : r ≠ 0) : ∑ x, test r x = 0 := by
  simp only [test,tone,sum_sub_distrib,sum_add_distrib,ortha,ite_eq_right hr,
    zero_add,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  have hn := denom_ne (p := p)
  have he : (p : ℂ) = ((p-1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one, sub_add_cancel]
  rw [he, add_mul, mul_inv_cancel₀ hn, one_mul, sub_self]

lemma ker_one (w : ZMod p → ℂ) (hw : w 0 = 0) :
    ker w 1 = ∑ x, w x := by
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x = 0
  · simp [e,hw]
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr e),mul_one]

lemma center_test {r : ZMod p} (hr : r ≠ 0) : center (test r) = test r := by
  have ht : tr (test r) 1 = 0 := by
    unfold tr
    rw [inv_one, ← show ker (test r) 1 = ∑ x, test r x * (1 : X p) x from rfl,
      ker_one _ (test_zero _),test_sum hr,zero_div]
  funext x
  simp [center,ht]

lemma test_norm_neg (r x : ZMod p) : ‖test (-r) x‖ = ‖test r x‖ := by
  have h : test (-r) x = star (test r x) := by
    by_cases hx : x = 0
    · simp [hx,test_zero]
    simp only [test,tone,neg_mul,AddChar.map_neg_eq_conj,starRingEnd_apply,
      ite_eq_right hx,sub_zero,star_add,star_inv₀,star_natCast]
  rw [h,norm_star]

lemma tr_test_neg (r : ZMod p) (χ : X p) :
    tr (test (-r)) χ = χ⁻¹ (-1) * tr (test r) χ := by
  have h (x : ZMod p) : test (-r) (-x) = test r x := by
    simp [test,tone]
  unfold tr
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => test (-r) x * χ⁻¹ x),
      ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.neg_apply,h]
  rw [show -x = -1*x by ring, map_mul]
  ring

theorem tr_test_norm_neg (r : ZMod p) (χ : X p) :
    ‖tr (test (-r)) χ‖ = ‖tr (test r) χ‖ := by
  rw [tr_test_neg,norm_mul,DirichletCharacter.norm_neg_one,one_mul]

lemma phys_symm (f g w : ZMod p → ℂ) : physical f g w = physical g f w := by
  unfold physical
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [mul_comm (f x),add_comm]

lemma phys_test_left (r : ZMod p) (g w : ZMod p → ℂ) (h : ∑ x, w x = 0) :
    physical (test r) g w = physical (tone r) g w -
      (1+(((p-1 : ℕ) : ℂ))⁻¹) * ∑ y, g y * w y := by
  let c := (((p-1 : ℕ) : ℂ))⁻¹
  have he (x y : ZMod p) : test r x * g y * w (x+y) =
      tone r x * g y * w (x+y) + c * g y * w (x+y) -
      (if x = 0 then (1+c)*g y*w y else 0) := by
    unfold test
    split <;> simp_all only [zero_add, sub_zero, add_mul, sub_mul, c]
  have hw (y : ZMod p) : (∑ x, w (x+y)) = 0 := by
    exact (Equiv.sum_comp (Equiv.addRight y) w).trans h
  unfold physical
  simp_rw [he, sum_sub_distrib, sum_add_distrib]
  have drop : (∑ x : ZMod p, ∑ y, c * g y * w (x+y)) = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum,hw,mul_zero,sum_const_zero]
  rw [drop,add_zero]
  congr 1
  rw [sum_comm]
  simp [c,mul_sum,mul_assoc]

lemma phys_tones (r s : ZMod p) (w : ZMod p → ℂ) :
    physical (tone r) (tone s) w =
    (if r = s then (p : ℂ) else 0) * af w s := by
  have he (x : ZMod p) :
      (∑ y, tone r x * tone s y * w (x+y)) = tone (r-s) x * af w s := by
    rw [← (Equiv.subRight x).sum_comp (fun y => tone r x * tone s y * w (x+y))]
    unfold af
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [tone,Equiv.subRight_apply,add_sub_cancel]
    rw [← AddChar.map_add_eq_mul, show r*x+s*(z-x)=(r-s)*x+s*z by ring,
      AddChar.map_add_eq_mul]
    ring
  unfold physical
  simp_rw [he]
  rw [← sum_mul]
  simp [tone,ortha,sub_eq_zero]

theorem phase_test (r s : ZMod p) (w : ZMod p → ℂ) (hw : w 0 = 0) (h : ∑ x, w x = 0) :
    physical (test r) (test s) w =
      (if r = s then (p : ℂ) else 0) * af w s -
      (1+(((p-1 : ℕ) : ℂ))⁻¹) * (af w r + af w s) := by
  let c := (((p-1 : ℕ) : ℂ))⁻¹
  have ht : (∑ y, test s y * w y) = af w s := by
    unfold test
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    rw [← mul_sum,h,mul_zero,add_zero]
    have hd : (∑ y : ZMod p, (if y = 0 then 1+c else 0) * w y) = 0 := by
      simp [ite_mul,hw]
    rw [hd,sub_zero]
    exact sum_congr rfl fun y _ => mul_comm _ _
  have hr : (∑ y, tone r y * w y) = af w r := sum_congr rfl fun y _ => mul_comm _ _
  rw [phys_test_left r _ w h, phys_symm, phys_test_left s _ w h, phys_symm,
      phys_tones,ht,hr]
  ring

/-- Full projected formula underlying both lines of (21). -/
theorem phase_test_dense (D : Finset (X p)) (hD : 1 ∉ D)
    {r s : ZMod p} (hr : r ≠ 0) (hs : s ≠ 0) (w : ZMod p → ℂ) :
    dense D (tr (test r)) (tr (test s)) (ker w) =
     (if r = s then (p : ℂ) else 0) * af (wproj D w) s -
      (1+(((p-1 : ℕ) : ℂ))⁻¹) * (af (wproj D w) r + af (wproj D w) s) := by
  have h0 : wproj D w 0 = 0 := by
    unfold wproj
    rw [sum_eq_zero (fun ν _ => by rw [MulChar.map_zero, mul_zero]), zero_div]
  have h : ∑ x, wproj D w x = 0 := by
    rw [← ker_one _ h0, ker_wproj,cut,ite_eq_right hD]
  rw [projected_recovery D _ _ w (test_zero _) (test_zero _),
      center_test hr,center_test hs,phase_test _ _ _ h0 h]

/- A finite formulation of the small submatrix argument in Section 6.6. -/
section Sparse
variable {q : ℕ} [NeZero q]

lemma sparse_cauchy {ι : Type} (D : Finset ι) (s m : ι → ℂ) (C : ℝ)
    (h : ∀ j ∈ D, ‖m j‖^2 ≤ C) :
    ‖∑ j ∈ D, s j * m j‖^2 ≤ (∑ j ∈ D, ‖s j‖^2) * (D.card*C) := by
  calc
    _ ≤ (∑ j ∈ D, ‖s j * m j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ j ∈ D, ‖s j‖ * ‖m j‖)^2 := by simp only [norm_mul]
    _ ≤ (∑ j ∈ D, ‖s j‖^2) * (∑ j ∈ D, ‖m j‖^2) :=
      sum_mul_sq_le_sq_mul_sq D (fun j => ‖s j‖) (fun j => ‖m j‖)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
      exact (sum_le_sum h).trans (by simp)

lemma sparse_rect {ι : Type} (A B : Finset ι) (s t : ι → ℂ) (M : ι → ι → ℂ)
    (C : ℝ) (h : ∀ i j, ‖M i j‖^2 ≤ C) :
    ‖∑ χ ∈ A, ∑ ψ ∈ B, s χ * t ψ * M χ ψ‖^2 ≤
      ((∑ χ ∈ A, ‖s χ‖^2) * ∑ ψ ∈ B, ‖t ψ‖^2) *
        ((A.card : ℝ) * B.card * C) := by
  have hm := sparse_cauchy (A ×ˢ B) (fun r => s r.1 * t r.2)
    (fun r => M r.1 r.2) C (fun r _ => h r.1 r.2)
  have hh : (∑ r ∈ A ×ˢ B, ‖s r.1 * t r.2‖ ^ 2) =
      (∑ χ ∈ A, ‖s χ‖^2) * ∑ ψ ∈ B, ‖t ψ‖^2 := by
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun ψ _ => by rw [norm_mul,mul_pow]
  rw [hh, sum_product, card_product, Nat.cast_mul] at hm
  exact hm

/-- Before division by φ(q). A and B may be different and may be empty. -/
theorem target_sparse_sq (hqp : q < p) (A B : Finset (X q)) (s t : X q → ℂ) :
    ‖∑ χ ∈ A, ∑ ψ ∈ B, s χ * t ψ * af (⇑(χ*ψ)) (-(↑(2*p) : ZMod q))‖^2 ≤
      ((∑ χ ∈ A, ‖s χ‖^2) * ∑ ψ ∈ B, ‖t ψ‖^2) *
        ((A.card : ℝ) * B.card * (2*(q : ℝ))) :=
  sparse_rect A B s t (fun χ ψ => af (⇑(χ*ψ)) (-(↑(2*p) : ZMod q))) (2*(q : ℝ))
    (fun χ ψ => target_gauss_prime (χ*ψ) hqp)

/-- Fourier synthesis for a cyclic gate. The coefficient includes the denominator. -/
def cyclicCoeff (f : ZMod q → ℂ) (k : ZMod q) : ℂ :=
  (∑ t : ZMod q, f t * ZMod.stdAddChar (-(k*t))) / (q : ℂ)

theorem cyclic_recovery (f : ZMod q → ℂ) (x : ZMod q) :
    (∑ k : ZMod q, cyclicCoeff f k * ZMod.stdAddChar (k*x)) = f x := by
  unfold cyclicCoeff
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div,mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have step (t : ZMod q) :
      (∑ k : ZMod q, f t * ZMod.stdAddChar (-(k*t)+k*x)) =
        if x = t then f t * (q : ℂ) else 0 := by
    simp_rw [show ∀ k : ZMod q, -(k*t)+k*x = (x-t)*k from fun k => by ring]
    rw [← mul_sum, ortha]
    simp [sub_eq_zero,mul_ite]
  simp_rw [step]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp [hq]

/-- The sign of the second phase selects difference versus sum. -/
theorem cyclic_difference (f : ZMod q → ℂ) (x y : ZMod q) :
    (∑ k : ZMod q, cyclicCoeff f k * ZMod.stdAddChar (k*x) *
      ZMod.stdAddChar (-(k*y))) = f (x-y) := by
  simpa only [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,mul_assoc,mul_neg,mul_add]
    using cyclic_recovery f (x-y)

theorem cyclic_sum (f : ZMod q → ℂ) (x y : ZMod q) :
    (∑ k : ZMod q, cyclicCoeff f k * ZMod.stdAddChar (k*x) *
      ZMod.stdAddChar (k*y)) = f (x+y) := by
  simpa only [mul_add,AddChar.map_add_eq_mul,mul_assoc] using cyclic_recovery f (x+y)

end Sparse

/- Fourier coordinates on the reduced numerators, including non-prime q. -/
section Numerators
variable {q : ℕ} [NeZero q]

def uAn (f : ZMod q → ℂ) (χ : X q) : ℂ :=
  (∑ x : ZMod q, f x * χ⁻¹ x) / (Real.sqrt q.totient : ℂ)

def uSyn (s : X q → ℂ) (x : ZMod q) : ℂ :=
  (∑ χ : X q, s χ * χ x) / (Real.sqrt q.totient : ℂ)

lemma phi_ne : (q.totient : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'

omit [NeZero q] in
lemma rootphi : (Real.sqrt q.totient : ℂ) * (Real.sqrt q.totient : ℂ) =
    (q.totient : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

lemma uorth (x y : ZMod q) (hx : IsUnit x) :
    (∑ χ : X q, χ⁻¹ x * χ y) = if x = y then (q.totient : ℂ) else 0 := by
  have h (χ : X q) : χ⁻¹ x = χ x⁻¹ := by
    rw [MulChar.inv_apply, ← hx.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]
  simp only [h]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y

theorem u_recover (f : ZMod q → ℂ) (x : ZMod q) :
    uSyn (uAn f) x = if IsUnit x then f x else 0 := by
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx]
    unfold uSyn uAn
    simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, mul_assoc, div_div, rootphi]
    rw [sum_comm]
    have term (v : ZMod q) : (∑ χ : X q, f v * (χ⁻¹ v * χ x)) =
        if v = x then f v * (q.totient : ℂ) else 0 := by
      by_cases hv : IsUnit v
      · rw [← mul_sum, uorth v x hv]
        split <;> simp
      · have hne : v ≠ x := fun h => hv (h.symm ▸ hx)
        simp [hne,MulChar.map_nonunit _ hv]
    simp_rw [term]
    have hc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    simp [hc]
  · simp [hx,uSyn,MulChar.map_nonunit _ hx]

lemma uchar_orth (ν η : X q) :
    (∑ z : ZMod q, η⁻¹ z * ν z) = if η = ν then (q.totient : ℂ) else 0 := by
  simp only [← MulChar.mul_apply]
  by_cases he : η = ν
  · rw [ite_eq_left he, he, inv_mul_cancel, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient]
  · rw [ite_eq_right he]
    exact MulChar.sum_eq_zero_of_ne_one (mt inv_mul_eq_one.mp he)

theorem u_norm (s : X q → ℂ) :
    ∑ x : ZMod q, ‖uSyn s x‖^2 = ∑ χ : X q, ‖s χ‖^2 := by
  have hraw : (∑ x : ZMod q, ‖∑ χ : X q, s χ * χ x‖^2) =
      (q.totient : ℝ) * ∑ χ : X q, ‖s χ‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
    simp_rw [norm_as_mul]
    have h (x : ZMod q) : star (∑ χ : X q, s χ * χ x) * (∑ χ : X q, s χ * χ x) =
        ∑ η : X q, ∑ ν : X q, (star (s η) * s ν) * (η⁻¹ x * ν x) := by
      rw [star_sum,sum_mul]
      refine sum_congr rfl fun η _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun ν _ => ?_
      rw [star_mul,MulChar.star_apply']
      ring
    simp_rw [h]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun η _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum,uchar_orth]
    simp [mul_comm]
  simp only [uSyn,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _), ← sum_div, hraw]
  exact mul_div_cancel_left₀ _ phi_ne

theorem u_energy (f : ZMod q → ℂ) :
    ∑ χ : X q, ‖uAn f χ‖^2 = ∑ x : ZMod q, if IsUnit x then ‖f x‖^2 else 0 := by
  rw [← u_norm]
  refine sum_congr rfl fun x _ => ?_
  rw [u_recover]
  split <;> simp

/-- Equality (50). The second transform uses exactly the same phase convention as the first. -/
def targetForm (s t : X q → ℂ) (b : ZMod q) : ℂ :=
  (∑ χ : X q, ∑ ψ : X q, s χ * t ψ * af (⇑(χ*ψ)) b) / (q.totient : ℂ)

theorem target_expand (s t : X q → ℂ) (b : ZMod q) :
    targetForm s t b = ∑ x : ZMod q, uSyn s x * uSyn t x * ZMod.stdAddChar (b*x) := by
  unfold targetForm uSyn af
  simp only [div_mul_div_comm, rootphi]
  simp only [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [sum_mul,mul_sum]
  rw [sum_comm, sum_comm (f := fun x ψ => ∑ χ, s χ * χ x * (t ψ * ψ x) * ZMod.stdAddChar (b*x))]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun χ _ => ?_
  rw [MulChar.mul_apply]
  ring

theorem target_recovery (f g : ZMod q → ℂ) (b : ZMod q) :
    targetForm (uAn f) (uAn g) b =
    ∑ x : ZMod q, if IsUnit x then f x * g x * ZMod.stdAddChar (b*x) else 0 := by
  rw [target_expand]
  refine sum_congr rfl fun x _ => ?_
  rw [u_recover,u_recover]
  split <;> simp

theorem target_contraction (s t : X q → ℂ) (b : ZMod q) :
    ‖targetForm s t b‖ ^ 2 ≤ (∑ χ, ‖s χ‖^2) * ∑ ψ, ‖t ψ‖^2 := by
  rw [target_expand, ← u_norm s, ← u_norm t]
  calc
    _ ≤ (∑ x, ‖uSyn s x * uSyn t x * ZMod.stdAddChar (b*x)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ x, ‖uSyn s x‖ * ‖uSyn t x‖)^2 := by
      simp [ZMod.stdAddChar_apply]
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq univ (fun x => ‖uSyn s x‖) (fun x => ‖uSyn t x‖)

end Numerators

/- The integer scale labels and the strict ratio cut in Section 2.2. -/
section Labels

def lbl (q a : ℕ) : ℤ := ⌊8 * (q : ℝ)^2 * Real.log (a : ℝ)⌋

theorem label_order {q a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcq : c ≤ q) (hbq : b ≤ q) (h : a*d < c*b) :
    lbl q a - lbl q b + 6 < lbl q c - lbl q d := by
  have step : (a : ℝ)*d + 1 ≤ (c : ℝ)*b := by exact_mod_cast Nat.succ_le_of_lt h
  have prodpos : 0 < (c : ℝ)*b := by positivity
  have gp : (1 : ℝ) ≤ (c : ℝ)*b *
      (Real.log c + Real.log b - (Real.log a + Real.log d)) := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ)*d)/((c : ℝ)*b) by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hh
    have hm := mul_le_mul_of_nonneg_left hh prodpos.le
    rw [mul_sub (c := (1 : ℝ)), mul_div_cancel₀ _ prodpos.ne'] at hm
    linarith only [hm,step]
  have gpos : 0 < Real.log c + Real.log b - (Real.log a + Real.log d) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le gp) prodpos.le
  have hq : (c : ℝ)*b ≤ (q : ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hcq hbq
  have big := gp.trans (mul_le_mul_of_nonneg_right hq gpos.le)
  have lb (k : ℕ) : (lbl q k : ℝ) ≤ 8 * (q : ℝ)^2 * Real.log (k : ℝ) :=
    Int.floor_le _
  have ub (k : ℕ) : 8 * (q : ℝ)^2 * Real.log (k : ℝ) < (lbl q k : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hr : (lbl q a : ℝ) - lbl q b + 6 < (lbl q c : ℝ) - lbl q d := by
    linarith only [big,lb a,ub b,ub c,lb d]
  exact_mod_cast hr

lemma lbl_mono {q a b : ℕ} (ha : 0 < a) (hb : a ≤ b) : lbl q a ≤ lbl q b := by
  apply Int.floor_mono
  have hm := Real.log_le_log (show 0 < (a : ℝ) by positivity) (show (a : ℝ) ≤ b by exact_mod_cast hb)
  exact mul_le_mul_of_nonneg_left hm (by positivity)

lemma lbl_nonneg {q a : ℕ} (ha : 0 < a) : 0 ≤ lbl q a := by
  have h := lbl_mono (q := q) (a := 1) zero_lt_one ha
  simpa [lbl] using h

/-- The same K works for all pairs, including equality at the real threshold. -/
theorem label_threshold (q : ℕ) (hq : 0 < q) (T : ℝ) (hT : 1 ≤ T) :
    ∃ K : ℤ, 0 ≤ K ∧ K ≤ lbl q q ∧
      ∀ a ∈ Icc 1 q, ∀ b ∈ Icc 1 q,
      (|lbl q a - lbl q b| ≤ K ↔ (max a b : ℕ) ≤ T * (min a b : ℕ)) := by
  let J := Icc 1 q
  let F := (J ×ˢ J).filter (fun r => (r.1 : ℝ) ≤ T * r.2)
  let labelDiff : ℕ × ℕ → ℤ := fun r => lbl q r.1 - lbl q r.2
  let A := F.image labelDiff
  have h11 : (1,1) ∈ F := by simp [F,J,show 1 ≤ q from hq,hT]
  have h0 : (0 : ℤ) ∈ A := mem_image.mpr ⟨(1,1),h11,sub_self _⟩
  have ne : A.Nonempty := ⟨0,h0⟩
  let K := A.max' ne
  have hmax : K ∈ A := max'_mem _ _
  obtain ⟨⟨c,d⟩,hcd,hK⟩ := mem_image.mp hmax
  have hK' : lbl q c - lbl q d = K := hK
  obtain ⟨hh,hr⟩ := mem_filter.mp hcd
  obtain ⟨hc,hd⟩ := mem_product.mp hh
  obtain ⟨hc1,hcq⟩ := mem_Icc.mp hc
  obtain ⟨hd1,hdq⟩ := mem_Icc.mp hd
  change (c : ℝ) ≤ T * d at hr
  have htop : K ≤ lbl q q := by
    rw [← hK']
    exact (sub_le_self _ (lbl_nonneg hd1)).trans (lbl_mono hc1 hcq)
  refine ⟨K,le_max' _ _ h0,htop,?_⟩
  have one (a b : ℕ) (ha : a ∈ J) (hb : b ∈ J) :
      lbl q a - lbl q b ≤ K ↔ (a : ℝ) ≤ T * b := by
    constructor
    · intro h
      by_contra! hab
      have hcb : (c : ℝ)*b < (a : ℝ)*d := by
        calc
          _ ≤ T * d * b := mul_le_mul_of_nonneg_right hr (by positivity)
          _ = (T*b)*d := by ring
          _ < _ := mul_lt_mul_of_pos_right hab (by exact_mod_cast (show 0 < d from hd1))
      have hcb' : c*b < a*d := by exact_mod_cast hcb
      obtain ⟨ha1,haq⟩ := mem_Icc.mp ha
      obtain ⟨hb1,_⟩ := mem_Icc.mp hb
      have hsep := label_order hc1 hd1 ha1 hb1 haq hdq hcb'
      change lbl q c - lbl q d + 6 < lbl q a - lbl q b at hsep
      omega
    · intro hab
      exact le_max' _ _ (show labelDiff (a,b) ∈ A from
        mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩)
  intro a ha b hb
  rcases le_total a b with hab|hba
  · rw [max_eq_right hab,min_eq_left hab,abs_of_nonpos
        (sub_nonpos.mpr (lbl_mono (mem_Icc.mp ha).1 hab)), neg_sub]
    exact one b a hb ha
  · rw [max_eq_left hba,min_eq_right hba,abs_of_nonneg
        (sub_nonneg.mpr (lbl_mono (mem_Icc.mp hb).1 hba))]
    exact one a b ha hb

end Labels

/- Primitive to imprimitive Gauss sums. Work with natural representatives for the lifts. -/
section Lifting

def en (q x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (q : ℂ))

lemma en_eq {q : ℕ} [NeZero q] (x : ℕ) :
    en q x = ZMod.stdAddChar (x : ZMod q) := by
  simpa [en] using (ZMod.stdAddChar_coe (N := q) (x : ℤ)).symm

lemma en_add {q : ℕ} [NeZero q] (x y : ℕ) : en q (x+y) = en q x * en q y := by
  rw [en_eq,Nat.cast_add,AddChar.map_add_eq_mul,en_eq,en_eq]

lemma en_scale (q x : ℕ) {s : ℕ} (hs : s ≠ 0) : en (s*q) (s*x) = en q x := by
  have h : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  unfold en
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,mul_comm _ (s : ℂ),mul_assoc,
    mul_div_mul_left _ _ h]

lemma range_to_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ j ∈ range q, f (j : ZMod q)) = ∑ a : ZMod q, f a := by
  symm
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt) ?_ ?_ ?_
  · intro a _ b _ h
    exact ZMod.val_injective q h
  · intro b hb
    exact ⟨(b : ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hb)⟩
  · intro a _
    rw [ZMod.natCast_zmod_val]

lemma range_groups (r k : ℕ) (f : ℕ → ℂ) :
    (∑ z ∈ range (r*k), f z) = ∑ a ∈ range r, ∑ j ∈ range k, f (a+r*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n := k)]
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl fun a _ => by rw [Nat.add_comm]

lemma range_mult (M : ℕ) {s : ℕ} (hs : 0 < s) (f : ℕ → ℂ) :
    (∑ u ∈ range (s*M), if s ∣ u then f u else 0) = ∑ v ∈ range M, f (s*v) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun v _ => s*v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hv) hs),
      dvd_mul_right s v⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hs he
  · intro v hv
    obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
    obtain ⟨b,rfl⟩ := hv2
    exact ⟨b,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hv1)),rfl⟩

lemma en_orth (k x : ℕ) [NeZero k] :
    (∑ j ∈ range k, en k (x*j)) = if k ∣ x then (k : ℂ) else 0 := by
  simp only [en_eq,Nat.cast_mul]
  rw [range_to_zmod k (fun j => ZMod.stdAddChar ((x : ZMod k)*j)),ortha]
  simp only [ZMod.natCast_eq_zero_iff]

lemma mobius_sum (g : ℕ) :
    (∑ s ∈ g.divisors, ((ArithmeticFunction.moebius s : ℤ) : ℂ)) =
      if g = 1 then 1 else 0 := by
  have he := DFunLike.congr_fun
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) g
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at he
  exact he

lemma sieve_coprime (a h : ℕ) (hh : 0 < h) :
    (∑ s ∈ h.divisors, if s ∣ a then ((ArithmeticFunction.moebius s : ℤ) : ℂ) else 0)
    = if a.Coprime h then 1 else 0 := by
  have eq : (h.divisors.filter fun s => s ∣ a) = (a.gcd h).divisors := by
    ext s
    have hg := (Nat.gcd_pos_of_pos_right a hh).ne'
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hh.ne',hg,ne_eq,
      not_false_eq_true,and_true]
    exact and_comm
  rw [← sum_filter,eq,mobius_sum]

end Lifting

section LiftEval
variable {r : ℕ} [NeZero r]

def rawLift (ξ : X r) (k x : ℕ) : ℂ :=
  ∑ a ∈ range (r*k), ξ (a : ZMod r) * en (r*k) (x*a)

lemma additive_lift {k : ℕ} [NeZero k] (x a j : ℕ) :
    en (r*k) (x*(a+r*j)) = en (r*k) (x*a) * en k (x*j) := by
  rw [Nat.mul_add,en_add,show x*(r*j)=r*(x*j) by ring,en_scale k _ (NeZero.ne r)]

lemma raw_eval (ξ : X r) (hpv : ξ.IsPrimitive) (k x : ℕ) [NeZero k] :
    rawLift ξ k x = if k ∣ x then
      (k : ℂ) * ξ⁻¹ (↑(x/k) : ZMod r) * gaussSum ξ ZMod.stdAddChar else 0 := by
  have step (a : ℕ) :
      (∑ j ∈ range k, ξ (↑(a+r*j) : ZMod r) * en (r*k) (x*(a+r*j))) =
      ξ (a : ZMod r) * en (r*k) (x*a) * (if k ∣ x then (k : ℂ) else 0) := by
    rw [← en_orth k x,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [additive_lift,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,mul_assoc]
  rw [rawLift,range_groups]
  simp_rw [step]
  split_ifs with hd
  · have eq (a : ℕ) : en (r*k) (x*a) = en r ((x/k)*a) := by
      nth_rw 1 [Nat.mul_comm r k, ← Nat.mul_div_cancel' hd]
      rw [Nat.mul_assoc,en_scale _ _ (NeZero.ne k)]
    simp_rw [eq,en_eq,Nat.cast_mul]
    rw [← sum_mul,range_to_zmod r (fun a => ξ a * ZMod.stdAddChar ((↑(x/k) : ZMod r) * a))]
    change gaussSum ξ (ZMod.stdAddChar.mulShift (↑(x/k) : ZMod r)) * (k : ℂ) = _
    rw [gaussSum_mulShift_of_isPrimitive _ hpv]
    ring
  · simp

omit [NeZero r] in
lemma change_eval (ξ : X r) (h a : ℕ) :
    DirichletCharacter.changeLevel (dvd_mul_right r h) ξ (a : ZMod (r*h)) =
      if a.Coprime h then ξ (a : ZMod r) else 0 := by
  have hx : IsUnit (a : ZMod (r*h)) ↔ a.Coprime r ∧ a.Coprime h := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right]
  by_cases ha : IsUnit (a : ZMod (r*h))
  · rw [ite_eq_left (hx.mp ha).2]
    have hcast := DirichletCharacter.changeLevel_eq_cast_of_dvd ξ (dvd_mul_right r h) ha.unit
    rw [ha.unit_spec, ZMod.cast_natCast (dvd_mul_right r h)] at hcast
    exact hcast
  · rw [MulChar.map_nonunit _ ha]
    split_ifs with h2
    · have h1 : ¬IsUnit (a : ZMod r) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun he => ha (hx.mpr ⟨he,h2⟩)
      rw [MulChar.map_nonunit _ h1]
    · rfl

omit [NeZero r] in
lemma scaled_sum (ξ : X r) (x : ℕ) {j k : ℕ} (hj : j ≠ 0) :
    (∑ a ∈ range (r*(j*k)), if j ∣ a then ξ (a : ZMod r) * en (r*(j*k)) (x*a) else 0)
      = ξ (j : ZMod r) * rawLift ξ k x := by
  rw [show r*(j*k)=j*(r*k) by ring,range_mult _ (Nat.pos_of_ne_zero hj)]
  unfold rawLift
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_mul,map_mul,show x*(j*b)=j*(x*b) by ring,en_scale _ _ hj,mul_assoc]

end LiftEval

section InductionFormula
variable {r h : ℕ} [NeZero r] [NeZero h]

def mob (j : ℕ) : ℂ := ((ArithmeticFunction.moebius j : ℤ) : ℂ)

lemma lifted_sieve (ξ : X r) (x : ℕ) :
    af (⇑(DirichletCharacter.changeLevel (dvd_mul_right r h) ξ)) (x : ZMod (r*h))
    = ∑ j ∈ h.divisors, mob j * (ξ (j : ZMod r) * rawLift ξ (h/j) x) := by
  let F (a : ℕ) := ξ (a : ZMod r) * en (r*h) (x*a)
  have expand (a : ℕ) :
      DirichletCharacter.changeLevel (dvd_mul_right r h) ξ (a : ZMod (r*h)) *
        ZMod.stdAddChar ((x : ZMod (r*h)) * (a : ZMod (r*h))) =
      ∑ j ∈ h.divisors, mob j * (if j ∣ a then F a else 0) := by
    rw [change_eval]
    have mul (j : ℕ) : mob j * (if j ∣ a then F a else 0) =
        (if j ∣ a then mob j else 0) * F a := by split <;> simp
    simp_rw [mul]
    rw [← sum_mul]
    unfold mob F
    rw [sieve_coprime a h (NeZero.pos _),en_eq,Nat.cast_mul]
    split <;> simp
  unfold af
  rw [← range_to_zmod]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum]
  have he : j*(h/j) = h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)
  have hs := scaled_sum ξ x (k := h/j) (Nat.pos_of_mem_divisors hj).ne'
  rw [he] at hs
  exact congrArg (fun z => mob j * z) hs

omit [NeZero h] in
lemma switch_lift (a : ℕ → ℕ → ℂ) :
    (∑ j ∈ h.divisors, a j (h/j)) = ∑ k ∈ h.divisors, a (h/k) k := by
  rw [← Nat.sum_divisorsAntidiagonal a,Nat.sum_divisorsAntidiagonal' a]

/-- Formula (41), in the convention ξ = the primitive character, x ≥ 0.
This includes h and r with common factors and also the conductor one case. -/
theorem gauss_lift (ξ : X r) (hξ : ξ.IsPrimitive) (x : ℕ) :
    af (⇑(DirichletCharacter.changeLevel (dvd_mul_right r h) ξ)⁻¹) (x : ZMod (r*h))
    = gaussSum ξ⁻¹ ZMod.stdAddChar *
      ∑ k ∈ h.divisors, if k ∣ x then
        (k : ℂ) * mob (h/k) * ξ⁻¹ (↑(h/k) : ZMod r) * ξ (↑(x/k) : ZMod r) else 0 := by
  rw [← map_inv,lifted_sieve]
  rw [switch_lift (fun j k => mob j * (ξ⁻¹ (j : ZMod r) * rawLift ξ⁻¹ k x)),mul_sum]
  refine sum_congr rfl fun k hk => ?_
  let _ : NeZero k := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
  rw [raw_eval _ hξ.inv, inv_inv]
  split <;> ring

end InductionFormula

/- Two denominator checks, and the common-divisor gate. -/
section Arithmetic

theorem primitive_gauss_sq {r : ℕ} [NeZero r] (ξ : X r) (hξ : ξ.IsPrimitive) :
    ‖gaussSum ξ ZMod.stdAddChar‖^2 = (r : ℝ) := by
  have pos : 0 < ∑ x : ZMod r, ‖ξ x‖^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,by simp⟩
  have hm (t : ZMod r) : ‖af (⇑ξ) t‖^2 = ‖gaussSum ξ ZMod.stdAddChar‖^2 * ‖ξ t‖^2 := by
    change ‖gaussSum ξ (ZMod.stdAddChar.mulShift t)‖^2 = _
    rw [gaussSum_mulShift_of_isPrimitive _ hξ,norm_mul,← MulChar.star_apply',
      norm_star,mul_pow,mul_comm]
  have he := af_parseval (⇑ξ)
  simp_rw [hm,← mul_sum] at he
  exact mul_right_cancel₀ pos.ne' he

/-- For a fixed divisor of k, the only permitted value is gcd(a,k). -/
theorem split_factor {a k m l : ℕ} (hl : l ∈ k.divisors) :
    (l = a.gcd k ∧ k ∣ a*m) ↔
      (l ∣ a ∧ (a/l).Coprime (k/l) ∧ k/l ∣ m) := by
  have pl := Nat.pos_of_mem_divisors hl
  have hv := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl)
  have gcd (ha : l ∣ a) : l * ((a/l).gcd (k/l)) = a.gcd k := by
    rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' ha,hv]
  constructor
  · rintro ⟨he,hd⟩
    have ha : l ∣ a := he.symm ▸ Nat.gcd_dvd_left a k
    have cop : (a/l).Coprime (k/l) := by
      unfold Nat.Coprime
      apply Nat.eq_of_mul_eq_mul_left pl
      rw [gcd ha,mul_one,he]
    refine ⟨ha,cop,cop.symm.dvd_of_dvd_mul_left ?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left pl
    rw [hv,← mul_assoc,Nat.mul_div_cancel' ha]
    exact hd
  · rintro ⟨ha,hc,hm⟩
    have hx := gcd ha
    rw [hc.gcd_eq_one,mul_one] at hx
    refine ⟨hx,?_⟩
    have hstep := mul_dvd_mul ha hm
    rwa [hv] at hstep

open ArithmeticFunction

def above (Z : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun m => if Z < m then 1 else 0, by simp⟩

def eta (Z d : ℕ) : ℂ :=
  (if d = 1 then 1 else 0) - ((moebius : ArithmeticFunction ℂ) * above Z) d

theorem common_gate (Z g : ℕ) (hg : g ≠ 0) :
    (∑ d ∈ g.divisors, eta Z d) = if g ≤ Z then (1 : ℂ) else 0 := by
  let C : ArithmeticFunction ℂ := 1 - (moebius : ArithmeticFunction ℂ) * above Z
  have he : (zeta : ArithmeticFunction ℂ) * C = (zeta : ArithmeticFunction ℂ) - above Z := by
    unfold C
    rw [mul_sub,mul_one,← mul_assoc,coe_zeta_mul_coe_moebius,one_mul]
  have h := DFunLike.congr_fun he g
  rw [coe_zeta_mul_apply,sub_apply,natCoe_apply,zeta_apply_ne hg,Nat.cast_one] at h
  change (∑ d ∈ g.divisors, C d) = _
  rw [h]
  change (1 : ℂ) - (if Z < g then 1 else 0) = _
  split <;> rename_i h1
  · simp [not_le.mpr h1]
  · simp [le_of_not_gt h1]

end Arithmetic

/- Support of the target matrix for arbitrary n, see Section 12.2. -/
section Support
open DirichletCharacter
variable {q u : ℕ} [NeZero q]

lemma target_descends (b : ZMod q) (hu : u ∣ q) (he : b * (u : ZMod q) = 0)
    (ξ : X q) (hξ : af (⇑ξ) b ≠ 0) : ξ.FactorsThrough u := by
  apply factorsThrough_of_gaussSum_ne_zero (ZMod.stdAddChar.mulShift b) hu _ hξ
  ext x
  simp [AddChar.mulShift_apply, ← mul_assoc, he]

theorem target_degree [NeZero u] (b : ZMod q) (hu : u ∣ q) (he : b * (u : ZMod q) = 0)
    (χ : X q) :
    (univ.filter (fun ψ : X q => af (⇑(χ*ψ)) b ≠ 0)).card ≤ u.totient := by
  let f : X u → X q := fun ξ => χ⁻¹ * changeLevel hu ξ
  have sub : (univ.filter (fun ψ : X q => af (⇑(χ*ψ)) b ≠ 0)) ⊆ univ.image f := by
    intro ψ hψ
    obtain ⟨h,ξ,ee⟩ := target_descends b hu he (χ*ψ) (mem_filter.mp hψ).2
    refine mem_image.mpr ⟨ξ,mem_univ _,?_⟩
    change χ⁻¹ * changeLevel h ξ = ψ
    rw [← ee,inv_mul_cancel_left]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_univ,← Nat.card_eq_fintype_card]
  exact le_of_eq (card_eq_totient_of_hasEnoughRootsOfUnity ℂ u)

omit [NeZero q] in
lemma support_dvd (χ ψ : X q) (h : (χ*ψ).conductor ∣ u) :
    ψ.conductor ∣ Nat.lcm χ.conductor u := by
  have hw := conductor_mul_dvd_lcm_conductor χ⁻¹ (χ*ψ)
  rw [inv_mul_cancel_left,conductor_inv] at hw
  exact hw.trans (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (h.trans (Nat.dvd_lcm_right _ _)))

theorem support_lcm (b : ZMod q) (hu : u ∣ q) (he : b * (u : ZMod q) = 0)
    (χ ψ : X q) (hne : af (⇑(χ*ψ)) b ≠ 0) :
    Nat.lcm χ.conductor u = Nat.lcm ψ.conductor u := by
  have hf := target_descends b hu he (χ*ψ) hne
  have hd := conductor_dvd_of_mem_conductorSet (χ*ψ) hf
  apply Nat.dvd_antisymm
  · rw [mul_comm] at hd
    exact Nat.lcm_dvd (support_dvd ψ χ hd) (Nat.dvd_lcm_right _ _)
  · exact Nat.lcm_dvd (support_dvd χ ψ hd) (Nat.dvd_lcm_right _ _)

/-- Distinct possible conductors inject into divisors of u via gcd. -/
theorem conductor_count (T : Finset ℕ) (hu : 0 < u) (R : ℕ)
    (hT : ∀ s ∈ T, Nat.lcm s u = R) : T.card ≤ u.divisors.card := by
  let f := fun s : ℕ => Nat.gcd s u
  have hi : Set.InjOn f (↑T) := by
    intro a ha b hb heq
    change Nat.gcd a u = Nat.gcd b u at heq
    apply Nat.eq_of_mul_eq_mul_right hu
    rw [← Nat.gcd_mul_lcm a u,← Nat.gcd_mul_lcm b u,hT a ha,hT b hb,heq]
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hu.ne'⟩

omit [NeZero q] in
lemma target_period (n : ℕ) :
    (-(n : ZMod q)) * (↑(q / q.gcd n) : ZMod q) = 0 := by
  have hd : q ∣ n * (q / q.gcd n) := by
    have hm := mul_dvd_mul (Nat.gcd_dvd_right q n) (dvd_refl (q / q.gcd n))
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)] at hm
  rw [neg_mul,← Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hd,neg_zero]

theorem target_zero (χ ψ : X q) :
    af (⇑(χ*ψ)) 0 = if χ*ψ = 1 then (q.totient : ℂ) else 0 := by
  simp only [af,zero_mul,AddChar.map_zero_eq_one,mul_one]
  split_ifs with he
  · rw [he,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one he

end Support

/- The sharp-enough ℓ¹ allowance for a cyclic interval, Section 2.2. -/
section CyclicBound
variable {q : ℕ} [NeZero q]

def intervalGate (q l r : ℕ) (a : ZMod q) : ℂ := if a.val ∈ Ico l r then 1 else 0

lemma coeff_as_geom {l r : ℕ} (hr : r ≤ q) (k : ZMod q) :
    cyclicCoeff (intervalGate q l r) k =
    (∑ j ∈ Ico l r, (ZMod.stdAddChar (-k)) ^ j) / (q : ℂ) := by
  unfold cyclicCoeff
  rw [← range_to_zmod]
  congr 1
  have eq (a : ℕ) (ha : a ∈ range q) :
      intervalGate q l r (↑a) * ZMod.stdAddChar (-(k*(a : ZMod q))) =
      if a ∈ Ico l r then ZMod.stdAddChar (-k)^a else 0 := by
    rw [intervalGate,ZMod.val_natCast_of_lt (mem_range.mp ha),← AddChar.map_nsmul_eq_pow,
        nsmul_eq_mul,mul_comm (a : ZMod q), neg_mul]
    split <;> simp
  rw [sum_congr rfl eq,← sum_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_range,mem_Ico]
  omega

lemma small_sine (t q : ℕ) (ht : t < q) :
    2 * (↑(min t (q-t)) : ℝ) / q ≤ Real.sin (Real.pi * t / q) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt ht
  have aux (m : ℕ) (hm : 2*m ≤ q) : 2*(m : ℝ)/q ≤ Real.sin (Real.pi * m / q) := by
    have hx := Real.le_sin_mul (x := 2*(m : ℝ)/q) (by positivity)
      ((div_le_one hq).mpr (by exact_mod_cast hm))
    rwa [show Real.pi/2 * (2*(m : ℝ)/q) = Real.pi * m/q by ring] at hx
  by_cases h : t ≤ q-t
  · rw [min_eq_left h]
    exact aux t (by omega)
  · rw [min_eq_right (by omega : q-t ≤ t)]
    have hp := aux (q-t) (by omega)
    rw [Nat.cast_sub ht.le,
      show Real.pi * ((q : ℝ) - t) / q = Real.pi - Real.pi*t/q by field_simp,
      Real.sin_pi_sub] at hp
    rwa [Nat.cast_sub ht.le]

lemma chord (t : ℕ) (ht : t < q) :
    4 * (↑(min t (q-t)) : ℝ) / q ≤ ‖ZMod.stdAddChar (-(t : ZMod q)) - 1‖ := by
  have he : en q t = Complex.exp (Complex.I * (↑(2*(Real.pi*t/q)) : ℂ)) := by
    unfold en
    congr 1
    push_cast
    ring
  rw [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, starRingEnd_apply,
    norm_star,← en_eq, he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply le_trans _ (le_abs_self _)
  calc
    _ = 2 * (2 * (↑(min t (q-t)) : ℝ) / q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (small_sine t q ht) (by norm_num)

lemma geom_upper (z : ℂ) (hz : ‖z‖ = 1) {l r : ℕ} (hlr : l ≤ r) :
    ‖∑ j ∈ Ico l r, z^j‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_Ico_mul _ hlr]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,hz]; norm_num)

theorem coeff_bound {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ q)
    (t : ℕ) (h1 : 0 < t) (ht : t < q) :
    ‖cyclicCoeff (intervalGate q l r) (↑t)‖ ≤
    1 / (2 * (↑(min t (q-t)) : ℝ)) := by
  let z := ZMod.stdAddChar (-(t : ZMod q))
  have hz : ‖z‖ = 1 := by simp [z,ZMod.stdAddChar_apply]
  have hd : 0 < (↑(min t (q-t)) : ℝ) := by exact_mod_cast (show 0 < min t (q-t) by omega)
  have hq : 0 < (q : ℝ) := by exact_mod_cast h1.trans ht
  have hle := (mul_le_mul_of_nonneg_left (chord t ht)
    (norm_nonneg (∑ j ∈ Ico l r, z^j))).trans (geom_upper z hz hlr)
  rw [coeff_as_geom hr,norm_div,Complex.norm_natCast,div_le_div_iff₀ hq (by positivity),one_mul]
  rw [← mul_div_assoc, div_le_iff₀ hq] at hle
  change ‖∑ j ∈ Ico l r, z^j‖ * _ ≤ _
  linarith only [hle]

end CyclicBound

section IntervalBudget
variable {q : ℕ} [NeZero q]

lemma coeff_zero {l r : ℕ} (hr : r ≤ q) :
    ‖cyclicCoeff (intervalGate q l r) 0‖ ≤ 1 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  rw [coeff_as_geom hr]
  simp only [neg_zero,AddChar.map_zero_eq_one,one_pow,sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Ico,norm_div,Complex.norm_natCast]
  exact (div_le_one hq).mpr (by exact_mod_cast (Nat.sub_le r l).trans hr)

lemma sum_excluding_zero (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    (∑ k ∈ univ.erase (0 : ZMod q), f k) = ∑ t ∈ Ico 1 q, f (↑t) := by
  refine sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    have h0 := (mem_erase.mp hk).1
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero k).mpr h0),k.val_lt⟩
  · intro k _ m _ h
    exact ZMod.val_injective q h
  · intro t ht
    obtain ⟨hl,hr⟩ := mem_Ico.mp ht
    have h0 : (↑t : ZMod q) ≠ 0 := by
      rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt hr]
      omega
    exact ⟨↑t,mem_erase.mpr ⟨h0,mem_univ _⟩,ZMod.val_natCast_of_lt hr⟩
  · intro k _
    rw [ZMod.natCast_zmod_val]

lemma sum_inv_rev (q : ℕ) :
    (∑ t ∈ Ico 1 q, (↑(q-t) : ℝ)⁻¹) = ∑ t ∈ Ico 1 q, (t : ℝ)⁻¹ := by
  refine sum_bij (fun t _ => q-t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    simp only [mem_Ico] at *
    omega
  · intro a ha b hb h
    simp only [mem_Ico] at *
    omega
  · intro t ht
    refine ⟨q-t,?_,?_⟩ <;> simp only [mem_Ico] at * <;> omega

lemma min_inv (a b : ℕ) :
    1 / (2 * (↑(min a b) : ℝ)) ≤ ((a : ℝ)⁻¹ + (b : ℝ)⁻¹) / 2 := by
  rw [one_div,mul_inv_rev,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

theorem interval_budget {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ q) :
    (∑ k : ZMod q, ‖cyclicCoeff (intervalGate q l r) k‖) ≤ 2 + Real.log q := by
  let f := fun k : ZMod q => ‖cyclicCoeff (intervalGate q l r) k‖
  change ∑ k, f k ≤ _
  rw [← sum_erase_add _ f (mem_univ (0 : ZMod q)),sum_excluding_zero]
  have h := harmonic_le_one_add_log q
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  have c : (∑ t ∈ Ico 1 q, f (↑t)) ≤ 1 + Real.log q := by
    calc
      _ ≤ ∑ t ∈ Ico 1 q, ((t : ℝ)⁻¹ + (↑(q-t) : ℝ)⁻¹) / 2 := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hl,hu⟩ := mem_Ico.mp ht
        exact (coeff_bound hlr hr t hl hu).trans (min_inv _ _)
      _ = ∑ t ∈ Ico 1 q, (t : ℝ)⁻¹ := by
        rw [← sum_div,sum_add_distrib,sum_inv_rev]
        ring
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (Ico_subset_Icc_self)
        (fun _ _ _ => by positivity)).trans h
  have hz : f 0 ≤ 1 := coeff_zero hr
  linarith

end IntervalBudget

section GateWitness

/-- The exact sum gate with ZMod representatives, for either carry. -/
theorem carry_witness (n : ℕ) [NeZero n] :
    ∃ γ : ℕ → ZMod (2*n+1) → ℂ,
      (∀ c ∈ range 2, (∑ l, ‖γ c l‖) ≤ 3 + Real.log (2*n+1 : ℕ)) ∧
      ∀ c ∈ range 2, ∀ u v : ZMod n,
        (if (u.val+v.val)/n = c then (1 : ℂ) else 0) =
        ∑ l, γ c l * ZMod.stdAddChar (l * (u.val : ZMod (2*n+1))) *
          ZMod.stdAddChar (l * (v.val : ZMod (2*n+1))) := by
  refine ⟨fun c => cyclicCoeff (intervalGate (2*n+1) (c*n) ((c+1)*n)),?_,?_⟩
  · intro c hc
    have hr : (c+1)*n ≤ 2*n+1 :=
      (Nat.mul_le_mul_right n (show c+1 ≤ 2 from mem_range.mp hc)).trans (Nat.le_succ _)
    refine (interval_budget (Nat.mul_le_mul_right n (Nat.le_succ c)) hr).trans ?_
    linarith
  · intro c _ u v
    have hu := u.val_lt
    have hv := v.val_lt
    have hiff : (u.val+v.val)/n = c ↔ c*n ≤ u.val+v.val ∧ u.val+v.val < (c+1)*n := by
      rw [← Nat.le_div_iff_mul_le (NeZero.pos n),← Nat.div_lt_iff_lt_mul (NeZero.pos n)]
      omega
    rw [cyclic_sum,intervalGate,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega : u.val+v.val < 2*n+1)]
    simp only [mem_Ico,hiff]

def ratioQ (q : ℕ) := 4 * ((lbl q q).toNat+1)+1

instance (q : ℕ) : NeZero (ratioQ q) := ⟨Nat.succ_ne_zero _⟩

theorem ratioQ_log (q : ℕ) (hq : 0 < q) :
    Real.log (ratioQ q : ℝ) ≤ Real.log 37 + 3 * Real.log q := by
  have hlog : (lbl q q : ℝ) ≤ 8 * (q : ℝ)^2 * Real.log q := Int.floor_le _
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := q) (by positivity))
    (show 0 ≤ 8 * (q : ℝ)^2 by positivity)
  have h3 : 1 ≤ (q : ℝ)^3 := one_le_pow₀ h1
  have upper : (ratioQ q : ℝ) ≤ 37 * (q : ℝ)^3 := by
    unfold ratioQ
    push_cast
    rw [← Int.cast_natCast (R := ℝ) (lbl q q).toNat, Int.toNat_of_nonneg (lbl_nonneg (q := q) hq)]
    nlinarith only [hlog,h2,h3,sq_nonneg (q : ℝ)]
  have hl := Real.log_le_log (show 0 < (ratioQ q : ℝ) by exact_mod_cast NeZero.pos _) upper
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hl
  exact hl

lemma ratio_indicator (q : ℕ) (K s : ℤ) (h0 : 0 ≤ K) (hK : K ≤ lbl q q)
    (hs : |s| ≤ lbl q q) :
    intervalGate (ratioQ q) (K.toNat+1) (ratioQ q-K.toNat) (↑s) =
      if ¬|s| ≤ K then (1 : ℂ) else 0 := by
  have hsize : ratioQ q = 4 * ((lbl q q).toNat+1)+1 := rfl
  unfold intervalGate
  by_cases sh : 0 ≤ s
  · have he : (↑s : ZMod (ratioQ q)) = (↑s.toNat : ZMod (ratioQ q)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg sh]
    rw [abs_of_nonneg sh] at hs ⊢
    rw [he,ZMod.val_natCast_of_lt (by omega : s.toNat < ratioQ q)]
    simp only [mem_Ico]
    split_ifs <;> first | rfl | omega
  · have he : (↑s : ZMod (ratioQ q)) = -(↑(-s).toNat : ZMod (ratioQ q)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -s),Int.cast_neg,neg_neg]
    rw [abs_of_neg (by omega : s < 0)] at hs ⊢
    have ht : (-s).toNat < ratioQ q := by omega
    let _ : NeZero (↑(-s).toNat : ZMod (ratioQ q)) :=
      ⟨by rw [← ZMod.val_ne_zero,ZMod.val_natCast_of_lt ht]; omega⟩
    rw [he,ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt ht]
    simp only [mem_Ico]
    split_ifs <;> first | rfl | omega

/-- Simultaneous nontunable strict scale gate and logarithmic coefficient bound. -/
theorem ratio_witness (q : ℕ) (hq : 0 < q) (T : ℝ) (hT : 1 ≤ T) :
    ∃ β : ZMod (ratioQ q) → ℂ, (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log q ∧
      ∀ a ∈ Icc 1 q, ∀ b ∈ Icc 1 q,
      (if ¬(max a b : ℕ) ≤ T * (min a b : ℕ) then (1 : ℂ) else 0) =
        ∑ k, β k * ZMod.stdAddChar (k * (lbl q a : ZMod (ratioQ q))) *
          ZMod.stdAddChar (-(k * (lbl q b : ZMod (ratioQ q)))) := by
  obtain ⟨K,h0,hK,cut⟩ := label_threshold q hq T hT
  refine ⟨cyclicCoeff (intervalGate (ratioQ q) (K.toNat+1) (ratioQ q-K.toNat)),?_,?_⟩
  · have hsize : K.toNat+1 ≤ ratioQ q-K.toNat := by unfold ratioQ; omega
    refine (interval_budget hsize (Nat.sub_le _ _)).trans ?_
    linarith only [ratioQ_log q hq]
  · intro a ha b hb
    have sa := lbl_mono (q := q) (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
    have sb := lbl_mono (q := q) (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
    have aa := lbl_nonneg (q := q) (mem_Icc.mp ha).1
    have ab := lbl_nonneg (q := q) (mem_Icc.mp hb).1
    have hs : |lbl q a-lbl q b| ≤ lbl q q := by rw [abs_le]; omega
    rw [cyclic_difference,← Int.cast_sub,ratio_indicator q K _ h0 hK hs]
    simp only [cut a ha b hb]

end GateWitness

/- Point-pair formula for the projected block. The inputs here are not centered. -/
section Points

lemma principal_shift (w : ZMod p → ℂ) (hs : ∑ z, w z = 0) (y : ZMod p) :
    (∑ x, (1 : X p) x * w (x+y)) = -w y := by
  have he (x : ZMod p) : (1 : X p) x * w (x+y) =
      w (x+y) - (if x = 0 then w y else 0) := by
    by_cases hx : x = 0
    · rw [hx,MulChar.map_zero,zero_mul,zero_add,ite_eq_left rfl,sub_self]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),ite_eq_right hx,sub_zero,one_mul]
  have hz : (∑ x : ZMod p, w (x+y)) = 0 := (Equiv.sum_comp (Equiv.addRight y) w).trans hs
  simp_rw [he, sum_sub_distrib, hz]
  simp

lemma principal_center_left (f g w : ZMod p → ℂ) (hs : ∑ z, w z = 0) :
    physical (center f) g w =
      physical f g w + tr f 1 * ∑ y, g y * w y := by
  have he (x y : ZMod p) : center f x * g y * w (x+y) =
      f x * g y * w (x+y) - (tr f 1 * g y) * ((1 : X p) x * w (x+y)) := by
    unfold center
    ring
  unfold physical
  simp_rw [he,sum_sub_distrib]
  have hz : (∑ x, ∑ y, (tr f 1 * g y) * ((1 : X p) x * w (x+y))) =
      -(tr f 1 * ∑ y, g y * w y) := by
    rw [sum_comm]
    simp_rw [← mul_sum,principal_shift w hs]
    simp only [mul_sum,mul_neg,sum_neg_distrib,mul_assoc]
  rw [hz,sub_neg_eq_add]

lemma center_diag (f w : ZMod p → ℂ) (hw : w 0 = 0) (hs : ∑ z, w z = 0) :
    (∑ x, center f x * w x) = ∑ x, f x * w x := by
  have h : (∑ x, (1 : X p) x * w x) = 0 := by
    simpa only [add_zero,hw,neg_zero] using principal_shift w hs 0
  unfold center
  simp_rw [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,h]
  ring

lemma principal_mean (f : ZMod p → ℂ) (hf : f 0 = 0) :
    tr f 1 = (∑ x, f x) / ((p-1 : ℕ) : ℂ) := by
  unfold tr
  rw [inv_one]
  exact congrArg (fun x => x / ((p-1 : ℕ) : ℂ)) (ker_one f hf)

def pointKernel (w : ZMod p → ℂ) (x y : ZMod p) : ℂ :=
  w (x+y) + (w x+w y) / ((p-1 : ℕ) : ℂ)

def pairForm (f g : ZMod p → ℂ) (H : ZMod p → ZMod p → ℂ) : ℂ :=
  ∑ x, ∑ y, f x * g y * H x y

theorem center_point (f g w : ZMod p → ℂ) (hf : f 0 = 0) (hg : g 0 = 0)
    (hw : w 0 = 0) (hs : ∑ z, w z = 0) :
    physical (center f) (center g) w = pairForm f g (pointKernel w) := by
  rw [principal_center_left f _ _ hs,center_diag g w hw hs,phys_symm,
      principal_center_left g f _ hs,phys_symm,principal_mean f hf,principal_mean g hg]
  have haux : ((∑ y, g y) / ((p-1 : ℕ) : ℂ)) * (∑ x, f x * w x) =
      ∑ x, ∑ y, f x * g y * w x / ((p-1 : ℕ) : ℂ) := by
    rw [div_mul_eq_mul_div,mul_sum]
    simp only [← sum_div,sum_mul]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  have haux' : ((∑ x, f x) / ((p-1 : ℕ) : ℂ)) * (∑ y, g y * w y) =
      ∑ x, ∑ y, f x * g y * w y / ((p-1 : ℕ) : ℂ) := by
    rw [div_mul_eq_mul_div,sum_mul]
    simp only [← sum_div,mul_sum,mul_assoc]
  rw [haux,haux']
  unfold physical pairForm pointKernel
  simp only [mul_add,add_div,← mul_div_assoc,sum_add_distrib,add_assoc]

theorem dense_point (D : Finset (X p)) (hD : 1 ∉ D) (f g w : ZMod p → ℂ)
    (hf : f 0 = 0) (hg : g 0 = 0) :
    dense D (tr f) (tr g) (ker w) = pairForm f g (pointKernel (wproj D w)) := by
  have h0 : wproj D w 0 = 0 := by
    unfold wproj
    rw [sum_eq_zero (fun ν _ => by rw [MulChar.map_zero, mul_zero]), zero_div]
  have hs : ∑ x, wproj D w x = 0 := by
    rw [← ker_one _ h0,ker_wproj,cut,ite_eq_right hD]
  rw [projected_recovery D _ _ w hf hg,center_point f g _ hf hg h0 hs]

end Points

/- Collection of atoms with the same residue allows repeated labels and weights. -/
section Atoms

variable {ι ι' : Type}

def collectAt {α : Type} [DecidableEq α] (A : Finset ι) (u : ι → α)
    (f : ι → ℂ) (x : α) : ℂ := ∑ a ∈ A, if u a = x then f a else 0

lemma collect_zero {α : Type} [DecidableEq α] [Zero α] (A : Finset ι) (u : ι → α)
    (f : ι → ℂ) (hu : ∀ a ∈ A, u a ≠ 0) : collectAt A u f 0 = 0 :=
  sum_eq_zero (fun a ha => ite_eq_right (hu a ha))

lemma collect_sum {α : Type} [DecidableEq α] [Fintype α] (A : Finset ι)
    (u : ι → α) (f : ι → ℂ) (H : α → ℂ) :
    (∑ x, collectAt A u f x * H x) = ∑ a ∈ A, f a * H (u a) := by
  unfold collectAt
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma collect_pair (A : Finset ι) (B : Finset ι') (u : ι → ZMod p) (v : ι' → ZMod p)
    (f : ι → ℂ) (g : ι' → ℂ) (H : ZMod p → ZMod p → ℂ) :
    pairForm (collectAt A u f) (collectAt B v g) H =
      ∑ a ∈ A, ∑ b ∈ B, f a * g b * H (u a) (v b) := by
  unfold pairForm
  simp_rw [mul_assoc,← mul_sum,collect_sum]

variable {κ ℓ : Type} [Fintype κ] [Fintype ℓ]

def foldGates (β : κ → ℂ) (γ : ℕ → ℓ → ℂ) (n Z : ℕ)
    (F : κ → ℕ → ℕ → ℓ → ℂ) : ℂ :=
  ∑ k, β k * ∑ d ∈ Icc 1 n, eta Z d * ∑ c ∈ range 2, ∑ l, γ c l * F k d c l

lemma swapPair {ρ : Type} (s : Finset ρ) (A : Finset ι) (B : Finset ι')
    (a : ρ → ℂ) (F : ρ → ι → ι' → ℂ) :
    (∑ i ∈ s, a i * ∑ x ∈ A, ∑ y ∈ B, F i x y) =
    ∑ x ∈ A, ∑ y ∈ B, ∑ i ∈ s, a i * F i x y := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

lemma swapPairOne {ρ : Type} (s : Finset ρ) (A : Finset ι) (B : Finset ι')
    (F : ρ → ι → ι' → ℂ) :
    (∑ i ∈ s, ∑ x ∈ A, ∑ y ∈ B, F i x y) =
    ∑ x ∈ A, ∑ y ∈ B, ∑ i ∈ s, F i x y := by
  simpa using swapPair s A B (fun _ => 1) F

theorem fold_exchange (A : Finset ι) (B : Finset ι')
    (β : κ → ℂ) (γ : ℕ → ℓ → ℂ) (n Z : ℕ)
    (F : κ → ℕ → ℕ → ℓ → ι → ι' → ℂ) :
    foldGates β γ n Z (fun k d c l => ∑ a ∈ A, ∑ b ∈ B, F k d c l a b) =
    ∑ a ∈ A, ∑ b ∈ B, foldGates β γ n Z (fun k d c l => F k d c l a b) := by
  unfold foldGates
  simp_rw [swapPair (univ : Finset ℓ) A B,swapPairOne (range 2) A B,
           swapPair (Icc 1 n) A B,swapPair (univ : Finset κ) A B]

lemma div_gate (x y n Z : ℕ) (hg : 0 < x.gcd y) (hn : x.gcd y ≤ n) :
    (∑ d ∈ Icc 1 n, eta Z d * ((if d ∣ x then 1 else 0) * (if d ∣ y then 1 else 0))) =
      if x.gcd y ≤ Z then (1 : ℂ) else 0 := by
  have eq : ((Icc 1 n).filter fun d => d ∣ x.gcd y) = (x.gcd y).divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hg.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),(Nat.le_of_dvd hg h.1).trans hn⟩,h.1⟩⟩
  rw [← common_gate Z _ hg.ne',← eq,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [Nat.dvd_gcd_iff]
  split_ifs <;> simp_all

end Atoms

/- Recover the three gates before estimating anything. -/
section Assembling
variable {κ ℓ : Type} [Fintype κ] [Fintype ℓ]

def atomWeight (x : ℕ) (f : ℂ) (z : κ → ℂ) (e : ℓ → ℂ) (k : κ) (d : ℕ) (l : ℓ) : ℂ :=
  (if d ∣ x then 1 else 0) * f * z k * e l

theorem fold_scalar (β : κ → ℂ) (γ : ℕ → ℓ → ℂ) (n Z x y c₀ : ℕ)
    (f g R : ℂ) (z z' : κ → ℂ) (e e' : ℓ → ℂ) (W : ℕ → ℂ)
    (hg : 0 < x.gcd y) (hn : x.gcd y ≤ n) (hc : c₀ < 2)
    (hβ : (∑ k, β k * z k * z' k) = R)
    (hγ : ∀ c ∈ range 2, (∑ l, γ c l * e l * e' l) = if c₀ = c then (1 : ℂ) else 0) :
    foldGates β γ n Z (fun k d c l => atomWeight x f z e k d l *
        atomWeight y g z' e' k d l * W c) =
      (if x.gcd y ≤ Z then (1 : ℂ) else 0) * R * f * g * W c₀ := by
  let D (d : ℕ) : ℂ := (if d ∣ x then 1 else 0) * (if d ∣ y then 1 else 0)
  have step (k : κ) (d : ℕ) :
      (∑ c ∈ range 2, ∑ l, γ c l * (atomWeight x f z e k d l *
        atomWeight y g z' e' k d l * W c)) = D d * z k * z' k * f * g * W c₀ := by
    calc
      _ = ∑ c ∈ range 2, (if c₀ = c then (1 : ℂ) else 0) *
          (D d * z k * z' k * f * g * W c) := by
        refine sum_congr rfl fun c hc' => ?_
        rw [← hγ c hc',sum_mul]
        refine sum_congr rfl fun l _ => ?_
        unfold D atomWeight
        ring
      _ = _ := by simp [ite_mul,hc]
  have step' (k : κ) : (∑ d ∈ Icc 1 n, eta Z d * (D d * z k * z' k * f * g * W c₀)) =
      (if x.gcd y ≤ Z then (1 : ℂ) else 0) * z k * z' k * f * g * W c₀ := by
    rw [← div_gate x y n Z hg hn]
    simp only [sum_mul,D,mul_assoc]
  unfold foldGates
  simp_rw [step,step']
  rw [← hβ]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

variable {ι ι' : Type}

def labelledInput (A : Finset ι) (u : ι → ZMod p) (x : ι → ℕ) (f : ι → ℂ)
    (z : ι → κ → ℂ) (e : ZMod p → ℓ → ℂ) (k : κ) (d : ℕ) (l : ℓ) : ZMod p → ℂ :=
  collectAt A u (fun a => atomWeight (x a) (f a) (z a) (e (u a)) k d l)

/-- A fixed pair of halves i,j. All atoms giving the same x, y or labels are allowed.
The hypotheses hβ and hγ are the exact finite expansions, in the indicated order. -/
theorem fold_atoms (A : Finset ι) (B : Finset ι') (β : κ → ℂ) (γ : ℕ → ℓ → ℂ) (n Z : ℕ)
    (u : ι → ZMod p) (v : ι' → ZMod p) (x : ι → ℕ) (y : ι' → ℕ)
    (f : ι → ℂ) (g : ι' → ℂ) (R : ι → ι' → ℂ)
    (z : ι → κ → ℂ) (z' : ι' → κ → ℂ) (e : ZMod p → ℓ → ℂ)
    (W : ℕ → ZMod p → ZMod p → ℂ)
    (hx : ∀ a ∈ A, 0 < x a ∧ x a ≤ n)
    (hβ : ∀ a ∈ A, ∀ b ∈ B, (∑ k, β k * z a k * z' b k) = R a b)
    (hγ : ∀ c ∈ range 2, ∀ s t : ZMod p, (∑ l, γ c l * e s l * e t l) =
      if (s.val+t.val)/p = c then (1 : ℂ) else 0) :
    foldGates β γ n Z (fun k d c l =>
      pairForm (labelledInput A u x f z e k d l) (labelledInput B v y g z' e k d l) (W c)) =
    ∑ a ∈ A, ∑ b ∈ B, (if (x a).gcd (y b) ≤ Z then (1 : ℂ) else 0) *
      R a b * f a * g b * W (((u a).val+(v b).val)/p) (u a) (v b) := by
  simp only [labelledInput,collect_pair]
  rw [fold_exchange]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hx' := hx a ha
  have hg := Nat.gcd_pos_of_pos_left (y b) hx'.1
  have hn := (Nat.le_of_dvd hx'.1 (Nat.gcd_dvd_left (x a) (y b))).trans hx'.2
  have hc : ((u a).val + (v b).val) / p < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp.out.pos]
    have h1 := (u a).val_lt
    have h2 := (v b).val_lt
    omega
  exact fold_scalar β γ n Z (x a) (y b) _ _ _ _ (z a) (z' b) (e (u a)) (e (v b))
    (fun c => W c (u a) (v b)) hg hn hc (hβ a ha b hb) (fun c h => hγ c h (u a) (v b))

end Assembling

section LabelledRecovery
variable {κ ℓ ι ι' : Type} [Fintype κ] [Fintype ℓ]

def sheetBlock (projected : Bool) (D : Finset (X p)) (f g w : ZMod p → ℂ) : ℂ :=
  if projected then dense D (tr f) (tr g) (ker w)
  else rows (tr f) (tr g) (ker w)

def sheetPair (projected : Bool) (D : Finset (X p)) (w : ZMod p → ℂ) :
    ZMod p → ZMod p → ℂ :=
  if projected then pointKernel (wproj D w) else fun a b => w (a+b)

lemma sheet_as_pair (projected : Bool) (D : Finset (X p)) (hD : 1 ∉ D) (f g w : ZMod p → ℂ)
    (hf : f 0 = 0) (hg : g 0 = 0) (hw : w 0 = 0) :
    sheetBlock projected D f g w = pairForm f g (sheetPair projected D w) := by
  cases projected
  · exact full_recovery f g w hf hg hw
  · exact dense_point D hD f g w hf hg

/-- For either the untrimmed sum or the common projection, recover the labelled input pairs.
Use one invocation per pair of halves and w c = sheet (i+j+c).
The arithmetic weights enter as f and g and can have arbitrary complex signs. -/
theorem labelled_recovery (projected : Bool) (D : Finset (X p)) (hD : 1 ∉ D)
    (A : Finset ι) (B : Finset ι') (β : κ → ℂ) (γ : ℕ → ℓ → ℂ) (n Z : ℕ)
    (u : ι → ZMod p) (v : ι' → ZMod p) (x : ι → ℕ) (y : ι' → ℕ)
    (f : ι → ℂ) (g : ι' → ℂ) (R : ι → ι' → ℂ)
    (z : ι → κ → ℂ) (z' : ι' → κ → ℂ) (e : ZMod p → ℓ → ℂ)
    (w : ℕ → ZMod p → ℂ)
    (hu : ∀ a ∈ A, u a ≠ 0) (hv : ∀ b ∈ B, v b ≠ 0) (hw : ∀ c, w c 0 = 0)
    (hx : ∀ a ∈ A, 0 < x a ∧ x a ≤ n)
    (hβ : ∀ a ∈ A, ∀ b ∈ B, (∑ k, β k * z a k * z' b k) = R a b)
    (hγ : ∀ c ∈ range 2, ∀ s t : ZMod p, (∑ l, γ c l * e s l * e t l) =
      if (s.val+t.val)/p = c then (1 : ℂ) else 0) :
    foldGates β γ n Z (fun k d c l => sheetBlock projected D
      (labelledInput A u x f z e k d l) (labelledInput B v y g z' e k d l) (w c)) =
    ∑ a ∈ A, ∑ b ∈ B, (if (x a).gcd (y b) ≤ Z then (1 : ℂ) else 0) * R a b * f a * g b *
      sheetPair projected D (w (((u a).val+(v b).val)/p)) (u a) (v b) := by
  have hf (k : κ) (d : ℕ) (l : ℓ) : labelledInput A u x f z e k d l 0 = 0 :=
    collect_zero A u _ hu
  have hg (k : κ) (d : ℕ) (l : ℓ) : labelledInput B v y g z' e k d l 0 = 0 :=
    collect_zero B v _ hv
  have h (k : κ) (d c : ℕ) (l : ℓ) := sheet_as_pair projected D hD _ _ (w c)
    (hf k d l) (hg k d l) (hw c)
  simp_rw [h]
  exact fold_atoms A B β γ n Z u v x y f g R z z' e
    (fun c => sheetPair projected D (w c)) hx hβ hγ

end LabelledRecovery

/- Extra support and gate identities in Sections 18 and 19. -/
section NarrowSupport
open DirichletCharacter
variable {q u r : ℕ} [NeZero q]

omit [NeZero q] in
lemma quotient_dvd {χ ψ : X q} (hχ : χ.conductor ∣ r) (hψ : ψ.conductor ∣ r) :
    (χ⁻¹ * ψ).conductor ∣ r := by
  have h := conductor_mul_dvd_lcm_conductor χ⁻¹ ψ
  rw [conductor_inv] at h
  exact h.trans (Nat.lcm_dvd hχ hψ)

lemma target_pair_dvd (b : ZMod q) (hu : u ∣ q) (he : b * (u : ZMod q) = 0)
    (χ ψ ψ' : X q) (hψ : ψ.conductor ∣ r) (hψ' : ψ'.conductor ∣ r)
    (h : af (⇑(χ*ψ)) b ≠ 0) (h' : af (⇑(χ*ψ')) b ≠ 0) :
    (ψ⁻¹ * ψ').conductor ∣ r.gcd u := by
  have d := conductor_dvd_of_mem_conductorSet _ (target_descends b hu he (χ*ψ) h)
  have d' := conductor_dvd_of_mem_conductorSet _ (target_descends b hu he (χ*ψ') h')
  have t := quotient_dvd d d'
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at t
  exact Nat.dvd_gcd (quotient_dvd hψ hψ') t

/-- Fixed-row degree in a restricted conductor group. Uses only r | q and u | q. -/
theorem restricted_degree (b : ZMod q) (hu : u ∣ q) (he : b * (u : ZMod q) = 0)
    (hr : r ∣ q) (χ : X q) :
    (univ.filter (fun ψ : X q => ψ.conductor ∣ r ∧ af (⇑(χ*ψ)) b ≠ 0)).card ≤
      (r.gcd u).totient := by
  let S := univ.filter (fun ψ : X q => ψ.conductor ∣ r ∧ af (⇑(χ*ψ)) b ≠ 0)
  change S.card ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨ψ,hψ⟩ := hs
    obtain ⟨hrψ,hbψ⟩ := (mem_filter.mp hψ).2
    have hd : r.gcd u ∣ q := (Nat.gcd_dvd_left r u).trans hr
    let _ : NeZero (r.gcd u) := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
    let f : X (r.gcd u) → X q := fun ξ => ψ * changeLevel hd ξ
    have sub : S ⊆ univ.image f := by
      intro ψ' hψ'
      obtain ⟨hrψ',hbψ'⟩ := (mem_filter.mp hψ').2
      have hv := target_pair_dvd b hu he χ ψ ψ' hrψ hrψ' hbψ hbψ'
      have hh : (ψ⁻¹ * ψ').FactorsThrough (r.gcd u) :=
        (mem_conductorSet_iff_conductor_dvd _ hd).mpr hv
      obtain ⟨d,ξ,hx⟩ := hh
      refine mem_image.mpr ⟨ξ,mem_univ _,?_⟩
      change ψ * changeLevel d ξ = ψ'
      rw [← hx, mul_inv_cancel_left]
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact le_of_eq (card_eq_totient_of_hasEnoughRootsOfUnity ℂ _)
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    exact Nat.zero_le _

omit [NeZero q] in
/-- Formula (141) after multiplication by the allocated divisor. -/
theorem reduced_gcd_exact {l g : ℕ} (hq : q = g*u) (hl : l ∣ q) :
    l * Nat.gcd (q/l) u = u * Nat.gcd l g := by
  rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' hl,hq,Nat.gcd_comm,
    mul_comm g u,mul_comm l u,Nat.gcd_mul_left]

end NarrowSupport

section Vaughan
open ArithmeticFunction

def truncA (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ D then f k else 0, by simp⟩

def restA (D : ℕ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℝ) - truncA moebius D) *
    (vonMangoldt - truncA vonMangoldt D) * zeta

def mainA (D : ℕ) : ArithmeticFunction ℝ :=
  truncA moebius D * ArithmeticFunction.log -
    truncA moebius D * truncA vonMangoldt D * zeta + truncA vonMangoldt D

/-- Exact main term plus two long factors, at any cutoff. -/
theorem vaughan (D : ℕ) : mainA D + restA D = vonMangoldt := by
  rw [mainA,restA,← vonMangoldt_mul_zeta]
  have h := coe_moebius_mul_coe_zeta (R := ℝ)
  calc
    _ = vonMangoldt + ((moebius : ArithmeticFunction ℝ) * zeta - 1) *
          (vonMangoldt - truncA vonMangoldt D) := by ring
    _ = _ := by rw [h,sub_self,zero_mul,add_zero]

theorem vaughan_pair (D E m v : ℕ) :
    mainA D m * vonMangoldt v + vonMangoldt m * mainA E v - mainA D m * mainA E v =
    vonMangoldt m * vonMangoldt v - restA D m * restA E v := by
  have h (d k : ℕ) : mainA d k + restA d k = vonMangoldt k := by
    exact DFunLike.congr_fun (vaughan d) k
  rw [← h D m,← h E v]
  ring

theorem varying_truncation {a C b d : ℕ} (ha : 0 < a) :
    ((C / a).sqrt < b ∧ (C / a).sqrt < d) ↔ C < a * min b d ^ 2 := by
  rw [← lt_min_iff, Nat.sqrt_lt, Nat.div_lt_iff_lt_mul ha,pow_two,mul_comm a]

end Vaughan

/- Quadratic form version of the matrix-norm iteration in (159)-(161). -/
section MatrixIteration
variable {ι : Type*}

def FormBound (s : Finset ι) (T : ι → ι → ℝ) (A : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
  (∑ i ∈ s, ∑ j ∈ s, x i * x j * T i j) ≤ A * ∑ i ∈ s, (x i)^2

lemma form_dominate (s : Finset ι) (T U : ι → ι → ℝ) (A : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, T i j ≤ U i j)
    (hu : FormBound s U A) : FormBound s T A := by
  intro x hx
  refine le_trans ?_ (hu x hx)
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (hx i) (hx j))

lemma form_add_family {κ : Type*} (s : Finset ι) (u : Finset κ)
    (U : κ → ι → ι → ℝ) (A : κ → ℝ)
    (h : ∀ k ∈ u, FormBound s (U k) (A k)) :
    FormBound s (fun i j => ∑ k ∈ u, U k i j) (∑ k ∈ u, A k) := by
  intro x hx
  rw [sum_mul]
  simp only [mul_sum]
  have hh : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ u, x i * x j * U k i j) =
       ∑ k ∈ u, ∑ i ∈ s, ∑ j ∈ s, x i * x j * U k i j := by
    rw [sum_comm (s := u) (t := s)]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hh]
  refine sum_le_sum fun k hk => ?_
  simpa only [mul_sum] using h k hk x hx

/-- A bound on the two-step form suffices to bound the one-step form.
The estimate is needed only for nonnegative input vectors. -/
theorem path_form (s : Finset ι) (T : ι → ι → ℝ) (A : ℝ)
    (hA : 0 < A) (hsymm : ∀ i j, T i j = T j i)
    (h : FormBound s (fun i k => ∑ j ∈ s, T i j * T j k) (A^2)) :
    FormBound s T A := by
  intro x hx
  let y := fun j => ∑ i ∈ s, x i * T i j
  have hsq : (∑ j ∈ s, y j ^ 2) ≤ A^2 * ∑ i ∈ s, (x i)^2 := by
    refine le_trans (le_of_eq ?_) (h x hx)
    unfold y
    simp only [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [hsymm k j]
    ring
  have hxy : (∑ i ∈ s, ∑ j ∈ s, x i * x j * T i j) = ∑ j ∈ s, x j * y j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold y
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have one (j : ι) : (2*A) * (x j * y j) ≤ A^2 * x j ^ 2 + y j ^ 2 := by
    linarith only [sq_nonneg (A*x j-y j)]
  have both := sum_le_sum (s := s) (fun j _ => one j)
  simp only [← mul_sum,sum_add_distrib] at both
  rw [hxy]
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  linarith only [hsq,both]

end MatrixIteration

/- The Gram estimate used for the fourth moment in Section 18.
Use the tensor square instead of the conjugate tensor square. The entry moduli agree. -/
section TensorGram
open scoped TensorProduct
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma schur_symmetric (s : Finset ι) (K : ι → ι → ℝ) (A : ℝ) (x : ι → ℝ)
    (hs : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (ha : ∀ i ∈ s, (∑ j ∈ s, K i j) ≤ A) :
    (∑ i ∈ s, ∑ j ∈ s, x i * x j * K i j) ≤ A * ∑ i ∈ s, (x i)^2 := by
  have h (i j : ι) :
      2 * (x i * x j * K i j) ≤ x i ^ 2 * K i j + x j ^ 2 * K j i := by
    rw [hs j i]
    linarith only [mul_nonneg (sq_nonneg (x i - x j)) (hn i j)]
  have hu : (∑ i ∈ s, ∑ j ∈ s, x i ^ 2 * K i j) ≤ A * ∑ i ∈ s, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum,mul_comm A]
    exact mul_le_mul_of_nonneg_left (ha i hi) (sq_nonneg _)
  have hh := sum_le_sum (s := s) (fun i _ => sum_le_sum (s := s) (fun j _ => h i j))
  simp only [← mul_sum, sum_add_distrib] at hh
  have he : (∑ i ∈ s, ∑ j ∈ s, x j ^ 2 * K j i) =
      ∑ i ∈ s, ∑ j ∈ s, x i ^ 2 * K i j := sum_comm
  simp only [← mul_sum] at he hu
  linarith only [hu,he,hh]

lemma synthesis_form_bound (s : Finset ι) (v : ι → E) (A : ℝ) (a : ι → ℂ)
    (ha : FormBound s (fun i j => ‖inner ℂ (v i) (v j)‖) A) :
    ‖∑ i ∈ s, a i • v i‖^2 ≤ A * ∑ i ∈ s, ‖a i‖^2 := by
  let z := ∑ i ∈ s, a i • v i
  have hn : ‖z‖^2 = ‖inner ℂ z z‖ := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    change ‖z‖^2 = ‖(↑‖z‖ : ℂ)‖^2
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  rw [hn]
  unfold z
  rw [sum_inner]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (ha (fun i => ‖a i‖) (fun _ => norm_nonneg _))
  refine sum_le_sum fun i _ => ?_
  rw [inner_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  simp only [inner_smul_left,inner_smul_right,norm_mul,starRingEnd_apply,norm_star]
  ring

theorem analysis_form_bound (s : Finset ι) (v : ι → E) (x : E) (A : ℝ) (hA : 0 ≤ A)
    (ha : FormBound s (fun i j => ‖inner ℂ (v i) (v j)‖) A) :
    (∑ i ∈ s, ‖inner ℂ (v i) x‖^2) ≤ A * ‖x‖^2 := by
  let a := fun i => inner ℂ (v i) x
  let z := ∑ i ∈ s, a i • v i
  let B := ∑ i ∈ s, ‖a i‖^2
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : inner ℂ z x = (B : ℂ) := by
    unfold B z
    rw [sum_inner,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_left]
    change (starRingEnd ℂ) (a i) * a i = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h1 : B ≤ ‖z‖ * ‖x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) z x
    rwa [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB] at h
  have h2 : ‖z‖ ^ 2 ≤ A * B := synthesis_form_bound s v A a ha
  change B ≤ _
  rcases hB.eq_or_lt with hb|hb
  · rw [← hb]
    exact mul_nonneg hA (sq_nonneg _)
  · apply le_of_mul_le_mul_left _ hb
    calc
      B * B = B^2 := (sq _).symm
      _ ≤ (‖z‖ * ‖x‖)^2 := pow_le_pow_left₀ hB h1 2
      _ = ‖z‖^2 * ‖x‖^2 := mul_pow _ _ _
      _ ≤ A * B * ‖x‖^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = B * (A * ‖x‖^2) := by ring

/-- Inequality (161), valid also in infinite-dimensional complex inner product spaces. -/
theorem tensor_fourth_form (s : Finset ι) (v : ι → E) (x : E) (A : ℝ) (hA : 0 ≤ A)
    (ha : FormBound s (fun i j => ‖inner ℂ (v i) (v j)‖^2) A) :
    (∑ i ∈ s, ‖inner ℂ (v i) x‖^4) ≤ A * ‖x‖^4 := by
  let w := fun i => v i ⊗ₜ[ℂ] v i
  have ht : FormBound s (fun i j => ‖inner ℂ (w i) (w j)‖) A := by
    simpa only [w,TensorProduct.inner_tmul,norm_mul,pow_two] using ha
  have h := analysis_form_bound s w (x ⊗ₜ[ℂ] x) A hA ht
  have hp (a : ℝ) : (a*a)^2 = a^4 := by ring
  simpa only [w,TensorProduct.inner_tmul,norm_mul,TensorProduct.norm_tmul,hp] using h

/-- The row-sum corollary (133). -/
theorem tensor_fourth (s : Finset ι) (v : ι → E) (x : E) (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, (∑ j ∈ s, ‖inner ℂ (v i) (v j)‖^2) ≤ A) :
    (∑ i ∈ s, ‖inner ℂ (v i) x‖^4) ≤ A * ‖x‖^4 := by
  apply tensor_fourth_form s v x A hA
  intro y _
  exact schur_symmetric s _ A y (fun i j => congrArg (fun r : ℝ => r^2)
    (norm_inner_symm (v i) (v j))) (fun i j => sq_nonneg _) ha

end TensorGram

/- Integer geometry behind (129). No triangulation or asymptotic claim is implicit. -/
section Resonances

def rem2 (x y : ℝ) (a b c : ℤ) := a*x-b*y-c

lemma int_small_eq_zero {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
  have h : |z| < (1 : ℤ) := by exact_mod_cast hz
  have hh := abs_lt.mp h
  omega

lemma two_minor_bound {a b c d X Y : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ Y)
    (hc : |c| ≤ X) (hd : |d| ≤ Y) :
    |a*b-c*d| ≤ 2*X*Y := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hx := (abs_nonneg a).trans ha
  linarith only [mul_le_mul ha hb (abs_nonneg b) hx, mul_le_mul hc hd (abs_nonneg d) hx]

/-- The integer determinant of any three points in a thin resonance box vanishes. -/
theorem resonance_coplanar {M δ x y : ℝ} (hm : 0 ≤ M) (hd : 24*M^2*δ < 1)
    {a b c d e f g h k : ℤ}
    (ha : |(a : ℝ)| ≤ 2*M) (hb : |(b : ℝ)| ≤ 2*M)
    (hD : |(d : ℝ)| ≤ 2*M) (he : |(e : ℝ)| ≤ 2*M)
    (hg : |(g : ℝ)| ≤ 2*M) (hh : |(h : ℝ)| ≤ 2*M)
    (h1 : |rem2 x y a b c| ≤ δ) (h2 : |rem2 x y d e f| ≤ δ)
    (h3 : |rem2 x y g h k| ≤ δ) :
    (d*h-g*e)*c + (g*b-a*h)*f + (a*e-d*b)*k = 0 := by
  have term {A B t : ℝ} (hA : |A| ≤ 2*M) (hB : |B| ≤ 2*M)
      {C D : ℝ} (hC : |C| ≤ 2*M) (hD' : |D| ≤ 2*M) (ht : |t| ≤ δ) :
      |(A*B-C*D)*t| ≤ 8*M^2*δ := by
    have hn : 0 ≤ 2*(2*M)*(2*M) := by positivity
    rw [abs_mul]
    convert mul_le_mul (two_minor_bound hA hB hC hD') ht (abs_nonneg _) hn using 1
    ring
  have hM := term hD hh hg he h1
  have hN := term hg hb ha hh h2
  have hO := term ha he hD hb h3
  apply int_small_eq_zero
  have eq : (↑((d*h-g*e)*c + (g*b-a*h)*f + (a*e-d*b)*k) : ℝ) =
      - (((d:ℝ)*h-g*e)*rem2 x y a b c + ((g:ℝ)*b-a*h)*rem2 x y d e f +
          ((a:ℝ)*e-d*b)*rem2 x y g h k) := by
    unfold rem2
    push_cast
    ring
  rw [eq,abs_neg]
  refine (abs_add_le _ _).trans_lt ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans_lt ?_
  linarith only [hM,hN,hO,hd]

/-- A projected determinant cannot vanish in a nondegenerate triangle.
If it is small, another projected component is large by the minor-arc condition. -/
theorem resonance_minor {M δ x y R ε : ℝ} (hd : 8*M*δ < 1)
    (hx : ∀ D z : ℤ, D ≠ 0 → |(D : ℝ)| ≤ R → ε < |(D : ℝ)*x-z|)
    {a b c d e f : ℤ} (ha : |(a : ℝ)| ≤ 2*M) (hb : |(b : ℝ)| ≤ 2*M)
    (hD : |(d : ℝ)| ≤ 2*M) (he : |(e : ℝ)| ≤ 2*M)
    (h1 : |rem2 x y a b c| ≤ 2*δ) (h2 : |rem2 x y d e f| ≤ 2*δ)
    (hn : a*e-d*b ≠ 0 ∨ a*f-d*c ≠ 0 ∨ b*f-e*c ≠ 0) :
    (a*e-d*b ≠ 0) ∧
    (R < |(↑(a*e-d*b) : ℝ)| ∨
      ε < |(e : ℝ)*rem2 x y a b c-b*rem2 x y d e f|) := by
  have equ : (e : ℝ)*rem2 x y a b c-b*rem2 x y d e f =
      (↑(a*e-d*b) : ℝ)*x - ↑(e*c-b*f) := by
    unfold rem2
    push_cast
    ring
  have eqv : (d : ℝ)*rem2 x y a b c-a*rem2 x y d e f =
      (↑(a*e-d*b) : ℝ)*y - ↑(d*c-a*f) := by
    unfold rem2
    push_cast
    ring
  have hne : a*e-d*b ≠ 0 := by
    intro h
    have hu := two_minor_bound he h1 hb h2
    have hv := two_minor_bound hD h1 ha h2
    rw [equ,h,Int.cast_zero,zero_mul,zero_sub,abs_neg] at hu
    rw [eqv,h,Int.cast_zero,zero_mul,zero_sub,abs_neg] at hv
    have hu' := int_small_eq_zero (hu.trans_lt (by linarith only [hd]))
    have hv' := int_small_eq_zero (hv.trans_lt (by linarith only [hd]))
    exact hn.elim (fun hh => hh h)
      (fun hh => hh.elim (fun hs => hs (sub_eq_zero.mpr (sub_eq_zero.mp hv').symm))
        (fun hs => hs (sub_eq_zero.mpr (sub_eq_zero.mp hu').symm)))
  refine ⟨hne,or_iff_not_imp_left.mpr fun h => ?_⟩
  rw [equ]
  exact hx _ _ hne (le_of_not_gt h)

end Resonances

/- The two large prime labels in (152) and the support condition (153). -/
section MergedLocations

def mobTail (D n : ℕ) : ℂ := ∑ d ∈ n.divisors with D < d, mob d

theorem marked_tail {D h P : ℕ} (hp : P.Prime) (hh : 0 < h) (hhD : h ≤ D)
    (hD : D < P) :
    mobTail D (P*h) = if h = 1 then -1 else 0 := by
  have pe := hp.pos
  have hn : 1 < P*h := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hh)
  have eq : ((P*h).divisors.filter fun d => ¬ D < d) = h.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, not_lt]
    constructor
    · rintro ⟨⟨hd, hz⟩,le⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hc : P.Coprime d := hp.coprime_iff_not_dvd.mpr (by
        intro hdv
        have hle := Nat.le_of_dvd hdpos hdv
        omega)
      exact ⟨hc.symm.dvd_of_dvd_mul_left hd,hh.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd P,by omega⟩,(Nat.le_of_dvd hh hd).trans hhD⟩
  have hsum := sum_filter_add_sum_filter_not (P*h).divisors (fun d => D < d) mob
  rw [eq] at hsum
  change mobTail D (P*h) + (∑ d ∈ h.divisors, mob d) = _ at hsum
  have hs (n : ℕ) : (∑ d ∈ n.divisors, mob d) = if n = 1 then 1 else 0 :=
    mobius_sum n
  rw [hs h,hs (P*h),ite_eq_right hn.ne'] at hsum
  rw [eq_sub_iff_add_eq.mpr hsum]
  split <;> simp

theorem two_prime_marks {D h P b : ℕ} (hp : P.Prime) (hb : b.Prime)
    (hh : 0 < h) (hhD : h ≤ D) (hP : D < P) (hbD : D < b) (L R : ℂ) :
    L * mobTail D (P*h) + R * mobTail D (b*h) =
      if h = 1 then -(L+R) else 0 := by
  rw [marked_tail hp hh hhD hP, marked_tail hb hh hhD hbD]
  split <;> ring

theorem support_cutoff {a b r C s P : ℕ} (ha : 0 < a)
    (hb : (C / a).sqrt < b) (hr : (C / a).sqrt < r)
    (hspos : 0 < s) (hp : P.Prime) (hd : P ∣ b*r*s) :
    a*C < (a*((b*r*s)/P))^2 := by
  have hx : P*(b*r*s/P) = b*r*s := Nat.mul_div_cancel' hd
  have he : (C / a).sqrt < b*r*s/P := by
    have hpos : 0 < b*r*s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hspos
    have hv : 0 < b*r*s/P := by
      apply Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos
    rcases hp.dvd_mul.mp hd with hbr|hs
    · rcases hp.dvd_mul.mp hbr with hpb|hpr
      · have hrd : r ∣ b*r*s/P := by
          obtain ⟨z,hz⟩ := hpb
          refine ⟨z*s, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
          rw [hx,hz]
          ring
        exact hr.trans_le (Nat.le_of_dvd hv hrd)
      · have hbd : b ∣ b*r*s/P := by
          obtain ⟨z,hz⟩ := hpr
          refine ⟨z*s,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
          rw [hx,hz]
          ring
        exact hb.trans_le (Nat.le_of_dvd hv hbd)
    · have hbd : b ∣ b*r*s/P := by
        obtain ⟨z,hz⟩ := hs
        refine ⟨r*z,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hx,hz]
        ring
      exact hb.trans_le (Nat.le_of_dvd hv hbd)
  rw [Nat.sqrt_lt,Nat.div_lt_iff_lt_mul ha] at he
  convert Nat.mul_lt_mul_of_pos_left he ha using 1
  ring

end MergedLocations

/- Composition of two resonance directions, (157)-(159). -/
section Paths

theorem path_identity (x y z : ℝ) (a b c d e f : ℤ) :
    rem2 x z (a*d) (b*e) (d*c+b*f) =
    d * rem2 x y a b c + b * rem2 y z d e f := by
  unfold rem2
  push_cast
  ring

theorem path_error (x y z : ℝ) (a b c d e f : ℤ) (R S : ℝ)
    (h : |rem2 x y a b c| ≤ R) (h' : |rem2 y z d e f| ≤ S) :
    |rem2 x z (a*d) (b*e) (d*c+b*f)| ≤ |(d : ℝ)| * R + |(b : ℝ)| * S := by
  rw [path_identity x y z]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h' (abs_nonneg _))

/-- All three coordinates, including the integer translation. -/
theorem path_common (a b c d e f : ℤ) :
    let g : ℤ := Int.gcd b d
    g ∣ a*d ∧ g ∣ b*e ∧ g ∣ d*c + b*f := by
  have hb := Int.gcd_dvd_left b d
  have hd := Int.gcd_dvd_right b d
  exact ⟨dvd_mul_of_dvd_right hd a,dvd_mul_of_dvd_left hb e,
    dvd_add (dvd_mul_of_dvd_left hd c) (dvd_mul_of_dvd_left hb f)⟩

/-- Distinct translations with the same composed label are separated modulo b. -/
theorem path_divisibility (b c c' d f f' : ℤ) (he : d*c + b*f = d*c' + b*f') :
    b ∣ (Int.gcd b d : ℤ) * (c-c') := by
  rw [Int.gcd_eq_gcd_ab]
  have hd : d*(c-c') = b*(f'-f) := by linarith only [he]
  refine ⟨Int.gcdA b d * (c-c') + Int.gcdB b d * (f'-f),?_⟩
  calc
    _ = b*(Int.gcdA b d*(c-c')) + (d*(c-c'))*Int.gcdB b d := by ring
    _ = _ := by rw [hd]; ring

/-- In particular the path count pays at most one factor of the middle gcd per
     complete length-b interval of translations. -/
theorem path_separation (b c c' d f f' : ℤ) (hb : 0 < b) (hc : c ≠ c')
    (he : d*c + b*f = d*c' + b*f') :
    b ≤ (Int.gcd b d : ℤ) * |c-c'| := by
  have hg : 0 < (Int.gcd b d : ℤ) := by
    have g := Int.gcd_dvd_left b d
    have hne : (Int.gcd b d : ℤ) ≠ 0 := by
      intro h
      rw [h,zero_dvd_iff] at g
      exact hb.ne' g
    exact lt_of_le_of_ne (by positivity) (Ne.symm hne)
  have nh := mul_ne_zero hg.ne' (sub_ne_zero.mpr hc)
  obtain ⟨z,hz⟩ := path_divisibility b c c' d f f' he
  have hh : z ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    exact nh hz
  have hzabs := abs_pos.mpr hh
  have h1 : 1 ≤ |z| := by omega
  have hz' := congrArg abs hz
  rw [abs_mul,abs_of_pos hg,abs_mul,abs_of_pos hb] at hz'
  rw [hz']
  exact le_mul_of_one_le_right hb.le h1

end Paths

section Shifted

/- (177). The actual carry is determined by the representatives;
   it need not be the label in the outer summation. -/
theorem carry_offset (m u v : ℕ) (i j c : ℤ) :
    (i+j+c) * m + (↑((u+v) % m) : ℤ) - 2 * m =
    i * m + u + (j * m + v) -
      ((2 + (↑((u+v) / m) : ℤ) - c) * m) := by
  have h : (↑((u+v) % m) : ℤ) + m * (↑((u+v) / m) : ℤ) = u + v := by
    exact_mod_cast Nat.mod_add_div (u+v) m
  linarith only [h]

theorem shifted_targets (m u v c : ℕ) (hu : u < m) (hv : v < m) (hc : c ≤ 1) :
    let t := (2 + (↑((u+v) / m) : ℤ) - c) * m
    t = m ∨ t = 2 * m ∨ t = 3 * m := by
  have hd : (u+v) / m < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have small : ∀ x : ℕ, x < 2 → x = 0 ∨ x = 1 := by omega
  have hd' := small _ hd
  have hc' : c = 0 ∨ c = 1 := by omega
  dsimp only
  rcases hd' with h|h <;> rcases hc' with b|b <;> rw [h,b] <;> norm_num

variable {q : ℕ} [NeZero q]

/-- Convolution on the frequency side, with arbitrary weights on the two gates. -/
theorem shifted_weight (w d V : ZMod q → ℝ) :
    (∑ l, w l * (∑ r, d r * V (l+r))) =
      ∑ s, (∑ l, w l * d (s-l)) * V s := by
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f := fun s l => w l * (d (s-l) * V s))]
  refine sum_congr rfl fun l _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft l) (fun s => w l * (d (s-l) * V s))]
  simp [Equiv.addLeft]

/-- One atom of (178). The integer offset is allowed to vanish off the gate. -/
lemma shifted_atom (D : ZMod q → ℂ) (l : ZMod q) (t a : ℤ) :
    ZMod.stdAddChar (l*(t : ZMod q)) * D t =
    ∑ r : ZMod q, cyclicCoeff D r * ZMod.stdAddChar ((l+r)*(a : ZMod q)) *
      ZMod.stdAddChar ((l+r)*((t-a : ℤ) : ZMod q)) := by
  calc
    _ = ZMod.stdAddChar (l*(t : ZMod q)) *
          (∑ r : ZMod q, cyclicCoeff D r * ZMod.stdAddChar (r*(t : ZMod q))) := by
            rw [cyclic_recovery]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_assoc (cyclicCoeff D r),
        ← AddChar.map_add_eq_mul]
      rw [show (l+r)*(a : ZMod q)+(l+r)*((t-a : ℤ) : ZMod q) =
            l*(t : ZMod q)+r*(t : ZMod q) by push_cast; ring,
          AddChar.map_add_eq_mul]
      ring

/-- Finite Fourier form of (178), for one choice of actual carry.
Take t = u+v, a = N'-(i+j)p, F = the product of both input weights and J = J_W.
The left side uses the complete-circle term with the correct sign at offset zero. -/
theorem shifted_gate {ι : Type*} [Fintype ι] (t : ι → ℤ) (F : ι → ℂ)
    (D : ZMod q → ℂ) (J : ℤ → ℂ) (l : ZMod q) (a : ℤ)
    (hD : ∀ x, t x - a = 0 → D (t x) = 0) :
    (∑ x, F x * ZMod.stdAddChar (l*(t x : ZMod q)) * D (t x) *
      ((if t x - a = 0 then 1 else 0) - J (t x - a))) =
    - ∑ r : ZMod q, cyclicCoeff D r * ZMod.stdAddChar ((l+r)*(a : ZMod q)) *
      ∑ x, F x * J (t x - a) * ZMod.stdAddChar ((l+r)*((t x-a : ℤ) : ZMod q)) := by
  simp only [mul_sum]
  rw [sum_comm (f := fun (r : ZMod q) (x : ι) =>
    cyclicCoeff D r * ZMod.stdAddChar ((l+r)*(a : ZMod q)) *
    (F x * J (t x - a) * ZMod.stdAddChar ((l+r)*((t x-a : ℤ) : ZMod q)))),
    ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : F x * ZMod.stdAddChar (l*(t x : ZMod q)) * D (t x) *
      ((if t x - a = 0 then 1 else 0) - J (t x - a)) =
      -(F x * J (t x - a) * (ZMod.stdAddChar (l*(t x : ZMod q)) * D (t x))) := by
    by_cases hz : t x-a = 0
    · simp [hD x hz]
    · rw [ite_eq_right hz]
      ring
  rw [h,shifted_atom D l (t x) a,mul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  ring

end Shifted

end
end B22Finite
end UnitB22Finite

end B22V3Proof
