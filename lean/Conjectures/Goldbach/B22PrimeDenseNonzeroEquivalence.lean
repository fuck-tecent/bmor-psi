import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part11
import Conjectures.Goldbach.B22MoebiusLogSavingInput

set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence : (
by
 classical
 exact
  let E := fun t:ℝ => Complex.exp (((2 * Real.pi * t:ℝ):ℂ) * Complex.I)
  let U := fun n:ℕ => ⌊(n:ℝ) ^ (1 / 16:ℝ)⌋₊
  let B₁ := fun n:ℕ => ⌊(n:ℝ) ^ (1 / 4:ℝ)⌋₊
  let B₂ := fun n:ℕ => ⌊(n:ℝ) ^ (1 / 3:ℝ)⌋₊
  let H:ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
  let W := fun n:ℕ => {t:ℝ | ∃ q a:ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
   Nat.Coprime a q ∧ |t - (a:ℝ) / (q:ℝ)| ≤ (H n:ℝ) / ((q:ℝ) * (n:ℝ))}
  let μ := fun d:ℕ => ((ArithmeticFunction.moebius d:ℤ):ℝ)
  let A := fun n:ℕ => (Finset.range (n + 1)).sigma fun m =>
   (m.divisors.filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a)).sigma fun a =>
    a.divisors.filter fun d => d ≤ U n
  let I := fun (n:ℕ) (h:ℤ) =>
   intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h:ℝ) * x)) t)
    (0:ℝ) 1 MeasureTheory.volume
  let Atom := Σ _:ℕ, Σ _:ℕ, ℕ
  let weight := fun (f:ℕ → ℕ → ℝ) (a:Atom) => ((-μ a.2.2 * f a.2.1 (a.1 / a.2.1):ℝ):ℂ)
  let selected := fun (n:ℕ) (r t:Atom) => (max r.2.1 t.2.1:ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50:ℝ)) * (min r.2.1 t.2.1:ℝ)
  let AF := ArithmeticFunction
  let M := (ArithmeticFunction.moebius:AF ℝ)
  let mangoldt:AF ℝ := ArithmeticFunction.vonMangoldt
  let zeta:AF ℝ := (ArithmeticFunction.zeta:AF ℝ)
  let trunc:ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
   ⟨fun k => if k ≤ D then f k else 0, by simp⟩
  let cap := fun n:ℕ => U n * ⌊(n:ℝ) ^ (111 / 256:ℝ)⌋₊
  let D := fun (n a:ℕ) => Nat.sqrt (cap n / a)
  let R := fun (n a k:ℕ) =>
   (show AF ℝ from
    (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
  let choose := fun {α:Type} (P:Prop) (x y:α) => @ite α P (Classical.propDecidable P) x y
  let G := fun (n:ℕ) (u v:ℕ → ℕ → ℝ) =>
   ∑ r ∈ A n, ∑ t ∈ A n,
    @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
     (weight u r *
      weight v t * I n ((r.1:ℤ) + t.1 - n)) 0
  let F := fun n:ℕ => G n (R n) (R n)
  let Y := fun n:ℕ => ⌊(n:ℝ) ^ (1 / 48:ℝ)⌋₊
  let goodPhysical := fun n m:ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
  let floorLow := fun n:ℕ => ⌊(n:ℝ) ^ (5 / 8:ℝ)⌋₊
  let floorEdge := fun n:ℕ => ⌊(n:ℝ) ^ (4 / 5:ℝ)⌋₊
  let lowPhysical := fun n x y:ℕ =>
   let level := (floorLow n)
   x ≤ level ∨ y ≤ level
  let endpoint := fun n m:ℕ =>
   let level := floorEdge n
   m ≤ level ∨ 2 * n - level ≤ m
  let exceptional := fun X:ℕ =>
   (@Finset.filter ℕ Even Nat.instDecidablePredEven (Finset.Icc X (2 * X))).filter (fun n =>
    (X:ℝ) / (2 * (1 + Real.log (X:ℝ))) ≤ ‖F n‖)
  let logBudget := fun n:ℕ => 1 + Real.log ((n:ℝ) + 2)
  let logCutoff := fun n:ℕ => ⌊(n:ℝ) ^ (2 / 3:ℝ) / logBudget n ^ (261 + (1:ℕ))⌋₊
  let close := fun n J m:ℕ => m ≠ n ∧ ((m:ℤ) - (n:ℤ)).natAbs ≤ J
  let largeGcd := fun n m:ℕ =>
   m ≠ n ∧ ⌊(n:ℝ) ^ (3 / 8:ℝ)⌋₊ < ((m:ℤ) - (n:ℤ)).natAbs.gcd n
  let interiorCut := fun n x y:ℕ =>
   ¬close n (B₁ n) (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
  let widerCut := fun n x y:ℕ =>
   interiorCut n x y ∧ ¬close n (floorLow n) (x + y)
  let gcdCut := fun n x y:ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
  let logInteriorCut := fun n x y:ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
  let Label := fun n a:ℕ => ⌊(8 * (B₂ n:ℝ) ^ 2) * Real.log (a:ℝ)⌋
  let ratioModulus := fun n:ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
  let goodRest := fun n a j:ℕ =>
   choose (goodPhysical n (a * j)) (R n a j) 0
  let independentAt := fun (n:ℕ) (P:ℕ → ℕ → Prop) =>
   ∑ a ∈ A n, ∑ b ∈ A n,
    @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
     (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
     (weight (goodRest n) a *
      weight (goodRest n) b * I n ((a.1:ℤ) + b.1 - n)) 0
  let independent := fun n:ℕ =>
   independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
  let divisorIndicator:ℕ → AF ℂ := fun Z =>
   ⟨fun m => if Z < m then 1 else 0, by simp⟩
  let commonCoeff := fun (Z d:ℕ) =>
   (if d = 1 then (1:ℂ) else 0) -
    ((ArithmeticFunction.moebius:AF ℂ) * divisorIndicator Z) d
  let interiorGap := fun n:ℕ =>
   max (B₁ n) (max (floorLow n) (logCutoff n))
  let totalGate := fun n m:ℕ =>
   let edge := floorEdge n
   edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
  let small := fun P:ℝ → ℕ → Prop =>
   ∀ e > 0, ∃ X:ℕ, ∀ k n, X ≤ 2 ^ k → n ∈ exceptional (2 ^ k) → P e n
  small (fun e n =>
   ∀ p:ℕ, ∀ hp:p.Prime, n = 2 * p →
   letI:Fact p.Prime := ⟨hp⟩
   let target := 2 * p
   let modulus := ratioModulus target
   letI:NeZero modulus := ⟨Nat.succ_ne_zero _⟩
   let Carry := ZMod (2 * p + 1)
   let Ratio := ZMod modulus
   let Char := DirichletCharacter ℂ p
   let bits := Finset.range 2
   let leftPhase := fun (k:Ratio) (a:ℕ) =>
    ZMod.stdAddChar (k * (Label target a:Ratio))
   let rightPhase := fun (k:Ratio) (a:ℕ) =>
    ZMod.stdAddChar (-(k * (Label target a:Ratio)))
   let carryPhase := fun (l:Carry) (u:ZMod p) =>
    ZMod.stdAddChar (l * (u.val:Carry))
   let inputAt := fun (P:ℕ → Prop) (d i:ℕ) (z:ℕ → ℂ) (l:Carry) (u:ZMod p) =>
    let m := i * p + u.val
    if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
     carryPhase l u * ∑ a ∈ (A target).filter (fun a => a.1 = 1 * m),
      weight (goodRest target) a * z a.2.1
    else 0
   let input := inputAt (fun m => floorLow target < m)
   let transform := fun (d i:ℕ) (z:ℕ → ℂ) (l:Carry) (χ:Char) =>
    (∑ u:ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1:ℕ):ℂ)
   let sheetAt := fun (P:ℕ → Prop) (shift:ℤ) (u:ZMod p) =>
    let h:ℤ := (u.val:ℤ) + shift
    if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
   let sheet := fun t:ℕ =>
    sheetAt (fun z => totalGate target (t * p + z)) (((t * p:ℕ):ℤ) - (target:ℤ))
   let kernelCoeff := fun (t:ℕ) (ν:Char) => ∑ u:ZMod p, sheet t u * ν u
   let row := fun (d i j:ℕ) (k:Ratio) (l:Carry)
     (ν:Char) (T:Finset (Char)) =>
    ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
     jacobiSum χ (ν * χ⁻¹)
   let block := fun (β:Ratio → ℂ) (γ:ℕ → Carry → ℂ)
     (G:ℕ → ℕ → ℕ → ℕ → Ratio → Carry → ℂ) =>
    ∑ k:Ratio, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
     ∑ i ∈ bits, ∑ j ∈ bits, ∑ c ∈ bits,
      ∑ l:Carry, γ c l * G d i j c k l
   ∃ (β:Ratio → ℂ) (γ:ℕ → Carry → ℂ)
    (S:Finset (Char)),
    (∑ k:Ratio, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ target:ℝ) ∧
    (∀ c ∈ bits, (∑ l:Carry, ‖γ c l‖) ≤ 3 + Real.log (2 * p + 1:ℕ)) ∧
    (∀ a ∈ A target, ∀ b ∈ A target,
     (@ite ℂ (¬selected target a b) (@instDecidableNot _ (Classical.propDecidable (selected target a b))) 1 0) =
      ∑ k:Ratio, β k * leftPhase k a.2.1 * rightPhase k b.2.1) ∧
    (∀ c ∈ bits, ∀ u v:ZMod p, (if (u.val + v.val) / p = c then (1:ℂ) else 0) =
     ∑ l:Carry, γ c l * carryPhase l u * carryPhase l v) ∧
    (independent target = block β γ fun d i j c k l =>
     ∑ ν:Char, row d i j k l ν Finset.univ * kernelCoeff (i + j + c) ν) ∧
    1 ∉ S ∧ (S.card:ℝ) ≤ (n:ℝ) ^ (1 / 6:ℝ) ∧
    ‖block β γ (fun d i j c k l =>
     ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) *
      kernelCoeff (i + j + c) ν)‖ ≤ e * (n:ℝ)) ↔
   small (fun e n => ‖choose (∃ p:ℕ, p.Prime ∧ n = 2 * p) (independent n) 0‖ ≤ e * (n:ℝ))
) :=
  B22PrimeDenseNonzeroProof.b22CatalogueDense_iff.trans (B22PrimeDenseNonzeroProof.b22_prime_dense_iff_nonzero
    Conjectures.Goldbach.B22MoebiusLogSavingInput)
