import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part8

section

-- B22PrimeDenseNonzeroProof.CatalogueInterface

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

noncomputable section

def PublishedB11Near : Prop :=
  by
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
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => Int.natAbs (((r.1 / r.2.1 : ℕ) : ℤ) - ((t.1 / t.2.1 : ℕ) : ℤ)) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (U n) (B₁ n), ∑ t ∈ A n (U n) (B₁ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

private theorem b11near_iff : PublishedB11Near ↔ B11Near := by
  unfold PublishedB11Near B11Near Saving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => ‖z‖ ≤ e * (n : ℝ))
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : closeLong n r t <;>
    simp only [closeLong, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

def PublishedB11Far : Prop :=
  by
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
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => Int.natAbs (((r.1 / r.2.1 : ℕ) : ℤ) - ((t.1 / t.2.1 : ℕ) : ℤ)) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (U n) (B₁ n), ∑ t ∈ A n (U n) (B₁ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

private theorem b11far_iff : PublishedB11Far ↔ B11Far := by
  unfold PublishedB11Far B11Far Saving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => ‖z‖ ≤ e * (n : ℝ))
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : closeLong n r t <;>
    simp only [closeLong, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

def PublishedB12Mixed : Prop :=
  by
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
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (L n)) (coeff n (B₁ n) (B₂ n) Λ) +
      J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (L n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB12Mixed ↔ B12Mixed := Iff.rfl

def PublishedB12Bilateral : Prop :=
  by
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
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (R n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB12Bilateral ↔ B12Bilateral := Iff.rfl

def PublishedB13Inner : Prop :=
  by
  classical
  exact
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
        let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
        let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
        let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
        let H := fun n : ℕ => 256 * Q₁ n * Q n
        let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
        let Λ := ArithmeticFunction.vonMangoldt
        let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
        let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
        let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
        let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
        let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊
        let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
        let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
        let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
        let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
        let truncate : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f H => ⟨fun m => if m ≤ H then f m else 0, by simp⟩
        let PL := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 96 : ℝ)⌋₊
        let PR := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 256 : ℝ)⌋₊
        let K := fun n : ℕ => ⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊
        let Lcap := fun n : ℕ => ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊
        let split := fun n : ℕ => ⌊(n : ℝ) ^ (7 / 12 : ℝ)⌋₊
        let stepCap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
        let F := fun (P : ℕ) => ((M - truncate M P) * (Λ - truncate Λ P) : ArithmeticFunction ℝ)
        let u := fun i : ℕ × ℕ => i.1 * i.2
        let vl := fun j : (Σ _ : ℕ, ℕ) => j.2 * j.1
        let vh := fun j : (Σ _ : ℕ, ℕ × ℕ) => j.1 * j.2.1 * j.2.2
        let X := fun n : ℕ => (((Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).filter (fun i => Lcap n < u i)).filter (fun i => u i ≤ n))
        let Y := fun n : ℕ => (Finset.Ioc (U n) (min n (K n))).sigma (fun b => Finset.Icc 1 (min (U n) (n / b)))
        let Z := fun n : ℕ => ((Finset.Icc 1 (U n)).sigma (fun d => Finset.Ioc (B₂ n / d) (min (split n / d) (n / (K n + 1) / d)) ×ˢ Finset.Icc 1 n)).filter (fun j => vh j ≤ n)
        let geo := fun (g a b : ℕ) (t : ℝ) => ∑ s ∈ Finset.Ioc a b, E (((g * s : ℕ) : ℝ) * t)
        let integral := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; let volume : ℝ := if e ∣ n then ((max 0 (B-A) : ℤ) : ℝ)/((h/e : ℕ) : ℝ) else 0; let discrepancy : ℝ := if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0; (discrepancy : ℂ) + ((volume : ℂ) - (intervalIntegral (fun x => (wideArcs n).indicator (fun t => E (((-(n : ℤ)) : ℝ) * t) * (geo g a b t * geo h c d t)) x) (0 : ℝ) 1 MeasureTheory.volume)))
        let w := fun (n : ℕ) (i : ℕ × ℕ) => ((∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), μ d : ℝ) : ℂ) * (F (PL n) i.2 : ℂ)
        let errorPart := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0)
        let expandedCap := fun n : ℕ => ⌊(n : ℝ)^(511/768 : ℝ)⌋₊
        let inside := fun (n u v : ℕ) =>
          stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n
        let outside := fun (n u v : ℕ) =>
          (stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n) ∧ ¬(u ≤ expandedCap n ∧ v ≤ expandedCap n)
        let insideLow := fun n : ℕ =>
          ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
          ∑ j ∈ ((Y n).filter (fun j => ¬j.1 ∣ n)).filter (fun j => vl j ≤ expandedCap n),
            @ite ℂ (inside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
              (errorPart n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j)) : ℂ)) 0
        let insideHigh := fun n : ℕ =>
          ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
          ∑ j ∈ (Z n).filter (fun j => vh j ≤ expandedCap n),
            @ite ℂ (inside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
              (errorPart n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j) : ℂ)) 0
        let outsideLow := fun n : ℕ =>
          ∑ i ∈ X n, ∑ j ∈ (Y n).filter (fun j => ¬j.1 ∣ n),
            @ite ℂ (outside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
              integral n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j))) 0
        let outsideHigh := fun n : ℕ =>
          ∑ i ∈ X n, ∑ j ∈ Z n,
            @ite ℂ (outside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
              integral n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j)) 0
    let F := fun n : ℕ => insideLow n + insideHigh n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB13Inner ↔ B13Inner := Iff.rfl

def PublishedB13Outer : Prop :=
  by
  classical
  exact
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
        let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
        let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
        let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
        let H := fun n : ℕ => 256 * Q₁ n * Q n
        let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
        let Λ := ArithmeticFunction.vonMangoldt
        let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
        let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
        let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
        let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
        let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊
        let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
        let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
        let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
        let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
        let truncate : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f H => ⟨fun m => if m ≤ H then f m else 0, by simp⟩
        let PL := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 96 : ℝ)⌋₊
        let PR := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 256 : ℝ)⌋₊
        let K := fun n : ℕ => ⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊
        let Lcap := fun n : ℕ => ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊
        let split := fun n : ℕ => ⌊(n : ℝ) ^ (7 / 12 : ℝ)⌋₊
        let stepCap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
        let F := fun (P : ℕ) => ((M - truncate M P) * (Λ - truncate Λ P) : ArithmeticFunction ℝ)
        let u := fun i : ℕ × ℕ => i.1 * i.2
        let vl := fun j : (Σ _ : ℕ, ℕ) => j.2 * j.1
        let vh := fun j : (Σ _ : ℕ, ℕ × ℕ) => j.1 * j.2.1 * j.2.2
        let X := fun n : ℕ => (((Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).filter (fun i => Lcap n < u i)).filter (fun i => u i ≤ n))
        let Y := fun n : ℕ => (Finset.Ioc (U n) (min n (K n))).sigma (fun b => Finset.Icc 1 (min (U n) (n / b)))
        let Z := fun n : ℕ => ((Finset.Icc 1 (U n)).sigma (fun d => Finset.Ioc (B₂ n / d) (min (split n / d) (n / (K n + 1) / d)) ×ˢ Finset.Icc 1 n)).filter (fun j => vh j ≤ n)
        let geo := fun (g a b : ℕ) (t : ℝ) => ∑ s ∈ Finset.Ioc a b, E (((g * s : ℕ) : ℝ) * t)
        let integral := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; let volume : ℝ := if e ∣ n then ((max 0 (B-A) : ℤ) : ℝ)/((h/e : ℕ) : ℝ) else 0; let discrepancy : ℝ := if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0; (discrepancy : ℂ) + ((volume : ℂ) - (intervalIntegral (fun x => (wideArcs n).indicator (fun t => E (((-(n : ℤ)) : ℝ) * t) * (geo g a b t * geo h c d t)) x) (0 : ℝ) 1 MeasureTheory.volume)))
        let w := fun (n : ℕ) (i : ℕ × ℕ) => ((∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), μ d : ℝ) : ℂ) * (F (PL n) i.2 : ℂ)
        let errorPart := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0)
        let expandedCap := fun n : ℕ => ⌊(n : ℝ)^(511/768 : ℝ)⌋₊
        let inside := fun (n u v : ℕ) =>
          stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n
        let outside := fun (n u v : ℕ) =>
          (stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n) ∧ ¬(u ≤ expandedCap n ∧ v ≤ expandedCap n)
        let insideLow := fun n : ℕ =>
          ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
          ∑ j ∈ ((Y n).filter (fun j => ¬j.1 ∣ n)).filter (fun j => vl j ≤ expandedCap n),
            @ite ℂ (inside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
              (errorPart n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j)) : ℂ)) 0
        let insideHigh := fun n : ℕ =>
          ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
          ∑ j ∈ (Z n).filter (fun j => vh j ≤ expandedCap n),
            @ite ℂ (inside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
              (errorPart n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j) : ℂ)) 0
        let outsideLow := fun n : ℕ =>
          ∑ i ∈ X n, ∑ j ∈ (Y n).filter (fun j => ¬j.1 ∣ n),
            @ite ℂ (outside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
              integral n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j))) 0
        let outsideHigh := fun n : ℕ =>
          ∑ i ∈ X n, ∑ j ∈ Z n,
            @ite ℂ (outside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
              integral n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j)) 0
    let F := fun n : ℕ => outsideLow n + outsideHigh n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB13Outer ↔ B13Outer := Iff.rfl

def PublishedB22Balanced : Prop :=
  by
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
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB22Balanced ↔ B22Balanced := Iff.rfl

def PublishedB22Separated : Prop :=
  by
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
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB22Separated ↔ B22Separated := Iff.rfl

def PublishedB23Long : Prop :=
  by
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
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let R := fun n m : ℕ =>
      ∑ a ∈ m.divisors.filter (fun a => B₂ n < a ∧ U n < m / a),
        ∑ d ∈ a.divisors.filter (fun d => d ≤ U n ∧ cap n < d * (m / a) ∧ a ≤ B₃ n),
          -μ d * Λ (m / a)
    let F := fun n : ℕ => J n (coeff n (B₁ n) (B₂ n) Λ) (R n)
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB23Long ↔ B23Long := Iff.rfl

def PublishedB33Small : Prop :=
  by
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
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => min (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
      max (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₂ n) (B₃ n), ∑ t ∈ A n (B₂ n) (B₃ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (F n).re

private theorem b33small_iff : PublishedB33Small ↔ B33Small := by
  unfold PublishedB33Small B33Small LowerSaving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => -(e * (n : ℝ)) ≤ z.re)
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : smallMarkers n r t <;>
    simp only [smallMarkers, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

def PublishedB33Rest : Prop :=
  by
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
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => min (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
      max (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₂ n) (B₃ n), ∑ t ∈ A n (B₂ n) (B₃ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (F n).re

private theorem b33rest_iff : PublishedB33Rest ↔ B33Rest := by
  unfold PublishedB33Rest B33Rest LowerSaving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => -(e * (n : ℝ)) ≤ z.re)
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : smallMarkers n r t <;>
    simp only [smallMarkers, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

theorem b11_catalogue_bridge :
    PublishedB11Near → PublishedB11Far → Frozen.B11 :=
  fun near far => b11_recovery (b11near_iff.mp near) (b11far_iff.mp far)

theorem b12_catalogue_bridge :
    PublishedB12Mixed → PublishedB12Bilateral → Frozen.B12 :=
  b12_recovery

theorem b13_catalogue_bridge :
    PublishedB13Inner → PublishedB13Outer → Frozen.B13 :=
  b13_recovery

theorem b22_catalogue_bridge :
    PublishedB22Balanced → PublishedB22Separated → Frozen.B22 :=
  b22_recovery

theorem b23_catalogue_bridge :
    PublishedB23Long → Frozen.B23 :=
  b23_recovery

theorem b33_catalogue_bridge :
    PublishedB33Small → PublishedB33Rest → Frozen.B33 :=
  fun small rest => b33_recovery (b33small_iff.mp small) (b33rest_iff.mp rest)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeTargetInteriorSplit

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22TwicePrime (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = 2 * p

/-- The original interior windows, including the point where the offset is zero. -/
def b22LogInteriorCut (n x y : ℕ) : Prop :=
  b22TargetGcdInteriorPhysicalCut n x y ∧
    ¬b22CloseNonzeroTotal n (b22LogOffsetCutoff n 1) (x + y)

def b22PrimeTargetExactInterior (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (fun x y => b22LogInteriorCut n x y ∧ x + y = n)

def b22PrimeTargetNonzeroCut (n x y : ℕ) : Prop := b22LogInteriorCut n x y ∧ x + y ≠ n

def b22PrimeTargetNonzeroInterior (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (b22PrimeTargetNonzeroCut n)

theorem b22LogOffsetInterior_partition (n : ℕ) :
    b22LogOffsetInteriorValue n = b22PrimeTargetExactInterior n + b22PrimeTargetNonzeroInterior n := by
  unfold b22LogOffsetInteriorValue b22PrimeTargetExactInterior b22PrimeTargetNonzeroInterior
    b22PrimeTargetNonzeroCut b22OtherMarkPhysicalValue
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (if b22LogInteriorCut n x y then _ else 0) = _
  by_cases h : b22LogInteriorCut n x y <;> by_cases hm : x + y = n <;> simp [h, hm]

def b22PrimeTargetIndependentNonzeroCut (n x y : ℕ) : Prop :=
  x.gcd y ≤ b22CommonDivisorCutoff n ∧ b22PrimeTargetNonzeroCut n x y

/-- The original independent weights are obtained by restoring the already
bounded near-marker pairs on exactly the same nonzero physical window. -/
def b22PrimeTargetIndependentNonzero (n : ℕ) : ℂ :=
  b22SeparatedWeightedPhysicalCut n (b22GoodVaughanRest n) (b22GoodVaughanRest n)
    (b22PrimeTargetIndependentNonzeroCut n)

theorem b22PrimeTargetIndependentNonzero_eq_add {n : ℕ} (hn : 1 ≤ n) :
    b22PrimeTargetIndependentNonzero n = b22PrimeTargetNonzeroInterior n +
      b22NoCrossNearPhysicalValue n (b22PrimeTargetIndependentNonzeroCut n) := by
  unfold b22PrimeTargetIndependentNonzero b22NoCrossNearPhysicalValue
  rw [← b22SeparatedWeightedTotal_eq_physicalCut]
  unfold b22PrimeTargetIndependentNonzeroCut
  simpa only [b22PrimeTargetNonzeroInterior, b22OtherMarkPhysicalValue,
    b22PrimeTargetIndependentNonzeroCut, Nat.cast_add] using
    b22IndependentWeightedTotal_eq_far_add_near hn (b22PrimeTargetNonzeroCut n)
      (fun m => kernel (wideArcs n)ᶜ ((m : ℤ) - n))

/-- Restricting an already small error to twice-prime targets preserves its bound. -/
private theorem saving_twicePrime_restriction {f : ℕ → ℂ} (hf : Saving f) :
    Saving (fun n => if b22TwicePrime n then f n else 0) := by
  intro e he
  obtain ⟨N, hN⟩ := hf e he
  refine ⟨N, fun n hn hEven => ?_⟩
  by_cases hp : b22TwicePrime n
  · simpa only [hp, ite_true] using hN n hn hEven
  · simp only [hp, ite_false, norm_zero]
    positivity

/-- These open statements retain the original dyadic exceptional sets. -/
def B22PrimeExactOnExceptional : Prop :=
  B22InteriorSavingOnExceptionalTargets
    (fun n => if b22TwicePrime n then b22PrimeTargetExactInterior n else 0)

def B22PrimeNonzeroOnExceptional : Prop :=
  B22InteriorSavingOnExceptionalTargets
    (fun n => if b22TwicePrime n then b22PrimeTargetIndependentNonzero n else 0)

def B22OtherEvenOnExceptional : Prop :=
  B22InteriorSavingOnExceptionalTargets
    (fun n => if b22TwicePrime n then 0 else b22LogOffsetInteriorValue n)

theorem b22PrimeTargetNonzeroOnExceptional_recovery (h : B22PrimeNonzeroOnExceptional) :
    B22InteriorSavingOnExceptionalTargets
      (fun n => if b22TwicePrime n then b22PrimeTargetNonzeroInterior n else 0) := by
  refine (b22InteriorSaving_iff_of_add (f := fun n =>
    if b22TwicePrime n then b22PrimeTargetIndependentNonzero n else 0) (r := fun n =>
      if b22TwicePrime n then b22NoCrossNearPhysicalValue n (b22PrimeTargetIndependentNonzeroCut n) else 0)
    ?_ (saving_twicePrime_restriction
      (b22NoCrossNearPhysicalValue_saving b22PrimeTargetIndependentNonzeroCut))).mp h
  intro n hn
  by_cases hp : b22TwicePrime n
  · simpa only [hp, ite_true] using b22PrimeTargetIndependentNonzero_eq_add hn
  · simp [hp]

theorem b22_prime_target_split_interior_recovery (hZero : B22PrimeExactOnExceptional)
    (hShift : B22PrimeNonzeroOnExceptional) (hOther : B22OtherEvenOnExceptional) : B22InteriorOffsetsExceptional := by
  apply b22InteriorOffsets_iff_logOffset_exceptional.mpr
  intro e he
  obtain ⟨N₀, h₀⟩ := hZero (e / 2) (half_pos he)
  obtain ⟨N₁, h₁⟩ := b22PrimeTargetNonzeroOnExceptional_recovery hShift (e / 2) (half_pos he)
  obtain ⟨N₂, h₂⟩ := hOther e he
  refine ⟨max (max N₀ N₁) N₂, fun k n hk hn => ?_⟩
  have h01 : max N₀ N₁ ≤ 2 ^ k := (le_max_left _ _).trans hk
  by_cases hp : b22TwicePrime n
  · rw [b22LogOffsetInterior_partition]
    have hz := h₀ k n ((le_max_left _ _).trans h01) hn
    have hs := h₁ k n ((le_max_right _ _).trans h01) hn
    simp only [hp, ite_true] at hz hs
    exact (norm_add_le _ _).trans (by linarith only [hz, hs])
  · simpa only [hp, ite_false] using h₂ k n ((le_max_right _ _).trans hk) hn

/-- The new case split recovers the already published interior-total statement and hence
the original unequal-scale statement. -/
theorem b22_prime_target_split_separated_recovery (hZero : B22PrimeExactOnExceptional)
    (hShift : B22PrimeNonzeroOnExceptional) (hOther : B22OtherEvenOnExceptional) : B22Separated :=
  b22Separated_iff_interiorOffsets_exceptional.mpr (b22_prime_target_split_interior_recovery hZero hShift hOther)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22JacobiProductRows

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A weight on the nonzero additive totals turns a pair of multiplicative
characters into a Jacobi sum and a single product-character transform. -/
theorem sum_mulChar_addWeight_eq_jacobi {F : Type*} [Field F] [Fintype F]
    (H : F → ℂ) (hZero : H 0 = 0) (χ ψ : MulChar F ℂ) :
    (∑ x : F, ∑ y : F, H (x + y) * χ x * ψ y) =
      jacobiSum χ ψ * ∑ t : F, H t * (χ * ψ) t := by
  have hTranslate (x : F) :
      (∑ y : F, H (x + y) * χ x * ψ y) = ∑ t : F, H t * χ x * ψ (t - x) := by
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => by
      change _ = H (x + y) * χ x * ψ (x + y - x)
      rw [add_sub_cancel_left])
  have hTotal (t : F) :
      (∑ x : F, H t * χ x * ψ (t - x)) = jacobiSum χ ψ * (H t * (χ * ψ) t) := by
    by_cases ht : t = 0
    · simp [ht, hZero]
    · calc
        _ = ∑ x : F, H t * χ (t * x) * ψ (t - t * x) :=
          (Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => H t * χ x * ψ (t - x))).symm
        _ = ∑ x : F, (H t * (χ * ψ) t) * (χ x * ψ (1 - x)) := by
          refine sum_congr rfl fun x _ => ?_
          rw [show t - t * x = t * (1 - x) by ring, map_mul, map_mul, MulChar.mul_apply]
          ring
        _ = _ := by rw [← mul_sum, jacobiSum, mul_comm]
  simp_rw [hTranslate]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun t _ => hTotal t

theorem norm_jacobiSum_le_sqrt_of_mul_ne_one {p : ℕ} [hp : Fact p.Prime]
    (χ ψ : MulChar (ZMod p) ℂ) (hProd : χ * ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ ≤ Real.sqrt p := by
  have hOne : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  by_cases hχ : χ = 1
  · subst χ
    have hψ : ψ ≠ 1 := by simpa using hProd
    rw [jacobiSum_one_nontrivial hψ, norm_neg, norm_one]
    exact Real.one_le_sqrt.mpr hOne
  by_cases hψ : ψ = 1
  · subst ψ
    rw [jacobiSum_comm, jacobiSum_one_nontrivial hχ, norm_neg, norm_one]
    exact Real.one_le_sqrt.mpr hOne
  have hChar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.out.ne_zero.symm
  have hConj : star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
    simp [jacobiSum, star_mul, MulChar.star_apply', mul_comm]
  have hSq := congrArg norm (jacobiSum_mul_jacobiSum_inv hChar hχ hψ hProd)
  rw [← hConj, norm_mul, norm_star, ZMod.card, Complex.norm_natCast, ← pow_two] at hSq
  exact ((Real.sqrt_sq (norm_nonneg (jacobiSum χ ψ))).symm.trans (congrArg Real.sqrt hSq)).le

/-- For a fixed product character, sum the two original character
coefficient vectors against their Jacobi factors. -/
def jacobiProductRow {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)]
    (A B : MulChar F ℂ → ℂ) (ν : MulChar F ℂ) : ℂ :=
  ∑ χ : MulChar F ℂ, A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹)

/-- For any two multiplicative expansions, the full weighted finite-field
convolution is the sum of the exact Jacobi product rows. -/
theorem sum_mulChar_expansions_eq_jacobiProductRows {F : Type*} [Field F] [Fintype F]
    [Fintype (MulChar F ℂ)] (A B : MulChar F ℂ → ℂ) (H : F → ℂ) (hZero : H 0 = 0) :
    (∑ x : F, ∑ y : F, H (x + y) * (∑ χ, A χ * χ x) * (∑ ψ, B ψ * ψ y)) =
      ∑ ν, jacobiProductRow A B ν * ∑ t : F, H t * ν t := by
  let M (ν : MulChar F ℂ) := ∑ t : F, H t * ν t
  let f (x y : F) (χ ψ : MulChar F ℂ) := A χ * B ψ * (H (x + y) * χ x * ψ y)
  have hPoint (x y : F) :
      H (x + y) * (∑ χ, A χ * χ x) * (∑ ψ, B ψ * ψ y) = ∑ χ, ∑ ψ, f x y χ ψ := by
    calc
      _ = ∑ χ, (H (x + y) * (A χ * χ x)) * (∑ ψ, B ψ * ψ y) := by rw [← sum_mul, ← mul_sum]
      _ = _ := by
        refine sum_congr rfl fun χ _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun ψ _ => by dsimp only [f]; ring
  have hTotal (χ ψ : MulChar F ℂ) :
      (∑ x : F, ∑ y : F, f x y χ ψ) = A χ * B ψ * (jacobiSum χ ψ * M (χ * ψ)) := by
    have hEq := sum_mulChar_addWeight_eq_jacobi H hZero χ ψ
    simp only [f, ← mul_sum]
    rw [hEq]
  have hReindex (χ : MulChar F ℂ) :
      (∑ ψ, A χ * B ψ * (jacobiSum χ ψ * M (χ * ψ))) =
        ∑ ν, A χ * B (ν * χ⁻¹) * (jacobiSum χ (ν * χ⁻¹) * M ν) := by
    refine Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun ψ => ?_
    change _ = A χ * B ((χ * ψ) * χ⁻¹) * (jacobiSum χ ((χ * ψ) * χ⁻¹) * M (χ * ψ))
    have hCancel : (χ * ψ) * χ⁻¹ = ψ := by rw [mul_comm χ ψ, mul_assoc, mul_inv_cancel, mul_one]
    rw [hCancel]
  calc
    _ = ∑ x : F, ∑ y : F, ∑ χ, ∑ ψ, f x y χ ψ := by simp_rw [hPoint]
    _ = ∑ x : F, ∑ χ, ∑ y : F, ∑ ψ, f x y χ ψ :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ χ, ∑ ψ, ∑ x : F, ∑ y : F, f x y χ ψ := by
      rw [sum_comm]
      refine sum_congr rfl fun χ _ => ?_
      simp_rw [sum_comm (s := (univ : Finset F)) (t := (univ : Finset (MulChar F ℂ)))]
    _ = ∑ χ, ∑ ψ, A χ * B ψ * (jacobiSum χ ψ * M (χ * ψ)) := by simp_rw [hTotal]
    _ = ∑ ν, ∑ χ, A χ * B (ν * χ⁻¹) * (jacobiSum χ (ν * χ⁻¹) * M ν) := by
      simp_rw [hReindex]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun ν _ => ?_
      change _ = jacobiProductRow A B ν * M ν
      unfold jacobiProductRow
      rw [sum_mul]
      exact sum_congr rfl fun χ _ => (mul_assoc _ _ _).symm

private theorem norm_jacobiProductRow_sq_le {p : ℕ} [Fact p.Prime] [Fintype (MulChar (ZMod p) ℂ)]
    (A B : MulChar (ZMod p) ℂ → ℂ) {ν : MulChar (ZMod p) ℂ} (hν : ν ≠ 1) :
    ‖jacobiProductRow A B ν‖ ^ 2 ≤
      (p : ℝ) * (∑ χ, ‖A χ‖ ^ 2) * (∑ ψ, ‖B ψ‖ ^ 2) := by
  let e := (Equiv.inv (MulChar (ZMod p) ℂ)).trans (Equiv.mulLeft ν)
  have hPerm : (∑ χ : MulChar (ZMod p) ℂ, ‖B (ν * χ⁻¹)‖ ^ 2) = ∑ ψ, ‖B ψ‖ ^ 2 :=
    e.sum_comp (fun ψ => ‖B ψ‖ ^ 2)
  have hNorm : ‖jacobiProductRow A B ν‖ ≤
      Real.sqrt p * ∑ χ, ‖A χ‖ * ‖B (ν * χ⁻¹)‖ := by
    unfold jacobiProductRow
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [norm_mul, norm_mul, mul_comm (Real.sqrt p)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply norm_jacobiSum_le_sqrt_of_mul_ne_one
    simpa [mul_comm χ ν, mul_assoc] using hν
  calc
    _ ≤ (Real.sqrt p * ∑ χ, ‖A χ‖ * ‖B (ν * χ⁻¹)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = (p : ℝ) * (∑ χ, ‖A χ‖ * ‖B (ν * χ⁻¹)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    _ ≤ (p : ℝ) * ((∑ χ, ‖A χ‖ ^ 2) * ∑ ψ, ‖B ψ‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [hPerm] using sum_mul_sq_le_sq_mul_sq
        (univ : Finset (MulChar (ZMod p) ℂ)) (fun χ => ‖A χ‖) (fun χ => ‖B (ν * χ⁻¹)‖)
    _ = _ := by rw [mul_assoc]

/-- Any chosen finite family of nonprincipal product characters costs the
square root of its cardinality in the norm estimate. -/
theorem norm_sum_jacobiProductRows_sq_le {p : ℕ} [Fact p.Prime] [Fintype (MulChar (ZMod p) ℂ)]
    (A B M : MulChar (ZMod p) ℂ → ℂ) (S : Finset (MulChar (ZMod p) ℂ))
    (hS : 1 ∉ S) :
    ‖∑ ν ∈ S, jacobiProductRow A B ν * M ν‖ ^ 2 ≤
      (S.card : ℝ) * (p : ℝ) * (∑ χ, ‖A χ‖ ^ 2) * (∑ ψ, ‖B ψ‖ ^ 2) *
        ∑ ν ∈ S, ‖M ν‖ ^ 2 := by
  have hEach (ν : MulChar (ZMod p) ℂ) (hν : ν ∈ S) :=
    norm_jacobiProductRow_sq_le A B (show ν ≠ 1 from fun h => hS (h ▸ hν))
  calc
    _ ≤ (∑ ν ∈ S, ‖jacobiProductRow A B ν‖ * ‖M ν‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le S (fun ν => jacobiProductRow A B ν * M ν)
    _ ≤ (∑ ν ∈ S, ‖jacobiProductRow A B ν‖ ^ 2) * ∑ ν ∈ S, ‖M ν‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq S (fun ν => ‖jacobiProductRow A B ν‖) (fun ν => ‖M ν‖)
    _ ≤ (∑ _ ∈ S, (p : ℝ) * (∑ χ, ‖A χ‖ ^ 2) * (∑ ψ, ‖B ψ‖ ^ 2)) *
        ∑ ν ∈ S, ‖M ν‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_le_sum hEach) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- A principal row has no square-root loss from its Jacobi factor. -/
theorem norm_sum_jacobiOneRow_sq_le {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)]
    (a : ℂ) (B M : MulChar F ℂ → ℂ) (S : Finset (MulChar F ℂ)) (hS : 1 ∉ S) :
    ‖∑ ψ ∈ S, a * B ψ * jacobiSum (1 : MulChar F ℂ) ψ * M ψ‖ ^ 2 ≤
      ‖a‖ ^ 2 * (∑ ψ ∈ S, ‖B ψ‖ ^ 2) * ∑ ψ ∈ S, ‖M ψ‖ ^ 2 := by
  have hNorm : ‖∑ ψ ∈ S, a * B ψ * jacobiSum (1 : MulChar F ℂ) ψ * M ψ‖ ≤
      ‖a‖ * ∑ ψ ∈ S, ‖B ψ‖ * ‖M ψ‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ψ hψ => ?_)
    have hNe : ψ ≠ 1 := fun h => hS (by simpa [h] using hψ)
    simp only [jacobiSum_one_nontrivial hNe, norm_mul, norm_neg, norm_one, mul_assoc, one_mul, le_refl]
  calc
    _ ≤ (‖a‖ * ∑ ψ ∈ S, ‖B ψ‖ * ‖M ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ ≤ ‖a‖ ^ 2 * ((∑ ψ ∈ S, ‖B ψ‖ ^ 2) * ∑ ψ ∈ S, ‖M ψ‖ ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq S (fun ψ => ‖B ψ‖)
        (fun ψ => ‖M ψ‖)) (sq_nonneg _)
    _ = _ := by rw [mul_assoc]

theorem norm_sum_jacobiInverseRow_sq_le {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)]
    (A B : MulChar F ℂ → ℂ) (S : Finset (MulChar F ℂ)) (hS : 1 ∉ S) :
    ‖∑ χ ∈ S, A χ * B χ⁻¹ * jacobiSum χ χ⁻¹‖ ^ 2 ≤
      (∑ χ : MulChar F ℂ, ‖A χ‖ ^ 2) * ∑ ψ : MulChar F ℂ, ‖B ψ‖ ^ 2 := by
  have hNorm : ‖∑ χ ∈ S, A χ * B χ⁻¹ * jacobiSum χ χ⁻¹‖ ≤
      ∑ χ ∈ S, ‖A χ‖ * ‖B χ⁻¹‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
    have hNe : χ ≠ 1 := fun h => hS (by simpa [h] using hχ)
    have hUnit : χ (-1 : F) ^ 2 = 1 := by
      rw [pow_two, ← map_mul]
      simp
    have hs : ‖χ (-1 : F)‖ = 1 := by
      have h := congrArg norm hUnit
      rw [norm_pow, norm_one] at h
      nlinarith only [h, norm_nonneg (χ (-1 : F))]
    simp only [jacobiSum_nontrivial_inv hNe, norm_mul, norm_neg, hs, mul_one, le_refl]
  have hB : (∑ χ : MulChar F ℂ, ‖B χ⁻¹‖ ^ 2) = ∑ ψ : MulChar F ℂ, ‖B ψ‖ ^ 2 :=
    Equiv.sum_comp (Equiv.inv (MulChar F ℂ)) (fun ψ => ‖B ψ‖ ^ 2)
  calc
    _ ≤ (∑ χ ∈ S, ‖A χ‖ * ‖B χ⁻¹‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ ≤ (∑ χ ∈ S, ‖A χ‖ ^ 2) * ∑ χ ∈ S, ‖B χ⁻¹‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq S (fun χ => ‖A χ‖) (fun χ => ‖B χ⁻¹‖)
    _ ≤ (∑ χ : MulChar F ℂ, ‖A χ‖ ^ 2) * ∑ χ : MulChar F ℂ, ‖B χ⁻¹‖ ^ 2 := by
      apply mul_le_mul (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [hB]


end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22KernelSquareMass

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- At the nonzero offsets Bessel only charges the mass of the excluded
set, even though the actual kernel is formed from its complement. -/
theorem sum_norm_sq_kernel_compl_le_zero {E : Set ℝ} (hE : MeasurableSet E)
    (S : Finset ℤ) (hS : 0 ∉ S) :
    (∑ h ∈ S, ‖kernel Eᶜ h‖ ^ 2) ≤ ‖kernel E 0‖ := by
  let g := E.indicator (fun _ : ℝ => (1 : ℂ))
  let T := S.map (⟨fun h : ℤ => -h, neg_injective⟩ : ℤ ↪ ℤ)
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioc _ _
  have hLp : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := (memLp_const (1 : ℂ)).indicator hE.nullMeasurableSet
  have hFourier (h : ℤ) :
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) g (-h) = kernel E h := by
    rw [fourierCoeffOn_eq_integral, show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul, neg_neg]
    unfold kernel
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hPhase : fourier h (x : AddCircle ((1 : ℝ) - 0)) = mode h x := by
      rw [fourier_coe_apply, mode, phase]
      simp only [sub_zero, Complex.ofReal_one, div_one]
      congr 1
      push_cast
      ring
    rw [hPhase]
    by_cases hx : x ∈ E <;> simp [g, hx, smul_eq_mul]
  have hEq : ((∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 : ℝ) : ℂ) = kernel E 0 := by
    rw [← intervalIntegral.integral_ofReal]
    unfold kernel
    refine intervalIntegral.integral_congr fun x _ => ?_
    by_cases hx : x ∈ E <;> simp [g, hx, mode, phase]
  have hNonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hParseval := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) hLp
  calc
    _ = ∑ h ∈ T, ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) g h‖ ^ 2 := by
      rw [show T = S.map (⟨fun h : ℤ => -h, neg_injective⟩ : ℤ ↪ ℤ) from rfl, sum_map]
      refine sum_congr rfl fun h hh => ?_
      have hNonzero : h ≠ 0 := fun he => hS (he ▸ hh)
      rw [kernel_compl_eq_neg_of_ne_zero hE hNonzero, norm_neg]
      change _ = ‖fourierCoeffOn _ g (-h)‖ ^ 2
      rw [hFourier]
    _ ≤ ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 :=
      (hParseval.summable.sum_le_tsum T (fun _ _ => sq_nonneg _)).trans_eq
        (by simpa using hParseval.tsum_eq)
    _ = _ := by rw [← hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNonneg]

theorem b22Kernel_sum_nonzero_sq_le_cover {n : ℕ} (hn : 1 ≤ n)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (S : Finset ℤ) (hS : 0 ∉ S) :
    (∑ h ∈ S, ‖kernel (wideArcs n)ᶜ h‖ ^ 2) ≤
      2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) := by
  have hw : 0 ≤ b22NormalizedArcWidth n := by unfold b22NormalizedArcWidth; positivity
  refine (sum_norm_sq_kernel_compl_le_zero (wideArcs_measurable n) S hS).trans ?_
  rw [← rationalArcCover_eq_wideArcs]
  exact norm_kernel_rationalArcCover_le_width (b22EdgeTwo_pos hn) hw hArc 0

/-- The square budget survives arbitrary masks on injectively read
nonzero offsets. -/
theorem b22Kernel_sum_masked_sq_le_cover {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (T : Finset ι) (r : ι → ℤ) (P : ι → Prop)
    (hInj : Set.InjOn r ((T.filter P : Finset ι) : Set ι))
    (hNonzero : ∀ x ∈ T, P x → r x ≠ 0) :
    (∑ x ∈ T, ‖if P x then kernel (wideArcs n)ᶜ (r x) else 0‖ ^ 2) ≤
      2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) := by
  let S := T.filter P
  have hNo : 0 ∉ S.image r := by
    intro hm
    obtain ⟨x, hx, hr⟩ := mem_image.mp hm
    obtain ⟨hxT, hxP⟩ := mem_filter.mp hx
    exact hNonzero x hxT hxP hr
  refine le_trans ?_ (b22Kernel_sum_nonzero_sq_le_cover hn hArc (S.image r) hNo)
  rw [sum_image hInj]
  change _ ≤ ∑ x ∈ T.filter P, ‖kernel (wideArcs n)ᶜ (r x)‖ ^ 2
  rw [sum_filter]
  apply sum_le_sum
  intro x hx
  by_cases hp : P x <;> simp [hp]


end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CharacterEnergy

open Finset
open scoped ComplexConjugate

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The Hermitian sum over pairs with equal labels. -/
def collisionEnergy {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (label : ι → κ) (w : ι → ℂ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ S, if label x = label y then w x * conj (w y) else 0

/-- Grouping equal labels keeps the weights inside each squared norm. -/
theorem collisionEnergy_eq_fibreSquares {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (label : ι → κ) (w : ι → ℂ) :
    collisionEnergy S label w =
      ∑ z ∈ S.image label, (↑‖∑ x ∈ S.filter (fun x => label x = z), w x‖ : ℂ) ^ 2 := by
  classical
  have expand (z : κ) :
      (↑‖∑ x ∈ S.filter (fun x => label x = z), w x‖ : ℂ) ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S,
        if label x = z ∧ label y = z then w x * conj (w y) else 0 := by
    rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : label x = z
    · simp only [hx, ite_true, true_and, sum_filter]
    · simp [hx]
  symm
  simp_rw [expand]
  rw [sum_comm]
  unfold collisionEnergy
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : label x = label y
  · rw [ite_eq_left hxy, sum_eq_single (label x)]
    · simp [hxy]
    · intro z _ hz
      simp [Ne.symm hz]
    · exact fun h => (h (mem_image_of_mem label hx)).elim
  · rw [ite_eq_right hxy]
    exact sum_eq_zero fun z _ => ite_eq_right fun hz => hxy (hz.1.trans hz.2.symm)

private theorem conj_dirichlet_apply {q : ℕ} (χ : DirichletCharacter ℂ q)
    {b : ZMod q} (hb : IsUnit b) : conj (χ b) = χ b⁻¹ := by
  have hNorm : ‖χ b‖ = 1 := by simpa only [hb.unit_spec] using χ.unit_norm_eq_one hb.unit
  have hNonzero : χ b ≠ 0 := by
    intro h
    norm_num [h] at hNorm
  apply mul_left_cancel₀ hNonzero
  rw [Complex.mul_conj', hNorm, ← map_mul, ZMod.mul_inv_of_unit b hb, map_one, Complex.ofReal_one,
    one_pow]

private theorem dirichlet_kernel (q : ℕ) [NeZero q] (a b : ZMod q) (hb : IsUnit b) :
    (∑ χ : DirichletCharacter ℂ q, χ a * conj (χ b)) =
      if a = b then (q.totient : ℂ) else 0 := by
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * χ a := by
      exact sum_congr rfl fun χ _ => by rw [conj_dirichlet_apply χ hb, mul_comm]
    _ = _ := by simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a, eq_comm]

/-- Character orthogonality for arbitrary complex weights indexed by a finite set of units. -/
theorem dirichletMoment_eq_collisionEnergy {ι : Type*} (q : ℕ) [NeZero q]
    (S : Finset ι) (label : ι → ZMod q) (w : ι → ℂ)
    (hUnit : ∀ x ∈ S, IsUnit (label x)) :
    (∑ χ : DirichletCharacter ℂ q, (↑‖∑ x ∈ S, w x * χ (label x)‖ : ℂ) ^ 2) =
      (q.totient : ℂ) * collisionEnergy S label w := by
  classical
  have expand (χ : DirichletCharacter ℂ q) :
      (↑‖∑ x ∈ S, w x * χ (label x)‖ : ℂ) ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, w x * conj (w y) * (χ (label x) * conj (χ (label y))) := by
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul]
    ring
  simp_rw [expand]
  rw [sum_comm, collisionEnergy, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum, dirichlet_kernel q _ _ (hUnit y hy)]
  split_ifs <;> ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeTargetJacobi

open Finset
open scoped Classical ComplexConjugate

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The multiplicative transform on the nonzero residues of a prime field,
written as a sum on the field by extending the input by zero. -/
theorem primeCharTransform_energy {p : ℕ} [hp : Fact p.Prime] (H : ZMod p → ℂ) (hZero : H 0 = 0) :
    (∑ χ : DirichletCharacter ℂ p, ‖∑ t : ZMod p, H t * χ t‖ ^ 2) =
      ((p - 1 : ℕ) : ℝ) * ∑ t : ZMod p, ‖H t‖ ^ 2 := by
  let S := (univ : Finset (ZMod p)).erase 0
  have hUnit (x : ZMod p) (hx : x ∈ S) : IsUnit (id x) :=
    isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1
  have hMom := dirichletMoment_eq_collisionEnergy p S id H hUnit
  have hOnSupport (χ : DirichletCharacter ℂ p) :
      (∑ t ∈ S, H t * χ t) = ∑ t : ZMod p, H t * χ t := by
    rw [← sum_erase_add (univ : Finset (ZMod p)) _ (mem_univ (0 : ZMod p)), hZero, zero_mul, add_zero]
  have hColl : collisionEnergy S id H = ∑ t : ZMod p, (↑‖H t‖ : ℂ) ^ 2 := by
    unfold collisionEnergy
    calc
      _ = ∑ t ∈ S, (↑‖H t‖ : ℂ) ^ 2 := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_eq_single x]
        · simp only [id_eq, ite_true, ← Complex.mul_conj']
        · intro y _ hy
          simp [Ne.symm hy]
        · exact fun hm => (hm hx).elim
      _ = _ := by
        rw [← sum_erase_add (univ : Finset (ZMod p)) _ (mem_univ (0 : ZMod p))]
        simp [S, hZero]
  simp only [id_eq] at hMom
  simp_rw [hOnSupport] at hMom
  rw [hColl, Nat.totient_prime hp.out] at hMom
  apply Complex.ofReal_injective
  push_cast
  exact hMom

def primeNormalizedCharCoeff {p : ℕ} [Fact p.Prime] (U : ZMod p → ℂ)
    (χ : DirichletCharacter ℂ p) : ℂ :=
  (∑ t : ZMod p, U t * χ⁻¹ t) / ((p - 1 : ℕ) : ℂ)

theorem primeNormalizedCharCoeff_energy {p : ℕ} [hp : Fact p.Prime] (U : ZMod p → ℂ)
    (hZero : U 0 = 0) :
    (∑ χ : DirichletCharacter ℂ p, ‖primeNormalizedCharCoeff U χ‖ ^ 2) =
      (∑ t : ZMod p, ‖U t‖ ^ 2) / ((p - 1 : ℕ) : ℝ) := by
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hR : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hp1.ne'
  have hPerm : (∑ χ : DirichletCharacter ℂ p, ‖∑ t : ZMod p, U t * χ⁻¹ t‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ p, ‖∑ t : ZMod p, U t * χ t‖ ^ 2 :=
    Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ p)) (fun χ => ‖∑ t : ZMod p, U t * χ t‖ ^ 2)
  calc
    _ = (∑ χ : DirichletCharacter ℂ p, ‖∑ t : ZMod p, U t * χ⁻¹ t‖ ^ 2) /
        ((p - 1 : ℕ) : ℝ) ^ 2 := by
      simp only [primeNormalizedCharCoeff, norm_div, Complex.norm_natCast, div_pow]
      rw [sum_div]
    _ = _ := by
      rw [hPerm, primeCharTransform_energy U hZero]
      field_simp [hR]

theorem sum_primeNormalizedCharCoeff_eq {p : ℕ} [hp : Fact p.Prime] (U : ZMod p → ℂ)
    (hZero : U 0 = 0) (x : ZMod p) :
    (∑ χ : DirichletCharacter ℂ p, primeNormalizedCharCoeff U χ * χ x) = U x := by
  by_cases hx : x = 0
  · rw [hx, hZero]
    refine sum_eq_zero fun χ _ => ?_
    rw [χ.map_nonunit (by simp : ¬IsUnit (0 : ZMod p)), mul_zero]
  let D : ℂ := ((p - 1 : ℕ) : ℂ)
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hD : D ≠ 0 := by dsimp only [D]; exact_mod_cast hp1.ne'
  have hEach (t : ZMod p) :
      U t * (∑ χ : DirichletCharacter ℂ p, χ t⁻¹ * χ x) =
        if t = x then U t * D else 0 := by
    by_cases ht : t = 0
    · simp [ht, hZero, Ne.symm hx]
    · rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr ht) x,
        Nat.totient_prime hp.out]
      by_cases htx : t = x
      · simp [htx, D]
      · simp [htx]
  calc
    _ = D⁻¹ * ∑ χ : DirichletCharacter ℂ p, ∑ t : ZMod p, U t * (χ t⁻¹ * χ x) := by
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      simp only [primeNormalizedCharCoeff, MulChar.inv_apply', div_eq_mul_inv, sum_mul, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      dsimp only [D]
      ring
    _ = D⁻¹ * ∑ t : ZMod p, U t * (∑ χ : DirichletCharacter ℂ p, χ t⁻¹ * χ x) := by
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
    _ = D⁻¹ * (U x * D) := by
      simp_rw [hEach]
      rw [sum_eq_single x]
      · simp
      · intro t _ ht
        simp [ht]
      · exact fun h => (h (mem_univ x)).elim
    _ = _ := by field_simp [hD]

/-- The physical read of a nonzero residue on a fixed sheet uses the original
wide-arc kernel and an arbitrary total gate. -/
def b22PrimeSheetKernel (n p : ℕ) (shift : ℤ) (P : ℕ → Prop) (z : ZMod p) : ℂ :=
  if z ≠ 0 ∧ P z.val ∧ (z.val : ℤ) + shift ≠ 0 then
    kernel (wideArcs n)ᶜ ((z.val : ℤ) + shift) else 0

theorem norm_b22PrimeSheetKernel_sq_le {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (shift : ℤ) (P : ℕ → Prop) :
    (∑ z : ZMod p, ‖b22PrimeSheetKernel n p shift P z‖ ^ 2) ≤
      2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) := by
  let r (z : ZMod p) : ℤ := (z.val : ℤ) + shift
  let cut (z : ZMod p) : Prop := z ≠ 0 ∧ P z.val ∧ r z ≠ 0
  have hInj : Function.Injective r := by
    intro x y he
    have hVal : x.val = y.val := by change (x.val : ℤ) + shift = (y.val : ℤ) + shift at he; omega
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hVal]
  refine le_trans ?_ (b22Kernel_sum_masked_sq_le_cover hn hArc univ r cut
    hInj.injOn (fun _ _ hz => hz.2.2))
  refine sum_le_sum fun z _ => ?_
  by_cases hz : cut z <;> simp [b22PrimeSheetKernel, cut, r] at hz ⊢

/-- On any physical sheet, the sparse character product estimate uses the
true uncentered mask and the normalized energy of the two original rows. -/
theorem norm_b22PrimeSheet_jacobiProducts_sq_le {n p : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (shift : ℤ) (P : ℕ → Prop) (U V : ZMod p → ℂ) (hU : U 0 = 0) (hV : V 0 = 0)
    (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    ‖∑ ν ∈ S, jacobiProductRow (primeNormalizedCharCoeff U) (primeNormalizedCharCoeff V) ν *
      ∑ z : ZMod p, b22PrimeSheetKernel n p shift P z * ν z‖ ^ 2 ≤
      ((S.card : ℝ) * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
        (2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ)) *
        (∑ z : ZMod p, ‖U z‖ ^ 2) * ∑ z : ZMod p, ‖V z‖ ^ 2 := by
  let H := b22PrimeSheetKernel n p shift P
  let M (ν : DirichletCharacter ℂ p) := ∑ z : ZMod p, H z * ν z
  have hH0 : H 0 = 0 := by simp [H, b22PrimeSheetKernel]
  have hH := norm_b22PrimeSheetKernel_sq_le (p := p) hn hArc shift P
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hDen : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1
  have hM : (∑ ν ∈ S, ‖M ν‖ ^ 2) ≤
      ((p - 1 : ℕ) : ℝ) * (2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ)) := by
    calc
      _ ≤ ∑ ν : DirichletCharacter ℂ p, ‖M ν‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ((p - 1 : ℕ) : ℝ) * ∑ z : ZMod p, ‖H z‖ ^ 2 := primeCharTransform_energy H hH0
      _ ≤ _ := mul_le_mul_of_nonneg_left hH hDen.le
  change ‖∑ ν ∈ S, jacobiProductRow (primeNormalizedCharCoeff U) (primeNormalizedCharCoeff V) ν *
    M ν‖ ^ 2 ≤ _
  refine (norm_sum_jacobiProductRows_sq_le (primeNormalizedCharCoeff U) (primeNormalizedCharCoeff V) M
    S hS).trans ?_
  rw [primeNormalizedCharCoeff_energy U hU, primeNormalizedCharCoeff_energy V hV]
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_
  field_simp [hDen.ne']

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeVaughanJacobi

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget)

/-- A single residue lift of the actual one-sided Vaughan signal, with
independent short and physical phases and a common divisor variable. -/
def b22PrimeVaughanInput (n p i d : ℕ) (P : ℕ → Prop) (z : ℕ → ℂ)
    (v : ZMod p → ℂ) (u : ZMod p) : ℂ :=
  let m := i * p + u.val
  if u ≠ 0 ∧ m ∈ Icc 1 n ∧ d ∣ m ∧ P m then
    v u * b22PhysicalQuotientCoefficient n 1 (b22AtomPhaseWeight (b22GoodVaughanRest n) z) m
  else 0

theorem b22PrimeVaughanInput_energy_le {n p i d : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hd : 0 < d)
    (P : ℕ → Prop) (z : ℕ → ℂ) (v : ZMod p → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ 1) :
    (∑ u : ZMod p, ‖b22PrimeVaughanInput n p i d P z v u‖ ^ 2) ≤
      ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * logBudget n ^ 257 := by
  let m (u : ZMod p) := i * p + u.val
  let cut (u : ZMod p) := u ≠ 0 ∧ m u ∈ Icc 1 n ∧ d ∣ m u ∧ P (m u)
  let T := (univ : Finset (ZMod p)).filter cut
  let F (x : ℕ) := b22PhysicalQuotientCoefficient n 1 (b22AtomPhaseWeight (b22GoodVaughanRest n) z) x
  have hInj : Function.Injective m := by
    intro x y he
    have hVal : x.val = y.val := by exact Nat.add_left_cancel he
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hVal]
  have hSub : T.image m ⊆ (Icc 1 n).filter (fun x => d ∣ x) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have h := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨h.2.1, h.2.2.1⟩
  calc
    _ ≤ ∑ u ∈ T, ‖F (m u)‖ ^ 2 := by
      rw [show T = univ.filter cut from rfl, sum_filter]
      refine sum_le_sum fun u _ => ?_
      by_cases hu : cut u
      · have hNorm : ‖v u * F (m u)‖ ≤ ‖F (m u)‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hv u)
        simpa [b22PrimeVaughanInput, m, cut, F] using
          (show ‖if cut u then v u * F (m u) else 0‖ ^ 2 ≤ if cut u then ‖F (m u)‖ ^ 2 else 0 by
            simpa only [hu, ite_true] using pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
      · have hZero : b22PrimeVaughanInput n p i d P z v u = 0 := by
          unfold b22PrimeVaughanInput
          exact ite_eq_right (show ¬(u ≠ 0 ∧ i * p + u.val ∈ Icc 1 n ∧
            d ∣ (i * p + u.val) ∧ P (i * p + u.val)) from hu)
        rw [hZero, ite_eq_right hu]
        simp
    _ = ∑ x ∈ T.image m, ‖F x‖ ^ 2 := by
      symm
      exact sum_image (s := T) (f := fun x => ‖F x‖ ^ 2) hInj.injOn
    _ ≤ ∑ x ∈ (Icc 1 n).filter (fun x => d ∣ x), ‖F x‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := b22GoodRestPhysicalCoefficient_energy_on_multiples_le hn hd z hz

/-- The exact field convolution on a fixed sheet is the sum of its Jacobi rows. -/
theorem b22PrimeSheet_convolution_eq_jacobiProducts {n p : ℕ} [Fact p.Prime]
    (shift : ℤ) (P : ℕ → Prop) (U V : ZMod p → ℂ) (hU : U 0 = 0) (hV : V 0 = 0) :
    (∑ x : ZMod p, ∑ y : ZMod p, b22PrimeSheetKernel n p shift P (x + y) * U x * V y) =
      ∑ ν : DirichletCharacter ℂ p, jacobiProductRow (primeNormalizedCharCoeff U)
        (primeNormalizedCharCoeff V) ν * ∑ z : ZMod p, b22PrimeSheetKernel n p shift P z * ν z := by
  have hH0 : b22PrimeSheetKernel n p shift P 0 = 0 := by simp [b22PrimeSheetKernel]
  simpa only [sum_primeNormalizedCharCoeff_eq U hU, sum_primeNormalizedCharCoeff_eq V hV] using
    sum_mulChar_expansions_eq_jacobiProductRows (primeNormalizedCharCoeff U)
      (primeNormalizedCharCoeff V) (b22PrimeSheetKernel n p shift P) hH0

/-- A sparse set of nonprincipal Jacobi rows of two true Vaughan inputs
has a uniform bound on each lift, before summing the physical gates. -/
theorem norm_b22PrimeVaughan_jacobiProducts_sq_le {n p i j d : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hd : 0 < d) (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (shift : ℤ) (P L R : ℕ → Prop) (z w : ℕ → ℂ) (v u : ZMod p → ℂ)
    (hz : ∀ k, ‖z k‖ ≤ 1) (hw : ∀ k, ‖w k‖ ≤ 1)
    (hv : ∀ k, ‖v k‖ ≤ 1) (hu : ∀ k, ‖u k‖ ≤ 1)
    (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    ‖∑ ν ∈ S, jacobiProductRow
        (primeNormalizedCharCoeff (b22PrimeVaughanInput n p i d L z v))
        (primeNormalizedCharCoeff (b22PrimeVaughanInput n p j d R w u)) ν *
      ∑ t : ZMod p, b22PrimeSheetKernel n p shift P t * ν t‖ ^ 2 ≤
      ((S.card : ℝ) * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
        (2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ)) *
        (((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * logBudget n ^ 257) ^ 2 := by
  let U := b22PrimeVaughanInput n p i d L z v
  let V := b22PrimeVaughanInput n p j d R w u
  let W := ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * logBudget n ^ 257
  let C := ((S.card : ℝ) * (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
    (2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ))
  have hU0 : U 0 = 0 := by simp [U, b22PrimeVaughanInput]
  have hV0 : V 0 = 0 := by simp [V, b22PrimeVaughanInput]
  have hU := b22PrimeVaughanInput_energy_le (i := i) hn hd L z v hz hv
  have hV := b22PrimeVaughanInput_energy_le (i := j) hn hd R w u hw hu
  have hC : 0 ≤ C := by unfold C b22NormalizedArcWidth; positivity
  refine (norm_b22PrimeSheet_jacobiProducts_sq_le hn hArc shift P U V hU0 hV0 S hS).trans ?_
  change C * (∑ t : ZMod p, ‖U t‖ ^ 2) * (∑ t : ZMod p, ‖V t‖ ^ 2) ≤ C * W ^ 2
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hU hC) hV
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hC (le_trans (sum_nonneg fun _ _ => sq_nonneg _) hU))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimePhysicalSheets

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A physical position of a genuine atom is a unit modulo the prime
half-target when the short coordinate lies strictly between 2 and that prime. -/
theorem b22Atom_physical_not_dvd_prime {p : ℕ} (hp : p.Prime) {a : Atom}
    (ha : a ∈ atoms (2 * p) .second) (hLower : 2 < a.short) (hUpper : a.short < p) :
    ¬p ∣ a.physical := by
  intro hP
  obtain ⟨k, hk⟩ := hP
  have hm := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
  have hK0 : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    omega
  have hK : k ≤ 2 := by
    have hh := hm.2
    rw [hk, mul_comm 2 p] at hh
    exact Nat.le_of_mul_le_mul_left hh hp.pos
  have hC : p.Coprime a.short := (hp.coprime_iff_not_dvd).2 fun h =>
    (not_le_of_gt hUpper) (Nat.le_of_dvd (b22Atom_short_pos ha) h)
  have hD : a.short ∣ p * k := by
    rw [← hk, b22Atom_physical_eq_mul ha]
    exact dvd_mul_right _ _
  exact (not_le_of_gt hLower) ((Nat.le_of_dvd hK0 (hC.symm.dvd_of_dvd_mul_left hD)).trans hK)

/-- The true interior gcd gate rules out a zero residue for the nonzero offset. -/
theorem b22PrimeTargetNonzeroCut_cast_ne_zero {p x y : ℕ}
    (hpJ : ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ < p)
    (h : b22PrimeTargetNonzeroCut (2 * p) x y) : ((x + y : ℕ) : ZMod p) ≠ 0 := by
  intro hZero
  have hm : p ∣ x + y := (ZMod.natCast_eq_zero_iff _ _).1 hZero
  have hn : p ∣ 2 * p := dvd_mul_left _ _
  have hI : (p : ℤ) ∣ ((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.2 hm) (Int.natCast_dvd_natCast.2 hn)
  have hD : p ∣ (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs :=
    Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hI)
  have hGcd := Nat.dvd_gcd hD hn
  have hGcd0 := Nat.gcd_pos_of_pos_right (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs
    (Nat.mul_pos (by decide : 0 < 2) ((Nat.zero_le _).trans_lt hpJ))
  apply h.1.1.2
  refine ⟨h.2, ?_⟩
  exact hpJ.trans_le (Nat.le_of_dvd hGcd0 hGcd)

/-- Every actual unit position of the twice-prime target is in one of two copies
of the nonzero residue classes. The sum permits arbitrary complex weights. -/
theorem sum_twice_target_unit_positions {p : ℕ} [NeZero p]
    (F : ℕ → ℂ) (hZero : ∀ m ∈ Icc 1 (2 * p), p ∣ m → F m = 0) :
    (∑ m ∈ Icc 1 (2 * p), F m) =
      ∑ i ∈ range 2, ∑ u : ZMod p, if u = 0 then 0 else F (i * p + u.val) := by
  let M := Icc 1 (2 * p)
  let U := (univ : Finset (ZMod p)).erase 0
  let dest (t : ℕ × ZMod p) := t.1 * p + t.2.val
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hCast (t : ℕ × ZMod p) : (dest t : ZMod p) = t.2 := by
    dsimp only [dest]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p), mul_zero, zero_add]
  have hFind : (∑ t ∈ range 2 ×ˢ U, F (dest t)) =
      ∑ m ∈ M.filter (fun m => ¬p ∣ m), F m := by
    refine sum_bij (fun t _ => dest t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      obtain ⟨hi, hu⟩ := mem_product.mp ht
      have hu0 := (mem_erase.mp hu).1
      have hv0 : 0 < t.2.val := Nat.pos_of_ne_zero (fun h => hu0 (by
        simpa only [h, Nat.cast_zero] using (ZMod.natCast_zmod_val t.2).symm))
      have hv := ZMod.val_lt t.2
      have hi' : t.1 = 0 ∨ t.1 = 1 := by have := mem_range.mp hi; omega
      have hM : dest t ∈ M := by
        apply mem_Icc.mpr
        rcases hi' with h | h <;> simp [dest, h] <;> omega
      exact mem_filter.mpr ⟨hM, fun hD =>
        hu0 ((hCast t).symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 hD))⟩
    · intro a _ b _ he
      have hV : a.2 = b.2 := (hCast a).symm.trans ((congrArg (fun m : ℕ => (m : ZMod p)) he).trans (hCast b))
      have hh : a.1 * p + a.2.val = b.1 * p + a.2.val := by
        change a.1 * p + a.2.val = b.1 * p + b.2.val at he
        simpa only [← hV] using he
      exact Prod.ext (mul_right_cancel₀ hp.ne' (Nat.add_right_cancel hh)) hV
    · intro m hm
      obtain ⟨hmM, hNot⟩ := mem_filter.mp hm
      have hNotTop : m ≠ 2 * p := fun h => hNot (h.symm ▸ dvd_mul_left p 2)
      have hmLt : m < 2 * p := lt_of_le_of_ne (mem_Icc.mp hmM).2 hNotTop
      refine ⟨(m / p, (m : ZMod p)), mem_product.mpr
        ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).2 (by simpa only [mul_comm] using hmLt)),
          mem_erase.mpr ⟨fun hz => hNot ((ZMod.natCast_eq_zero_iff _ _).1 hz), mem_univ _⟩⟩, ?_⟩
      change m / p * p + (m : ZMod p).val = m
      rw [ZMod.val_natCast, mul_comm (m / p) p, add_comm]
      exact Nat.mod_add_div m p
  calc
    _ = ∑ m ∈ M.filter (fun m => ¬p ∣ m), F m := by
      symm
      refine sum_subset (filter_subset _ _) (fun m hm h => hZero m hm ?_)
      by_contra hd
      exact h (mem_filter.mpr ⟨hm, hd⟩)
    _ = ∑ t ∈ range 2 ×ˢ U, F (dest t) := hFind.symm
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [show U = univ.filter (fun u : ZMod p => u ≠ 0) by ext; simp [U], sum_filter]
      exact sum_congr rfl fun u _ => by by_cases hu : u = 0 <;> simp [hu, dest]

def b22PrimeCarry {p : ℕ} (u v : ZMod p) : ℕ := (u.val + v.val) / p

theorem b22PrimeCarry_lt_two {p : ℕ} [NeZero p] (u v : ZMod p) :
    b22PrimeCarry u v < 2 := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  apply (Nat.div_lt_iff_lt_mul hp).2
  have hU := ZMod.val_lt u
  have hV := ZMod.val_lt v
  omega

theorem b22PrimeSheet_total {p : ℕ} [NeZero p] (i j : ℕ) (u v : ZMod p) :
    (i * p + u.val) + (j * p + v.val) =
      (i + j + b22PrimeCarry u v) * p + (u + v).val := by
  rw [ZMod.val_add]
  have hSum := Nat.mod_add_div (u.val + v.val) p
  simp only [b22PrimeCarry, Nat.add_mul]
  rw [mul_comm ((u.val + v.val) / p) p]
  omega

/-- Partition the actual total by its carry, using the same original function
of the physical total on both possible carry values. -/
theorem b22PrimeSheet_total_eq_carry_sum {p : ℕ} [NeZero p]
    (i j : ℕ) (u v : ZMod p) (H : ℕ → ℂ) :
    H ((i * p + u.val) + (j * p + v.val)) =
      ∑ c ∈ range 2, if b22PrimeCarry u v = c then H ((i + j + c) * p + (u + v).val) else 0 := by
  rw [b22PrimeSheet_total i j u v]
  symm
  rw [sum_eq_single_of_mem (b22PrimeCarry u v) (mem_range.mpr (b22PrimeCarry_lt_two u v))]
  · simp
  · intro c hc hne
    simp [Ne.symm hne]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeSheetGates

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The signed divisibility coefficient for keeping the small-gcd pairs. -/
def b22SmallCommonDivisorCoefficient (Z d : ℕ) : ℂ :=
  (if d = 1 then 1 else 0) - b22CommonDivisorCoefficient Z d

theorem norm_b22SmallCommonDivisorCoefficient_le (Z d : ℕ) :
    ‖b22SmallCommonDivisorCoefficient Z d‖ ≤ 1 + (d.divisors.card : ℝ) := by
  have hOne : ‖(if d = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by by_cases h : d = 1 <;> simp [h]
  exact (norm_sub_le _ _).trans (add_le_add hOne (norm_b22CommonDivisorCoefficient_le Z d))

/-- The common physical gcd gate separates exactly into the same divisor
condition on the two inputs. -/
theorem sum_b22SmallCommonDivisorGate {n x y : ℕ} (hx : x ∈ Icc 1 n) (Z : ℕ) :
    (∑ d ∈ Icc 1 n, if d ∣ x ∧ d ∣ y then b22SmallCommonDivisorCoefficient Z d else 0) =
      if x.gcd y ≤ Z then (1 : ℂ) else 0 := by
  let g := x.gcd y
  have hx0 : 0 < x := (mem_Icc.mp hx).1
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hx0
  have hgN : g ≤ n := (Nat.le_of_dvd hx0 (Nat.gcd_dvd_left _ _)).trans (mem_Icc.mp hx).2
  have hSub : g.divisors ⊆ Icc 1 n := fun d hd =>
    let hD := (Nat.mem_divisors.mp hd).1
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hD hg0, (Nat.le_of_dvd hg0 hD).trans hgN⟩
  have hDvd (d : ℕ) : (d ∣ x ∧ d ∣ y) ↔ d ∣ g := Nat.dvd_gcd_iff.symm
  simp_rw [hDvd]
  have hSum :
      (∑ d ∈ Icc 1 n, if d ∣ g then b22SmallCommonDivisorCoefficient Z d else 0) =
        ∑ d ∈ g.divisors, b22SmallCommonDivisorCoefficient Z d := by
    symm
    calc
      _ = ∑ d ∈ g.divisors, if d ∣ g then b22SmallCommonDivisorCoefficient Z d else 0 :=
        sum_congr rfl fun d hd => (ite_eq_left (Nat.mem_divisors.mp hd).1).symm
      _ = _ := sum_subset hSub fun d _ hd => ite_eq_right (fun h =>
        hd (Nat.mem_divisors.mpr ⟨h, hg0.ne'⟩))
  rw [hSum]
  unfold b22SmallCommonDivisorCoefficient
  rw [sum_sub_distrib, sum_b22CommonDivisorCoefficient]
  have hOne : (∑ d ∈ g.divisors, if d = 1 then (1 : ℂ) else 0) = 1 := by
    rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hg0.ne'⟩)]
    · simp
    · intro d _ hd
      simp [hd]
  rw [hOne]
  by_cases h : x.gcd y ≤ Z <;> simp [g, h, not_lt_of_ge, lt_of_not_ge]

/-- The frozen strict short ratio factors with a logarithmic total coefficient
mass, uniformly before any of the physical conditions are applied. -/
theorem b22_original_shortRatio_factor (n : ℕ) (hn : 1 ≤ n) :
    ∃ β : ZMod (shortRatioModulus (edgeTwo n)) → ℂ,
      (∑ k : ZMod (shortRatioModulus (edgeTwo n)), ‖β k‖) ≤
        2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ) ∧
      ∀ a ∈ atoms n .second, ∀ b ∈ atoms n .second,
        (if ¬balancedShorts n a b then (1 : ℂ) else 0) =
          ∑ k : ZMod (shortRatioModulus (edgeTwo n)), β k *
            ZMod.stdAddChar (k * (shortLogLabel (edgeTwo n) a.short : ZMod (shortRatioModulus (edgeTwo n)))) *
            ZMod.stdAddChar (-(k * (shortLogLabel (edgeTwo n) b.short : ZMod (shortRatioModulus (edgeTwo n))))) := by
  let W := edgeTwo n
  let N := shortRatioModulus W
  have hW : 0 < W := b22EdgeTwo_pos hn
  have hMod := shortRatioModulus_properties hW
  have : NeZero N := ⟨by have := hMod.2.2; omega⟩
  let s := (1 + Real.log n) ^ (3 / 50 : ℝ)
  obtain ⟨β, hβ, hEq⟩ := shortLogLabel_fourierCut (N := N) W hW s hMod.1
  refine ⟨β, (sum_le_sum fun k _ => hβ k).trans (shortRatioEnvelope_sum_le W hW), ?_⟩
  intro a ha b hb
  simpa only [balancedShorts, not_le, s, W, N] using
    hEq a.short b.short (b22Atom_short_pos ha) (b22Atom_short_le_edgeTwo ha)
      (b22Atom_short_pos hb) (b22Atom_short_le_edgeTwo hb)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeNonzeroFactorization

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A block with independent short phases and one common divisibility variable
on the original physical kernel. The physical condition depends only on positions. -/
def b22IndependentDivisibilityBlock (n d : ℕ) (P : ℕ → ℕ → Prop)
    (u v : ℕ → ℕ → ℝ) (aPhase bPhase : ℕ → ℂ) : ℂ :=
  ∑ a ∈ atoms n .second, ∑ b ∈ atoms n .second,
    if (d ∣ a.physical ∧ d ∣ b.physical) ∧ P a.physical b.physical then
      (a.weight (u a.short) : ℂ) * aPhase a.short * (b.weight (v b.short) : ℂ) * bPhase b.short *
        kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)
    else 0

/-- Recover the original short comparison and the small physical gcd gate
by summing the independent blocks against their exact coefficients. -/
theorem b22SeparatedPhysicalCut_factor_with_gate (n Z : ℕ) (hn : 1 ≤ n) :
    ∃ β : ZMod (shortRatioModulus (edgeTwo n)) → ℂ,
      (∑ k : ZMod (shortRatioModulus (edgeTwo n)), ‖β k‖) ≤
        2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ) ∧
      (∀ a ∈ atoms n .second, ∀ b ∈ atoms n .second,
        (if ¬balancedShorts n a b then (1 : ℂ) else 0) =
          ∑ k : ZMod (shortRatioModulus (edgeTwo n)), β k *
            ZMod.stdAddChar (k * (shortLogLabel (edgeTwo n) a.short : ZMod _)) *
            ZMod.stdAddChar (-(k * (shortLogLabel (edgeTwo n) b.short : ZMod _)))) ∧
      ∀ (P : ℕ → ℕ → Prop) (u v : ℕ → ℕ → ℝ),
        b22SeparatedWeightedPhysicalCut n u v (fun x y => x.gcd y ≤ Z ∧ P x y) =
          ∑ k : ZMod (shortRatioModulus (edgeTwo n)), β k *
            ∑ d ∈ Icc 1 n, b22SmallCommonDivisorCoefficient Z d *
              b22IndependentDivisibilityBlock n d P u v
                (fun a => ZMod.stdAddChar (k * (shortLogLabel (edgeTwo n) a : ZMod _)))
                (fun b => ZMod.stdAddChar (-(k * (shortLogLabel (edgeTwo n) b : ZMod _)))) := by
  let T := atoms n .second
  let D := Icc 1 n
  let N := shortRatioModulus (edgeTwo n)
  let U : Finset (ZMod N) := univ
  obtain ⟨β, hβ, hShort⟩ := b22_original_shortRatio_factor n hn
  refine ⟨β, hβ, hShort, ?_⟩
  intro P u v
  let L (k : ZMod N) (a : Atom) := ZMod.stdAddChar (k * (shortLogLabel (edgeTwo n) a.short : ZMod N))
  let R (k : ZMod N) (b : Atom) := ZMod.stdAddChar (-(k * (shortLogLabel (edgeTwo n) b.short : ZMod N)))
  let term (a b : Atom) := (a.weight (u a.short) : ℂ) * (b.weight (v b.short) : ℂ) *
    kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)
  let divisorCoeff (d : ℕ) := b22SmallCommonDivisorCoefficient Z d
  let f (k : ZMod N) (d : ℕ) (a b : Atom) :=
    β k * (divisorCoeff d * (if (d ∣ a.physical ∧ d ∣ b.physical) ∧ P a.physical b.physical then
      (a.weight (u a.short) : ℂ) * L k a * (b.weight (v b.short) : ℂ) * R k b *
        kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n) else 0))
  symm
  calc
    _ = ∑ k ∈ U, ∑ d ∈ D, ∑ a ∈ T, ∑ b ∈ T, f k d a b := by
      simp only [U, D, T, b22IndependentDivisibilityBlock, f, L, R, divisorCoeff, mul_sum]
      rfl
    _ = ∑ k ∈ U, ∑ a ∈ T, ∑ b ∈ T, ∑ d ∈ D, f k d a b := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm (s := D) (t := T)]
      exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ T, ∑ b ∈ T, ∑ k ∈ U, ∑ d ∈ D, f k d a b := by
      rw [sum_comm (s := U) (t := T)]
      exact sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      unfold b22SeparatedWeightedPhysicalCut
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      by_cases hP : P a.physical b.physical
      · have hD (k : ZMod N) :
            (∑ d ∈ D, f k d a b) =
              (β k * L k a * R k b) * term a b * (if a.physical.gcd b.physical ≤ Z then 1 else 0) := by
          rw [← sum_b22SmallCommonDivisorGate (b22Atom_physical_mem_Icc ha) Z, mul_sum]
          refine sum_congr rfl fun d _ => ?_
          by_cases hdiv : d ∣ a.physical ∧ d ∣ b.physical
          · simp only [f, hdiv, hP, true_and, ite_true, term, divisorCoeff]
            ring
          · simp [f, hdiv, divisorCoeff]
        simp_rw [hD]
        rw [← sum_mul, ← sum_mul]
        change (∑ k : ZMod N, β k * L k a * R k b) * term a b *
          (if a.physical.gcd b.physical ≤ Z then 1 else 0) = _
        rw [show (∑ k : ZMod N, β k * L k a * R k b) =
          (if ¬balancedShorts n a b then (1 : ℂ) else 0) by exact (hShort a ha b hb).symm]
        by_cases hg : a.physical.gcd b.physical ≤ Z <;> by_cases hs : balancedShorts n a b <;>
          simp [hg, hs, hP, term]
      · simp [f, hP]

theorem b22SeparatedPhysicalCut_factor (n Z : ℕ) (hn : 1 ≤ n) :
    ∃ β : ZMod (shortRatioModulus (edgeTwo n)) → ℂ,
      (∑ k : ZMod (shortRatioModulus (edgeTwo n)), ‖β k‖) ≤
        2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ) ∧
      ∀ (P : ℕ → ℕ → Prop) (u v : ℕ → ℕ → ℝ),
        b22SeparatedWeightedPhysicalCut n u v (fun x y => x.gcd y ≤ Z ∧ P x y) =
          ∑ k : ZMod (shortRatioModulus (edgeTwo n)), β k *
            ∑ d ∈ Icc 1 n, b22SmallCommonDivisorCoefficient Z d *
              b22IndependentDivisibilityBlock n d P u v
                (fun a => ZMod.stdAddChar (k * (shortLogLabel (edgeTwo n) a : ZMod _)))
                (fun b => ZMod.stdAddChar (-(k * (shortLogLabel (edgeTwo n) b : ZMod _)))) := by
  obtain ⟨β, hβ, _, hFactor⟩ := b22SeparatedPhysicalCut_factor_with_gate n Z hn
  exact ⟨β, hβ, hFactor⟩

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimePhysicalConvolution

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22LiftPhysicalSheet {p : ℕ} (A : ℕ → ℂ) (i : ℕ) (u : ZMod p) : ℂ :=
  if u = 0 then 0 else A (i * p + u.val)

/-- Both physical coordinates are reindexed by their independent residue
lifts. The original function of the integer sum is retained. -/
theorem sum_twice_target_pair_sheets {p : ℕ} [NeZero p]
    (A B H : ℕ → ℂ)
    (hA : ∀ x ∈ Icc 1 (2 * p), p ∣ x → A x = 0)
    (hB : ∀ y ∈ Icc 1 (2 * p), p ∣ y → B y = 0) :
    (∑ x ∈ Icc 1 (2 * p), ∑ y ∈ Icc 1 (2 * p), H (x + y) * A x * B y) =
      ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ u : ZMod p, ∑ v : ZMod p,
        H ((i * p + u.val) + (j * p + v.val)) * b22LiftPhysicalSheet A i u * b22LiftPhysicalSheet B j v := by
  let I := Icc 1 (2 * p)
  let f (x y : ℕ) := H (x + y) * A x * B y
  have hRow : ∀ x ∈ I, p ∣ x → (∑ y ∈ I, f x y) = 0 := by
    intro x hx hD
    simp [f, hA x hx hD]
  have hCol (x : ℕ) : ∀ y ∈ I, p ∣ y → f x y = 0 := by
    intro y hy hD
    simp [f, hB y hy hD]
  calc
    _ = ∑ i ∈ range 2, ∑ u : ZMod p,
        if u = 0 then 0 else ∑ y ∈ I, f (i * p + u.val) y :=
      sum_twice_target_unit_positions (fun x => ∑ y ∈ I, f x y) hRow
    _ = ∑ i ∈ range 2, ∑ u : ZMod p, ∑ j ∈ range 2, ∑ v : ZMod p,
        H ((i * p + u.val) + (j * p + v.val)) * b22LiftPhysicalSheet A i u * b22LiftPhysicalSheet B j v := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · simp [hu, b22LiftPhysicalSheet]
      · rw [ite_eq_right hu]
        refine (sum_twice_target_unit_positions (f (i * p + u.val)) (hCol _)).trans ?_
        refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
        by_cases hv : v = 0 <;> simp [hv, hu, b22LiftPhysicalSheet, f]
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- The carry partition of the same convolution reads its kernel at exactly
the original integer total, even on the sheet above the residue wrap. -/
theorem sum_twice_target_pair_sheets_carries {p : ℕ} [NeZero p]
    (A B H : ℕ → ℂ)
    (hA : ∀ x ∈ Icc 1 (2 * p), p ∣ x → A x = 0)
    (hB : ∀ y ∈ Icc 1 (2 * p), p ∣ y → B y = 0) :
    (∑ x ∈ Icc 1 (2 * p), ∑ y ∈ Icc 1 (2 * p), H (x + y) * A x * B y) =
      ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2, ∑ u : ZMod p, ∑ v : ZMod p,
        if b22PrimeCarry u v = c then
          H ((i + j + c) * p + (u + v).val) * b22LiftPhysicalSheet A i u * b22LiftPhysicalSheet B j v else 0 := by
  rw [sum_twice_target_pair_sheets A B H hA hB]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let f (c : ℕ) (u v : ZMod p) := if b22PrimeCarry u v = c then
    H ((i + j + c) * p + (u + v).val) * b22LiftPhysicalSheet A i u * b22LiftPhysicalSheet B j v else 0
  have hEach (u v : ZMod p) :
      H ((i * p + u.val) + (j * p + v.val)) * b22LiftPhysicalSheet A i u * b22LiftPhysicalSheet B j v =
        ∑ c ∈ range 2, f c u v := by
    rw [b22PrimeSheet_total_eq_carry_sum i j u v H, sum_mul, sum_mul]
    exact sum_congr rfl fun c _ => by by_cases h : b22PrimeCarry u v = c <;> simp [h, f]
  simp_rw [hEach]
  change (∑ u : ZMod p, ∑ v : ZMod p, ∑ c ∈ range 2, f c u v) =
    ∑ c ∈ range 2, ∑ u : ZMod p, ∑ v : ZMod p, f c u v
  simp_rw [sum_comm (s := (univ : Finset (ZMod p))) (t := range 2)]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22KernelIntervalMass

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def geometricMagnitude (N : ℕ) (t : ℝ) : ℝ :=
  ‖∑ j ∈ range N, phase ((j : ℝ) * t)‖

private theorem continuous_geometricMagnitude (N : ℕ) : Continuous (geometricMagnitude N) := by
  unfold geometricMagnitude phase
  fun_prop

private theorem geometricMagnitude_le_length (N : ℕ) (t : ℝ) :
    geometricMagnitude N t ≤ (N : ℝ) := by
  have h := norm_phase_Ico_sum_le_cappedInverse 0 N (Nat.zero_le N) t
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at h
  exact h.trans (cappedPhaseInverse_le_length N t)

private theorem geometricMagnitude_le_fractInverse (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    geometricMagnitude N t ≤ (min t (1 - t))⁻¹ := by
  have h := norm_phase_Ico_sum_le_cappedInverse 0 N (Nat.zero_le N) t
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at h
  have hd : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
  unfold cappedPhaseInverse at h
  rw [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, ite_eq_right hd.ne'] at h
  exact h.trans (min_le_right _ _)

/-- The entire geometric polynomial has logarithmic integral of its absolute
value over one period, uniformly in the number of consecutive frequencies. -/
private theorem integral_geometricMagnitude_le (N : ℕ) :
    (∫ t in (0 : ℝ)..1, geometricMagnitude N t) ≤ 2 + 2 * Real.log (N : ℝ) := by
  let g := geometricMagnitude N
  have hg := continuous_geometricMagnitude N
  by_cases hN : 2 ≤ N
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by positivity
    let D : ℝ := 1 / N
    have hD0 : 0 < D := one_div_pos.mpr hN0
    have hD : D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
    have hc : (1 / 2 : ℝ) ≤ 1 - D := by linarith
    have hT : 1 - D ≤ 1 := by linarith
    have hInv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume D (1 / 2) :=
      (continuousOn_inv₀.mono (by
        intro t ht
        have ht' : t ∈ Set.Icc D (1 / 2) := by simpa only [Set.uIcc_of_le hD] using ht
        exact (hD0.trans_le ht'.1).ne')).intervalIntegrable
    have hInv' : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) volume (1 / 2) (1 - D) :=
      (continuousOn_inv₀.comp (by fun_prop) (by
        intro t ht
        have ht' : t ∈ Set.Icc (1 / 2 : ℝ) (1 - D) := by
          simpa only [Set.uIcc_of_le hc] using ht
        exact (show 0 < 1 - t by linarith only [ht'.2, hD0]).ne')).intervalIntegrable
    have hEdge (a b : ℝ) (hab : a ≤ b) :
        (∫ t in a..b, g t) ≤ (b - a) * (N : ℝ) := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on (μ := volume) hab (hg.intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b) (fun t _ => geometricMagnitude_le_length N t)
    have hLeft : (∫ t in 0..D, g t) ≤ 1 := by
      refine (hEdge 0 D hD0.le).trans_eq ?_
      simp only [sub_zero, D, one_div_mul_cancel hN0.ne']
    have hRight : (∫ t in (1 - D)..1, g t) ≤ 1 := by
      refine (hEdge (1 - D) 1 hT).trans_eq ?_
      rw [show 1 - (1 - D) = D by ring]
      exact one_div_mul_cancel hN0.ne'
    have hLog : Real.log ((1 / 2) / D) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ hD0).2
      rw [show (N : ℝ) * D = 1 by exact mul_one_div_cancel hN0.ne']
      norm_num
    have hMidLeft : (∫ t in D..(1 / 2), g t) ≤ Real.log (N : ℝ) := by
      refine (intervalIntegral.integral_mono_on hD (hg.intervalIntegrable _ _) hInv (fun t ht => ?_)).trans ?_
      · have h := geometricMagnitude_le_fractInverse N (t := t) ⟨hD0.trans_le ht.1, by linarith only [ht.2]⟩
        simpa only [min_eq_left (show t ≤ 1 - t by linarith only [ht.2])] using h
      · rw [integral_inv_of_pos hD0 (by norm_num)]
        exact hLog
    have hMidRight : (∫ t in (1 / 2)..(1 - D), g t) ≤ Real.log (N : ℝ) := by
      refine (intervalIntegral.integral_mono_on hc (hg.intervalIntegrable _ _) hInv' (fun t ht => ?_)).trans ?_
      · have h := geometricMagnitude_le_fractInverse N (t := t)
          ⟨by linarith only [ht.1], by linarith only [ht.2, hD0]⟩
        simpa only [min_eq_right (show 1 - t ≤ t by linarith only [ht.1])] using h
      · rw [intervalIntegral.integral_comp_sub_left _ 1,
          show (1 : ℝ) - (1 - D) = D by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          integral_inv_of_pos hD0 (by norm_num)]
        exact hLog
    have hPart : (∫ t in (0 : ℝ)..1, g t) =
        (∫ t in 0..D, g t) + (∫ t in D..(1 / 2), g t) +
          (∫ t in (1 / 2)..(1 - D), g t) + ∫ t in (1 - D)..1, g t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    change (∫ t in (0 : ℝ)..1, g t) ≤ _
    rw [hPart]
    linarith only [hLeft, hMidLeft, hMidRight, hRight]
  · have hSmall : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hg.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun t _ => geometricMagnitude_le_length N t)
    rw [intervalIntegral.integral_const] at h
    simp only [sub_zero, one_smul] at h
    exact h.trans (by linarith only [hSmall, Real.log_natCast_nonneg N])

private theorem norm_sum_shifted_modes (l : ℤ) (N : ℕ) (t : ℝ) :
    ‖∑ j ∈ range N, mode (l + j) t‖ = geometricMagnitude N t := by
  have hPhase (j : ℕ) : mode (l + j) t = mode l t * phase ((j : ℝ) * t) := by
    rw [mode, mode, phase_add]
    push_cast
    congr 1
    ring
  have hl : ‖mode l t‖ = 1 := by simp [mode, phase, Complex.norm_exp]
  simp only [hPhase, ← mul_sum, norm_mul, hl, one_mul, geometricMagnitude]

/-- Consecutive Fourier coefficients of an arbitrary measurable arc gate
have logarithmic signed mass. This also applies to translated negative indices. -/
theorem norm_sum_kernel_consecutive_le {S : Set ℝ} (hS : MeasurableSet S) (l : ℤ) (N : ℕ) :
    ‖∑ j ∈ range N, kernel S (l + j)‖ ≤ 2 + 2 * Real.log (N : ℝ) := by
  let F (t : ℝ) := ∑ j ∈ range N, S.indicator (mode (l + j)) t
  have hF : IntervalIntegrable F volume 0 1 := by
    convert IntervalIntegrable.sum (f := fun j => S.indicator (mode (l + j))) (range N)
      (fun j _ => kernel_integrable S hS (l + j)) using 1
    ext t
    simp only [F, Finset.sum_apply]
  have hEq : (∑ j ∈ range N, kernel S (l + j)) = ∫ t in (0 : ℝ)..1, F t := by
    unfold kernel
    exact (intervalIntegral.integral_finsetSum (s := range N) (fun j _ => kernel_integrable S hS (l + j))).symm
  rw [hEq]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one hF.norm
    ((continuous_geometricMagnitude N).intervalIntegrable 0 1) (fun t _ => ?_)).trans
    (integral_geometricMagnitude_le N)
  by_cases hs : t ∈ S
  · simpa only [F, Set.indicator_of_mem hs] using (norm_sum_shifted_modes l N t).le
  · simp only [F, Set.indicator_of_notMem hs, sum_const_zero, norm_zero]
    exact norm_nonneg _

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeTotalWindows

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22InteriorTotalGap (n : ℕ) : ℕ :=
  max ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (b22LogOffsetCutoff n 1))

def b22InteriorTotalGate (n m : ℕ) : Prop :=
  let E := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
  E < m ∧ m < 2 * n - E ∧ (m + b22InteriorTotalGap n < n ∨ n + b22InteriorTotalGap n < m)

private theorem b22_gap_lt_abs_iff (J m n : ℕ) :
    J < ((m : ℤ) - (n : ℤ)).natAbs ↔ m + J < n ∨ n + J < m := by
  omega

private theorem gcd_offset_twice_prime_le_two {p m : ℕ} (hp : p.Prime) (hUnit : ¬p ∣ m) :
    ((m : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs.gcd (2 * p) ≤ 2 := by
  let h := (m : ℤ) - ((2 * p : ℕ) : ℤ)
  let d := h.natAbs.gcd (2 * p)
  have hNP : p ∣ 2 * p := dvd_mul_left _ _
  have hNot : ¬p ∣ d := by
    intro hd
    have hAbs : p ∣ h.natAbs := hd.trans (Nat.gcd_dvd_left _ _)
    have hZ : (p : ℤ) ∣ h := Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hAbs)
    have hM := dvd_add hZ (Int.natCast_dvd_natCast.2 hNP)
    apply hUnit
    exact Int.natCast_dvd_natCast.1 (by simpa only [h, sub_add_cancel] using hM)
  have hC : p.Coprime d := (hp.coprime_iff_not_dvd).2 hNot
  have hD : d ∣ p * 2 := by
    rw [mul_comm]
    exact Nat.gcd_dvd_right _ _
  exact Nat.le_of_dvd (by decide) (hC.symm.dvd_of_dvd_mul_left hD)

/-- On unit totals of a twice-prime target, the original cut separates into
two physical lower bounds and an explicit two-interval condition on the total. -/
theorem b22PrimeTargetNonzeroCut_iff_totalGate {p x y : ℕ} (hp : p.Prime)
    (hMin : 2 ≤ ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊) (hUnit : ¬p ∣ x + y) :
    b22PrimeTargetNonzeroCut (2 * p) x y ↔
      (⌊((2 * p : ℕ) : ℝ) ^ (5 / 8 : ℝ)⌋₊ < x ∧
        ⌊((2 * p : ℕ) : ℝ) ^ (5 / 8 : ℝ)⌋₊ < y) ∧ b22InteriorTotalGate (2 * p) (x + y) := by
  have hN : x + y ≠ 2 * p := fun h => hUnit (h.symm ▸ dvd_mul_left p 2)
  have hG := (gcd_offset_twice_prime_le_two hp hUnit).trans hMin
  have hNoGcd : ¬b22LargeTargetOffsetGcd (2 * p)
      ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ (x + y) :=
    fun h => (not_lt_of_ge hG) h.2
  have hNear (J : ℕ) : ¬b22CloseNonzeroTotal (2 * p) J (x + y) ↔
      J < (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs := by
    simp [b22CloseNonzeroTotal, hN]
  have hLow : ¬b22LowPhysicalWindow (2 * p) x y ↔
      ⌊((2 * p : ℕ) : ℝ) ^ (5 / 8 : ℝ)⌋₊ < x ∧ ⌊((2 * p : ℕ) : ℝ) ^ (5 / 8 : ℝ)⌋₊ < y := by
    simp [b22LowPhysicalWindow]
  have hEnd : ¬b22EndpointPhysicalWindow (2 * p) x y ↔
      ⌊((2 * p : ℕ) : ℝ) ^ (4 / 5 : ℝ)⌋₊ < x + y ∧
        x + y < 2 * (2 * p) - ⌊((2 * p : ℕ) : ℝ) ^ (4 / 5 : ℝ)⌋₊ := by
    simp only [b22EndpointPhysicalWindow, b22EndpointTotal, not_or, not_le]
  let J := b22InteriorTotalGap (2 * p)
  have hGap := b22_gap_lt_abs_iff J (x + y) (2 * p)
  unfold b22PrimeTargetNonzeroCut b22LogInteriorCut b22TargetGcdInteriorPhysicalCut
    b22WiderInteriorPhysicalCut b22InteriorPhysicalCut b22ClosePhysicalOffsetWindow b22InteriorTotalGate
  constructor
  · rintro ⟨⟨⟨⟨⟨hC, hL, hE⟩, hW⟩, _⟩, hLog⟩, _⟩
    have hj : J < (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs := by
      unfold J b22InteriorTotalGap
      exact max_lt (hNear _ |>.mp hC) (max_lt (hNear _ |>.mp hW) (hNear _ |>.mp hLog))
    exact ⟨hLow.mp hL, (hEnd.mp hE).1, (hEnd.mp hE).2, hGap.mp hj⟩
  · rintro ⟨hl, he₁, he₂, hj⟩
    have hBoth := hGap.mpr hj
    unfold J b22InteriorTotalGap at hBoth
    obtain ⟨hc, hw, hlog⟩ := (by simpa only [max_lt_iff] using hBoth :
      ⌊((2 * p : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs ∧
      ⌊((2 * p : ℕ) : ℝ) ^ (5 / 8 : ℝ)⌋₊ < (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs ∧
      b22LogOffsetCutoff (2 * p) 1 < (((x + y : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)).natAbs)
    exact ⟨⟨⟨⟨⟨(hNear _).mpr hc, hLow.mpr hl, hEnd.mpr ⟨he₁, he₂⟩⟩,
      (hNear _).mpr hw⟩, hNoGcd⟩, (hNear _).mpr hlog⟩, hN⟩

private theorem norm_sum_kernel_nat_Ico_le {S : Set ℝ} (hS : MeasurableSet S)
    (shift : ℤ) {p lo hi : ℕ} (hHi : hi ≤ p) :
    ‖∑ j ∈ Ico lo hi, kernel S ((j : ℤ) + shift)‖ ≤ 2 + 2 * Real.log (p : ℝ) := by
  by_cases hN : lo < hi
  · let F (j : ℕ) := lo + j
    have hImage : Ico lo hi = (range (hi - lo)).image F := by
      ext j
      constructor
      · intro h
        obtain ⟨hL, hU⟩ := mem_Ico.mp h
        exact mem_image.mpr ⟨j - lo, mem_range.mpr (by omega), by dsimp [F]; omega⟩
      · intro h
        obtain ⟨k, hk, rfl⟩ := mem_image.mp h
        have := mem_range.mp hk
        exact mem_Ico.mpr ⟨by dsimp [F]; omega, by dsimp [F]; omega⟩
    have hInj : Set.InjOn F (range (hi - lo) : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_left_cancel h
    rw [hImage, sum_image hInj]
    have hShift (j : ℕ) : (F j : ℤ) + shift = ((lo : ℤ) + shift) + (j : ℤ) := by dsimp [F]; ring
    simp_rw [hShift]
    refine (norm_sum_kernel_consecutive_le hS ((lo : ℤ) + shift) (hi - lo)).trans ?_
    have hR : (0 : ℝ) < (hi - lo : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hN
    have hLe : ((hi - lo : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.sub_le hi lo).trans hHi
    linarith only [Real.log_le_log hR hLe]
  · have hI : Ico lo hi = ∅ := eq_empty_iff_forall_notMem.2 fun j hj =>
      hN ((mem_Ico.mp hj).1.trans_lt (mem_Ico.mp hj).2)
    rw [hI, sum_empty, norm_zero]
    linarith only [Real.log_natCast_nonneg p]

/-- The exact total mask is the union of its two physical intervals.
This representation also keeps an arbitrary residue weight. -/
theorem sum_b22PrimeSheetKernel_totalGate_mul_eq_intervals {p : ℕ} [Fact p.Prime]
    (n base : ℕ) (W : ZMod p → ℂ) :
    ∃ A C D B : ℕ, C ≤ p ∧ B ≤ p ∧
      (∀ j ∈ Ico A C, (j : ℤ) + ((base : ℤ) - n) ≠ 0) ∧
      (∀ j ∈ Ico D B, (j : ℤ) + ((base : ℤ) - n) ≠ 0) ∧
      (∑ z : ZMod p, b22PrimeSheetKernel n p ((base : ℤ) - n)
        (fun j => b22InteriorTotalGate n (base + j)) z * W z) =
        (∑ j ∈ Ico A C, kernel (wideArcs n)ᶜ ((j : ℤ) + ((base : ℤ) - n)) * W (j : ZMod p)) +
          ∑ j ∈ Ico D B, kernel (wideArcs n)ᶜ ((j : ℤ) + ((base : ℤ) - n)) * W (j : ZMod p) := by
  let A := max 1 (⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ + 1 - base)
  let B := min p (2 * n - ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ - base)
  let C := min B (n - b22InteriorTotalGap n - base)
  let D := max A (n + b22InteriorTotalGap n + 1 - base)
  let G (j : ℕ) := kernel (wideArcs n)ᶜ ((j : ℤ) + ((base : ℤ) - n))
  let H (z : ZMod p) := b22PrimeSheetKernel n p ((base : ℤ) - n)
    (fun j => b22InteriorTotalGate n (base + j)) z
  have hValue : (∑ z : ZMod p, H z * W z) = ∑ j ∈ range p, H (j : ZMod p) * W (j : ZMod p) := by
    refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr (ZMod.val_lt z))
      (fun z _ w _ he => by rw [← ZMod.natCast_zmod_val z, ← ZMod.natCast_zmod_val w, he]) ?_
      (fun z _ => by rw [ZMod.natCast_zmod_val])
    intro j hj
    exact ⟨(j : ZMod p), mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]⟩
  have hB : B ≤ p := min_le_left _ _
  have hC : C ≤ p := (min_le_left _ _).trans hB
  have hAt (j : ℕ) (hj : j ∈ range p) :
      H (j : ZMod p) =
        (if j ∈ Ico A C then G j else 0) + (if j ∈ Ico D B then G j else 0) := by
    have hjp := mem_range.mp hj
    have hv : (j : ZMod p).val = j := (ZMod.val_natCast p j).trans (Nat.mod_eq_of_lt hjp)
    have hz : (j : ZMod p) ≠ 0 ↔ 0 < j := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      constructor
      · intro h
        exact Nat.pos_of_ne_zero (fun he => h (he.symm ▸ dvd_zero p))
      · intro h hDvd
        exact (not_le_of_gt hjp) (Nat.le_of_dvd h hDvd)
    have hlo : j ∈ Ico A C ↔
        0 < j ∧ ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ < base + j ∧
          base + j < 2 * n - ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ ∧ base + j + b22InteriorTotalGap n < n := by
      simp only [mem_Ico, A, B, C, max_le_iff, lt_min_iff]
      omega
    have hhi : j ∈ Ico D B ↔
        0 < j ∧ ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ < base + j ∧
          base + j < 2 * n - ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ ∧ n + b22InteriorTotalGap n < base + j := by
      simp only [mem_Ico, A, B, D, max_le_iff, lt_min_iff]
      omega
    unfold H b22PrimeSheetKernel
    simp only [hv, hz]
    by_cases h1 : j ∈ Ico A C
    · have h2 : j ∉ Ico D B := fun h => by have := (hlo.mp h1).2.2.2; have := (hhi.mp h).2.2.2; omega
      obtain ⟨hj0, hE, hTop, hFar⟩ := hlo.mp h1
      have hs : (j : ℤ) + ((base : ℤ) - n) ≠ 0 := by omega
      simp [h1, h2, hj0, hE, hTop, hFar, hs, b22InteriorTotalGate, G]
    · by_cases h2 : j ∈ Ico D B
      · obtain ⟨hj0, hE, hTop, hFar⟩ := hhi.mp h2
        have hs : (j : ℤ) + ((base : ℤ) - n) ≠ 0 := by omega
        simp [h1, h2, hj0, hE, hTop, hFar, hs, b22InteriorTotalGate, G]
      · have hnok : ¬(0 < j ∧ b22InteriorTotalGate n (base + j)) := by
          rintro ⟨hj0, hE, hTop, hFar | hFar⟩
          · exact h1 (hlo.mpr ⟨hj0, hE, hTop, hFar⟩)
          · exact h2 (hhi.mpr ⟨hj0, hE, hTop, hFar⟩)
        rw [ite_eq_right (fun h => hnok ⟨h.1, h.2.1⟩)]
        simp [h1, h2]
  have hFilter (L U : ℕ) (hU : U ≤ p) :
      (∑ j ∈ range p, if j ∈ Ico L U then G j * W (j : ZMod p) else 0) =
        ∑ j ∈ Ico L U, G j * W (j : ZMod p) := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have hBelow (j : ℕ) (hj : j ∈ Ico A C) : (j : ℤ) + ((base : ℤ) - n) ≠ 0 := by
    have h := (mem_Ico.mp hj).2
    dsimp only [C] at h
    have := (lt_min_iff.mp h).2
    omega
  have hAbove (j : ℕ) (hj : j ∈ Ico D B) : (j : ℤ) + ((base : ℤ) - n) ≠ 0 := by
    have h := (mem_Ico.mp hj).1
    dsimp only [D] at h
    have := (max_le_iff.mp h).2
    omega
  have hPoint (j : ℕ) (hj : j ∈ range p) :
      H (j : ZMod p) * W (j : ZMod p) =
        (if j ∈ Ico A C then G j * W (j : ZMod p) else 0) +
          (if j ∈ Ico D B then G j * W (j : ZMod p) else 0) := by
    rw [hAt j hj, add_mul]
    simp only [ite_mul, zero_mul]
  refine ⟨A, C, D, B, hC, hB, hBelow, hAbove, ?_⟩
  change (∑ z : ZMod p, H z * W z) = _
  rw [hValue, sum_congr rfl hPoint, sum_add_distrib, hFilter A C hC, hFilter D B hB]

/-- Reading the principal kernel on a genuine total sheet costs only a
logarithm. Both intervals use the original wide-arc complement. -/
theorem norm_b22PrimeSheetKernel_totalGate_le {p : ℕ} [Fact p.Prime] (n base : ℕ) :
    ‖∑ z : ZMod p,
      b22PrimeSheetKernel n p ((base : ℤ) - n) (fun j => b22InteriorTotalGate n (base + j)) z‖ ≤
      4 + 4 * Real.log (p : ℝ) := by
  obtain ⟨A, C, D, B, hC, hB, _, _, hSum⟩ :=
    sum_b22PrimeSheetKernel_totalGate_mul_eq_intervals n base (fun _ : ZMod p => 1)
  simp only [mul_one] at hSum
  rw [hSum]
  exact (norm_add_le _ _).trans ((add_le_add
    (norm_sum_kernel_nat_Ico_le (wideArcs_measurable n).compl ((base : ℤ) - n) hC)
    (norm_sum_kernel_nat_Ico_le (wideArcs_measurable n).compl ((base : ℤ) - n) hB)).trans_eq (by ring))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeVaughanPhysical

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Both physical coordinates of an atomic pair can be grouped before
inserting any kernel depending only on the two positions. -/
theorem sum_b22AtomicPair_eq_physical (n : ℕ) (A B : Atom → ℂ) (K : ℕ → ℕ → ℂ) :
    (∑ a ∈ atoms n .second, ∑ b ∈ atoms n .second, K a.physical b.physical * A a * B b) =
      ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
        K x y * b22PhysicalQuotientCoefficient n 1 A x * b22PhysicalQuotientCoefficient n 1 B y := by
  let T := atoms n .second
  let I := Icc 1 n
  let f (ab : Atom × Atom) := (ab.1.physical, ab.2.physical)
  let g (ab : Atom × Atom) := K ab.1.physical ab.2.physical * A ab.1 * B ab.2
  have hMap (ab : Atom × Atom) (hab : ab ∈ T ×ˢ T) : f ab ∈ I ×ˢ I :=
    mem_product.mpr ⟨b22Atom_physical_mem_Icc (mem_product.mp hab).1,
      b22Atom_physical_mem_Icc (mem_product.mp hab).2⟩
  have hFiber (xy : ℕ × ℕ) :
      (T ×ˢ T).filter (fun ab => f ab = xy) =
        (T.filter (fun a => a.physical = xy.1)) ×ˢ (T.filter (fun b => b.physical = xy.2)) := by
    ext ab
    simp only [mem_filter, mem_product, f, Prod.ext_iff]
    tauto
  calc
    _ = ∑ ab ∈ T ×ˢ T, g ab := by simp only [sum_product, T, g]
    _ = ∑ xy ∈ I ×ˢ I, ∑ ab ∈ (T ×ˢ T).filter (fun ab => f ab = xy), g ab :=
      (sum_fiberwise_of_maps_to hMap g).symm
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [hFiber, sum_product]
      simp only [b22PhysicalQuotientCoefficient, one_mul]
      rw [Finset.mul_sum (s := T.filter (fun a => a.physical = x)), sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b hb => by
        simp only [g, (mem_filter.mp ha).2, (mem_filter.mp hb).2]

/-- The one-sided weight at a physical position after its own gates. -/
def b22VaughanPhysicalInput (n d : ℕ) (P : ℕ → Prop) (z : ℕ → ℂ) (x : ℕ) : ℂ :=
  if x ∈ Icc 1 n ∧ d ∣ x ∧ P x then
    b22PhysicalQuotientCoefficient n 1 (b22AtomPhaseWeight (b22GoodVaughanRest n) z) x
  else 0

def b22InteriorPhysicalLower (n x : ℕ) : Prop := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ < x

/-- The actual total mask and arc kernel, with zero residue suppressed. -/
def b22PrimeInteriorTotalWeight (p m : ℕ) : ℂ :=
  if ¬p ∣ m ∧ b22InteriorTotalGate (2 * p) m then
    kernel (wideArcs (2 * p))ᶜ ((m : ℤ) - ((2 * p : ℕ) : ℤ))
  else 0

def b22PrimeInteriorSheetKernel (p t : ℕ) : ZMod p → ℂ :=
  b22PrimeSheetKernel (2 * p) p (((t * p : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ))
    (fun z => b22InteriorTotalGate (2 * p) (t * p + z))

theorem b22PrimeInteriorSheetKernel_zero (p t : ℕ) : b22PrimeInteriorSheetKernel p t 0 = 0 := by
  simp [b22PrimeInteriorSheetKernel, b22PrimeSheetKernel]

theorem b22PrimeInteriorTotalWeight_eq_sheet {p : ℕ} [Fact p.Prime] (t : ℕ) (z : ZMod p) :
    b22PrimeInteriorTotalWeight p (t * p + z.val) = b22PrimeInteriorSheetKernel p t z := by
  have hCast : ((t * p + z.val : ℕ) : ZMod p) = z := by
    rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p), mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have hDvd : p ∣ t * p + z.val ↔ z = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, hCast]
  have hOffset : (((t * p + z.val : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)) =
      (z.val : ℤ) + (((t * p : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)) := by push_cast; ring
  by_cases hz : z = 0
  · simp [hz, b22PrimeInteriorTotalWeight, b22PrimeInteriorSheetKernel_zero]
  by_cases hGate : b22InteriorTotalGate (2 * p) (t * p + z.val)
  · have hOff : (z.val : ℤ) + (((t * p : ℕ) : ℤ) - ((2 * p : ℕ) : ℤ)) ≠ 0 := by
      rw [← hOffset]
      rcases hGate.2.2 with h | h <;> omega
    have hD : ¬p ∣ t * p + z.val := fun h => hz (hDvd.mp h)
    unfold b22PrimeInteriorTotalWeight b22PrimeInteriorSheetKernel b22PrimeSheetKernel
    rw [ite_eq_left (And.intro hD hGate), ite_eq_left (And.intro hz (And.intro hGate hOff)), hOffset]
  · simp [b22PrimeInteriorTotalWeight, b22PrimeInteriorSheetKernel, b22PrimeSheetKernel, hGate]

theorem b22VaughanPhysicalInput_zero_of_primeDvd {p d x : ℕ} (hp : p.Prime)
    (hShortMin : 2 ≤ edgeOne (2 * p)) (hShortMax : edgeTwo (2 * p) < p)
    (P : ℕ → Prop) (z : ℕ → ℂ) (hDiv : p ∣ x) :
    b22VaughanPhysicalInput (2 * p) d P z x = 0 := by
  unfold b22VaughanPhysicalInput
  split_ifs with h
  swap
  · rfl
  unfold b22PhysicalQuotientCoefficient
  refine sum_eq_zero fun a ha => ?_
  have hAtom := (mem_filter.mp ha).1
  have hEq : a.physical = x := by simpa only [one_mul] using (mem_filter.mp ha).2
  have hL : edgeOne (2 * p) < a.short :=
    (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hAtom).2).1).2.1
  exact ((b22Atom_physical_not_dvd_prime hp hAtom (hShortMin.trans_lt hL)
    ((b22Atom_short_le_edgeTwo hAtom).trans_lt hShortMax)) (hEq.symm ▸ hDiv)).elim

theorem b22LiftVaughanPhysicalInput_eq {n p i d : ℕ} (P : ℕ → Prop)
    (z : ℕ → ℂ) (v : ZMod p → ℂ) (x : ZMod p) :
    b22LiftPhysicalSheet (b22VaughanPhysicalInput n d P z) i x * v x =
      b22PrimeVaughanInput n p i d P z v x := by
  by_cases hx : x = 0
  · simp [hx, b22LiftPhysicalSheet, b22PrimeVaughanInput]
  unfold b22LiftPhysicalSheet b22PrimeVaughanInput
  dsimp only
  rw [ite_eq_right hx]
  unfold b22VaughanPhysicalInput
  by_cases h : i * p + x.val ∈ Icc 1 n ∧ d ∣ i * p + x.val ∧ P (i * p + x.val)
  · rw [ite_eq_left h, ite_eq_left (And.intro hx h)]
    exact mul_comm _ _
  · have h' : ¬(x ≠ 0 ∧ i * p + x.val ∈ Icc 1 n ∧ d ∣ i * p + x.val ∧ P (i * p + x.val)) :=
      fun ht => h ht.2
    rw [ite_eq_right h, ite_eq_right h', zero_mul]

theorem b22PrimeVaughanInput_zero (n p i d : ℕ) (P : ℕ → Prop)
    (z : ℕ → ℂ) (v : ZMod p → ℂ) : b22PrimeVaughanInput n p i d P z v 0 = 0 := by
  simp [b22PrimeVaughanInput]

/-- The original divisibility block equals a convolution of the exact two
physical inputs and the total weight. -/
theorem b22PrimeIndependentDivisibilityBlock_eq_convolution {p : ℕ} [Fact p.Prime]
    (hMin : 2 ≤ ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊)
    (hMax : ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ < p) (d : ℕ) (z w : ℕ → ℂ) :
    b22IndependentDivisibilityBlock (2 * p) d (b22PrimeTargetNonzeroCut (2 * p))
        (b22GoodVaughanRest (2 * p)) (b22GoodVaughanRest (2 * p)) z w =
      ∑ x ∈ Icc 1 (2 * p), ∑ y ∈ Icc 1 (2 * p),
        b22PrimeInteriorTotalWeight p (x + y) *
          b22VaughanPhysicalInput (2 * p) d (b22InteriorPhysicalLower (2 * p)) z x *
          b22VaughanPhysicalInput (2 * p) d (b22InteriorPhysicalLower (2 * p)) w y := by
  let n := 2 * p
  let A := b22AtomPhaseWeight (b22GoodVaughanRest n) z
  let B := b22AtomPhaseWeight (b22GoodVaughanRest n) w
  let K (x y : ℕ) := if (d ∣ x ∧ d ∣ y) ∧ b22PrimeTargetNonzeroCut n x y then
    kernel (wideArcs n)ᶜ ((x : ℤ) + y - n) else 0
  calc
    _ = ∑ a ∈ atoms n .second, ∑ b ∈ atoms n .second, K a.physical b.physical * A a * B b := by
      unfold b22IndependentDivisibilityBlock
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h : (d ∣ a.physical ∧ d ∣ b.physical) ∧ b22PrimeTargetNonzeroCut n a.physical b.physical
      · unfold K A B b22AtomPhaseWeight
        rw [ite_eq_left h, ite_eq_left h]
        ring
      · unfold K
        rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_mul]
    _ = ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
        K x y * b22PhysicalQuotientCoefficient n 1 A x * b22PhysicalQuotientCoefficient n 1 B y :=
      sum_b22AtomicPair_eq_physical n A B K
    _ = _ := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hCut : b22PrimeTargetNonzeroCut n x y ↔
          ¬p ∣ x + y ∧ b22InteriorPhysicalLower n x ∧ b22InteriorPhysicalLower n y ∧
            b22InteriorTotalGate n (x + y) := by
        constructor
        · intro hh
          have hU : ¬p ∣ x + y := fun hd =>
            b22PrimeTargetNonzeroCut_cast_ne_zero hMax hh ((ZMod.natCast_eq_zero_iff _ _).2 hd)
          have h := (b22PrimeTargetNonzeroCut_iff_totalGate (Fact.out : p.Prime) hMin hU).1 hh
          exact ⟨hU, h.1.1, h.1.2, h.2⟩
        · rintro ⟨hU, hL, hR, h⟩
          exact (b22PrimeTargetNonzeroCut_iff_totalGate (Fact.out : p.Prime) hMin hU).2 ⟨⟨hL, hR⟩, h⟩
      by_cases hDx : d ∣ x <;> by_cases hDy : d ∣ y <;>
        by_cases hL : b22InteriorPhysicalLower n x <;> by_cases hR : b22InteriorPhysicalLower n y <;>
        by_cases hU : p ∣ x + y <;> by_cases hG : b22InteriorTotalGate n (x + y) <;>
        simp [K, n, hCut, hDx, hDy, hL, hR, hU, hG, hx, hy, A, B,
          b22PrimeInteriorTotalWeight, b22VaughanPhysicalInput, Nat.cast_add] at *

/-- The exact twice-prime block consists of the eight original carry sheets. -/
theorem b22PrimeIndependentDivisibilityBlock_eq_sheets {p : ℕ} [Fact p.Prime]
    (hShortMin : 2 ≤ edgeOne (2 * p)) (hShortMax : edgeTwo (2 * p) < p)
    (hMin : 2 ≤ ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊)
    (hMax : ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ < p) (d : ℕ) (z w : ℕ → ℂ) :
    b22IndependentDivisibilityBlock (2 * p) d (b22PrimeTargetNonzeroCut (2 * p))
        (b22GoodVaughanRest (2 * p)) (b22GoodVaughanRest (2 * p)) z w =
      ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2, ∑ u : ZMod p, ∑ v : ZMod p,
        if b22PrimeCarry u v = c then
          b22PrimeInteriorSheetKernel p (i + j + c) (u + v) *
            b22PrimeVaughanInput (2 * p) p i d (b22InteriorPhysicalLower (2 * p)) z (fun _ => 1) u *
            b22PrimeVaughanInput (2 * p) p j d (b22InteriorPhysicalLower (2 * p)) w (fun _ => 1) v
        else 0 := by
  let L := b22InteriorPhysicalLower (2 * p)
  let A := b22VaughanPhysicalInput (2 * p) d L z
  let B := b22VaughanPhysicalInput (2 * p) d L w
  have hA (x : ℕ) : p ∣ x → A x = 0 :=
    b22VaughanPhysicalInput_zero_of_primeDvd (d := d) (Fact.out : p.Prime) hShortMin hShortMax L z
  have hB (x : ℕ) : p ∣ x → B x = 0 :=
    b22VaughanPhysicalInput_zero_of_primeDvd (d := d) (Fact.out : p.Prime) hShortMin hShortMax L w
  rw [b22PrimeIndependentDivisibilityBlock_eq_convolution hMin hMax]
  change (∑ x ∈ Icc 1 (2 * p), ∑ y ∈ Icc 1 (2 * p), b22PrimeInteriorTotalWeight p (x + y) * A x * B y) = _
  rw [sum_twice_target_pair_sheets_carries A B (b22PrimeInteriorTotalWeight p)
    (fun x _ h => hA x h) (fun x _ h => hB x h)]
  have hLift (z' : ℕ → ℂ) (i : ℕ) (u : ZMod p) :
      b22LiftPhysicalSheet (b22VaughanPhysicalInput (2 * p) d L z') i u =
        b22PrimeVaughanInput (2 * p) p i d L z' (fun _ => 1) u := by
    simpa only [mul_one] using b22LiftVaughanPhysicalInput_eq L z' (fun _ => 1) (i := i) (d := d) u
  simp only [b22PrimeInteriorTotalWeight_eq_sheet, A, B, hLift, L]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeFixedCarryWindow

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A physical integer in one sheet has its residue given by subtraction
of that sheet's base. -/
theorem b22PhysicalSheet_val {p : ℕ} [NeZero p] {i x : ℕ}
    (hL : i * p ≤ x) (hU : x < (i + 1) * p) : (x : ZMod p).val = x - i * p := by
  have hEq : x = i * p + (x - i * p) := by omega
  have hMod : x - i * p < p := by rw [Nat.add_mul, one_mul] at hU; omega
  calc
    _ = ((i * p + (x - i * p) : ℕ) : ZMod p).val :=
      congrArg (fun m : ℕ => (m : ZMod p).val) hEq
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p), mul_zero,
        zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt hMod]

theorem b22PrimeCarry_eq_iff {p : ℕ} [NeZero p] (c : ℕ) (u v : ZMod p) :
    b22PrimeCarry u v = c ↔ c * p ≤ u.val + v.val ∧ u.val + v.val < (c + 1) * p := by
  have hp : 0 < p := NeZero.pos p
  change (u.val + v.val) / p = c ↔ _
  rw [← Nat.le_div_iff_mul_le hp, ← Nat.div_lt_iff_lt_mul hp]
  omega

/-- After fixing a right residue, the true left sheet and carry condition
cut out a single physical interval. Its endpoints also include the lower
interior cutoff. -/
def b22PrimeFixedCarryWindow (p i c : ℕ) (v : ZMod p) : ℕ × ℕ :=
  (max ⌊((2 * p : ℕ) : ℝ) ^ (5 / 8 : ℝ)⌋₊ (max (i * p) (i * p + (c * p - v.val) - 1)),
    min (2 * p) (min (i * p + p - 1) (i * p + c * p + p - v.val - 1)))

theorem mem_b22PrimeFixedCarryWindow_iff {p : ℕ} [NeZero p] (i c : ℕ) (v : ZMod p) (x : ℕ) :
    x ∈ Ioc (b22PrimeFixedCarryWindow p i c v).1 (b22PrimeFixedCarryWindow p i c v).2 ↔
      x ∈ Icc 1 (2 * p) ∧ b22InteriorPhysicalLower (2 * p) x ∧ i * p < x ∧ x < (i + 1) * p ∧
        b22PrimeCarry (x : ZMod p) v = c := by
  have hv : v.val < p := ZMod.val_lt v
  rw [b22PrimeCarry_eq_iff]
  simp only [b22PrimeFixedCarryWindow, mem_Ioc, mem_Icc, max_lt_iff, le_min_iff, b22InteriorPhysicalLower]
  constructor
  · intro h
    have hL : i * p < x := h.1.2.1
    have hU : x < (i + 1) * p := by rw [Nat.add_mul, one_mul]; omega
    have hVal := b22PhysicalSheet_val hL.le hU
    rw [hVal, Nat.add_mul, one_mul, Nat.add_mul, one_mul]
    omega
  · intro h
    have hVal := b22PhysicalSheet_val h.2.2.1.le h.2.2.2.1
    rw [hVal, Nat.add_mul, one_mul, Nat.add_mul, one_mul] at h
    omega

theorem b22PrimeFixedCarryWindow_upper_le (p i c : ℕ) (v : ZMod p) :
    (b22PrimeFixedCarryWindow p i c v).2 ≤ 2 * p := min_le_left _ _

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeVaughanSheetMass

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem b22PrimeSheet_cast {p : ℕ} [NeZero p] (i : ℕ) (u : ZMod p) :
    ((i * p + u.val : ℕ) : ZMod p) = u := by
  rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff p p).2 (dvd_refl p),
    mul_zero, zero_add, ZMod.natCast_zmod_val]

theorem b22PrimeSheet_mem_iff {p : ℕ} [NeZero p] (i x : ℕ) :
    ((x : ZMod p) ≠ 0 ∧ x = i * p + (x : ZMod p).val) ↔
      i * p < x ∧ x < (i + 1) * p := by
  constructor
  · rintro ⟨hNot, hEq⟩
    have hL : 0 < (x : ZMod p).val := ZMod.val_pos.mpr hNot
    have hU : (x : ZMod p).val < p := ZMod.val_lt _
    rw [Nat.add_mul, one_mul]
    omega
  · rintro ⟨hL, hU⟩
    have hVal := b22PhysicalSheet_val hL.le hU
    refine ⟨ZMod.val_pos.mp (by rw [hVal]; omega), by rw [hVal]; omega⟩

/-- The signed mass of a physical input on a residue sheet is the sum of
the actual atomic weights on that integer interval. -/
theorem sum_b22PrimeVaughanInput_eq_atoms {p : ℕ} [Fact p.Prime] (i d : ℕ)
    (P : ℕ → Prop) (z : ℕ → ℂ) (v : ZMod p → ℂ) :
    (∑ u : ZMod p, b22PrimeVaughanInput (2 * p) p i d P z v u) =
      ∑ a ∈ atoms (2 * p) .second,
        if (i * p < a.physical ∧ a.physical < (i + 1) * p) ∧ d ∣ a.physical ∧ P a.physical then
          (a.weight (b22GoodVaughanRest (2 * p) a.short) : ℂ) * z a.short * v (a.physical : ZMod p)
        else 0 := by
  let T := atoms (2 * p) .second
  let W (a : Atom) := (a.weight (b22GoodVaughanRest (2 * p) a.short) : ℂ) * z a.short
  let G (u : ZMod p) (a : Atom) := u ≠ 0 ∧ a.physical = i * p + u.val ∧ d ∣ a.physical ∧ P a.physical
  have hPoint (u : ZMod p) : b22PrimeVaughanInput (2 * p) p i d P z v u =
      ∑ a ∈ T, if G u a then W a * v u else 0 := by
    let m := i * p + u.val
    by_cases h : u ≠ 0 ∧ m ∈ Icc 1 (2 * p) ∧ d ∣ m ∧ P m
    · have hLeft := h.1
      have hd := h.2.2.1
      have hP := h.2.2.2
      unfold b22PrimeVaughanInput
      dsimp only
      rw [ite_eq_left h, b22PhysicalQuotientCoefficient]
      simp only [one_mul]
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases he : a.physical = m
      · have hG : G u a := ⟨hLeft, he, he.symm ▸ hd, he.symm ▸ hP⟩
        rw [ite_eq_left he, ite_eq_left hG]
        change v u * W a = W a * v u
        exact mul_comm _ _
      · rw [ite_eq_right he, ite_eq_right (fun hg : G u a => he hg.2.1)]
    · unfold b22PrimeVaughanInput
      dsimp only
      rw [ite_eq_right h]
      symm
      refine sum_eq_zero fun a ha => ?_
      apply ite_eq_right
      intro hg
      have he : a.physical = m := hg.2.1
      exact h ⟨hg.1, he ▸ b22Atom_physical_mem_Icc ha, he ▸ hg.2.2.1, he ▸ hg.2.2.2⟩
  simp_rw [hPoint]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (a.physical : ZMod p) (mem_univ _)]
  · unfold G
    simp only [← and_assoc, b22PrimeSheet_mem_iff, W]
  · intro u _ hNe
    exact ite_eq_right (fun hg : G u a =>
      hNe ((b22PrimeSheet_cast i u).symm.trans (congrArg (fun m : ℕ => (m : ZMod p)) hg.2.1.symm)))

end

end B22PrimeDenseNonzeroProof

end
