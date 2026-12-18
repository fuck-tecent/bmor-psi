import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Frozen05 -/
/- Based on OurGoldbachProofs/fq-char3-exp-two-point-chowla
MIT License

Copyright (c) 2026 OurGoldbachProofs

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
/- Frozen statements from goldbach.tech, Task05. Based on HarvestStatements.lean,
   Copyright (c) 2026 OurGoldbachProofs, MIT. See LICENSE.upstream. -/
namespace Chowla05

def Task05 : Prop :=
((∀ (n d e x y z : ℚ),
    0 ≤ e → e ≤ d →
    (((2 * n / 3 > 6 * (2 * (d + e))) ↔ 18 * (d + e) < n) ∧
     ((2 * (n - d - e) / 3 > 6 * (2 * (d + e)) + 4 * e) ↔ 19 * (d + e) + 6 * e < n) ∧
     (let m : ℚ := (n - x - y) / 3
      let t : ℚ := m + 2 * x + 2 * z
      let Δ₁ : ℚ := t - 2 * m
      (2 * Δ₁ < min (t - 4 * x) (x + y)) ↔
        (7 * x + y + 2 * z < n ∧ 11 * x - y + 12 * z < 2 * n)))) ∧
 (let n₀ : ℚ := 200
  let x₀ : ℚ := 18
  let y₀ : ℚ := 14
  let z₀ : ℚ := 17
  7 * x₀ + y₀ + 2 * z₀ < n₀ ∧
  11 * x₀ - y₀ + 12 * z₀ < 2 * n₀ ∧
  ¬ (max (6 * x₀ + y₀ + 4 * z₀) ((11 / 2) * x₀ + y₀ + 6 * z₀) < n₀) ∧
  ¬ (7 * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀) ∧
  ¬ (x₀ ≤ n₀ / 40 ∧ (11 / 2) * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀))) ∧
((∀ (R : Type) [CommRing R] (B₁ B₂ B₃ B₄ : R),
    1 - B₁ * B₂ * B₃ * B₄ =
      (1 - B₁) + B₁ * (1 - B₂) + B₁ * B₂ * (1 - B₃) + B₁ * B₂ * B₃ * (1 - B₄)) ∧
 (∀ (E : Finset ℕ) (φ : ℕ → ℝ),
    E.Nonempty →
    (∀ r ∈ E, 0 < φ r) →
    let G : ℝ := E.sum (fun r => (φ r)⁻¹)
    0 < G ∧ E.sum (fun r => φ r * ((φ r)⁻¹ / G) ^ 2) = G⁻¹)) ∧
((∀ (η : ℝ), 0 < η → η < 1 →
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (n d e : ℕ), 1 ≤ n →
        18 * ((d : ℝ) + (e : ℝ)) ≤ (1 - η) * (n : ℝ) →
        ∀ (Mn Md Me : Finset (Polynomial (ZMod 3))),
          (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
          (∀ D : Polynomial (ZMod 3), D ∈ Md ↔ Polynomial.Monic D ∧ D.natDegree = d) →
          (∀ M : Polynomial (ZMod 3), M ∈ Me ↔ Polynomial.Monic M ∧ M.natDegree = e) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (lam : ZMod 3) (h : Polynomial (ZMod 3)),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : Polynomial (ZMod 3) → ℂ),
          (∀ f : Polynomial (ZMod 3),
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (((Md.filter (fun D => Polynomial.modByMonic f D = 0)).sum
                  (fun D => mu (Polynomial.divByMonic f D)) : ℤ) : ℂ) *
                (((Me.filter (fun M => Polynomial.modByMonic (Polynomial.C lam * f + h) M = 0)).sum
                  (fun M => mu (Polynomial.divByMonic (Polynomial.C lam * f + h) M)) : ℤ) : ℂ))‖ ≤
            C * (3 : ℝ) ^ (-(c * (n : ℝ)))) ∧
 (∀ (σ δ : ℝ), 0 < σ → σ < 1 / 6 → 0 < δ → δ < 1 / 2 →
    ∃ (C_sieve : ℝ), 0 < C_sieve ∧
      ∀ (n d e : ℕ), 2 ≤ n →
        max (d : ℝ) (e : ℝ) ≤ (1 / 6 - σ) * (n : ℝ) →
        ∀ (Mn Md Me : Finset (Polynomial (ZMod 3))),
          (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
          (∀ D : Polynomial (ZMod 3), D ∈ Md ↔ Polynomial.Monic D ∧ D.natDegree = d) →
          (∀ M : Polynomial (ZMod 3), M ∈ Me ↔ Polynomial.Monic M ∧ M.natDegree = e) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (lam : ZMod 3) (h : Polynomial (ZMod 3)),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : Polynomial (ZMod 3) → ℂ),
          (∀ f : Polynomial (ZMod 3),
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (((Md.filter (fun D => Polynomial.modByMonic f D = 0)).sum
                  (fun D => mu (Polynomial.divByMonic f D)) : ℤ) : ℂ) *
                (((Me.filter (fun M => Polynomial.modByMonic (Polynomial.C lam * f + h) M = 0)).sum
                  (fun M => mu (Polynomial.divByMonic (Polynomial.C lam * f + h) M)) : ℤ) : ℂ))‖ ≤
            C_sieve * (Real.log (n : ℝ) / (n : ℝ)) ^ 4))

def Windows : Prop :=
((∀ (n d e x y z : ℚ),
    0 ≤ e → e ≤ d →
    (((2 * n / 3 > 6 * (2 * (d + e))) ↔ 18 * (d + e) < n) ∧
     ((2 * (n - d - e) / 3 > 6 * (2 * (d + e)) + 4 * e) ↔ 19 * (d + e) + 6 * e < n) ∧
     (let m : ℚ := (n - x - y) / 3
      let t : ℚ := m + 2 * x + 2 * z
      let Δ₁ : ℚ := t - 2 * m
      (2 * Δ₁ < min (t - 4 * x) (x + y)) ↔
        (7 * x + y + 2 * z < n ∧ 11 * x - y + 12 * z < 2 * n)))) ∧
 (let n₀ : ℚ := 200
  let x₀ : ℚ := 18
  let y₀ : ℚ := 14
  let z₀ : ℚ := 17
  7 * x₀ + y₀ + 2 * z₀ < n₀ ∧
  11 * x₀ - y₀ + 12 * z₀ < 2 * n₀ ∧
  ¬ (max (6 * x₀ + y₀ + 4 * z₀) ((11 / 2) * x₀ + y₀ + 6 * z₀) < n₀) ∧
  ¬ (7 * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀) ∧
  ¬ (x₀ ≤ n₀ / 40 ∧ (11 / 2) * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀)))

def Algebra : Prop :=
((∀ (R : Type) [CommRing R] (B₁ B₂ B₃ B₄ : R),
    1 - B₁ * B₂ * B₃ * B₄ =
      (1 - B₁) + B₁ * (1 - B₂) + B₁ * B₂ * (1 - B₃) + B₁ * B₂ * B₃ * (1 - B₄)) ∧
 (∀ (E : Finset ℕ) (φ : ℕ → ℝ),
    E.Nonempty →
    (∀ r ∈ E, 0 < φ r) →
    let G : ℝ := E.sum (fun r => (φ r)⁻¹)
    0 < G ∧ E.sum (fun r => φ r * ((φ r)⁻¹ / G) ^ 2) = G⁻¹))

def Macro : Prop :=
(∀ (η : ℝ), 0 < η → η < 1 →
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (n d e : ℕ), 1 ≤ n →
        18 * ((d : ℝ) + (e : ℝ)) ≤ (1 - η) * (n : ℝ) →
        ∀ (Mn Md Me : Finset (Polynomial (ZMod 3))),
          (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
          (∀ D : Polynomial (ZMod 3), D ∈ Md ↔ Polynomial.Monic D ∧ D.natDegree = d) →
          (∀ M : Polynomial (ZMod 3), M ∈ Me ↔ Polynomial.Monic M ∧ M.natDegree = e) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (lam : ZMod 3) (h : Polynomial (ZMod 3)),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : Polynomial (ZMod 3) → ℂ),
          (∀ f : Polynomial (ZMod 3),
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (((Md.filter (fun D => Polynomial.modByMonic f D = 0)).sum
                  (fun D => mu (Polynomial.divByMonic f D)) : ℤ) : ℂ) *
                (((Me.filter (fun M => Polynomial.modByMonic (Polynomial.C lam * f + h) M = 0)).sum
                  (fun M => mu (Polynomial.divByMonic (Polynomial.C lam * f + h) M)) : ℤ) : ℂ))‖ ≤
            C * (3 : ℝ) ^ (-(c * (n : ℝ))))

def Sieve : Prop :=
(∀ (σ δ : ℝ), 0 < σ → σ < 1 / 6 → 0 < δ → δ < 1 / 2 →
    ∃ (C_sieve : ℝ), 0 < C_sieve ∧
      ∀ (n d e : ℕ), 2 ≤ n →
        max (d : ℝ) (e : ℝ) ≤ (1 / 6 - σ) * (n : ℝ) →
        ∀ (Mn Md Me : Finset (Polynomial (ZMod 3))),
          (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
          (∀ D : Polynomial (ZMod 3), D ∈ Md ↔ Polynomial.Monic D ∧ D.natDegree = d) →
          (∀ M : Polynomial (ZMod 3), M ∈ Me ↔ Polynomial.Monic M ∧ M.natDegree = e) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (lam : ZMod 3) (h : Polynomial (ZMod 3)),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : Polynomial (ZMod 3) → ℂ),
          (∀ f : Polynomial (ZMod 3),
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (((Md.filter (fun D => Polynomial.modByMonic f D = 0)).sum
                  (fun D => mu (Polynomial.divByMonic f D)) : ℤ) : ℂ) *
                (((Me.filter (fun M => Polynomial.modByMonic (Polynomial.C lam * f + h) M = 0)).sum
                  (fun M => mu (Polynomial.divByMonic (Polynomial.C lam * f + h) M)) : ℤ) : ℂ))‖ ≤
            C_sieve * (Real.log (n : ℝ) / (n : ℝ)) ^ 4)

theorem task05_iff : Task05 ↔ Windows ∧ Algebra ∧ Macro ∧ Sieve := Iff.rfl

end Chowla05

/- Algebra05 -/
namespace Chowla05

theorem telescope (R : Type) [CommRing R] (a b c d : R) :
    1 - a*b*c*d = (1-a) + a*(1-b) + a*b*(1-c) + a*b*c*(1-d) := by
  ring

theorem selberg (E : Finset ℕ) (φ : ℕ → ℝ) (hne : E.Nonempty) (hp : ∀ r ∈ E, 0 < φ r) :
    let G : ℝ := E.sum (fun r => (φ r)⁻¹)
    0 < G ∧ E.sum (fun r => φ r * ((φ r)⁻¹ / G) ^ 2) = G⁻¹ := by
  intro G
  have hg : 0 < G := Finset.sum_pos (fun i hi => inv_pos.mpr (hp i hi)) hne
  refine ⟨hg, ?_⟩
  calc
    _ = ∑ i ∈ E, (φ i)⁻¹ / G ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := hp i hi
      field_simp
    _ = G / G ^ 2 := by simp only [div_eq_mul_inv, ← Finset.sum_mul]; rfl
    _ = _ := by field_simp

theorem algebra : Algebra := ⟨telescope, selberg⟩

end Chowla05

/- Windows05 -/
namespace Chowla05

theorem windows : Windows := by
  constructor
  · intro n d e x y z _ _
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · dsimp only
      rw [lt_min_iff]
      exact and_congr (by constructor <;> intro h <;> linarith)
        (by constructor <;> intro h <;> linarith)
  · norm_num [max_lt_iff]

end Chowla05
