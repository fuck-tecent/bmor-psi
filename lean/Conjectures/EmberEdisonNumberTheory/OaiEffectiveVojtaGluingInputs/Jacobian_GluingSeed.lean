import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

 

def SeedPolynomial {σ τ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime] (A : ℝ)
    (project : τ → σ) (h : σ → ℝ) (b d : σ) (Z : Finset (σ → ℤ))
    (f : WP τ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  f ≠ 0 ∧ Deg (wt p) (A * P) f ∧
    ∀ α : τ × Fin s →₀ ℕ, Finsupp.weight (wt p) α ≤ (P : ℝ) / 4 →
      ∃ L R : WP σ s (ZMod p),
        Deg (wt p) (A * P) L ∧ Deg (wt p) (A * P) R ∧
        Deg (scaledWt p h) ((h d - 1 / A) * P) L ∧
        ∀ z ∈ Z,
          let a := fun i => (z i : W p s (ZMod p))
          Jet a ((P : ℝ) / 2)
            (X (b, 0) ^ P * rename (Prod.map project id) (invDeriv p α f)) L ∧
          Jet a ((P : ℝ) / 2) L (X (d, 0) ^ P * R)

 

structure SeedData (A D κ H c : ℝ) where
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ A
  σ : Type
  τ : Type
  [finσ : Fintype σ]
  [finτ : Fintype τ]
  cardσ : Fintype.card σ ≤ A
  cardτ : Fintype.card τ ≤ A
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ exp (A * H)
  b : σ
  hb : z₀ b ≠ 0
  d : σ
  hd : z₀ d ≠ 0
  project : τ → σ
  avoid : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → g.totalDegree ≤ D →
    (∀ i, |(↑(g.coeff i) : ℝ)| ≤ exp (H / c)) → eval (z₀ ∘ project) g ≠ 0
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (A * H)
  lift : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧ (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (A * (log ℓ + κ * H))
  jets : ∀ Z : Finset (σ → ℤ), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (f : WP τ s (ZMod p)),
      SeedPolynomial A project (fun i => log (z₀ i) / H) b d Z f


instance seedNeZero {A D κ H c : ℝ} (S : SeedData A D κ H c) : NeZero S.s := S.nz
instance seedFintypeSigma {A D κ H c : ℝ} (S : SeedData A D κ H c) : Fintype S.σ := S.finσ
instance seedFintypeTau {A D κ H c : ℝ} (S : SeedData A D κ H c) : Fintype S.τ := S.finτ


def Seed (A D κ H c : ℝ) : Prop := Nonempty (SeedData A D κ H c)

 

def NoSeed : Prop :=
  ∀ A c κ H : ℝ, 10 ^ 10 ≤ A → 1 ≤ c → 0 ≤ κ →
    κ ≤ 1 / exp^[60] (A + c) → exp^[60] (A + c) ≤ H →
    ¬ Seed A (exp^[3] A) κ H c

end OAI.NumberTheory.EffectiveVojta.Jacobian
