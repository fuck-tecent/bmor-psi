import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Jet Agreement

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def HasAgreement {σ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime]
    (C d K : ℝ) (m₀ : MvPolynomial σ ℤ) (z₀ : σ → ℤ) (Z : Finset (σ → ℤ))
    (F U : WP σ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  let base : WP σ s (ZMod p) := aeval (fun i ↦ X (i, 0)) m₀
  Deg (wt p) ((d - 1 / C) * K * P) F ∧
    Deg (energy p) (C * P) F ∧
    Deg (wt p) (C * K * P) U ∧
    Deg (energy p) (C * P) U ∧
    waeval (fun i ↦ (z₀ i : W p s (ZMod p))) F ≠ 0 ∧
    (∀ z ∈ Z, Jet (fun i ↦ (z i : W p s (ZMod p))) ((P : ℝ) / 2) F (base ^ P * U))

structure JetAgreement where
  C : ℝ
  d : ℝ
  K : ℝ
  H : ℝ
  hC : 10 ^ 10 ≤ C
  hd : 1 / C ≤ d
  hd' : d ≤ C
  hK : exp^[20] C ≤ K
  hH : exp^[30] K ≤ H
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ C
  σ : Type
  [fin : Fintype σ]
  [ne : Nonempty σ]
  card : (Fintype.card σ : ℝ) ≤ exp^[2] K
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ 2 * exp (H / K)
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (C * H)
  lift : ∀ (ℓ : ℕ), ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧
      (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (exp^[2] K * (log ℓ + H / exp^[30] K))
  m₀ : MvPolynomial σ ℤ
  degree : (m₀.totalDegree : ℝ) ≤ C * K
  norm : ‖m₀‖ ≤ exp (exp^[2] K)
  nonvanishing : eval z₀ m₀ ≠ 0
  value : log |(eval z₀ m₀ : ℝ)| = d * H
  agree : ∀ (Z : Finset (σ → ℤ)), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (F U : WP σ s (ZMod p)),
      HasAgreement C d K m₀ z₀ Z F U

instance projectJetAgreementJetAgreement_fin : (fun {α : Sort _} (_ : α) => α) @JetAgreement.fin := @JetAgreement.fin
instance projectJetAgreementJetAgreement_ne : (fun {α : Sort _} (_ : α) => α) @JetAgreement.ne := @JetAgreement.ne
instance projectJetAgreementJetAgreement_nz : (fun {α : Sort _} (_ : α) => α) @JetAgreement.nz := @JetAgreement.nz

def NoJetAgreement : Prop := JetAgreement → False

end OAI.NumberTheory.EffectiveVojta.Obstruction
