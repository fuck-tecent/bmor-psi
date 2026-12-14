import Conjectures.EmberEdisonNumberTheory.OaiVojtaLinearFormsProbeDimensions.Unbounded_LinearForms_ProbePlan_Format
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Real NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [DecidableEq β]
    {K : Type} [Field K] [NumberField K]

 
structure HasSavings (T J : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  upper : ∀ b (v : Place K) i m,
    v.abv (F.S T J z b i m).val ≤ exp (arch v (3 * (T * H)))
  saving : ∃ f : Place K → ℝ, Light f ∧ mean f ≤ -(1 / (E : ℝ)) * (T * H) ∧
    ∀ v, ∃ b, ∀ i m, v.abv (F.S T J z b i m).val ≤ exp (f v)

variable {F} {T J : ℕ} {H : ℝ} {z : σ → 𝓞 K} {L : Type} [Field L] [NumberField L]

lemma HasSavings.map (h : F.HasSavings T J H z) (g : K →+* L) :
    F.HasSavings T J H (RingOfIntegers.mapRingHom g ∘ z) := by
  have he (b) (v : Place L) (i m) :
      v.abv (F.S T J (RingOfIntegers.mapRingHom g ∘ z) b i m).val =
        (v.comap g).abv (F.S T J z b i m).val := by
    rw [← S_map, v.abv_comap]
    rfl
  constructor
  · intro b v i m
    rw [he]
    have ha (x : ℝ) : arch (v.comap g) x = arch v x := by
      classical
      unfold arch
      exact if_congr (v.isInf_comap g) rfl rfl
    rw [← ha]
    exact h.upper b (v.comap g) i m
  · obtain ⟨f, fl, fm, fs⟩ := h.saving
    refine ⟨fun v => f (v.comap g), Place.hasFiniteSupport_comap g fl,
      (Place.weighted_comap g fl).trans_le fm, fun v => ?_⟩
    simpa only [he] using fs (v.comap g)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
