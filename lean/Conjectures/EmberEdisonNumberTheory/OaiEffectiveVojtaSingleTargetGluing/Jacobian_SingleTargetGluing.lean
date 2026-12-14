import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing.Jacobian_TargetDigitsSupplement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_GluingSeed
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Obstruction_JetAgreement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing.Jacobian_DerivativeDiscrepancy
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing.Jacobian_GluingCorrection
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingScales.GluingScales

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

private theorem exp_iterate_add_apply (m n : ℕ) (x : ℝ) :
    exp^[m + n] x = exp^[m] (exp^[n] x) := by
  rw [Function.iterate_add_apply]

private theorem exp_iterate_sixty (x : ℝ) :
    exp^[60] x = exp^[30] (exp^[21] (exp^[9] x)) := by
  calc
    exp^[60] x = exp^[30 + (21 + 9)] x := by
      rw [show 60 = 30 + (21 + 9) from rfl]
    _ = exp^[30] (exp^[21 + 9] x) :=
      exp_iterate_add_apply 30 (21 + 9) x
    _ = exp^[30] (exp^[21] (exp^[9] x)) :=
      congrArg (fun y => exp^[30] y) (exp_iterate_add_apply 21 9 x)

private theorem exp_iterate_five (x : ℝ) :
    exp^[5] x = exp (exp (exp^[3] x)) := by
  calc
    exp^[5] x = exp^[1 + (1 + 3)] x := by
      rw [show 5 = 1 + (1 + 3) from rfl]
    _ = exp^[1] (exp^[1 + 3] x) :=
      exp_iterate_add_apply 1 (1 + 3) x
    _ = exp^[1] (exp^[1] (exp^[3] x)) :=
      congrArg (fun y => exp^[1] y) (exp_iterate_add_apply 1 3 x)
    _ = exp (exp (exp^[3] x)) := by rfl

private theorem exp_iterate_twenty_one (x : ℝ) :
    exp^[21] x = exp^[20] (exp x) := by
  calc
    exp^[21] x = exp^[20 + 1] x := by
      rw [show 21 = 20 + 1 from rfl]
    _ = exp^[20] (exp^[1] x) :=
      exp_iterate_add_apply 20 1 x
    _ = exp^[20] (exp x) := by rfl

private theorem scale_hK_of_bounds {B : ℝ} (hB : 10 ^ 10 ≤ B) :
    exp^[20] (B ^ 3) ≤ exp^[21] B := by
  have hcube : B ^ 3 ≤ exp B :=
    EffectiveVojtaGluingScales.cube_le_exp_of_ten_pow_ten_le hB
  have hmon : exp^[20] (B ^ 3) ≤ exp^[20] (exp B) :=
    (Real.exp_monotone.iterate 20) hcube
  calc
    exp^[20] (B ^ 3) ≤ exp^[20] (exp B) := hmon
    _ = exp^[21] B := (exp_iterate_twenty_one B).symm

private theorem setup_of_bounds_generic {A c κ H B K : ℝ}
    (hA : 10 ^ 10 ≤ A)
    (hc : 1 ≤ c)
    (hκ : κ ≤ 1 / exp^[30] K)
    (hsep : exp (exp (exp^[3] A)) ≤ B)
    (hc' : c ≤ B / 100)
    (scale : Scale B K H) :
    Preparation.Setup A (exp^[3] A) κ H c B K := by
  refine {
    hB := scale.hB
    hK := scale.hK
    hH := scale.hH
    hA := hA
    hD := le_rfl
    hκ := hκ
    sep := hsep
    hc := hc
    hc' := hc'
  }

private theorem setup_of_bounds {A c κ H : ℝ}
    (hA : 10 ^ 10 ≤ A)
    (hc : 1 ≤ c)
    (hκ : κ ≤ 1 / exp^[60] (A + c))
    (hH : exp^[60] (A + c) ≤ H) :
    Preparation.Setup A (exp^[3] A) κ H c
      (exp^[9] (A + c)) (exp^[21] (exp^[9] (A + c))) := by
  have h : A ≤ A + c := le_add_of_nonneg_right (zero_le_one.trans hc)
  have e : exp (A + c) ≤ exp^[9] (A + c) :=
    tower (m := 1) (n := 9) (by decide) (A + c)
  have e5 : exp^[5] (A + c) ≤ exp^[9] (A + c) :=
    tower (m := 5) (n := 9) (by decide) (A + c)
  have hB : 10 ^ 10 ≤ exp^[9] (A + c) :=
    ((hA.trans h).trans (le_exp (A + c))).trans e
  have hκ' : κ ≤ 1 / exp^[30] (exp^[21] (exp^[9] (A + c))) := by
    rw [← exp_iterate_sixty (A + c)]
    exact hκ
  have hH' : exp^[30] (exp^[21] (exp^[9] (A + c))) ≤ H := by
    rw [← exp_iterate_sixty (A + c)]
    exact hH
  have hsep : exp (exp (exp^[3] A)) ≤ exp^[9] (A + c) := by
    calc
      exp (exp (exp^[3] A)) = exp^[5] A := (exp_iterate_five A).symm
      _ ≤ exp^[5] (A + c) := (Real.exp_monotone.iterate 5) h
      _ ≤ exp^[9] (A + c) := e5
  have scale : Scale (exp^[9] (A + c))
      (exp^[21] (exp^[9] (A + c))) H := by
    refine {
      hB := hB
      hK := scale_hK_of_bounds hB
      hH := hH'
    }
  have hc' : c ≤ exp^[9] (A + c) / 100 :=
    EffectiveVojtaGluingScales.le_div_hundred_of_hundred_mul_le
      ((EffectiveVojtaGluingScales.hundred_mul_le_exp_add_of_ten_pow_ten_le hA hc).trans e)
  exact setup_of_bounds_generic hA hc hκ' hsep hc' scale

private theorem noSeed_of_noJetAgreement_of_setup
    (no : Obstruction.NoJetAgreement)
    {A c κ H B K : ℝ}
    (setup : Preparation.Setup A (exp^[3] A) κ H c B K)
    (S : SeedData A (exp^[3] A) κ H c) : False := by
  have hAugmented := augment
    (A := A)
    (D := exp^[3] A)
    (κ := κ)
    (H := H)
    (c := c)
    (B := B)
    (K := K)
    setup S
  obtain ⟨a⟩ := hAugmented
  have hJetAgreement :=
    nonempty_jetAgreement (B := B) (K := K) (H := H) setup.toScale a
  obtain ⟨g⟩ := hJetAgreement
  exact no g

theorem noSeed_of_noJetAgreement (no : Obstruction.NoJetAgreement) : NoSeed := by
  rintro A c κ H hA hc _ hκ hH ⟨S⟩
  have setup := setup_of_bounds (A := A) (c := c) (κ := κ) (H := H) hA hc hκ hH
  exact noSeed_of_noJetAgreement_of_setup
    (A := A)
    (c := c)
    (κ := κ)
    (H := H)
    (B := exp^[9] (A + c))
    (K := exp^[21] (exp^[9] (A + c)))
    no setup S

end OAI.NumberTheory.EffectiveVojta.Jacobian
