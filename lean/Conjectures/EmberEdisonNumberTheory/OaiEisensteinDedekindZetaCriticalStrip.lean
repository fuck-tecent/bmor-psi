import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinLatticeIdealIndex
import Conjectures.EmberEdisonNumberTheory.OaiWeightOneMellinPoleRemoval
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original modules DirichletL/Hecke/Origin and DirichletL/Hecke/IdealBridge.
SPDX-License-Identifier: Apache-2.0. -/

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinDedekindZetaCriticalStrip :
    let K := CyclotomicField 3 ℚ
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧ Z 0 = -(1 / 6 : ℂ) ∧
      (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → Z s ≠ 0 := by
  classical
  intro K
  let O := NumberField.RingOfIntegers K
  let M : Ideal O := ⊤
  let χ : MulChar (O ⧸ M) ℂ := 1
  have hM : M ≠ ⊥ := top_ne_bot
  have hχ (z : O) : χ (Ideal.Quotient.mk M z) = 1 := by
    have he : Ideal.Quotient.mk M (z - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by simp [M])
    rw [map_sub, map_one, sub_eq_zero] at he
    rw [he, map_one]
  let η := OAI.SevenEighths.HeckeFamily.Character.ofResidue M hM χ (fun u => hχ u.val)
  let P := OAI.SevenEighths.HeckeTheta.pair (OAI.SevenEighths.HeckeFamily.coefficients η)
  obtain ⟨R, hR, hR₀, hRP⟩ := Conjectures.EmberEdisonNumberTheory.OaiWeightOneMellinPoleRemoval P
    (OAI.SevenEighths.HeckeTheta.pair_k _)
  let Z := fun s : ℂ => R s / (s - 1)
  have hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) := by
    intro s hs
    exact ((hR s).div (differentiableAt_id.sub_const 1)
      (sub_ne_zero.mpr hs)).differentiableWithinAt
  have hterm (n : ℤ × ℤ) : OAI.SevenEighths.HeckeTheta.periodicCoeff
      (OAI.SevenEighths.HeckeFamily.coefficients η) n = 1 := by
    rw [OAI.SevenEighths.HeckeFamily.periodicCoeff_eq_elementCoeff]
    exact hχ (OAI.SevenEighths.HeckeFamily.coordinateElement n.1 n.2)
  have hP₀ : P.f₀ = 1 := by
    dsimp only [P]
    rw [OAI.SevenEighths.HeckeTheta.pair_f₀]
    unfold OAI.SevenEighths.HeckeFamily.coefficients
    exact hχ _
  have hZ₀ : Z 0 = -(1 / 6 : ℂ) := by
    dsimp only [Z]
    rw [hR₀, hP₀]
    norm_num
  have hright (s : ℂ) (hs : 1 < s.re) : Z s = NumberField.dedekindZeta K s := by
    have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs₁ : s ≠ 1 := by rintro rfl; norm_num at hs
    let g := OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K s
    let f := fun x : O => g (Ideal.span {x})
    let e := OAI.SevenEighths.PortedEisenstein.coordinateEquiv
    have hnorm (n : ℤ × ℤ) : ((Ideal.span {e n}).absNorm : ℝ) =
        OAI.SevenEighths.EisensteinTheta.normForm n.1 n.2 :=
      OAI.SevenEighths.PortedEisenstein.absNorm_span_coordinates n.1 n.2
    have hnorm' (n : ℤ × ℤ) : f (e n) = (1 : ℂ) /
        (OAI.SevenEighths.EisensteinTheta.normForm n.1 n.2 : ℂ) ^ s := by
      change ((Ideal.span {e n}).absNorm : ℂ) ^ (-s) = _
      rw [Complex.cpow_neg, one_div, ← hnorm n, Complex.ofReal_natCast]
    have hT : HasSum f (OAI.SevenEighths.HeckeFamily.continuedLattice η s) := by
      apply e.hasSum_iff.mp
      change HasSum (fun n : ℤ × ℤ => f (e n)) _
      simp_rw [hnorm']
      have h := OAI.SevenEighths.HeckeTheta.latticeL_hasSum
        (OAI.SevenEighths.HeckeFamily.coefficients η) hs
      simp_rw [hterm] at h
      exact h
    have hf₀ : f 0 = 0 := by
      simp [f, g, OAI.NumberTheory.Transcendence.Artin.Dedekind.weight,
        Ideal.span_singleton_zero, Ideal.absNorm_bot, Complex.zero_cpow (neg_ne_zero.mpr hs₀)]
    have hsum := OAI.SevenEighths.PortedEisenstein.tsum_eq_six_mul_ideal_tsum
      f g hT.summable hf₀ (fun _ => rfl)
    have hZS : Z s = OAI.SevenEighths.HeckeFamily.continuedLattice η s / 6 := by
      dsimp only [Z]
      have he := hRP s hs₀ hs₁
      change R s = (s - 1) * (OAI.SevenEighths.HeckeFamily.continuedLattice η s / 6) at he
      rw [he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs₁)]
    rw [hZS, ← hT.tsum_eq, hsum, mul_div_cancel_left₀ _ (by norm_num : (6 : ℂ) ≠ 0)]
    exact (OAI.NumberTheory.Transcendence.Artin.Dedekind.weight_sum K hs).tsum_eq
  refine ⟨Z, hZ, hZ₀, hright, ?_⟩
  intro s hl hr hzero
  have hline := Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis K Z ⟨hZ, hright⟩ s
    (by linarith) hr hzero
  linarith
