import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Poly
import Conjectures.Goldbach.Ogp05DiskAll.Factors
import Conjectures.Goldbach.Ogp00ElliottAll.Trace27

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α]

def WellSpread {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a : α → ∀ i, ZMod (s i)) (N : ℕ) : Prop :=
  ∀ C : Finset (Fin m), ∀ F : (∀ i : C, ZMod (s i)) → ℝ, (∀ x, |F x| ≤ 1) →
    |uniformAverage (fun x => F (fun i : C => a x i)) - uniformAverage F| ≤
      (∏ i : C, s i : ℕ) / (N : ℝ)

noncomputable def integerBitSample {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (a : α → ∀ i, ZMod (s i)) (x : α × (Fin m → Fin (2 ^ B))) : BooleanCube (m * B) :=
  flattenBitBlocks m B (crtJitterBits s B (a x.1) x.2)

noncomputable def integerBitDensity {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (a : α → ∀ i, ZMod (s i)) : BooleanCube (m * B) → ℝ :=
  sampleDensity (integerBitSample s B a)

lemma integerBitDensity_nonneg {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (a : α → ∀ i, ZMod (s i)) (x : BooleanCube (m * B)) : 0 ≤ integerBitDensity s B a x :=
  sampleDensity_nonneg _ x

lemma integerBitDensity_mean {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (a : α → ∀ i, ZMod (s i)) : cubeAverage (integerBitDensity s B a) = 1 := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  exact sampleDensity_mean _

lemma integerBitDensity_coefficient {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a : α → ∀ i, ZMod (s i)) (S : Finset (Fin (m * B))) :
    walshCoefficient (integerBitDensity s B a) S =
      uniformAverage (fun j : α =>
        selectedWalshMean s S (fun i : bitSources S => a j i)) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [integerBitDensity, sampleDensity_walshCoefficient,
    uniformAverage_prod (fun (j : α) (noise : Fin m → Fin (2 ^ B)) =>
      walsh S (integerBitSample s B a (j, noise)))]
  apply congrArg uniformAverage
  funext j
  change uniformAverage (fun noise : Fin m → Fin (2 ^ B) =>
      walsh S (flattenBitBlocks m B
        (crtJitterBits s B (a j) noise))) = _
  exact (selectedWalshMean_eq_full s S (a j)).symm

lemma integerBitDensity_low_coefficients {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a : α → ∀ i, ZMod (s i)) (N : ℕ) (hspread : WellSpread s a N) (hN : 0 < N) (M : ℝ) (hM : 1 ≤ M) (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) :
    ∀ S ∈ lowWalshSets (m * B) t,
      |walshCoefficient (integerBitDensity s B a) S| ≤ M ^ t / (N : ℝ) := by
  intro S hS
  have hdata := (Finset.mem_filter.mp hS).2
  rw [integerBitDensity_coefficient]
  have h := hspread (bitSources S) (selectedWalshMean s S)
    (abs_selectedWalshMean_le_one s S)
  rw [selectedWalshMean_average_zero s S hdata.1, sub_zero] at h
  exact h.trans (div_le_div_of_nonneg_right (selected_modulus_product_le s S M hM hs t hdata.2)
      (Nat.cast_nonneg N))

theorem CircuitBound.encoded_interval_comparison (hBraverman : CircuitBound) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      ∀ (c : AC0Circuit (m * B)), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ {α : Type} [Fintype α] [Nonempty α] (a : α → ∀ i, ZMod (s i)) (N : ℕ), WellSpread s a N → 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : α × (Fin m → Fin (2 ^ B)) =>
              c.indicator (integerBitSample s B a x)) - cubeAverage c.indicator| ≤
            3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hC9, hbound⟩ := hBraverman.coefficient_comparison
  refine ⟨K, C, hK, hC, hC9, ?_⟩
  intro m B hn s _hpos c hc ε hε hεmax t ht α _ _ a N hspread hN M A hM hs hA
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := hbound (m * B) hn c hc ε hε hεmax t ht (integerBitDensity s B a)
    (M ^ t / (N : ℝ)) A (integerBitDensity_nonneg s B a)
    (integerBitDensity_mean s B a) (by positivity)
    (integerBitDensity_low_coefficients s a N hspread hN M hM hs t) hA
  simpa only [integerBitDensity, sampleDensity_expectation] using h

lemma encodeResidueCircuit_interval_average {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) (a : α → ∀ i, ZMod (s i)) :
    uniformAverage (fun x : α × (Fin m → Fin (2 ^ B)) =>
      (encodeResidueCircuit s B coord test c).indicator (integerBitSample s B a x)) =
    uniformAverage (fun x : α => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (residueCircuitEvent s coord test c)
        (decodedResidues s B (crtJitterBits s B (a x) j)))) := by
  change uniformAverage (fun x : α × (Fin m → Fin (2 ^ B)) =>
    (encodeResidueCircuit s B coord test c).indicator
      (flattenBitBlocks m B (crtJitterBits s B (a x.1) x.2))) = _
  simp_rw [encodeResidueCircuit_indicator]
  exact uniformAverage_prod (fun (x : α) (j : Fin m → Fin (2 ^ B)) =>
    eventIndicator (residueCircuitEvent s coord test c)
      (decodedResidues s B (crtJitterBits s B (a x) j)))

theorem CircuitBound.finite_residue_comparison (hBraverman : CircuitBound) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ C ≤ 9000 ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n), c.depth ≤ 20 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log
          (((encodeResidueCircuit s B coord test c).size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ {α : Type} [Fintype α] [Nonempty α] (a : α → ∀ i, ZMod (s i)) (N : ℕ), WellSpread s a N → 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : α =>
              eventIndicator (residueCircuitEvent s coord test c)
                (a x)) -
            uniformAverage (eventIndicator (residueCircuitEvent s coord test c))| ≤
              2 * (∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ)) + 3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hC9, hcompare⟩ := hBraverman.encoded_interval_comparison
  refine ⟨K, C, hK, hC, hC9, ?_⟩
  intro m B hn s _hpos n coord test c hc ε hε hεmax t ht α _ _ a N hspread hN M A hM hs hA
  have hdepth : (encodeResidueCircuit s B coord test c).depth ≤ 22 :=
    (encodeResidueCircuit_depth (B := B) s coord test c).trans (by omega)
  have hmiddle := hcompare m B hn s (encodeResidueCircuit s B coord test c)
    hdepth ε hε hεmax t ht a N hspread hN M A hM hs hA
  rw [encodeResidueCircuit_interval_average, encodeResidueCircuit_uniform_average] at hmiddle
  have hleft := decoder_event_error_averaged (B := B) s (residueCircuitEvent s coord test c)
    (fun x : α => a x)
  have hright := decoder_event_error_averaged (B := B) s (residueCircuitEvent s coord test c)
    (fun r : ∀ i, ZMod (s i) => r)
  let I := uniformAverage (fun x : α =>
    eventIndicator (residueCircuitEvent s coord test c) (a x))
  let J := uniformAverage (fun x : α => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
    eventIndicator (residueCircuitEvent s coord test c)
      (decodedResidues s B (crtJitterBits s B (a x) j))))
  let U := uniformAverage (fun r : ∀ i, ZMod (s i) =>
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (residueCircuitEvent s coord test c)
        (decodedResidues s B (crtJitterBits s B r j))))
  let V := uniformAverage (eventIndicator (residueCircuitEvent s coord test c))
  change |I - J| ≤ _ at hleft
  change |J - U| ≤ _ at hmiddle
  change |V - U| ≤ _ at hright
  change |I - V| ≤ _
  have htriangle : |I - V| ≤ |I - J| + |J - U| + |U - V| := by
    calc
      |I - V| = |(I - J) + (J - U) + (U - V)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
  rw [abs_sub_comm] at hright
  linarith
