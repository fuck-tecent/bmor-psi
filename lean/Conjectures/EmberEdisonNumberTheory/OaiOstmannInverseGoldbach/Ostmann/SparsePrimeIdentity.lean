import Mathlib.Basic.Denumerable
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetCenters
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialIntervalZero
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinateEnergy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFaithfulEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Set
open scoped Classical

theorem characterZeroCopy_countable (χ : PrimitiveComplexCharacter) :
    Countable (CharacterZeroCopy χ) := by
  let : Countable (complexCharacterZeros χ) := χ.zeros_countable.to_subtype
  let f : CharacterZeroCopy χ → (complexCharacterZeros χ) × ℕ :=
    fun c => (⟨c.val.1, c.property.1⟩, c.val.2)
  apply Function.Injective.countable (f := f)
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z : (complexCharacterZeros χ) × ℕ => z.2) h)

theorem characterZeroCopy_infinite (χ : PrimitiveComplexCharacter) :
    Infinite (CharacterZeroCopy χ) := by
  let : Infinite (complexCharacterZeros χ) := χ.zeros_infinite.to_subtype
  let f : (complexCharacterZeros χ) → CharacterZeroCopy χ := fun z =>
    ⟨(z.val, 0), z.property, by
      have hh := (characterZeroOrder_pos_iff χ z.val).mpr z.property.2.2
      rwa [characterZeroOrder_eq_nat, Int.natCast_pos] at hh⟩
  apply Infinite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : CharacterZeroCopy χ => z.val.1) h

noncomputable def faithfulCharacterZeroEquiv (χ : PrimitiveComplexCharacter) :
    ℕ ≃ CharacterZeroCopy χ := by
  letI := characterZeroCopy_countable χ
  letI := characterZeroCopy_infinite χ
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ CharacterZeroCopy χ))

noncomputable def actualCharacterZeros (χ : PrimitiveComplexCharacter) :
    ComplexZeroEnumeration χ := characterZeroEnumeration χ (faithfulCharacterZeroEquiv χ)

theorem actualCharacterZeros_respectsMultiplicity (χ : PrimitiveComplexCharacter) :
    (actualCharacterZeros χ).RespectsMultiplicity :=
  characterZeroEnumeration_respectsMultiplicity χ (faithfulCharacterZeroEquiv χ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterWordIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem initialWordAtomLower_word_gt_one {C : Type*} (j : ℕ) (hj : 0 < j)
    (lo : C → ℕ) (b : Bool) : 1 < initialWordAtomLower j lo (b, none) := by
  have he : (1 : ℝ) < Real.exp (j : ℝ) := Real.one_lt_exp_iff.mpr (by exact_mod_cast hj)
  have hh := he.trans_le (Nat.le_ceil (Real.exp (j : ℝ)))
  change 1 < ⌈Real.exp (j : ℝ)⌉₊
  exact_mod_cast hh

theorem character_word_interval_errors {k : ℕ} (j : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (T : Fin k → ℝ) (a : Fin k → Bool → ℝ) (F : ℝ)
    (lo hi : CharacterCell k → ℕ)
    (hlo : ∀ v, Real.exp (characterLogCenter j T a F (true, some v) - c) ≤ lo v)
    (hhi : ∀ v, (hi v : ℝ) ≤ Real.exp (characterLogCenter j T a F (true, some v) + c)) :
    (∀ v, Real.exp (characterLogCenter j T a F v - c) ≤ initialWordAtomLower j lo v) ∧
    ∀ v, (initialWordAtomUpper j hi v : ℝ) ≤ Real.exp (characterLogCenter j T a F v + c) := by
  constructor
  · rintro ⟨b, v⟩
    cases v with
    | none =>
      change Real.exp ((j : ℝ) - c) ≤ (⌈Real.exp (j : ℝ)⌉₊ : ℝ)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _)
    | some v => exact hlo v
  · rintro ⟨b, v⟩
    cases v with
    | none =>
      change ((⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ) : ℝ) ≤ Real.exp ((j : ℝ) + c)
      have hp : 1 ≤ ⌈Real.exp ((j : ℝ) + 1)⌉₊ :=
        Nat.ceil_pos.mpr (Real.exp_pos _)
      rw [Nat.cast_sub hp, Nat.cast_one]
      have hh := Nat.ceil_lt_add_one (Real.exp_pos ((j : ℝ) + 1)).le
      apply le_trans (by linarith : (⌈Real.exp ((j : ℝ) + 1)⌉₊ : ℝ) - 1 ≤
        Real.exp ((j : ℝ) + 1))
      exact Real.exp_le_exp.mpr (by linarith)
    | some v => exact hhi v

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterIntervalGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators
open Filter

noncomputable def characterRangeError (k : ℕ) (c : ℝ) : ℝ :=
  ((2 : ℝ) ^ k + k + 2) * c


theorem eventual_character_interval_geometry (k : ℕ) (B z c : ℝ)
    (hB : 0 ≤ B) (hz : 1 ≤ z) (hc : 0 ≤ c) :
    ∀ᶠ m : ℝ in atTop, ∀ J : ℝ, ∀ a : Fin k → Bool → ℝ, ∀ F : ℝ,
    let Δ := fun j : Fin k => characterPivotGap B z m j.val
    let A := fun j => a j false + a j true
    let T := characterPivotTarget k J A Δ
    let w := characterLogCenter J T a F
    let C := characterRangeError k c
    ∀ lo hi : CharacterRole k → ℕ,
    (∀ i, Real.exp (w i - c) ≤ lo i) →
    (∀ i, (hi i : ℝ) ≤ Real.exp (w i + c)) →
    ∀ (n : ℕ) (hn : n < k),
      0 < lo (characterPivotAtom ⟨n, hn⟩) ∧
      hi (characterPivotAtom ⟨n, hn⟩) ≤ naturalProductCap (T ⟨n, hn⟩ + C) ∧
      2 * naturalProductCap (T ⟨n, hn⟩ + C) *
        naturalTransferCutoff (characterBaseGap B z m) m n <
          ∏ h : CopyScheduleH (characterRole k) n, lo (copyScheduleOrigin n h.val) ∧
      2 * naturalTransferCutoff (characterBaseGap B z m) m n *
          (∏ h : CopyScheduleH (characterRole k) n, hi (copyScheduleOrigin n h.val)) ≤
        naturalTransferCutoff (characterBaseGap B z m) m (n + 1) *
          lo (characterPivotAtom ⟨n, hn⟩) := by
  filter_upwards [eventually_rounded_schedule_ranges (characterRangeError k c),
    eventually_ge_atTop (0 : ℝ)] with m hm hm0
  intro J a F Δ A T w C lo hi hlo hhi n hn
  have hcC : c ≤ C := by
    have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hh : 1 ≤ (2 : ℝ) ^ k + k + 2 := by
      have hk := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hmul := mul_le_mul_of_nonneg_right hh hc
    change c ≤ ((2 : ℝ) ^ k + k + 2) * c
    simpa only [one_mul] using hmul
  have hcenter : (∑ h : CopyScheduleH (characterRole k) n,
      w (copyScheduleOrigin n h.val)) = T ⟨n, hn⟩ + characterPivotGap B z m n :=
    character_H_target_center hn J B z m F a
  have hproducts := character_H_product_bounds hn w lo hi c hc hlo hhi
  change Real.exp (_ - C) ≤ _ ∧ _ ≤ Real.exp (_ + C) at hproducts
  rw [← character_H_sum hn w, hcenter] at hproducts
  have hM : Real.exp (T ⟨n, hn⟩ - C) ≤ lo (characterPivotAtom ⟨n, hn⟩) := by
    apply le_trans (Real.exp_le_exp.mpr ?_) (hlo (characterPivotAtom ⟨n, hn⟩))
    change T ⟨n, hn⟩ - C ≤ T ⟨n, hn⟩ - c
    linarith
  have hpivot : hi (characterPivotAtom ⟨n, hn⟩) ≤ naturalProductCap (T ⟨n, hn⟩ + C) := by
    apply Nat.le_floor
    exact (hhi (characterPivotAtom ⟨n, hn⟩)).trans
      (Real.exp_le_exp.mpr (by change T ⟨n, hn⟩ + c ≤ T ⟨n, hn⟩ + C; linarith))
  have hΔ : 0 ≤ characterBaseGap B z m :=
    mul_nonneg (add_nonneg hB (mul_nonneg (by norm_num) (Real.log_nonneg hz))) hm0
  have hL : Real.exp (T ⟨n, hn⟩ + transferNextGap (characterBaseGap B z m) m n - C) ≤
      (∏ h : CopyScheduleH (characterRole k) n, lo (copyScheduleOrigin n h.val) : ℕ) :=
    hproducts.1
  have hK : (∏ h : CopyScheduleH (characterRole k) n, hi (copyScheduleOrigin n h.val)) ≤
      naturalProductCap (T ⟨n, hn⟩ + transferNextGap (characterBaseGap B z m) m n + C) :=
    Nat.le_floor hproducts.2
  have hgeometry := hm (characterBaseGap B z m) hΔ n (T ⟨n, hn⟩ + 0)
    (lo (characterPivotAtom ⟨n, hn⟩)) (naturalProductCap (T ⟨n, hn⟩ + C))
    (∏ h : CopyScheduleH (characterRole k) n, lo (copyScheduleOrigin n h.val))
    (∏ h : CopyScheduleH (characterRole k) n, hi (copyScheduleOrigin n h.val))
    (by simpa only [add_zero] using hM) (by simp only [add_zero]; exact le_rfl)
    (by simpa only [add_zero] using hL) (by simpa only [add_zero] using hK)
  have hpos : 0 < lo (characterPivotAtom ⟨n, hn⟩) := by
    exact_mod_cast (Real.exp_pos _).trans_le hM
  exact ⟨hpos, hpivot, hgeometry.1, hgeometry.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDiagonalGap.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators


theorem character_diagonal_product_gap {k n : ℕ} (hn : n < k)
    (J B z m F c : ℝ) (hc : 0 ≤ c) (a : Fin k → Bool → ℝ)
    (lo hi : CharacterRole k → ℕ)
    (hlo : ∀ i, Real.exp (characterLogCenter J
      (characterPivotTarget k J (fun j => a j false + a j true)
        (fun j => characterPivotGap B z m j.val)) a F i - c) ≤ lo i)
    (hhi : ∀ i, (hi i : ℝ) ≤ Real.exp (characterLogCenter J
      (characterPivotTarget k J (fun j => a j false + a j true)
        (fun j => characterPivotGap B z m j.val)) a F i + c)) :
    let T := characterPivotTarget k J (fun j => a j false + a j true)
      (fun j => characterPivotGap B z m j.val)
    let C := characterRangeError k c
    Real.exp (characterPivotGap B z m n - 2 * C) *
        (naturalProductCap (T ⟨n, hn⟩ + C) : ℝ) ≤
      ∏ h : CopyScheduleH (characterRole k) n, (lo (copyScheduleOrigin n h.val) : ℝ) := by
  intro T C
  let w := characterLogCenter J T a F
  have hp := (character_H_product_bounds hn w lo hi c hc hlo hhi).1
  change Real.exp (_ - C) ≤ _ at hp
  rw [← character_H_sum hn w, character_H_target_center hn J B z m F a] at hp
  rw [← Nat.cast_prod]
  apply le_trans _ hp
  calc
    _ ≤ Real.exp (characterPivotGap B z m n - 2 * C) * Real.exp (T ⟨n, hn⟩ + C) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem character_diagonal_gap_reserve (n : ℕ) (B z m C : ℝ)
    (hm : 0 ≤ m) (hC : 2 * C ≤ m) :
    (B + 20 * Real.log z - 1) * (2 ^ n : ℕ) * m ≤
      characterPivotGap B z m n - 2 * C := by
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hp hm
  have hs : 0 ≤ (4 : ℝ) ^ (n + 1) * Real.sqrt m := by positivity
  simp only [characterPivotGap, characterBaseGap, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterWordGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_character_word_geometry (k : ℕ) (B z c : ℝ)
    (hB : 0 ≤ B) (hz : 1 ≤ z) (hc : 1 ≤ c) :
    ∀ᶠ m : ℝ in atTop, ∀ J : ℕ, ∀ a : Fin k → Bool → ℝ, ∀ F : ℝ,
    let T := characterPivotTarget k J (fun j => a j false + a j true)
      (fun j => characterPivotGap B z m j.val)
    let C := characterRangeError k c
    ∀ cl ch : CharacterCell k → ℕ,
    (∀ v, Real.exp (characterLogCenter J T a F (true, some v) - c) ≤ cl v) →
    (∀ v, (ch v : ℝ) ≤ Real.exp (characterLogCenter J T a F (true, some v) + c)) →
    let lo := initialWordAtomLower J cl
    let hi := initialWordAtomUpper J ch
    ∀ (n : ℕ) (hn : n < k),
      0 < lo (characterPivotAtom ⟨n, hn⟩) ∧
      hi (characterPivotAtom ⟨n, hn⟩) ≤ naturalProductCap (T ⟨n, hn⟩ + C) ∧
      2 * naturalProductCap (T ⟨n, hn⟩ + C) *
        naturalTransferCutoff (characterBaseGap B z m) m n <
          ∏ h : CopyScheduleH (characterRole k) n, lo (copyScheduleOrigin n h.val) ∧
      2 * naturalTransferCutoff (characterBaseGap B z m) m n *
          (∏ h : CopyScheduleH (characterRole k) n, hi (copyScheduleOrigin n h.val)) ≤
        naturalTransferCutoff (characterBaseGap B z m) m (n + 1) *
          lo (characterPivotAtom ⟨n, hn⟩) ∧
      Real.exp (characterPivotGap B z m n - 2 * C) *
          (naturalProductCap (T ⟨n, hn⟩ + C) : ℝ) ≤
        ∏ h : CopyScheduleH (characterRole k) n, (lo (copyScheduleOrigin n h.val) : ℝ) := by
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  filter_upwards [eventual_character_interval_geometry k B z c hB hz hc0] with m hm
  intro J a F T C cl ch hlo hhi lo hi n hn
  have he := character_word_interval_errors J c hc T a F cl ch hlo hhi
  have hg := hm J a F lo hi he.1 he.2 n hn
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2,
    character_diagonal_product_gap hn J B z m F c hc0 a lo hi he.1 he.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterAtomIteration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def characterPivotRole (k n : ℕ) : CharacterRole k :=
  if h : n < k then characterPivotAtom ⟨n, h⟩ else (true, none)

@[simp] theorem characterPivotRole_eq {k n : ℕ} (hn : n < k) :
    characterPivotRole k n = characterPivotAtom ⟨n, hn⟩ := by
  simp only [characterPivotRole, dite_eq_left hn]

noncomputable def characterPivotCap {k : ℕ} (T : Fin k → ℝ) (C : ℝ) (n : ℕ) : ℕ :=
  if h : n < k then naturalProductCap (T ⟨n, h⟩ + C) else 0

@[simp] theorem characterPivotCap_eq {k n : ℕ} (hn : n < k) (T : Fin k → ℝ) (C : ℝ) :
    characterPivotCap T C n = naturalProductCap (T ⟨n, hn⟩ + C) := by
  simp only [characterPivotCap, dite_eq_left hn]


theorem eventual_character_atom_iteration (k : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (hr : ∀ j, 0 < r j) (B B₀ z c Cmass : ℝ)
    (hB : 0 ≤ B) (hz : 1 ≤ z) (hc : 1 ≤ c) (hCmass : 0 ≤ Cmass)
    (hbudget : Cmass * (∑ j, (r j : ℝ)) ≤ z / 4) :
    ∀ᶠ L : ℝ in atTop,
    let m := ⌊z * L⌋₊
    ∀ (J : ℕ), 0 < J → ∀ (a : Fin k → Bool → ℝ) (F : ℝ),
    let T := characterPivotTarget k J (fun j => a j false + a j true)
      (fun j => characterPivotGap B z m j.val)
    let V := naturalTransferCutoff (characterBaseGap B z m) m
    let cap := characterPivotCap T (characterRangeError k c)
    ∀ (cellLo cellHi : (Σ v, Fin (characterSize m r f v)) → ℕ),
    let lo := initialWordAtomLower J (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
    let hi := initialWordAtomUpper J (fun v => ∏ i, cellHi ⟨(true, some v), i⟩)
    ∀ (χ : (Σ v, Fin (characterSize m r f v)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ v, Fin (characterSize m r f v)) → ℕ → ℂ)
      (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (Q : (Σ v, Fin (characterSize m r f v)) → Finset ℕ)
      (leaf : ScheduleAtomState (characterRole k) → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p),
    (∀ i q, q ∈ P → ‖κ i q‖ ≤ 1) →
    (∀ i, Q i ⊆ P) → (∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0) →
    (∀ i q, q ∈ Q i → cellLo i ≤ q ∧ q ≤ cellHi i) →
    (∀ v, Real.exp (characterLogCenter J T a F (true, some v) - c) ≤
      ∏ i, cellLo ⟨(true, some v), i⟩) →
    (∀ v, (∏ i, cellHi ⟨(true, some v), i⟩ : ℕ) ≤
      Real.exp (characterLogCenter J T a F (true, some v) + c)) →
    (∀ j : Fin k, ∀ i : Fin (r j),
      (∑ q ∈ Q ⟨characterPivotAtom j, i⟩, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (Cmass * L)) →
    (∀ q ∈ P, V k < q) →
    (Real.exp (-B₀ * m) ≤ ‖scheduledConstituentAmplitude (characterRole k)
      (characterSize m r f) χ κ (characterPivot m r f hr) P hP Q lo hi V cap leaf center 0‖) →
    (∀ j < k, scheduledConstituentDiagonal (characterRole k) (characterSize m r f) χ κ
      (characterPivot m r f hr) P hP Q lo hi V cap leaf center (characterPivotRole k j) j ≤
        Real.exp (-(2 * (B₀ + 1) + 3) * (2 : ℝ) ^ j * m)) →
    Real.exp (-(B₀ + 1) * (2 : ℝ) ^ k * m) ≤
      ‖scheduledConstituentAmplitude (characterRole k) (characterSize m r f) χ κ
        (characterPivot m r f hr) P hP Q lo hi V cap leaf center k‖ := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hg := eventually_bulkCount z hz0 _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventual_character_word_geometry k B z c hB hz hc))
  filter_upwards [hg, eventual_pivot_loss_budget k r Cmass z hCmass hz0 hbudget,
    eventually_bulkCount_bounds z hz0] with L hgeom hloss hmbounds
  intro m J hJ a F T V cap cellLo cellHi lo hi χ κ P hP Q leaf center
    hκ hQP hQ hcell hlo hhi hmass hlarge hinit hdiag
  have hgeometry := hgeom J a F
    (fun v => ∏ i, cellLo ⟨(true, some v), i⟩)
    (fun v => ∏ i, cellHi ⟨(true, some v), i⟩) hlo hhi
  have hnonneg : 0 ≤ characterBaseGap B z m :=
    mul_nonneg (add_nonneg hB (mul_nonneg (by norm_num) (Real.log_nonneg hz)))
      (Nat.cast_nonneg m)
  have hV : Monotone V := naturalTransferCutoff_monotone _ _ hnonneg
  let loss : ℕ → ℝ := fun j => if h : j < k then pivotLogLoss (r ⟨j, h⟩) Cmass L else 0
  have hloss_eq (j : ℕ) (hj : j < k) : loss j = pivotLogLoss (r ⟨j, hj⟩) Cmass L := by
    simp only [loss, dite_eq_left hj]
  apply scheduled_constituent_atom_interval_iteration (loss := loss) (B₀ := B₀) (m := (m : ℝ)) (characterRole k) (characterSize m r f)
    χ κ (characterPivot m r f hr) k (characterPivot_role m r f hr) (characterPivotRole k)
    (fun j hj => by simp [hj]) (fun j hj v hv => by
      rw [characterPivotRole_eq hj]
      exact characterPivotAtom_unique ⟨j, hj⟩ v hv)
    P hP Q hκ hQP hQ lo hi cellLo cellHi hcell V cap hV leaf center
  · intro j hj
    simpa only [characterPivotRole_eq hj] using (hgeometry j hj).1
  · intro j hj
    simpa only [cap, T, characterPivotRole_eq hj, characterPivotCap_eq hj] using (hgeometry j hj).2.1
  · intro j hj
    rw [characterPivotRole_eq hj]
    exact le_rfl
  · intro j hj
    rw [characterPivotRole_eq hj]
    exact le_rfl
  · exact fullAtomTransferWeight_zero_of_interval (characterRole k) lo hi V cap leaf
      (true, none) (initialWordAtomLower_word_gt_one J hJ _ true)
  · intro j hj
    simpa only [cap, T, V, characterPivotCap_eq hj] using (hgeometry j hj).2.2.1
  · intro j hj
    simpa only [characterPivotRole_eq hj] using (hgeometry j hj).2.2.2.1
  · exact hlarge
  · intro j hj
    rw [hloss_eq j hj]
    exact hloss.1 ⟨j, hj⟩
  · intro j hj
    rw [hloss_eq j hj, characterPivotRole_eq hj]
    exact harmonic_pivot_loss_le (fun i => Q ⟨characterPivotAtom ⟨j, hj⟩, i⟩)
      Cmass L (hmass ⟨j, hj⟩)
  · exact Nat.cast_nonneg m
  · have he : (∑ j ∈ Finset.range k, (loss j + Real.log 2)) =
        ∑ j : Fin k, (pivotLogLoss (r j) Cmass L + Real.log 2) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hloss_eq j.val j.isLt]
    rw [he]
    exact hloss.2
  · exact hinit
  · exact hdiag

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterInitialProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterFillerTarget {k : ℕ} (logX Δ J : ℝ)
    (T : Fin k → ℝ) (a : Fin k → Bool → ℝ) : ℝ :=
  (logX + Δ) / 2 - J - (∑ j, T j) - ∑ j, (a j false + a j true)

theorem character_log_center_sum (k : ℕ) (J F : ℝ) (T : Fin k → ℝ)
    (a : Fin k → Bool → ℝ) :
    (∑ v : CharacterRole k, characterLogCenter J T a F v) =
      2 * (J + (∑ j, T j) + (∑ j, (a j false + a j true)) + F) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
    Fintype.sum_sum_type, Fintype.sum_unique, characterLogCenter]
  simp only [add_comm (a _ true) (a _ false)]
  ring

theorem character_initial_center (k : ℕ) (logX Δ J : ℝ) (T : Fin k → ℝ)
    (a : Fin k → Bool → ℝ) :
    (∑ v : CharacterRole k,
      characterLogCenter J T a (characterFillerTarget logX Δ J T a) v) = logX + Δ := by
  rw [character_log_center_sum]
  unfold characterFillerTarget
  ring


theorem character_initial_product_window (k : ℕ) (logX Δ J c : ℝ)
    (T : Fin k → ℝ) (a : Fin k → Bool → ℝ)
    (lo hi : CharacterRole k → ℕ)
    (hlo : ∀ v, Real.exp (characterLogCenter J T a
      (characterFillerTarget logX Δ J T a) v - c) ≤ lo v)
    (hhi : ∀ v, (hi v : ℝ) ≤ Real.exp (characterLogCenter J T a
      (characterFillerTarget logX Δ J T a) v + c))
    (x : CopyScheduleAtoms (characterRole k) 0 → ℕ)
    (hx : ∀ r ∈ atomIntervalRanges (characterRole k) lo hi 0, r.Holds x) :
    let C := (Fintype.card (CharacterRole k) : ℝ) * c
    ((∏ v, x v : ℕ) : ℝ) / Real.exp logX ∈ Set.Icc (Real.exp (Δ - C)) (Real.exp (Δ + C)) := by
  intro C
  let w := characterLogCenter J T a (characterFillerTarget logX Δ J T a)
  have hr := (atomIntervalRanges_holds_iff (characterRole k) lo hi 0 x).mp hx
  have he : (∏ v : CharacterRole k, x ⟨v, trivial⟩) = ∏ v, x v :=
    (initialSurvivorEquiv (characterRole k)).prod_comp x
  have hsum : (∑ v : CharacterRole k, w v) = logX + Δ :=
    character_initial_center k logX Δ J T a
  have hl : Real.exp (logX + Δ - C) ≤ ((∏ v, x v : ℕ) : ℝ) := by
    calc
      _ = ∏ v : CharacterRole k, Real.exp (w v - c) := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, hsum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
      _ ≤ ∏ v : CharacterRole k, (x ⟨v, trivial⟩ : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        intro v _
        exact (hlo v).trans (by exact_mod_cast (hr ⟨v, trivial⟩).1)
      _ = _ := by rw [← Nat.cast_prod, he]
  have hh : ((∏ v, x v : ℕ) : ℝ) ≤ Real.exp (logX + Δ + C) := by
    calc
      _ = ∏ v : CharacterRole k, (x ⟨v, trivial⟩ : ℝ) := by rw [← Nat.cast_prod, he]
      _ ≤ ∏ v : CharacterRole k, Real.exp (w v + c) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro v _
        exact (show (x ⟨v, trivial⟩ : ℝ) ≤ hi v by exact_mod_cast (hr ⟨v, trivial⟩).2).trans (hhi v)
      _ = _ := by
        rw [← Real.exp_sum, Finset.sum_add_distrib, hsum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
  constructor
  · apply (le_div_iff₀ (Real.exp_pos logX)).mpr
    calc
      Real.exp (Δ - C) * Real.exp logX = Real.exp (logX + Δ - C) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hl
  · apply (div_le_iff₀ (Real.exp_pos logX)).mpr
    calc
      _ ≤ Real.exp (logX + Δ + C) := hh
      _ = Real.exp (Δ + C) * Real.exp logX := by
        rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem character_initial_amplitude (k m nc : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (cell : (Σ c, Fin (characterCellSize r f c)) ≃ Fin nc)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (m + 1) → Finset ℕ) (R : Fin nc → Finset ℕ)
    (cellLo cellHi : (Σ c, Fin (characterCellSize r f c)) → ℕ)
    (hcell : ∀ i q, q ∈ R (cell i) → cellLo i ≤ q ∧ q ≤ cellHi i)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (pivot : ℕ → (Σ v, Fin (characterSize m r f v)))
    (center : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ))
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (logX Δ τ c : ℝ) (hc : 1 ≤ c) (T : Fin k → ℝ) (a : Fin k → Bool → ℝ)
    (N : ℕ) (childBound pivotBound : ℕ → ℕ) (b : Fin (⌊4 * τ⌋₊ + 1))
    (hlo : ∀ v, Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) - c) ≤ ∏ i, cellLo ⟨v, i⟩)
    (hhi : ∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤ Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) + c))
    (hbin : ∀ y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).2.1 i : ℝ)) ≤ 4 * τ) :
    let lo := initialWordAtomLower b.val (fun v => ∏ i, cellLo ⟨v, i⟩)
    let hi := initialWordAtomUpper b.val (fun v => ∏ i, cellHi ⟨v, i⟩)
    let C := (Fintype.card (CharacterRole k) : ℝ) * c
    constituentPrimeGuardedAmplitude (characterRole k) (characterSize m r f)
      (fun i => wordCopyCharacter (m + 1) nc χ
        (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i))
      (fun i => primeGaussMultiplier (wordCopyCharacter (m + 1) nc χ
        (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i)))
      pivot 0 P hP
      (fun i => Fin.append (Fin.append Q R) (Fin.append Q R)
        (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i))
      childBound pivotBound (atomIntervalRanges (characterRole k) lo hi)
      (scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
        (Real.exp (Δ - C)) (Real.exp (Δ + C)))
      (fun v : Finset.Icc (-(N : ℤ)) (N : ℤ) => (v : ℤ)) center =
    wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) χ center ψ (Real.exp logX) N
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b := by
  intro lo hi C
  apply initial_schedule_word_amplitude_of_range_equiv (characterRole k) m nc
    (characterCellSize r f) cell P hP Q R χ hχ pivot center ψ (Real.exp logX) τ
    (Real.exp (Δ - C)) (Real.exp (Δ + C)) (Real.exp_pos _) heven N childBound pivotBound
    (atomIntervalRanges (characterRole k) lo hi) b
  · intro x hx
    exact initialWordPrior_atomIntervals_equiv (characterRole k) (m + 1) nc b.val
      (characterCellSize r f) cell P Q R cellLo cellHi hcell x hx
  · exact hbin
  · intro x _hx hguard
    have herr := character_word_interval_errors b.val c hc T a
      (characterFillerTarget logX Δ b.val T a)
      (fun v => ∏ i, cellLo ⟨v, i⟩) (fun v => ∏ i, cellHi ⟨v, i⟩) hlo hhi
    have hw := character_initial_product_window k logX Δ b.val c T a lo hi herr.1 herr.2
      (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)) hguard
    change (scheduleAtomTotal (characterRole k)
      ⟨0, fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)⟩ : ℝ) / Real.exp logX ∈ _ at hw
    have ht := initial_atom_total (characterRole k)
      (fun v => initialWordSize (m + 1) (characterCellSize r f) v.2)
      (fun i => (x i : ℕ))
    rw [ht] at hw
    exact hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterOriginalProductWindow.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem character_original_product_window (k m nc : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (m + 1) → Finset ℕ) (R : Fin nc → Finset ℕ)
    (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ)
    (hcell : ∀ i p, p ∈ R (cell i) → cellLo i ≤ p ∧ p ≤ cellHi i)
    (logX Δ τ c : ℝ) (hc : 1 ≤ c) (T : Fin k → ℝ) (a : Fin k → Bool → ℝ)
    (b : Fin (⌊4 * τ⌋₊ + 1))
    (hlo : ∀ v, Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) - c) ≤ ∏ i, cellLo ⟨v, i⟩)
    (hhi : ∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤ Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) + c))
    (hbin : ∀ y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).2.1 i : ℝ)) ≤ 4 * τ)
    (y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P)
    (hy : y ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun i => primeSubsetPrior P (R i))
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b) :
    let C := (Fintype.card (CharacterRole k) : ℝ) * c
    (∏ i, (y i : ℝ)) / Real.exp logX ∈
      Set.Icc (Real.exp (Δ - C)) (Real.exp (Δ + C)) := by
  intro C
  let role := characterRole k
  let e := initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell
  let x := fun i => y (e i)
  let lo := initialWordAtomLower b.val (fun v => ∏ i, cellLo ⟨v, i⟩)
  let hi := initialWordAtomUpper b.val (fun v => ∏ i, cellHi ⟨v, i⟩)
  obtain ⟨hb, hp⟩ := (mem_wordCharacterEvent _ _ _ _ y).mp hy
  rw [wordCopyPrimePrior] at hp
  have hx : (∏ i, primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) (e i)) (x i)) ≠ 0 := by
    change (∏ i, (fun j => primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) j) (y j)) (e i)) ≠ 0
    have he := e.prod_comp (fun j => primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) j) (y j))
    intro hz
    exact hp (he.symm.trans hz)
  have hr : ∀ s ∈ initialWordBinRanges role b.val,
      s.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)) := by
    have h := (initialWordBinRanges_iff_bin role m nc (characterCellSize r f) cell P hP
      τ b y (hbin y hp).1 (hbin y hp).2).mpr hb
    exact h
  have hr' : ∀ s ∈ atomIntervalRanges role lo hi 0,
      s.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)) :=
    (initialWordPrior_atomIntervals_equiv role (m + 1) nc b.val
      (characterCellSize r f) cell P Q R cellLo cellHi hcell x hx).mpr hr
  have herr := character_word_interval_errors b.val c hc T a
    (characterFillerTarget logX Δ b.val T a)
    (fun v => ∏ i, cellLo ⟨v, i⟩) (fun v => ∏ i, cellHi ⟨v, i⟩) hlo hhi
  have hw := character_initial_product_window k logX Δ b.val c T a lo hi herr.1 herr.2
    (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)) hr'
  change (scheduleAtomTotal role ⟨0, fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)⟩ : ℝ) /
    Real.exp logX ∈ Set.Icc (Real.exp (Δ - C)) (Real.exp (Δ + C)) at hw
  have ht := initial_atom_total role
    (fun v : CharacterRole k => initialWordSize (m + 1) (characterCellSize r f) v.2)
    (fun i => (x i : ℕ))
  rw [ht] at hw
  have hprod : (∏ i, (x i : ℕ)) = ∏ j, (y j : ℕ) := e.prod_comp (fun j => (y j : ℕ))
  simpa only [hprod, Nat.cast_prod] using hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterTargetRanges.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem characterPivotTarget_sum (k : ℕ) (J : ℝ) (a Δ : Fin k → ℝ) :
    (∑ j, characterPivotTarget k J a Δ j) = (pivotTargets k J a Δ).sum := by
  let v := pivotTargets k J a Δ
  have hlen : v.length = k := by simp [v, pivotTargets, backwardTargets_length, pivotCoefficients]
  have hlist : List.ofFn (fun j : Fin k => characterPivotTarget k J a Δ j) = v := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  rw [← List.sum_ofFn, hlist]

theorem character_constructed_target_ranges (k : ℕ) (hk : 0 < k) (J τ Δ₀ : ℝ)
    (a : Fin k → Bool → ℝ) (Δ : Fin k → ℝ)
    (hτ : 0 < τ) (hJlo : τ / 2 ≤ J) (hJhi : J ≤ 4 * τ)
    (ha : ∀ j, 0 ≤ a j false + a j true ∧ a j false + a j true ≤ 4 * τ)
    (hΔ : ∀ j, 0 ≤ Δ j ∧ Δ j ≤ (2 : ℝ) ^ j.val * τ / 4)
    (hΔ₀ : 0 ≤ Δ₀ ∧ Δ₀ ≤ τ / 4) :
    let TP := characterPivotTarget k J (fun j => a j false + a j true) Δ
    let TF := characterFillerTarget (1000 * (4 : ℝ) ^ k * τ) Δ₀ J TP a
    ∀ j : Option (Fin k), (2 : ℝ) ^ (k - 1) * τ / 4 ≤ j.elim TF TP ∧
      j.elim TF TP ≤ 600 * (4 : ℝ) ^ k * τ := by
  intro TP TF j
  have ht := pivotTargets_bounds k hk J τ (fun j => a j false + a j true) Δ
    hτ hJlo hJhi ha hΔ
  cases j with
  | some j =>
    have hm : TP j ∈ pivotTargets k J (fun j => a j false + a j true) Δ := List.getElem_mem _
    have hb := ht.2.2 _ hm
    exact ⟨hb.1, hb.2.trans (by
      nlinarith only [show 0 ≤ (4 : ℝ) ^ k * τ by positivity])⟩
  | none =>
    have hf := constructed_fillerTarget_bounds k hk J τ Δ₀ (fun j => a j false + a j true) Δ
      hτ hJlo hJhi ha hΔ hΔ₀
    have he : TF = fillerTarget k τ Δ₀ J (∑ j, (a j false + a j true))
        (pivotTargets k J (fun j => a j false + a j true) Δ).sum := by
      change characterFillerTarget _ _ _ _ _ = _
      unfold characterFillerTarget fillerTarget
      rw [characterPivotTarget_sum]
      ring
    rw [← he] at hf
    change (2 : ℝ) ^ k * τ ≤ TF ∧ TF ≤ 501 * (4 : ℝ) ^ k * τ at hf
    change (2 : ℝ) ^ (k - 1) * τ / 4 ≤ TF ∧ TF ≤ 600 * (4 : ℝ) ^ k * τ
    have hp : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    constructor
    · have hh := mul_le_mul_of_nonneg_right hp hτ.le
      have hn : 0 ≤ (2 : ℝ) ^ k * τ := by positivity
      nlinarith only [hh, hn, hf.1]
    · exact hf.2.trans (by
        nlinarith only [show 0 ≤ (4 : ℝ) ^ k * τ by positivity])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterScheduledInitial.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem character_initial_scheduled_amplitude (k m nc : ℕ) (r : Fin k → ℕ) (f : ℕ)
    (cell : (Σ v, Fin (characterCellSize r f v)) ≃ Fin nc)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (m + 1) → Finset ℕ) (R : Fin nc → Finset ℕ)
    (cellLo cellHi : (Σ v, Fin (characterCellSize r f v)) → ℕ)
    (hcell : ∀ i q, q ∈ R (cell i) → cellLo i ≤ q ∧ q ≤ cellHi i)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (pivot : ℕ → (Σ v, Fin (characterSize m r f v)))
    (center : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ))
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v)
    (logX Δ τ c : ℝ) (hc : 1 ≤ c) (T : Fin k → ℝ) (a : Fin k → Bool → ℝ)
    (V cap : ℕ → ℕ) (b : Fin (⌊4 * τ⌋₊ + 1))
    (hlo : ∀ v, Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) - c) ≤ ∏ i, cellLo ⟨v, i⟩)
    (hhi : ∀ v, (∏ i, cellHi ⟨v, i⟩ : ℕ) ≤ Real.exp (characterLogCenter b.val T a
      (characterFillerTarget logX Δ b.val T a) (true, some v) + c))
    (hbin : ∀ y : Fin (((m + 1) + nc) + ((m + 1) + nc)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (m + 1) nc).symm y).2.1 i : ℝ)) ≤ 4 * τ) :
    let lo := initialWordAtomLower b.val (fun v => ∏ i, cellLo ⟨v, i⟩)
    let hi := initialWordAtomUpper b.val (fun v => ∏ i, cellHi ⟨v, i⟩)
    let C := (Fintype.card (CharacterRole k) : ℝ) * c
    let χ₀ := signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ
    scheduledConstituentAmplitude (characterRole k) (characterSize m r f) χ₀
      (fun i => primeGaussMultiplier (χ₀ i)) pivot P hP
      (characterFullPrimeCells m r f Q (fun v i => R (cell ⟨v, i⟩))) lo hi V cap
      (scheduleFourierLeaf (characterRole k) ψ (Real.exp logX)
        (Real.exp (Δ - C)) (Real.exp (Δ + C))) center 0 =
    wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) χ center ψ (Real.exp logX) (V 0)
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b := by
  have hh := character_initial_amplitude k m nc r f cell P hP Q R cellLo cellHi hcell
    χ hχ pivot center ψ heven logX Δ τ c hc T a (V 0) V cap b hlo hhi hbin
  have hQ : (fun i => Fin.append (Fin.append Q R) (Fin.append Q R)
      (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i)) =
      characterFullPrimeCells m r f Q (fun v i => R (cell ⟨v, i⟩)) := by
    funext i
    have he := characterFullPrimeCells_source m nc r f cell Q
      (fun v j => R (cell ⟨v, j⟩)) i
    simpa only [cell.apply_symm_apply] using he
  have hχ₀ : (fun i : Σ v, Fin (characterSize m r f v) => wordCopyCharacter (m + 1) nc χ
      (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i)) =
      signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ := by
    funext i
    exact initialWordTupleEquiv_character (m + 1) nc (characterCellSize r f) cell χ i
  have hκ : (fun i : Σ v, Fin (characterSize m r f v) => primeGaussMultiplier (wordCopyCharacter (m + 1) nc χ
      (initialWordTupleEquiv (m + 1) nc (characterCellSize r f) cell i))) =
      (fun i => primeGaussMultiplier
        (signedAtomCharacter (initialWordSize (m + 1) (characterCellSize r f)) χ i)) := by
    funext i
    exact congrArg primeGaussMultiplier (congrFun hχ₀ i)
  dsimp only at hh
  dsimp only
  unfold scheduledConstituentAmplitude
  apply Eq.trans ?_ hh
  congr 1
  · exact hχ₀.symm
  · exact hκ.symm
  · exact hQ.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterDiskGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric

theorem character_L_contour_disk_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (t : ℝ) (z : ℂ),
      z ∈ closedBall (characterZeroCenter t) (11 / 4 : ℝ) →
      ‖χ.L z‖ ≤ C * (χ.modulus : ℝ) ^ 4 * (9 + |t|) *
        Real.exp (Real.pi * (|t| + 3)) := by
  obtain ⟨C, hC, hbound⟩ := character_L_contour_strip_growth
  refine ⟨C, hC, ?_⟩
  intro χ t z hz
  have hn : ‖z - characterZeroCenter t‖ ≤ 11 / 4 := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hr := (abs_re_le_norm (z - characterZeroCenter t)).trans hn
  have hi := (abs_im_le_norm (z - characterZeroCenter t)).trans hn
  simp only [sub_re, sub_im, characterZeroCenter] at hr hi
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_one, mul_zero, add_zero, sub_zero] at hr hi
  norm_num at hr hi
  have hre : -(3 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 5 := by
    have hh := abs_le.mp hr
    constructor <;> linarith
  have him : |z.im| ≤ |t| + 3 := by
    calc
      |z.im| = |(z.im - t) + t| := by congr 1; ring
      _ ≤ |z.im - t| + |t| := abs_add_le _ _
      _ ≤ |t| + 3 := by linarith
  apply (hbound χ z hre.1 hre.2).trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him (by positivity))
  · positivity
  · positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterPrimeMean.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def primitiveCharacterPolynomial (F : Finset PrimitiveComplexCharacter)
    (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ) (a : ℕ) : ℂ :=
  c₀ + ∑ ρ ∈ F, c ρ * ρ.character (a : ZMod ρ.modulus)

 theorem principal_modulus_one_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 := by
  have hn : IsUnit (n : ZMod 1) := by
    rw [Subsingleton.elim (n : ZMod 1) 1]
    exact isUnit_one
  exact MulChar.one_apply hn

 theorem primitiveCharacterPolynomial_norm (F : Finset PrimitiveComplexCharacter)
    (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ) (B : ℝ)
    (hc₀ : ‖c₀‖ ≤ B) (hc : ∀ ρ ∈ F, ‖c ρ‖ ≤ B) (a : ℕ) :
    ‖primitiveCharacterPolynomial F c c₀ a‖ ≤ B * (1 + F.card) := by
  calc
    _ ≤ ‖c₀‖ + ∑ ρ ∈ F, ‖c ρ * ρ.character (a : ZMod ρ.modulus)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ B + ∑ _ρ ∈ F, B := by
      apply add_le_add hc₀
      apply Finset.sum_le_sum
      intro ρ hρ
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ρ.character.norm_le_one _)).trans (hc ρ hρ)
    _ = _ := by simp; ring

 theorem character_smooth_mean_identity (F : Finset PrimitiveComplexCharacter)
    (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ) (X : ℝ) (hX : 0 < X) :
    c₀ * smoothMangoldtMean 1 1 X +
      ∑ ρ ∈ F, c ρ * smoothMangoldtMean ρ.modulus ρ.character X =
      ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt a : ℂ) *
        primitiveCharacterPolynomial F c c₀ a * primeMeanTest (a / X) := by
  simp_rw [smoothMangoldtMean_eq_sum _ _ X hX, principal_modulus_one_apply, mul_one]
  unfold primitiveCharacterPolynomial
  simp_rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    ring
  · apply Finset.sum_congr rfl
    intro ρ hρ
    apply Finset.sum_congr rfl
    intro a ha
    ring

 theorem character_prime_power_error (F : Finset PrimitiveComplexCharacter)
    (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ) (X B : ℝ) (hX : 1 ≤ X)
    (hB : 0 ≤ B) (hc₀ : ‖c₀‖ ≤ B) (hc : ∀ ρ ∈ F, ‖c ρ‖ ≤ B) :
    ‖c₀ * smoothMangoldtMean 1 1 X +
      ∑ ρ ∈ F, c ρ * smoothMangoldtMean ρ.modulus ρ.character X -
      smoothPrimeSum (primitiveCharacterPolynomial F c c₀) X‖ ≤
      (B * (1 + F.card)) * (2 * Real.sqrt X * Real.log X) := by
  rw [character_smooth_mean_identity F c c₀ X (by linarith)]
  exact smooth_mangoldt_prime_error _ X _ hX (by positivity)
    (fun a _ => primitiveCharacterPolynomial_norm F c c₀ B hc₀ hc a)

 theorem character_prime_power_error_of_conductor (F : Finset PrimitiveComplexCharacter)
    (c : PrimitiveComplexCharacter → ℂ) (c₀ : ℂ) (X B : ℝ) (hX : 1 ≤ X)
    (hB : 0 ≤ B) (hc₀ : ‖c₀‖ ≤ B) (hc : ∀ ρ ∈ F, ‖c ρ‖ ≤ B)
    (Q : ℕ) (hQ : ∀ ρ ∈ F, ρ.modulus ≤ Q) :
    ‖c₀ * smoothMangoldtMean 1 1 X +
      ∑ ρ ∈ F, c ρ * smoothMangoldtMean ρ.modulus ρ.character X -
      smoothPrimeSum (primitiveCharacterPolynomial F c c₀) X‖ ≤
      (B * (1 + (Q : ℝ) ^ 2)) * (2 * Real.sqrt X * Real.log X) := by
  apply (character_prime_power_error F c c₀ X B hX hB hc₀ hc).trans
  have hcard : (F.card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    exact_mod_cast primitive_character_family_card F Q hQ
  gcongr
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.log_nonneg hX)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparsePrimeIdentity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

 theorem supported_prime_coprime {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (X : ℝ) (hX : 0 < X) (hp : ∀ i, (p i : ℝ) ≤ X / 2)
    (q : ℕ) (hq : q.Prime) (ht : primeMeanTest (q / X) ≠ 0) :
    q.Coprime (∏ i, p i) := by
  have hmem : (q : ℝ) / X ∈ Set.Icc (5 / 8 : ℝ) (7 / 8) := by
    by_contra h
    exact ht (primeMeanTest_zero_outside _ h)
  have hqX := (le_div_iff₀ hX).mp hmem.1
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  apply (Nat.coprime_primes hq (Fact.out : (p i).Prime)).mpr
  intro he
  have hh := hp i
  rw [← he] at hh
  linarith

 theorem sparsePrimeSum_identity {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ)
    (X : ℝ) (hX : 0 < X) (hp : ∀ i, (p i : ℝ) ≤ X / 2) :
    let E := fun i => largeTransformSpectrum (normalizedResidueTransform (S i))
    smoothPrimeSum (primitiveCharacterPolynomial
      (sparsePrimitiveSupport p E (17 / 20) K).eraseNone
      (fun ρ => sparsePrimitiveCoefficient p E (17 / 20) K (some ρ))
      (sparsePrimitiveCoefficient p E (17 / 20) K none)) X =
    ((∑ q ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
      Real.log q * sparseSubsetWeight p S K (fun i => (q : ZMod (p i))) *
        primeMeanTest (q / X) : ℝ) : ℂ) := by
  intro E
  simp only [smoothPrimeSum, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases ht : primeMeanTest (q / X) = 0
  · simp only [ht, Complex.ofReal_zero, mul_zero]
  · have hh := sparseWeight_integer_expansion p hc E (17 / 20) K q
      (supported_prime_coprime p X hX hp q (Finset.mem_filter.mp hq).2 ht)
    have hw := sparseSubsetWeight_complex p S K (fun i => (q : ZMod (p i)))
    change (sparseSubsetWeight p S K (fun i => (q : ZMod (p i))) : ℂ) =
      elementaryTruncation (fun i => sparseAdditiveKernel (E i) (17 / 20) (q : ZMod (p i))) K ^ 2 at hw
    rw [hw, hh]
    rfl

end Ostmann

end OAI

end
