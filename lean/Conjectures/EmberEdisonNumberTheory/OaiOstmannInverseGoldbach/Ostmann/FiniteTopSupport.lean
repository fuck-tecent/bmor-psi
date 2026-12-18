import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArrangementTreeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CenteredProjectionPairing
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ArrangementBulkComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem arrangement_tree_bulk_comparison {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : MixedFourierBound g ε)
    (n m : ℕ) (hm : 0 < m)
    (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (hgood : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex (n + 2)))
    (D₁ D₂ : (ZMod p)ˣ) {K₁ K₂ : (ZMod p)ˣ}
    (T₁ : RationalTreeData (ZMod p)ˣ (n + 2) K₁)
    (T₂ : RationalTreeData (ZMod p)ˣ (n + 2) K₂)
    (XL₁ XR₁ XL₂ XR₂ : (ZMod p)ˣ) (c₁ c₂ : TreeLeafTuple Bool (n + 2))
    (cL cR : TreeLeafIndex n → Bool)
    (hconj : ∀ q, quartetBlockEquiv Bool n c₁ q = ((cL q, !(cL q)), (cR q, !(cR q)))) :
    ‖bulkPairCorrelation e
      (indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁)
      (indexedRationalAmplitude g D₂ T₂ XL₂ XR₂ c₂)‖ ^ 2 ≤
      (3 : ℝ) ^ (2 ^ (n + 2)) * ((2 : ℝ) ^ (2 ^ n - 1) * (quartetLocalMeanError p ε *
        (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4) ^ (2 ^ n - 1))) := by
  apply arrangement_uniform_norm_sq_le hm e
  simpa only [pairedPartitionCorrelation_fintype] using
    (arrangement_tree_comparison hp g hg henergy ε hε hflat n m hm e hgood
      D₁ D₂ T₁ T₂ XL₁ XR₁ XL₂ XR₂ c₁ c₂ cL cR hconj)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ResidueBlockEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem residue_block_energy {p : ℕ} [NeZero p]
    (a : ℂ) (row col : ZMod p → ℂ) (C : (ZMod p → ℂ) → ZMod p → ℂ)
    (s d r : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hgap : d + 1 / 20 ≤ s)
    (ha : ‖a‖ ≤ s) (hrow : residueVectorNorm row ≤ r)
    (hcol : residueVectorNorm col ≤ r)
    (hC : ∀ f, residueVectorNorm (C f) ≤ d * residueVectorNorm f)
    (z : ℂ) (f : ZMod p → ℂ) :
    ‖a * z + ∑ x, conj (row x) * f x‖ ^ 2 +
      residueVectorNorm (fun x => z * col x + C f x) ^ 2 ≤
      (s + 20 * r ^ 2) ^ 2 * (‖z‖ ^ 2 + residueVectorNorm f ^ 2) := by
  have hleft : ‖a * z + ∑ x, conj (row x) * f x‖ ≤
      s * ‖z‖ + r * residueVectorNorm f := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      ((residueVectorNorm_inner_le row f).trans
        (mul_le_mul_of_nonneg_right hrow (residueVectorNorm_nonneg _)))
  have hright : residueVectorNorm (fun x => z * col x + C f x) ≤
      r * ‖z‖ + d * residueVectorNorm f := by
    apply (residueVectorNorm_add_le _ _).trans
    rw [residueVectorNorm_smul]
    exact add_le_add (by nlinarith only [mul_le_mul_of_nonneg_left hcol (norm_nonneg z)]) (hC f)
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hleft 2)
    (pow_le_pow_left₀ (residueVectorNorm_nonneg _) hright 2)).trans
  exact symmetric_block_energy s d r ‖z‖ (residueVectorNorm f) hs hd hgap

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicRepeatRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical


theorem harmonic_repeat_removal (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (Q : Fin n → Finset ℕ) (S : Finset (Fin n → P))
    (χ : Fin n → ∀ p : ℕ, DirichletCharacter ℂ p)
    (hχ : ∀ i p, p ∈ P → χ i p ≠ 1) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X H R D : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p ∈ P, H * R < p)
    (hupper : ∀ x ∈ S, (∏ i, (x i : ℝ)) ≤ X * R)
    (hlower : ∀ x ∈ S, X * Real.exp D ≤ ∏ i, (x i : ℝ)) :
    let μ := fun i => primeSubsetPrior P (Q i)
    let F := fun x : Fin n → P => characterTupleSum (fun i => (x i : ℕ)) χ t ψ X
    ‖(∑ x ∈ S, (productPrior μ x : ℂ) * F x) -
      ∑ x ∈ S.filter Function.Injective, (productPrior μ x : ℂ) * F x‖ ≤
      Real.sqrt X * (‖𝓕 ψ 0‖ * (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2)) := by
  intro μ F
  let T := S.filter (fun x => ¬Function.Injective x)
  let E := T.filter (fun x => x ∈ allMultipleTuples P n)
  have hES : E ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hET : E ⊆ T := Finset.filter_subset _ _
  have hEA : E ⊆ allMultipleTuples P n := fun _ hx => (Finset.mem_filter.mp hx).2
  have hzero (x : Fin n → P) (hx : x ∈ T) (hne : x ∉ E) : F x = 0 := by
    have hxS := (Finset.mem_filter.mp hx).1
    have hn := (Finset.mem_filter.mp hx).2
    have hm : x ∉ allMultipleTuples P n := fun hm => hne (Finset.mem_filter.mpr ⟨hx, hm⟩)
    obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hn
    obtain ⟨k, hk⟩ := exists_singleton_of_not_allMultiple x hm
    exact repeated_tuple_singleton_zero (fun l => (x l : ℕ)) (fun l => hP _ (x l).property)
      χ t ψ X H R hX hR hsupp (fun l => hsmall _ (x l).property) (hupper x hxS)
      i j hij (congrArg Subtype.val heq) k
      (fun l hl => hk l (Subtype.ext hl)) (hχ k _ (x k).property)
  have hsums : (∑ x ∈ S, (productPrior μ x : ℂ) * F x) -
      ∑ x ∈ S.filter Function.Injective, (productPrior μ x : ℂ) * F x =
      ∑ x ∈ E, (productPrior μ x : ℂ) * F x := by
    have hs := Finset.sum_filter_add_sum_filter_not S Function.Injective
      (fun x => (productPrior μ x : ℂ) * F x)
    have he : (∑ x ∈ E, (productPrior μ x : ℂ) * F x) =
        ∑ x ∈ T, (productPrior μ x : ℂ) * F x :=
      Finset.sum_subset hET (fun x hx hne => by rw [hzero x hx hne, mul_zero])
    rw [he, ← hs]
    ring
  rw [hsums]
  apply harmonic_repeated_gap_bound P hP n Q E hEA X D ‖𝓕 ψ 0‖ hX (norm_nonneg _)
    (fun x hx => hlower x (hES hx)) F
  intro x hx
  have hxT := hET hx
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp (Finset.mem_filter.mp hxT).2
  exact repeated_tuple_sum_bound (fun l => (x l : ℕ)) (fun l => hP _ (x l).property)
    χ t ψ X H R hX hR hsupp (fun l => hsmall _ (x l).property) (hupper x (hES hx))
    i j hij (congrArg Subtype.val heq)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordCharacterRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators FourierTransform SchwartzMap Classical

noncomputable def wordCharacterEvent {A B : Type*} [Fintype A] {k m : ℕ}
    (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ) (bin : (Fin k → A) → B) (b : B) :
    Finset (Fin ((k + m) + (k + m)) → A) :=
  Finset.univ.filter (fun x =>
    (bin ((wordCopyEquiv A k m).symm x).1.1 = b ∧
      bin ((wordCopyEquiv A k m).symm x).2.1 = b) ∧
    productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x ≠ 0)

theorem wordCharacterMean_eq_event_sum {A B : Type*} [Fintype A] {k m : ℕ}
    (v : A → ℕ) (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (bin : (Fin k → A) → B) (b : B) :
    wordCharacterMean v μ ν χ t ψ X bin b =
      ∑ x ∈ wordCharacterEvent μ ν bin b,
        (productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x : ℂ) *
          characterTupleSum (v ∘ x) (wordCopyCharacter k m χ) t ψ X := by
  unfold wordCharacterMean wordCharacterEvent
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hb : bin ((wordCopyEquiv A k m).symm x).1.1 = b ∧
      bin ((wordCopyEquiv A k m).symm x).2.1 = b
  · by_cases hw : productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x = 0
    · simp [hw]
    · simp [hb, hw]
  · simp [hb]

noncomputable def injectiveWordCharacterMean {A B : Type*} [Fintype A] {k m : ℕ}
    (v : A → ℕ) (μ : Fin k → A → ℝ) (ν : Fin m → A → ℝ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (bin : (Fin k → A) → B) (b : B) : ℂ :=
  ∑ x ∈ (wordCharacterEvent μ ν bin b).filter Function.Injective,
    (productPrior (Fin.append (Fin.append μ ν) (Fin.append μ ν)) x : ℂ) *
      characterTupleSum (v ∘ x) (wordCopyCharacter k m χ) t ψ X

theorem wordCopyPrimePrior {k m : ℕ} (P : Finset ℕ)
    (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ) :
    Fin.append (Fin.append (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)))
      (Fin.append (fun i => primeSubsetPrior P (Q i)) (fun j => primeSubsetPrior P (R j))) =
      fun i => primeSubsetPrior P (Fin.append (Fin.append Q R) (Fin.append Q R) i) := by
  have h₁ := map_fin_append (primeSubsetPrior P) Q R
  have h₂ := map_fin_append (primeSubsetPrior P) (Fin.append Q R) (Fin.append Q R)
  rw [← h₁] at h₂
  exact h₂

theorem word_character_repeat_removal {B : Type*} {k m : ℕ}
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (t : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ)) (X H U D : ℝ)
    (hX : 0 < X) (hU : 0 < U)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p ∈ P, H * U < p)
    (bin : (Fin k → P) → B) (b : B)
    (hupper : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, (∏ i, (x i : ℝ)) ≤ X * U)
    (hlower : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, X * Real.exp D ≤ ∏ i, (x i : ℝ)) :
    let μ := fun i => primeSubsetPrior P (Q i)
    let ν := fun j => primeSubsetPrior P (R j)
    ‖wordCharacterMean Subtype.val μ ν χ t ψ X bin b -
      injectiveWordCharacterMean Subtype.val μ ν χ t ψ X bin b‖ ≤
      Real.sqrt X * (‖𝓕 ψ 0‖ *
        (∏ i, (∑ p ∈ Fin.append (Fin.append Q R) (Fin.append Q R) i, (p : ℝ)⁻¹)⁻¹) *
        (((k + m) + (k + m) : ℕ) : ℝ) ^ ((k + m) + (k + m)) *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2)) := by
  intro μ ν
  rw [wordCharacterMean_eq_event_sum]
  unfold injectiveWordCharacterMean
  rw [wordCopyPrimePrior]
  have hr := harmonic_repeat_removal P hP _ (Fin.append (Fin.append Q R) (Fin.append Q R))
    (wordCharacterEvent μ ν bin b) (wordCopyCharacter k m χ)
    (fun i p hp => wordCopyCharacter_ne_one χ p (hχ p hp) i)
    t ψ X H U D hX hU hsupp hsmall hupper hlower
  convert hr using 1
  congr 2
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_filter]
  · intro x _
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledActiveCharacters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem copyScheduleRole_origin_outside {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (v : CopyScheduleVertex I n) (hv : role (copyScheduleOrigin n v) = .outside) :
    copyScheduleRole role n v = .outside := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rcases v with ⟨b, v⟩ | v
    · change (copyScheduleRole role n v).afterCopy b = .outside
      have h := ih v hv
      rw [h]
      rfl
    · exact ih v hv

theorem copyScheduleH_origin_not_outside {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (h : CopyScheduleH role n) : role (copyScheduleOrigin n h.val) ≠ .outside := by
  intro he
  have hh := h.property.2
  rw [copyScheduleRole_origin_outside role n h.val he] at hh
  cases hh

theorem scheduled_active_characters_invariant {I : Type*}
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χ₀ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (hχ : ∀ i, role i ≠ .outside → χ i = χ₀)
    (n : ℕ) (e : Equiv.Perm (CopyScheduleH role n)) (h : CopyScheduleH role n) :
    χ (copyScheduleOrigin n (e h).val) = χ (copyScheduleOrigin n h.val) := by
  rw [hχ _ (copyScheduleH_origin_not_outside role n (e h)),
    hχ _ (copyScheduleH_origin_not_outside role n h)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ActiveNonbulkCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


def survivorTrace {I : Type*} : (n : ℕ) → CopyScheduleVertex I n → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, .inl (b, i) => Fin.snoc (survivorTrace n i) b
  | n + 1, .inr i => Fin.snoc (survivorTrace n i) false

theorem survivorTrace_origin_injective {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (i j : CopyScheduleVertex I n)
    (hi : CopyScheduleSurvives role n i) (hj : CopyScheduleSurvives role n j)
    (ht : survivorTrace n i = survivorTrace n j)
    (ho : copyScheduleOrigin n i = copyScheduleOrigin n j) : i = j := by
  induction n with
  | zero => exact ho
  | succ n ih =>
    cases i with
    | inl ib =>
      rcases ib with ⟨b, i⟩
      cases j with
      | inl jb =>
        rcases jb with ⟨c, j⟩
        have ht' : survivorTrace n i = survivorTrace n j := by
          funext t
          simpa only [survivorTrace, Fin.snoc_castSucc] using congrFun ht t.castSucc
        have hbc : b = c := by
          simpa only [survivorTrace, Fin.snoc_last] using congrFun ht (Fin.last n)
        have hij := ih i j hi.1 hj.1 ht' ho
        subst j
        subst c
        rfl
      | inr j =>
        have ht' : survivorTrace n i = survivorTrace n j := by
          funext t
          simpa only [survivorTrace, Fin.snoc_castSucc] using congrFun ht t.castSucc
        have hij := ih i j hi.1 hj.1 ht' ho
        subst j
        exact False.elim (Bool.noConfusion (hi.2.symm.trans hj.2.1))
    | inr i =>
      cases j with
      | inl jb =>
        rcases jb with ⟨b, j⟩
        have ht' : survivorTrace n i = survivorTrace n j := by
          funext t
          simpa only [survivorTrace, Fin.snoc_castSucc] using congrFun ht t.castSucc
        have hij := ih i j hi.1 hj.1 ht' ho
        subst j
        exact False.elim (Bool.noConfusion (hj.2.symm.trans hi.2.1))
      | inr j =>
        have ht' : survivorTrace n i = survivorTrace n j := by
          funext t
          simpa only [survivorTrace, Fin.snoc_castSucc] using congrFun ht t.castSucc
        have hij := ih i j hi.1 hj.1 ht' ho
        subst j
        rfl

theorem copyScheduleRole_origin_word {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (i : CopyScheduleVertex I n) (hi : role (copyScheduleOrigin n i) = .word) :
    copyScheduleRole role n i = .word := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rcases i with ⟨b, i⟩ | i
    · change (copyScheduleRole role n i).afterCopy b = .word
      rw [ih i hi]
      rfl
    · exact ih i hi

theorem scheduledNonbulkH_card_active {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (ScheduledNonbulkH role n) ≤
      2 ^ n * Fintype.card {i : I // role i ≠ .word ∧ role i ≠ .outside} := by
  let code : ScheduledNonbulkH role n →
      (Fin n → Bool) × {i : I // role i ≠ .word ∧ role i ≠ .outside} :=
    fun h => (survivorTrace n h.val.val, ⟨copyScheduleOrigin n h.val.val, by
      constructor
      · intro hw
        exact h.property (copyScheduleRole_origin_word role n h.val.val hw)
      · exact copyScheduleH_origin_not_outside role n h.val⟩)
  have hc : Function.Injective code := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    exact survivorTrace_origin_injective role n i.val.val j.val.val i.val.property.1
      j.val.property.1 (congrArg Prod.fst h)
      (congrArg (fun z => z.2.val) h)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    using Fintype.card_le_of_injective code hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantCoprimeIntervals.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def giantPrimes (u v : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊).filter Nat.Prime

theorem complexPrimeInterval_primeSum (u v : ℝ) (f : ℝ → ℂ) :
    complexPrimeInterval 1 0 u v f =
      ∑ p ∈ giantPrimes u v, ((p : ℝ)⁻¹ : ℂ) * f (Real.log p) := by
  simp only [complexPrimeInterval, giantPrimes, Finset.sum_filter, Nat.modEq_one, and_true]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp only [hp, ite_true, ite_false, mul_comm]

theorem reciprocalPrimeInterval_primeSum (u v : ℝ) :
    reciprocalPrimeInterval 1 0 (Real.exp u) (Real.exp v) =
      ∑ p ∈ giantPrimes u v, (p : ℝ)⁻¹ := by
  simp only [reciprocalPrimeInterval, giantPrimes, Finset.sum_filter, Nat.modEq_one, and_true]

theorem prime_pair_naturalSum (u v r s : ℝ) (F : ℕ → ℕ → ℂ) :
    complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v
      (fun x => F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) =
      ∑ q ∈ giantPrimes r s, ((q : ℝ)⁻¹ : ℂ) *
        ∑ p ∈ giantPrimes u v, ((p : ℝ)⁻¹ : ℂ) * F p q := by
  rw [complexPrimeInterval_primeSum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
  rw [Real.exp_log hq0, Nat.floor_natCast, complexPrimeInterval_primeSum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  rw [Real.exp_log hp0, Nat.floor_natCast]

theorem mixed_pair_naturalSum (u v r s J : ℝ) (F : ℕ → ℕ → ℂ) :
    complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J
      (fun x => F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) =
      ∑ q ∈ giantPrimes r s, ((q : ℝ)⁻¹ : ℂ) *
        ∑ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, (Real.exp (-J) : ℂ) * F p q := by
  rw [complexPrimeInterval_primeSum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
  rw [Real.exp_log hq0, Nat.floor_natCast]
  congr 1
  unfold complexIntegerInterval integerResidueAtom
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < p := by
    have h := (Finset.mem_Ioc.mp hp).1
    have hpNat : 0 < p := Nat.zero_le _ |>.trans_lt h
    exact_mod_cast hpNat
  dsimp only
  rw [Real.exp_log hp0, Nat.floor_natCast]
  simp only [Nat.modEq_one, ite_true, mul_comm]

theorem prime_pair_coprime_removal (u v r s : ℝ) (F : ℕ → ℕ → ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ p ∈ giantPrimes u v, ∀ q ∈ giantPrimes r s, ‖F p q‖ ≤ K) :
    ‖complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
        if (⌊Real.exp x⌋₊).Coprime ⌊Real.exp y⌋₊ then F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ else 0)) -
      complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
        F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊))‖ ≤
      K * Real.exp (-u) * reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp s) := by
  rw [prime_pair_naturalSum u v r s (fun p q => if p.Coprime q then F p q else 0),
    prime_pair_naturalSum u v r s F, reciprocalPrimeInterval_primeSum]
  simp only [← Complex.ofReal_inv]
  apply weighted_prime_coprime_removal
    (giantPrimes u v) (giantPrimes r s) (fun p => (p : ℝ)⁻¹) (fun q => (q : ℝ)⁻¹)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun _ hq => (Finset.mem_filter.mp hq).2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) _ (Real.exp_pos _).le _ F K hK hF
  intro p hp
  have hpI := (Finset.mem_filter.mp hp).1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  rw [← Real.exp_log hp0, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg (log_mem_of_mem_exp_interval hpI).1.le)

theorem mixed_pair_coprime_removal (u v r s J : ℝ) (F : ℕ → ℕ → ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
      ∀ q ∈ giantPrimes r s, ‖F p q‖ ≤ K) :
    ‖complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
        if (⌊Real.exp x⌋₊).Coprime ⌊Real.exp y⌋₊ then F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ else 0)) -
      complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
        F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊))‖ ≤
      K * Real.exp (v - J) * Real.exp (-r) *
        reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp s) := by
  rw [mixed_pair_naturalSum u v r s J (fun p q => if p.Coprime q then F p q else 0),
    mixed_pair_naturalSum u v r s J F, reciprocalPrimeInterval_primeSum]
  simp only [← Complex.ofReal_inv]
  refine (weighted_integer_prime_coprime_removal
    (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊) (giantPrimes r s)
    (fun _ => Real.exp (-J)) (fun q => (q : ℝ)⁻¹) ⌊Real.exp v⌋₊
    (fun _ hq => (Finset.mem_filter.mp hq).2)
    (fun p hp => Nat.zero_le _ |>.trans_lt (Finset.mem_Ioc.mp hp).1)
    (fun _ hp => (Finset.mem_Ioc.mp hp).2)
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => by positivity)
    _ (Real.exp_pos _).le (fun _ _ => le_rfl) F K hK hF).trans ?_
  have hsum : (∑ q ∈ giantPrimes r s, (q : ℝ)⁻¹ / q) ≤
      Real.exp (-r) * ∑ q ∈ giantPrimes r s, (q : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
    have hi : (q : ℝ)⁻¹ ≤ Real.exp (-r) := by
      rw [← Real.exp_log hq0, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (neg_le_neg (log_mem_of_mem_exp_interval (Finset.mem_filter.mp hq).1).1.le)
    simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (q : ℝ)⁻¹)
  have hN : (⌊Real.exp v⌋₊ : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos _).le
  calc
    _ ≤ K * Real.exp (-J) * Real.exp v *
        (Real.exp (-r) * ∑ q ∈ giantPrimes r s, (q : ℝ)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN (by positivity)) hsum
        (Finset.sum_nonneg fun q _ => by positivity) (by positivity)
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantCoprimeRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical

theorem giant_coprime_error_rate (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ u K : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u →
      K ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      Real.exp 2 * (K * Real.exp (-u)) ≤ Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [weighted_giant_atom_rate C d,
    constant_mul_double_exp_le (Real.exp 2) 1 (13 / 1000) (125 / 10000)
      (Real.exp_pos _).le (by norm_num) (by norm_num) (by norm_num)] with L hL hconst
  intro u K hu hK
  exact (mul_le_mul_of_nonneg_left (hL u K hu hK) (Real.exp_pos _).le).trans
    (by simpa only [one_mul, neg_mul] using hconst)

theorem prime_pair_coprime_removal_rate (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ u v r s K : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u → s ≤ r + 1 → 0 ≤ K →
      K ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ∀ F : ℕ → ℕ → ℂ,
      (∀ p ∈ giantPrimes u v, ∀ q ∈ giantPrimes r s, ‖F p q‖ ≤ K) →
      ‖complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
        if (⌊Real.exp x⌋₊).Coprime ⌊Real.exp y⌋₊ then F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ else 0)) -
        complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v (fun x =>
          F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊))‖ ≤ Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [giant_coprime_error_rate C d] with L hL
  intro u v r s K hu hs hK hbudget F hF
  refine (prime_pair_coprime_removal u v r s F K hK hF).trans (le_trans ?_ (hL u K hu hbudget))
  have hm : reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp s) ≤ Real.exp 2 :=
    (reciprocalPrimeInterval_le_exp 1 0 r s).trans (Real.exp_le_exp.mpr (by linarith))
  calc
    _ ≤ K * Real.exp (-u) * Real.exp 2 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := mul_comm _ _

theorem mixed_pair_coprime_removal_rate (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ u v r s J K : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → v ≤ J + 1 → s ≤ r + 1 → 0 ≤ K →
      K ≤ Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ∀ F : ℕ → ℕ → ℂ,
      (∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, ∀ q ∈ giantPrimes r s, ‖F p q‖ ≤ K) →
      ‖complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
        if (⌊Real.exp x⌋₊).Coprime ⌊Real.exp y⌋₊ then F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊ else 0)) -
        complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J (fun x =>
          F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊))‖ ≤ Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [giant_coprime_error_rate C d] with L hL
  intro u v r s J K hr hv hs hK hbudget F hF
  refine (mixed_pair_coprime_removal u v r s J F K hK hF).trans (le_trans ?_ (hL r K hr hbudget))
  have hm : reciprocalPrimeInterval 1 0 (Real.exp r) (Real.exp s) ≤ Real.exp (s - r) :=
    reciprocalPrimeInterval_le_exp 1 0 r s
  have he : Real.exp (v - J) * Real.exp (s - r) ≤ Real.exp 2 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ K * Real.exp (v - J) * Real.exp (-r) * Real.exp (s - r) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (K * Real.exp (-r)) * (Real.exp (v - J) * Real.exp (s - r)) := by ring
    _ ≤ (K * Real.exp (-r)) * Real.exp 2 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := mul_comm _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatedPhysicalTests.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators FourierTransform SchwartzMap


theorem localTest_bound_of_energy {q : ℕ} [NeZero q] (F : ZMod q → ℂ)
    (hF : ∑ x, ‖F x‖ ^ 2 ≤ (q : ℝ)) (x : ZMod q) :
    ‖F x‖ ≤ Real.sqrt q := by
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (fun y _ => sq_nonneg ‖F y‖) (Finset.mem_univ x)).trans hF


theorem sum_norm_product_le_sqrt_pow {I : Type*} {q : ℕ} [NeZero q]
    (S : Finset I) (F : I → ZMod q → ℂ) (hS : 2 ≤ S.card)
    (hF : ∀ i ∈ S, ∑ x, ‖F i x‖ ^ 2 ≤ (q : ℝ)) :
    (∑ x : ZMod q, ‖∏ i ∈ S, F i x‖) ≤ (Real.sqrt q) ^ S.card := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let R := (S.erase i).erase j
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hR : R.card + 2 = S.card := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega
  have hrest (x : ZMod q) : (∏ l ∈ R, ‖F l x‖) ≤ Real.sqrt q ^ R.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod₀
      (fun l _ => norm_nonneg (F l x)) (fun l hl =>
        localTest_bound_of_energy (F l) (hF l
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))) x)
  have htwo : (∑ x : ZMod q, ‖F i x‖ * ‖F j x‖) ≤ (q : ℝ) := by
    apply (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun x => ‖F i x‖) (fun x => ‖F j x‖)).trans
    calc
      _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul
        (Real.sqrt_le_sqrt (hF i hi)) (Real.sqrt_le_sqrt (hF j hj))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg q)
  calc
    _ = ∑ x : ZMod q, (‖F i x‖ * ‖F j x‖) * ∏ l ∈ R, ‖F l x‖ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_prod, ← Finset.mul_prod_erase S (fun l => ‖F l x‖) hi,
        ← Finset.mul_prod_erase (S.erase i) (fun l => ‖F l x‖) hj']
      ring
    _ ≤ ∑ x : ZMod q, (‖F i x‖ * ‖F j x‖) * Real.sqrt q ^ R.card := by
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hrest x) (by positivity))
    _ = (∑ x : ZMod q, ‖F i x‖ * ‖F j x‖) * Real.sqrt q ^ R.card :=
      (Finset.sum_mul ..).symm
    _ ≤ (q : ℝ) * Real.sqrt q ^ R.card :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = Real.sqrt q ^ 2 * Real.sqrt q ^ R.card := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
    _ = _ := by rw [← pow_add, Nat.add_comm 2, hR]

theorem product_complete_mean_norm_le {I : Type*} {q : ℕ} [NeZero q]
    (S : Finset I) (F : I → ZMod q → ℂ) (hS : 2 ≤ S.card)
    (hF : ∀ i ∈ S, ∑ x, ‖F i x‖ ^ 2 ≤ (q : ℝ)) :
    ‖additiveFourier (fun x => ∏ i ∈ S, F i x) 0‖ ≤
      (q : ℝ)⁻¹ * Real.sqrt q ^ S.card := by
  rw [additiveFourier_apply]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
    norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_norm_product_le_sqrt_pow S F hS hF)) (by positivity)

noncomputable def groupedPhysicalTest {I : Type*} [Fintype I]
    (P : Finset ℕ) (p : I → P) (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (q : P) (x : ZMod (q : ℕ)) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i => p i = q), F i q x

theorem groupedPhysicalTest_product {I : Type*} [Fintype I]
    (P : Finset ℕ) (p : I → P) (F : I → (q : P) → ZMod (q : ℕ) → ℂ) (a : ℤ) :
    (∏ q : P, groupedPhysicalTest P p F q (a : ZMod (q : ℕ))) =
      ∏ i, F i (p i) (a : ZMod (p i : ℕ)) := by
  unfold groupedPhysicalTest
  have he (q : P) :
      (∏ i ∈ Finset.univ.filter (fun i => p i = q), F i q (a : ZMod (q : ℕ))) =
      ∏ i ∈ Finset.univ.filter (fun i => p i = q), F i (p i) (a : ZMod (p i : ℕ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [he]
  exact Finset.prod_fiberwise Finset.univ p _

theorem groupedPhysicalTest_singleton {I : Type*} [Fintype I]
    (P : Finset ℕ) (p : I → P) (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (i : I) (hi : ∀ j, p j = p i → j = i) :
    groupedPhysicalTest P p F (p i) = F i (p i) := by
  have hf : Finset.univ.filter (fun j => p j = p i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hi j, fun h => by rw [h]⟩
  funext x
  simp only [groupedPhysicalTest, hf, Finset.prod_singleton]


noncomputable def physicalTupleSum {I : Type*} [Fintype I]
    (P : Finset ℕ) (p : I → P) (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) : ℂ :=
  ∑' a : ℤ, (∏ i, F i (p i) (a : ZMod (p i : ℕ))) * ψ ((a : ℝ) / X)


theorem physicalTupleSum_singleton_zero {I : Type*} [Fintype I]
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime) (p : I → P)
    (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (i : I) (hi : ∀ j, p j = p i → j = i) (hmean : ∑ x, F i (p i) x = 0)
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (hperiod : H < X / (∏ q : P, (q : ℕ)))
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    physicalTupleSum P p F ψ X = 0 := by
  let q : P → ℕ := fun q => q
  let : NeZero (∏ q : P, (q : ℕ)) :=
    ⟨(Finset.prod_pos (s := Finset.univ) (f := fun q : P => (q : ℕ))
      (fun q _ => (hP q q.property).pos)).ne'⟩
  have hc : Pairwise (fun a b : P => (a : ℕ).Coprime (b : ℕ)) :=
    fun a b hab => (Nat.coprime_primes (hP a a.property) (hP b b.property)).mpr
      (fun h => hab (Subtype.ext h))
  have hz : additiveFourier (tupleCRTFunction q hc (groupedPhysicalTest P p F)) 0 = 0 := by
    rw [tupleCRTFunction_fourier]
    apply Finset.prod_eq_zero (Finset.mem_univ (p i))
    simp only [map_zero, Pi.zero_apply, mul_zero, groupedPhysicalTest_singleton P p F i hi]
    rw [additiveFourier_apply]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, hmean]
  have hs := periodic_poisson_complete_mean (tupleCRTFunction q hc (groupedPhysicalTest P p F))
    ψ X H hX hperiod hsupp
  simp_rw [tupleCRTFunction_intCast, groupedPhysicalTest_product] at hs
  rw [physicalTupleSum, hs, hz, mul_zero]

theorem groupedPhysicalTest_sqrt_product {I : Type*} [Fintype I]
    (P : Finset ℕ) (p : I → P) :
    (∏ q : P, Real.sqrt (q : ℝ) ^ (Finset.univ.filter (fun i => p i = q)).card) =
      Real.sqrt (∏ i, (p i : ℝ)) := by
  have he (q : P) : (∏ i ∈ Finset.univ.filter (fun i => p i = q), Real.sqrt (p i : ℝ)) =
      Real.sqrt (q : ℝ) ^ (Finset.univ.filter (fun i => p i = q)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [← he]
  rw [Finset.prod_fiberwise, Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (p i).val)]


theorem physicalTupleSum_multiple_bound {I : Type*} [Fintype I]
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime) (p : I → P)
    (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (hmultiple : ∀ q : P, 2 ≤ (Finset.univ.filter (fun i => p i = q)).card)
    (henergy : ∀ i, ∑ x, ‖F i (p i) x‖ ^ 2 ≤ (p i : ℝ))
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (hperiod : H < X / (∏ q : P, (q : ℕ)))
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ‖physicalTupleSum P p F ψ X‖ ≤
      X * ‖𝓕 ψ 0‖ * (Real.sqrt (∏ i, (p i : ℝ)) / ∏ q : P, (q : ℝ)) := by
  let q : P → ℕ := fun q => q
  let : NeZero (∏ q : P, (q : ℕ)) :=
    ⟨(Finset.prod_pos (s := Finset.univ) (f := fun q : P => (q : ℕ))
      (fun q _ => (hP q q.property).pos)).ne'⟩
  have hc : Pairwise (fun a b : P => (a : ℕ).Coprime (b : ℕ)) :=
    fun a b hab => (Nat.coprime_primes (hP a a.property) (hP b b.property)).mpr
      (fun h => hab (Subtype.ext h))
  have hlocal (a : P) : ‖additiveFourier (groupedPhysicalTest P p F a) 0‖ ≤
      (a : ℝ)⁻¹ * Real.sqrt (a : ℝ) ^ (Finset.univ.filter (fun i => p i = a)).card := by
    apply product_complete_mean_norm_le _ _ (hmultiple a)
    intro i hi
    have ha := (Finset.mem_filter.mp hi).2
    subst a
    exact henergy i
  have hm : ‖additiveFourier (tupleCRTFunction q hc (groupedPhysicalTest P p F)) 0‖ ≤
      Real.sqrt (∏ i, (p i : ℝ)) / ∏ a : P, (a : ℝ) := by
    rw [tupleCRTFunction_fourier]
    simp only [map_zero, Pi.zero_apply, mul_zero, norm_prod]
    apply (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => hlocal a)).trans_eq
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, groupedPhysicalTest_sqrt_product,
      div_eq_mul_inv, mul_comm]
  have hs := periodic_poisson_complete_mean (tupleCRTFunction q hc (groupedPhysicalTest P p F))
    ψ X H hX hperiod hsupp
  simp_rw [tupleCRTFunction_intCast, groupedPhysicalTest_product] at hs
  rw [physicalTupleSum, hs, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg hX.le (norm_nonneg _))


theorem physicalTupleSum_short_period_bound {I : Type*} [Fintype I]
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (hP : ∀ q ∈ P, q.Prime) (p : I → P) (hp : Function.Surjective p)
    (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (hmean : ∀ i, ∑ x, F i (p i) x = 0)
    (henergy : ∀ i, ∑ x, ‖F i (p i) x‖ ^ 2 ≤ (p i : ℝ))
    (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ) (hX : 0 < X)
    (hperiod : H < X / (∏ q : P, (q : ℕ)))
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) :
    ‖physicalTupleSum P p F ψ X‖ ≤
      X * ‖𝓕 ψ 0‖ * (Real.sqrt (∏ i, (p i : ℝ)) / ∏ q : P, (q : ℝ)) := by
  by_cases hm : ∀ q : P, 2 ≤ (Finset.univ.filter (fun i => p i = q)).card
  · exact physicalTupleSum_multiple_bound P hP p F hm henergy ψ X H hX hperiod hsupp
  · obtain ⟨q, hq⟩ := not_forall.mp hm
    obtain ⟨i, hi⟩ := hp q
    have hpos : 0 < (Finset.univ.filter (fun j => p j = q)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hone : (Finset.univ.filter (fun j => p j = q)).card = 1 := by omega
    have hsingle (j : I) (hj : p j = p i) : j = i := by
      apply Finset.card_le_one.mp hone.le j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.trans hi⟩) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    rw [physicalTupleSum_singleton_zero P hP p F i hsingle (hmean i) ψ X H hX hperiod hsupp,
      norm_zero]
    positivity


theorem physicalTupleSum_repeated_bound {I : Type*} [Fintype I]
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (hP : ∀ q ∈ P, q.Prime) (p : I → P) (hp : Function.Surjective p)
    (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (hmean : ∀ i, ∑ x, F i (p i) x = 0)
    (henergy : ∀ i, ∑ x, ‖F i (p i) x‖ ^ 2 ≤ (p i : ℝ))
    (ψ : 𝓢(ℝ, ℂ)) (X H R : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ i, H * R < (p i : ℝ)) (hprod : (∏ i, (p i : ℝ)) ≤ X * R)
    (i j : I) (hij : i ≠ j) (heq : p i = p j) :
    ‖physicalTupleSum P p F ψ X‖ ≤
      X * ‖𝓕 ψ 0‖ * (Real.sqrt (∏ i, (p i : ℝ)) / ∏ q : P, (q : ℝ)) := by
  have hs := repeated_tuple_short_period (fun i => (p i : ℕ))
    (fun i => hP (p i) (p i).property) X H R hR hsmall hprod i j hij
    (congrArg Subtype.val heq)
  have he : sampledPrimeSet (fun i => (p i : ℕ)) = P := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (p i).property
    · intro hq
      obtain ⟨i, hi⟩ := hp ⟨q, hq⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
  rw [he] at hs
  have hperiod : H < X / (∏ q : P, (q : ℕ)) := by
    rw [Finset.prod_coe_sort P (fun q : ℕ => q)]
    exact hs
  exact physicalTupleSum_short_period_bound P hP p hp F hmean henergy ψ X H hX hperiod hsupp


theorem physicalTupleSum_repeated_bound_used {I : Type*} [Fintype I]
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)]
    (hP : ∀ q ∈ P, q.Prime) (p : I → P)
    (F : I → (q : P) → ZMod (q : ℕ) → ℂ)
    (hmean : ∀ i, ∑ x, F i (p i) x = 0)
    (henergy : ∀ i, ∑ x, ‖F i (p i) x‖ ^ 2 ≤ (p i : ℝ))
    (ψ : 𝓢(ℝ, ℂ)) (X H R : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ i, H * R < (p i : ℝ)) (hprod : (∏ i, (p i : ℝ)) ≤ X * R)
    (i j : I) (hij : i ≠ j) (heq : p i = p j) :
    ‖physicalTupleSum P p F ψ X‖ ≤
      X * ‖𝓕 ψ 0‖ * (Real.sqrt (∏ i, (p i : ℝ)) /
        ∏ q ∈ Finset.univ.image p, (q : ℝ)) := by
  let Q := sampledPrimeSet (fun i => (p i : ℕ))
  have hQP : Q ⊆ P := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (p i).property
  let toP : Q → P := fun q => ⟨q.val, hQP q.property⟩
  let p' : I → Q := fun i => ⟨(p i : ℕ), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let F' : I → (q : Q) → ZMod (q : ℕ) → ℂ := fun i q => F i (toP q)
  let : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hP q (hQP q.property)).ne_zero⟩
  have hback (i : I) : toP (p' i) = p i := Subtype.ext rfl
  have hp' : Function.Surjective p' := by
    intro q
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp q.property
    exact ⟨i, Subtype.ext hi⟩
  have hm' (i : I) : (∑ x, F' i (p' i) x) = 0 := by
    simpa only [F', hback] using hmean i
  have he' (i : I) : (∑ x, ‖F' i (p' i) x‖ ^ 2) ≤ (p' i : ℝ) := by
    simpa only [F', hback] using henergy i
  have hij' : p' i = p' j :=
    Subtype.ext (congrArg (fun z : P => (z : ℕ)) heq)
  have h := physicalTupleSum_repeated_bound Q (fun q hq => hP q (hQP hq)) p' hp' F'
    hm' he' ψ X H R hX hR hsupp hsmall hprod i j hij hij'
  have hsum : physicalTupleSum Q p' F' ψ X = physicalTupleSum P p F ψ X := by
    unfold physicalTupleSum
    apply tsum_congr
    intro a
    congr 1
  have hperiod : (∏ q : Q, (q : ℝ)) = ∏ q ∈ Finset.univ.image p, (q : ℝ) := by
    rw [Finset.prod_coe_sort Q (fun q : ℕ => (q : ℝ))]
    have hQ : Q = (Finset.univ.image p).image (fun z : P => (z : ℕ)) := by
      simp only [Q, sampledPrimeSet, Finset.image_image, Function.comp_def]
    rw [hQ]
    rw [Finset.prod_image]
    exact fun a _ b _ hab => Subtype.ext hab
  simpa only [hsum, hperiod, p'] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimePhysicalTest.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem normalizedResidueIndicator_energy_le {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) :
    (∑ x, ‖normalizedResidueIndicator S x‖ ^ 2) ≤ (p : ℝ) := by
  by_cases hS : S.Nonempty
  · by_cases hSp : S.card < p
    · exact (normalizedResidueIndicator_energy S hS hSp).le
    · have hc : S.card = p := by
        have ht := Finset.card_le_univ S
        rw [ZMod.card] at ht
        omega
      have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hv : residueVariance S = 0 := by
        simp only [residueVariance, residueDensity, hc, div_self hp, sub_self, mul_zero]
      simp only [normalizedResidueIndicator, hv, Real.sqrt_zero, div_zero,
        Complex.ofReal_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact Nat.cast_nonneg p
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp only [normalizedResidueIndicator, residueVariance, residueDensity, Finset.card_empty,
      Nat.cast_zero, zero_div, zero_mul, Real.sqrt_zero, div_zero, Complex.ofReal_zero,
      norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact Nat.cast_nonneg p


noncomputable def primePhysicalTest {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (giant favorable : Bool) : ZMod p → ℂ :=
  if giant then
    if favorable then phaseGiantPhysical (normalizedResidueTransform S) else fun _ => 0
  else normalizedResidueIndicator S

theorem primePhysicalTest_sum {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (giant favorable : Bool) :
    (∑ x, primePhysicalTest S giant favorable x) = 0 := by
  cases giant <;> cases favorable <;> simp only [primePhysicalTest, Bool.false_eq_true,
    ↓reduceIte, Finset.sum_const_zero, normalizedResidueIndicator_sum,
    phaseGiantPhysical_sum_zero _ (normalizedResidueTransform_zero S)]

theorem primePhysicalTest_energy {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (giant favorable : Bool) :
    (∑ x, ‖primePhysicalTest S giant favorable x‖ ^ 2) ≤ (p : ℝ) := by
  cases giant <;> cases favorable
  · exact normalizedResidueIndicator_energy_le S
  · exact normalizedResidueIndicator_energy_le S
  · simp only [primePhysicalTest, ↓reduceIte, Bool.false_eq_true, norm_zero,
      zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact Nat.cast_nonneg p
  · exact phaseGiantPhysical_energy _

theorem primePhysicalTest_bound {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (giant favorable : Bool) (x : ZMod p) :
    ‖primePhysicalTest S giant favorable x‖ ≤ Real.sqrt p :=
  localTest_bound_of_energy _ (primePhysicalTest_energy S giant favorable) x

theorem primePhysicalTest_real {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (giant favorable : Bool) (x : ZMod p) :
    (primePhysicalTest S giant favorable x).im = 0 := by
  cases giant <;> cases favorable
  · exact Complex.ofReal_im _
  · exact Complex.ofReal_im _
  · rfl
  · exact phaseGiantPhysical_real _ (normalizedResidueTransform_neg S) x

theorem primePhysicalTest_fourier {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (giant favorable : Bool) (b : ZMod p) :
    densityFourier (primePhysicalTest S giant favorable) b =
      if giant then
        if favorable then complexUnitPhase (normalizedResidueTransform S b) else 0
      else normalizedResidueTransform S b := by
  cases giant <;> cases favorable
  · rfl
  · rfl
  · simp only [primePhysicalTest, ↓reduceIte, Bool.false_eq_true, densityFourier,
      additiveFourier_apply, zero_mul, Finset.sum_const_zero, mul_zero]
  · exact phaseGiantPhysical_transform _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatedPhysicalPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators FourierTransform SchwartzMap


theorem tuple_distinct_weight_exp {A : Type*} [Fintype A] (n : ℕ)
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ x : Fin n → A, ∏ a ∈ Finset.univ.image x, w a) ≤
      (n : ℝ) ^ n * Real.exp (∑ a, w a) := by
  have hmaps (x : Fin n → A) (_hx : x ∈ Finset.univ) :
      Finset.univ.image x ∈ (Finset.univ : Finset A).powerset := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (S : Finset A) :
      (∑ x ∈ (Finset.univ : Finset (Fin n → A)).filter
        (fun x => Finset.univ.image x = S), ∏ a ∈ Finset.univ.image x, w a) ≤
      (n : ℝ) ^ n * ∏ a ∈ S, w a := by
    let T := (Finset.univ : Finset (Fin n → A)).filter (fun x => Finset.univ.image x = S)
    have hc : T.card ≤ n ^ n := tuple_range_fiber_card_le n S
    calc
      _ = ∑ _x ∈ T, ∏ a ∈ S, w a := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = (T.card : ℝ) * ∏ a ∈ S, w a := by simp
      _ ≤ _ := by
        simpa only [Nat.cast_pow] using mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hc : (T.card : ℝ) ≤ (n ^ n : ℕ))
          (Finset.prod_nonneg (fun a _ => hw a))
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset A).powerset, (n : ℝ) ^ n * ∏ a ∈ S, w a :=
      Finset.sum_le_sum (fun S _ => hfiber S)
    _ = (n : ℝ) ^ n * ∏ a, (1 + w a) := by
      rw [← Finset.mul_sum, ← Finset.prod_one_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.prod_one_add_le_exp_sum Finset.univ hw) (by positivity)


theorem repeated_physical_prior_bound_at {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (hmean : ∀ i q, ∑ x, F i q x = 0)
    (henergy : ∀ i (q : P), ∑ x, ‖F i q x‖ ^ 2 ≤ (q : ℝ))
    (ψ : 𝓢(ℝ, ℂ)) (X H R Δ : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (E : Finset (Fin n → P)) (hE : ∀ x ∈ E, ¬ Function.Injective x)
    (hsmall : ∀ x ∈ E, ∀ i, H * R < (x i : ℝ))
    (hprod : ∀ x ∈ E, X * Real.exp Δ ≤ ∏ i, (x i : ℝ))
    (hupper : ∀ x ∈ E, (∏ i, (x i : ℝ)) ≤ X * R)
    (w : (Fin n → P) → ℂ) (hw : ∀ x ∈ E, ‖w x‖ ≤ 1) :
    ‖∑ x ∈ E, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖ ≤
      Real.sqrt X * (‖𝓕 ψ 0‖ * (∏ i, C i) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) := by
  classical
  have hCprod : 0 ≤ ∏ i, C i := Finset.prod_nonneg (fun i _ => hC i)
  let B := Real.sqrt X * (‖𝓕 ψ 0‖ * (∏ i, C i) * Real.exp (-Δ / 2))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hterm (x : Fin n → P) (hx : x ∈ E) :
      ‖(productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖ ≤
        B * ∏ p ∈ Finset.univ.image x, (p : ℝ)⁻¹ := by
    obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp (hE x hx)
    have hs := physicalTupleSum_repeated_bound_used P hP x F
      (fun i => hmean i (x i)) (fun i => henergy i (x i)) ψ X H R hX hR hsupp
      (hsmall x hx) (hupper x hx) i j hij heq
    let M : ℝ := ∏ i, (x i : ℝ)
    let Q : ℝ := ∏ p ∈ Finset.univ.image x, (p : ℝ)
    have hM : 0 < M := Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hP (x i) (x i).property).pos)
    have hQ : 0 < Q := Finset.prod_pos (fun p _ => Nat.cast_pos.mpr (hP p p.property).pos)
    have hroot : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
    have hpoint := prime_tuple_prior_point_bound P hP μ C hμ hbound x
    have hnorm : ‖(productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖ ≤
        ((∏ i, C i) * M⁻¹) * (X * ‖𝓕 ψ 0‖ * (Real.sqrt M / Q)) := by
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (productPrior_nonneg μ hμ x)]
      have hfirst : productPrior μ x * ‖w x‖ ≤ (∏ i, C i) * M⁻¹ := by
        simpa only [mul_one] using mul_le_mul hpoint (hw x hx) (norm_nonneg _)
          (mul_nonneg hCprod (inv_nonneg.mpr hM.le))
      exact mul_le_mul hfirst hs (norm_nonneg _) (by positivity)
    have hid : ((∏ i, C i) * M⁻¹) * (X * ‖𝓕 ψ 0‖ * (Real.sqrt M / Q)) =
        (X * (Real.sqrt M)⁻¹) * (‖𝓕 ψ 0‖ * (∏ i, C i)) * Q⁻¹ := by
      have hsq := Real.sq_sqrt hM.le
      field_simp [hM.ne', hQ.ne', hroot.ne']
      linear_combination (∏ i, C i) * ‖𝓕 ψ 0‖ * hsq
    have hi : (Real.sqrt M)⁻¹ ≤ (Real.sqrt (X * Real.exp Δ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hX (Real.exp_pos _)))
        (Real.sqrt_le_sqrt (hprod x hx))
    calc
      _ ≤ (X * (Real.sqrt M)⁻¹) * (‖𝓕 ψ 0‖ * (∏ i, C i)) * Q⁻¹ := hnorm.trans_eq hid
      _ ≤ (X * (Real.sqrt (X * Real.exp Δ))⁻¹) * (‖𝓕 ψ 0‖ * (∏ i, C i)) * Q⁻¹ := by
        gcongr
      _ = _ := by
        rw [inverse_sqrt_exp_product X Δ hX, Finset.prod_inv_distrib]
        dsimp only [B, Q]
        rw [show -Δ / 2 = -(Δ / 2) by ring]
        ring
  calc
    _ ≤ ∑ x ∈ E, B * ∏ p ∈ Finset.univ.image x, (p : ℝ)⁻¹ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = B * ∑ x ∈ E, ∏ p ∈ Finset.univ.image x, (p : ℝ)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ B * ((n : ℝ) ^ n * Real.exp (∑ p : P, (p : ℝ)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun x _ _ => Finset.prod_nonneg (fun p _ => by positivity))).trans
      convert tuple_distinct_weight_exp n (fun p : P => (p : ℝ)⁻¹) (fun _ => by positivity) using 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.prod_congr
      · ext p
        simp only [Finset.mem_image]
      · intro p _
        rfl
    _ = _ := by
      dsimp only [B]
      rw [show -Δ / 2 = -(Δ / 2) by ring]
      rw [Real.exp_sub, Real.exp_neg]
      ring

theorem repeated_physical_prior_bound {n : ℕ}
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (μ : Fin n → P → ℝ) (C : Fin n → ℝ)
    (hμ : ∀ i p, 0 ≤ μ i p) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i (p : P), (p : ℝ) * μ i p ≤ C i)
    (F : Fin n → (q : P) → ZMod (q : ℕ) → ℂ)
    (hmean : ∀ i q, ∑ x, F i q x = 0)
    (henergy : ∀ i (q : P), ∑ x, ‖F i q x‖ ^ 2 ≤ (q : ℝ))
    (ψ : 𝓢(ℝ, ℂ)) (X H R Δ : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p : P, H * R < (p : ℝ))
    (E : Finset (Fin n → P)) (hE : ∀ x ∈ E, ¬ Function.Injective x)
    (hprod : ∀ x ∈ E, X * Real.exp Δ ≤ ∏ i, (x i : ℝ))
    (hupper : ∀ x ∈ E, (∏ i, (x i : ℝ)) ≤ X * R)
    (w : (Fin n → P) → ℂ) (hw : ∀ x ∈ E, ‖w x‖ ≤ 1) :
    ‖∑ x ∈ E, (productPrior μ x : ℂ) * w x * physicalTupleSum P x F ψ X‖ ≤
      Real.sqrt X * (‖𝓕 ψ 0‖ * (∏ i, C i) * (n : ℝ) ^ n *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - Δ / 2)) := by
  exact repeated_physical_prior_bound_at P hP μ C hμ hC hbound F hmean henergy
    ψ X H R Δ hX hR hsupp E hE (fun x _ i => hsmall (x i)) hprod hupper w hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimePairSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem word_prime_pair_checks_bound
    {A : Type*} [Fintype A] [Nonempty A] {m n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (D D' : WordPrimeDecoration (Fin (m + 1)) n)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Fin (m + 1)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (μ : Fin (m + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V R : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ i a, μ i a ≤ β)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (hsmall : ∀ a, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < prime a)
    (hsmall' : ∀ a, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < prime a)
    (W : (Fin (m + 1) → A) → ℂ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ C)
    (hvalid : ∀ x, W x ≠ 0 → ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Fin (m + 1)) n)) n
      (template.state (expandedPrimeNatValues n (fun i => prime (x i)))) t)
    (hvalid' : ∀ x, W x ≠ 0 → ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Fin (m + 1)) n)) n
      (template'.state (expandedPrimeNatValues n (fun i => prime (x i)))) t')
    (hcancel : ‖∑ x, (productPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (productPrior μ x : ℂ) *
      (if (∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i))) ∧
        (∀ g ∈ D'.checks template' t' ht' .prime,
          g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i)))
        then W x else 0)‖ ≤
      δ + C * ((D.count + D'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
  let good := fun x : Fin (m + 1) → A => ∀ g ∈ D.checks template t ht .prime,
    g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i))
  let W₁ := fun x => if good x then W x else 0
  let E := C * (D.count : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β)
  have hE : 0 ≤ E := by
    apply mul_nonneg
    · positivity
    · exact add_nonneg hα (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hV.le) hβ)
  have hfirst : ‖∑ x, (productPrior μ x : ℂ) * W₁ x‖ ≤ δ + E :=
    word_prime_checks_bound prime hpInj hprime D template t ht B hB hwords μ hμ hmass
      α β V R hα hβ hV hR hmax hpmax hlower hupper hfreq hsmall W C δ hC hδ hW hvalid hcancel
  have hW₁ (x) : ‖W₁ x‖ ≤ C := by
    dsimp only [W₁]
    split_ifs
    · exact hW x
    · simpa only [norm_zero] using hC
  have hWne (x) (hx : W₁ x ≠ 0) : W x ≠ 0 := by
    intro hw
    apply hx
    simp only [W₁, hw, ite_self]
  have hsecond := word_prime_checks_bound prime hpInj hprime D' template' t' ht' B hB hwords'
    μ hμ hmass α β V R hα hβ hV hR hmax hpmax hlower hupper hfreq' hsmall'
    W₁ C (δ + E) hC (add_nonneg hδ hE) hW₁ (fun x hx => hvalid' x (hWne x hx)) hfirst
  have he (x : Fin (m + 1) → A) :
      (if ∀ g ∈ D'.checks template' t' ht' .prime,
        g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i))
        then W₁ x else 0) =
      (if (∀ g ∈ D.checks template t ht .prime,
          g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i))) ∧
        (∀ g ∈ D'.checks template' t' ht' .prime,
          g.Holds (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) (fun i => prime (x i)))
        then W x else 0) := by
    dsimp only [W₁, good]
    split_ifs <;> simp_all
  simp_rw [he] at hsecond
  apply hsecond.trans_eq
  dsimp only [E]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeWordPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem prime_coefficient_pair_bound
    {A : Type*} [Fintype A] [Nonempty A] {m n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (C C' : WordPrimeDecoration (Fin (m + 1)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Fin (m + 1)) n) n)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Fin (m + 1)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (p p' : WordFourierParameters n)
    (μ : Fin (m + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V R : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ i a, μ i a ≤ β)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (hsmall : ∀ a, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < prime a)
    (hsmall' : ∀ a, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < prime a)
    (G : (Fin (m + 1) → ℕ) → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcancel : ‖∑ x, (productPrior μ x : ℂ) *
      (G (fun i => prime (x i)) *
        (p.unitRangedCoefficient U D template t ht
          (expandedPrimeValues n (fun i => (prime (x i) : ℤ))) *
        conj (p'.unitRangedCoefficient U' D' template' t' ht'
          (expandedPrimeValues n (fun i => (prime (x i) : ℤ))))))‖ ≤ δ) :
    ‖∑ x, (productPrior μ x : ℂ) *
      (G (fun i => prime (x i)) *
        (p.primeUnitRangedCoefficient C U D template t ht (fun i => prime (x i)) *
        conj (p'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fun i => prime (x i)))))‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n)) *
        ((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * β) := by
  let a := fun x : Fin (m + 1) → A => expandedPrimeValues n (fun i => (prime (x i) : ℤ))
  let f := fun x => p.unitRangedCoefficient U D template t ht (a x)
  let f' := fun x => p'.unitRangedCoefficient U' D' template' t' ht' (a x)
  let W := fun x => G (fun i => prime (x i)) * (f x * conj (f' x))
  let M := (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) *
    (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n)
  have hp0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0 p.profile) ^ (2 ^ n) :=
    pow_nonneg ((norm_nonneg (p.profile 0)).trans (p.profile.norm_le_seminorm ℝ 0)) _
  have hp'0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 0 p'.profile) ^ (2 ^ n) :=
    pow_nonneg ((norm_nonneg (p'.profile 0)).trans (p'.profile.norm_le_seminorm ℝ 0)) _
  have hM : 0 ≤ M := mul_nonneg hp0 hp'0
  have hW (x) : ‖W x‖ ≤ M := by
    dsimp only [W]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hff : ‖f x‖ * ‖f' x‖ ≤ M := mul_le_mul
      (p.unitRangedCoefficient_norm U D template t ht (a x))
      (p'.unitRangedCoefficient_norm U' D' template' t' ht' (a x)) (norm_nonneg _) hp0
    exact (mul_le_mul (hG _) hff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by norm_num)).trans_eq (one_mul M)
  have hv (x) (hx : W x ≠ 0) : ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Fin (m + 1)) n)) n
      (template.state (expandedPrimeNatValues n (fun i => prime (x i)))) t := by
    apply p.unitRangedCoefficient_valid U D template t ht
    rw [expandedPrimeNatValues_cast]
    intro hf
    apply hx
    simp only [W, f, a, hf, zero_mul, mul_zero]
  have hv' (x) (hx : W x ≠ 0) : ValidTransferHistory
      (wordTransferSystem (ExpandedScheduledVariable (Fin (m + 1)) n)) n
      (template'.state (expandedPrimeNatValues n (fun i => prime (x i)))) t' := by
    apply p'.unitRangedCoefficient_valid U' D' template' t' ht'
    rw [expandedPrimeNatValues_cast]
    intro hf
    apply hx
    simp only [W, f', a, hf, map_zero, mul_zero]
  have hh := word_prime_pair_checks_bound prime hpInj hprime C C' template template' t t' ht ht'
    B hB hwords hwords' μ hμ hmass α β V R hα hβ hV hR hmax hpmax hlower hupper
    hfreq hfreq' hsmall hsmall' W M δ hM hδ hW hv hv' hcancel
  have he (x : Fin (m + 1) → A) :
      (if (∀ g ∈ C.checks template t ht .prime, g.Holds (a x) (fun i => prime (x i))) ∧
        (∀ g ∈ C'.checks template' t' ht' .prime, g.Holds (a x) (fun i => prime (x i)))
        then W x else 0) =
      G (fun i => prime (x i)) *
        (p.primeUnitRangedCoefficient C U D template t ht (fun i => prime (x i)) *
          conj (p'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fun i => prime (x i)))) := by
    unfold WordFourierParameters.primeUnitRangedCoefficient
    simp only [W, f, f', a]
    split_ifs <;> simp_all
  change ‖∑ x, (productPrior μ x : ℂ) *
    (if (∀ g ∈ C.checks template t ht .prime, g.Holds (a x) (fun i => prime (x i))) ∧
      (∀ g ∈ C'.checks template' t' ht' .prime, g.Holds (a x) (fun i => prime (x i)))
      then W x else 0)‖ ≤ _ at hh
  simp only [he] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeOriginalPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem finiteEdgeWeight_norm {I : Type*} [Fintype I]
    (E : I → I → ℕ → ℕ → ℂ) (ν : I → ℕ → ℂ) (x : I → ℕ)
    (hE : ∀ i j p q, ‖E i j p q‖ ≤ 1) (hν : ∀ i p, ‖ν i p‖ ≤ 1) :
    ‖finiteEdgeWeight E ν x‖ ≤ 1 := by
  unfold finiteEdgeWeight
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_mul, norm_prod]
  have hp : (∏ j, ‖E i j (x i) (x j)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hE i j _ _)
  exact (mul_le_mul (hν i _) hp (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (by norm_num)).trans_eq (one_mul 1)

theorem prime_unit_ranged_original_pair_bound {m n : ℕ}
    (a b : Fin (m + 1)) (hab : a ≠ b)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Fin (m + 1)) n) n)
    (C C' : WordPrimeDecoration (Fin (m + 1)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Fin (m + 1)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (f f' : WordFourierParameters n)
    (χ : Fin (m + 1) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : Fin (m + 1) → Fin (m + 1) → ℤ)
    (unary : Fin (m + 1) → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : Fin (m + 1) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' D D' t t' ht ht' B f f'
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : Fin (m + 1) → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
        (f.primeUnitRangedCoefficient C U D template t ht (fun i => (x i : ℕ)) *
          conj (f'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fun i => (x i : ℕ)))))‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)) *
        ((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) * (α + Real.log R / V * α) := by
  let : Nonempty P := hP.to_subtype
  obtain ⟨p₀, hp₀⟩ := hP
  have hz : ∀ s ∈ allFrequencyList n t, s ≠ 0 := by
    intro s hs
    exact Int.natAbs_pos.mp (hsmall p₀ hp₀ s hs).1
  have hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0 := by
    intro s hs
    exact Int.natAbs_pos.mp (hsmall' p₀ hp₀ s hs).1
  have hbase := unit_ranged_expanded_word_pair_original_bound a b hab template template'
    U U' D D' t t' ht ht' B hB hwords hwords' hD hD' hU hU' hz hz' f f' χ graph unary hunary
    hself hreverse P Q hQP hQmass (fun q hq => hprime q (hQP a hq)) hnonprincipal
    A E hA hMA (fun q hq s hs => (hsmall q (hQP a hq) s hs).2)
    (fun q hq s hs => (hsmall' q (hQP a hq) s hs).2)
    hlow hhigh lower hlower hlowerQ Bq hBq δ hδ hnum
  exact prime_coefficient_pair_bound (fun p : P => (p : ℕ)) Subtype.val_injective
    (fun p => hprime p p.property) C C' U U' D D' template template' t t' ht ht'
    B hB hwords hwords' f f' (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQmass i).ne')
    α α V R hα hα hV hR hmax hmax
    (fun p => hlowerP p p.property) (fun p => hupperP p p.property) hfreq hfreq'
    (fun p => hsmall p p.property) (fun p => hsmall' p p.property)
    (finiteEdgeWeight (dirichletGraphEdge χ graph) unary)
    (fun x => finiteEdgeWeight_norm _ _ x (dirichletGraphEdge_norm χ graph) hunary)
    δ hδ (by
      simp only [productPrior]
      convert hbase using 1
      congr 2
      ext x
      simp only [Finset.mem_univ])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteTopSupport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators Classical

theorem finite_top_prime_support_bound {A J K : Type*} [Fintype A] [Nonempty A] [Fintype J] [Fintype K] [Nonempty K]
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (checks : J → TopPrimeCondition (K))
    (μ : K → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hbound : ∀ j, (checks j).Bounded R)
    (W : (K → A) → ℂ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ B)
    (hcancel : ‖∑ x, (finiteProductPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (finiteProductPrior μ x : ℂ) *
      (if ∀ j, (checks j).Holds (fun i => prime (x i)) then W x else 0)‖ ≤
      δ + B * (Fintype.card J : ℝ) * (α + Real.log R / V * α) := by
  have hv (x : K → A) (_ : W x ≠ 0) (j : J) :
      (checks j).formula.value (fun i => (prime (x i) : ℚ)) =
          (checks j).target (fun i => prime (x i)) ∧
        ¬prime (x (checks j).coordinate) ∣ (checks j).formula.cleared.denominator.natAbs := by
    refine ⟨(checks j).formula_value _, ?_⟩
    rw [TopPrimeCondition.formula_denominator, Int.natAbs_one]
    exact (hprime _).not_dvd_one
  have hh := finite_reconstructed_coprimality_bound prime hpInj hprime
    (fun j => (checks j).formula) (fun j => (checks j).coordinate)
    (fun j x => (checks j).target (fun i => prime (x i))) μ hμ hmass α V R
    (fun _ => α) hα (fun _ => hα) hV hR hmax (fun j a => hmax (checks j).coordinate a)
    hlower hupper (fun j => (checks j).formula_inputs R (hbound j)) W B δ hB hδ hW hv hcancel
  have he (x : K → A) :
      (if ∀ j, (prime (x (checks j).coordinate)).Coprime
        ((checks j).target (fun i => prime (x i))).natAbs then W x else 0) =
      (if ∀ j, (checks j).Holds (fun i => prime (x i)) then W x else 0) := by
    congr 1
  simpa only [finiteProductPrior, he, TopPrimeCondition.formula_cost, Nat.cast_one, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hh

end Ostmann

end OAI

end
