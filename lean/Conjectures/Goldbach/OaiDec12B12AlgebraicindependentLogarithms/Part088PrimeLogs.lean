import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Localization.Module

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.PrimeLogs
section

/-! Rational independence by exponentiation. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

variable {ι : Type*} {ℓ : ι → ℂ}

theorem linearIndependent_tatePeriod_iff :
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) ↔
    ∀ (n : ι → ℤ) (s : Finset ι), ∏ i ∈ s, exp (ℓ i) ^ n i = 1 → ∀ i ∈ s, n i = 0 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h n s he i hi
    simp only [← exp_int_mul, ← exp_sum] at he
    obtain ⟨z,hz⟩ := exp_eq_one_iff.mp he
    exact linearIndependent_iff'.mp h (Finset.insertNone s) (fun o => o.elim (-z) n)
      (by simp [Finset.sum_insertNone, hz, tatePeriod]) (some i) (by simpa)
  intro h
  rw [linearIndependent_iff'']
  intro s n hns he
  have sub : s ⊆ Finset.insertNone (Finset.eraseNone s) := by
    rw [Finset.insertNone_eraseNone]
    exact Finset.subset_insert ..
  rw [Finset.sum_subset sub (by intro i _ hi; rw [hns i hi, zero_smul]),
    Finset.sum_insertNone] at he
  simp only [Option.elim_none, Option.elim_some, zsmul_eq_mul] at he
  have hz := h (fun i => n (some i)) (Finset.eraseNone s)
    (by simpa [exp_add, exp_sum, exp_int_mul] using congrArg exp he)
  rintro (_ | i)
  · rw [Finset.sum_eq_zero (by intro i hi; simp [hz i hi])] at he
    simpa using he
  by_cases hi : some i ∈ s
  · exact hz i (by simpa)
  exact hns _ hi

/-- Natural logarithm of a prime. -/
def primeLog (p : Nat.Primes) : ℂ := ↑(Real.log (p.val : ℝ))

@[simp] theorem exp_primeLog (p : Nat.Primes) : exp (primeLog p) = p.val := by
  rw [primeLog, ← ofReal_exp, Real.exp_log (by exact_mod_cast p.prop.pos)]
  norm_cast

theorem primeLog_mem_logSpace (p : Nat.Primes) : primeLog p ∈ logSpace := by
  simp

private theorem vp_prod (p : Nat.Primes) (s : Finset ι) (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (ha i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ha j), ih]

theorem prime_mult_independent (n : Nat.Primes → ℤ) (s : Finset Nat.Primes)
    (h : ∏ p ∈ s, (p.val : ℂ) ^ n p = 1) : ∀ p ∈ s, n p = 0 := by
  have h' : ∏ p ∈ s, (p.val : ℚ) ^ n p = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  intro p hp
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  have := congrArg (padicValRat p.val) h'
  rw [vp_prod p s _ (fun q => zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)),
    padicValRat.one] at this
  simp only [padicValRat.zpow] at this

  rw [Finset.sum_eq_single_of_mem p hp, padicValRat.self p.prop.one_lt, mul_one] at this
  · exact this
  · intro q _ hq
    let : Fact (Nat.Prime q.val) := ⟨q.prop⟩
    have ne : p.val ≠ q.val := mt Subtype.ext hq.symm
    simp [padicValNat_primes ne]

theorem linearIndependent_tatePeriod_primeLog :
    LinearIndependent ℚ (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) := by
  rw [linearIndependent_tatePeriod_iff]
  simp only [exp_primeLog]
  exact prime_mult_independent

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Shared.LogSpan
section

/-! Spanning logarithms by independent families including the Tate period. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open IntermediateField Set

/-- Basis of logSpace with first element τ. -/
theorem exists_logBasis :
    ∃ (ι : Type) (_ : Nonempty ι) (x : Option ι → ℂ), x none = tatePeriod ∧
      LinearIndependent ℚ x ∧ Submodule.span ℚ (range x) = logSpace := by
  classical
  let v : Option Nat.Primes → ℂ := fun i => i.elim tatePeriod primeLog
  have hi : LinearIndependent ℚ v := linearIndependent_tatePeriod_primeLog
  have hv : range v ⊆ logSpace := by
    rintro _ ⟨(_|p),rfl⟩
    · exact two_pi_I_mem_logSpace
    · exact primeLog_mem_logSpace _
  have h := hi.linearIndepOn_id
  let u := h.extend hv
  let g : Option Nat.Primes → u := fun i => ⟨v i,h.subset_extend hv (mem_range_self _)⟩
  let e := Equiv.optionSubtypeNe (g none)
  have hu : LinearIndependent ℚ (Subtype.val : u → ℂ) := h.linearIndepOn_extend hv
  refine ⟨_,?_,Subtype.val ∘ e,rfl,hu.comp _ e.injective,?_⟩
  · refine ⟨g (some ⟨2,Nat.prime_two⟩),fun he => ?_⟩
    have hg : Function.Injective g := fun _ _ he' => hi.injective (congrArg Subtype.val he')
    cases hg he
  · rw [e.surjective.range_comp, Subtype.range_val]
    exact (h.span_extend_eq_span hv).trans (Submodule.span_eq _)

variable {s : Set ℂ}

/-- Spanning sets generate the log field. -/
theorem logField_eq_adjoin (h : Submodule.span ℚ s = logSpace) :
    logField = adjoin qbar s := by
  apply le_antisymm
  · apply logField_le.mpr
    have hle : logSpace ≤ ((adjoin qbar s).restrictScalars ℚ).toSubmodule := by
      rw [← h, Submodule.span_le]
      exact subset_adjoin qbar s
    exact fun _ hz => hle hz
  · refine adjoin_le_iff.mpr fun z hz => mem_logField ?_
    show z ∈ logSpace
    rw [← h]
    exact Submodule.subset_span hz

end OAI.NumberTheory.Transcendence

end
end
