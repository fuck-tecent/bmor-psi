import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm













 

open scoped NumberField

namespace QuarticWitnessIdealNorm

 
theorem natAbs_cast_eq_or_eq_neg (m : ℕ) (z : ℤ) :
    (z.natAbs : ZMod m) = (z : ZMod m) ∨ (z.natAbs : ZMod m) = -(z : ZMod m) := by
  rcases abs_cases z with h | h
  · left
    rw [← Int.cast_natCast, Int.natCast_natAbs, h.1]
  · right
    rw [← Int.cast_natCast, Int.natCast_natAbs, h.1, Int.cast_neg]

 
theorem absNorm_span_singleton_eq_norm {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K) :
    (Ideal.span {γ}).absNorm = (Algebra.norm ℤ γ).natAbs :=
  Ideal.absNorm_span_singleton γ

 
theorem absNorm_span_singleton_eq_abs_norm {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K) :
    ((Ideal.span {γ}).absNorm : ℚ) = |Algebra.norm ℚ (γ : K)| := by
  rw [absNorm_span_singleton_eq_norm, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
    Algebra.coe_norm_int]


 
theorem coe_ringOfIntegers_norm {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K) :
    ((NumberField.RingOfIntegers.norm ℚ γ : 𝓞 ℚ) : ℚ) = Algebra.norm ℚ (γ : K) :=
  rfl

 
theorem norm_int_eq_ringOfIntegers_norm {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K) :
    (Algebra.norm ℤ γ : ℚ) = ((NumberField.RingOfIntegers.norm ℚ γ : 𝓞 ℚ) : ℚ) :=
  (Algebra.coe_norm_int γ).trans (coe_ringOfIntegers_norm γ).symm


 
theorem absNorm_span_singleton_cast_eq_or_eq_neg {K : Type*} [Field K] [NumberField K]
    (γ : 𝓞 K) {m : ℕ} {a : ℤ} (hz : (Algebra.norm ℤ γ : ZMod m) = (a : ZMod m) ^ 4) :
    ((Ideal.span {γ}).absNorm : ZMod m) = (a : ZMod m) ^ 4 ∨
      ((Ideal.span {γ}).absNorm : ZMod m) = -(a : ZMod m) ^ 4 := by
  rw [absNorm_span_singleton_eq_norm]
  rcases natAbs_cast_eq_or_eq_neg m (Algebra.norm ℤ γ) with h | h
  · exact Or.inl (h.trans hz)
  · exact Or.inr (h.trans (congrArg Neg.neg hz))

 
theorem absNorm_span_singleton_pos {K : Type*} [Field K] [NumberField K] {γ : 𝓞 K} (hγ : γ ≠ 0) :
    0 < (Ideal.span {γ}).absNorm :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hγ))


 
def IsAllowedIdealNorm (K : Type*) [Field K] [NumberField K] (m n : ℕ) : Prop :=
  ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I (Ideal.span {(m : 𝓞 K)}) ∧ I.absNorm = n

 
theorem IsAllowedIdealNorm.pos {K : Type*} [Field K] [NumberField K] {m n : ℕ}
    (h : IsAllowedIdealNorm K m n) : 0 < n := by
  rcases h with ⟨I, hI, -, rfl⟩
  exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)


 
theorem absNorm_span_singleton_mem {K : Type*} [Field K] [NumberField K] {m : ℕ} {γ : 𝓞 K}
    (hγ : γ ≠ 0) (hcop : IsCoprime (Ideal.span {γ}) (Ideal.span {(m : 𝓞 K)})) :
    0 < (Algebra.norm ℤ γ).natAbs ∧ IsAllowedIdealNorm K m (Algebra.norm ℤ γ).natAbs := by
  refine ⟨?_, ⟨Ideal.span {γ}, mt Ideal.span_singleton_eq_bot.mp hγ, hcop, ?_⟩⟩
  · rw [← absNorm_span_singleton_eq_norm]
    exact absNorm_span_singleton_pos hγ
  · exact absNorm_span_singleton_eq_norm γ

end QuarticWitnessIdealNorm
