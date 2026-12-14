import Mathlib
import Conjectures.Goldbach.Anon13Eventual.ApPrimNat

namespace Anon13Zeros

open NumberField

def UniformEstimate : Prop :=
  ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧
    ∀ arity degree : ℕ, 2 ≤ arity → 1 ≤ degree →
    ∀ (field : Type) [Field field] [NumberField field], Module.finrank ℚ field ≤ degree →
    ∀ values : Fin arity → field, (∀ idx, values idx ≠ 0) →
    (∑ idx, values idx) = 0 →
    (∀ part : Finset (Fin arity), part.Nonempty → part ≠ Finset.univ →
      (∑ idx ∈ part, values idx) ≠ 0) →
    let rank := (Module.finrank ℚ field : ℝ)
    ∃ places : Finset (FinitePlace field),
      (∀ place, place ∈ places ↔ ∃ left right, place (values left) ≠ place (values right)) ∧
      Height.logHeight values / rank ≤ (bound (arity,degree) : ℝ) *
        (Real.log |(discr field : ℝ)| / rank +
        ∑ place ∈ places, Real.log (place.maximalIdeal.asIdeal.absNorm : ℝ) / rank) +
        (bound (arity,degree) : ℝ)

def OrbitEstimate : Prop :=
  ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧
    ∀ degree : ℕ, 1 ≤ degree → ∀ (field : Type) [Field field] [NumberField field],
    Module.finrank ℚ field ≤ degree →
    ∀ (arity idx : ℕ) (base coeff : Fin arity → field), (∀ pos, base pos ≠ 0) →
    (∀ left right, left ≠ right → ∀ count : ℕ, 1 ≤ count →
      (base left)^count ≠ (base right)^count) →
    (∑ pos, coeff pos * (base pos)^idx) = 0 → (∃ pos, coeff pos ≠ 0) →
    (idx : ℝ) ≤ (bound (arity,degree) : ℝ) *
      (1 + (Real.log |(discr field : ℝ)| +
        ∑ pos, (Height.logHeight₁ (base pos) + Height.logHeight₁ (coeff pos))) /
        (Module.finrank ℚ field : ℝ))

theorem majorize {bound : ℕ × ℕ → ℕ} (hc : Computable bound) :
    ∃ cap : ℕ × ℕ → ℕ, Computable cap ∧
      ∀ arity degree idx, idx ≤ arity → bound (idx,degree) ≤ cap (arity,degree) := by
  let cap := fun pair : ℕ × ℕ => ∑ idx ∈ Finset.range (pair.1 + 1), bound (idx,pair.2)
  refine ⟨cap, ?_, ?_⟩
  · have hstep : Computable₂ (fun pair : ℕ × ℕ => fun state : ℕ × ℕ =>
        state.2 + bound (state.1,pair.2)) :=
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hc.comp ((Computable.fst.comp Computable.snd).pair
          (Computable.snd.comp Computable.fst)))).to₂
    refine (Computable.nat_rec (Primrec.succ.to_comp.comp Computable.fst)
      (.const 0) hstep).of_eq ?_
    intro pair
    have hrec (top : ℕ) : Nat.rec (motive := fun _ => ℕ) 0
        (fun idx acc => acc + bound (idx,pair.2)) top = ∑ idx ∈ Finset.range top, bound (idx,pair.2) := by
      induction top with
      | zero => simp
      | succ top ih => rw [Finset.sum_range_succ, ← ih]
    exact hrec (pair.1+1)
  · intro arity degree idx hi
    exact Finset.single_le_sum (f := fun pos => bound (pos,degree)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem log_discr_nonneg (field : Type) [Field field] [NumberField field] :
    0 ≤ Real.log |(discr field : ℝ)| := by
  apply Real.log_nonneg
  have hpos : 1 ≤ (discr field).natAbs := Int.natAbs_pos.mpr (discr_ne_zero field)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hpos

end Anon13Zeros
