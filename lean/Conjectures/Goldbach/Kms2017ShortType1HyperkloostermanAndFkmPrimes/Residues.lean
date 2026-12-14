import Mathlib

open Finset
noncomputable section
namespace KmsFkm

variable {p k : ℕ} [Fact p.Prime]

lemma cast_ne_of_mem {x : ℕ} (hx : x ∈ Icc 1 (p - 1)) :
    (x : ZMod p) ≠ 0 := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

lemma val_mem {x : ZMod p} (hx : x ≠ 0) : x.val ∈ Icc 1 (p - 1) := by
  have hu := x.val_lt
  have hl : x.val ≠ 0 := fun h => hx (by
    rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma char_nat (p : ℕ) [NeZero p] (s : ℕ) :
    ZMod.stdAddChar (s : ZMod p) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) / (p : ℂ))) := by
  have h := ZMod.stdAddChar_coe (N := p) (s : ℤ)
  simpa only [Int.cast_natCast, mul_div_assoc] using h

lemma phase_tuple (x : Fin k → Fin p) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((∑ i, (x i).val : ℕ) : ℂ) / (p : ℂ))) =
    ZMod.stdAddChar (∑ i, ((x i).val : ZMod p)) := by
  rw [← char_nat, Nat.cast_sum]

lemma prod_cast_iff (x : Fin k → Fin p) (a : ℤ) :
    ((p : ℤ) ∣ ((∏ i, ((x i).val : ℤ)) - a)) ↔
      (∏ i, ((x i).val : ZMod p)) = (a : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_prod, sub_eq_zero]
  simp only [Int.cast_natCast]

end KmsFkm
