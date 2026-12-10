import Mathlib
import Conjectures.SieveParity.KloostermanPrimePowerWeil

open Finset Conjectures.SieveParity.KloostermanPrimePowerWeil_aux

/- The prime-field estimate is the signed primitive estimate from the verified SieveParity proof. -/
theorem Conjectures.Goldbach.Weil1948KloostermanSumSquareRootBound : (letI := Classical.propDecidable;
    ∀ p : ℕ, Nat.Prime p →
      ∀ a b : ℤ, ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) →
        ‖Finset.sum (Finset.Icc 1 (p - 1)) (fun x : ℕ =>
          Complex.exp
            (2 * Real.pi * Complex.I *
              (((a * (x : ℤ) + b * ((((x : ZMod p)⁻¹).val) : ℤ)) : ℂ) / (p : ℂ))))‖ ≤
          2 * Real.sqrt (p : ℝ)) := by
  classical
  intro p hp a b hab
  let : Fact p.Prime := ⟨hp⟩
  have h := completeKloosterman_prime_primitive_weil p a b (not_and_or.mp hab)
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  rw [completeKloosterman_eq_sum_units]
  symm
  apply sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p).val)
  · intro u _
    have hh := ZMod.val_lt (u : ZMod p)
    have hn := Units.ne_zero u
    have hz : (u : ZMod p).val ≠ 0 := by simpa using hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective p h)
  · intro x hx
    obtain ⟨hx1,hxp⟩ := mem_Icc.mp hx
    have hlt : x<p := by have := hp.two_le; omega
    have hv : (x : ZMod p).val = x := ZMod.val_natCast_of_lt hlt
    have hn : (x : ZMod p) ≠ 0 := by intro hz; rw [hz,ZMod.val_zero] at hv; omega
    exact ⟨Units.mk0 _ hn,mem_univ _,hv⟩
  · intro u _
    have hp1 : (((u : ZMod p).val : ℕ) : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
    rw [hp1]
    let z : ℤ := a * (u : ZMod p).val + b * ((u : ZMod p)⁻¹).val
    have hh : (z : ZMod p) = (a : ZMod p) * (u : ZMod p) + (b : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      simp only [z,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Units.val_inv_eq_inv_val]
    rw [← hh, ZMod.stdAddChar_coe]
    dsimp [z]
    push_cast
    congr 1
    ring
