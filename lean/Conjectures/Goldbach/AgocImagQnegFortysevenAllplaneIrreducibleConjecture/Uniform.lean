import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Mean
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Size

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Uniform.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open NumberField
open scoped nonZeroDivisors

namespace Residues

variable {I J : Idl} {f g : R → ℝ}

/-- Functions evaluated on residue classes of the lattice. -/
def Based (I : Idl) (f : R → ℝ) : Prop :=
  ∀ ⦃x y : R⦄, red I x = red I y → f x = f y

theorem Based.shift (hf : Based I f) (b : R) : Based I (fun x => f (x+b)) :=
  fun _ _ h => hf (by rw [map_add,map_add,h])

theorem Based.scaled (hf : Based I f) (a : ℝ) : Based I (fun x => a*f x) :=
  fun _ _ h => congrArg (a * ·) (hf h)

theorem Based.lift (hf : Based I f) (h : I ∣ J) : Based J f :=
  fun _ _ e => hf (red_lower (Ideal.dvd_iff_le.mp h) e)

theorem Based.mul (hf : Based I f) (hg : Based I g) : Based I (fun x => f x*g x) :=
  fun _ _ h => by simp only [hf h,hg h]

theorem Based.add (hf : Based I f) (hg : Based I g) : Based I (fun x => f x+g x) :=
  fun _ _ h => by simp only [hf h,hg h]

theorem Based.abs (hf : Based I f) : Based I (fun x => |f x|) :=
  fun _ _ h => congrArg _ (hf h)

theorem Based.square (hf : Based I f) : Based I (fun x => f x^2) :=
  fun _ _ h => by simp only [hf h]

theorem Based.sum {ι : Type*} {s : Finset ι} {F : ι → R → ℝ}
    (h : ∀ i ∈ s, Based I (F i)) : Based I (fun x => ∑ i ∈ s, F i x) :=
  fun _ _ e => sum_congr rfl fun i hi => h i hi e

def rep (I : Idl) : O ⧸ I → R := Function.surjInv (red_surj I)

@[simp] theorem red_rep (I : Idl) (r : O ⧸ I) : red I (rep I r) = r :=
  Function.surjInv_eq (red_surj I) r

def mean (I : Idl) : Weight R :=
  if h : I ≠ 0 then
    have := red_finite h
    let := Fintype.ofFinite (O ⧸ I)
    ((Weight.counting univ).pull (rep I)).scale (invN I) (invN_nonneg I)
  else Weight.counting ∅

theorem mean_eq (hi : I ≠ 0) [Fintype (O ⧸ I)] (f : R → ℝ) :
    mean I f = invN I * ∑ r : O ⧸ I, f (rep I r) := by
  unfold mean
  simp only [dite_eq_left hi]
  have e := Subsingleton.elim (Fintype.ofFinite (O ⧸ I)) (inferInstance : Fintype (O ⧸ I))
  rw [e]
  exact congrArg (invN I * ·) (Weight.count (fun r => f (rep I r)) univ)

theorem mean_const (hi : I ≠ 0) (c : ℝ) : mean I (fun _ => c) = c := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  rw [mean_eq hi, sum_const,card_univ,← Nat.card_eq_fintype_card,red_card,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (mass_pos hi).ne' c

theorem mean_shift (hi : I ≠ 0) (hf : Based I f) (a : R) :
    mean I (fun x => f (x+a)) = mean I f := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  rw [mean_eq hi, mean_eq hi]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight (red I a)) _ _ fun r => hf (by simp)

theorem mean_prod (hi : I ≠ 0) (hj : J ≠ 0) (hc : IsCoprime I J)
    (hf : Based I f) (hg : Based J g) :
    mean (I*J) (fun x => f x*g x) = mean I f * mean J g := by
  have hi' := red_finite hi
  have hj' := red_finite hj
  have hn := mul_ne_zero hi hj
  rw [Ideal.mul_eq_inf_of_isCoprime hc] at hn ⊢
  have hm := red_finite hn
  let := Fintype.ofFinite (O ⧸ I)
  let := Fintype.ofFinite (O ⧸ J)
  let := Fintype.ofFinite (O ⧸ I ⊓ J)
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  have h (r : O ⧸ I ⊓ J) : (red I (rep _ r), red J (rep _ r)) = e r := by
    exact congrArg e (red_rep _ r)
  have hu : invN (I ⊓ J) = invN I * invN J := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hc, invN_mul]
  rw [mean_eq hn, mean_eq hi,mean_eq hj,hu]
  have hsum := Fintype.sum_equiv e.toEquiv
    (fun r => f (rep _ r) * g (rep _ r))
    (fun r : (O ⧸ I) × (O ⧸ J) => f (rep I r.1)*g (rep J r.2))
    (fun r => by
      change f (rep _ r) * g (rep _ r) = f (rep I (e r).1)*g (rep J (e r).2)
      rw [← h r]
      exact congrArg₂ (· * ·) (hf (red_rep _ _).symm) (hg (red_rep _ _).symm))
  rw [Fintype.sum_prod_type] at hsum
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [hsum]
  ring

end Residues
end Disc47
