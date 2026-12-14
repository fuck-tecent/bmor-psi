import Mathlib
import Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer.Forms

namespace Sesame7.Bass
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Matrix

variable {N D : ℕ}

def H (A : M N) (u : ℝ) : M N := 1 + (u:ℂ) • A
def L (A : M N) (u : ℝ) : M N := 1 - (H A u)⁻¹
def P (A : Fin D → M N) (u : ℝ) : M N := 1 - ∑ i, L (A i) u

def half (A : M N) (u : ℝ) := ∀ x, q ((u:ℂ) • (A *ᵥ x)) ≤ q x / 4

lemma halfBound {m u : ℝ} (hm : 0 < m) (hub : |u| ≤ 1/(2*m)) :
    u^2 * m^2 ≤ 1/4 := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*m)).mp hub
  have w := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs] at w
  nlinarith only [w]

lemma half_of_bound {A : M N} {m u : ℝ} (hm : 0 < m) (hub : |u| ≤ 1/(2*m))
    (ha : ∀ x, q (A *ᵥ x) ≤ m^2 * q x) : half A u := by
  intro x
  rw [q_scale]
  linarith only [mul_le_mul_of_nonneg_left (ha x) (sq_nonneg u),
    mul_le_mul_of_nonneg_right (halfBound hm hub) (q_nonneg x)]

lemma unitH {A : M N} {u : ℝ} (h : half A u) : IsUnit (H A u) := by
  apply unit_of_null
  intro x hx
  rw [H,add_mulVec,one_mulVec,smul_mulVec,add_eq_zero_iff_neg_eq] at hx
  by_contra hh
  have hu := h x
  rw [← hx,q_neg] at hu
  linarith only [hu,q_pos hh]

lemma L_eq {A : M N} {u : ℝ} (h : half A u) (x : V N) :
    L A u *ᵥ x = (u:ℂ) • (A *ᵥ ((H A u)⁻¹ *ᵥ x)) := by
  have w : H A u *ᵥ ((H A u)⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (unitH h)),
      one_mulVec]
  unfold L
  rw [sub_mulVec,one_mulVec]
  conv_lhs at w => lhs; unfold H
  rw [add_mulVec,one_mulVec,smul_mulVec] at w
  exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans w).symm

lemma hermitianP {A : Fin D → M N} (ha : ∀ i, (A i).IsHermitian) (u : ℝ) :
    (P A u).IsHermitian := by
  refine isHermitian_one.sub ?_
  apply show (∑ i, L (A i) u)ᴴ = ∑ i, L (A i) u → (∑ i, L (A i) u).IsHermitian from id
  rw [conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  have hs : IsSelfAdjoint (u:ℂ) := by simp [IsSelfAdjoint,Complex.star_def]
  exact (isHermitian_one.sub (isHermitian_one.add ((ha i).smul hs)).inv).eq

lemma base (A : Fin D → M N) : P A 0 = 1 := by simp [P,L,H]

lemma inverseCont {A : M N} {u : ℝ} (h : half A u) :
    ContinuousAt (fun t => (H A t)⁻¹) u := by
  have ne := ((isUnit_iff_isUnit_det _).mp (unitH h)).ne_zero
  have hi : ContinuousAt Ring.inverse (H A u).det := by
    simp only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ne
  have c : Continuous (fun t : ℝ => H A t) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  exact (continuousAt_matrix_inv _ hi).comp c.continuousAt

lemma continuousP {m : ℝ} {A : Fin D → M N} (hm : 0 < m)
    (ha : ∀ i x, q (A i *ᵥ x) ≤ m^2 * q x) :
    Continuous (fun t : Set.Icc (-(1/(2*m))) (1/(2*m)) => P A t.val) := by
  refine continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_const.sub ?_)
  rw [continuous_iff_continuousAt]
  intro t
  exact (inverseCont (half_of_bound hm (abs_le.mpr t.property) (ha i))).comp
    continuous_subtype_val.continuousAt

end
end Sesame7.Bass
