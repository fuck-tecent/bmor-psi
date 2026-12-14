import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Loss

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


structure Big (z : Params) (C : ℝ) : Prop where
  x : 2 ≤ z.X
  l : 4 ≤ z.L
  u : 1000 ≤ z.U
  c : C ≤ z.U
  sq : z.U^2 ≤ z.L

variable {z : Params} {C A : ℝ}

lemma Big.lp (hb : Big z C) : 0 < z.L := by linarith [hb.l]
lemma Big.up (hb : Big z C) : 0 < z.U := by linarith [hb.u]

lemma Big.low (hb : Big z C) (ha : 1 ≤ A) : 4 ≤ z.L^A :=
  hb.l.trans ((Real.rpow_one z.L).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hb.l]) ha))

lemma Big.mid (hb : Big z C) : 2 ≤ z.Y ∧ z.Y ≤ z.X := by
  have h1 := (one_le_div (pow_pos hb.up 2)).mpr hb.sq
  refine ⟨by linarith [Real.add_one_le_exp (z.L/z.U^2),show z.Y = Real.exp (z.L/z.U^2) from rfl],?_⟩
  have hx : 0 < z.X := by linarith [hb.x]
  apply (Real.le_log_iff_exp_le hx).mp
  exact div_le_self hb.lp.le (one_le_pow₀ (by linarith [hb.u]))

lemma Big.top_mass (hb : Big z C) (hm : Mertens C) :
    mass (primes z.X) - mass (primes z.Y) ≤ 2 * Real.log z.U + 2*C := by
  have h := (abs_le.mp (hm _ hb.mid.1)).1
  rw [Params.Y, Real.log_exp,Real.log_div hb.lp.ne' (pow_pos hb.up 2).ne',Real.log_pow] at h
  push_cast at h
  have h' : mass (primes z.X) - Real.log z.L ≤ C := (abs_le.mp (hm _ hb.x)).2
  change mass (primes z.X) - mass (primes (Real.exp (z.L/z.U^2))) ≤ _
  linarith only [h,h']

lemma Big.bottom_mass (hb : Big z C) (hm : Mertens C) (ha : 1 ≤ A) :
    mass (primes (z.L^A)) ≤ Real.log z.U + Real.log A + C := by
  have h := (abs_le.mp (hm _ ((show (2:ℝ) ≤ 4 by norm_num).trans (hb.low ha)))).2
  rw [Real.log_rpow hb.lp,Real.log_mul (zero_lt_one.trans_le ha).ne' (show Real.log z.L ≠ 0 from hb.up.ne')] at h
  change mass (primes (z.L^A)) ≤ Real.log (Real.log z.L) + Real.log A + C
  linarith only [h]

def cost (C A J K : ℝ) := Real.exp (J+K + 2*(3*C+Real.log A))
def weight (z : Params) (f g : ℕ → ℂ) (S T : Finset ℕ) :=
  density (penalty z f g S) (penalty z g f T)

lemma density_bound (hb : Big z C) (hm : Mertens C) (ha : 1 ≤ A)
    {f g : ℕ → ℂ} (hf : Raw f) (hg : Raw g) {S T : Finset ℕ} {J K : ℝ}
    (hs : mass S ≤ J) (ht : mass T ≤ K) :
    Real.exp (-(∑ p ∈ z.sift A, weight z f g S T p)) ≤
      cost C A J K * (1+z.U)^6 * target z f g := by
  have h := W_loss (A:=A) (g:=g) hf hb.mid.2 S
  have h' := W_loss (A:=A) (g:=f) hg hb.mid.2 T
  have hh : -(∑ p ∈ z.sift A, weight z f g S T p) ≤
      J+K + 2*(3*C+Real.log A) + 6 * Real.log z.U + (-W z f g-W z g f) := by
    simp only [weight,density,add_div,sum_add_distrib]
    linarith only [h,h',hs,ht,hb.top_mass hm,hb.bottom_mass hm ha]
  refine (Real.exp_le_exp.mpr hh).trans ?_
  have he : Real.exp (6 * Real.log z.U) = z.U^6 := by
    rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.exp_nat_mul,Real.exp_log hb.up]
  rw [Real.exp_add,Real.exp_add,he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb.up.le (by linarith : z.U ≤ 1+z.U) 6) (Real.exp_pos _).le) (Real.exp_pos _).le
end Ogp.Amp
