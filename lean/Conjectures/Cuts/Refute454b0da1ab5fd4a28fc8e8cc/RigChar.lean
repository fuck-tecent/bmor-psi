import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigChi

namespace TFI.Rig

open Finset
variable {q : ℕ} [Fact q.Prime]

theorem χ_shift (h8 : q % 8 = 3) (a b : ZMod q) :
    (∑ z, χ (z+a) * χ (z+b)) = (if a = b then (q : ℝ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    calc
      _ = ∑ z : ZMod q, ((1 : ℝ) - if z = -a then 1 else 0) := by
        refine sum_congr rfl fun z _ => ?_
        by_cases hz : z = -a
        · simp [hz]
        · rw [ite_eq_right hz, sub_zero, ← sq, χ_sq_nonzero (by simpa [eq_neg_iff_add_eq_zero] using hz)]
      _ = _ := by simp [sum_sub_distrib, ZMod.card]
  · let e := ((Equiv.addRight b).trans (Equiv.inv (ZMod q))).trans
      ((Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr hab)).trans (Equiv.addLeft 1))
    rw [ite_eq_right hab]
    calc
      _ = ∑ z : ZMod q, (χ (e z) - if z = -b then 1 else 0) := by
        refine sum_congr rfl fun z _ => ?_
        change _ = χ (1 + (a-b)*(z+b)⁻¹) - _
        by_cases hz : z = -b
        · simp [hz]
        · have hb : z+b ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using hz
          have he : z+a = (1 + (a-b)*(z+b)⁻¹) * (z+b) := by
            rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one]
            ring
          rw [ite_eq_right hz, sub_zero, he, χ_mul, mul_assoc, ← sq, χ_sq_nonzero hb, mul_one]
      _ = _ := by rw [sum_sub_distrib, e.sum_comp, χ_sum h8]; simp

private theorem Y_eq (h8 : q % 8 = 3) (z h : ZMod q) :
    Y z h = χ (h+z) - χ (h+ -z) := by
  rw [Y, add_comm z h, show z-h = -(h+ -z) by ring, χ_neg h8, sub_eq_add_neg]

theorem Y_orth (h8 : q % 8 = 3) {z w : ZMod q} (hz : χ z = 1) (hw : χ w = 1) :
    (∑ h, Y z h * Y w h) = if z = w then 2 * (q : ℝ) else 0 := by
  have hzw : z ≠ -w := fun h => by rw [h, χ_neg h8, hw] at hz; norm_num at hz
  have hwz : -z ≠ w := fun h => hzw (neg_eq_iff_eq_neg.mp h)
  simp only [Y_eq h8, sub_mul, mul_sub, sum_sub_distrib, χ_shift h8,
    ite_eq_right hzw, ite_eq_right hwz, neg_inj]
  split <;> ring

end TFI.Rig
