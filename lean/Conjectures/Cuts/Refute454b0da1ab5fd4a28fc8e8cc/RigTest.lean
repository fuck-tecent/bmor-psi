import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNorm

noncomputable section
namespace TFI.Rig
open Finset
variable {q : ℕ} [Fact q.Prime] {a : ZMod q}

def test (a z : ZMod q) : ℝ := if χ z = 1 then Y a z else 0

theorem test_supp (a : ZMod q) : supp (test a) :=
  fun _ hz => ite_eq_right hz

private theorem test_pair (h8 : q % 8 = 3) (ha : χ a = 1) (z : ZMod q) :
    test a z + test a (-z) = Y a z - (if z = 0 then 2 else 0) := by
  by_cases hz : z = 0
  · simp [hz,test,Y,ha]; norm_num
  have he : Y a (-z) = Y a z := by
    simp [Y,sub_eq_add_neg,add_comm]
  rw [ite_eq_right hz,sub_zero,test,test,he,χ_neg h8]
  rcases sq_eq_one_iff.mp (χ_sq_nonzero hz) with hp|hp <;> norm_num [hp]

theorem test_zero (h8 : q % 8 = 3) (ha : χ a = 1) : L (test a) 0 = -2 := by
  have hY : ∑ z, Y a z = 0 := by
    simp only [Y,sum_add_distrib]
    rw [show (∑ z, χ (a+z)) = ∑ z, χ z from Equiv.sum_comp (Equiv.addLeft a) χ,
      show (∑ z, χ (a-z)) = ∑ z, χ z from Equiv.sum_comp (Equiv.subLeft a) χ,
      χ_sum h8,add_zero]
  calc
    _ = ∑ z, (test a z + test a z) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : χ z = 1 <;> simp [Y,test,hz,mul_add]
    _ = ∑ z, (test a z + test a (-z)) := by
      rw [sum_add_distrib,sum_add_distrib,
        show (∑ z, test a (-z)) = ∑ z, test a z from Equiv.sum_comp (Equiv.neg _) _]
    _ = _ := by simp only [test_pair h8 ha,sum_sub_distrib,hY]; simp

theorem test_hit (h8 : q % 8 = 3) (ha : χ a = 1) : L (test a) a = 1 := by
  calc
    _ = ∑ z : ZMod q, if z = a then (1:ℝ) else 0 := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : χ z = 1
      · have hne : z + a ≠ 0 := by
          intro he
          rw [eq_neg_of_add_eq_zero_left he,χ_neg h8,ha] at hz
          norm_num at hz
        rw [test,ite_eq_left hz,Y,Y,add_comm a z,← neg_sub z a,χ_neg h8]
        rw [show (χ (z+a) + -χ (z-a)) * (χ (z+a) + χ (z-a)) =
          χ (z+a)^2 - χ (z-a)^2 by ring, χ_sq_nonzero hne,χ_sq]
        simp only [sub_eq_zero]
        split <;> norm_num
      · have hne : z ≠ a := by rintro rfl; contradiction
        simp [test,hz,hne]
    _ = _ := by simp

end TFI.Rig
