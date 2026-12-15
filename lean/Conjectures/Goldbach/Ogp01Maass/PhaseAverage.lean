import Conjectures.Goldbach.Ogp01Maass.PhaseGrid
import Conjectures.Goldbach.Ogp01Maass.PacketModel

namespace MaassReduction.Harcos
open Finset DeltaShift
open scoped ComplexConjugate

lemma model_average {q d b c : ℕ} {s : Finset ℕ} {f : ℂ → ℂ} {z a : ℕ → ℂ} {L A B : ℝ}
    (hl : 0 ≤ L) (hz : ∀ i ∈ s, 0 < (z i).im) (ha : (∑ i ∈ s, ‖a i‖) ≤ A)
    (hb : (∑ i ∈ s, ‖a i‖ * cost q 1 (z i)) ≤ B)
    (hc : ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      ‖average q (fun m => (f ((m:ℂ)/q + (b:ℂ)/d + z) - f ((m:ℂ)/q + (c:ℂ)/d + z)) *
        conj (f ((m:ℂ)/q + w)))‖ ≤ L * (cost q 1 z + cost q 1 w)) :
    ‖average q (phaseProduct (fun x => ∑ i ∈ s, a i * f ((-x:ℝ) + z i)) d b c q)‖ ≤ 2*L*A*B := by
  let F := fun i j m : ℕ => (f ((m:ℂ)/q + (b:ℂ)/d + z i) - f ((m:ℂ)/q + (c:ℂ)/d + z i)) *
    conj (f ((m:ℂ)/q + z j))
  let P := fun x : ℝ => ∑ i ∈ s, a i * f ((-x:ℝ) + z i)
  have hex (m : ℕ) : phaseProduct P d b c q m =
      ∑ i ∈ s, ∑ j ∈ s, (a i * conj (a j)) * F i j m := by
    simp only [phaseProduct,P,neg_neg,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_natCast,
      ← sum_sub_distrib,map_sum,map_mul,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold F
    ring
  have he : average q (phaseProduct P d b c q) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * conj (a j)) * average q (F i j) := by
    unfold average
    simp_rw [hex]
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, mul_div_assoc]
  change ‖average q (phaseProduct P d b c q)‖ ≤ _
  rw [he]
  let X := ∑ i ∈ s, ‖a i‖
  let Y := ∑ i ∈ s, ‖a i‖ * cost q 1 (z i)
  have hx : 0 ≤ X := sum_nonneg fun _ _ => norm_nonneg _
  have hy : 0 ≤ Y := sum_nonneg fun _ _ => by unfold cost; positivity
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ 2*L)) hb hy (mul_nonneg (by positivity) (hx.trans ha)))
  change _ ≤ 2*L*X*Y
  rw [show 2*L*X*Y = L*(Y*X + X*Y) by ring]
  unfold X Y
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_add_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (hc (z i) (z j) (hz i hi) (hz j hj)) (by positivity)).trans_eq ?_
  ring

end MaassReduction.Harcos
