import Conjectures.Goldbach.Ogp01Maass.PhaseGrid
import Conjectures.Goldbach.Ogp01Maass.PacketModel

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift
open scoped ComplexConjugate

lemma avg_close {q : ℕ} (hq : 0 < q) {P V : ℕ → ℂ} {E : ℝ}
    (h : ∀ m, ‖P m - V m‖ ≤ E) : ‖average q P‖ ≤ E + ‖average q V‖ := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
  rw [average,average,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E (fun m _ => h m)).trans_eq
    (by rw [card_range,nsmul_eq_mul,mul_comm]))

lemma product_close {P V : ℝ → ℂ} {A : ℝ} (ha : 1 ≤ A) (hP : ∀ x, ‖P x‖ ≤ A)
    (hV : ∀ x, ‖P (-x) - V (-x)‖ ≤ 1) (d b c q m : ℕ) :
    ‖phaseProduct P d b c q m - phaseProduct V d b c q m‖ ≤ 6*A := by
  have ha0 := zero_le_one.trans ha
  have close (x y : ℝ) : ‖P (-x)*conj (P (-y)) - V (-x)*conj (V (-y))‖ ≤ 3*A := by
    have hv : ‖V (-y)‖ ≤ A+1 := by
      have h := norm_sub_le (P (-y)) (P (-y)-V (-y))
      rw [sub_sub_cancel] at h
      exact h.trans (add_le_add (hP _) (hV _))
    rw [show P (-x)*conj (P (-y)) - V (-x)*conj (V (-y)) =
      P (-x)*conj (P (-y)-V (-y)) + (P (-x)-V (-x))*conj (V (-y)) by rw [map_sub]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    exact (add_le_add (mul_le_mul (hP _) (hV _) (norm_nonneg _) ha0)
      (mul_le_mul (hV _) hv (norm_nonneg _) zero_le_one)).trans (by linarith)
  rw [phaseProduct,phaseProduct,sub_mul,sub_mul,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (close _ _) (close _ _)).trans_eq (by ring))

end MaassReduction.Harcos
end
