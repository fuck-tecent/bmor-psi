import Conjectures.TriangleLogSaving.SF9.Parameters
import Conjectures.Goldbach.AlpogeWangPrimeBoxSaffariVaughanWindowTransfer

/- Saffari-Vaughan transfer as formalized in the Goldbach community library. -/
noncomputable section
open MeasureTheory
namespace SquareWindow

def relativeC (C B : ℝ) := 9 * 5 * (27*C^2*B) * 8

lemma relative_bound {X H v C B : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (hc : 0 < C) (hz : ZetaBound C) (hb : 0 < B) (hm : MvBound B)
    (hv : v ∈ Set.Icc (0:ℝ) (2*H/X)) :
    (∫ x in Set.Icc X (3*X), ‖stretch (cut X H) (cap X) v x‖^2) ≤
    relativeC C B * budget X H := by
  have hx₀ : 0 < X := by linarith
  have hh₀ : 0 < H := by linarith
  have hv' : v ≤ 2/(X/H) := by
    rw [div_div_eq_mul_div]
    exact hv.2
  have ht : 1 ≤ X/H := (one_le_div hh₀).mpr hhx
  have hs := spectral_bound (D := cut X H) hv.1 hv' ht hc hz hb hm (cap_pos hx)
  apply (profile_window (stretch_reg _ _ hv.1) hx₀).trans
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  unfold relativeC
  have h := mul_le_mul_of_nonneg_left (scale_final hx hh)
    (show 0 ≤ 9 * 5 * (27*C^2*B) by positivity)
  linarith

lemma large_bound (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X H : ℝ), 2 ≤ X → 1 ≤ H → H ≤ X →
      (∫ x in Set.Icc X (2*X), ‖big (cut X H) (cap X) (x+H) - big (cut X H) (cap X) x‖^2)
        ≤ K * budget X H := by
  obtain ⟨C,hc,hz⟩ := zeta_input rh
  obtain ⟨B,hb,hm⟩ := mv_input
  have hrel : 0 < relativeC C B := by unfold relativeC; positivity
  refine ⟨10 * relativeC C B, by positivity, ?_⟩
  intro X H hx hh hhx
  have hx₀ : 0 < X := by linarith
  have hh₀ : 0 < H := by linarith
  rw [mul_assoc]
  exact Conjectures.Goldbach.AlpogeWangPrimeBoxSaffariVaughanWindowTransfer
    (big (cut X H) (cap X)) X H (relativeC C B * budget X H) (cap X)
    (big_meas _ _) hx₀ hh₀ hhx (mul_nonneg hrel.le (budget_ge hx₀)) (by positivity)
    (big_norm _ _) (fun _ hv => relative_bound hx hh hhx hc hz hb hm hv)

lemma big_int (D N : ℕ) (X H : ℝ) :
    IntegrableOn (fun x => ‖big D N (x+H) - big D N x‖^2) (Set.Icc X (2*X)) := by
  have hm := big_meas D N
  have hmi : Measurable (fun x => ‖big D N (x+H) - big D N x‖^2) :=
    (((hm.comp (measurable_id.add_const H)).sub hm).norm.pow_const 2)
  apply IntegrableOn.of_bound (by simp) hmi.aestronglyMeasurable (((N:ℝ)+N)^2)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (big_norm _ _ _) (big_norm _ _ _))) 2

end SquareWindow
end
