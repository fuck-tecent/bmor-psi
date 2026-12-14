import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Herm
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.L14
namespace KcShift95.Transfer
open scoped BigOperators
open Classical KcSec10.W
noncomputable section

def wfac (P : PrmW) (u u' : (ℕ × ℕ) × ℕ) : ℝ :=
  (cellTW P.U P.T).w (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2)
    ((u.1.1 / u.2) * u'.1.2) ((u'.1.1 / u'.2) * u.1.2)

lemma K_Tw_factor (P : PrmW) (u u' : (ℕ × ℕ) × ℕ) :
    K_Tw P u u' = (wfac P u u' : ℂ) * K_T0 P u u' := by
  unfold K_Tw K_T0 wfac
  dsimp only
  split_ifs <;> ring

lemma norm_K_Tw_le (P : PrmW) (u u' : (ℕ × ℕ) × ℕ) :
    ‖K_Tw P u u'‖ ≤ ‖K_T0 P u u'‖ := by
  rw [K_Tw_factor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ wfac P u u' := (cellTW P.U P.T).nonneg _ _ _ _
  have h1 : wfac P u u' ≤ 1 := (cellTW P.U P.T).le_one _ _ _ _
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

def rowMass (P : PrmW) (w : ℕ → (ℕ × ℕ) × ℕ → ℝ) : ℝ :=
  κ_J P * ∑ g ∈ Finset.range P.N.natAbs, ∑ u ∈ S_fiber P g,
    w g u * ∑ u' ∈ S_fiber P g, ‖K_T0 P u u'‖

/-- Absolute bad-row domination is valid for arbitrary cell masks, not just separated labels. -/
theorem weighted_excision (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u)
    (f : (ℕ × ℕ) × ℕ → ℂ) (F : ℝ) (hF : 0 ≤ F) (hf : ∀ u, ‖f u‖ ≤ F)
    (wG wE : ℕ → (ℕ × ℕ) × ℕ → ℝ)
    (hwG : ∀ g u, 0 ≤ wG g u) (hwE : ∀ g u, 0 ≤ wE g u)
    (hcover : ∀ g u, f u ≠ 0 →
      ¬ (goodState P u.2 (r_fib P g u.1) ∧ P.ext u.2 (r2_fib P g u.1)) →
      1 ≤ wG g u + wE g u) :
    ‖(∑ g ∈ Finset.range P.N.natAbs, (κ_J P : ℂ) *
       ∑ u ∈ S_fiber P g, ∑ u' ∈ S_fiber P g, star (f u) * K_Tw P u u' * f u') -
      (∑ g ∈ Finset.range P.N.natAbs, (κ_J P : ℂ) *
       ∑ u ∈ S_fiber P g, ∑ u' ∈ S_fiber P g, star (f u) * K_Aw P g u u' * f u')‖ ≤
      2 * F ^ 2 * rowMass P wG + 2 * F ^ 2 * rowMass P wE := by
  have hκ : 0 ≤ κ_J P := by
    unfold κ_J Vp KcThm26.Vmass
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun p _ => by positivity) _)
  have h1 := KcThm26.BadB.L1_reduction (Finset.range P.N.natAbs) (S_fiber P) (κ_J P) F hκ hF f
    (K_Tw P) (K_Aw P)
    (fun g u => goodState P u.2 (r_fib P g u.1) ∧ P.ext u.2 (r2_fib P g u.1))
    (fun g u => wG g u + wE g u) hf
    (fun u u' => by rw [K_Tw_herm P hψ, norm_star])
    (fun g u u' h₁ h₂ => by exact if_pos ⟨h₁, h₂⟩)
    (fun g u u' h => by exact if_neg h)
    (fun g u => add_nonneg (hwG g u) (hwE g u)) hcover
  refine h1.trans ?_
  have hmain : ∑ g ∈ Finset.range P.N.natAbs, ∑ u ∈ S_fiber P g,
      (wG g u + wE g u) * ∑ u' ∈ S_fiber P g, ‖K_Tw P u u'‖ ≤
      (∑ g ∈ Finset.range P.N.natAbs, ∑ u ∈ S_fiber P g,
        wG g u * ∑ u' ∈ S_fiber P g, ‖K_T0 P u u'‖) +
      (∑ g ∈ Finset.range P.N.natAbs, ∑ u ∈ S_fiber P g,
        wE g u * ∑ u' ∈ S_fiber P g, ‖K_T0 P u u'‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u' _ => norm_K_Tw_le P u u') (add_nonneg (hwG g u) (hwE g u))
  have h2 := mul_le_mul_of_nonneg_left hmain hκ
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * F ^ 2)
  refine h3.trans (le_of_eq ?_)
  unfold rowMass
  ring
end
end KcShift95.Transfer
