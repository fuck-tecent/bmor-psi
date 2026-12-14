import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Stage
import Conjectures.Goldbach.GmDirichletZeroCount

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {N m q : ℕ} [NeZero q] {w : ℝ → ℝ} {H T X : ℝ}

lemma Big.logprod (b : Big H) (hq : log (q:ℝ) ≤ H^200) (hX : 0 < X)
    (hhi : X ≤ H^2000) : log ((q:ℝ)*X) ≤ H^201 := by
  have hp := b.pos
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [Real.log_mul hq0.ne' hX.ne']
  have h : log X ≤ H^2 := by
    refine (Real.log_le_log hX hhi).trans ?_
    rw [Real.log_pow,sq H]
    exact mul_le_mul (le_trans (by norm_num) b.huge) (Real.log_le_self hp.le)
      (Real.log_nonneg b.one) hp.le
  exact (add_le_add hq h).trans (b.sum (by decide) (by decide))

lemma Big.count_rhs (b : Big H) (hx : 2 ≤ X) (hq : log (q:ℝ) ≤ H^200) (hhi : X ≤ H^2000) :
    X/π * log ((q:ℝ)*X / (2*π*exp 1)) + (0.35*log ((q:ℝ)*X)+6.5) ≤ X*H^202 := by
  have hp := b.pos
  have hX : 0 < X := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have h2 := b.logprod hq hX hhi
  have ha : X/π * log ((q:ℝ)*X / (2*π*exp 1)) ≤ X*H^201 := by
    have hh : 1 ≤ 2*π*exp 1 := one_le_mul_of_one_le_of_one_le
      (by linarith [pi_gt_three]) (Real.one_le_exp_iff.mpr (by norm_num))
    refine LE.le.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (by positivity) (div_le_self (by positivity) hh)).trans h2)
      (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (div_le_self hX.le (by linarith [pi_gt_three])) (by positivity)
  have h1 : 0.35*log ((q:ℝ)*X)+6.5 ≤ X*H^201 := by
    have hd : 10^6 ≤ H^201 := b.huge.trans (b.hp (by decide))
    linarith only [h2,hd,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ H^201)]
  refine (add_le_add ha h1).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (b.sum (by decide) (by decide)) hX.le

def IsZ (χ : DirichletCharacter ℂ q) (z : ℂ) :=
  0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0

theorem Big.low (b : Big H) {χ : DirichletCharacter ℂ q} (hc : χ.IsPrimitive)
    (hq : log (q:ℝ) ≤ H^200) (hx : 2 ≤ X) (hhi : X ≤ H^2000)
    (f : ℂ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ z, f z ≠ 0 → IsZ χ z ∧ |z.im| ≤ X ∧
      ‖f z‖ ≤ (analyticOrderNatAt χ.LFunction z:ℝ)*A) :
    Summable f ∧ ‖∑' z, f z‖ ≤ X*H^202*A := by
  obtain ⟨Z,hZ,hnum⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hc X hx
  have hfin : ∀ z ∉ Z, f z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨⟨h1,h2,h3⟩,ht,_⟩ := hs z hne
    exact hz ((hZ z).mpr ⟨h1,h2,ht,h3⟩)
  refine ⟨summable_of_ne_finset_zero hfin,?_⟩
  rw [tsum_eq_sum hfin]
  calc
    _ ≤ ∑ z ∈ Z, ‖f z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z:ℝ)*A := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : f z = 0
      · rw [hz,norm_zero];positivity
      · exact (hs z hz).2.2
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum]
      apply mul_le_mul_of_nonneg_right _ hA
      exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hnum)).trans
        (b.count_rhs hx hq hhi)

end SmoothCOne
