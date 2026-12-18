import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling

/- Corrected K07.1. We derive the phase error by peeling off it and
   Taylor-expanding the small relative displacement -iσ/t, so no
   asymptotic exchange within the growing double sum is needed.
   Background: NIST DLMF §5.11 and the centered triangle v1 release. -/

namespace Drift071
open Complex
noncomputable section

def shift (σ t : ℝ) : ℂ := -((σ / t : ℝ) : ℂ) * I

theorem shift_identity {σ t : ℝ} (ht : 0 < t) :
    ((t:ℂ)*I) * shift σ t = σ := by
  unfold shift
  rw [ofReal_div]
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  calc
    _ = -((t:ℂ)*(σ/t:ℂ)) * (I * I) := by ring
    _ = _ := by rw [I_mul_I, mul_div_cancel₀ _ hn]; ring

theorem principal {σ t : ℝ} (ht : 0 < t) :
    Complex.log ((σ:ℂ) + (t:ℂ)*I) =
      ((Real.log t:ℂ) + (Real.pi:ℂ)/2 * I) + Complex.log (1 + shift σ t) := by
  let a := (t:ℂ)*I
  let b := 1 + shift σ t
  have ha : a ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.ne') I_ne_zero
  have hr : b.re = 1 := by simp [b, shift]
  have hb : b ≠ 0 := fun h => by rw [h,zero_re] at hr; norm_num at hr
  have argA : a.arg = Real.pi / 2 := by
    apply arg_eq_pi_div_two_iff.mpr
    simp [a, ht]
  have argB := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr (show 0 ≤ b.re by rw [hr]; norm_num))
  have prod : (σ:ℂ) + (t:ℂ)*I = a*b := by
    unfold b a
    rw [mul_add, mul_one, shift_identity ht, add_comm]
  rw [prod, (log_mul_eq_add_log_iff ha hb).mpr (by
    rw [argA]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩)]
  unfold a b
  rw [log_ofReal_mul ht I_ne_zero, Complex.log_I]

def localErr (σ t : ℝ) : ℂ :=
  (σ - 1/2 + (t:ℂ)*I) * (Complex.log (1 + shift σ t) - shift σ t)
    + ((σ:ℂ) - 1/2) * shift σ t

theorem local_bound {σ t : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 2) (ht : 10 ≤ t) :
    ‖localErr σ t‖ ≤ 12 / t := by
  have hp : 0 < t := by linarith
  have u : ‖shift σ t‖ ≤ 2 / t := by
    simp only [shift, norm_mul, norm_neg, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg (div_nonneg hs hp.le)]
    exact div_le_div_of_nonneg_right hs' hp.le
  have hhalf : ‖shift σ t‖ ≤ 1 / 2 := u.trans ((div_le_iff₀ hp).mpr (by linarith))
  have r : ‖Complex.log (1 + shift σ t) - shift σ t‖ ≤ (2/t)^2 := by
    refine (norm_log_one_add_sub_self_le (show ‖shift σ t‖ < 1 by linarith)).trans ?_
    have h : (1 - ‖shift σ t‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - ‖shift σ t‖)]
      linarith
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg ‖shift σ t‖)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) u 2
    linarith
  have hf : ‖(σ:ℂ) - 1/2‖ ≤ 2 := by
    rw [show (σ:ℂ)-1/2 = ((σ-1/2:ℝ):ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg : ‖(σ:ℂ) - 1/2 + (t:ℂ)*I‖ ≤ 2*t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le, norm_I]
    linarith
  unfold localErr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hg r (norm_nonneg _) (by positivity))
    (mul_le_mul hf u (norm_nonneg _) (by norm_num))).trans (le_of_eq ?_)
  field_simp
  ring

end
end Drift071

namespace Drift071
open Complex
noncomputable section

def lead (σ t : ℝ) : ℂ :=
  (((σ - 1/2) * Real.log t - t * Real.pi / 2 : ℝ) : ℂ) +
  I * ((t * Real.log t - t + (σ - 1/2) * Real.pi / 2 : ℝ) : ℂ)

def root : ℝ := Real.sqrt (2 * Real.pi)
def rho (t : ℝ) : ℂ := 1/2 + (t:ℂ)*I

theorem expansion {σ t : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 2) (ht : 10 ≤ t) (r : ℂ)
    (hr : ‖r‖ ≤ 2/t)
    (hΓ : Gamma ((σ:ℂ) + (t:ℂ)*I) = (root:ℂ) * ((σ:ℂ) + (t:ℂ)*I) ^
      ((σ:ℂ) + (t:ℂ)*I - 1/2) * exp (-((σ:ℂ) + (t:ℂ)*I) + r)) :
    ∃ w : ℂ, ‖w‖ ≤ 14/t ∧
      Gamma ((σ:ℂ) + (t:ℂ)*I) = (root:ℂ) * exp (lead σ t + w) := by
  have hp : 0 < t := by linarith
  refine ⟨localErr σ t + r, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add (local_bound hs hs' ht) hr).trans ?_)
    rw [← add_div]
    norm_num
  have hn : (σ:ℂ) + (t:ℂ)*I ≠ 0 := by
    intro hh
    have := congrArg Complex.im hh
    simp at this
    exact hp.ne' this
  rw [hΓ, cpow_def_of_ne_zero hn, mul_assoc, ← exp_add, principal hp]
  congr 2
  unfold localErr lead
  push_cast
  linear_combination ((t:ℂ) * (Real.pi:ℂ) / 2) * I_mul_I + shift_identity (σ := σ) hp

def phase (y z : ℝ) : ℝ :=
  y * Real.log (2*y/(y+z)) + z * Real.log (2*z/(y+z)) - Real.pi/4

theorem split_phase {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (n : ℕ)
    (grid : (y+z) * Real.log (x/2) = 2 * Real.pi * (n:ℝ) + Real.pi/2) :
    y * Real.log y - y + (z * Real.log z - z) + (y+z)*Real.log x -
    ((y+z)*Real.log (y+z) - (y+z) + (2-1/2)*Real.pi/2) =
      phase y z + (n:ℝ) * (2 * Real.pi) := by
  have hp : 0 < y+z := by positivity
  rw [Real.log_div hx.ne' (by norm_num)] at grid
  unfold phase
  rw [Real.log_div (by positivity) hp.ne', Real.log_div (by positivity) hp.ne',
      Real.log_mul (by norm_num) hy.ne', Real.log_mul (by norm_num) hz.ne']
  linear_combination grid

theorem lead_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (n : ℕ)
    (grid : (y+z) * Real.log (x/2) = 2 * Real.pi * (n:ℝ) + Real.pi/2) :
    lead (1/2) y + lead (1/2) z + I * (((y+z) * Real.log x : ℝ):ℂ) - lead 2 (y+z) =
      (((Real.log (y+z) * (-3/2) : ℝ)):ℂ) + I * (phase y z : ℂ) +
        (n:ℂ) * (2 * (Real.pi:ℂ) * I) := by
  have h := congrArg Complex.ofReal (split_phase hx hy hz n grid)
  unfold lead
  push_cast at h ⊢
  linear_combination I * h
end
end Drift071

namespace Drift071
open Complex
noncomputable section

def Upper : Prop := ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 2 → 10 ≤ t →
  ∃ w : ℂ, ‖w‖ ≤ 14/t ∧
    Gamma ((σ:ℂ) + (t:ℂ)*I) = (root:ℂ) * exp (lead σ t + w)

def kernel (x y z : ℝ) : ℂ :=
  Gamma (rho y) * Gamma (rho z) * exp (I * (((y+z)*Real.log x:ℝ):ℂ)) /
  Gamma (1+rho y+rho z)
def model (y z : ℝ) : ℂ :=
  ((root * (y+z)^(-3/2:ℝ):ℝ):ℂ) * exp (I * (phase y z:ℂ))
def envelope : ℝ := root * (28 * Real.exp 4)

theorem root_pos : 0 < root := by unfold root; positivity

theorem ratio (h : Upper) {x y z : ℝ} (hx : 0 < x) (hy : 10 ≤ y) (hz : 10 ≤ z) (n : ℕ)
    (grid : (y+z) * Real.log (x/2) = 2 * Real.pi * (n:ℝ) + Real.pi/2) :
    ∃ w : ℂ, ‖w‖ ≤ 4 ∧ ‖w‖ ≤ 28 * (1/y+1/z) ∧
      kernel x y z = model y z * exp w := by
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have up : 0 < y+z := by positivity
  obtain ⟨a, hA, ea⟩ := h (1/2) y (by norm_num) (by norm_num) hy
  obtain ⟨b, hB, eb⟩ := h (1/2) z (by norm_num) (by norm_num) hz
  obtain ⟨c, hC, ec⟩ := h 2 (y+z) (by norm_num) le_rfl (by linarith)
  have hn : ‖a+b-c‖ ≤ 14/y + 14/z + 14/(y+z) := by
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)
  refine ⟨a+b-c, hn.trans ?_, hn.trans ?_, ?_⟩
  · have h1 : 14/y ≤ 14/10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
    have h2 : 14/z ≤ 14/10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz
    have h3 : 14/(y+z) ≤ 14/20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · have h3 : 14/(y+z) ≤ 14/y := div_le_div_of_nonneg_left (by norm_num) yp (by linarith)
    have h2 : 0 ≤ 14/z := by positivity
    simp only [div_eq_mul_inv] at h3 h2 ⊢
    linarith only [h3,h2]
  have e1 : Gamma (rho y) = (root:ℂ)*exp (lead (1/2) y + a) := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat, rho] using ea
  have e2 : Gamma (rho z) = (root:ℂ)*exp (lead (1/2) z + b) := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat, rho] using eb
  have e3 : Gamma (1 + rho y + rho z) = (root:ℂ)*exp (lead 2 (y+z) + c) := by
    rw [← ec]
    congr 1
    unfold rho
    push_cast
    ring
  let P := lead (1/2) y + lead (1/2) z + I * (((y+z) * Real.log x : ℝ):ℂ) - lead 2 (y+z)
  have er : (root:ℂ) ≠ 0 := ofReal_ne_zero.mpr root_pos.ne'
  unfold kernel
  rw [e1,e2,e3]
  calc
    _ = (root:ℂ) * exp (P + (a+b-c)) := by
      rw [show P + (a+b-c) =
        (lead (1/2) y + a) + (lead (1/2) z + b) + I * (((y+z) * Real.log x : ℝ):ℂ) -
          (lead 2 (y+z) + c) from by unfold P; ring]
      simp only [exp_sub, exp_add]
      field_simp
    _ = _ := by
      unfold P model
      rw [lead_identity hx yp zp n grid, exp_add, exp_add, exp_nat_mul_two_pi_mul_I,
        mul_one, exp_add, Real.rpow_def_of_pos up]
      simp only [ofReal_mul, ofReal_exp]
      ring

theorem pointwise (h : Upper) {x y z : ℝ} (hx : 0 < x) (hy : 10 ≤ y) (hz : 10 ≤ z) (n : ℕ)
    (grid : (y+z) * Real.log (x/2) = 2 * Real.pi * (n:ℝ) + Real.pi/2) :
    ‖kernel x y z - model y z‖ ≤ envelope*(y+z)^(-3/2:ℝ)*(1/y + 1/z) := by
  obtain ⟨w, hw, hw', he⟩ := ratio h hx hy hz n grid
  have h1 : ‖exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  have h2 : ‖exp w - 1‖ ≤ 28 * (1/y + 1/z) * Real.exp 4 :=
    h1.trans (mul_le_mul hw' (Real.exp_le_exp.mpr hw) (by positivity)
      (by have : 0 < y := by linarith
          have : 0 < z := by linarith
          positivity))
  have hm : ‖model y z‖ = root * (y+z)^(-3/2:ℝ) := by
    have r := root_pos
    have yz : 0 < y+z := by linarith
    unfold model
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm I,
        norm_exp_ofReal_mul_I, mul_one]
  rw [he, ← mul_sub_one, norm_mul]
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (le_of_eq ?_)
  rw [hm]
  unfold envelope
  ring
end
end Drift071

namespace Drift071
open Finset
noncomputable section
theorem root_step (x : ℝ) (hx : 1 ≤ x) :
    1 / (x * Real.sqrt x) ≤ 6 * (1 / Real.sqrt x - 1 / Real.sqrt (x+1)) := by
  have xp : 0 < x := by linarith
  have hp : 0 < Real.sqrt x := by positivity
  have hq : 0 < Real.sqrt (x+1) := by positivity
  have a := Real.sq_sqrt xp.le
  have b := Real.sq_sqrt (show 0 ≤ x+1 by positivity)
  have gap : (Real.sqrt (x+1) - Real.sqrt x) * (Real.sqrt (x+1) + Real.sqrt x) = 1 := by
    nlinarith only [a,b]
  have prod : Real.sqrt (x+1) * (Real.sqrt (x+1) + Real.sqrt x) ≤ 6*x := by
    nlinarith only [a,b,hx,sq_nonneg (Real.sqrt (x+1) - Real.sqrt x)]
  have key : Real.sqrt (x+1) ≤ 6*x*(Real.sqrt (x+1) - Real.sqrt x) := by
    apply (mul_le_mul_iff_left₀ (show 0 < Real.sqrt (x+1) + Real.sqrt x by positivity)).mp
    rw [mul_assoc (6*x), gap, mul_one]
    exact prod
  field_simp
  linarith only [key]

theorem series (M : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    ∑ j : Fin M, 1 / ((x + (j.val : ℝ)) * Real.sqrt (x + j.val)) ≤
      6 / Real.sqrt x := by
  let g (n : ℕ) := 1 / Real.sqrt (x + n)
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => 1 / ((x + n) * Real.sqrt (x+n)))]
  calc
    _ ≤ ∑ j ∈ range M, 6 * (g j - g (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      simpa only [g, Nat.cast_add, Nat.cast_one, ← add_assoc] using
        root_step (x + j) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub']
      have h : 0 ≤ g M := by unfold g; positivity
      have e : g 0 = 1 / Real.sqrt x := by simp [g]
      rw [e]
      simp only [div_eq_mul_inv]
      linarith only [h]

theorem transfer (x L z B : ℝ) (hx : 0 < x) (hL : 0 < L)
    (hz : x / L ≤ z) (hb : 0 ≤ B) :
    B * z ^ (-3/2 : ℝ) ≤ B*L*Real.sqrt L * (1 / (x * Real.sqrt x)) := by
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hx hL) hz
    (show (-3/2:ℝ) ≤ 0 by norm_num)) hb).trans (le_of_eq ?_)
  rw [show (-3/2:ℝ) = -(1+1/2:ℝ) by norm_num, Real.rpow_neg (div_pos hx hL).le,
    Real.div_rpow hx.le hL.le, Real.rpow_add hx, Real.rpow_add hL, Real.rpow_one,
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, inv_div]
  ring

theorem single_ledger (M : ℕ) (L : ℝ) (hL : 1 ≤ L) (y : Fin M → ℝ)
    (hy : ∀ i, (L+(i.val:ℝ))/L ≤ y i) :
    ∑ i, ∑ j, (y i + y j)^(-3/2:ℝ) * (1/y i) ≤ 36 * L ^ 2 := by
  have hp : 0 < L := by linarith
  have low (i : Fin M) : 0 < L + (i.val:ℝ) := by positivity
  have row (i : Fin M) : ∑ j, (y i + y j)^(-3/2:ℝ) ≤ L*Real.sqrt L * (6/Real.sqrt (L+i.val)) := by
    calc
      _ ≤ ∑ j : Fin M, L*Real.sqrt L *
          (1 / (((L+i.val)+j.val) * Real.sqrt ((L+i.val)+j.val))) := by
        apply sum_le_sum
        intro j _
        have h : ((L+i.val)+j.val) / L ≤ y i + y j := by
          apply le_trans _ (add_le_add (hy i) (hy j))
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hp.le
        simpa only [one_mul] using transfer _ _ _ 1 (by positivity) hp h (by norm_num)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (series M (L+i.val)
          (by linarith [Nat.cast_nonneg (α := ℝ) i.val])) (by positivity)
  calc
    _ ≤ ∑ i : Fin M, (6*L^2*Real.sqrt L) *
        (1/((L+i.val)*Real.sqrt (L+i.val))) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul]
      have hk : 1 / y i ≤ L/(L+i.val) := by
        simpa only [one_div, inv_div] using
          (one_div_le_one_div_of_le (div_pos (low i) hp) (hy i))
      have hi : 0 < y i := lt_of_lt_of_le (div_pos (low i) hp) (hy i)
      refine (mul_le_mul (row i) hk (by positivity) (by positivity)).trans (le_of_eq ?_)
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (series M L hL) (by positivity :
        0 ≤ 6 * L ^ 2 * Real.sqrt L)).trans (le_of_eq ?_)
      have hr : 0 < Real.sqrt L := by positivity
      field_simp
      ring

theorem ledger (M : ℕ) (L : ℝ) (hL : 1 ≤ L) (y : Fin M → ℝ)
    (hy : ∀ i, (L+(i.val:ℝ))/L ≤ y i) :
    ∑ i, ∑ j, (y i + y j)^(-3/2:ℝ) * (1/y i + 1/y j) ≤ 72 * L ^ 2 := by
  have h := single_ledger M L hL y hy
  have g : ∑ i, ∑ j, (y i + y j)^(-3/2:ℝ) * (1/y j) ≤ 36 * L ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_comm (y i)]
  simp only [mul_add, sum_add_distrib]
  linarith only [h,g]
end
end Drift071

namespace Drift071
open Finset
noncomputable section

theorem grid (M : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (first : ℕ) (hf : first = ⌈10*L/(2*Real.pi)-1/8⌉₊) :
    let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
    (∀ i, 10 ≤ γ i ∧ (L+(i.val:ℝ))/L ≤ γ i) ∧
    ∀ i j, ∃ n : ℕ, (γ i+γ j)*L = 2*Real.pi*n + Real.pi/2 := by
  intro γ
  have hp : 0 < L := by linarith
  have hpi := Real.pi_gt_three
  have ht : 10*L/(2*Real.pi)-1/8 ≤ (first:ℝ) := hf.symm ▸ Nat.le_ceil _
  have h0 : 10 * L ≤ ((first:ℝ) + 1/8) * (2*Real.pi) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  constructor
  · intro i
    have h1 : 10 * L + (i.val:ℝ) ≤ 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8) := by
      rw [Nat.cast_add]
      nlinarith only [h0,mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val)
        (show 0 ≤ 2*Real.pi-1 by linarith)]
    constructor
    · exact (le_div_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    · exact div_le_div_of_nonneg_right (by linarith) hp.le
  · intro i j
    refine ⟨first+i.val+(first+j.val), ?_⟩
    unfold γ
    rw [add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']
    push_cast
    ring

theorem sweep (ex : Upper) (N M first : ℕ) (hN : 16 ≤ N) (L : ℝ)
    (hLe : L = Real.log ((N:ℝ)/2)) (hf : first = ⌈10*L/(2*Real.pi)-1/8⌉₊) :
    let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
    let err : ℝ → ℝ → ℝ := fun y z => ‖kernel (N:ℝ) y z - model y z‖
    (∀ i j : Fin M, err (γ i) (γ j) ≤
      (envelope*72)*(γ i+γ j)^(-3/2:ℝ)*(1/γ i+1/γ j)) ∧
    (∑ i : Fin M, ∑ j : Fin M, err (γ i) (γ j)) ≤ (envelope*72)*L^2 := by
  intro γ err
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hL : 1 ≤ L := by
    rw [hLe]
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (N:ℝ)/2 by linarith [Real.exp_one_lt_three])
    rwa [Real.log_exp] at h
  have hh := grid M L hL first hf
  have hy (i : Fin M) : 10 ≤ γ i := (hh.1 i).1
  have hq : 0 < envelope := by unfold envelope; exact mul_pos root_pos (by positivity)
  have hpoint (i j : Fin M) : err (γ i) (γ j) ≤
      envelope * (γ i + γ j) ^ (-3/2:ℝ)*(1/γ i + 1/γ j) := by
    obtain ⟨n, hn⟩ := hh.2 i j
    exact pointwise ex hp (hy i) (hy j) n (by rw [← hLe]; exact hn)
  constructor
  · intro i j
    have hi : 0 < γ i := by linarith [hy i]
    have hj : 0 < γ j := by linarith [hy j]
    refine (hpoint i j).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : envelope ≤ envelope*72) (by positivity))
      (by positivity)
  · have b := ledger M L hL γ (fun i => (hh.1 i).2)
    calc
      _ ≤ ∑ i, ∑ j, envelope*((γ i + γ j)^(-3/2:ℝ)*(1/γ i + 1/γ j)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [← mul_assoc]
        exact hpoint i j
      _ ≤ _ := by
        rw [mul_assoc envelope 72]
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left b hq.le
end
end Drift071

namespace Drift071
open AnalyticNumberTheory.AnalyticTools.Gamma

/- Use the registered complex Stirling identity and its explicit vertical
   strip remainder, due to lixiang90 and contributors, via the upstream
   verified module. All lattice estimates above are independent of it. -/
theorem stirling_input : Upper := by
  intro σ t h0 h2 ht
  have hp : 0 < t := by linarith
  have hv : 1 ≤ |t| := by rw [abs_of_pos hp]; linarith
  refine expansion h0 h2 ht (stirlingRemainder ((σ:ℂ)+(t:ℂ)*Complex.I)) ?_
    (complex_gamma_eq_stirling (add_mul_I_mem_slitPlane σ hp.ne'))
  refine (norm_stirlingRemainder_strip_le (σ₁ := 0) (σ₂ := 2) ⟨h0,h2⟩ hv).trans ?_
  rw [abs_of_pos hp]
  norm_num
  field_simp
  norm_num
end Drift071

open Drift071 in
theorem Conjectures.TriangleLogSaving.K071V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let first := ⌈10*L/(2*Real.pi)-1/8⌉₊
let last := ⌊Real.sqrt X/(2*Real.pi)-1/8⌋₊
let M := last+1-first
let γ : Fin M → ℝ := fun i => 2*Real.pi*(((first+i.val:ℕ):ℝ)+1/8)/L
let ρ : ℝ → ℂ := fun y => 1/2+(y:ℂ)*Complex.I
let err : ℝ → ℝ → ℝ := fun y z =>
 let u := y+z
 let H : ℂ := Complex.Gamma (ρ y)*Complex.Gamma (ρ z)*e (u*Real.log N)/
   Complex.Gamma (1+ρ y+ρ z)
 let H₀ : ℂ := ((Real.sqrt (2*Real.pi)*u^(-3/2:ℝ):ℝ):ℂ)*
   e (y*Real.log (2*y/u)+z*Real.log (2*z/u)-Real.pi/4)
 ‖H-H₀‖
(∀ i j : Fin M, err (γ i) (γ j) ≤
 C*(γ i+γ j)^(-3/2:ℝ)*(1/γ i+1/γ j)) ∧
(∑ i : Fin M, ∑ j : Fin M, err (γ i) (γ j)) ≤ C*L^2) := by
  intro e
  refine ⟨envelope*72, mul_pos (mul_pos root_pos (by positivity)) (by norm_num), ?_⟩
  intro N hN X L first last M γ ρ err
  exact sweep stirling_input N M first hN L rfl rfl
