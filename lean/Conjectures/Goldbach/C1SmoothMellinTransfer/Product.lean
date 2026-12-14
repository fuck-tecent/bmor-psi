import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Cube
import Conjectures.Goldbach.C1SmoothMellinTransfer.Veil
import Conjectures.Goldbach.C1SmoothMellinTransfer.Laplace

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {H L : ℝ} {m N : ℕ} {w : ℝ → ℝ}

lemma cube_point {f g : ℝ → ℂ} {A B t u : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : |u|^3*‖f u‖ ≤ A) (hg : |t-u|^3*‖g (t-u)‖ ≤ B) :
    ‖(|t|^3:ℝ) • (f u*g (t-u))‖ ≤ (8*A)*‖g (t-u)‖ + (8*B)*‖f u‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |t|^3),norm_mul]
  have ht : |t| ≤ |u|+|t-u| :=
    by linarith [abs_sub_abs_le_abs_sub t u]
  rcases le_total |t-u| |u| with h|h
  · refine LE.le.trans ?_ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ (2*|u|)^3*(‖f u‖*‖g (t-u)‖) := by gcongr; linarith
      _ = (8*(|u|^3*‖f u‖))*‖g (t-u)‖ := by ring
      _ ≤ _ := by gcongr
  · refine LE.le.trans ?_ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ (2*|t-u|)^3*(‖f u‖*‖g (t-u)‖) := by gcongr; linarith
      _ = (8*(|t-u|^3*‖g (t-u)‖))*‖f u‖ := by ring
      _ ≤ _ := by gcongr

lemma cube_integral {f g : ℝ → ℂ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hi : Integrable f) (hj : Integrable g)
    (hf : ∀ u, |u|^3*‖f u‖ ≤ A) (hg : ∀ u, |u|^3*‖g u‖ ≤ B) (t : ℝ) :
    |t|^3*‖∫ u, f u*g (t-u)‖ ≤ 8*A*massC g + 8*B*massC f := by
  have h1 := (hj.norm.comp_sub_left t).const_mul (8*A)
  have h2 := hi.norm.const_mul (8*B)
  have hh := norm_integral_le_of_norm_le
    (f:=fun u => (|t|^3:ℝ) • (f u*g (t-u))) (h1.add h2)
    (Eventually.of_forall fun u => cube_point ha hb (hf u) (hg (t-u)))
  rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |t|^3)] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,
    integral_sub_left_eq_self (fun t => ‖g t‖) volume t] at hh
  exact hh

lemma Shape.band_cube (s : Shape w m H) (h : Fit H) (hL : 1 ≤ L) (t : ℝ) :
    |t|^3*‖ft (liftC (bandAmp m w L)) t‖ ≤ H^7 := by
  have hp := s.pos
  have hl : 0 < L := by linarith
  have h1 := cube_integral hp.le (show 0 ≤ H^5 by positivity)
    (veil_fint hl) s.ft_amp_int (h.cube_veil hL) s.ft_amp_cube t
  have hc := (veil_smooth L).continuous
  have hd := (s.valid.amp_smooth m).continuous
  rw [ft_product (f:=liftC (veil L)) (g:=liftC (amp m w))
    (veil_int hl).ofReal (Complex.continuous_ofReal.comp hc) (veil_fint hl)
    s.amp_int.ofReal (Complex.continuous_ofReal.comp hd),
    show (fun x => liftC (veil L) x * liftC (amp m w) x) = liftC (bandAmp m w L)
      by ext1 x;simp [liftC,bandAmp],
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π)] at h1
  calc
    _ ≤ |t|^3*(2*π*‖ft (liftC (bandAmp m w L)) t‖) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [Real.pi_gt_three])) (by positivity)
    _ ≤ _ := h1
    _ ≤ 8*H*H^5 + 8*H^5*H := by gcongr;exact s.ft_amp_mass;exact h.mass_veil hl
    _ = H^6*16 := by ring
    _ ≤ H^6*H := by gcongr;exact le_trans (by norm_num) s.huge
    _ = _ := (pow_succ _ 6).symm

lemma Shape.nl_cube (s : Shape w m H) (h : Fit H) (hN : 0 < N)
    (eL : log (N:ℝ) = L) (hL : 1 ≤ L) {t : ℝ} (ht : 0 < |t|) :
    ‖nl m w L (crit t)‖ ≤ H^24 / |t|^3 := by
  have hp := s.pos
  have hc := s.band_cube h hL (-t)
  rw [abs_neg] at hc
  rw [nl_crit hN (by linarith) eL,norm_mul,osc_norm hN,one_mul,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.den_pos,div_eq_mul_one_div,
    le_div_iff₀ (by positivity),mul_comm _ (|t|^3),← mul_assoc]
  exact (mul_le_mul hc s.rec_bd (one_div_pos.mpr s.den_pos).le (by positivity)).trans_eq (by ring)

end SmoothCOne
