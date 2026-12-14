import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Norm

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def crit (t : ℝ) : ℂ := 1/2+(t:ℂ)*Complex.I
@[simp] lemma crit_re (t : ℝ) : (crit t).re = 1/2 := by simp [crit]
@[simp] lemma crit_im (t : ℝ) : (crit t).im = t := by simp [crit]

def oscill (N : ℕ) (t : ℝ) : ℂ := (N:ℂ)^((t:ℂ)*Complex.I)

def mel (m : ℕ) (w : ℝ → ℝ) (t : ℝ) :=
  ∫ x in Set.Ioi (0:ℝ), (U m w x : ℂ)*(x:ℂ)^(crit t-1)

lemma osc_eq {N : ℕ} (hN : 0 < N) (t : ℝ) :
    oscill N t = Complex.exp ((log (N:ℝ):ℂ)*((t:ℂ)*Complex.I)) := by
  rw [oscill,Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0),
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast]

lemma osc_norm {N : ℕ} (hN : 0 < N) (t : ℝ) :
    ‖oscill N t‖ = 1 := by
  rw [osc_eq hN, Complex.norm_exp];
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
                               Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,
                               Real.exp_zero]

lemma mel_eq (m : ℕ) (w : ℝ → ℝ) (t : ℝ) :
    mel m w t = ft (liftC (amp m w)) (-t) / (den m w:ℂ) := by
  rw [mel,← integral_comp_exp,ft,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hh : (↑(exp x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  dsimp only
  rw [U_exp,ulog,Complex.cpow_def_of_ne_zero hh,
    ← Complex.ofReal_log (exp_pos _).le,Real.log_exp, Complex.real_smul]
  simp only [liftC,ph,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [show (x:ℂ) * (crit t - 1) =
    -(x:ℂ) * (1/2:ℂ) + -((x:ℂ) * (-(t:ℂ)))*Complex.I by unfold crit;ring,
    Complex.exp_add]
  have hi : Complex.exp (x:ℂ)*Complex.exp (-((x:ℂ)/2))*
      Complex.exp (-(x:ℂ)*(1/2)) = 1 := by
    rw [← Complex.exp_add,← Complex.exp_add,show (x:ℂ) + -((x:ℂ)/2) + -↑x*(1/2) = 0 by ring,
     Complex.exp_zero]
  linear_combination (↑(amp m w x)*Complex.exp (-((x:ℂ)*(-(t:ℂ)))*Complex.I) /
    (den m w:ℂ))*hi

variable {H : ℝ} {m : ℕ} {w : ℝ → ℝ}

lemma Shape.mel_bd (s : Shape w m H) (t : ℝ) : ‖mel m w t‖ ≤ H^20 := by
  have h := s.pos
  rw [mel_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.den_pos,
    div_eq_mul_one_div]
  refine (mul_le_mul ((ft_mass _).trans s.amp_mass) s.rec_bd
    (one_div_pos.mpr s.den_pos).le (by positivity)).trans_eq ?_
  rw [← pow_add]

lemma Shape.mel_small (s : Shape w m H) {t : ℝ} (ht : 21/2*m ≤ |t|) :
    ‖mel m w t‖ ≤ H^18 * speed m t := by
  have h := s.pos
  have h1 := s.fq (-t) (by simpa only [abs_neg] using ht)
  rw [show speed m (-t) = speed m t by simp [speed]] at h1
  rw [mel_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.den_pos,
    div_eq_mul_one_div]
  refine (mul_le_mul h1 s.rec_bd (one_div_pos.mpr s.den_pos).le
    (le_trans (norm_nonneg _) h1)).trans_eq ?_
  ring

end SmoothCOne
