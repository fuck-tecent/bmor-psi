import Conjectures.TriangleLogSaving.Am114.Transform
namespace MEdge
open MeasureTheory Set AM110Seed
open scoped Interval FourierTransform
noncomputable section

def cz (t : ℝ) := (t:ℂ)*Complex.I
def ct (L t u : ℝ) := wing L u * Real.cos (t*u)
def st (L t u : ℝ) := wing L u * Real.sin (t*u)

theorem cz_re (s : ℝ) : (cz s).re = 0 := by simp [cz,Complex.mul_re]
theorem cz_im (s : ℝ) : (cz s).im = s := by simp [cz,Complex.mul_im]

theorem ct_ok (L t : ℝ) : Continuous (ct L t) :=
  (wing_cont L).mul (by fun_prop)

theorem st_ok (L t : ℝ) : Continuous (st L t) :=
  (wing_cont L).mul (by fun_prop)

theorem ct_vanish (L t : ℝ) (u : ℝ) (hu : u ≤ 0 ∨ 2*L ≤ u) : ct L t u = 0 := by
  rw [ct,wing_out hu,zero_mul]

theorem st_vanish (L t : ℝ) (u : ℝ) (hu : u ≤ 0 ∨ 2*L ≤ u) : st L t u = 0 := by
  rw [st,wing_out hu,zero_mul]

theorem wing_lap {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u, u ≤ 0 ∨ 2*L ≤ u → f u = 0) (z : ℂ) :
    lap f z = ∫ u in (0:ℝ)..2*L, (f u : ℂ)*jet z u := by
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*L)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hu' : u ≤ 0 ∨ 2*L ≤ u := by simp only [mem_Ioc] at hu; grind
  rw [h _ hu',Complex.ofReal_zero,zero_mul]

theorem pole_lap {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ u, u ≤ 0 ∨ 2*L ≤ u → f u = 0) (w : ℂ) :
    physicalPole f w = lap f (w-1/2) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [h _ (Or.inl (le_of_not_gt hu)),Complex.ofReal_zero,zero_mul]

theorem mix (L t u : ℝ) :
    (ct L t u:ℂ) + (st L t u:ℂ)*Complex.I = (wing L u:ℂ)*jet (cz t) u := by
  unfold ct st jet cz
  rw [show (t:ℂ)*Complex.I*(u:ℂ) = ((t*u:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.exp_mul_I]
  push_cast
  ring

theorem lap_mix {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (z : ℂ) :
    lap (ct L t) z + lap (st L t) z * Complex.I = shape L (z+cz t) := by
  have hc : Continuous (fun u => (ct L t u:ℂ)*jet z u) :=
    (Complex.continuous_ofReal.comp (ct_ok L t)).mul (jet_cont z)
  have hs : Continuous (fun u => (st L t u:ℂ)*jet z u*Complex.I) :=
    ((Complex.continuous_ofReal.comp (st_ok L t)).mul (jet_cont z)).mul continuous_const
  rw [wing_lap hL (ct_vanish L t),wing_lap hL (st_vanish L t),
    ←intervalIntegral.integral_mul_const,←intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [jet_add]
  linear_combination jet z u * mix L t u

theorem lap_diff {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (z : ℂ) :
    lap (ct L t) z - lap (st L t) z * Complex.I = shape L (z+cz (-t)) := by
  have hc : ct L (-t) = ct L t := by ext; simp [ct]
  have hs : st L (-t) = fun x => -(st L t x) := by ext; simp [st]
  have hl : lap (st L (-t)) z = -lap (st L t) z := by
    simp [lap,hs,integral_neg]
  have hm := lap_mix hL (-t) z
  rw [hc,hl,neg_mul,←sub_eq_add_neg] at hm
  exact hm

def bound (L r : ℝ) := 2*Real.exp (r*L) + Real.exp (-L)*
    (1+Real.exp (r*(2*L))+2*L*Real.exp (max 0 r*(2*L)))

theorem bound_nonneg {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : 0 ≤ bound L r := by
  unfold bound; positivity

theorem shape_num {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    ‖1-z^2‖*‖shape L z‖ ≤ bound L z.re := by
  rw [←norm_mul,shape_id hL]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Complex.norm_ofNat,jet_norm]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le _ _).trans
  apply add_le_add _ (cap_norm hL _)
  simpa only [norm_one, jet_norm] using norm_add_le (1:ℂ) (jet z (2*L))

theorem denom_min (z : ℂ) (h : 1/2 ≤ |1-z.re|) (g : 1/2 ≤ |1+z.re|) :
    (1+|z.im|)^2 ≤ 9 * ‖1-z^2‖ := by
  have hm : 1+|z.im| ≤ 3*‖1-z‖ := by
    have a := Complex.abs_re_le_norm (1-z)
    have b := Complex.abs_im_le_norm (1-z)
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      zero_sub,abs_neg] at a b
    linarith
  have hp : 1+|z.im| ≤ 3*‖1+z‖ := by
    have a := Complex.abs_re_le_norm (1+z)
    have b := Complex.abs_im_le_norm (1+z)
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      zero_add] at a b
    linarith
  rw [show (1:ℂ)-z^2=(1-z)*(1+z) by ring, norm_mul, sq]
  exact (mul_le_mul hm hp (by positivity) (by positivity)).trans_eq (by ring)

theorem move (t s : ℝ) :
    1+|t| ≤ (1+|s|)*(1+|(line t + cz s).im|) := by
  have hi : (line t + cz s).im = 2*Real.pi*t+s := by
    simp [line,cz,Complex.mul_im]
  have ht : |t| ≤ |2*Real.pi*t| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  rw [hi]
  have ht' : |t| ≤ |2*Real.pi*t+s|+|s| := by
    simpa only [add_sub_cancel_right] using ht.trans (by
      simpa only [add_sub_cancel_right] using abs_sub (2*Real.pi*t+s) s)
  nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg (2*Real.pi*t+s))]

def ceiling (L s : ℝ) := (1+|s|)^2*9*bound L (3/2)
theorem ceiling_nonneg {L : ℝ} (hL : 0 ≤ L) (s : ℝ) : 0 ≤ ceiling L s := by
  unfold ceiling
  have := bound_nonneg hL (3/2)
  positivity

theorem line_est {L : ℝ} (hL : 0 ≤ L) (s t : ℝ) :
    ‖shape L (line t+cz s)‖ ≤ ceiling L s/(1+|t|)^2 := by
  let z := line t + cz s
  have hz : z.re = 3/2 := by simp [z,line,cz,Complex.mul_re]
  have hn := shape_num hL z
  rw [hz] at hn
  have hd := denom_min z (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  apply (le_div_iff₀ (by positivity : 0 < (1+|t|)^2)).mpr
  change ‖shape L z‖ * _ ≤ _
  calc
    _ ≤ ‖shape L z‖ * ((1+|s|)^2*(1+|z.im|)^2) := by
      rw [←mul_pow]
      gcongr
      exact move t s
    _ ≤ ‖shape L z‖ * ((1+|s|)^2*(9*‖1-z^2‖)) := by gcongr
    _ = (1+|s|)^2*9*(‖1-z^2‖*‖shape L z‖) := by ring
    _ ≤ ceiling L s := mul_le_mul_of_nonneg_left hn (by positivity)

end
end MEdge
