import Conjectures.TriangleLogSaving.Am114.Basis
import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
namespace MEdge
open MeasureTheory Set AM110Seed
open scoped Interval
noncomputable section

def jet (z : ℂ) (u : ℝ) := Complex.exp (z*(u:ℂ))
def cap (L : ℝ) (z : ℂ) := ∫ u in (0:ℝ)..2*L, jet z u
def shape (L : ℝ) (z : ℂ) := ∫ u in (0:ℝ)..2*L, (wing L u : ℂ)*jet z u

theorem jet_cont (z : ℂ) : Continuous (jet z) := by unfold jet; fun_prop

theorem jet_norm (z : ℂ) (u : ℝ) : ‖jet z u‖ = Real.exp (z.re*u) := by
  simp [jet, Complex.norm_exp, Complex.mul_re]

theorem jet_ftc (a b : ℝ) (z : ℂ) :
    z * (∫ u in a..b, jet z u) = jet z b - jet z a := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((continuous_const.mul
    (jet_cont z)).intervalIntegrable a b)
  intro u _
  have h : HasDerivAt (fun v : ℝ => z*(v:ℂ)) z u := by
    simpa using ((hasDerivAt_id' u).ofReal_comp.const_mul z)
  change HasDerivAt (fun v : ℝ => Complex.exp (z * (v:ℂ))) (z * jet z u) u
  rw [mul_comm z (jet z u)]
  exact h.cexp

theorem jet_add (z w : ℂ) (u : ℝ) : jet (z+w) u = jet z u * jet w u := by
  simp [jet,add_mul,Complex.exp_add]

theorem shape_aux {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    shape L z + (Real.exp (-L):ℂ) * cap L z =
      (Real.exp (-L):ℂ) * (∫ u in (0:ℝ)..L, jet (z+1) u) +
      (Real.exp L:ℂ) * (∫ u in L..2*L, jet (z-1) u) := by
  let f (u : ℝ) := (wing L u:ℂ) * jet z u + (Real.exp (-L):ℂ)*jet z u
  have c1 : Continuous (fun u => (wing L u:ℂ)*jet z u) :=
    (Complex.continuous_ofReal.comp (wing_cont L)).mul (jet_cont z)
  have c2 : Continuous (fun u => (Real.exp (-L):ℂ)*jet z u) :=
    continuous_const.mul (jet_cont z)
  have hc : Continuous f := c1.add c2
  have hl : L ≤ 2*L := by linarith
  unfold shape cap
  rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  change (∫ u in (0:ℝ)..2*L, f u) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 L)
     (hc.intervalIntegrable L (2*L)), ←intervalIntegral.integral_const_mul,
     ←intervalIntegral.integral_const_mul]
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL] at hu
    unfold f
    dsimp only
    rw [wing_in hu.1 (hu.2.trans hl), abs_of_nonpos (sub_nonpos.mpr hu.2),
      show - -(u-L) = -L+u by ring,Real.exp_add,jet_add]
    push_cast
    simp only [jet, one_mul]
    ring
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hl] at hu
    unfold f
    dsimp only
    rw [wing_in (hL.trans hu.1) hu.2,abs_of_nonneg (sub_nonneg.mpr hu.1),
      show -(u-L) = L + -u by ring,Real.exp_add,sub_eq_add_neg z,jet_add]
    push_cast
    simp only [jet, neg_mul,one_mul]
    ring

theorem shape_id {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    (1-z^2)*shape L z =
      2*jet z L - (Real.exp (-L):ℂ)*(1+jet z (2*L)+cap L z) := by
  have ha : (Real.exp (-L):ℂ)*jet (z+1) L = jet z L := by
    rw [Complex.ofReal_exp]
    unfold jet
    rw [←Complex.exp_add]
    push_cast
    congr 1
    ring
  have hb : (Real.exp L:ℂ)*jet (z-1) L = jet z L := by
    rw [Complex.ofReal_exp]
    unfold jet
    rw [←Complex.exp_add]
    congr 1
    ring
  have hc : (Real.exp L:ℂ)*jet (z-1) (2*L) = (Real.exp (-L):ℂ)*jet z (2*L) := by
    rw [Complex.ofReal_exp,Complex.ofReal_exp]
    unfold jet
    rw [←Complex.exp_add,←Complex.exp_add]
    push_cast
    congr 1
    ring
  have h0 (w : ℂ) : jet w 0 = 1 := by simp [jet]
  have h1 := jet_ftc 0 L (z+1)
  have h2 := jet_ftc L (2*L) (z-1)
  have h3 : z*cap L z = jet z (2*L)-1 := by simpa [cap,h0] using jet_ftc 0 (2*L) z
  rw [h0] at h1
  let a : ℂ := Real.exp (-L)
  let b : ℂ := Real.exp L
  linear_combination
    (1-z^2)*shape_aux hL z + (1-z)*a*h1 - (1+z)*b*h2 +
    (1-z)*ha + (1+z)*hb - (1+z)*hc + z*a*h3

theorem cap_norm {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    ‖cap L z‖ ≤ 2*L*Real.exp (max 0 z.re*(2*L)) := by
  unfold cap
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=Real.exp (max 0 z.re*(2*L))) ?_).trans_eq ?_
  case refine_2 => rw [sub_zero,abs_of_nonneg (show 0 ≤ 2*L by positivity), mul_comm]
  intro u hu
  rw [uIoc_of_le (by positivity : 0 ≤ 2*L)] at hu
  rw [jet_norm]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul (le_max_right _ _) hu.2 hu.1.le (le_max_left _ _)

end
end MEdge
