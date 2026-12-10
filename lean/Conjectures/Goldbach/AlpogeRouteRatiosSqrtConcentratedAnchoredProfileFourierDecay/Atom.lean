import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Moment

namespace AnchoredDecay
noncomputable section
open Complex

def c (θ : ℝ) : ℂ := -84+2*(Real.pi:ℂ)*(θ:ℂ)*I
def atom (N p d θ u : ℝ) := Complex.exp ((((p-d)*u-p*Real.log N:ℝ):ℂ)+c θ*(X N u:ℂ))
def fac (N p d θ u : ℝ) : ℂ := ((p-d:ℝ):ℂ)+c θ*(X N u:ℂ)
def v (N p d θ u : ℝ) := atom N p d θ u * fac N p d θ u
def a (N p d θ u : ℝ) := atom N p d θ u * ((fac N p d θ u)^2 + c θ*(X N u:ℂ))

theorem x_deriv (N u : ℝ) : HasDerivAt (X N) (X N u) u := (Real.hasDerivAt_exp u).div_const N

theorem atom_deriv (N p d θ u : ℝ) : HasDerivAt (atom N p d θ) (v N p d θ u) u := by
  have h₁ := ((((hasDerivAt_id u).const_mul (p-d)).sub_const (p*Real.log N)).ofReal_comp)
  have h₂ := ((x_deriv N u).ofReal_comp).const_mul (c θ)
  change HasDerivAt (fun t => atom N p d θ t) _ u
  simpa [atom,v,fac,Function.comp_def] using (h₁.add h₂).cexp

theorem v_deriv (N p d θ u : ℝ) : HasDerivAt (v N p d θ) (a N p d θ u) u := by
  have h := (((x_deriv N u).ofReal_comp).const_mul (c θ)).const_add ((p-d:ℝ):ℂ)
  have h' : HasDerivAt (fac N p d θ) (c θ*(X N u:ℂ)) u := h
  convert (atom_deriv N p d θ u).mul h' using 1
  · rfl
  · unfold a v; ring

theorem c_norm (θ : ℝ) (ht : |θ|≤1) : ‖c θ‖ ≤ 91 := by
  unfold c
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le,Real.pi_lt_d2]

theorem split_atom {N : ℝ} (hN : 0<N) (p d θ u : ℝ) :
    atom N p d θ u = ((Real.exp (-d*u)*(X N u)^p:ℝ):ℂ)*Complex.exp (c θ*(X N u:ℂ)) := by
  have hx : Real.log (X N u) = u-Real.log N := by rw [X,Real.log_div (Real.exp_pos _).ne' hN.ne',Real.log_exp]
  unfold atom
  rw [Complex.exp_add,← Complex.ofReal_exp,Real.rpow_def_of_pos (x_pos hN u),hx,← Real.exp_add]
  congr 3; ring

theorem atom_norm {N : ℝ} (hN : 0<N) (p d θ u : ℝ) :
    ‖atom N p d θ u‖ = Real.exp (-d*u)*E N p u := by
  rw [split_atom hN,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity [x_pos hN u]),
    Complex.norm_exp]
  simp [c,Complex.mul_re,Complex.mul_im,E,mul_assoc,neg_mul]

theorem atom_le {N : ℝ} (hN : 0<N) (p d θ u : ℝ) (hd : 0≤d) (hu : 0≤u) :
    ‖atom N p d θ u‖ ≤ E N p u := by
  rw [atom_norm hN]
  apply mul_le_of_le_one_left (by unfold E;positivity [x_pos hN u])
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hd hu])

theorem fac_le {N p d θ u : ℝ} (hN : 0<N) (hp : 0<p) (hd : 0≤d) (hd' : d≤5/2) (ht : |θ|≤1) :
    ‖fac N p d θ u‖ ≤ (p+5/2)+91*X N u := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (x_pos hN u)]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩)
    (mul_le_mul_of_nonneg_right (c_norm θ ht) (x_pos hN u).le)

theorem first_le {N p d θ u : ℝ} (hN : 0<N) (hp : 0<p) (hd : 0≤d) (hd' : d≤5/2)
    (ht : |θ|≤1) (hu : 0≤u) :
    ‖v N p d θ u‖ ≤ (p+5/2)*E N p u + 91*E N (p+1) u := by
  rw [v,norm_mul,E_step hN]
  apply (mul_le_mul (atom_le hN p d θ u hd hu) (fac_le hN hp hd hd' ht) (norm_nonneg _) (by unfold E;positivity [x_pos hN u])).trans_eq
  ring

def major (N p u : ℝ) := (p+5/2)^2 * E N p u +
  ((2*(p+5/2)+1)*91)*E N (p+1) u + 91^2*E N (p+1+1) u

theorem second_le {N p d θ u : ℝ} (hN : 0<N) (hp : 0<p) (hd : 0≤d) (hd' : d≤5/2)
    (ht : |θ|≤1) (hu : 0≤u) : ‖a N p d θ u‖ ≤ major N p u := by
  have hF := fac_le (u:=u) hN hp hd hd' ht
  have hX := x_pos hN u
  have hb : ‖(fac N p d θ u)^2 + c θ*(X N u:ℂ)‖ ≤ ((p+5/2)+91*X N u)^2+91*X N u := by
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hF 2) (mul_le_mul_of_nonneg_right (c_norm _ ht) hX.le)
  rw [a,norm_mul,major,E_step hN (p+1),E_step hN p]
  apply (mul_le_mul (atom_le hN p d θ u hd hu) hb (norm_nonneg _) (by unfold E;positivity)).trans_eq
  ring
end
end AnchoredDecay
