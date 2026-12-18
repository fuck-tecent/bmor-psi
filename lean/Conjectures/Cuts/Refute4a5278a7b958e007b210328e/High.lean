import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.HParts
open MeasureTheory Complex

noncomputable section
namespace Shift18.High

def r : ℝ := Real.pi / a

def w0 (t : ℝ) : ℝ := (1 + Real.cos (r*t))/2
def w1 (t : ℝ) : ℝ := -(r/2) * Real.sin (r*t)
def w2 (t : ℝ) : ℝ := -(r^2/2) * Real.cos (r*t)
def w3 (t : ℝ) : ℝ := r^3/2 * Real.sin (r*t)

theorem w0' (t : ℝ) : HasDerivAt w0 (w1 t) t := by
  have h := (((hasDerivAt_id' t).const_mul r).cos.const_add 1).div_const 2
  convert h using 1
  · rfl
  unfold w1
  ring

theorem w1' (t : ℝ) : HasDerivAt w1 (w2 t) t := by
  have h := ((hasDerivAt_id' t).const_mul r).sin.const_mul (-(r/2))
  convert h using 1
  · rfl
  unfold w2
  ring

theorem w2' (t : ℝ) : HasDerivAt w2 (w3 t) t := by
  have h := ((hasDerivAt_id' t).const_mul r).cos.const_mul (-(r^2/2))
  convert h using 1
  · rfl
  unfold w3
  ring

theorem taper_eq (t : ℝ) : (Real.cos (Real.pi*(t/a)/2))^2 = w0 t := by
  unfold w0 r
  rw [show Real.pi / a * t = 2 * (Real.pi*(t/a)/2) by ring, Real.cos_two_mul]
  ring

theorem w0_bd : w0 a = 0 ∧ w0 (-a) = 0 := by
  have hr : r*a = Real.pi := div_mul_cancel₀ _ a_pos.ne'
  simp [w0, hr, Real.cos_pi]

theorem w1_bd : w1 a = 0 ∧ w1 (-a) = 0 := by
  have hr : r*a = Real.pi := div_mul_cancel₀ _ a_pos.ne'
  simp [w1, hr, Real.sin_pi]

def hc : ℝ := (|w2 a| + |w2 (-a)| + 2*a*(|r^3/2| + 1))*massConst

theorem hc_pos : 0 < hc := by
  have ha := a_pos
  have hm := massConst_pos
  unfold hc
  positivity

theorem high_top {K : ℕ} (hK : 100 ≤ K) {ω : ℝ}
    (hw : 11/10 * Real.log K ≤ ω) (u : ℝ) :
    top K u ω w0 ≤ (1000*hc)*K/(Real.log K)^2 := by
  have h1 : Continuous w1 := by unfold w1; fun_prop
  have h2 : Continuous w2 := by unfold w2; fun_prop
  have h3 : Continuous w3 := by unfold w3; fun_prop
  have hb : ∀ t ∈ Set.Icc (-a) a, |w3 t| ≤ |r^3/2| + 1 := by
    intro t _
    rw [w3, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have h3t : top K u ω w3 ≤ (2*a*(|r^3/2| + 1)*massConst)*K*Real.log K :=
    top_le u ω fun _ _ hc hd => bound_total hK h3 hb hc hd u ω
  have q0 := top_parts hK w0' h1 hw u
  have q1 := top_parts hK w1' h2 hw u
  have q2 := top_parts hK w2' h3 hw u
  simp only [w0_bd.1, w0_bd.2, abs_zero, add_zero, zero_mul, zero_add] at q0
  simp only [w1_bd.1, w1_bd.2, abs_zero, add_zero, zero_mul, zero_add] at q1
  have hL : 0 < Real.log K := by linarith [mass_log hK]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hL
  unfold hc
  linarith [mul_le_mul_of_nonneg_left q0 (sq_nonneg (Real.log K)),
    mul_le_mul_of_nonneg_left q1 hL.le]

theorem wave_amp (K : ℕ) (ω y : ℝ) :
    wave (fun x => ‖F K x‖^2) y ω = amp K ω w0 1 1 y := by
  rw [wave_int _ _ _ (by have := F_cont K; fun_prop)]
  unfold amp
  apply intervalIntegral.integral_congr
  intro t _
  have hp : P K 1 (t+y) = F K (↑(t+y) : ℂ) := by
    unfold P F Shift18MV74.dirichletPoly
    apply Finset.sum_congr rfl
    intro n _
    rw [Pi.one_apply, one_mul]
    congr 1
    ring
  dsimp only
  rw [taper_eq, Complex.ofReal_mul, pair, hp, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Shift18.High

namespace Shift18
open High

theorem high_mean : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (u ω : ℝ), 100 ≤ K →
    11/10*Real.log K ≤ ω →
    (∫ x in Set.Icc u (u+K), ‖wave (fun y => ‖F K y‖^2) x ω‖) ≤
      C*K/(Real.log K)^2 := by
  refine ⟨1000*hc, mul_pos (by norm_num) hc_pos, ?_⟩
  intro K u ω hK hw
  have hv : valid K 1 := by simp [valid]
  have hg : Continuous w0 := by unfold w0; fun_prop
  simp_rw [wave_amp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show u ≤ u + (K:ℝ) by simp)]
  exact (le_top hK hg hv hv u ω).trans (high_top hK hw u)

end Shift18
