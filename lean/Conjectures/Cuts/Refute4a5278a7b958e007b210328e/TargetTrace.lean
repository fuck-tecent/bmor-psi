import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Twist

open MeasureTheory Set
noncomputable section
namespace Shift18

def moved (G : ℂ → ℂ) (K : ℕ) (d : ℝ) (z : ℂ) : ℂ :=
  SM23.Rr K z + Complex.exp (Complex.I*SM23.th G z)*F K (z-(d:ℂ)) +
    Complex.exp (-Complex.I*SM23.th G z)*star (F K (star z-(d:ℂ)))

def common (K : ℕ) (r σ : ℝ) := base K+a/2-r+σ/Real.log K

theorem common_sub (K j : ℕ) (r σ : ℝ) :
    center K j - common K r σ = r + (j:ℝ)*a - σ/Real.log K := by
  unfold center common
  ring

private def sh (c h : ℝ) (z : ℂ) := (c:ℂ)+z+(h:ℂ)

private theorem sh_w (c L h : ℝ) (z : ℂ) :
    Mesh12.w a c L (sh c h z) = e (L*(c+h))*w L h z := by
  unfold w Mesh12.w sh e
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, add_zero, show c+z.re+h-c = z.re - -h by ring,
    show L*(c+z.re+h) = L*(c+h)+L*z.re by ring, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  ring

private theorem sh_support {K j : ℕ} (hj : j ∈ Finset.Icc 1 (K-2)) {L h : ℝ}
    (hL : 0 < L) (hh : |h| ≤ 1) (z : ℂ) (hw : w L h z ≠ 0) :
    z ∈ D L ∧ base K ≤ (sh (center K j) h z).re ∧
    (sh (center K j) h z).re ≤ base K+a*K ∧ |(sh (center K j) h z).im| ≤ 1/L := by
  have hx : |z.re+h| ≤ a := by
    by_contra! he
    have hz : Mesh12.g ((z.re - -h)/a) = 0 := by
      rw [sub_neg_eq_add]
      exact g_zero he.le
    exact hw (by simp only [w,Mesh12.w,hz,zero_mul,Complex.ofReal_zero])
  have hy : |z.im| ≤ 1/L := by
    by_contra! he
    have ht := (div_lt_iff₀ hL).mp he
    have ht' : ¬ |max 0 (2*|L*z.im|-1)| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _),abs_mul,abs_of_pos hL]
      nlinarith [le_max_right (0:ℝ) (2*(L*|z.im|)-1)]
    have hz : Mesh12.h (L*z.im) = 0 := by simp only [Mesh12.h,Mesh12.g,ite_eq_right ht',mul_zero]
    exact hw (by simp [w,Mesh12.w,hz])
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast h1
  have hj2 : (j:ℝ)+2 ≤ K := by exact_mod_cast (show j+2 ≤ K by omega)
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor
  · exact ⟨abs_le.mpr (by constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,a_bounds.2]),
      hy.trans (div_le_div_of_nonneg_right (by norm_num) hL.le)⟩
  simp only [sh, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    zero_add, add_zero, center]
  exact ⟨by nlinarith [a_pos], by nlinarith [a_pos],hy⟩

private theorem sh_trace {K j : ℕ} (hj : j ∈ Finset.Icc 1 (K-2)) {L h : ℝ}
    (hL : 0 < L) (hh : |h| ≤ 1) (f : ℂ → ℂ) :
    Mesh12.W (base K) (a*K) a (center K j) L f =
      e (L*(center K j+h))*T L h (f ∘ sh (center K j) h) := by
  unfold Mesh12.W T Mesh12.Jensen.trace
  rw [mul_finsum]
  symm
  apply finsum_eq_of_bijective (sh (center K j) h)
  · exact (Equiv.addRight (h:ℂ)).bijective.comp (Equiv.addLeft (center K j:ℂ)).bijective
  intro z
  rw [sh_w]
  by_cases hw : w L h z = 0
  · simp [hw]
  obtain ⟨hz,ht⟩ := sh_support hj hL hh z hw
  have ho : analyticOrderNatAt (f ∘ sh (center K j) h) z =
      analyticOrderNatAt f (sh (center K j) h z) := by
    unfold analyticOrderNatAt
    rw [analyticOrderAt_comp_of_deriv_ne_zero (by unfold sh; fun_prop) (by unfold sh; simp)]
  rw [ite_eq_left hz,ite_eq_left ht,ho]
  ring

theorem trace_translation (G : ℂ → ℂ) {K j : ℕ} (hj : j ∈ Finset.Icc 1 (K-2))
    (r σ : ℝ) (hL : 0 < l G K) (hh : |σ/Real.log K| ≤ 1) :
    ‖Mesh12.W (base K) (a*K) a (center K j) (l G K) (moved G K (common K r σ))‖ =
      ‖T (l G K) (σ/Real.log K) (actual G K (center K j) (r+(j:ℝ)*a) σ)‖ := by
  have he : moved G K (common K r σ) ∘ sh (center K j) (σ/Real.log K) =
      actual G K (center K j) (r+(j:ℝ)*a) σ := by
    funext z
    have ht : sh (center K j) (σ/Real.log K) z - (common K r σ:ℂ) =
        (↑(r+(j:ℝ)*a) : ℂ)+z := by
      unfold sh
      rw [show common K r σ = center K j - (r+j*a-σ/Real.log K) by linarith [common_sub K j r σ]]
      push_cast
      ring
    have hs := congrArg star ht
    rw [star_sub, Complex.star_def, Complex.conj_ofReal] at hs
    simp only [Function.comp_apply, moved,ht,Complex.star_def,hs]
    unfold actual sh
    simp [Complex.ofReal_div] at hs ⊢
  rw [sh_trace hj hL hh,he,norm_mul,e_norm,one_mul]

end Shift18
