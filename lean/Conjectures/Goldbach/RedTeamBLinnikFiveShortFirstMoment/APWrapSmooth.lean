import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RWheelCompare

/- The bump construction and passage to a real finite sum adapt the Goldbach
   project authors' BlueLinnikSubpowerTripleVariance.ShiftAverage
   (ShiftWeightMove and ShiftWeightCast). Here the plateau is [0,1], and
   the mass tends to 1 with the width of the outer collar. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped SchwartzMap ContDiff
namespace Five.AP.Cyclic

structure Cut (w : 𝓢(ℝ,ℂ)) (ε : ℝ) : Prop where
  support : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2
  nn : ∀ x : ℝ, 0 ≤ (w x).re
  one : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (w x).re = 1
  mass : (∫ t : ℝ, w t).re ≤ 1 + ε

theorem cut_exists {ε : ℝ} (he : 0 < ε) : ∃ w : 𝓢(ℝ,ℂ), Cut w ε := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  let φ : ContDiffBump (1/2:ℝ) := ⟨1/2,1/2+δ,by norm_num,by linarith⟩
  have hc : HasCompactSupport (fun x => (φ x:ℂ)) := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x => (φ x:ℂ)) := Complex.ofRealCLM.contDiff.comp φ.contDiff
  let w : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hs
  refine ⟨w, ?_, fun x => φ.nonneg' x, ?_, ?_⟩
  · intro x hx
    by_contra! h
    have hδ : δ ≤ 1/2 := min_le_right _ _
    have hdist : φ.rOut ≤ dist x (1/2) := by
      rw [Real.dist_eq]
      change 1/2+δ ≤ _
      rcases lt_abs.mp h with h' | h'
      · linarith [le_abs_self (x-1/2)]
      · linarith [neg_le_abs (x-1/2)]
    exact hx (by change (φ x:ℂ) = 0; rw [φ.zero_of_le_dist hdist, Complex.ofReal_zero])
  · intro x h₀ h₁
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(1/(2:ℝ)) ≤ _ ∧ _ ≤ 1/2
    constructor <;> linarith
  · have hi : (∫ x, (w x).re) = (∫ x, w x).re := integral_re w.integrable
    rw [← hi]
    change (∫ x, φ x) ≤ 1 + ε
    apply (φ.integral_le_measure_closedBall volume).trans
    rw [Real.volume_real_closedBall φ.rOut_pos.le]
    change 2*(1/2+δ) ≤ _
    linarith only [show δ ≤ ε / 2 from min_le_left _ _]

def smooth (w : 𝓢(ℝ,ℂ)) (M s X : ℕ) (f : ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), if (n:ZMod M) = s then
    (w ((n:ℝ)/X)).re * f n * f (n+h) else 0

theorem smooth_le {w : 𝓢(ℝ,ℂ)} {ε : ℝ} (hw : Cut w ε)
    {M s X : ℕ} (hx : 1 ≤ X) (f : ℤ → ℝ) (h : ℤ) (S E : ℝ) (hS : 0 ≤ S)
    (hc : ‖(∑' n : ℤ, if (n:ZMod M) = s then w ((n:ℝ)/X) * (f n:ℂ) * f (n+h) else 0) -
      (X:ℂ) * (∫ t : ℝ, w t) * (S:ℂ)‖ ≤ E) :
    smooth w M s X f h ≤ (1+ε)*X*S + E := by
  let I := Icc (-2*(X:ℤ)) (2*X)
  have hcut (n : ℤ) (hn : n ∉ I) : w ((n:ℝ)/X) = 0 := by
    by_contra hne
    have hp : 0 < (X:ℝ) := by positivity
    have hb := hw.support _ hne
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at hb
    have hbn : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hb
    have h' := abs_le.mp hbn
    exact hn (mem_Icc.mpr ⟨by rw [neg_mul]; exact h'.1, h'.2⟩)
  rw [tsum_eq_sum (s := I) (fun n hn => by simp [hcut n hn])] at hc
  have hreal := (Complex.re_le_norm _).trans hc
  simp only [Complex.sub_re, Complex.re_sum, apply_ite Complex.re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.zero_re, zero_mul, mul_zero, sub_zero] at hreal
  change smooth w M s X f h - (X:ℝ)*(∫ t : ℝ, w t).re*S ≤ E at hreal
  linarith only [hreal, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw.mass (Nat.cast_nonneg X : (0:ℝ) ≤ X)) hS]

end Five.AP.Cyclic
