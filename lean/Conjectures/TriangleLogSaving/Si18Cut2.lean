import Mathlib

section
open Filter Topology
namespace HCap
noncomputable section
lemma paste (f g f' g' : ℝ → ℝ) (a : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (he : ∀ x : ℝ, |x| = a → f x = g x ∧ f' x = g' x) (x : ℝ) :
    HasDerivAt (fun y => if |y| ≤ a then f y else g y)
      (if |x| ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy |x| a with h|h|h
  · rw [ite_eq_left h.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_left (le_of_lt hy)
  · rw [ite_eq_left h.le, ← hasDerivWithinAt_univ]
    have hU : Set.univ = {y : ℝ | |y| ≤ a} ∪ {y | a < |y|} := by
      ext z
      simp [le_or_gt]
    rw [hU]
    apply HasDerivWithinAt.union
    · apply (hf x).hasDerivWithinAt.congr
      · exact fun _ hy => ite_eq_left hy
      · exact ite_eq_left h.le
    · rw [(he x h).2]
      apply (hg x).hasDerivWithinAt.congr
      · exact fun _ hy => ite_eq_right (not_le.mpr hy)
      · exact (ite_eq_left h.le).trans (he x h).1
  · rw [ite_eq_right (not_le.mpr h)]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact ite_eq_right (not_le.mpr hy)

def b (x : ℝ) := Real.sin (Real.pi*x)^2
def d (x : ℝ) := Real.pi*Real.sin (2*(Real.pi*x))
def w (x : ℝ) := if |x| ≤ 1/2 then (1:ℝ) else if |x| ≤ 1 then b x else 0
def v (x : ℝ) := if |x| ≤ 1/2 then (0:ℝ) else if |x| ≤ 1 then d x else 0
def H (x : ℝ) := Real.cosh x * w x

lemma ends (x : ℝ) (h : |x| = 1) : b x = 0 ∧ d x = 0 := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    simp [h,b,d,Real.sin_two_pi]
  · rw [abs_of_nonpos hx] at h
    simp [show x = -1 by linarith,b,d,Real.sin_two_pi]

lemma half (x : ℝ) (h : |x| = 1/2) :
    1 = (if |x| ≤ 1 then b x else 0) ∧ 0 = (if |x| ≤ 1 then d x else 0) := by
  rw [ite_eq_left (by linarith : |x| ≤ 1),ite_eq_left (by linarith : |x| ≤ 1)]
  unfold b d
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    rw [show Real.pi*x = Real.pi/2 by rw [h]; ring,Real.sin_pi_div_two]
    simp [show 2*(Real.pi/2) = Real.pi by ring]
  · rw [abs_of_nonpos hx] at h
    rw [show Real.pi*x = -(Real.pi/2) by rw [show x = -(1/2) by linarith]; ring,
      Real.sin_neg,Real.sin_pi_div_two]
    simp [show 2*(Real.pi/2) = Real.pi by ring]

lemma dw (x : ℝ) : HasDerivAt w (v x) x := by
  have db (y : ℝ) : HasDerivAt b (d y) y := by
    have h := (((hasDerivAt_id' y).const_mul Real.pi).sin).pow 2
    rw [show d y = (2:ℕ)*(Real.sin (Real.pi*y))^(2-1)*(Real.cos (Real.pi*y)*(Real.pi*1))
      by unfold d; rw [Real.sin_two_mul]; norm_num;ring]
    exact h
  exact paste _ _ _ _ (1/2) (fun t => hasDerivAt_const t (1:ℝ))
    (paste _ _ _ _ 1 db (fun t => hasDerivAt_const t (0:ℝ)) ends) half x

lemma smooth : ContDiff ℝ 1 H := by
  have hw : ContDiff ℝ 1 w := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (dw x).differentiableAt,?_⟩
    rw [show deriv w = v from funext (fun x => (dw x).deriv)]
    have hi : Continuous (fun x : ℝ => if |x| ≤ 1 then d x else 0) := by
      exact continuous_if_le continuous_abs continuous_const
        (by unfold d; fun_prop) continuousOn_const (fun x h => (ends x h).2)
    exact continuous_if_le continuous_abs continuous_const
      continuousOn_const hi.continuousOn (fun x h => (half x h).2)
  exact (by fun_prop : ContDiff ℝ 1 Real.cosh).mul hw

lemma absW (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
  have h := Real.sin_sq_le_one (Real.pi*x)
  unfold w b
  split_ifs <;> constructor <;> first | exact h | positivity | norm_num

lemma absV (x : ℝ) : |v x| ≤ 4 := by
  have h : |d x| ≤ 4 := by
    rw [d,abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _)).trans Real.pi_le_four
  unfold v
  split_ifs <;> first | exact h | norm_num

lemma off (x : ℝ) (h : 1 ≤ |x|) : w x = 0 ∧ v x = 0 := by
  unfold w v
  rcases eq_or_lt_of_le h with ht|ht
  · simp only [ite_eq_right (by linarith : ¬ |x| ≤ 1/2),ite_eq_left ht.ge]
    exact ends x ht.symm
  · simp only [ite_eq_right (by linarith : ¬ |x| ≤ 1 / 2),ite_eq_right (not_le.mpr ht),and_self]

lemma box (x : ℝ) : 0 ≤ H x ∧ H x ≤ Real.cosh 1 := by
  rw [H]
  refine ⟨mul_nonneg (Real.cosh_pos _).le (absW _).1,?_⟩
  rcases le_total |x| 1 with hx|hx
  · exact (mul_le_of_le_one_right (Real.cosh_pos _).le (absW _).2).trans
      (Real.cosh_le_cosh.mpr (by rwa [abs_one]))
  · rw [(off x hx).1,mul_zero]
    exact (Real.cosh_pos _).le

lemma flat (x : ℝ) (hx : |x| ≤ 1/2) : H x = Real.cosh x := by rw [H,w,ite_eq_left hx,mul_one]
lemma zero (x : ℝ) (hx : 1 ≤ |x|) : H x = 0 := by simp [H,(off x hx).1]

lemma deriv_bound (x : ℝ) : |deriv H x| ≤ 5 * Real.cosh 1 := by
  rw [show deriv H x = Real.sinh x*w x + Real.cosh x*v x from
    ((Real.hasDerivAt_cosh x).mul (dw x)).deriv]
  rcases le_total |x| 1 with hx|hx
  · have hc := Real.cosh_le_cosh.mpr (by rwa [abs_one] : |x| ≤ |(1:ℝ)|)
    have hs : |Real.sinh x| ≤ Real.cosh x := by
      nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_abs (Real.sinh x)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (absW x).1,abs_of_pos (Real.cosh_pos x)]
    have h1 := mul_le_of_le_one_right (abs_nonneg (Real.sinh x)) (absW x).2
    have h2 := mul_le_mul_of_nonneg_left (absV x) (Real.cosh_pos x).le
    linarith
  · rw [(off x hx).1,(off x hx).2,mul_zero,mul_zero,add_zero,abs_zero]
    positivity

lemma ident :
    (fun y : ℝ => Real.cosh y * (if |max 0 (2*|y|-1)| ≤ 1 then
      (Real.cos (Real.pi * max 0 (2*|y|-1)/2))^2 else 0)) = H := by
  funext x
  rw [H]
  congr 1
  by_cases hx : |x| ≤ 1/2
  · rw [max_eq_left (by linarith : 2*|x|-1 ≤ 0)]
    rw [w,ite_eq_left hx]
    simp
  rw [max_eq_right (by linarith : 0 ≤ 2*|x|-1),abs_of_nonneg (by linarith : 0 ≤ 2*|x|-1)]
  by_cases hy : |x| ≤ 1
  · rw [ite_eq_left (by linarith : 2*|x|-1 ≤ 1), w,ite_eq_right hx,ite_eq_left hy,b,
      show Real.pi*(2*|x|-1)/2 = Real.pi*|x| - Real.pi/2 by ring, Real.cos_sub_pi_div_two]
    rcases le_total 0 x with hx'|hx'
    · rw [abs_of_nonneg hx']
    · rw [abs_of_nonpos hx',mul_neg,Real.sin_neg,neg_sq]
  · rw [ite_eq_right (by linarith : ¬ 2*|x|-1 ≤ 1),w,ite_eq_right hx,ite_eq_right hy]

end
end HCap
end

theorem Conjectures.TriangleLogSaving.Si18Cut2 : (let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2 * |y| - 1))
ContDiff ℝ 1 h ∧
(∀ y : ℝ, 0 ≤ h y ∧ h y ≤ Real.cosh 1) ∧
(∀ y : ℝ, |y| ≤ 1 / 2 → h y = Real.cosh y) ∧
(∀ y : ℝ, 1 ≤ |y| → h y = 0) ∧
(∀ y : ℝ, |deriv h y| ≤ 5 * Real.cosh 1)) := by
  intro g h
  rw [show h = HCap.H from HCap.ident]
  exact ⟨HCap.smooth,HCap.box,HCap.flat,HCap.zero,HCap.deriv_bound⟩
