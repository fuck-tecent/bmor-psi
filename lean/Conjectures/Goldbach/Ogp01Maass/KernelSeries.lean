import Conjectures.Goldbach.Ogp01Maass.KernelTransfer

noncomputable section
namespace MaassReduction.Harcos.KernelAux
open Finset Filter MaassMode
open scoped Topology ContDiff

lemma chord {t : ℝ} (ht : |t| ≤ 1/2) : |t| ≤ ‖1 - e t‖ := by
  have hp := Real.pi_pos
  have he : e t = Complex.exp (Complex.I * ((2*(-Real.pi*t) : ℝ):ℂ)) := by
    unfold e
    push_cast
    congr 1
    ring
  rw [norm_sub_rev,he,Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx : |-Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_neg,abs_of_pos hp]
    nlinarith
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  have h := Real.mul_le_sin (abs_nonneg _) hx
  rw [show 2/Real.pi * |-Real.pi*t| = 2*|t| by
    rw [abs_mul,abs_neg,abs_of_pos hp]; field_simp] at h
  linarith [abs_nonneg t]

def back (h : ℝ) (g : ℝ → ℂ) (x : ℝ) := g x - g (x-h)

lemma back_bound {g g' : ℝ → ℂ} (hd : ∀ x, HasDerivAt g (g' x) x)
    {B h : ℝ} (hb : ∀ x, ‖g' x‖ ≤ B) (hh : 0 ≤ h) (x : ℝ) :
    ‖back h g x‖ ≤ B*h := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := x-h) (b := x)
    (f := g) (f' := g') (fun y _ => (hd y).hasDerivWithinAt)
    (fun y _ => hb y) x ⟨by linarith,le_rfl⟩
  rwa [show x-(x-h) = h by ring] at he

lemma back_two {g : ℝ → ℂ} (hd : ContDiff ℝ 2 g)
    {B h : ℝ} (hb : ∀ x, ‖deriv (deriv g) x‖ ≤ B) (hh : 0 ≤ h) (x : ℝ) :
    ‖back h (back h g) x‖ ≤ B*h*h := by
  have hg (y : ℝ) := (hd.differentiable (by norm_num) y).hasDerivAt
  have hd' : ContDiff ℝ 1 (deriv g) := hd.deriv'
  have h₁ (y : ℝ) := (hd'.differentiable one_ne_zero y).hasDerivAt
  refine back_bound (g' := back h (deriv g)) ?_ (back_bound h₁ hb hh) hh x
  intro y
  have ht := (hg (y-h)).scomp y ((hasDerivAt_id' y).sub_const h)
  rw [one_smul] at ht
  exact (hg y).sub ht

def series (Y : ℝ) (g : ℝ → ℂ) (t : ℝ) :=
  ∑ n ∈ range (⌊Y⌋₊+3), g (n/Y) * e (n*t)

lemma series_back {Y : ℝ} (hy : 1 ≤ Y) {g : ℝ → ℂ}
    (hz : ∀ x, x ≤ 0 ∨ 1+1/Y ≤ x → g x = 0) (t : ℝ) :
    series Y (back (1/Y) g) t = (1-e t)*series Y g t := by
  have hp : 0 < Y := by linarith
  let F (n : ℕ) := g (n/Y-1/Y) * e (n*t)
  have h₀ : F 0 = 0 := by
    simp only [F,Nat.cast_zero,zero_div]
    rw [hz _ (Or.inl (by simp; positivity)),zero_mul]
  have h₁ : F (⌊Y⌋₊+3) = 0 := by
    unfold F
    rw [hz _ (Or.inr ?_),zero_mul]
    push_cast
    field_simp
    linarith [Nat.lt_floor_add_one Y]
  have he (n : ℕ) : F (n+1) = e t * (g (n/Y)*e (n*t)) := by
    unfold F
    push_cast
    rw [show ((n:ℝ)+1)/Y-1/Y=n/Y by ring,add_mul,one_mul,e_add]
    ring
  have hs := sum_range_succ' F (⌊Y⌋₊+3)
  rw [sum_range_succ,h₀,h₁,add_zero,add_zero] at hs
  simp_rw [he] at hs
  unfold series back
  simp_rw [sub_mul]
  rw [sum_sub_distrib,one_mul,mul_sum,← hs]

lemma series_bound {Y B : ℝ} (hy : 1 ≤ Y) {g : ℝ → ℂ}
    (hb : ∀ x, ‖g x‖ ≤ B) (t : ℝ) :
    ‖series Y g t‖ ≤ 4*Y*B := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro i _
    have he (x : ℝ) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp]
    rw [norm_mul,he,mul_one]
    apply hb
  · rw [card_range,nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (by linarith : 0 ≤ Y)]) hn

def coeff (Y : ℝ) (g : ℝ → ℂ) (n : ℕ) : ℂ := Real.sqrt Y * g (n/Y)

lemma kernel_series {Y : ℝ} (hy : 1 ≤ Y) {g : ℝ → ℂ}
    (hz : ∀ x, x ≤ 0 ∨ 1 ≤ x → g x = 0)
    {T : ℕ} (hend : ∀ n : ℕ, T < n → g (n/Y) = 0) (t : ℝ) :
    kernel T (coeff Y g) t = Real.sqrt Y * series Y g t := by
  have hp : 0 < Y := by linarith
  unfold kernel coeff series
  rw [mul_sum]
  simp_rw [← mul_assoc]
  let s := range (⌊Y⌋₊+3)
  let u := Icc 1 T
  trans (∑ n ∈ u ∪ s, (Real.sqrt Y:ℂ) * g (n/Y) * e (n*t))
  · apply sum_subset subset_union_left
    intro i _ hi
    by_cases h : i = 0
    · subst i
      simp [hz 0 (Or.inl le_rfl)]
    rw [hend _ (by simp at hi; omega),mul_zero,zero_mul]
  · symm
    apply sum_subset subset_union_right
    intro i _ hi
    have h : ⌊Y⌋₊+3 ≤ i := not_lt.mp (fun h => hi (mem_range.mpr h))
    have hi' : Y ≤ i := (Nat.lt_floor_add_one Y).le.trans (by
      exact_mod_cast (show ⌊Y⌋₊+1 ≤ i by omega))
    rw [hz _ (Or.inr ((one_le_div hp).mpr hi')),mul_zero,zero_mul]

set_option maxHeartbeats 600000 in
lemma decay {Y B : ℝ} (hy : 1 ≤ Y) {g : ℝ → ℂ} (hd : ContDiff ℝ 2 g)
    (hz : ∀ x, x ≤ 0 ∨ 1 ≤ x → g x = 0)
    (hb : ∀ x, ‖g x‖ ≤ B ∧ ‖deriv (deriv g) x‖ ≤ B)
    {T : ℕ} (hend : ∀ n : ℕ, T < n → g (n/Y) = 0)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    (1+Y*|t|)^2 * ‖kernel T (coeff Y g) t‖ ≤ 16*B*Real.sqrt Y*Y := by
  have hp : 0 < Y := by linarith
  have hi : 0 < 1/Y := by positivity
  have h₀ := series_bound hy (fun x => (hb x).1) t
  have h₁ := series_bound hy (back_two hd (fun x => (hb x).2) hi.le) t
  have he : ∀ x, x ≤ 0 ∨ 1+1/Y ≤ x → back (1/Y) g x = 0 := by
    intro x hx
    rw [back,hz x (by rcases hx with h|h <;> [left;right] <;> linarith),
      hz _ (by rcases hx with h|h <;> [left;right] <;> linarith),sub_zero]
  have he' : ∀ x, x ≤ 0 ∨ 1+1/Y ≤ x → g x = 0 := by
    intro x hx
    exact hz x (hx.imp_right (by intro h; linarith))
  rw [series_back hy he,series_back hy he',norm_mul,norm_mul] at h₁
  have h₂ : (Y*|t|)^2 * ‖series Y g t‖ ≤ 4*Y*B := by
    calc
      _ ≤ Y^2 * (‖1-e t‖ * (‖1-e t‖ * ‖series Y g t‖)) := by
        rw [mul_pow,← mul_assoc ‖1-e t‖,← sq,mul_assoc]
        gcongr
        exact chord ht
      _ ≤ Y^2 * (4*Y*(B*(1/Y)*(1/Y))) := by gcongr
      _ = _ := by field_simp
  have h₃ : (1+Y*|t|)^2 * ‖series Y g t‖ ≤ 16*B*Y := by
    have h := mul_le_mul_of_nonneg_right
      (show (1+Y*|t|)^2 ≤ 2 + 2*(Y*|t|)^2 by nlinarith [sq_nonneg (1-Y*|t|)])
      (norm_nonneg (series Y g t))
    linarith only [h,h₀,h₂]
  rw [kernel_series hy hz hend,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  convert mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg Y) using 1 <;> ring

end MaassReduction.Harcos.KernelAux
end

