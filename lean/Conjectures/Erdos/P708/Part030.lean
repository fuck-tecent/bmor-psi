import Conjectures.Erdos.P708.Part029

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- ClockGain.lean
section
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section
theorem power_ratios {t u : ℝ} (ht : 9 ≤ t) (hu : t-1-15/1000 ≤ u) :
    t^8 ≤ 3*u^8 ∧ t^8 ≤ 8*(u-1)^8 := by
  have h1 : t ≤ 9000/7985*u := by linarith
  have h2 : t ≤ 9000/6985*(u-1) := by linarith
  have hp : 0 ≤ t := by linarith
  have h3 := pow_le_pow_left₀ hp h1 8
  have h4 := pow_le_pow_left₀ hp h2 8
  rw [mul_pow] at h3 h4
  exact ⟨h3.trans (mul_le_mul_of_nonneg_right
    (show (9000/7985 : ℝ)^8 ≤ 3 by norm_num) (by positivity)),
    h4.trans (mul_le_mul_of_nonneg_right
    (show (9000/6985 : ℝ)^8 ≤ 8 by norm_num) (by positivity))⟩
theorem scaled_correction {t : ℝ} (ht : 16/5 ≤ t) :
    t^8 * correction t = (85/1000)*(16/5)^8 := by
  have hp : 0 < t := by linarith
  rw [correction_above ht]
  field_simp
theorem correction_ratio {t : ℝ} (ht : 9 ≤ t) :
    correction (t-1-15/1000) ≤ 3*correction t := by
  let u := t-1-15/1000
  have h1 := scaled_correction (show 16/5 ≤ u by unfold u; linarith)
  have h2 := scaled_correction (show 16/5 ≤ t by linarith)
  have h3 := (power_ratios ht (show t-1-15/1000 ≤ u from le_rfl)).1
  have ht0 : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  change t^8 * correction u ≤ _
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (correction_pos u).le]
theorem slope_tail {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t u : ℝ} (ht : 9 ≤ t) (hu : t-1-15/1000 ≤ u) (i : Bool) :
    slope g f i u ≤ correction t := by
  have ht0 : 0 < t := by linarith
  have hu0 : 7 < u := by linarith
  have hz : leftEnd i ≤ u := by cases i <;> norm_num [leftEnd] <;> linarith
  have h1 := decay_tail P B (t := u) (by linarith)
  have h2 := decay_tail P B (t := u-1) (by linarith)
  obtain ⟨h3,h4⟩ := power_ratios ht hu
  have hval (v : ℝ) (k : Bool) (hv : 19/20 ≤ v) :
      level g f k v ≤ g v + f v := by
    cases k
    · exact le_add_of_nonneg_right (P.upper_pos _ hv).le
    · exact le_add_of_nonneg_left (P.lower_pos _).le
  have h5 : t^8 * level g f i u ≤ 300 := by
    have hm := mul_le_mul_of_nonneg_left (hval u i (by linarith))
      (show 0 ≤ t^8 by positivity)
    have hp := add_pos (P.lower_pos u) (P.upper_pos u (by linarith))
    linarith only [hm,h1,mul_le_mul_of_nonneg_right h3 hp.le]
  have h6 : t^8 * level g f (!i) (u-1) ≤ 800 := by
    have hm := mul_le_mul_of_nonneg_left (hval (u-1) (!i) (by linarith))
      (show 0 ≤ t^8 by positivity)
    have hp := add_pos (P.lower_pos (u-1)) (P.upper_pos (u-1) (by linarith))
    linarith only [hm,h2,mul_le_mul_of_nonneg_right h4 hp.le]
  have h7 := scaled_correction (show 16/5 ≤ t by linarith)
  rw [slope_eq hz]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  rw [mul_add,←mul_assoc,h7]
  linarith only [hu0,h5,h6]
theorem gain {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) : CompactGain g f i t := by
  rcases lt_or_ge t 9 with h | h
  · exact compact_gain P B ht h
  refine ⟨correction t,(correction_pos _).le,fun _ hs _ _ ↦ slope_tail P B h hs _,?_⟩
  rw [decay_eq (show 16/5 ≤ t by linarith)]
  linarith only [correction_ratio h,correction_pos t,P.slope_pos ht]
end
end Erdos708.ProductClock
end

-- MomentFar.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {t u : ℝ}
theorem values_three (P : Delay g f) (B : GridBounds g f)
    (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) (k : Bool) :
    t^8 * level g f k u ≤ 300 ∧ t^8 * level g f (!k) (u-1) ≤ 800 ∧
    t^8 * level g f k (u-2) ≤ 28000 := by
  obtain ⟨h1,h2,h3⟩ := ratios ht hu
  have hh (v : ℝ) (j : Bool) (L W : ℝ) (hv : 19/20 ≤ v) (hl : 0 ≤ L)
      (hp : t^8 ≤ L*v^8) (hw : (g v+f v)*v^8 < W) :
      t^8 * level g f j v ≤ L*W := by
    have hq := P.upper_pos v hv
    have he : level g f j v ≤ g v + f v := by
      cases j
      · exact le_add_of_nonneg_right hq.le
      · exact le_add_of_nonneg_left (P.lower_pos _).le
    have hd := mul_le_mul_of_nonneg_left he (show 0 ≤ t^8 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hp (add_pos (P.lower_pos v) hq).le
    linarith only [hd,hmul,mul_le_mul_of_nonneg_left hw.le hl]
  refine ⟨?_,?_,?_⟩
  · linarith only [hh u k 3 100 (by linarith) (by norm_num) h1
      (decay_tail P B (by linarith))]
  · linarith only [hh (u-1) (!k) 8 100 (by linarith) (by norm_num) h2
      (decay_tail P B (by linarith))]
  · linarith only [hh (u-2) k 28 1000 (by linarith) (by norm_num) h3
      (wide_tail P B (by linarith))]
theorem far_slope (P : Delay g f) (B : GridBounds g f)
    (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) (k : Bool) :
    t^8 * slope g f k u ≤ 160 ∧ t^8 * slope g f (!k) (u-1) ≤ 4800 := by
  obtain ⟨h1,h2,h3⟩ := values_three P B ht hu k
  have h4 : leftEnd k ≤ u := by cases k <;> norm_num [leftEnd] <;> linarith
  have h5 : leftEnd (!k) ≤ u-1 := by cases k <;> norm_num [leftEnd] <;> linarith
  rw [slope_eq h4, slope_eq h5, Bool.not_not, show u-1-1=u-2 by ring,
    ←mul_div_assoc,←mul_div_assoc]
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < u)).mpr
    linarith only [h1,h2,hu,ht]
  · apply (div_le_iff₀ (by linarith : 0 < u-1)).mpr
    linarith only [h2,h3,hu,ht]
theorem far_curve (P : Delay g f) (B : GridBounds g f)
    (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) (k : Bool) :
    curvature g f k u ≤ 6000 / (t^8*(t+16/100)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨h1,h2⟩ := far_slope P B ht hu k
  rw [curvature,ite_eq_right (by intro h; linarith [h.2])]
  apply (div_le_div_iff₀ (by linarith : 0 < u) (by positivity)).mpr
  have h3 := mul_le_mul_of_nonneg_right
    (show t^8 * (2*slope g f k u + slope g f (!k) (u-1)) ≤ 5120 by
      linarith only [h1,h2]) (show 0 ≤ t+16/100 by positivity)
  linarith only [h3,hu,ht]
end
end Erdos708.ProductClock.Moment
end

-- MomentTailControls.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
theorem corr_ratio {t : ℝ} (ht : 9 ≤ t) :
    correction (t-1-25/1000) ≤ 3*correction t := by
  let u := t-1-25/1000
  have h1 := scaled_correction (show 16/5 ≤ u by unfold u; linarith)
  have h2 := scaled_correction (show 16/5 ≤ t by linarith)
  have h3 := (ratios ht (show t-1-25/1000 ≤ u from le_rfl)).1
  have ht0 : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  change t^8 * correction u ≤ _
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (correction_pos u).le]
theorem far_controls {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) {t : ℝ} (ht : 9 ≤ t) : Controls g f i t := by
  have ht0 : 0 < t := by linarith
  have h0 : 0 < t^8 := by positivity
  let M := 6000 / (t^8*(t+16/100))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,0,hM.le,le_rfl, fun _ h _ ↦ far_curve P B ht h _, Or.inl rfl,?_⟩
  have hs : leftEnd i ≤ t := by cases i <;> norm_num [leftEnd] <;> linarith
  have hs' : leftEnd (!i) ≤ t-1 := by cases i <;> norm_num [leftEnd] <;> linarith
  have h1 := (far_slope P B ht (show t-1-25/1000 ≤ t-1 by linarith) (!i)).1
  have h2 := far_curve P B ht (show t-1-25/1000 ≤ t-1 by linarith) (!i)
  have h3 : t^8 * M ≤ 6000 := by
    have he : M * (t^8*(t+16/100)) = 6000 := div_mul_cancel₀ _ (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left
      (show 1 ≤ t+16/100 by linarith) (mul_pos h0 hM).le]
  have h4 : t^8 * max ((t+16/100)*curvature g f (!i) (t-1) -
      3*slope g f (!i) (t-1) - 0) 0 ≤ 6000 := by
    rw [mul_max_of_nonneg _ _ h0.le]
    apply max_le
    · have h5 := (le_div_iff₀ (by positivity)).mp h2
      linarith only [h5,mul_pos h0 (P.slope_pos hs')]
    · simp
  have h5 := mul_le_mul_of_nonneg_left (corr_ratio ht) h0.le
  have h6 := scaled_correction (show 16/5 ≤ t by linarith)
  rw [decay_eq (show 16/5 ≤ t by linarith)]
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [h1,h3,h4,h5,h6,mul_pos h0 (P.slope_pos hs)]
end
end Erdos708.ProductClock.Moment
end

-- MomentFull.lean
section
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
theorem Step.transfer_of_grid {K q a b p x : ℝ} {g f : ℝ → ℝ}
    (H : Step K q a b p x) (P : Delay g f) (B : GridBounds g f) :
    transfer g f K (line K q b a) a b p x := by
  apply H.propagate P
  intro i t ht
  rcases lt_or_ge t 9 with hs|hs
  · exact controls_near P B i t ht hs
  · exact far_controls P B i hs
end Erdos708.ProductClock.Moment
end
