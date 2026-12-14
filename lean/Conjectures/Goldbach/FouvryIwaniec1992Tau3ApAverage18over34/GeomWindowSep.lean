import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomWindow
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSepDefs

/-!
Interchanging the separated expansion with the integral defining J.
The resulting estimate is uniform in the ratio of heights.
-/

noncomputable section
open MeasureTheory Finset Filter ComplexConjugate
namespace Dwork.Tau.Mean.Geom.Window

theorem good_mul {β p : Beta} (hb : GoodBeta β) (hp : Measurable p)
    (hn : ∀ t, ‖p t‖ ≤ 1) : GoodBeta (β * p) := by
  refine ⟨hb.measurable.mul hp, fun t => ?_, fun t ht => hb.support t (left_ne_zero_of_mul ht)⟩
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_right (hb.bound _) (norm_nonneg _)).trans
    (by rw [one_mul]; exact hn _)

theorem body_mul (β γ p q : Beta) (v : ℝ) (t : Point) :
    body (β * p) (γ * q) v t = body p q v t * body β γ v t := by
  simp only [body, Pi.mul_apply, map_mul]
  ring

private theorem project_sum {ι : Type} [Countable ι] {β γ : Beta}
    (hb : GoodBeta β) (hg : GoodBeta γ) (v : ℝ) {b : ι → ℂ} {p q : ι → Beta}
    (hm : ∀ i, Measurable (p i) ∧ Measurable (q i))
    (hn : ∀ i t, ‖p i t‖ ≤ 1 ∧ ‖q i t‖ ≤ 1)
    (hs : Summable (fun i => ‖b i‖)) {z : ℂ}
    (hz : ∀ t, body β γ v t ≠ 0 → HasSum (fun i => b i * body (p i) (q i) v t) z) :
    HasSum (fun i => b i * J (β * p i) (γ * q i) v) (z * J β γ v) := by
  have hb' (i : ι) := good_mul hb (hm i).1 (fun t => (hn i t).1)
  have hg' (i : ι) := good_mul hg (hm i).2 (fun t => (hn i t).2)
  let F (i : ι) (t : Point) := b i * body (β * p i) (γ * q i) v t
  have hF : ∀ i, Integrable (F i) := fun i =>
    (integrable_body (hb' i) (hg' i) v).const_mul (b i)
  have h₀ : Integrable (fun t => ‖body β γ v t‖) := (integrable_body hb hg v).norm
  have hle (i : ι) (t : Point) : ‖F i t‖ ≤ ‖b i‖ * ‖body β γ v t‖ := by
    unfold F
    rw [body_mul, norm_mul, norm_mul]
    have h₁ : ‖body (p i) (q i) v t‖ ≤ 1 := by
      rw [body, norm_mul, RCLike.norm_conj]
      exact (mul_le_mul_of_nonneg_right (hn i _).1 (norm_nonneg _)).trans
        (by rw [one_mul]; exact (hn i _).2)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h₁) (norm_nonneg _)
  have hsum : Summable (fun i => ∫ t, ‖F i t‖) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun t => norm_nonneg _) ?_
      (hs.mul_right (∫ t, ‖body β γ v t‖))
    intro i
    rw [← integral_const_mul]
    exact integral_mono (hF i).norm (h₀.const_mul _) (hle i)
  have ht (t : Point) : ∑' i, F i t = z * body β γ v t := by
    by_cases h : body β γ v t = 0
    · simp [F, body_mul, h]
    apply HasSum.tsum_eq
    apply ((hz t h).mul_right _).congr_fun
    intro i
    simp only [F, body_mul, mul_assoc]
  have hi (i : ι) : ∫ t, F i t = b i * J (β * p i) (γ * q i) v := by
    rw [J_eq (hb' i) (hg' i)]
    exact integral_const_mul _ _
  have H := hasSum_integral_of_summable_integral_norm hF hsum
  simp_rw [ht, hi] at H
  rwa [integral_const_mul, ← J_eq hb hg] at H

theorem split_J {ω : ℝ → ℝ} {C κ : ℝ} (hs : LevelSplit ω C)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1) {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → ℂ) (p q : ι → Beta) (w : ι → ℝ → ℂ),
      Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ C ∧
      (∀ i, GoodBeta (p i) ∧ GoodBeta (q i)) ∧
      (∀ i ζ, 1 ≤ ζ → ζ ≤ 2 → ‖w i ζ‖ ≤ 1) ∧
      ∀ v ζ : ℝ, 1 ≤ ζ → ζ ≤ 2 →
        HasSum (fun i => c i * w i ζ * J (p i) (q i) v)
          ((ω (κ * |v| / ζ) : ℂ) * J β γ v) := by
  obtain ⟨ι, hι, c, p, q, w, hsum, hc, hm, hn, hw, he⟩ := hs κ hk hk'
  refine ⟨ι, hι, c, fun i => β * p i, fun i => γ * q i, w, hsum, hc,
    fun i => ⟨good_mul hb (hm i).1 (fun t => (hn i t).1),
      good_mul hg (hm i).2 (fun t => (hn i t).2)⟩, hw, ?_⟩
  intro v ζ hz hz'
  have hs' : Summable (fun i => ‖c i * w i ζ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum
    intro i
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw i ζ hz hz')
  apply project_sum hb hg v hm hn hs'
  intro u hu
  let y' := u.2.2 - v / (u.1 * u.2.1)
  obtain ⟨h₁, h₂, h₃⟩ := hb.support (u.1, u.2.2) (left_ne_zero_of_mul hu)
  obtain ⟨h₄, h₅, h₆⟩ := hg.support (u.2.1, y') (by
    simpa [y'] using right_ne_zero_of_mul (show β _ * conj (γ _) ≠ 0 from hu))
  have hpos : 0 < u.1 * u.2.1 := mul_pos
    ((by norm_num : (0 : ℝ) < 1 / 8).trans_le h₁)
    ((by norm_num : (0 : ℝ) < 1 / 8).trans_le h₄)
  have h := he u.1 u.2.2 u.2.1 y' ζ h₁ h₂ h₃ h₄ h₅ h₆ hz hz'
  have hdet : u.1 * u.2.1 * (u.2.2 - y') = v := by
    rw [show u.2.2 - y' = v / (u.1 * u.2.1) from sub_sub_cancel _ _,
      mul_div_cancel₀ _ hpos.ne']
  rw [hdet] at h
  exact h


/-- A finite test with arbitrary bounded weights on the level coordinate. -/
def Admits {α : Type} (s : Finset α) (u : α → ℂ) (v ζ : α → ℝ) (B : ℝ) : Prop :=
  ∀ (p q : Beta) (w : ℝ → ℂ), GoodBeta p → GoodBeta q →
    (∀ z, 1 ≤ z → z ≤ 2 → ‖w z‖ ≤ 1) →
    ‖∑ k ∈ s, u k * (w (ζ k) * J p q (v k))‖ ≤ B

private theorem separated_sum {α : Type} {s : Finset α} {u : α → ℂ} {v ζ : α → ℝ}
    {ω : ℝ → ℝ} {C κ B : ℝ} (hs : LevelSplit ω C)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1) {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    (hz : ∀ i ∈ s, 1 ≤ ζ i ∧ ζ i ≤ 2) (hB : 0 ≤ B) (hu : Admits s u v ζ B) :
    ‖∑ i ∈ s, u i * ((ω (κ * |v i| / ζ i) : ℂ) * J β γ (v i))‖ ≤ C * B := by
  obtain ⟨ι, _, c, p, q, w, hsum, hc, hgood, hw, he⟩ := split_J hs hk hk' hb hg
  have hmain := hasSum_sum (s := s)
    (f := fun i j => u i * (c j * w j (ζ i) * J (p j) (q j) (v i)))
    (a := fun i => u i * ((ω (κ * |v i| / ζ i) : ℂ) * J β γ (v i)))
    (fun i hi => (he (v i) (ζ i) (hz i hi).1 (hz i hi).2).mul_left (u i))
  refine le_trans (hmain.norm_le_of_bounded (hsum.hasSum.mul_right B) ?_)
    (mul_le_mul_of_nonneg_right hc hB)
  intro j
  have ht := hu (p j) (q j) (w j) (hgood j).1 (hgood j).2 (hw j)
  calc
    _ = ‖c j * ∑ i ∈ s, u i * (w j (ζ i) * J (p j) (q j) (v i))‖ := by
      rw [mul_sum]
      congr 1
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

private theorem scaled_eq {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    {a : ℝ} (ha : 0 < a) {ω : ℝ → ℝ} (hω : LevelCut ω)
    {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2) (v : ℝ) :
    (ω (|v| / z) : ℂ) * J β γ (a * v) =
      (a : ℂ) * ∑ j ∈ indices a,
        (ω (|v| / z) : ℂ) * J (single β a j) (zoom γ a j) v := by
  rw [← mul_sum]
  by_cases h : ω (|v| / z) = 0
  · simp [h]
  have hv : |v| ≤ 6 := by
    have h₁ := (div_le_iff₀ (show 0 < z by linarith)).mp (hω.2.2 _ h).2
    linarith
  rw [J_window hb hg hv ha]
  ring

/-- Uniform transfer to a lower height. Either the height or the level
parameter is kept unchanged. Only the latter case needs the window argument. -/
theorem transfer {α : Type} {s : Finset α} {u : α → ℂ} {v ζ : α → ℝ}
    {ω : ℝ → ℝ} {C κ a B : ℝ} (hs : LevelSplit ω C) (hω : LevelCut ω) (hC : 0 ≤ C)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) (hcase : a = 1 ∨ κ = 1)
    {β γ : Beta} (hb : GoodBeta β) (hg : GoodBeta γ)
    (hz : ∀ i ∈ s, 1 ≤ ζ i ∧ ζ i ≤ 2) (hB : 0 ≤ B) (hu : Admits s u v ζ B) :
    ‖∑ i ∈ s, u i * ((ω (κ * |v i| / ζ i) : ℂ) * J β γ (a * v i))‖ ≤ 2003 * C * B := by
  rcases hcase with rfl | rfl
  · simp only [one_mul]
    refine (separated_sum hs hk hk' hb hg hz hB hu).trans ?_
    have h := mul_nonneg hC hB
    linarith
  let G (j : ℤ) (i : α) := u i * ((ω (|v i| / ζ i) : ℂ) *
    J (single β a j) (zoom γ a j) (v i))
  have hj (j : ℤ) : ‖∑ i ∈ s, G j i‖ ≤ C * B := by
    simpa only [G, one_mul] using separated_sum hs hk hk' (good_single hb a j)
      (good_zoom hg a j) hz hB hu
  simp only [one_mul]
  calc
    _ = ‖(a : ℂ) * ∑ j ∈ indices a, ∑ i ∈ s, G j i‖ := by
      rw [sum_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [scaled_eq hb hg ha hω (hz i hi).1 (hz i hi).2, mul_left_comm]
      simp only [G, mul_sum]
    _ ≤ a * ∑ _j ∈ indices a, C * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (sum_le_sum (fun j _ => hj j))) ha.le
    _ = (a * ((indices a).card : ℝ)) * (C * B) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc 2003]
      exact mul_le_mul_of_nonneg_right (index_bound ha ha') (mul_nonneg hC hB)

end Dwork.Tau.Mean.Geom.Window
