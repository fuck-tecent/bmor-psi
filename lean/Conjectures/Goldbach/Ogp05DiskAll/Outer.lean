import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Data

open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace GaussDisk

def LargeDisk : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, ∀ (f g : Fn) (j : ℕ) (η q β : G),
    Data X L f g j η q → ‖corr X f g η q β‖ * L ^ b ≤ C * X

set_option maxHeartbeats 450000 in
theorem reduced_bound {X Q M T L C K L₀ : ℝ} {f g : Fn} {j : ℕ} (β : G)
    (hX : 3 ≤ X) (hf : B f) (hg : B g) (hu : U f j)
    (hQ : log X ^ (4/200000:ℝ) ≤ Q)
    (hMT : 4*log X ^ (30/200000:ℝ) * √X + 20*log X ≤ min M T)
    {η q : G} (he : 1 ≤ N η) (he' : N η ≤ L ^ (1/100 : ℝ)) (hq : q ≠ 0)
    (hy : 0 < L) (hs : L ≤ log X ^ (1/200000:ℝ)) (hD : L ≤ exp (D X Q M T f j / 40))
    (hc : 0 < C) (hl₀ : 2 ≤ L₀) (hkeq : K = 47 + C + 47 * L₀ ^ b)
    (h0 : ∀ L ≥ L₀, (∀ X : ℝ, ∀ (f g : Fn) (j : ℕ) (η q β : G),
    Data X L f g j η q → ‖corr X f g η q β‖ * L ^ b ≤ C * X) ∧ 2 ≤ L) :
    ‖corr X f g η q β‖ / (π*X) ≤ K * L ^ (-b) := by
  have hx : 0 < X := by linarith
  have hr : 0 < L ^ b := by positivity
  have hl₀' : 0 < L₀ := by linarith
  have hk0 : 0 < K := by rw [hkeq]; positivity
  have hk : 47 + C ≤ K := by rw [hkeq]; exact le_add_of_nonneg_right (by positivity)
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hr]
  have hπ : 1 ≤ π := by linarith [pi_gt_three]
  have hK : K * X ≤ K * (π*X) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx.le hπ) hk0.le
  refine le_trans ?_ hK
  by_cases low : L₀ ≤ L
  · have hl : 1 < L := by linarith
    by_cases hmod : N q ≤ L ^ b
    · have hd : 40 * log L ≤ D X Q M T f j := by
        linarith only [(log_le_iff_le_exp hy).2 hD]
      have h4 := scale_power hX hl hs 4
      have h30 := scale_power hX hl hs 30
      simp only [Nat.cast_ofNat] at h4 h30
      have hwin : 4*L^30*√X + 20*log X ≤ min M T := by
        apply le_trans _ hMT
        change _ ≤ 4*log X^(30/200000:ℝ)*√X + 20*log X
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h30 (by norm_num)) (sqrt_nonneg _)) le_rfl
      have hd' := D_mono (one_le_pow₀ hl.le (n:=4))
        (show 0 ≤ 4*L^30*√X + 20*log X by
          have := log_pos (by linarith : 1 < X); positivity)
        (show 0 ≤ 4*L^30*√X + 20*log X by
          have := log_pos (by linarith : 1 < X); positivity)
        (h4.trans hQ) (hwin.trans (min_le_left _ _)) (hwin.trans (min_le_right _ _))
        (show 0 < D X Q M T f j from (mul_pos (by norm_num) (log_pos hl)).trans_le hd)
      refine le_trans ((h0 L low).1 X f g j η q β ⟨hX, hl, hs, hf, hg, hu,
        hd.trans hd', he, he', hq, hmod⟩) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hx.le
    · have hq' := lt_of_not_ge hmod
      have ht : 1 ≤ X / L^b :=
        (one_le_div hr).2 (bound_from_scale hX hl hs)
      have hc' := coset_le hx.le hq β ht (div_le_div_of_nonneg_left hx.le hr hq'.le)
      refine (mul_le_mul_of_nonneg_right ((corr_le hf hg X η q β).trans hc') hr.le).trans ?_
      rw [← mul_div_assoc, div_mul_cancel₀ _ hr.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) hx.le
  · have ht := disk_le (by linarith : 1 ≤ X)
    have hc' : ((coset X q β).card : ℝ) ≤ 47*X :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ht
    have hm := Real.rpow_le_rpow hy.le (not_le.mp low).le b_pos.le
    refine (mul_le_mul ((corr_le hf hg X η q β).trans hc') hm hr.le (by positivity)).trans ?_
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hx.le
    rw [hkeq]
    linarith

theorem reduce_disk (h : LargeDisk) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∃ C : ℝ, 0 < C ∧ ∀ (X Q M T : ℝ) (f g : GaussianInt → ℂ) (j : ℕ) (β : GaussianInt),
    3 ≤ X → B f → B g → J f j →
    let l := Real.log X
    let b := 1/(200*1000*Real.exp 1000)
    let d := D X Q M T f j
    let L := min (l^(1/200000 : ℝ)) (Real.exp (d/40))
    l^(4/200000 : ℝ) ≤ Q → 4*l^(30/200000 : ℝ)*Real.sqrt X + 20*l ≤ min M T →
    ∀ η q : GaussianInt, 1 ≤ N η → N η ≤ L^(1/100 : ℝ) → q ≠ 0 →
    let R := ‖∑' z : GaussianInt, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(Real.pi*X)
    R ≤ C*L^(-b)) := by
  obtain ⟨C, hc, h⟩ := h
  obtain ⟨L₀, h0⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (2:ℝ)))
  let K := 47 + C + 47 * L₀ ^ b
  have hl₀ : 2 ≤ L₀ := (h0 L₀ le_rfl).2
  have hl₀' : 0 < L₀ := by linarith
  have hk0 : 0 < K := by unfold K; positivity
  have hk : 47 + C ≤ K := by unfold K; exact le_add_of_nonneg_right (by positivity)
  refine ⟨K, hk0, ?_⟩
  intro X Q M T f g j β hX hf hg hu l _ d L hQ hMT η q he he' hq
  change ‖∑' z : G, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(π*X) ≤ K*L^(-b)
  have hp : 0 < l := log_pos (by linarith only [hX] : 1 < X)
  have hy : 0 < L := lt_min (Real.rpow_pos_of_pos hp _) (exp_pos _)
  rw [corr_sum]
  exact reduced_bound β hX hf hg hu hQ hMT he he' hq hy
    (min_le_left _ _) (min_le_right _ _) hc hl₀ rfl h0
