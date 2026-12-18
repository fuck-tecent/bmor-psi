import Conjectures.TriangleLogSaving.N04cV2.Sec012

open Finset
noncomputable section
open Filter MeasureTheory TriangleLogSavingN04cV2
namespace TriangleLogSavingN04cV2

/-! Section 3: Discrete-to-continuous reduction -/

def Z_c (Γ : Finset ℝ) (u : ℝ) : ℂ :=
  ∑ y ∈ Γ, (znM y : ℂ) * Complex.exp (Complex.I * ((y * Real.log u : ℝ) : ℂ))

def f_c (Γ : Finset ℝ) (X u : ℝ) : ℂ :=
  -Z_c Γ (u / X) / (Real.sqrt u : ℂ)

def I_tri (x₀ x₁ N : ℝ) (g₁ g₂ : ℝ → ℂ) : ℂ :=
  ∫ u in x₀..x₁, g₁ u * (∫ v in x₀..(N - u), g₂ v)

lemma nat_ceil_floor_sum {N : ℕ} {X η : ℝ} (hn : (N : ℝ) = 2 * X)
    (hx0 : 0 < X * (1 - η)) (hx1 : 0 ≤ X * (1 + η)) :
    Nat.ceil (X * (1 - η)) + Nat.floor (X * (1 + η)) = N := by
  have hsum : X * (1 - η) + X * (1 + η) = N := by linarith
  have h1 : (Nat.ceil (X * (1 - η)) : ℝ) < X * (1 - η) + 1 := Nat.ceil_lt_add_one hx0.le
  have h2 : X * (1 - η) ≤ Nat.ceil (X * (1 - η)) := Nat.le_ceil _
  have h3 : (Nat.floor (X * (1 + η)) : ℝ) ≤ X * (1 + η) := Nat.floor_le hx1
  have h4 : X * (1 + η) < (Nat.floor (X * (1 + η)) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt1 : Nat.ceil (X * (1 - η)) + Nat.floor (X * (1 + η)) < N + 1 := by
    exact_mod_cast (by linarith : (Nat.ceil (X * (1 - η)) : ℝ) + Nat.floor (X * (1 + η)) < (N : ℝ) + 1)
  have hlt2 : N < Nat.ceil (X * (1 - η)) + Nat.floor (X * (1 + η)) + 1 := by
    exact_mod_cast (by linarith : (N : ℝ) < (Nat.ceil (X * (1 - η)) : ℝ) + Nat.floor (X * (1 + η)) + 1)
  omega

lemma ynI_eq_Icc {N : ℕ} {X η : ℝ} (hn : (N : ℝ) = 2 * X) (hx : 4 ≤ X) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) :
    ynI N X η = Finset.Icc (Nat.ceil (X * (1 - η))) (Nat.floor (X * (1 + η))) := by
  have hx0 : 1 ≤ X * (1 - η) := by nlinarith
  have hx1_0 : 0 ≤ X * (1 + η) := by nlinarith
  have hx1 : X * (1 + η) ≤ N := by nlinarith
  ext a
  simp only [ynI, mem_filter, mem_Icc, Nat.le_floor_iff hx1_0, Nat.ceil_le]
  constructor
  · rintro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    have ha1 : 1 ≤ (a : ℝ) := hx0.trans h2
    have ha2 : (a : ℝ) ≤ N := h3.trans hx1
    exact ⟨⟨by exact_mod_cast ha1, by exact_mod_cast ha2⟩, h2, h3⟩

lemma wTri_Icc {N : ℕ} {X η : ℝ} (hn : (N : ℝ) = 2 * X) (hx : 4 ≤ X) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (g : ℕ → ℂ) :
    wTri N (wWide N X η) (fun a b => g a * g b) =
      ∑ a ∈ Finset.Icc (Nat.ceil (X * (1 - η))) (Nat.floor (X * (1 + η))),
        g a * ∑ b ∈ Finset.Icc (Nat.ceil (X * (1 - η))) (N - a), g b := by
  rw [wNarrow hn, ynI_eq_Icc hn hx hη0 hη]
  have hcf := nat_ceil_floor_sum hn (by nlinarith : 0 < X * (1 - η)) (by nlinarith : 0 ≤ X * (1 + η))
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Icc] at ha
  rw [← Finset.sum_filter, Finset.mul_sum]
  have heq : (Finset.Icc (Nat.ceil (X * (1 - η))) (Nat.floor (X * (1 + η)))).filter (fun b => a + b ≤ N) =
      Finset.Icc (Nat.ceil (X * (1 - η))) (N - a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [heq]

lemma ftc_unit_bound {H H' : ℝ → ℂ} {k : ℝ}
    (hder : ∀ t ∈ Set.uIcc k (k + 1), HasDerivAt H (H' t) t)
    (hcont : ContinuousOn H' (Set.uIcc k (k + 1))) :
    ‖H k - ∫ t in k..(k + 1), H t‖ ≤ ∫ t in k..(k + 1), ‖H' t‖ := by
  have hk : k ≤ k + 1 := by linarith
  have hHc : ContinuousOn H (Set.uIcc k (k + 1)) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have heq : H k - ∫ t in k..(k + 1), H t = ∫ t in k..(k + 1), (H k - H t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hHc.intervalIntegrable,
      intervalIntegral.integral_const]
    simp
  rw [heq]
  have hsub (t : ℝ) (ht : t ∈ Set.Ioc k (k + 1)) : ‖H k - H t‖ ≤ ∫ s in k..(k + 1), ‖H' s‖ := by
    have hftc : H t - H k = ∫ s in k..t, H' s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
      · intro s hs
        exact hder s (Set.uIcc_subset_uIcc (by simp [hk]) (by simp [ht.1.le, ht.2]) hs)
      · exact hcont.intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (by simp [hk]) (by simp [ht.1.le, ht.2]))
    rw [norm_sub_rev, hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
      (ae_of_all _ fun _ => norm_nonneg _) hcont.norm.intervalIntegrable
  refine (intervalIntegral.norm_integral_le_of_norm_le hk (ae_of_all _ hsub) intervalIntegrable_const).trans ?_
  rw [intervalIntegral.integral_const]
  simp

lemma ftc_Ico_bound (H H' : ℝ → ℂ) (m n : ℕ) (hmn : m ≤ n)
    (hder : ∀ t ∈ Set.uIcc (m : ℝ) (n : ℝ), HasDerivAt H (H' t) t)
    (hcont : ContinuousOn H' (Set.uIcc (m : ℝ) (n : ℝ))) :
    ‖(∑ k ∈ Finset.Ico m n, H k) - ∫ t in (m : ℝ)..(n : ℝ), H t‖ ≤
      ∫ t in (m : ℝ)..(n : ℝ), ‖H' t‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hm1 : (m : ℝ) ≤ (m + d : ℕ) := by exact_mod_cast Nat.le_add_right m d
    have hm2 : ((m + d : ℕ) : ℝ) ≤ ((m + (d + 1) : ℕ) : ℝ) := by push_cast; linarith
    have hsub1 : Set.uIcc (m : ℝ) ((m + d : ℕ) : ℝ) ⊆ Set.uIcc (m : ℝ) ((m + (d + 1) : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hm1, Set.uIcc_of_le (hm1.trans hm2)]
      exact Set.Icc_subset_Icc_right hm2
    have hsub2 : Set.uIcc ((m + d : ℕ) : ℝ) (((m + d : ℕ) : ℝ) + 1) ⊆
        Set.uIcc (m : ℝ) ((m + (d + 1) : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (hm1.trans hm2)]
      intro t ht
      refine ⟨hm1.trans ht.1, ht.2.trans_eq (by push_cast; ring)⟩
    have ih' := ih (fun t ht => hder t (hsub1 ht)) (hcont.mono hsub1)
    have hunit := ftc_unit_bound (k := (m + d : ℕ)) (fun t ht => hder t (hsub2 ht)) (hcont.mono hsub2)
    have hHc : ContinuousOn H (Set.uIcc (m : ℝ) ((m + (d + 1) : ℕ) : ℝ)) :=
      fun t ht => (hder t ht).continuousAt.continuousWithinAt
    have hsplit_H : (∫ t in (m : ℝ)..((m + (d + 1) : ℕ) : ℝ), H t) =
        (∫ t in (m : ℝ)..((m + d : ℕ) : ℝ), H t) +
          ∫ t in ((m + d : ℕ) : ℝ)..(((m + d : ℕ) : ℝ) + 1), H t := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hHc.intervalIntegrable (μ := volume)).mono_set hsub1)
        ((hHc.intervalIntegrable (μ := volume)).mono_set hsub2)
      rw [show ((m + (d + 1) : ℕ) : ℝ) = ((m + d : ℕ) : ℝ) + 1 by push_cast; ring]
      exact h1.symm
    have hsplit_norm : (∫ t in (m : ℝ)..((m + (d + 1) : ℕ) : ℝ), ‖H' t‖) =
        (∫ t in (m : ℝ)..((m + d : ℕ) : ℝ), ‖H' t‖) +
          ∫ t in ((m + d : ℕ) : ℝ)..(((m + d : ℕ) : ℝ) + 1), ‖H' t‖ := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.norm.intervalIntegrable (μ := volume)).mono_set hsub1)
        ((hcont.norm.intervalIntegrable (μ := volume)).mono_set hsub2)
      rw [show ((m + (d + 1) : ℕ) : ℝ) = ((m + d : ℕ) : ℝ) + 1 by push_cast; ring]
      exact h1.symm
    have hsum_eq : ∑ k ∈ Finset.Ico m (m + (d + 1)), H k =
        (∑ k ∈ Finset.Ico m (m + d), H k) + H ((m + d : ℕ) : ℝ) := by
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    rw [hsum_eq, hsplit_H, hsplit_norm]
    have hid : ((∑ k ∈ Finset.Ico m (m + d), H k) + H ((m + d : ℕ) : ℝ) -
        ((∫ t in (m : ℝ)..((m + d : ℕ) : ℝ), H t) +
          ∫ t in ((m + d : ℕ) : ℝ)..(((m + d : ℕ) : ℝ) + 1), H t)) =
        ((∑ k ∈ Finset.Ico m (m + d), H k) - ∫ t in (m : ℝ)..((m + d : ℕ) : ℝ), H t) +
          (H ((m + d : ℕ) : ℝ) - ∫ t in ((m + d : ℕ) : ℝ)..(((m + d : ℕ) : ℝ) + 1), H t) := by ring
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add ih' hunit)

lemma trapezoid_unit_bound {h h' h'' : ℝ → ℂ} {k K : ℝ}
    (h1 : ∀ t ∈ Set.uIcc k (k + 1), HasDerivAt h (h' t) t)
    (h2 : ∀ t ∈ Set.uIcc k (k + 1), HasDerivAt h' (h'' t) t)
    (hc : ContinuousOn h'' (Set.uIcc k (k + 1)))
    (hb : ∀ t ∈ Set.Icc k (k + 1), ‖h'' t‖ ≤ K) :
    ‖(h k + h (k + 1)) / 2 - ∫ t in k..(k + 1), h t‖ ≤ K / 8 := by
  have hk : k ≤ k + 1 := by linarith
  have hc_h : ContinuousOn h (Set.uIcc k (k + 1)) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have hc_h' : ContinuousOn h' (Set.uIcc k (k + 1)) := fun t ht => (h2 t ht).continuousAt.continuousWithinAt
  let q (t : ℝ) : ℂ := ((t - k - 1 / 2 : ℝ) : ℂ)
  let p (t : ℝ) : ℂ := (((t - k) * (t - (k + 1)) / 2 : ℝ) : ℂ)
  have hq : ∀ t ∈ Set.uIcc k (k + 1), HasDerivAt q (1 : ℂ) t := fun t _ => by
    have hd := (((hasDerivAt_id t).sub_const k).sub_const (1 / 2 : ℝ)).ofReal_comp
    simpa [q] using hd
  have hp : ∀ t ∈ Set.uIcc k (k + 1), HasDerivAt p (q t) t := fun t _ => by
    have hd := ((((hasDerivAt_id t).sub_const k).mul ((hasDerivAt_id t).sub_const (k + 1))).div_const 2).ofReal_comp
    refine hd.congr_deriv ?_
    simp only [q, id_eq, one_mul, mul_one]
    push_cast
    ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hq h1 intervalIntegrable_const hc_h'.intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp h2
    (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn.intervalIntegrable
    hc.intervalIntegrable
  have hq0 : q k = (-1 / 2 : ℂ) := by simp [q]; ring
  have hq1 : q (k + 1) = (1 / 2 : ℂ) := by simp [q]; ring
  have hp0 : p k = 0 := by simp [p]
  have hp1 : p (k + 1) = 0 := by simp [p]
  have hid : (h k + h (k + 1)) / 2 - ∫ t in k..(k + 1), h t = - ∫ t in k..(k + 1), p t * h'' t := by
    simp only [one_mul, hq1, hq0, hp1, hp0, zero_mul, sub_zero] at hibp1 hibp2
    linear_combination hibp2 - hibp1
  rw [hid, norm_neg]
  have hK : 0 ≤ K := (norm_nonneg (h'' k)).trans (hb k ⟨le_rfl, by linarith⟩)
  have h8 := intervalIntegral.norm_integral_le_of_norm_le_const (a := k) (b := k + 1) (C := K / 8)
    (f := fun t => p t * h'' t) fun t ht => ?_
  · rw [show k + 1 - k = 1 by ring, abs_one, mul_one] at h8
    exact h8
  · rw [Set.uIoc_of_le hk] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hp_bd : |(t - k) * (t - (k + 1)) / 2| ≤ 1 / 8 := by
      have ht1 : 0 ≤ t - k := by linarith [ht.1]
      have ht2 : 0 ≤ k + 1 - t := by linarith [ht.2]
      have hsq : 4 * ((t - k) * (k + 1 - t)) ≤ 1 := by
        nlinarith [sq_nonneg (2 * (t - k) - 1)]
      have hneg : |(t - k) * (t - (k + 1)) / 2| = (t - k) * (k + 1 - t) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          show (t - k) * (t - (k + 1)) = -((t - k) * (k + 1 - t)) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg ht1 ht2)]
      rw [hneg]
      linarith
    exact (mul_le_mul hp_bd (hb t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma trapezoid_sum_bound {h h' h'' : ℝ → ℂ} {K : ℝ} (m n : ℕ) (hmn : m ≤ n)
    (h1 : ∀ t ∈ Set.uIcc (m : ℝ) (n : ℝ), HasDerivAt h (h' t) t)
    (h2 : ∀ t ∈ Set.uIcc (m : ℝ) (n : ℝ), HasDerivAt h' (h'' t) t)
    (hc : ContinuousOn h'' (Set.uIcc (m : ℝ) (n : ℝ)))
    (hb : ∀ t ∈ Set.Icc (m : ℝ) (n : ℝ), ‖h'' t‖ ≤ K) :
    ‖(∑ k ∈ Finset.Icc m n, h k) - (∫ t in (m : ℝ)..(n : ℝ), h t) - (h m + h n) / 2‖ ≤
      ((n : ℝ) - m) * K / 8 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, intervalIntegral.integral_same, sub_zero]
    rw [show h (m : ℝ) - (h (m : ℝ) + h (m : ℝ)) / 2 = 0 by ring, norm_zero]
    norm_num
  | succ d ih =>
    have hm1 : (m : ℝ) ≤ (m + d : ℕ) := by exact_mod_cast Nat.le_add_right m d
    have hm2 : ((m + d : ℕ) : ℝ) ≤ ((m + (d + 1) : ℕ) : ℝ) := by push_cast; linarith
    have hsub1 : Set.uIcc (m : ℝ) ((m + d : ℕ) : ℝ) ⊆ Set.uIcc (m : ℝ) ((m + (d + 1) : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hm1, Set.uIcc_of_le (hm1.trans hm2)]
      exact Set.Icc_subset_Icc_right hm2
    have hsub2 : Set.uIcc ((m + d : ℕ) : ℝ) (((m + d : ℕ) : ℝ) + 1) ⊆
        Set.uIcc (m : ℝ) ((m + (d + 1) : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (hm1.trans hm2)]
      intro t ht
      refine ⟨hm1.trans ht.1, ht.2.trans_eq (by push_cast; ring)⟩
    have ih' := ih (fun t ht => h1 t (hsub1 ht)) (fun t ht => h2 t (hsub1 ht))
      (hc.mono hsub1) (fun t ht => hb t ⟨ht.1, ht.2.trans hm2⟩)
    have hunit := trapezoid_unit_bound (k := (m + d : ℕ)) (fun t ht => h1 t (hsub2 ht))
      (fun t ht => h2 t (hsub2 ht)) (hc.mono hsub2) fun t ht => by
        rw [← Set.uIcc_of_le (by linarith : ((m + d : ℕ) : ℝ) ≤ (m + d : ℕ) + 1)] at ht
        have ht' := hsub2 ht
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right m (d + 1))] at ht'
        exact hb t ht'
    have hHc : ContinuousOn h (Set.uIcc (m : ℝ) ((m + (d + 1) : ℕ) : ℝ)) :=
      fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    have hsplit : (∫ t in (m : ℝ)..((m + (d + 1) : ℕ) : ℝ), h t) =
        (∫ t in (m : ℝ)..((m + d : ℕ) : ℝ), h t) +
          ∫ t in ((m + d : ℕ) : ℝ)..(((m + d : ℕ) : ℝ) + 1), h t := by
      have h1' := intervalIntegral.integral_add_adjacent_intervals
        ((hHc.intervalIntegrable (μ := volume)).mono_set hsub1)
        ((hHc.intervalIntegrable (μ := volume)).mono_set hsub2)
      rw [show ((m + (d + 1) : ℕ) : ℝ) = ((m + d : ℕ) : ℝ) + 1 by push_cast; ring]
      exact h1'.symm
    have hsum_eq : ∑ k ∈ Finset.Icc m (m + (d + 1)), h k =
        (∑ k ∈ Finset.Icc m (m + d), h k) + h ((m + (d + 1) : ℕ) : ℝ) := by
      rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), Nat.add_assoc]
    have hcast : ((m + d : ℕ) : ℝ) + 1 = ((m + (d + 1) : ℕ) : ℝ) := by push_cast; ring
    have hid : (∑ k ∈ Finset.Icc m (m + (d + 1)), h k) -
        (∫ t in (m : ℝ)..((m + (d + 1) : ℕ) : ℝ), h t) -
        (h m + h ((m + (d + 1) : ℕ) : ℝ)) / 2 =
        ((∑ k ∈ Finset.Icc m (m + d), h k) - (∫ t in (m : ℝ)..((m + d : ℕ) : ℝ), h t) -
          (h m + h ((m + d : ℕ) : ℝ)) / 2) +
          ((h ((m + d : ℕ) : ℝ) + h (((m + d : ℕ) : ℝ) + 1)) / 2 -
            ∫ t in ((m + d : ℕ) : ℝ)..(((m + d : ℕ) : ℝ) + 1), h t) := by
      rw [hsum_eq, hsplit, ← hcast]; ring
    rw [hid]
    have hrhs : (((m + d : ℕ) : ℝ) - m) * K / 8 + K / 8 =
        (((m + (d + 1) : ℕ) : ℝ) - m) * K / 8 := by
      push_cast; ring
    exact (norm_add_le _ _).trans ((add_le_add ih' hunit).trans_eq hrhs)

def fc_term (X y u : ℝ) : ℂ :=
  -((Real.sqrt u : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ))

def f_c' (Γ : Finset ℝ) (X u : ℝ) : ℂ :=
  ∑ y ∈ Γ, (znM y : ℂ) * (((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / (u : ℂ) * fc_term X y u)

def f_c'' (Γ : Finset ℝ) (X u : ℝ) : ℂ :=
  ∑ y ∈ Γ, (znM y : ℂ) *
    ((((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) * ((-3 / 2 : ℂ) + (y : ℂ) * Complex.I) / ((u : ℂ) ^ 2)) *
      fc_term X y u)

lemma fc_eq_sum (Γ : Finset ℝ) (X u : ℝ) :
    f_c Γ X u = ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y u := by
  unfold f_c Z_c fc_term
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma hasDerivAt_fc_term {X y u : ℝ} (hX : 0 < X) (hu : 0 < u) :
    HasDerivAt (fc_term X y) (((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / (u : ℂ) * fc_term X y u) u := by
  have hsq : HasDerivAt (fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ)⁻¹)
      ((Real.sqrt u : ℂ)⁻¹ / (2 * (u : ℂ))) u := by
    have h1 := (((Real.hasDerivAt_sqrt hu.ne').ofReal_comp).inv
      (by exact_mod_cast (Real.sqrt_pos.mpr hu).ne')).neg
    refine h1.congr_deriv ?_
    have hsq2 : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by exact_mod_cast Real.sq_sqrt hu.le
    have hsnz : (Real.sqrt u : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu).ne'
    have hunz : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast
    rw [hsq2]
    field_simp [hsnz, hunz]
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) * (Complex.I * (y : ℂ) / (u : ℂ))) u := by
    have hlog : HasDerivAt (fun t : ℝ => Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ))
        (Complex.I * (y : ℂ) / (u : ℂ)) u := by
      have hd1 := (((hasDerivAt_id u).div_const X).log (div_ne_zero hu.ne' hX.ne')).const_mul y
      have hd2 := hd1.ofReal_comp.const_mul Complex.I
      refine hd2.congr_deriv ?_
      simp only [id_eq]
      have hunz : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      push_cast
      field_simp [hX.ne', hunz]
    exact hlog.cexp
  have hprod : HasDerivAt (fc_term X y)
      ((Real.sqrt u : ℂ)⁻¹ / (2 * (u : ℂ)) * Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) +
        (-((Real.sqrt u : ℝ) : ℂ)⁻¹) *
          (Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) * (Complex.I * (y : ℂ) / (u : ℂ)))) u :=
    hsq.mul hexp
  refine hprod.congr_deriv ?_
  have hsnz : (Real.sqrt u : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu).ne'
  have hunz : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  unfold fc_term
  field_simp [hsnz, hunz]
  ring

lemma hasDerivAt_f_c {Γ : Finset ℝ} {X u : ℝ} (hX : 0 < X) (hu : 0 < u) :
    HasDerivAt (f_c Γ X) (f_c' Γ X u) u := by
  have heq : f_c Γ X = fun t => ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y t := by
    ext t; exact fc_eq_sum Γ X t
  rw [heq]
  exact HasDerivAt.fun_sum fun y _ => (hasDerivAt_fc_term hX hu).const_mul (znM y : ℂ)

lemma hasDerivAt_f_c' {Γ : Finset ℝ} {X u : ℝ} (hX : 0 < X) (hu : 0 < u) :
    HasDerivAt (f_c' Γ X) (f_c'' Γ X u) u := by
  unfold f_c' f_c''
  refine HasDerivAt.fun_sum fun y _ => ?_
  have hunz : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hinv : HasDerivAt (fun t : ℝ => ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / (t : ℂ))
      (-(((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / (u : ℂ) ^ 2)) u := by
    have hd := (hasDerivAt_id u).ofReal_comp.inv hunz
    refine (hd.const_mul ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I)).congr_deriv ?_
    simp only [id_eq]
    push_cast
    field_simp [hunz]
  have hmul := (hinv.mul (hasDerivAt_fc_term (y := y) hX hu)).const_mul (znM y : ℂ)
  refine hmul.congr_deriv ?_
  field_simp [hunz]
  ring

lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma f_c_continuousOn_deriv {Γ : Finset ℝ} {a b X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hX : 0 < X) :
    ContinuousOn (f_c' Γ X) (Set.uIcc a b) ∧ ContinuousOn (f_c'' Γ X) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hlog : ContinuousOn (fun u : ℝ => Real.log (u / X)) (Set.Icc a b) :=
    continuousOn_id.div_const X |>.log fun u hu => div_ne_zero (ha.trans_le hu.1).ne' hX.ne'
  have hterm (y : ℝ) : ContinuousOn (fc_term X y) (Set.Icc a b) := by
    refine ContinuousOn.mul ?_ (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog))))
    exact ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn).inv₀ fun u hu => by
      dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha.trans_le hu.1)).ne').neg
  have hcu : ContinuousOn (fun u : ℝ => (u : ℂ)) (Set.Icc a b) := Complex.continuous_ofReal.continuousOn
  refine ⟨continuousOn_sum Γ fun y _ => ?_, continuousOn_sum Γ fun y _ => ?_⟩
  · exact continuousOn_const.mul ((continuousOn_const.div hcu fun u hu => by
      dsimp; exact_mod_cast (ha.trans_le hu.1).ne').mul (hterm y))
  · exact continuousOn_const.mul ((continuousOn_const.div (hcu.pow 2) fun u hu => by
      dsimp; exact_mod_cast pow_ne_zero 2 (ha.trans_le hu.1).ne').mul (hterm y))

lemma hasDerivAt_fc_anti {X y u : ℝ} (hX : 0 < X) (hu : 0 < u) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
      (fc_term X y u) u := by
  have hsq : HasDerivAt (fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ))
      (-((2 * (Real.sqrt u : ℂ))⁻¹)) u := by
    have h1 := ((Real.hasDerivAt_sqrt hu.ne').ofReal_comp).neg
    refine h1.congr_deriv ?_
    push_cast
    ring
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) * (Complex.I * (y : ℂ) / (u : ℂ))) u := by
    have hlog : HasDerivAt (fun t : ℝ => Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ))
        (Complex.I * (y : ℂ) / (u : ℂ)) u := by
      have hd1 := (((hasDerivAt_id u).div_const X).log (div_ne_zero hu.ne' hX.ne')).const_mul y
      have hd2 := hd1.ofReal_comp.const_mul Complex.I
      refine hd2.congr_deriv ?_
      simp only [id_eq]
      have hunz : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      push_cast
      field_simp [hX.ne', hunz]
    exact hlog.cexp
  have hden : (1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hd : HasDerivAt (fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
      ((-((2 * (Real.sqrt u : ℂ))⁻¹) * Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) +
        (-((Real.sqrt u : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) *
          (Complex.I * (y : ℂ) / (u : ℂ)))) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) u :=
    (hsq.mul hexp).div_const _
  refine hd.congr_deriv ?_
  have hsq2 : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by exact_mod_cast Real.sq_sqrt hu.le
  have hsnz : (Real.sqrt u : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu).ne'
  have hnum : -((2 * (Real.sqrt u : ℂ))⁻¹) * Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) +
      (-((Real.sqrt u : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((y * Real.log (u / X) : ℝ) : ℂ)) *
        (Complex.I * (y : ℂ) / (u : ℂ))) =
      fc_term X y u * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
    unfold fc_term
    rw [← hsq2]
    field_simp [hsnz]
    ring
  rw [hnum, mul_div_cancel_right₀ _ hden]

lemma fc_term_norm {X y u : ℝ} (hu : 0 < u) : ‖fc_term X y u‖ = (Real.sqrt u)⁻¹ := by
  unfold fc_term
  rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hu), mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma fc_bounds {Γ : Finset ℝ} {X u : ℝ} {N : ℕ}
    (hN : 16 ≤ N) (hΓ : ∀ y ∈ Γ, 10 ≤ y ∧ y ≤ Real.sqrt N)
    (hm : (∑ y ∈ Γ, (znM y : ℝ)) ≤ Real.sqrt N / 4) (hu : (N : ℝ) / 4 ≤ u) :
    ‖f_c Γ X u‖ ≤ 1 ∧ ‖f_c' Γ X u‖ ≤ 4 / Real.sqrt N ∧ ‖f_c'' Γ X u‖ ≤ 64 / N := by
  have hNp : (0 : ℝ) < N := by positivity
  have hu0 : 0 < u := by linarith
  have hsu : Real.sqrt N / 2 ≤ Real.sqrt u := by
    have h1 : Real.sqrt N / 2 = Real.sqrt (N / 4 : ℝ) := by
      rw [Real.sqrt_div hNp.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h1]
    exact Real.sqrt_le_sqrt hu
  have hsu' : (Real.sqrt u)⁻¹ ≤ 2 / Real.sqrt N := by
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hu0)]
    calc (1 : ℝ) ≤ (Real.sqrt u / (Real.sqrt N / 2)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = 2 / Real.sqrt N * Real.sqrt u := by ring
  have hnsq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNp.le
  refine ⟨?_, ?_, ?_⟩
  · rw [fc_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    have hb1 : ∀ y ∈ Γ, ‖(znM y : ℂ) * fc_term X y u‖ ≤ (znM y : ℝ) * (2 / Real.sqrt N) := fun y _ => by
      rw [norm_mul, Complex.norm_natCast, fc_term_norm hu0]
      exact mul_le_mul_of_nonneg_left hsu' (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hb1).trans ?_
    rw [← Finset.sum_mul]
    have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
    calc (∑ y ∈ Γ, (znM y : ℝ)) * (2 / Real.sqrt N) ≤ (Real.sqrt N / 4) * (2 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 1 / 2 := by field_simp [hsn.ne']; ring
      _ ≤ 1 := by norm_num
  · unfold f_c'
    refine (norm_sum_le _ _).trans ?_
    have hb2 : ∀ y ∈ Γ,
        ‖(znM y : ℂ) * (((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / (u : ℂ) * fc_term X y u)‖ ≤
          (znM y : ℝ) * ((2 * Real.sqrt N / u) * (2 / Real.sqrt N)) := fun y hy => by
      obtain ⟨hy1, hy2⟩ := hΓ y hy
      rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, fc_term_norm hu0, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu0]
      have hn1 : ‖(-1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 * Real.sqrt N := by
        have ht := norm_add_le (-1 / 2 : ℂ) ((y : ℂ) * Complex.I)
        have hhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          Complex.norm_I, mul_one] at ht
        linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (div_le_div_of_nonneg_right hn1 hu0.le) hsu' (by positivity) (by positivity))
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hb2).trans ?_
    rw [← Finset.sum_mul]
    have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
    calc (∑ y ∈ Γ, (znM y : ℝ)) * ((2 * Real.sqrt N / u) * (2 / Real.sqrt N))
        ≤ (Real.sqrt N / 4) * ((2 * Real.sqrt N / (N / 4 : ℝ)) * (2 / Real.sqrt N)) := by
          refine mul_le_mul hm (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) (by positivity))
            (by positivity) (by positivity)
      _ = 4 * Real.sqrt N / N := by field_simp [hsn.ne', hNp.ne']; ring
      _ = 4 / Real.sqrt N := by
          rw [div_eq_div_iff hNp.ne' hsn.ne', mul_assoc, ← sq, hnsq, mul_comm]
  · unfold f_c''
    refine (norm_sum_le _ _).trans ?_
    have hb3 : ∀ y ∈ Γ,
        ‖(znM y : ℂ) *
          ((((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) * ((-3 / 2 : ℂ) + (y : ℂ) * Complex.I) / ((u : ℂ) ^ 2)) *
            fc_term X y u)‖ ≤
          (znM y : ℝ) * ((4 * (N : ℝ) / u ^ 2) * (2 / Real.sqrt N)) := fun y hy => by
      obtain ⟨hy1, hy2⟩ := hΓ y hy
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, fc_term_norm hu0,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      have hn1 : ‖(-1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 * y := by
        have ht := norm_add_le (-1 / 2 : ℂ) ((y : ℂ) * Complex.I)
        have hhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          Complex.norm_I, mul_one] at ht
        linarith
      have hn2 : ‖(-3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 * y := by
        have ht := norm_add_le (-3 / 2 : ℂ) ((y : ℂ) * Complex.I)
        have hhalf : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
        rw [hhalf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          Complex.norm_I, mul_one] at ht
        linarith
      have hpr : ‖(-1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖(-3 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ 4 * (N : ℝ) := by
        have hy2sq : y ^ 2 ≤ N := by
          have := mul_self_le_mul_self (by linarith) hy2
          rwa [Real.mul_self_sqrt hNp.le, ← sq] at this
        calc ‖(-1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ * ‖(-3 / 2 : ℂ) + (y : ℂ) * Complex.I‖
            ≤ (2 * y) * (2 * y) := mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
          _ = 4 * y ^ 2 := by ring
          _ ≤ 4 * N := by linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (div_le_div_of_nonneg_right hpr (sq_nonneg u)) hsu' (by positivity) (by positivity))
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hb3).trans ?_
    rw [← Finset.sum_mul]
    have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
    have hu2 : ((N : ℝ) / 4) ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) hu
    calc (∑ y ∈ Γ, (znM y : ℝ)) * ((4 * (N : ℝ) / u ^ 2) * (2 / Real.sqrt N))
        ≤ (Real.sqrt N / 4) * ((4 * (N : ℝ) / ((N : ℝ) / 4) ^ 2) * (2 / Real.sqrt N)) := by
          refine mul_le_mul hm (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hu2) (by positivity))
            (by positivity) (by positivity)
      _ = 32 / (N : ℝ) := by field_simp [hsn.ne', hNp.ne']; ring
      _ ≤ 64 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hNp.le

lemma sum_znM_div_bound (Z : znZ) (rh : RiemannHypothesis) {Γ : Finset ℝ} {A B : ℝ} {N : ℕ}
    (ha : 100 ≤ A) (hab : A ≤ B) (hbN : B ≤ N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ∑ y ∈ Γ, (znM y : ℝ) / y ≤ 2 * (Real.log N) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hlN : 2 ≤ Real.log N := by
    have : Real.exp 2 ≤ 10 := by
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul (Real.exp_one_lt_d9.le.trans (by norm_num))
            (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos _).le (by norm_num)
        _ ≤ 10 := by norm_num
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by linarith [ha, hab, hbN]))
  have hg : ∀ t ∈ Set.uIcc A B, HasDerivAt (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ)) ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ((hasDerivAt_inv (hA0.trans_le ht.1).ne').congr_deriv (by ring)).ofReal_comp
  have hg' : ContinuousOn (fun t : ℝ => ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ)) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_pow 2 (s := Set.Icc A B)).inv₀ fun t ht => pow_ne_zero 2 (hA0.trans_le ht.1).ne').neg)
  have habel := abel_sum_eq hA0 hab (fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩) hg hg'
  have hsum_norm : ∑ y ∈ Γ, (znM y : ℝ) / y = ‖∑ y ∈ Γ, (znM y : ℂ) * ((y⁻¹ : ℝ) : ℂ)‖ := by
    have heq : ∑ y ∈ Γ, (znM y : ℂ) * ((y⁻¹ : ℝ) : ℂ) = ((∑ y ∈ Γ, (znM y : ℝ) / y : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    refine Finset.sum_nonneg fun y hy => div_nonneg (Nat.cast_nonneg _) (by linarith [((hΓ y).mp hy).1])
  have hI1 : ‖∫ t in A..B, ((t⁻¹ : ℝ) : ℂ) * (znD t : ℂ)‖ ≤ (Real.log N) ^ 2 := by
    have heq : ∫ t in A..B, ((t⁻¹ : ℝ) : ℂ) * (znD t : ℂ) = ((∫ t in A..B, znD t / t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    let F (t : ℝ) := (Real.log (t / (2 * Real.pi))) ^ 2 / (4 * Real.pi)
    have hder : ∀ t ∈ Set.uIcc A B, HasDerivAt F (znD t / t) t := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 < t := hA0.trans_le ht.1
      have hd := (((hasDerivAt_id t).div_const (2 * Real.pi)).log (div_ne_zero ht0.ne' (by positivity))).pow 2 |>.div_const (4 * Real.pi)
      refine hd.congr_deriv ?_
      simp only [id_eq]; unfold znD; field_simp [ht0.ne', Real.pi_ne_zero]; ring
    have hcc : ContinuousOn (fun t => znD t / t) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.div ?_ continuousOn_id fun t ht => (hA0.trans_le ht.1).ne'
      exact (((continuousOn_id (s := Set.Icc A B)).div_const _).log fun t ht =>
        div_ne_zero (hA0.trans_le ht.1).ne' (by positivity)).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcc.intervalIntegrable]
    have hlogA : 0 ≤ Real.log (A / (2 * Real.pi)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])
    have hlogB1 : 0 ≤ Real.log (B / (2 * Real.pi)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])
    have hlogB2 : Real.log (B / (2 * Real.pi)) ≤ Real.log N := Real.log_le_log (by positivity)
      (by calc B / (2 * Real.pi) ≤ B := div_le_self hB0.le (by linarith [Real.pi_gt_three])
            _ ≤ N := hbN)
    have hFA : 0 ≤ F A := by unfold F; positivity
    have hFB : F B ≤ (Real.log N) ^ 2 := by
      unfold F
      exact (div_le_self (sq_nonneg _) (by linarith [Real.pi_gt_three])).trans (sq_le_sq' (by linarith) hlogB2)
    have hFAB : F A ≤ F B := by
      unfold F
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hab (by positivity)))) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hFAB)]
    linarith
  have herr_bd := errE_bound Z rh (by linarith : 3 ≤ A) hbN hΓ
  have herr1 : ‖(errE Γ A B : ℂ) * ((B⁻¹ : ℝ) : ℂ)‖ ≤ 30 * Real.log N / A := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos hB0, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) (herr_bd B ⟨hab, le_rfl⟩) hA0 hab
  have herr2 : ‖∫ t in A..B, (errE Γ A t : ℂ) * ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ)‖ ≤ 30 * Real.log N / A := by
    have hdom : ∫ t in A..B, 30 * Real.log N / t ^ 2 ≤ 30 * Real.log N / A := by
      let G (t : ℝ) := -(30 * Real.log N / t)
      have hder : ∀ t ∈ Set.uIcc A B, HasDerivAt G (30 * Real.log N / t ^ 2) t := fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        have ht0 : t ≠ 0 := (hA0.trans_le ht.1).ne'
        refine ((hasDerivAt_inv ht0).const_mul (30 * Real.log N)).neg.congr_deriv ?_
        field_simp [ht0]
      have hcc : ContinuousOn (fun t : ℝ => 30 * Real.log N / t ^ 2) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (hA0.trans_le ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcc.intervalIntegrable]
      dsimp only [G]
      linarith [show (0 : ℝ) ≤ 30 * Real.log N / B by positivity]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ ?_).trans hdom
    · refine ae_of_all _ fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos (hA0.trans ht.1)), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (herr_bd t ⟨ht.1.le, ht.2⟩) (sq_nonneg t)
    · have hcc : ContinuousOn (fun t : ℝ => 30 * Real.log N / t ^ 2) (Set.uIcc A B) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (hA0.trans_le ht.1).ne'
      exact hcc.intervalIntegrable
  have hsmall : 30 * Real.log N / A ≤ 1 / 2 * (Real.log N) ^ 2 := by
    have h1 : 30 / A ≤ 1 := by rw [div_le_one hA0]; linarith
    have h2 : 30 * Real.log N / A = (30 / A) * Real.log N := by ring
    nlinarith
  have hid : ∑ y ∈ Γ, (znM y : ℂ) * ((y⁻¹ : ℝ) : ℂ) =
      (∫ t in A..B, ((t⁻¹ : ℝ) : ℂ) * (znD t : ℂ)) +
        ((errE Γ A B : ℂ) * ((B⁻¹ : ℝ) : ℂ) -
          ∫ t in A..B, (errE Γ A t : ℂ) * ((-((t ^ 2 : ℝ)⁻¹ : ℝ) : ℝ) : ℂ)) := by
    linear_combination habel
  rw [hsum_norm, hid]
  have htri := (norm_add_le _ _).trans
    (add_le_add hI1 ((norm_sub_le _ _).trans (add_le_add herr1 herr2)))
  linarith

lemma W_c_norm_bound (Z : znZ) (rh : RiemannHypothesis) {Γ : Finset ℝ} {A B X a b : ℝ} {N : ℕ}
    (ha : 100 ≤ A) (hab : A ≤ B) (hbN : B ≤ N) (hX : 0 < X)
    (ha0 : 0 < a) (hab' : a ≤ b) (hb1 : b ≤ N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ‖∫ v in a..b, f_c Γ X v‖ ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hfc_cont (y : ℝ) : ContinuousOn (fc_term X y) (Set.uIcc a b) := by
    have hlog : ContinuousOn (fun v : ℝ => Real.log (v / X)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab']
      exact (continuousOn_id (s := Set.Icc a b)).div_const X |>.log fun v hv =>
        div_ne_zero (ha0.trans_le hv.1).ne' hX.ne'
    refine ContinuousOn.mul ?_ (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog))))
    rw [Set.uIcc_of_le hab']
    exact ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn).inv₀ fun v hv => by
      dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha0.trans_le hv.1)).ne').neg
  have heq : ∫ v in a..b, f_c Γ X v =
      ∑ y ∈ Γ, (znM y : ℂ) *
        (-(((Real.sqrt b : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
          (-(((Real.sqrt a : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)))) := by
    have hsum_eq : (fun v => f_c Γ X v) = fun v => ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y v := by
      ext v; exact fc_eq_sum Γ X v
    rw [hsum_eq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hy0 : 0 < y := (by linarith : (0 : ℝ) < A).trans ((hΓ y).mp hy).1
      simpa [neg_mul, neg_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
        (fun v hv => by
          rw [Set.uIcc_of_le hab'] at hv
          exact hasDerivAt_fc_anti hX (ha0.trans_le hv.1) hy0) (hfc_cont y).intervalIntegrable
    · exact fun y _ => (continuousOn_const.mul (hfc_cont y)).intervalIntegrable
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hterm (y : ℝ) (hy : y ∈ Γ) :
      ‖(znM y : ℂ) *
        (-(((Real.sqrt b : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
          (-(((Real.sqrt a : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))))‖ ≤
        2 * Real.sqrt N * ((znM y : ℝ) / y) := by
    have hy0 : 0 < y := (by linarith : (0 : ℝ) < A).trans ((hΓ y).mp hy).1
    have hden : y ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
      have h1 : (((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im) = y := by simp
      calc y = |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| := by rw [h1, abs_of_pos hy0]
        _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have hsub1 (v : ℝ) (hv0 : 0 < v) (hvN : v ≤ N) :
        ‖-(((Real.sqrt v : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (v / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤ Real.sqrt N / y := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hv0), mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hvN) hy0 hden
    rw [norm_mul, Complex.norm_natCast]
    have htri := (norm_sub_le _ _).trans
      ((add_le_add (hsub1 b (ha0.trans_le hab') hb1) (hsub1 a ha0 (hab'.trans hb1))).trans_eq
        (show (Real.sqrt N / y + Real.sqrt N / y : ℝ) = 2 * Real.sqrt N / y by ring))
    calc (znM y : ℝ) * _ ≤ (znM y : ℝ) * (2 * Real.sqrt N / y) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
      _ = 2 * Real.sqrt N * ((znM y : ℝ) / y) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_znM_div_bound Z rh ha hab hbN hΓ) (by positivity)).trans_eq (by ring)

lemma sec3_discrete_to_continuous (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hx : 4 ≤ X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hXη : 1 ≤ X * η) (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y)
    (hm : (∑ y ∈ Γ, (znM y : ℝ)) ≤ Real.sqrt N / 4) :
    ‖wTri N (wWide N X η) (fun a b => f_c Γ X a * f_c Γ X b) -
        I_tri (X * (1 - η)) (X * (1 + η)) N (f_c Γ X) (f_c Γ X)‖ ≤
      32 * Real.sqrt N * (Real.log N) ^ 2 + 70 * (X * η) * (Real.log N) ^ 2 := by
  let x₀ := X * (1 - η)
  let x₁ := X * (1 + η)
  let a₀ := Nat.ceil x₀
  let a₁ := Nat.floor x₁
  have hNp : (0 : ℝ) < N := by positivity
  have hx0_pos : (N : ℝ) / 4 ≤ x₀ := by unfold x₀; nlinarith
  have hx0_pos' : 0 < x₀ := by linarith
  have hx1_le : x₁ ≤ N := by unfold x₁; nlinarith
  have hx01 : x₀ ≤ x₁ := by unfold x₀ x₁; nlinarith
  have hcf : a₀ + a₁ = N := nat_ceil_floor_sum hn hx0_pos' (by positivity)
  have ha0_ge : x₀ ≤ a₀ := Nat.le_ceil _
  have ha0_lt : (a₀ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one hx0_pos'.le
  have ha1_le : (a₁ : ℝ) ≤ x₁ := Nat.floor_le (by unfold x₁; nlinarith)
  have ha1_gt : x₁ < (a₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha01 : a₀ ≤ a₁ := by
    by_contra! h
    have : (a₁ : ℝ) + 1 ≤ a₀ := by exact_mod_cast h
    linarith [show x₀ + 1 ≤ x₁ by unfold x₀ x₁; linarith]
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hΓ_bd : ∀ y ∈ Γ, 10 ≤ y ∧ y ≤ Real.sqrt N := fun y hy =>
    ⟨by linarith [((hΓ y).mp hy).1], (((hΓ y).mp hy).2.1).trans hB⟩
  have hfc_bd (u : ℝ) (hu : x₀ ≤ u) :
      ‖f_c Γ X u‖ ≤ 1 ∧ ‖f_c' Γ X u‖ ≤ 4 / Real.sqrt N ∧ ‖f_c'' Γ X u‖ ≤ 64 / N :=
    fc_bounds hN16 hΓ_bd hm (hx0_pos.trans hu)
  have hl1 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by exact_mod_cast (by omega : 3 ≤ N)))
  have hl0 : 0 ≤ Real.log N := by linarith
  let W (u : ℝ) : ℂ := ∫ v in x₀..(N - u), f_c Γ X v
  have hW_bd (u : ℝ) (hu0 : x₀ ≤ u) (hu1 : u ≤ x₁) :
      ‖W u‖ ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
    have hnu : x₀ ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith
    have hnu1 : (N : ℝ) - u ≤ N := by linarith
    exact W_c_norm_bound Z rh ha hab hBN (by linarith) hx0_pos' hnu hnu1 hΓ
  -- Inner sum error: replace ∑ b ∈ Icc a₀ (N - a), f_c b with W a
  have hinner_err (a : ℕ) (ha_mem : a ∈ Finset.Icc a₀ a₁) :
      ‖(∑ b ∈ Finset.Icc a₀ (N - a), f_c Γ X b) - W a‖ ≤ 32 * η + 2 := by
    rw [Finset.mem_Icc] at ha_mem
    have hna : a₀ ≤ N - a := by omega
    have hna_le : ((N - a : ℕ) : ℝ) = (N : ℝ) - a := by
      have hle : a ≤ N := by omega
      exact Nat.cast_sub hle
    have hx_sub : x₀ ≤ (a₀ : ℝ) := ha0_ge
    have htrap := trapezoid_sum_bound (h := f_c Γ X) (h' := f_c' Γ X) (h'' := f_c'' Γ X)
      (K := 64 / N) a₀ (N - a) hna
      (fun t ht => by
        rw [Set.uIcc_of_le (by exact_mod_cast hna)] at ht
        exact hasDerivAt_f_c (by linarith) (by linarith [ht.1]))
      (fun t ht => by
        rw [Set.uIcc_of_le (by exact_mod_cast hna)] at ht
        exact hasDerivAt_f_c' (by linarith) (by linarith [ht.1]))
      ((f_c_continuousOn_deriv (by linarith) (by exact_mod_cast hna) (by linarith)).2)
      (fun t ht => (hfc_bd t (ha0_ge.trans ht.1)).2.2)
    have hlen : ((N - a : ℕ) : ℝ) - a₀ ≤ 2 * X * η := by
      rw [hna_le]
      have ha_ge : x₀ ≤ a := ha0_ge.trans (by exact_mod_cast ha_mem.1)
      unfold x₀ at *; linarith
    have htrap_num : (((N - a : ℕ) : ℝ) - a₀) * (64 / N) / 8 ≤ 8 * η := by
      have h1 : (((N - a : ℕ) : ℝ) - a₀) * (64 / N) / 8 ≤ (2 * X * η) * (64 / N) / 8 := by
        gcongr
      refine h1.trans_eq ?_
      rw [hn]; field_simp [hNp.ne']; ring
    have hshift : ‖∫ v in x₀..(a₀ : ℝ), f_c Γ X v‖ ≤ 1 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := (a₀ : ℝ)) (C := 1)
        (f := f_c Γ X) fun v hv => by
          rw [Set.uIoc_of_le ha0_ge] at hv
          exact (hfc_bd v hv.1.le).1
      rw [abs_of_nonneg (sub_nonneg.mpr ha0_ge), one_mul] at h1
      exact h1.trans (by linarith)
    have hend : ‖(f_c Γ X a₀ + f_c Γ X (N - a : ℕ)) / 2‖ ≤ 1 := by
      have h1 := (hfc_bd a₀ ha0_ge).1
      have h2 := (hfc_bd ((N - a : ℕ) : ℝ) (ha0_ge.trans (by exact_mod_cast hna))).1
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (f_c Γ X a₀) (f_c Γ X (N - a : ℕ))]
    have hsplitW : W a = (∫ v in x₀..(a₀ : ℝ), f_c Γ X v) +
        ∫ v in (a₀ : ℝ)..((N - a : ℕ) : ℝ), f_c Γ X v := by
      unfold W
      rw [← hna_le]
      have hcc1 : ContinuousOn (f_c Γ X) (Set.uIcc x₀ ((N - a : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le (ha0_ge.trans (by exact_mod_cast hna))]
        intro t ht
        exact (hasDerivAt_f_c (by linarith) (by linarith [ht.1])).continuousAt.continuousWithinAt
      have h1_le : (a₀ : ℝ) ≤ ((N - a : ℕ) : ℝ) := by exact_mod_cast hna
      have hsubA : Set.uIcc x₀ (a₀ : ℝ) ⊆ Set.uIcc x₀ ((N - a : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le ha0_ge, Set.uIcc_of_le (ha0_ge.trans h1_le)]
        exact Set.Icc_subset_Icc_right h1_le
      have hsubB : Set.uIcc (a₀ : ℝ) ((N - a : ℕ) : ℝ) ⊆ Set.uIcc x₀ ((N - a : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le h1_le, Set.uIcc_of_le (ha0_ge.trans h1_le)]
        exact Set.Icc_subset_Icc_left ha0_ge
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcc1.intervalIntegrable.mono_set hsubA) (hcc1.intervalIntegrable.mono_set hsubB)).symm
    have hdiff : (∑ b ∈ Finset.Icc a₀ (N - a), f_c Γ X b) - W a =
        ((∑ b ∈ Finset.Icc a₀ (N - a), f_c Γ X b) -
          (∫ v in (a₀ : ℝ)..((N - a : ℕ) : ℝ), f_c Γ X v) - (f_c Γ X a₀ + f_c Γ X (N - a : ℕ)) / 2) +
          (f_c Γ X a₀ + f_c Γ X (N - a : ℕ)) / 2 - ∫ v in x₀..(a₀ : ℝ), f_c Γ X v := by
      rw [hsplitW]; ring
    rw [hdiff]
    have htri := (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (htrap.trans htrap_num) hend)) hshift)
    linarith [show (0 : ℝ) ≤ 24 * η by positivity]
  have hsum_inner :
      ‖wTri N (wWide N X η) (fun a b => f_c Γ X a * f_c Γ X b) -
          ∑ a ∈ Finset.Icc a₀ a₁, f_c Γ X a * W a‖ ≤ 30 * (X * η) := by
    rw [wTri_Icc hn hx hη.le hη4, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ht1 : ∀ a ∈ Finset.Icc a₀ a₁,
        ‖f_c Γ X a * ∑ b ∈ Finset.Icc a₀ (N - a), f_c Γ X b - f_c Γ X a * W a‖ ≤ 32 * η + 2 := by
      intro a ha_mem
      rw [← mul_sub, norm_mul]
      have ha_mem' := Finset.mem_Icc.mp ha_mem
      have ha_lo : x₀ ≤ a := ha0_ge.trans (by exact_mod_cast ha_mem'.1)
      have h1 := (hfc_bd a ha_lo).1
      have h2 := hinner_err a ha_mem
      calc ‖f_c Γ X a‖ * ‖(∑ b ∈ Finset.Icc a₀ (N - a), f_c Γ X b) - W a‖
          ≤ 1 * (32 * η + 2) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 32 * η + 2 := by ring
    refine (Finset.sum_le_sum ht1).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((a₁ + 1 - a₀ : ℕ) : ℝ) ≤ 2 * (X * η) + 1 := by
      have ha_le : a₀ ≤ a₁ + 1 := by omega
      rw [Nat.cast_sub ha_le, Nat.cast_add, Nat.cast_one]
      have h0 : x₀ ≤ a₀ := ha0_ge
      have h1 : (a₁ : ℝ) ≤ x₁ := ha1_le
      unfold x₀ at h0; unfold x₁ at h1
      linarith
    have hη_bound : 32 * η + 2 ≤ 10 := by linarith
    have hsum_inner_pre : ((a₁ + 1 - a₀ : ℕ) : ℝ) * (32 * η + 2) ≤ 30 * (X * η) := by
      calc ((a₁ + 1 - a₀ : ℕ) : ℝ) * (32 * η + 2) ≤ (2 * (X * η) + 1) * 10 :=
            mul_le_mul hcard hη_bound (by positivity) (by positivity)
        _ = 20 * (X * η) + 10 := by ring
        _ ≤ 30 * (X * η) := by linarith [hXη]
    exact hsum_inner_pre
  let W_anti (v : ℝ) : ℂ := ∑ y ∈ Γ, (znM y : ℂ) *
    (-((Real.sqrt v : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (v / X) : ℝ) : ℂ)) /
      ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
  have hW_anti_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt W_anti (f_c Γ X v) v := by
    have heq : f_c Γ X v = ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y v := fc_eq_sum Γ X v
    rw [heq]
    exact HasDerivAt.fun_sum fun y hy => (hasDerivAt_fc_anti (by linarith) hv
      (by linarith [(hΓ_bd y hy).1])).const_mul (znM y : ℂ)
  have hW_eq (u : ℝ) (hu : u ∈ Set.Icc x₀ x₁) : W u = W_anti (N - u) - W_anti x₀ := by
    have hnu : x₀ ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => ?_) (ContinuousOn.intervalIntegrable fun v hv => ?_)
    · rw [Set.uIcc_of_le hnu] at hv
      exact hW_anti_deriv (hx0_pos'.trans_le hv.1)
    · rw [Set.uIcc_of_le hnu] at hv
      exact (hasDerivAt_f_c (by linarith : (0 : ℝ) < X) (hx0_pos'.trans_le hv.1)).continuousAt.continuousWithinAt
  let H (u : ℝ) : ℂ := f_c Γ X u * W u
  let H' (u : ℝ) : ℂ := f_c' Γ X u * W u - f_c Γ X u * f_c Γ X (N - u)
  have hW_deriv (u : ℝ) (hu : u ∈ Set.Icc x₀ x₁) : HasDerivAt W (-f_c Γ X (N - u)) u := by
    have hnu0 : 0 < (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2]
    have hsub : HasDerivAt (fun t : ℝ => (N : ℝ) - t) (-1) u := by
      simpa [id_eq] using (hasDerivAt_id u).const_sub (N : ℝ)
    have hcomp : HasDerivAt (fun t => W_anti (N - t) - W_anti x₀) (-f_c Γ X (N - u)) u := by
      have hc : HasDerivAt (W_anti ∘ fun t : ℝ => (N : ℝ) - t) (-f_c Γ X (N - u)) u :=
        ((hW_anti_deriv hnu0).scomp u hsub).congr_deriv (by simp)
      simpa [Function.comp_def] using hc.sub_const (W_anti x₀)
    have heq_on : W =ᶠ[nhds u] fun t => W_anti (N - t) - W_anti x₀ := by
      have hu_lt : u < (N : ℝ) := by unfold x₀ x₁ at *; linarith [hu.2]
      filter_upwards [isOpen_Iio.mem_nhds hu_lt] with t ht
      have hnt : 0 < (N : ℝ) - t := sub_pos.mpr ht
      have hmin : 0 < min x₀ ((N : ℝ) - t) := lt_min hx0_pos' hnt
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => ?_) (ContinuousOn.intervalIntegrable fun v hv => ?_)
      · rcases le_total x₀ ((N : ℝ) - t) with h1 | h1
        · rw [Set.uIcc_of_le h1] at hv
          exact hW_anti_deriv (hmin.trans_le ((min_le_left _ _).trans hv.1))
        · rw [Set.uIcc_of_ge h1] at hv
          exact hW_anti_deriv (hmin.trans_le ((min_le_right _ _).trans hv.1))
      · rcases le_total x₀ ((N : ℝ) - t) with h1 | h1
        · rw [Set.uIcc_of_le h1] at hv
          exact (hasDerivAt_f_c (by linarith : (0 : ℝ) < X)
            (hmin.trans_le ((min_le_left _ _).trans hv.1))).continuousAt.continuousWithinAt
        · rw [Set.uIcc_of_ge h1] at hv
          exact (hasDerivAt_f_c (by linarith : (0 : ℝ) < X)
            (hmin.trans_le ((min_le_right _ _).trans hv.1))).continuousAt.continuousWithinAt
    exact hcomp.congr_of_eventuallyEq heq_on
  have hH_deriv (u : ℝ) (hu : u ∈ Set.Icc x₀ x₁) : HasDerivAt H (H' u) u := by
    have hd := (hasDerivAt_f_c (Γ := Γ) (by linarith : (0 : ℝ) < X) (hx0_pos'.trans_le hu.1)).mul (hW_deriv u hu)
    refine hd.congr_deriv ?_
    unfold H'
    ring
  have hH'_cont : ContinuousOn H' (Set.Icc x₀ x₁) := by
    have hW_cont : ContinuousOn W (Set.Icc x₀ x₁) := fun u hu => (hW_deriv u hu).continuousAt.continuousWithinAt
    have hfc'_c : ContinuousOn (f_c' Γ X) (Set.Icc x₀ x₁) := by
      simpa [Set.uIcc_of_le hx01] using (f_c_continuousOn_deriv hx0_pos' hx01 (by linarith)).1
    have hfc_c : ContinuousOn (f_c Γ X) (Set.Icc x₀ x₁) := fun u hu =>
      (hasDerivAt_f_c (by linarith) (hx0_pos'.trans_le hu.1)).continuousAt.continuousWithinAt
    have hfc_rev : ContinuousOn (fun u => f_c Γ X (N - u)) (Set.Icc x₀ x₁) :=
      hfc_c.comp (continuousOn_const.sub continuousOn_id) fun u hu =>
        ⟨by unfold x₀ x₁ at *; linarith [hu.2], by unfold x₀ x₁ at *; linarith [hu.1]⟩
    exact (hfc'_c.mul hW_cont).sub (hfc_c.mul hfc_rev)
  have hH'_bd (u : ℝ) (hu : u ∈ Set.Icc x₀ x₁) : ‖H' u‖ ≤ 17 * (Real.log N) ^ 2 := by
    have hnu : x₀ ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2]
    have h1 := (hfc_bd u hu.1).2.1
    have h2 := hW_bd u hu.1 hu.2
    have h3 := (hfc_bd u hu.1).1
    have h4 := (hfc_bd ((N : ℝ) - u) hnu).1
    have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
    have hpr1 : ‖f_c' Γ X u * W u‖ ≤ 16 * (Real.log N) ^ 2 := by
      rw [norm_mul]
      calc ‖f_c' Γ X u‖ * ‖W u‖ ≤ (4 / Real.sqrt N) * (4 * Real.sqrt N * (Real.log N) ^ 2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 16 * (Real.log N) ^ 2 := by field_simp [hsn.ne']; norm_num
    have hpr2 : ‖f_c Γ X u * f_c Γ X (N - u)‖ ≤ (Real.log N) ^ 2 := by
      rw [norm_mul]
      calc ‖f_c Γ X u‖ * ‖f_c Γ X (N - u)‖ ≤ 1 * 1 := mul_le_mul h3 h4 (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
        _ ≤ (Real.log N) ^ 2 := by nlinarith [hl1]
    exact (norm_sub_le _ _).trans ((add_le_add hpr1 hpr2).trans_eq (by ring))
  have hsub_a : Set.uIcc (a₀ : ℝ) (a₁ : ℝ) ⊆ Set.Icc x₀ x₁ := by
    rw [Set.uIcc_of_le (by exact_mod_cast ha01)]
    exact Set.Icc_subset_Icc ha0_ge ha1_le
  have hico := ftc_Ico_bound H H' a₀ a₁ ha01 (fun u hu => hH_deriv u (hsub_a hu)) (hH'_cont.mono hsub_a)
  have hico_bd : ∫ u in (a₀ : ℝ)..(a₁ : ℝ), ‖H' u‖ ≤ 34 * (X * η) * (Real.log N) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (by exact_mod_cast ha01)
      ((hH'_cont.norm.mono hsub_a).intervalIntegrable (μ := volume))
      (intervalIntegrable_const (μ := volume) (a := (a₀ : ℝ)) (b := (a₁ : ℝ)) (c := 17 * (Real.log N) ^ 2))
      fun u hu => hH'_bd u (hsub_a (by rwa [Set.uIcc_of_le (by exact_mod_cast ha01)]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : (a₁ : ℝ) - a₀ ≤ 2 * (X * η) := by
      have h0 : x₀ ≤ a₀ := ha0_ge
      have h1' : (a₁ : ℝ) ≤ x₁ := ha1_le
      unfold x₀ at h0; unfold x₁ at h1'; linarith
    calc ∫ u in (a₀ : ℝ)..(a₁ : ℝ), ‖H' u‖ ≤ ((a₁ : ℝ) - a₀) * (17 * (Real.log N) ^ 2) := h1
      _ ≤ (2 * (X * η)) * (17 * (Real.log N) ^ 2) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 34 * (X * η) * (Real.log N) ^ 2 := by ring
  have hsum_Icc_eq : ∑ a ∈ Finset.Icc a₀ a₁, H a = (∑ a ∈ Finset.Ico a₀ a₁, H a) + H a₁ := by
    have hIcc : Finset.Icc a₀ a₁ = insert a₁ (Finset.Ico a₀ a₁) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hHa1_bd : ‖H a₁‖ ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
    have ha1_ge : x₀ ≤ a₁ := ha0_ge.trans (by exact_mod_cast ha01)
    have h1 := (hfc_bd a₁ ha1_ge).1
    have h2 := hW_bd a₁ ha1_ge ha1_le
    rw [norm_mul]
    calc ‖f_c Γ X a₁‖ * ‖W a₁‖ ≤ 1 * (4 * Real.sqrt N * (Real.log N) ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 4 * Real.sqrt N * (Real.log N) ^ 2 := by ring
  have hHc_int : IntervalIntegrable H volume x₀ x₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx01]
    exact fun u hu => (hH_deriv u hu).continuousAt.continuousWithinAt
  have hshift_L : ‖∫ u in x₀..(a₀ : ℝ), H u‖ ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := (a₀ : ℝ))
      (C := 4 * Real.sqrt N * (Real.log N) ^ 2) (f := H) fun u hu => by
        rw [Set.uIoc_of_le ha0_ge] at hu
        have hu' : u ∈ Set.Icc x₀ x₁ := ⟨hu.1.le, hu.2.trans ((by exact_mod_cast ha01 : (a₀ : ℝ) ≤ a₁).trans ha1_le)⟩
        rw [norm_mul]
        calc ‖f_c Γ X u‖ * ‖W u‖ ≤ 1 * (4 * Real.sqrt N * (Real.log N) ^ 2) :=
              mul_le_mul (hfc_bd u hu'.1).1 (hW_bd u hu'.1 hu'.2) (norm_nonneg _) zero_le_one
          _ = 4 * Real.sqrt N * (Real.log N) ^ 2 := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr ha0_ge)] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hshift_R : ‖∫ u in (a₁ : ℝ)..x₁, H u‖ ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a₁ : ℝ)) (b := x₁)
      (C := 4 * Real.sqrt N * (Real.log N) ^ 2) (f := H) fun u hu => by
        rw [Set.uIoc_of_le ha1_le] at hu
        have hu' : u ∈ Set.Icc x₀ x₁ := ⟨(ha0_ge.trans (by exact_mod_cast ha01 : (a₀ : ℝ) ≤ a₁)).trans hu.1.le, hu.2⟩
        rw [norm_mul]
        calc ‖f_c Γ X u‖ * ‖W u‖ ≤ 1 * (4 * Real.sqrt N * (Real.log N) ^ 2) :=
              mul_le_mul (hfc_bd u hu'.1).1 (hW_bd u hu'.1 hu'.2) (norm_nonneg _) zero_le_one
          _ = 4 * Real.sqrt N * (Real.log N) ^ 2 := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr ha1_le)] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hsplit_outer : (∫ u in x₀..x₁, H u) =
      (∫ u in x₀..(a₀ : ℝ), H u) + (∫ u in (a₀ : ℝ)..(a₁ : ℝ), H u) + ∫ u in (a₁ : ℝ)..x₁, H u := by
    have ha0_x1 : (a₀ : ℝ) ≤ x₁ := (by exact_mod_cast ha01 : (a₀ : ℝ) ≤ a₁).trans ha1_le
    have hx0_a1 : x₀ ≤ (a₁ : ℝ) := ha0_ge.trans (by exact_mod_cast ha01 : (a₀ : ℝ) ≤ a₁)
    have hsubL : Set.uIcc x₀ (a₀ : ℝ) ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le ha0_ge, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_right ha0_x1
    have hsubM : Set.uIcc (a₀ : ℝ) (a₁ : ℝ) ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hx01]; exact hsub_a
    have hsubR : Set.uIcc (a₁ : ℝ) x₁ ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le ha1_le, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_left hx0_a1
    have hsubLM : Set.uIcc x₀ (a₁ : ℝ) ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hx0_a1, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_right ha1_le
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hHc_int.mono_set hsubL) (hHc_int.mono_set hsubM)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hHc_int.mono_set hsubLM) (hHc_int.mono_set hsubR)
    rw [← h1] at h2
    exact h2.symm
  have hsum_outer : ‖(∑ a ∈ Finset.Icc a₀ a₁, H a) - I_tri x₀ x₁ N (f_c Γ X) (f_c Γ X)‖ ≤
      12 * Real.sqrt N * (Real.log N) ^ 2 + 34 * (X * η) * (Real.log N) ^ 2 := by
    have htri_eq : I_tri x₀ x₁ N (f_c Γ X) (f_c Γ X) = ∫ u in x₀..x₁, H u := rfl
    rw [htri_eq, hsum_Icc_eq, hsplit_outer]
    have hid : ((∑ a ∈ Finset.Ico a₀ a₁, H a) + H a₁ -
        ((∫ u in x₀..(a₀ : ℝ), H u) + (∫ u in (a₀ : ℝ)..(a₁ : ℝ), H u) + ∫ u in (a₁ : ℝ)..x₁, H u)) =
        ((∑ a ∈ Finset.Ico a₀ a₁, H a) - ∫ u in (a₀ : ℝ)..(a₁ : ℝ), H u) + H a₁ -
          ((∫ u in x₀..(a₀ : ℝ), H u) + ∫ u in (a₁ : ℝ)..x₁, H u) := by ring
    rw [hid]
    have hb1 := (norm_add_le _ (H a₁)).trans (add_le_add (hico.trans hico_bd) hHa1_bd)
    have hb2 := (norm_add_le _ _).trans (add_le_add hshift_L hshift_R)
    exact (norm_sub_le _ _).trans (by linarith [add_le_add hb1 hb2])
  have hlog_ge : 1 ≤ (Real.log N) ^ 2 := by nlinarith [hl1]
  have h1 := add_le_add hsum_inner hsum_outer
  have h2 : 30 * (X * η) ≤ 30 * (X * η) * (Real.log N) ^ 2 :=
    le_mul_of_one_le_right (by positivity) hlog_ge
  calc ‖wTri N (wWide N X η) (fun a b => f_c Γ X a * f_c Γ X b) -
          I_tri x₀ x₁ N (f_c Γ X) (f_c Γ X)‖
      ≤ ‖wTri N (wWide N X η) (fun a b => f_c Γ X a * f_c Γ X b) -
          ∑ a ∈ Finset.Icc a₀ a₁, H a‖ +
        ‖(∑ a ∈ Finset.Icc a₀ a₁, H a) - I_tri x₀ x₁ N (f_c Γ X) (f_c Γ X)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 30 * (X * η) + (12 * Real.sqrt N * (Real.log N) ^ 2 + 34 * (X * η) * (Real.log N) ^ 2) := h1
    _ ≤ 32 * Real.sqrt N * (Real.log N) ^ 2 + 70 * (X * η) * (Real.log N) ^ 2 := by
        linarith [show (0 : ℝ) ≤ Real.sqrt N * (Real.log N) ^ 2 by positivity,
          show (0 : ℝ) ≤ (X * η) * (Real.log N) ^ 2 by positivity]


end TriangleLogSavingN04cV2
