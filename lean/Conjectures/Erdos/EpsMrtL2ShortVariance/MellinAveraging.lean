import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Complex Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

def backwardMean (a : ℕ → ℂ) (K n : ℕ) : ℂ :=
  (∑ j ∈ range K, a (n - j)) / (K : ℂ)

theorem sum_Ioc_backward_shift {G : Type*} [AddCommMonoid G]
    (g : ℕ → G) {A B j : ℕ} (hj : j ≤ A) (hAB : A ≤ B) :
    (∑ n ∈ Ioc A B, g (n - j)) = ∑ n ∈ Ioc (A - j) (B - j), g n := by
  have hmap : (Ioc (A - j) (B - j)).map (addRightEmbedding j) = Ioc A B := by
    rw [map_add_right_Ioc, Nat.sub_add_cancel hj, Nat.sub_add_cancel (hj.trans hAB)]
  rw [← hmap, sum_map]
  apply sum_congr rfl
  intro n _
  simp

theorem backwardMean_eq_interval (a : ℕ → ℂ) {K n : ℕ} (hK : K ≤ n) :
    backwardMean a K n = (∑ m ∈ Ioc (n - K) n, a m) / (K : ℂ) := by
  unfold backwardMean
  congr 1
  apply sum_bij (fun j _ => n - j)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro m hm
    obtain ⟨hm₁, hm₂⟩ := mem_Ioc.mp hm
    exact ⟨n - m, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

private def mellinWeight (t x : ℝ) : ℂ :=
  (x : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * I))

private theorem mellinWeight_norm (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖mellinWeight t x‖ = 1 / x := by
  have he : (-((1 : ℂ) + (t : ℂ) * I)).re = -1 := by simp
  rw [mellinWeight, norm_cpow_eq_rpow_re_of_pos hx, he, Real.rpow_neg_one, one_div]

private theorem mellinWeight_sub_le (t : ℝ) {A x y : ℝ} (hA : 0 < A)
    (hx : A ≤ x) (hxy : x ≤ y) :
    ‖mellinWeight t y - mellinWeight t x‖ ≤ (1 + |t|) / A ^ 2 * (y - x) := by
  let s : ℂ := -((1 : ℂ) + (t : ℂ) * I)
  have hs : s.re = -1 := by simp [s]
  have hs' : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hd (z : ℝ) (hz : z ∈ Set.Icc x y) :
      HasDerivAt (mellinWeight t) (s * (z : ℂ) ^ (s - 1)) z :=
    hasDerivAt_ofReal_cpow_const (hA.trans_le (hx.trans hz.1)).ne' hs'
  have hn (z : ℝ) (hz : z ∈ Set.Icc x y) :
      ‖s * (z : ℂ) ^ (s - 1)‖ ≤ (1 + |t|) / A ^ 2 := by
    have hzA : A ≤ z := hx.trans hz.1
    have hz0 : 0 < z := hA.trans_le hzA
    have he : (s - 1).re = -2 := by simp [hs]; norm_num
    have hsv : ‖s‖ ≤ 1 + |t| := by
      change ‖-((1 : ℂ) + (t : ℂ) * I)‖ ≤ _
      rw [norm_neg]
      simpa only [norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using norm_add_le (1 : ℂ) ((t : ℂ) * I)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hz0, he, Real.rpow_neg hz0.le,
      Real.rpow_two, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hsv (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hA)
        (pow_le_pow_left₀ hA.le hzA 2))
  have hh := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hn
    (show x ∈ Set.Icc x y from ⟨le_rfl, hxy⟩)
    (show y ∈ Set.Icc x y from ⟨hxy, le_rfl⟩)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hh

private theorem window_norm_le (a : ℕ → ℂ) {A B : ℕ} {L C : ℝ}
    (hL : 0 < L) (hLA : L ≤ (A : ℝ))
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) (t : ℝ) :
    ‖∑ n ∈ Ioc A B, mellinWeight t n * a n‖ ≤ ((B - A : ℕ) : ℝ) * (C / L) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Ioc A B, C / L := by
      apply sum_le_sum
      intro n hn
      have hAn := (mem_Ioc.mp hn).1
      have hnL : L ≤ n := hLA.trans (by exact_mod_cast hAn.le)
      rw [norm_mul, mellinWeight_norm t (hL.trans_le hnL)]
      calc
        _ ≤ (1 / L) * C := mul_le_mul (one_div_le_one_div_of_le hL hnL)
          (ha n ((Nat.zero_le _).trans_lt hAn)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp

private theorem skew_mellin_bound (a : ℕ → ℂ) {A B j : ℕ}
    (hA : 0 < A) (hAB : A ≤ B) (hB : B ≤ 5 * A) (hj : 2 * j ≤ A)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) (t : ℝ) :
    ‖angularMellinPolynomial (Ioc A B) (fun n => a (n - j)) t -
      angularMellinPolynomial (Ioc A B) a t‖ ≤
        24 * C * (1 + |t|) * (j : ℝ) / A := by
  let L : ℝ := (A : ℝ) / 2
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hL : 0 < L := by unfold L; positivity
  have hjA : j ≤ A := by omega
  have hL' : L ≤ ((A - j : ℕ) : ℝ) := by
    unfold L
    rw [Nat.cast_sub hjA]
    have hh : 2 * (j : ℝ) ≤ A := by exact_mod_cast hj
    linarith
  let g := fun n : ℕ => mellinWeight t n * a n
  let G := fun n : ℕ => (mellinWeight t (n + j : ℕ) - mellinWeight t n) * a n
  have he :
      angularMellinPolynomial (Ioc A B) (fun n => a (n - j)) t -
        angularMellinPolynomial (Ioc A B) a t =
        (∑ n ∈ Ioc (A - j) (B - j), G n) +
          ((∑ n ∈ Ioc (A - j) A, g n) - ∑ n ∈ Ioc (B - j) B, g n) := by
    have hmem (n : ℕ) (hn : n ∈ Ioc A B) : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
    rw [angularMellinPolynomial_cpow _ _ hmem, angularMellinPolynomial_cpow _ _ hmem]
    change (∑ n ∈ Ioc A B, mellinWeight t n * a (n - j)) - (∑ n ∈ Ioc A B, g n) = _
    have hrew : (∑ n ∈ Ioc A B, mellinWeight t n * a (n - j)) =
        ∑ n ∈ Ioc (A - j) (B - j), mellinWeight t (n + j : ℕ) * a n := by
      rw [← sum_Ioc_backward_shift (fun n : ℕ => mellinWeight t (n + j : ℕ) * a n) hjA hAB]
      apply sum_congr rfl
      intro n hn
      rw [Nat.sub_add_cancel (hjA.trans (mem_Ioc.mp hn).1.le)]
    rw [hrew]
    unfold G
    simp only [sub_mul, sum_sub_distrib]
    have h₁ := sum_Ioc_consecutive g (Nat.sub_le_sub_right hAB j) (Nat.sub_le B j)
    have h₂ := sum_Ioc_consecutive g (Nat.sub_le A j) hAB
    linear_combination h₁ - h₂
  have hG : ‖∑ n ∈ Ioc (A - j) (B - j), G n‖ ≤
      20 * C * (1 + |t|) * (j : ℝ) / A := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ Ioc (A - j) (B - j), ((1 + |t|) / L ^ 2 * (j : ℝ)) * C := by
        apply sum_le_sum
        intro n hn
        have hnL : L ≤ n := hL'.trans (by exact_mod_cast (mem_Ioc.mp hn).1.le)
        have hn0 : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
        have hnj : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n j
        have hd := mellinWeight_sub_le t hL hnL hnj
        push_cast at hd
        rw [add_sub_cancel_left] at hd
        unfold G
        rw [norm_mul]
        exact mul_le_mul (by simpa only [Nat.cast_add] using hd) (ha n hn0) (norm_nonneg _) (by positivity)
      _ ≤ (5 * (A : ℝ)) * (((1 + |t|) / L ^ 2 * (j : ℝ)) * C) := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Nat.card_Ioc]
        exact_mod_cast (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hB)
      _ = _ := by unfold L; field_simp; ring
  have h₁ := window_norm_le a hL hL' ha t (B := A)
  have h₂ := window_norm_le a hL (hL'.trans (by
    exact_mod_cast Nat.sub_le_sub_right hAB j)) ha t (B := B)
  have heA : A - (A - j) = j := by omega
  have heB : B - (B - j) = j := by omega
  rw [heA] at h₁
  rw [heB] at h₂
  rw [he]
  calc
    _ ≤ 20 * C * (1 + |t|) * (j : ℝ) / A + (j : ℝ) * (C / L) + j * (C / L) := by
      exact (norm_add_le _ _).trans
        (add_le_add hG ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) |>.trans_eq (by ring))
    _ ≤ _ := by
      have hh : (j : ℝ) * (C / L) ≤ 2 * C * (1 + |t|) * (j : ℝ) / A := by
        unfold L
        calc
          _ = 2 * C * (j : ℝ) / A := by ring
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hAr.le
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])) (Nat.cast_nonneg _)
      calc
        _ ≤ 20 * C * (1 + |t|) * (j : ℝ) / A +
            2 * C * (1 + |t|) * (j : ℝ) / A + 2 * C * (1 + |t|) * (j : ℝ) / A := by
          exact add_le_add (add_le_add le_rfl hh) hh
        _ = _ := by ring

private theorem mellin_backwardMean_difference (a : ℕ → ℂ) {A B K : ℕ}
    (hA : 0 < A) (hAB : A ≤ B) (hB : B ≤ 5 * A) (hK : 0 < K) (hKA : 2 * K ≤ A)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) (t : ℝ) :
    ‖angularMellinPolynomial (Ioc A B) a t -
      angularMellinPolynomial (Ioc A B) (backwardMean a K) t‖ ≤
        24 * C * (1 + |t|) * (K : ℝ) / A := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  let M := fun a : ℕ → ℂ => angularMellinPolynomial (Ioc A B) a t
  have he : M (backwardMean a K) =
      (∑ j ∈ range K, M (fun n => a (n - j))) / (K : ℂ) := by
    unfold M angularMellinPolynomial backwardMean
    simp only [sum_div, sum_mul]
    rw [sum_comm (s := Ioc A B)]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro n _
    ring
  change ‖M a - M (backwardMean a K)‖ ≤ _
  rw [norm_sub_rev, he]
  have hd : (∑ j ∈ range K, M (fun n => a (n - j))) / (K : ℂ) - M a =
      (∑ j ∈ range K, (M (fun n => a (n - j)) - M a)) / (K : ℂ) := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [hd, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hKr).mpr
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range K, 24 * C * (1 + |t|) * (K : ℝ) / A := by
      apply sum_le_sum
      intro j hj
      have hjK := (mem_range.mp hj).le
      exact (skew_mellin_bound a hA hAB hB (by omega) hC ha t).trans (by gcongr)
    _ = _ := by simp [mul_comm]

theorem mellin_low_energy_of_backwardMean (a : ℕ → ℂ) {A B K : ℕ}
    (hA : 0 < A) (hAB : A ≤ B) (hB : B ≤ 5 * A) (hK : 0 < K) (hKA : 2 * K ≤ A)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖angularMellinPolynomial (Ioc A B) a t‖ ^ 2) ≤
      4 * T * (24 * C * (1 + T) * (K : ℝ) / A) ^ 2 +
      16 * Real.exp 1 * (T + (B : ℝ)) * C / (A : ℝ) ^ 2 *
        ∑ n ∈ Ioc A B, ‖backwardMean a K n‖ := by
  let W := backwardMean a K
  let F := angularMellinPolynomial (Ioc A B) a
  let G := angularMellinPolynomial (Ioc A B) W
  have hcF : Continuous F := angularMellinPolynomial_continuous _ _
  have hcG : Continuous G := angularMellinPolynomial_continuous _ _
  have hWA (n : ℕ) (hn : n ∈ Ioc A B) : ‖W n‖ ≤ C := by
    have hKn : K ≤ n := by have := (mem_Ioc.mp hn).1; omega
    unfold W backwardMean
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hK)).mpr
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range K, C := sum_le_sum (fun j hj =>
        ha _ (Nat.sub_pos_of_lt ((mem_range.mp hj).trans_le hKn)))
      _ = _ := by simp [mul_comm]
  have hE : (∫ t in -T..T, ‖G t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (B : ℝ)) * (C / (A : ℝ) ^ 2 *
        ∑ n ∈ Ioc A B, ‖W n‖) := by
    have hS : Ioc A B ⊆ Ioc 0 B := Ioc_subset_Ioc_left (Nat.zero_le _)
    have hh := mrt_dirichlet_mean_square_subset (Ioc A B) hS (fun n => W n / (n : ℂ)) hT
    change (∫ t in -T..T, ‖G t‖ ^ 2) ≤ _ at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hnA : (A : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
    have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
    rw [norm_div, Complex.norm_natCast, div_pow, div_mul_eq_mul_div]
    apply (div_le_div_of_nonneg_right _ (sq_nonneg (n : ℝ))).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hAr)
        (pow_le_pow_left₀ hAr.le hnA 2))
    simpa only [sq] using mul_le_mul_of_nonneg_right (hWA n hn) (norm_nonneg (W n))
  have herr : (∫ t in -T..T, ‖F t - G t‖ ^ 2) ≤
      2 * T * (24 * C * (1 + T) * (K : ℝ) / A) ^ 2 := by
    let D := (24 * C * (1 + T) * (K : ℝ) / A) ^ 2
    have hh : (∫ t in -T..T, ‖F t - G t‖ ^ 2) ≤ ∫ _t in -T..T, D := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (((hcF.sub hcG).norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (mellin_backwardMean_difference a hA hAB hB hK hKA hC ha t).trans
        (by gcongr; exact abs_le.mpr ht)
    apply hh.trans_eq
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hs := mrt_restricted_energy_split F G hcF hcG hT.le
    (Set.Subset.refl (Set.Ioc (-T) T))
  simp_rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hs
  exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
    (mul_le_mul_of_nonneg_left hE (by norm_num))).trans_eq (by ring))

end

end MrtShortVariance
