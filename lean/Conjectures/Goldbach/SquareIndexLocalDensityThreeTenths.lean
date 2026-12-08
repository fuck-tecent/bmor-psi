import Mathlib
import Main
import Conjectures.Goldbach.GmSmoothedExplicitFormula

section Reused0
open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain


def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring



lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_periodic (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma integral_e_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, e ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [e_zero]
  · rw [if_neg hk]
    have hne : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (e ((k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul c
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      unfold e; dsimp only [c]; field_simp [hne]; congr 1; push_cast; ring
    have hcont : Continuous (fun t : ℝ => e ((k : ℝ) * t)) :=
      continuous_e.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      rw [mul_one]; simpa [c, e] using e_int k
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, sub_self]

lemma norm_one_sub_e (θ : ℝ) : ‖1 - e θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : 1 - e θ = e (θ / 2) * (e (-(θ / 2)) - e (θ / 2)) := by
    rw [mul_sub, ← e_add, ← e_add, add_neg_cancel, e_zero, add_halves]
  have h2 : e (-(θ / 2)) - e (θ / 2) = -2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
    unfold e
    have ha : (((2 * Real.pi * -(θ / 2) : ℝ) : ℂ) * Complex.I) = (((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hb : (((2 * Real.pi * (θ / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin, Complex.ofReal_cos]
    ring
  rw [h1, h2, norm_mul, norm_e, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]


def tentW (t : ℝ) : ℝ := max 0 (1 - (10 / 3 : ℝ) * |t - 1 / 2|)

lemma tentW_nonneg (t : ℝ) : 0 ≤ tentW t := le_max_left _ _

lemma tentW_le_one (t : ℝ) : tentW t ≤ 1 := by
  unfold tentW; apply max_le zero_le_one
  have : 0 ≤ (10 / 3 : ℝ) * |t - 1 / 2| := by positivity
  linarith

lemma tentW_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 5) : tentW t = 0 := by
  unfold tentW; apply max_eq_left
  have : (3 / 10 : ℝ) ≤ |t - 1 / 2| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  linarith

lemma tentW_eq_zero_of_ge {t : ℝ} (ht : 4 / 5 ≤ t) : tentW t = 0 := by
  unfold tentW; apply max_eq_left
  have : (3 / 10 : ℝ) ≤ |t - 1 / 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

lemma tentW_lipschitz (t₁ t₂ : ℝ) : |tentW t₁ - tentW t₂| ≤ (10 / 3 : ℝ) * |t₁ - t₂| := by
  unfold tentW
  have hmax_sub : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
    intro x y
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine (hmax_sub _ _).trans ?_
  have h2 : (1 - (10 / 3 : ℝ) * |t₁ - 1 / 2|) - (1 - (10 / 3 : ℝ) * |t₂ - 1 / 2|) =
      (10 / 3 : ℝ) * (|t₂ - 1 / 2| - |t₁ - 1 / 2|) := by ring
  rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 3)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h3 := abs_abs_sub_abs_le_abs_sub (t₂ - 1 / 2) (t₁ - 1 / 2)
  simpa [abs_sub_comm] using h3


def tentWDeriv (u : ℝ) : ℝ :=
  if 1 / 5 < u ∧ u < 1 / 2 then 10 / 3
  else if 1 / 2 < u ∧ u < 4 / 5 then -(10 / 3)
  else 0

lemma tentW_sub_eq_integral (a b : ℝ) :
    tentW b - tentW a = ∫ u in a..b, tentWDeriv u := by
  have hint_all : ∀ x y : ℝ, IntervalIntegrable tentWDeriv volume x y := by
    intro x y
    have hmeas : Measurable tentWDeriv := by
      unfold tentWDeriv
      have hs1 : MeasurableSet {u : ℝ | 1 / 5 < u ∧ u < 1 / 2} := measurableSet_Ioo
      have hs2 : MeasurableSet {u : ℝ | 1 / 2 < u ∧ u < 4 / 5} := measurableSet_Ioo
      exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)
    refine (intervalIntegrable_const (c := (10 / 3 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖tentWDeriv u‖ ≤ 10 / 3
    unfold tentWDeriv; split_ifs <;> norm_num
  have hF : ∀ t : ℝ, tentW t = ∫ u in (0 : ℝ)..t, tentWDeriv u := by
    intro t
    have h0_15 : ∀ x : ℝ, x ≤ 1 / 5 → ∫ u in (0 : ℝ)..x, tentWDeriv u = 0 := by
      intro x hx
      have hcongr : ∀ u ∈ Set.uIoc 0 x, tentWDeriv u = 0 := by
        intro u hu
        have hu' : u ≤ 1 / 5 := by
          rcases le_or_gt 0 x with h | h
          · rw [Set.uIoc_of_le h] at hu; linarith [hu.2]
          · rw [Set.uIoc_of_ge h.le] at hu; linarith [hu.2]
        unfold tentWDeriv
        split_ifs with h1 h2
        · linarith [h1.1]
        · linarith [h2.1]
        · rfl
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
        intervalIntegral.integral_zero]
    have h15_12 : ∀ x : ℝ, 1 / 5 ≤ x → x ≤ 1 / 2 →
        ∫ u in (1 / 5 : ℝ)..x, tentWDeriv u = (10 / 3 : ℝ) * (x - 1 / 5) := by
      intro x hx1 hx2
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 5 : ℝ) x → tentWDeriv u = 10 / 3 := by
        have hne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with u hux hu
        rw [Set.uIoc_of_le hx1] at hu
        have hlt : u < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_ne hu.2 hux) hx2
        unfold tentWDeriv; rw [if_pos ⟨hu.1, hlt⟩]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
    have h12_45 : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 4 / 5 →
        ∫ u in (1 / 2 : ℝ)..x, tentWDeriv u = -(10 / 3 : ℝ) * (x - 1 / 2) := by
      intro x hx1 hx2
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) x → tentWDeriv u = -(10 / 3) := by
        have hne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with u hux hu
        rw [Set.uIoc_of_le hx1] at hu
        have hlt : u < 4 / 5 := lt_of_lt_of_le (lt_of_le_of_ne hu.2 hux) hx2
        have hnot1 : ¬ (1 / 5 < u ∧ u < 1 / 2) := fun h => by linarith [hu.1, h.2]
        unfold tentWDeriv; rw [if_neg hnot1, if_pos ⟨hu.1, hlt⟩]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
    have h45_hi : ∀ x : ℝ, 4 / 5 ≤ x → ∫ u in (4 / 5 : ℝ)..x, tentWDeriv u = 0 := by
      intro x hx
      have hcongr : ∀ u ∈ Set.uIoc (4 / 5 : ℝ) x, tentWDeriv u = 0 := by
        intro u hu
        rw [Set.uIoc_of_le hx] at hu
        unfold tentWDeriv
        split_ifs with h1 h2
        · linarith [hu.1, h1.2]
        · linarith [hu.1, h2.2]
        · rfl
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
        intervalIntegral.integral_zero]
    rcases le_or_gt t (1 / 5) with ht1 | ht1
    · rw [tentW_eq_zero_of_le ht1, h0_15 t ht1]
    · rcases le_or_gt t (1 / 2) with ht2 | ht2
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) t),
          h0_15 (1 / 5) le_rfl, zero_add, h15_12 t ht1.le ht2]
        unfold tentW; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      · rcases le_or_gt t (4 / 5) with ht3 | ht3
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 2)) (hint_all (1 / 2) t),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) (1 / 2)),
            h0_15 (1 / 5) le_rfl, zero_add, h15_12 (1 / 2) (by norm_num) le_rfl, h12_45 t ht2.le ht3]
          unfold tentW; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (4 / 5)) (hint_all (4 / 5) t),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 2)) (hint_all (1 / 2) (4 / 5)),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) (1 / 2)),
            h0_15 (1 / 5) le_rfl, zero_add, h15_12 (1 / 2) (by norm_num) le_rfl,
            h12_45 (4 / 5) (by norm_num) le_rfl, h45_hi t ht3.le, tentW_eq_zero_of_ge ht3.le]
          ring
  rw [hF b, hF a]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 a) (hint_all a b)
  linarith


lemma tentW_conv_lower {X n : ℕ} (hX : 2000 ≤ X)
    (hlo : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ)) :
    (1 / 10000 : ℝ) * (X : ℝ) ≤
      ∑ n₁ ∈ Finset.Icc 1 X,
        if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let lo : ℕ := n / 2 - X / 200
  let hi : ℕ := n / 2 + X / 200
  have hX200 : 10 ≤ X / 200 := by omega
  have hn_lo : 998 ≤ n := by
    have : (998 : ℝ) ≤ (n : ℝ) := by
      have : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    exact_mod_cast this
  have hlo_ge : 1 ≤ lo := by
    have : X / 5 ≤ n / 2 := by
      have h1 : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ) := hlo
      have h2 : 2 * X ≤ 5 * n := by
        have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
        exact_mod_cast this
      omega
    dsimp [lo]; omega
  have hhi_leX : hi ≤ X := by
    have h1 : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ) := hhi
    have h2 : 1000 * n ≤ 1001 * X := by
      have : (1000 * n : ℝ) ≤ (1001 * X : ℝ) := by linarith
      exact_mod_cast this
    dsimp [hi]; omega
  have hhi_len : hi ≤ n := by
    have h1 : 2 * X ≤ 5 * n := by
      have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
      exact_mod_cast this
    dsimp [hi]; omega
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 X := by
    intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm : ∀ m ∈ Finset.Icc lo hi,
      (1 / 64 : ℝ) ≤
        if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    rw [if_pos (by omega : m ≤ n)]
    have hhalf_lo : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hhalf_hi : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := by omega
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hX200_le : ((X / 200 : ℕ) : ℝ) ≤ (X : ℝ) / 200 := by
      have : 200 * (X / 200) ≤ X := by omega
      have : 200 * ((X / 200 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
    have hm_lo : (24 / 100 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
      have h1 : ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have : n / 2 - X / 200 ≤ m := hm1
        have hle : X / 200 ≤ n / 2 := by
          have : 2 * X ≤ 5 * n := by
            have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hcast : ((n / 2 - X / 200 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) := Nat.cast_sub hle
        rw [← hcast]; exact_mod_cast this
      have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hm_hi : (m : ℝ) ≤ (52 / 100 : ℝ) * (X : ℝ) := by
      have h1 : (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((X / 200 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have hm2_lo : (24 / 100 : ℝ) * (X : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      have h1 : (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((X / 200 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have hm2_hi : ((n - m : ℕ) : ℝ) ≤ (52 / 100 : ℝ) * (X : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      have h1 : ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hle : X / 200 ≤ n / 2 := by
          have : 2 * X ≤ 5 * n := by
            have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hcast : ((n / 2 - X / 200 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) := Nat.cast_sub hle
        rw [← hcast]; exact_mod_cast hm1
      have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hw1 : (1 / 8 : ℝ) ≤ tentW ((m : ℝ) / (X : ℝ)) := by
      unfold tentW; refine le_trans ?_ (le_max_right _ _)
      have h1 := (le_div_iff₀ hXpos).mpr hm_lo
      have h2 := (div_le_iff₀ hXpos).mpr hm_hi
      have habs : |(m : ℝ) / (X : ℝ) - 1 / 2| ≤ 26 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hw2 : (1 / 8 : ℝ) ≤ tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) := by
      unfold tentW; refine le_trans ?_ (le_max_right _ _)
      have h1 := (le_div_iff₀ hXpos).mpr hm2_lo
      have h2 := (div_le_iff₀ hXpos).mpr hm2_hi
      have habs : |((n - m : ℕ) : ℝ) / (X : ℝ) - 1 / 2| ≤ 26 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    nlinarith
  have hcard : (1 / 125 : ℝ) * (X : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    rw [Nat.card_Icc]
    have hX200_ge : (X : ℝ) / 200 - 1 ≤ ((X / 200 : ℕ) : ℝ) := by
      have : X < 200 * (X / 200 + 1) := by omega
      have : (X : ℝ) < 200 * (((X / 200 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hdiff : 2 * (X / 200) + 1 ≤ hi + 1 - lo := by
      have hle : X / 200 ≤ n / 2 := by
        have : 2 * X ≤ 5 * n := by
          have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
          exact_mod_cast this
        omega
      dsimp [lo, hi]; omega
    have hcast : (2 * ((X / 200 : ℕ) : ℝ) + 1) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hdiff
    have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  calc (1 / 10000 : ℝ) * (X : ℝ)
      ≤ ((1 / 125 : ℝ) * (X : ℝ)) * (1 / 64 : ℝ) := by linarith
    _ ≤ ((Finset.Icc lo hi).card : ℝ) * (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = ∑ _m ∈ Finset.Icc lo hi, (1 / 64 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc lo hi,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 X,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
        split_ifs
        · exact mul_nonneg (tentW_nonneg _) (tentW_nonneg _)
        · exact le_rfl


def vSum (X : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)

lemma continuous_vSum (X : ℕ) : Continuous (vSum X) := by
  unfold vSum e; fun_prop

lemma norm_vSum_le_X (X : ℕ) (θ : ℝ) : ‖vSum X θ‖ ≤ (X : ℝ) := by
  unfold vSum
  calc ‖∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)‖
      ≤ ∑ n ∈ Finset.Icc 1 X, ‖(tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
        exact tentW_le_one _
    _ = (X : ℝ) := by simp

private lemma tentW_second_diff_sum_le {X : ℕ} (hX : 100 ≤ X) :
    let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ))
    let d (n : ℕ) : ℝ := if n = 0 then 0 else w n - w (n - 1)
    ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)| ≤ 40 / (X : ℝ) := by
  intro w d
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hd_val : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) / (X : ℝ) ≤ 1 / 5 → d n = 0) ∧
       (1 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) ∧ (n : ℝ) / (X : ℝ) ≤ 1 / 2 → d n = 10 / (3 * (X : ℝ))) ∧
       (1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) ∧ (n : ℝ) / (X : ℝ) ≤ 4 / 5 → d n = -(10 / (3 * (X : ℝ)))) ∧
       (4 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) → d n = 0) ∧
       |d n| ≤ 10 / (3 * (X : ℝ))) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
    have hstep_le : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ (n : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right (by rw [hcast]; linarith) hXpos.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hle
      dsimp [d, w]; rw [if_neg hn0, tentW_eq_zero_of_le hle, tentW_eq_zero_of_le (hstep_le.trans hle), sub_self]
    · rintro ⟨h1, h2⟩
      dsimp [d, w]; rw [if_neg hn0]
      unfold tentW
      have ha1 : (n : ℝ) / (X : ℝ) - 1 / 2 ≤ 0 := by linarith
      have ha2 : ((n - 1 : ℕ) : ℝ) / (X : ℝ) - 1 / 2 ≤ 0 := by linarith
      rw [abs_of_nonpos ha1, abs_of_nonpos ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hcast]; field_simp [hXpos.ne']; ring
    · rintro ⟨h1, h2⟩
      dsimp [d, w]; rw [if_neg hn0]
      unfold tentW
      have ha1 : 0 ≤ (n : ℝ) / (X : ℝ) - 1 / 2 := by linarith
      have ha2 : 0 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) - 1 / 2 := by linarith
      rw [abs_of_nonneg ha1, abs_of_nonneg ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hcast]; field_simp [hXpos.ne']; ring
    · intro hge
      dsimp [d, w]; rw [if_neg hn0, tentW_eq_zero_of_ge hge, tentW_eq_zero_of_ge (hge.trans hstep_le), sub_self]
    · dsimp [d, w]; rw [if_neg hn0]
      have hlip := tentW_lipschitz ((n : ℝ) / (X : ℝ)) (((n - 1 : ℕ) : ℝ) / (X : ℝ))
      rw [hcast, ← sub_div, show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_of_pos (div_pos one_pos hXpos)] at hlip
      rw [hcast]
      exact hlip.trans_eq (by ring)
  set k1 : ℕ := ⌊(X : ℝ) / 5⌋₊
  set k2 : ℕ := ⌊(X : ℝ) / 2⌋₊
  set k3 : ℕ := ⌊4 * (X : ℝ) / 5⌋₊
  let bad : Finset ℕ := {k1 + 1, k1 + 2, k2 + 1, k2 + 2, k3 + 1, k3 + 2}
  have hzero_off : ∀ n ∈ Finset.Icc 2 (X + 2), n ∉ bad → d n - d (n - 1) = 0 := by
    intro n hn hnbad
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1 : n ≠ k1 + 1 ∧ n ≠ k1 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have h2 : n ≠ k2 + 1 ∧ n ≠ k2 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have h3 : n ≠ k3 + 1 ∧ n ≠ k3 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have hfl : ∀ (y : ℝ) (k : ℕ), 0 ≤ y → k = ⌊y⌋₊ → (n ≤ k → (n : ℝ) ≤ y) ∧ (k + 3 ≤ n → y ≤ ((n - 2 : ℕ) : ℝ)) := by
      intro y k hy hk
      subst hk
      refine ⟨fun hle => (Nat.cast_le.mpr hle).trans (Nat.floor_le hy), fun hge => ?_⟩
      have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hcast : (⌊y⌋₊ : ℝ) + 1 ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show ⌊y⌋₊ + 1 ≤ n - 2 by omega)
      linarith only [hlt, hcast]
    have hc1 := hfl ((X : ℝ) / 5) k1 (by positivity) rfl
    have hc2 := hfl ((X : ℝ) / 2) k2 (by positivity) rfl
    have hc3 := hfl (4 * (X : ℝ) / 5) k3 (by positivity) rfl
    have hdn := hd_val n (by omega)
    have hdn1 := hd_val (n - 1) (by omega)
    have hn_sub : n - 1 - 1 = n - 2 := by omega
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnm2 : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n - 2 ≤ n - 1 by omega)
    have hstep3 : ∀ a b : ℕ, ¬ b ≤ a → b ≠ a + 1 → b ≠ a + 2 → a + 3 ≤ b := by intros; omega
    by_cases ha : n ≤ k1
    · have hle : (n : ℝ) / (X : ℝ) ≤ 1 / 5 := (div_le_iff₀ hXpos).mpr (by linarith only [hc1.1 ha])
      have hle1 : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 / 5 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle
      rw [hdn.1 hle, hdn1.1 hle1, sub_self]
    · have ha' : k1 + 3 ≤ n := hstep3 k1 n ha h1.1 h1.2
      have hge1 : 1 / 5 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc1.2 ha'])
      have hge1' : 1 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge1.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
      by_cases hb : n ≤ k2
      · have hle2 : (n : ℝ) / (X : ℝ) ≤ 1 / 2 := (div_le_iff₀ hXpos).mpr (by linarith only [hc2.1 hb])
        have hle2' : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 / 2 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle2
        rw [hdn.2.1 ⟨hge1', hle2⟩, hdn1.2.1 ⟨by rw [hn_sub]; exact hge1, hle2'⟩, sub_self]
      · have hb' : k2 + 3 ≤ n := hstep3 k2 n hb h2.1 h2.2
        have hge2 : 1 / 2 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc2.2 hb'])
        have hge2' : 1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge2.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
        by_cases hc : n ≤ k3
        · have hle3 : (n : ℝ) / (X : ℝ) ≤ 4 / 5 := (div_le_iff₀ hXpos).mpr (by linarith only [hc3.1 hc])
          have hle3' : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 4 / 5 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle3
          rw [hdn.2.2.1 ⟨hge2', hle3⟩, hdn1.2.2.1 ⟨by rw [hn_sub]; exact hge2, hle3'⟩, sub_self]
        · have hc' : k3 + 3 ≤ n := hstep3 k3 n hc h3.1 h3.2
          have hge3 : 4 / 5 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc3.2 hc'])
          have hge3' : 4 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge3.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
          rw [hdn.2.2.2.1 hge3', hdn1.2.2.2.1 (by rw [hn_sub]; exact hge3), sub_self]
  have hbad_card : (bad.card : ℝ) ≤ 6 := by
    have : bad.card ≤ 6 := by
      dsimp [bad]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))))
    exact_mod_cast this
  calc ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)|
      = ∑ n ∈ (Finset.Icc 2 (X + 2)).filter (· ∈ bad), |d n - d (n - 1)| := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnf => ?_
          have hnb : n ∉ bad := fun hb => hnf (Finset.mem_filter.mpr ⟨hn, hb⟩)
          rw [hzero_off n hn hnb, abs_zero]
    _ ≤ ∑ _n ∈ (Finset.Icc 2 (X + 2)).filter (· ∈ bad), (20 / (3 * (X : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have h1 := (hd_val n (by omega)).2.2.2.2
          have h2 := (hd_val (n - 1) (by omega)).2.2.2.2
          exact (abs_sub (d n) (d (n - 1))).trans ((add_le_add h1 h2).trans_eq (by ring))
    _ = (((Finset.Icc 2 (X + 2)).filter (· ∈ bad)).card : ℝ) * (20 / (3 * (X : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (bad.card : ℝ) * (20 / (3 * (X : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ 6 * (20 / (3 * (X : ℝ))) := mul_le_mul_of_nonneg_right hbad_card (by positivity)
    _ = 40 / (X : ℝ) := by ring


lemma norm_vSum_le_inv_sin_sq {X : ℕ} (hX : 100 ≤ X) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ‖vSum X θ‖ ≤ 10 / ((X : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ))
  have hw0 : w 0 = 0 := by
    dsimp [w]; rw [Nat.cast_zero, zero_div]; exact tentW_eq_zero_of_le (by norm_num)
  have hw1 : w 1 = 0 := by
    dsimp [w]; refine tentW_eq_zero_of_le ?_
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    rw [Nat.cast_one, div_le_iff₀ hXpos]; linarith
  have hwX : w X = 0 := by
    dsimp [w]; rw [div_self hXpos.ne']; exact tentW_eq_zero_of_ge (by norm_num)
  have hwX1 : w (X + 1) = 0 := by
    dsimp [w]; exact tentW_eq_zero_of_ge (by rw [le_div_iff₀ hXpos]; push_cast; linarith)
  have hdiff1 : (1 - e θ) * vSum X θ =
      ∑ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    unfold vSum
    have hshift :
        e θ * ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun n _ => ?_)
      · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, e_add]; ring
    have h1 : ∑ n ∈ Finset.Icc 1 (X + 1), (w n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.sum_Icc_succ_top (by omega), hwX1, Complex.ofReal_zero, zero_mul, add_zero]
    have h2 : ∑ n ∈ Finset.Icc 1 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      have hsplit : Finset.Icc 1 (X + 1) = insert 1 (Finset.Icc 2 (X + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hw0, Complex.ofReal_zero, zero_mul, zero_add]
    calc (1 - e θ) * ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)
        = (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)) -
          e θ * (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)) := by ring
      _ = (∑ n ∈ Finset.Icc 1 (X + 1), (w n : ℂ) * e ((n : ℝ) * θ)) -
          (∑ n ∈ Finset.Icc 1 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ)) := by rw [h1, hshift, h2]
      _ = ∑ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  let d (n : ℕ) : ℝ := if n = 0 then 0 else w n - w (n - 1)
  have hd1 : d 1 = 0 := by dsimp [d]; simp [hw1, hw0]
  have hdX2 : d (X + 2) = 0 := by
    have hwX2 : w (X + 2) = 0 := by
      dsimp [w]; exact tentW_eq_zero_of_ge (by rw [le_div_iff₀ hXpos]; push_cast; linarith)
    dsimp [d]; simp [hwX1, hwX2]
  have hdiff2 : (1 - e θ) ^ 2 * vSum X θ =
      ∑ n ∈ Finset.Icc 2 (X + 2), ((d n - d (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    have hd_eq : ∀ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) = (d n : ℂ) := by
      intro n hn; have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      dsimp [d]; rw [if_neg hn0]
    have hstep : (1 - e θ) * vSum X θ = ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
      rw [hdiff1]; exact Finset.sum_congr rfl fun n hn => by rw [hd_eq n hn]
    have hshift :
        e θ * ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 2), (d (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun n _ => ?_)
      · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, e_add]; ring
    have h1 : ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ) := by
      have hs1 : Finset.Icc 1 (X + 1) = insert 1 (Finset.Icc 2 (X + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hL : ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Icc 2 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
        rw [hs1, Finset.sum_insert (by simp), hd1, Complex.ofReal_zero, zero_mul, zero_add]
      have hR : ∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Icc 2 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
        rw [Finset.sum_Icc_succ_top (by omega), hdX2, Complex.ofReal_zero, zero_mul, add_zero]
      rw [hL, hR]
    calc (1 - e θ) ^ 2 * vSum X θ
        = (1 - e θ) * ((1 - e θ) * vSum X θ) := by ring
      _ = (∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ)) -
          e θ * (∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ)) := by rw [hstep]; ring
      _ = (∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ)) -
          (∑ n ∈ Finset.Icc 2 (X + 2), (d (n - 1) : ℂ) * e ((n : ℝ) * θ)) := by rw [hshift, h1]
      _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  have hsum_bd : ‖(1 - e θ) ^ 2 * vSum X θ‖ ≤ 40 / (X : ℝ) := by
    rw [hdiff2]
    calc ‖∑ n ∈ Finset.Icc 2 (X + 2), ((d n - d (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ)‖
        ≤ ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 40 / (X : ℝ) := tentW_second_diff_sum_le hX
  rw [norm_mul, norm_pow, norm_one_sub_e, mul_pow] at hsum_bd
  have hsin_pos : 0 < |Real.sin (Real.pi * θ)| ^ 2 := sq_pos_of_pos (abs_pos.mpr hsin)
  rw [le_div_iff₀ (by positivity)]
  have hmul := (le_div_iff₀ hXpos).mp hsum_bd
  nlinarith only [hmul]

private lemma intervalIntegrable_sum_finset_tk {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset_tk {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset_tk s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]


lemma integral_vSum_sq_le (X : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hceq :
      (((∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ θ : ℝ, ((‖vSum X θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold vSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← e_neg]
      have hex : e ((n₁ : ℝ) * θ) * e (-((n₂ : ℝ) * θ)) =
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
        rw [← e_add]; congr 1; push_cast; ring
      calc (tentW ((n₁ : ℝ) / (X : ℝ)) : ℂ) * e ((n₁ : ℝ) * θ) *
            ((tentW ((n₂ : ℝ) / (X : ℝ)) : ℂ) * e (-((n₂ : ℝ) * θ)))
          = ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              (e ((n₁ : ℝ) * θ) * e (-((n₂ : ℝ) * θ))) := by rw [Complex.ofReal_mul]; ring
        _ = _ := by rw [hex]
    simp_rw [hpt]
    have hint1 : ∀ n₁ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₁ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
        ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset_tk _ _ 0 1 hint1]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hint2 : ∀ n₂ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₂ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ =>
        ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset_tk _ _ 0 1 hint2]
    simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
    rw [Finset.sum_eq_single n₁]
    · simp [sq]
    · intro n₂ _ hne; rw [if_neg (by omega), mul_zero]
    · intro hnot; exact absurd hn₁ hnot
  have hreal := congrArg Complex.re hceq
  simp only [Complex.ofReal_re, Complex.re_sum] at hreal
  rw [hreal]
  calc ∑ n ∈ Finset.Icc 1 X, tentW ((n : ℝ) / (X : ℝ)) ^ 2
      ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := tentW_le_one ((n : ℝ) / (X : ℝ))
        have := tentW_nonneg ((n : ℝ) / (X : ℝ))
        nlinarith
    _ = (X : ℝ) := by simp


def phiHat (H : ℕ) (η : ℝ) : ℝ := max 0 (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * |η|))

lemma phiHat_nonneg (H : ℕ) (η : ℝ) : 0 ≤ phiHat H η := le_max_left _ _

lemma phiHat_le (H : ℕ) (η : ℝ) : phiHat H η ≤ 2 * (H : ℝ) := by
  unfold phiHat; apply max_le (by positivity)
  have : 0 ≤ 2 * (H : ℝ) * |η| := by positivity
  nlinarith

lemma phiHat_continuous (H : ℕ) : Continuous (phiHat H) := by unfold phiHat; fun_prop

lemma integral_phiHat {H : ℕ} (hH : 1 ≤ H) :
    ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η = 1 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
  have hcongr : ∀ η ∈ Set.Icc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
      phiHat H η = 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * |η|) := by
    intro η hη
    unfold phiHat; apply max_eq_right
    have habs : |η| ≤ 1 / (2 * (H : ℝ)) := abs_le.mpr ⟨by linarith [hη.1, hneg_eq], hη.2⟩
    have hmul : 2 * (H : ℝ) * |η| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left habs (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((phiHat_continuous H).intervalIntegrable (-1 / (2 * (H : ℝ))) 0)
    ((phiHat_continuous H).intervalIntegrable 0 (1 / (2 * (H : ℝ))))).symm
  rw [hsplit]
  have hL : ∫ η in (-1 / (2 * (H : ℝ)))..(0 : ℝ), phiHat H η = 1 / 2 := by
    have hneg_le : -1 / (2 * (H : ℝ)) ≤ 0 := by
      have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
      linarith [hneg_eq]
    have heq : ∀ η ∈ Set.uIcc (-1 / (2 * (H : ℝ))) 0, phiHat H η = 2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η) := by
      intro η hη
      rw [Set.uIcc_of_le hneg_le] at hη
      rw [hcongr η ⟨hη.1, by linarith [hη.2, show (0 : ℝ) < 1 / (2 * (H : ℝ)) by positivity]⟩,
        abs_of_nonpos hη.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ η ∈ Set.uIcc (-1 / (2 * (H : ℝ))) 0,
        HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x + 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η)) η := by
      intro η _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x) (2 * (H : ℝ) * 1) η := (hasDerivAt_id η).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) ^ 2 * (2 * η ^ 1)) η :=
        by simpa using (hasDerivAt_pow 2 η).const_mul (2 * (H : ℝ) ^ 2)
      convert h1.add h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun η : ℝ => 2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η)).intervalIntegrable _ _)]
    field_simp [hHpos.ne']; ring
  have hR : ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))), phiHat H η = 1 / 2 := by
    have heq : ∀ η ∈ Set.uIcc 0 (1 / (2 * (H : ℝ))), phiHat H η = 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η) := by
      intro η hη
      rw [Set.uIcc_of_le (by positivity)] at hη
      rw [hcongr η ⟨by linarith [hη.1, hneg_eq, show (0 : ℝ) < 1 / (2 * (H : ℝ)) by positivity], hη.2⟩,
        abs_of_nonneg hη.1]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ η ∈ Set.uIcc 0 (1 / (2 * (H : ℝ))),
        HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x - 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) η := by
      intro η _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x) (2 * (H : ℝ) * 1) η := (hasDerivAt_id η).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) ^ 2 * (2 * η ^ 1)) η :=
        by simpa using (hasDerivAt_pow 2 η).const_mul (2 * (H : ℝ) ^ 2)
      convert h1.sub h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun η : ℝ => 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)).intervalIntegrable _ _)]
    field_simp [hHpos.ne']; ring
  linarith


def phiPhys (H : ℕ) (k : ℤ) : ℝ :=
  ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η)

lemma phiPhys_eq_complex {H : ℕ} (hH : 1 ≤ H) (k : ℤ) :
    (phiPhys H k : ℂ) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hodd : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
      phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) = 0 := by
    have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    rw [hneg_eq]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun η => phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η))
      (a := -(1 / (2 * (H : ℝ)))) (b := 1 / (2 * (H : ℝ)))
    have hneg_fn : ∀ η, phiHat H (-η) * Real.sin (2 * Real.pi * (k : ℝ) * -η) =
        -(phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η)) := by
      intro η; unfold phiHat; rw [abs_neg, mul_neg, Real.sin_neg]; ring
    simp_rw [hneg_fn, intervalIntegral.integral_neg, neg_neg] at hcomp
    linarith
  have hexp : ∀ η : ℝ, ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) =
      ((phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) +
      ((phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) * Complex.I := by
    intro η; unfold e
    rw [show (((2 * Real.pi * ((k : ℝ) * η) : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi * (k : ℝ) * η : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]; ring
  simp_rw [hexp]
  have hc1 : Continuous (fun η : ℝ => ((phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((phiHat_continuous H).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous (fun η : ℝ => ((phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp ((phiHat_continuous H).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul continuous_const
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hodd, Complex.ofReal_zero, zero_mul, add_zero]
  rfl


lemma phiPhys_ge_on_H {H : ℕ} (hH : 1 ≤ H) {k : ℤ} (hk1 : -(H : ℤ) ≤ k) (hk2 : k ≤ (H : ℤ)) :
    (1 / 3 : ℝ) ≤ phiPhys H k := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hk_abs : |(k : ℝ)| ≤ (H : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩



  by_cases hk0 : k = 0
  · subst hk0; unfold phiPhys; simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [integral_phiHat hH]; norm_num
  · have hα_ne : Real.pi * (k : ℝ) / (2 * (H : ℝ)) ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hkR) (by positivity)
    set α : ℝ := Real.pi * (k : ℝ) / (2 * (H : ℝ))
    have hphi_eq : phiPhys H k = (Real.sin α / α) ^ 2 := by

      have heven : phiPhys H k =
          2 * ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))),
            (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
        unfold phiPhys
        have hfc : Continuous (fun η : ℝ => phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η)) :=
          (phiHat_continuous H).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hfc.intervalIntegrable (-1 / (2 * (H : ℝ))) 0)
          (hfc.intervalIntegrable 0 (1 / (2 * (H : ℝ))))).symm
        rw [hsplit]
        have hL_eq : ∫ η in (-1 / (2 * (H : ℝ)))..(0 : ℝ), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) =
            ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
          have hcomp := intervalIntegral.integral_comp_neg
            (f := fun η => phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η))
            (a := 0) (b := 1 / (2 * (H : ℝ)))
          have hfn : ∀ η, phiHat H (-η) * Real.cos (2 * Real.pi * (k : ℝ) * -η) =
              phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
            intro η; unfold phiHat; rw [abs_neg, mul_neg, Real.cos_neg]
          simp_rw [hfn, neg_zero] at hcomp
          rw [neg_div]; exact hcomp.symm
        rw [hL_eq, ← two_mul]
        congr 1
        refine intervalIntegral.integral_congr fun η hη => ?_
        rw [Set.uIcc_of_le (by positivity)] at hη
        unfold phiHat; rw [abs_of_nonneg hη.1, max_eq_right]
        have : 2 * (H : ℝ) * η ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hη.2 (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith
      rw [heven]
      set ω : ℝ := 2 * Real.pi * (k : ℝ)
      have hω_ne : ω ≠ 0 := by
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
      have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) (1 / (2 * (H : ℝ))),
          HasDerivAt (fun x : ℝ =>
            2 * (H : ℝ) * ((1 - 2 * (H : ℝ) * x) * Real.sin (ω * x) / ω -
              2 * (H : ℝ) * Real.cos (ω * x) / ω ^ 2))
            ((2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (ω * η)) η := by
        intro η _
        have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * (H : ℝ) * x) (0 - 2 * (H : ℝ) * 1) η :=
          (hasDerivAt_const η (1 : ℝ)).sub ((hasDerivAt_id η).const_mul (2 * (H : ℝ)))
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * η) * (ω * 1)) η :=
          HasDerivAt.sin ((hasDerivAt_id η).const_mul ω)
        have h3 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * η) * (ω * 1)) η :=
          HasDerivAt.cos ((hasDerivAt_id η).const_mul ω)
        have h4 := (((h1.mul h2).div_const ω).sub ((h3.const_mul (2 * (H : ℝ))).div_const (ω ^ 2))).const_mul (2 * (H : ℝ))
        convert h4 using 1
        field_simp [hω_ne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun η : ℝ =>
        (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (ω * η)).intervalIntegrable _ _)]
      have h1_sub : 1 - 2 * (H : ℝ) * (1 / (2 * (H : ℝ))) = 0 := by field_simp [hHpos.ne']; ring
      have hω_top : ω * (1 / (2 * (H : ℝ))) = 2 * α := by dsimp [ω, α]; field_simp [hHpos.ne']
      rw [h1_sub, hω_top]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, zero_mul, zero_div, zero_sub]
      rw [Real.cos_two_mul']
      have hω_eq : ω = 4 * (H : ℝ) * α := by dsimp [ω, α]; field_simp [hHpos.ne']; ring
      rw [hω_eq]
      field_simp [hHpos.ne', hα_ne]
      nlinarith [Real.sin_sq_add_cos_sq α]
    rw [hphi_eq]
    have hα_abs : |α| ≤ Real.pi / 2 := by
      dsimp [α]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 * (H : ℝ) by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsinc : 2 / Real.pi ≤ |Real.sin α / α| := by
      rw [abs_div, show |Real.sin α| = Real.sin |α| by
        rcases le_or_gt 0 α with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, abs_of_nonneg h ▸ hα_abs]))]
        · have hnn : 0 ≤ Real.sin (-α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, abs_of_neg h ▸ hα_abs])
          rw [Real.sin_neg] at hnn
          rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]]
      have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
      rw [div_le_div_iff₀ Real.pi_pos hα_pos]
      have hconc := Real.mul_le_sin (x := |α|) hα_pos.le hα_abs
      have hmul := mul_le_mul_of_nonneg_right hconc Real.pi_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ Real.pi_ne_zero] at hmul
      exact hmul
    have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin α / α) ^ 2 := by
      rw [← sq_abs (Real.sin α / α)]
      exact pow_le_pow_left₀ (by positivity) hsinc 2
    have h4pi : (1 / 3 : ℝ) ≤ (2 / Real.pi) ^ 2 := by
      have hpi : Real.pi ≤ 3.2 := by linarith [Real.pi_lt_d2]
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_pos]
    exact h4pi.trans hsq


end SingleN2sMain
end
end Reused0

section Reused1
open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

private lemma moebius_sq_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma moebius_abs_eq_sq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = (ArithmeticFunction.moebius n : ℝ) ^ 2 := by
  rw [moebius_sq_eq_one_of_squarefree hn, ArithmeticFunction.moebius_apply_of_squarefree hn]
  push_cast
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))



def fareyStep (Q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x.2 + y.2 = Q then
        x :: (x.1 + y.1, x.2 + y.2) :: fareyStep Q (y :: rest)
      else
        x :: fareyStep Q (y :: rest)

def fareyList : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1), (1, 1)]
  | 1 => [(0, 1), (1, 1)]
  | Q + 1 => fareyStep (Q + 1) (fareyList Q)


structure FareyInv (Q : ℕ) (L : List (ℕ × ℕ)) : Prop where
  head_eq : L.head? = some (0, 1)
  last_eq : L.getLast? = some (1, 1)
  valid : ∀ x ∈ L, 1 ≤ x.2 ∧ x.2 ≤ Q ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2
  adj : L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2)
  complete : ∀ (c r : ℕ), 1 ≤ r → r ≤ Q → c ≤ r → Nat.Coprime c r → (c, r) ∈ L

lemma fareyStep_head {Q : ℕ} {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} :
    (fareyStep Q (x :: xs)).head? = some x := by
  cases xs with
  | nil => rfl
  | cons y rest => unfold fareyStep; split_ifs <;> rfl

lemma fareyStep_last {Q : ℕ} {L : List (ℕ × ℕ)} (h : L ≠ []) :
    (fareyStep Q L).getLast? = L.getLast? := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      have hne : y :: rest ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      have hne_step : fareyStep Q (y :: rest) ≠ [] := by
        cases rest with
        | nil => simp [fareyStep]
        | cons z rs => unfold fareyStep; split_ifs <;> simp
      unfold fareyStep; split_ifs
      · rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne_step, ih', List.getLast?_cons_cons]
      · rw [List.getLast?_cons_of_ne_nil hne_step, ih', List.getLast?_cons_cons]

lemma mem_fareyStep_of_mem {Q : ℕ} {x : ℕ × ℕ} {L : List (ℕ × ℕ)} (hx : x ∈ L) :
    x ∈ fareyStep Q L := by
  induction L with
  | nil => cases hx
  | cons a xs ih =>
    cases xs with
    | nil => simpa [fareyStep] using hx
    | cons b rest =>
      unfold fareyStep
      rcases List.mem_cons.mp hx with rfl | hmem
      · split_ifs <;> simp
      · split_ifs
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hmem))
        · exact List.mem_cons_of_mem _ (ih hmem)

lemma fareyStep_adj {Q : ℕ} {L : List (ℕ × ℕ)}
    (hpos : ∀ x ∈ L, 1 ≤ x.2)
    (hadj : L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2)) :
    (fareyStep (Q + 1) L).IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q + 1 < x.2 + y.2) := by
  induction L with
  | nil => simp [fareyStep]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fareyStep]
    | cons y rest =>
      have hrel := List.isChain_cons_cons.mp hadj
      have htail := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hrel.2
      have hxy := hrel.1
      have hx_pos : 1 ≤ x.2 := hpos x List.mem_cons_self
      have hy_pos : 1 ≤ y.2 := hpos y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne_tail : ∃ rest', fareyStep (Q + 1) (y :: rest) = y :: rest' := by
        have hhd : (fareyStep (Q + 1) (y :: rest)).head? = some y := fareyStep_head
        cases h : fareyStep (Q + 1) (y :: rest) with
        | nil => rw [h] at hhd; simp at hhd
        | cons z zs => rw [h] at hhd; injection hhd with hz; exact ⟨zs, by rw [hz]⟩
      obtain ⟨rest', hrest'⟩ := hne_tail
      rw [hrest'] at htail
      unfold fareyStep
      rw [hrest']
      split_ifs with hsum
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨⟨by nlinarith only [hxy.1], by omega⟩, ⟨by nlinarith only [hxy.1], by omega⟩, htail⟩
      · rw [List.isChain_cons_cons]
        exact ⟨⟨hxy.1, by omega⟩, htail⟩

lemma fareyStep_valid {Q : ℕ} {L : List (ℕ × ℕ)}
    (hval : ∀ x ∈ L, 1 ≤ x.2 ∧ x.2 ≤ Q ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2)
    (hadj : L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2)) :
    ∀ z ∈ fareyStep (Q + 1) L, 1 ≤ z.2 ∧ z.2 ≤ Q + 1 ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2 := by
  induction L with
  | nil => intro z hz; simp [fareyStep] at hz
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro z hz; simp [fareyStep] at hz; rw [hz]
      obtain ⟨h1, h2, h3, h4⟩ := hval x List.mem_cons_self
      exact ⟨h1, by omega, h3, h4⟩
    | cons y rest =>
      have hrel := List.isChain_cons_cons.mp hadj
      have htail := ih (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hrel.2
      have hxy := hrel.1
      have hx := hval x List.mem_cons_self
      have hy := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      intro z hz
      unfold fareyStep at hz
      split_ifs at hz with hsum
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · refine ⟨by omega, by omega, by omega, ?_⟩

            have hdet : y.1 * (x.2 + y.2) = (x.1 + y.1) * y.2 + 1 := by nlinarith [hxy.1]
            exact Nat.coprime_iff_gcd_eq_one.mpr (by
              have hd1 : Nat.gcd (x.1 + y.1) (x.2 + y.2) ∣ y.1 * (x.2 + y.2) :=
                dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
              have hd2 : Nat.gcd (x.1 + y.1) (x.2 + y.2) ∣ (x.1 + y.1) * y.2 :=
                dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
              have hd3 : Nat.gcd (x.1 + y.1) (x.2 + y.2) ∣ 1 := by
                have := Nat.dvd_sub hd1 hd2
                rwa [hdet, Nat.add_sub_cancel_left] at this
              exact Nat.dvd_one.mp hd3)
          · exact htail z hz2
      · rcases List.mem_cons.mp hz with rfl | hz1
        · exact ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩
        · exact htail z hz1

private lemma fareyStep_complete_aux {Q c : ℕ} (hcop : Nat.Coprime c (Q + 1)) :
    ∀ L : List (ℕ × ℕ),
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      ∀ x₀ y₀ : ℕ × ℕ, L.head? = some x₀ → L.getLast? = some y₀ →
      x₀.1 * (Q + 1) < c * x₀.2 → c * y₀.2 < y₀.1 * (Q + 1) →
      (c, Q + 1) ∈ fareyStep (Q + 1) L := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hh; simp at hh
  | cons x xs ihL =>
    cases xs with
    | nil =>
      intro _ _ x₀ y₀ hh hl h1 h2
      simp at hh hl; subst hh; subst hl; omega
    | cons y rest =>
      intro hval hadj x₀ y₀ hh hl hx0 hy0
      simp at hh; subst hh
      have hrel := List.isChain_cons_cons.mp hadj
      have hxy := hrel.1
      have hx_v := hval x List.mem_cons_self
      have hy_v := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hneq : c * y.2 ≠ y.1 * (Q + 1) := by
        intro heq
        have hdvd : Q + 1 ∣ c * y.2 := ⟨y.1, by linarith⟩
        have hdvd2 : Q + 1 ∣ y.2 := hcop.symm.dvd_of_dvd_mul_left hdvd
        have := Nat.le_of_dvd hy_v.1 hdvd2
        omega
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · set a : ℕ := c * x.2 - x.1 * (Q + 1)
        set b : ℕ := y.1 * (Q + 1) - c * y.2
        have ha1 : 1 ≤ a := by dsimp [a]; omega
        have hb1 : 1 ≤ b := by dsimp [b]; omega
        have haZ : (a : ℤ) = (c : ℤ) * (x.2 : ℤ) - (x.1 : ℤ) * ((Q + 1 : ℕ) : ℤ) := by
          dsimp [a]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hbZ : (b : ℤ) = (y.1 : ℤ) * ((Q + 1 : ℕ) : ℤ) - (c : ℤ) * (y.2 : ℤ) := by
          dsimp [b]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hdetZ : (y.1 : ℤ) * (x.2 : ℤ) = (x.1 : ℤ) * (y.2 : ℤ) + 1 := by exact_mod_cast hxy.1
        have hQ1_eq : Q + 1 = a * y.2 + b * x.2 := by
          have hZ : ((Q + 1 : ℕ) : ℤ) = (a : ℤ) * (y.2 : ℤ) + (b : ℤ) * (x.2 : ℤ) := by
            rw [haZ, hbZ]
            calc ((Q + 1 : ℕ) : ℤ) = ((Q + 1 : ℕ) : ℤ) * ((y.1 : ℤ) * (x.2 : ℤ) - (x.1 : ℤ) * (y.2 : ℤ)) := by
                  rw [hdetZ]; ring
              _ = _ := by ring
          exact_mod_cast hZ
        have hc_eq : c = a * y.1 + b * x.1 := by
          have hZ : (c : ℤ) = (a : ℤ) * (y.1 : ℤ) + (b : ℤ) * (x.1 : ℤ) := by
            rw [haZ, hbZ]
            calc (c : ℤ) = (c : ℤ) * ((y.1 : ℤ) * (x.2 : ℤ) - (x.1 : ℤ) * (y.2 : ℤ)) := by
                  rw [hdetZ]; ring
              _ = _ := by ring
          exact_mod_cast hZ
        have ha_eq : a = 1 := by
          by_contra ha_ne
          have ha2 : 2 ≤ a := by omega
          have h1 : 2 * y.2 ≤ a * y.2 := Nat.mul_le_mul_right y.2 ha2
          have h2 : 1 * x.2 ≤ b * x.2 := Nat.mul_le_mul_right x.2 hb1
          have hle : Q + 1 ≤ x.2 + y.2 := by omega
          have hy1 : 1 ≤ y.2 := hy_v.1
          omega
        have hb_eq : b = 1 := by
          by_contra hb_ne
          have hb2 : 2 ≤ b := by omega
          have h1 : 1 * y.2 ≤ a * y.2 := Nat.mul_le_mul_right y.2 ha1
          have h2 : 2 * x.2 ≤ b * x.2 := Nat.mul_le_mul_right x.2 hb2
          have hle : Q + 1 ≤ x.2 + y.2 := by omega
          have hx1 : 1 ≤ x.2 := hx_v.1
          omega
        have hsum : x.2 + y.2 = Q + 1 := by rw [ha_eq, hb_eq] at hQ1_eq; omega
        have hc_sum : x.1 + y.1 = c := by rw [ha_eq, hb_eq] at hc_eq; omega
        unfold fareyStep; rw [if_pos hsum]
        exact List.mem_cons_of_mem _ (by rw [hc_sum, hsum]; exact List.mem_cons_self)
      · have hlast_tail : (y :: rest).getLast? = some y₀ := by
          rwa [List.getLast?_cons_cons] at hl
        have hmem_tail := ihL (fun z hz => hval z (List.mem_cons_of_mem _ hz)) hrel.2 y y₀ rfl hlast_tail hgt hy0
        unfold fareyStep; split_ifs
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem_tail)
        · exact List.mem_cons_of_mem _ hmem_tail

lemma fareyList_inv (Q : ℕ) (hQ : 1 ≤ Q) : FareyInv Q (fareyList Q) := by
  induction Q, hQ using Nat.le_induction with
  | base =>
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro x hx; simp [fareyList] at hx; rcases hx with rfl | rfl <;> simp
    · simp [fareyList]
    · intro c r hr1 hr2 hcr hcop
      have : r = 1 := by omega
      subst this
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> simp [fareyList]
  | succ Q hQ ih =>
    have hfl : fareyList (Q + 1) = fareyStep (Q + 1) (fareyList Q) := by
      cases Q with
      | zero => omega
      | succ k => rfl
    rw [hfl]
    have hne : fareyList Q ≠ [] := by intro h; have := ih.head_eq; simp [h] at this
    refine ⟨?_, ?_, fareyStep_valid ih.valid ih.adj, fareyStep_adj (fun x hx => (ih.valid x hx).1) ih.adj, ?_⟩
    · cases hL : fareyList Q with
      | nil => exact absurd hL hne
      | cons x xs =>
        have hx : x = (0, 1) := by have := ih.head_eq; rw [hL] at this; injection this
        rw [fareyStep_head, hx]
    · rw [fareyStep_last hne, ih.last_eq]
    · intro c r hr1 hrQ1 hcr hcop
      by_cases hrQ : r ≤ Q
      · exact mem_fareyStep_of_mem (ih.complete c r hr1 hrQ hcr hcop)
      · have hr_eq : r = Q + 1 := by omega
        subst hr_eq
        have hc_pos : 0 < c := by
          by_contra hc0; have hc_eq : c = 0 := by omega
          rw [hc_eq] at hcop
          have := (Nat.coprime_zero_left (Q + 1)).mp hcop; omega
        have hc_lt : c < Q + 1 := by
          by_contra hcge; have hc_eq : c = Q + 1 := by omega
          rw [hc_eq] at hcop
          have := (Nat.coprime_self (Q + 1)).mp hcop; omega
        exact fareyStep_complete_aux hcop (fareyList Q) ih.valid ih.adj (0, 1) (1, 1) ih.head_eq ih.last_eq
          (by simp [hc_pos]) (by simp [hc_lt])


lemma sum_odd_mu_sq_div_totient_sq_lt (M : ℕ) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
      ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤ 3 / 2 := by


  let P := (Finset.Icc 3 (max M 7)).filter Nat.Prime
  have hprod_ge :
      ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤
      ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    rw [Finset.prod_one_add]

    let S := (Finset.Icc 1 M).filter (fun r => r % 2 = 1 ∧ Squarefree r)
    have hsum_S :
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => r % 2 = 1),
          ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) =
        ∑ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2) := by
      rw [← Finset.sum_subset (s₁ := S) (fun r hr => by
        have h := Finset.mem_filter.mp hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩) (fun r hr hnr => ?_)]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.2
        have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
        rw [hμ]
      · have hnsq : ¬ Squarefree r := fun hsq => hnr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hsq⟩)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    rw [hsum_S]
    have hterm_eq : ∀ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2) =
        ∏ p ∈ r.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
      intro r hr
      have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2.2
      have htot : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        have h1 := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hr_sq.ne_zero).ne'
        rw [h1, Finsupp.prod, Nat.support_factorization]
        push_cast
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpf := Nat.mem_primeFactors.mp hp
        have he1 : r.factorization p = 1 := by
          have hpos : 0 < r.factorization p := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p ^ 2 ∣ r := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
            exact hpf.1.not_isUnit (hr_sq p (by simpa [sq] using hd2))
          omega
        simp [he1, Nat.cast_sub hpf.1.one_le]
      rw [htot, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm
    calc ∑ r ∈ S, (1 : ℝ) / ((Nat.totient r : ℝ) ^ 2)
        = ∑ r ∈ S, ∏ p ∈ r.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := Finset.sum_congr rfl hterm_eq
      _ = ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have ha_sq : Squarefree a := (Finset.mem_filter.mp ha).2.2
          have hb_sq : Squarefree b := (Finset.mem_filter.mp hb).2.2
          rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
      _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_powerset]
          intro p hp
          have hpf := Nat.mem_primeFactors.mp hp
          have hrf := Finset.mem_filter.mp hr
          have hr_le : r ≤ M := (Finset.mem_Icc.mp hrf.1).2
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrf.1).1
          have hp_le : p ≤ M := (Nat.le_of_dvd hr1 hpf.2.1).trans hr_le
          have hp_ne2 : p ≠ 2 := by intro h2; subst h2; have := hpf.2.1; omega
          have hp_ge3 : 3 ≤ p := by have := hpf.1.two_le; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, hp_le.trans (le_max_left _ _)⟩, hpf.1⟩

  let P0 : Finset ℕ := {3, 5, 7}
  let P1 : Finset ℕ := P.filter (fun p => 8 ≤ p)
  have hP0_sub : P0 ⊆ P := by
    intro p hp; simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by norm_num⟩ <;> omega
  have hP_eq : P = P0 ∪ P1 := by
    ext p; simp only [P, P0, P1, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h8 : 8 ≤ p
      · exact Or.inr ⟨⟨⟨h1, h2⟩, hp⟩, h8⟩
      · left; interval_cases p <;> norm_num at hp <;> tauto
    · rintro ((rfl | rfl | rfl) | ⟨⟨⟨h1, h2⟩, hp⟩, _⟩)
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨by omega, by omega⟩, by norm_num⟩
      · exact ⟨⟨h1, h2⟩, hp⟩
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro p hp0 hp1
    have h8 := (Finset.mem_filter.mp hp1).2
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp0
    rcases hp0 with rfl | rfl | rfl <;> omega
  have hP0_val : ∏ p ∈ P0, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) = 3145 / 2304 := by
    dsimp [P0]; norm_num
  have hP1_bd : ∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤ Real.exp (1 / 12) := by
    calc ∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))
        ≤ ∏ p ∈ P1, Real.exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) :=
          prod_le_prod_nonneg (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2))])
      _ = Real.exp (∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 12) := by
          apply Real.exp_le_exp.mpr

          let K := max M 7 + 1
          have hsum_k : ∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
              (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            have hterm_k : ∀ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
                (1 / 4 : ℝ) * ((1 : ℝ) / ((((p - 1) / 2 : ℕ) : ℝ) ^ 2)) := by
              intro p hp
              have hp1 := Finset.mem_filter.mp hp
              have h8 := hp1.2
              have hodd : p % 2 = 1 := by have := (Finset.mem_filter.mp hp1.1).2.eq_two_or_odd; omega
              have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
              have hcast : ((p : ℝ) - 1) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
                have h2R : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h2k
                rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at h2R; linarith
              rw [hcast]; ring
            calc ∑ p ∈ P1, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)
                = ∑ p ∈ P1, (1 / 4 : ℝ) * ((1 : ℝ) / ((((p - 1) / 2 : ℕ) : ℝ) ^ 2)) := Finset.sum_congr rfl hterm_k
              _ = ∑ k ∈ P1.image (fun p : ℕ => (p - 1) / 2), (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
                  symm
                  refine Finset.sum_image fun a ha b hb hab => ?_
                  have ha1 := Finset.mem_filter.mp ha
                  have hb1 := Finset.mem_filter.mp hb
                  have ha_odd : a % 2 = 1 := by have := (Finset.mem_filter.mp ha1.1).2.eq_two_or_odd; have := ha1.2; omega
                  have hb_odd : b % 2 = 1 := by have := (Finset.mem_filter.mp hb1.1).2.eq_two_or_odd; have := hb1.2; omega
                  omega
              _ ≤ ∑ k ∈ Finset.Icc 4 K, (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
                  have hp1 := Finset.mem_filter.mp hp
                  have hpP := Finset.mem_filter.mp hp1.1
                  have hle := (Finset.mem_Icc.mp hpP.1).2
                  have h8 := hp1.2
                  have hodd : p % 2 = 1 := by have := hpP.2.eq_two_or_odd; omega
                  exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [K]; omega⟩
          have htele : ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 3 := by
            have hpt : ∀ k ∈ Finset.Icc 4 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
              intro k hk
              have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
              have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
              rw [div_sub_div _ _ hk1pos.ne' hkpos.ne', div_le_div_iff₀ (sq_pos_of_pos hkpos) (mul_pos hk1pos hkpos)]
              nlinarith only [hk4]
            refine (Finset.sum_le_sum hpt).trans ?_
            have heq : ∀ n : ℕ, 4 ≤ n → ∑ k ∈ Finset.Icc 4 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 3 - 1 / (n : ℝ) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
            rw [heq K (by dsimp [K]; omega)]; linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
          linarith
  have hexp12 : Real.exp (1 / 12 : ℝ) ≤ 109 / 100 := by
    have h1 := Real.exp_bound (x := 1 / 12) (n := 2) (by norm_num) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    have h2 : Real.exp (1 / 12 : ℝ) - (1 + 1 / 12 : ℝ) ≤ |Real.exp (1 / 12 : ℝ) - (1 + 1 / 12 : ℝ)| := le_abs_self _
    norm_num at h1; linarith
  calc _ ≤ ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := hprod_ge
    _ = (∏ p ∈ P0, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ P1, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2))) := by rw [hP_eq, Finset.prod_union hdisj]
    _ ≤ (3145 / 2304 : ℝ) * (109 / 100 : ℝ) := by
        rw [hP0_val]; exact mul_le_mul_of_nonneg_left (hP1_bd.trans hexp12) (by norm_num)
    _ ≤ 3 / 2 := by norm_num


def ramanujanSum (r : ℕ) (n : ℕ) : ℂ :=
  ∑ b ∈ (Finset.Icc 1 r).filter (fun b => Nat.Coprime b r), e (((b * n : ℕ) : ℝ) / (r : ℝ))


lemma ramanujanSum_eq_moebius_sum {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ramanujanSum r n = ∑ d ∈ r.divisors, if d ∣ n then ((d : ℝ) * (ArithmeticFunction.moebius (r / d) : ℝ) : ℂ) else 0 := by

  have hmob : ∀ b : ℕ, (if Nat.Coprime b r then (1 : ℂ) else 0) =
      ∑ g ∈ r.divisors, if g ∣ b then (ArithmeticFunction.moebius g : ℂ) else 0 := by
    intro b
    have h1 : (∑ g ∈ (Nat.gcd b r).divisors, (ArithmeticFunction.moebius g : ℤ)) =
        if Nat.gcd b r = 1 then 1 else 0 := by
      have := ArithmeticFunction.moebius_mul_coe_zeta
      have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd b r)
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero] at hconv
      rw [← hconv, Nat.sum_divisorsAntidiagonal (fun d e => if e = 0 then 0 else ArithmeticFunction.moebius d)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ Nat.gcd b r := (Nat.mem_divisors.mp hd).1
      have hpos : 0 < Nat.gcd b r := Nat.gcd_pos_of_pos_right b hr
      have hdiv_ne : Nat.gcd b r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hpos)).ne'
      rw [if_neg hdiv_ne]
    have h1C : (∑ g ∈ (Nat.gcd b r).divisors, (ArithmeticFunction.moebius g : ℂ)) =
        if Nat.Coprime b r then 1 else 0 := by
      unfold Nat.Coprime; exact_mod_cast h1
    rw [← h1C]
    symm
    rw [← Finset.sum_subset (s₁ := (Nat.gcd b r).divisors)]
    · refine Finset.sum_congr rfl fun g hg => ?_
      have hgb : g ∣ b := (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hg).1).1
      rw [if_pos hgb]
    · intro g hg
      have h1 := Nat.mem_divisors.mp hg
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_gcd_iff.mp h1.1).2, by omega⟩
    · intro g hg hng
      have hnb : ¬ g ∣ b := fun hgb => hng (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd hgb (Nat.mem_divisors.mp hg).1, (Nat.gcd_pos_of_pos_right b hr).ne'⟩)
      rw [if_neg hnb]
  unfold ramanujanSum
  rw [Finset.sum_filter]
  have hrew : ∀ b ∈ Finset.Icc 1 r,
      (if Nat.Coprime b r then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) =
      ∑ g ∈ r.divisors, (ArithmeticFunction.moebius g : ℂ) *
        (if g ∣ b then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) := by
    intro b _
    have hmul : (if Nat.Coprime b r then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) =
        (if Nat.Coprime b r then (1 : ℂ) else 0) * e (((b * n : ℕ) : ℝ) / (r : ℝ)) := by split_ifs <;> simp
    rw [hmul, hmob b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]

  refine Finset.sum_bij (fun g _ => r / g) (fun g hg => ?_) (fun a ha b hb hab => ?_)
    (fun d hd => ⟨r / d, ?_, ?_⟩) (fun g hg => ?_)
  · have hgd := (Nat.mem_divisors.mp hg).1
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgd, by omega⟩
  · have ha1 := (Nat.mem_divisors.mp ha).1
    have hb1 := (Nat.mem_divisors.mp hb).1
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha1 hr
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb1 hr
    have hr1 : a * (r / a) = r := Nat.mul_div_cancel' ha1
    have hr2 : b * (r / b) = r := Nat.mul_div_cancel' hb1
    rw [hab] at hr1
    have hpos_div : 0 < r / b := Nat.div_pos (Nat.le_of_dvd hr hb1) hb_pos
    exact Nat.eq_of_mul_eq_mul_right hpos_div (hr1.trans hr2.symm)
  · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
  · exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)
  · have hgd : g ∣ r := (Nat.mem_divisors.mp hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hr
    set d := r / g
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hr hgd) hg_pos
    have hgd_eq : g * d = r := Nat.mul_div_cancel' hgd
    have hr_div_d : r / d = g := by rw [← hgd_eq, Nat.mul_div_cancel _ hd_pos]
    rw [hr_div_d, ← Finset.mul_sum]

    have hsum_j :
        (∑ b ∈ Finset.Icc 1 r, if g ∣ b then e (((b * n : ℕ) : ℝ) / (r : ℝ)) else 0) =
        ∑ j ∈ Finset.Icc 1 d, e (((j * n : ℕ) : ℝ) / (d : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ => b / g) (fun b hb => ?_) (fun a ha b hb hab => ?_)
        (fun j hj => ⟨g * j, ?_, Nat.mul_div_cancel_left j hg_pos⟩) (fun b hb => ?_)
      · have hbf := Finset.mem_filter.mp hb
        have hbI := Finset.mem_Icc.mp hbf.1
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hbI.1 hbf.2) hg_pos, ?_⟩
        exact Nat.div_le_of_le_mul (by rw [hgd_eq]; exact hbI.2)
      · have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hab]
      · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hj1, by rw [← hgd_eq]; exact Nat.mul_le_mul_left g hjd⟩, dvd_mul_right g j⟩
      · have hgb := (Finset.mem_filter.mp hb).2
        congr 1
        have hbg : (g : ℝ) * ((b / g : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgb
        have hrR : (r : ℝ) = (g : ℝ) * (d : ℝ) := by exact_mod_cast hgd_eq.symm
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast; rw [hrR, ← hbg]; field_simp [hgR, hdR]
    have horth : (∑ j ∈ Finset.Icc 1 d, e (((j * n : ℕ) : ℝ) / (d : ℝ))) =
        if d ∣ n then (d : ℂ) else 0 := by
      by_cases hdn : d ∣ n
      · rw [if_pos hdn]
        obtain ⟨k, rfl⟩ := hdn
        have h1 : ∀ j ∈ Finset.Icc 1 d, e (((j * (d * k) : ℕ) : ℝ) / (d : ℝ)) = 1 := by
          intro j _
          have : (((j * (d * k) : ℕ) : ℝ) / (d : ℝ)) = ((j * k : ℤ) : ℝ) := by
            have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            push_cast; field_simp [hdR]
          rw [this, e_int]
        rw [Finset.sum_congr rfl h1]; simp
      · rw [if_neg hdn]
        set ζ : ℂ := e ((n : ℝ) / (d : ℝ))
        have hζ_ne : ζ ≠ 1 := by
          intro h1
          have hnorm := norm_one_sub_e ((n : ℝ) / (d : ℝ))
          rw [show e ((n : ℝ) / (d : ℝ)) = ζ from rfl, h1, sub_self, norm_zero] at hnorm
          have hsin0 : Real.sin (Real.pi * ((n : ℝ) / (d : ℝ))) = 0 := abs_eq_zero.mp (by linarith)
          rw [Real.sin_eq_zero_iff] at hsin0
          obtain ⟨k, hk⟩ := hsin0
          have hk' : (k : ℝ) * (d : ℝ) = (n : ℝ) := by
            have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have : (k : ℝ) = (n : ℝ) / (d : ℝ) := mul_right_cancel₀ hpi (by linarith)
            field_simp [hdR] at this; linarith
          have hk_nn : 0 ≤ k := by
            have : (0 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by rw [hk']; exact Nat.cast_nonneg n
            have : (0 : ℝ) ≤ (k : ℝ) := nonneg_of_mul_nonneg_left this (by exact_mod_cast hd_pos)
            exact_mod_cast this
          refine hdn ⟨k.toNat, ?_⟩
          have hkZ : (k.toNat : ℝ) * (d : ℝ) = (n : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hk_nn]; exact hk'
          have : k.toNat * d = n := by exact_mod_cast hkZ
          rw [mul_comm]; exact this.symm
        have hgeom : (1 - ζ) * ∑ j ∈ Finset.Icc 1 d, e (((j * n : ℕ) : ℝ) / (d : ℝ)) = 0 := by
          have hpow : ∀ j : ℕ, e (((j * n : ℕ) : ℝ) / (d : ℝ)) = ζ ^ j := by
            intro j
            induction j with
            | zero => simp [e_zero]
            | succ m ih =>
              rw [pow_succ, ← ih]
              dsimp [ζ]; rw [← e_add]; congr 1; push_cast; ring
          simp_rw [hpow]
          have hsh : ζ * ∑ j ∈ Finset.Icc 1 d, ζ ^ j = ∑ j ∈ Finset.Icc 2 (d + 1), ζ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun a _ b _ h => by omega)
              (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun j _ => by rw [pow_succ, mul_comm])
            · rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hζd : ζ ^ d = 1 := by
            rw [← hpow d]; have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            have : (((d * n : ℕ) : ℝ) / (d : ℝ)) = ((n : ℤ) : ℝ) := by push_cast; field_simp [hdR]
            rw [this, e_int]
          have h1 : (∑ j ∈ Finset.Icc 1 d, ζ ^ j) - (∑ j ∈ Finset.Icc 2 (d + 1), ζ ^ j) = ζ - ζ ^ (d + 1) := by
            have hs1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hs1, Finset.sum_insert (by simp), Finset.sum_Icc_succ_top (by omega)]; ring
          calc (1 - ζ) * ∑ j ∈ Finset.Icc 1 d, ζ ^ j
              = (∑ j ∈ Finset.Icc 1 d, ζ ^ j) - ζ * (∑ j ∈ Finset.Icc 1 d, ζ ^ j) := by ring
            _ = (∑ j ∈ Finset.Icc 1 d, ζ ^ j) - (∑ j ∈ Finset.Icc 2 (d + 1), ζ ^ j) := by rw [hsh]
            _ = ζ - ζ ^ (d + 1) := h1
            _ = ζ - ζ ^ d * ζ := by rw [pow_succ]
            _ = 0 := by rw [hζd, one_mul, sub_self]
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne.symm)
    rw [hsum_j, horth]
    split_ifs <;> push_cast <;> ring


lemma ramanujanSum_squarefree {r : ℕ} (hr : Squarefree r) (n : ℕ) :
    ramanujanSum r n =
      ((ArithmeticFunction.moebius (r / Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ) : ℂ) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr.ne_zero
  rw [ramanujanSum_eq_moebius_sum hr1 n]
  set g := Nat.gcd r n
  have hgr : g ∣ r := Nat.gcd_dvd_left r n
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left n hr1
  have hgsq : Squarefree g := hr.squarefree_of_dvd hgr
  have hcop : Nat.Coprime (r / g) g := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ r / g := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ g := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_sq : p * p ∣ r := by
      rw [← Nat.mul_div_cancel' hgr]; exact mul_dvd_mul hp2 hp1
    exact hp.not_isUnit (hr p hp_sq)

  rw [← Finset.sum_subset (s₁ := g.divisors) (fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hgr, by omega⟩) (fun d hd hnd => ?_)]
  · have hterm : ∀ d ∈ g.divisors,
        (if d ∣ n then ((d : ℝ) * (ArithmeticFunction.moebius (r / d) : ℝ) : ℂ) else 0) =
        (ArithmeticFunction.moebius (r / g) : ℂ) * ((d : ℝ) * (ArithmeticFunction.moebius (g / d) : ℝ) : ℂ) := by
      intro d hd
      have hdg : d ∣ g := (Nat.mem_divisors.mp hd).1
      rw [if_pos (hdg.trans (Nat.gcd_dvd_right r n))]
      have hdiv_eq : r / d = (r / g) * (g / d) := by
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg1
        have h1 : d * ((r / g) * (g / d)) = r := by
          calc d * ((r / g) * (g / d)) = (r / g) * (d * (g / d)) := by ring
            _ = (r / g) * g := by rw [Nat.mul_div_cancel' hdg]
            _ = r := by rw [mul_comm, Nat.mul_div_cancel' hgr]
        exact Nat.eq_of_mul_eq_mul_left hd_pos ((Nat.mul_div_cancel' (hdg.trans hgr)).trans h1.symm)
      have hcop_gd : Nat.Coprime (r / g) (g / d) :=
        hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdg)
      rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gd]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hphi : (∑ d ∈ g.divisors, (d : ℤ) * ArithmeticFunction.moebius (g / d)) = (Nat.totient g : ℤ) := by
      have hmob_div : ∀ n : ℕ, 1 ≤ n →
          (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℤ)) = if n = 1 then 1 else 0 := by
        intro n hn
        have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
          ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero] at hconv
        rw [← hconv, Nat.sum_divisorsAntidiagonal (fun d e => if e = 0 then 0 else ArithmeticFunction.moebius d)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hdiv_ne : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)).ne'
        rw [if_neg hdiv_ne]
      calc ∑ d ∈ g.divisors, (d : ℤ) * ArithmeticFunction.moebius (g / d)
          = ∑ d ∈ g.divisors, (∑ k ∈ d.divisors, (Nat.totient k : ℤ)) * ArithmeticFunction.moebius (g / d) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have : (d : ℤ) = ∑ k ∈ d.divisors, (Nat.totient k : ℤ) := by exact_mod_cast (Nat.sum_totient d).symm
            rw [this]
        _ = ∑ d ∈ g.divisors, ∑ k ∈ g.divisors,
              if k ∣ d then (Nat.totient k : ℤ) * ArithmeticFunction.moebius (g / d) else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext k; simp only [Finset.mem_filter, Nat.mem_divisors]
              have hdg := (Nat.mem_divisors.mp hd).1
              have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdg hg1).ne'
              constructor
              · rintro ⟨hkd, _⟩; exact ⟨⟨hkd.trans hdg, by omega⟩, hkd⟩
              · rintro ⟨_, hkd⟩; exact ⟨hkd, hd_ne⟩) fun _ _ => rfl
        _ = ∑ k ∈ g.divisors, (Nat.totient k : ℤ) *
              ∑ d ∈ g.divisors.filter (fun d => k ∣ d), ArithmeticFunction.moebius (g / d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
        _ = ∑ k ∈ g.divisors, (Nat.totient k : ℤ) * ∑ m ∈ (g / k).divisors, ArithmeticFunction.moebius m := by
            refine Finset.sum_congr rfl fun k hk => ?_
            congr 1
            have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
            have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkg hg1
            have hgk_pos : 0 < g / k := Nat.div_pos (Nat.le_of_dvd hg1 hkg) hk_pos
            refine Finset.sum_bij (fun d _ => g / d) (fun d hd => ?_) (fun a ha b hb hab => ?_)
              (fun m hm => ⟨g / m, ?_, ?_⟩) (fun _ _ => rfl)
            · have hdf := Finset.mem_filter.mp hd
              have hdg := (Nat.mem_divisors.mp hdf.1).1
              have hkd := hdf.2
              have hdiv_dvd : g / d ∣ g / k := by
                obtain ⟨t, rfl⟩ := hkd
                obtain ⟨s, hs⟩ := hdg
                have ht_pos : 0 < t := by
                  rcases Nat.eq_zero_or_pos t with rfl | hp
                  · simp at hs; omega
                  · exact hp
                have hg_eq : g = k * (t * s) := by rw [hs]; ring
                have hgd : g / (k * t) = s := by rw [hs, Nat.mul_div_cancel_left s (Nat.mul_pos hk_pos ht_pos)]
                have hgk : g / k = t * s := by rw [hg_eq, Nat.mul_div_cancel_left (t * s) hk_pos]
                rw [hgd, hgk]; exact dvd_mul_left s t
              exact Nat.mem_divisors.mpr ⟨hdiv_dvd, hgk_pos.ne'⟩
            · have hda := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
              have hdb := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
              have hga_pos : 0 < g / a := Nat.div_pos (Nat.le_of_dvd hg1 hda) (Nat.pos_of_dvd_of_pos hda hg1)
              have hmul : a * (g / a) = b * (g / a) := by
                rw [Nat.mul_div_cancel' hda, hab, Nat.mul_div_cancel' hdb]
              exact Nat.eq_of_mul_eq_mul_right hga_pos hmul
            · have hmgk : m ∣ g / k := (Nat.mem_divisors.mp hm).1
              have hmg : m ∣ g := hmgk.trans (Nat.div_dvd_of_dvd hkg)
              have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmg hg1
              have hkgm : k ∣ g / m := by
                obtain ⟨t, ht⟩ := hmgk
                have hg_eq : g = m * (k * t) := by
                  calc g = k * (g / k) := (Nat.mul_div_cancel' hkg).symm
                    _ = k * (m * t) := by rw [ht]
                    _ = m * (k * t) := by ring
                rw [hg_eq, Nat.mul_div_cancel_left (k * t) hm_pos]
                exact dvd_mul_right k t
              exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmg, by omega⟩, hkgm⟩
            · have hmg : m ∣ g := (Nat.mem_divisors.mp hm).1.trans (Nat.div_dvd_of_dvd hkg)
              exact Nat.div_div_self hmg (by omega)
        _ = ∑ k ∈ g.divisors, (Nat.totient k : ℤ) * (if g / k = 1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
            have hgk1 : 1 ≤ g / k := Nat.div_pos (Nat.le_of_dvd hg1 hkg) (Nat.pos_of_dvd_of_pos hkg hg1)
            rw [hmob_div (g / k) hgk1]
        _ = (Nat.totient g : ℤ) := by
            have hmem : g ∈ g.divisors := Nat.mem_divisors.mpr ⟨dvd_refl g, by omega⟩
            rw [Finset.sum_eq_single g]
            · rw [Nat.div_self hg1, if_pos rfl, mul_one]
            · intro k hk hne
              have hkg : k ∣ g := (Nat.mem_divisors.mp hk).1
              have hgk_ne : g / k ≠ 1 := by
                intro h1
                have := Nat.mul_div_cancel' hkg
                rw [h1, mul_one] at this; exact hne this
              rw [if_neg hgk_ne, mul_zero]
            · intro h; exact absurd hmem h
    have hphiC : (∑ d ∈ g.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (g / d) : ℝ) : ℂ)) = (Nat.totient g : ℂ) := by
      have : (∑ d ∈ g.divisors, ((d : ℤ) * ArithmeticFunction.moebius (g / d) : ℂ)) = (Nat.totient g : ℂ) := by
        exact_mod_cast hphi
      simpa using this
    rw [hphiC]; push_cast; ring
  · have hndn : ¬ d ∣ n := fun hdn => hnd (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn, by omega⟩)
    rw [if_neg hndn]



lemma coprime_singular_series_ge_half {q n Q : ℕ} (hq : Even q) (hn : Even n) (hQ : 1 ≤ Q) :
    (1 / 2 : ℝ) ≤
      (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re := by
  have h1_mem : 1 ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, Nat.coprime_one_left q⟩

  have hsum_real :
      (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re =
      ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
        (ArithmeticFunction.moebius (r / Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
    rw [Complex.re_sum]
    rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q ∧ Squarefree r))
      (fun r hr => by have h := Finset.mem_filter.mp hr; exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩)
      (fun r hr hnr => ?_)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.2
      rw [ramanujanSum_squarefree hsq n]
      have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
      rw [hμ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    · have hnsq : ¬ Squarefree r := fun hsq => hnr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [hsum_real]

  let S := (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q ∧ Squarefree r)
  let Dset := (Finset.Icc 1 Q).filter (fun d => d ∣ n ∧ Nat.Coprime d q ∧ Squarefree d)
  have h1D : 1 ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, one_dvd n, Nat.coprime_one_left q, squarefree_one⟩
  have hfiber :
      ∑ r ∈ S, (ArithmeticFunction.moebius (r / Nat.gcd r n) : ℝ) * (Nat.totient (Nat.gcd r n) : ℝ) / (Nat.totient r : ℝ) ^ 2 =
      ∑ d ∈ Dset, ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
        (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => Nat.gcd r n)]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    · intro r hr
      have hrf := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp hrf.1
      have hgd : Nat.gcd r n ∣ r := Nat.gcd_dvd_left r n
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left n hrI.1, (Nat.le_of_dvd hrI.1 hgd).trans hrI.2⟩,
        Nat.gcd_dvd_right r n, hrf.2.1.coprime_dvd_left hgd, hrf.2.2.squarefree_of_dvd hgd⟩
  rw [hfiber]

  have hinner_ge : ∀ d ∈ Dset,
      (1 / 2 : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdf.1).1
    have hd_tot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd_mem : d ∈ S.filter (fun r => Nat.gcd r n = d) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdf.1, hdf.2.2.1, hdf.2.2.2⟩, Nat.gcd_eq_left hdf.2.1⟩
    let S_rest := (S.filter (fun r => Nat.gcd r n = d)).erase d
    have hsplit :
        (∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2) =
        1 / (Nat.totient d : ℝ) +
        ∑ r ∈ S_rest, (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hd_mem, Nat.div_self hd1, ArithmeticFunction.moebius_apply_one]
      simp only [Int.cast_one, one_mul]; congr 1; field_simp [hd_tot_pos.ne']
    rw [hsplit]

    have hrest_bd :
        |∑ r ∈ S_rest, (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2| ≤
        (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by
      have hterm_eq : ∀ r ∈ S_rest,
          |(ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2| =
          (1 / (Nat.totient d : ℝ)) * (((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2) := by
        intro r hr
        have hrf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)
        have hrS := Finset.mem_filter.mp hrf.1
        have hdr : d ∣ r := hrf.2 ▸ Nat.gcd_dvd_left r n
        have hsq_r : Squarefree r := hrS.2.2
        have hcop_dr : Nat.Coprime d (r / d) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hp_sq : p * p ∣ r := by
            rw [← Nat.mul_div_cancel' hdr]; exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
          exact hp.not_isUnit (hsq_r p hp_sq)
        have htot_mul : (Nat.totient r : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (r / d) : ℝ) := by
          have : Nat.totient r = Nat.totient d * Nat.totient (r / d) := by
            rw [← Nat.totient_mul hcop_dr, Nat.mul_div_cancel' hdr]
          exact_mod_cast this
        have hsq_div : Squarefree (r / d) := hsq_r.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr)
        have hμ_abs : |(ArithmeticFunction.moebius (r / d) : ℝ)| = (ArithmeticFunction.moebius (r / d) : ℝ) ^ 2 := moebius_abs_eq_sq_of_squarefree hsq_div
        rw [abs_div, abs_mul, abs_of_pos hd_tot_pos, abs_of_nonneg (sq_nonneg ((Nat.totient r : ℝ))), hμ_abs, htot_mul, mul_pow]
        field_simp [hd_tot_pos.ne']
      calc |∑ r ∈ S_rest, (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2|
          ≤ ∑ r ∈ S_rest, |(ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (1 / (Nat.totient d : ℝ)) * ∑ r ∈ S_rest,
              ((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
        _ ≤ (1 / (Nat.totient d : ℝ)) * (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)

            let T_odd := ((Finset.Icc 1 Q).filter (fun m => m % 2 = 1)).erase 1
            have hinj : ∑ r ∈ S_rest, ((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2 ≤
                ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
              calc ∑ r ∈ S_rest, ((ArithmeticFunction.moebius (r / d) : ℝ) ^ 2) / (Nat.totient (r / d) : ℝ) ^ 2
                  = ∑ m ∈ S_rest.image (fun r => r / d), ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    symm; refine Finset.sum_image fun a ha b hb hab => ?_
                    have ha_d : d ∣ a := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2 ▸ Nat.gcd_dvd_left a n
                    have hb_d : d ∣ b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2 ▸ Nat.gcd_dvd_left b n
                    rw [← Nat.mul_div_cancel' ha_d, ← Nat.mul_div_cancel' hb_d, hab]
                _ ≤ ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
                    have hne_d : r ≠ d := Finset.ne_of_mem_erase hr
                    have hrf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)
                    have hrS := Finset.mem_filter.mp hrf.1
                    have hrI := Finset.mem_Icc.mp hrS.1
                    have hdr : d ∣ r := hrf.2 ▸ Nat.gcd_dvd_left r n
                    have hdiv_ge2 : 2 ≤ r / d := by
                      have hpos := Nat.div_pos (Nat.le_of_dvd hrI.1 hdr) hd1
                      by_contra hlt
                      have h1 : r / d = 1 := by omega
                      exact hne_d (by have := Nat.mul_div_cancel' hdr; rw [h1, mul_one] at this; exact this.symm)
                    have hdiv_odd : (r / d) % 2 = 1 := by
                      obtain ⟨q2, rfl⟩ := hq
                      have hcop2 : Nat.Coprime (r / d) (q2 + q2) := hrS.2.1.coprime_dvd_left (Nat.div_dvd_of_dvd hdr)
                      have h2 : ¬ 2 ∣ (r / d) := fun h2d => by
                        have h2q : 2 ∣ q2 + q2 := ⟨q2, by ring⟩
                        have := Nat.dvd_gcd h2d h2q
                        rw [hcop2.gcd_eq_one] at this; omega
                      omega
                    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.div_le_self r d).trans hrI.2⟩, hdiv_odd⟩⟩
            have h1_in : 1 ∈ (Finset.Icc 1 Q).filter (fun m => m % 2 = 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, by norm_num⟩
            have htot_32 := sum_odd_mu_sq_div_totient_sq_lt Q
            rw [← Finset.add_sum_erase _ _ h1_in] at htot_32
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, Nat.totient_one,
              Nat.cast_one, div_one] at htot_32
            linarith
        _ = (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by ring
    have h1 := (abs_le.mp hrest_bd).1
    linarith only [h1, show (1 : ℝ) / (Nat.totient d : ℝ) - (1 / 2 : ℝ) / (Nat.totient d : ℝ) = (1 / 2 : ℝ) / (Nat.totient d : ℝ) by ring]
  have hnn : ∀ d ∈ Dset, 0 ≤ ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
      (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 := fun d hd => by
    have : 0 ≤ (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by positivity
    linarith [hinner_ge d hd]
  calc (1 / 2 : ℝ)
      = (1 / 2 : ℝ) / (Nat.totient 1 : ℝ) := by simp
    _ ≤ ∑ r ∈ S.filter (fun r => Nat.gcd r n = 1),
          (ArithmeticFunction.moebius (r / 1) : ℝ) * (Nat.totient 1 : ℝ) / (Nat.totient r : ℝ) ^ 2 := hinner_ge 1 h1D
    _ ≤ ∑ d ∈ Dset, ∑ r ∈ S.filter (fun r => Nat.gcd r n = d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient r : ℝ) ^ 2 :=
        Finset.single_le_sum hnn h1D


def localSingSeries (q n : ℕ) : ℝ :=
  (∑ u ∈ q.divisors, (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re


lemma localSingSeries_ge_one {q n : ℕ} (hq2 : 2 ≤ q) (hq : Even q) (hn : Even n) :
    1 ≤ localSingSeries q n := by


  unfold localSingSeries
  have hsum_real :
      (∑ u ∈ q.divisors, (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re =
      ∑ u ∈ q.divisors.filter Squarefree,
        (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    rw [Complex.re_sum]
    rw [← Finset.sum_subset (s₁ := q.divisors.filter Squarefree) (Finset.filter_subset _ _) (fun u hu hnu => ?_)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hsq : Squarefree u := (Finset.mem_filter.mp hu).2
      rw [ramanujanSum_squarefree hsq n]
      have hμ : (ArithmeticFunction.moebius u : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
      rw [hμ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    · have hnsq : ¬ Squarefree u := fun hsq => hnu (Finset.mem_filter.mpr ⟨hu, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [hsum_real]

  let U_odd := (q.divisors.filter Squarefree).filter (fun u => u % 2 = 1)
  let U_even := (q.divisors.filter Squarefree).filter (fun u => u % 2 = 0)
  have hdisj : Disjoint U_odd U_even := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : q.divisors.filter Squarefree = U_odd ∪ U_even := by
    ext u; simp only [U_odd, U_even, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu; rcases Nat.mod_two_eq_zero_or_one u with h | h
      · exact Or.inr ⟨hu, h⟩
      · exact Or.inl ⟨hu, h⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have heven_eq :
      ∑ u ∈ U_even, (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 =
      ∑ u ∈ U_odd, (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun u _ => u / 2) (fun u hu => ?_) (fun a ha b hb hab => ?_)
      (fun v hv => ⟨2 * v, ?_, Nat.mul_div_cancel_left v (by norm_num)⟩) (fun u hu => ?_)
    · have huf := Finset.mem_filter.mp hu
      have huq := Finset.mem_filter.mp huf.1
      have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero huf.2
      have hdiv_odd : (u / 2) % 2 = 1 := by
        by_contra hne
        have h2d : 2 ∣ u / 2 := Nat.dvd_of_mod_eq_zero (by omega)
        have h4 : 2 * 2 ∣ u := by rw [← Nat.mul_div_cancel' h2u]; exact mul_dvd_mul_left 2 h2d
        exact Nat.prime_two.not_isUnit (huq.2 2 h4)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.div_dvd_of_dvd h2u).trans (Nat.mem_divisors.mp huq.1).1, by omega⟩,
        huq.2.squarefree_of_dvd (Nat.div_dvd_of_dvd h2u)⟩, hdiv_odd⟩
    · have ha2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp ha).2
      have hb2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' ha2, ← Nat.mul_div_cancel' hb2, hab]
    · have hvf := Finset.mem_filter.mp hv
      have hvq := Finset.mem_filter.mp hvf.1
      have h2q : 2 ∣ q := even_iff_two_dvd.mp hq
      have hcop2v : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by omega)
      have h2v_dvd : 2 * v ∣ q := hcop2v.mul_dvd_of_dvd_of_dvd h2q (Nat.mem_divisors.mp hvq.1).1
      have hsq_2v : Squarefree (2 * v) := (Nat.squarefree_mul hcop2v).mpr ⟨Nat.prime_two.squarefree, hvq.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2v_dvd, by omega⟩, hsq_2v⟩, by omega⟩
    · have huf := Finset.mem_filter.mp hu
      have huq := Finset.mem_filter.mp huf.1
      have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero huf.2
      have h2n : 2 ∣ n := even_iff_two_dvd.mp hn
      have hcop2 : Nat.Coprime 2 (u / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d =>
        Nat.prime_two.not_isUnit (huq.2 2 (by rw [← Nat.mul_div_cancel' h2u]; exact mul_dvd_mul_left 2 h2d))
      have htot2 : Nat.totient 2 = 1 := by decide
      have htot_u : Nat.totient u = Nat.totient (u / 2) := by
        conv_lhs => rw [← Nat.mul_div_cancel' h2u]
        rw [Nat.totient_mul hcop2, htot2, one_mul]
      have hgcd_u : Nat.gcd u n = 2 * Nat.gcd (u / 2) n := by
        obtain ⟨n', rfl⟩ := h2n
        conv_lhs => rw [← Nat.mul_div_cancel' h2u]
        rw [Nat.gcd_mul_left]
        congr 1
        refine Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2))
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((hcop2.coprime_dvd_right (Nat.gcd_dvd_left (u / 2) (2 * n'))).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))
      have hdiv_eq : u / Nat.gcd u n = (u / 2) / Nat.gcd (u / 2) n := by
        rw [hgcd_u, ← Nat.div_div_eq_div_mul]
      have hcop_2g : Nat.Coprime 2 (Nat.gcd (u / 2) n) :=
        hcop2.coprime_dvd_right (Nat.gcd_dvd_left _ _)
      have htot_g : Nat.totient (Nat.gcd u n) = Nat.totient (Nat.gcd (u / 2) n) := by
        rw [hgcd_u, Nat.totient_mul hcop_2g, htot2, one_mul]
      rw [hdiv_eq, htot_g, htot_u]
  rw [hunion, Finset.sum_union hdisj, heven_eq, ← two_mul]

  let Dset := U_odd.filter (fun d => d ∣ n)
  have h1D : 1 ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩, squarefree_one⟩, by norm_num⟩, one_dvd n⟩
  have hfiber :
      ∑ u ∈ U_odd, (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ) / (Nat.totient u : ℝ) ^ 2 =
      ∑ d ∈ Dset, ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
        (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => Nat.gcd u n)]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    · intro u hu
      have huf := Finset.mem_filter.mp hu
      have huq := Finset.mem_filter.mp huf.1
      have hgd : Nat.gcd u n ∣ u := Nat.gcd_dvd_left u n
      have hg_odd : (Nat.gcd u n) % 2 = 1 := by
        by_contra hne; have h2g : 2 ∣ Nat.gcd u n := Nat.dvd_of_mod_eq_zero (by omega)
        have h2u : 2 ∣ u := h2g.trans hgd; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hgd.trans (Nat.mem_divisors.mp huq.1).1, by omega⟩,
         huq.2.squarefree_of_dvd hgd⟩, hg_odd⟩, Nat.gcd_dvd_right u n⟩
  rw [hfiber]
  have hinner_ge : ∀ d ∈ Dset,
      (1 / 2 : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
          (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hdU := Finset.mem_filter.mp hdf.1
    have hdq := Finset.mem_filter.mp hdU.1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq.1).1 (by omega)
    have hd_tot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd_mem : d ∈ U_odd.filter (fun u => Nat.gcd u n = d) :=
      Finset.mem_filter.mpr ⟨hdf.1, Nat.gcd_eq_left hdf.2⟩
    let S_rest := (U_odd.filter (fun u => Nat.gcd u n = d)).erase d
    have hsplit :
        (∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
          (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2) =
        1 / (Nat.totient d : ℝ) +
        ∑ u ∈ S_rest, (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hd_mem, Nat.div_self hd1, ArithmeticFunction.moebius_apply_one]
      simp only [Int.cast_one, one_mul]; congr 1; field_simp [hd_tot_pos.ne']
    rw [hsplit]
    have hrest_bd :
        |∑ u ∈ S_rest, (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2| ≤
        (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by
      have hterm_eq : ∀ u ∈ S_rest,
          |(ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2| =
          (1 / (Nat.totient d : ℝ)) * (((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2) := by
        intro u hu
        have huf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)
        have huU := Finset.mem_filter.mp huf.1
        have huq := Finset.mem_filter.mp huU.1
        have hdu : d ∣ u := huf.2 ▸ Nat.gcd_dvd_left u n
        have hcop_du : Nat.Coprime d (u / d) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hp_sq : p * p ∣ u := by
            rw [← Nat.mul_div_cancel' hdu]; exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
          exact hp.not_isUnit (huq.2 p hp_sq)
        have htot_mul : (Nat.totient u : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (u / d) : ℝ) := by
          have : Nat.totient u = Nat.totient d * Nat.totient (u / d) := by
            rw [← Nat.totient_mul hcop_du, Nat.mul_div_cancel' hdu]
          exact_mod_cast this
        have hsq_div : Squarefree (u / d) := huq.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hdu)
        have hμ_abs : |(ArithmeticFunction.moebius (u / d) : ℝ)| = (ArithmeticFunction.moebius (u / d) : ℝ) ^ 2 := moebius_abs_eq_sq_of_squarefree hsq_div
        rw [abs_div, abs_mul, abs_of_pos hd_tot_pos, abs_of_nonneg (sq_nonneg ((Nat.totient u : ℝ))), hμ_abs, htot_mul, mul_pow]
        field_simp [hd_tot_pos.ne']
      calc |∑ u ∈ S_rest, (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2|
          ≤ ∑ u ∈ S_rest, |(ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (1 / (Nat.totient d : ℝ)) * ∑ u ∈ S_rest,
              ((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
        _ ≤ (1 / (Nat.totient d : ℝ)) * (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            let T_odd := ((Finset.Icc 1 q).filter (fun m => m % 2 = 1)).erase 1
            have hinj : ∑ u ∈ S_rest, ((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2 ≤
                ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
              calc ∑ u ∈ S_rest, ((ArithmeticFunction.moebius (u / d) : ℝ) ^ 2) / (Nat.totient (u / d) : ℝ) ^ 2
                  = ∑ m ∈ S_rest.image (fun u => u / d), ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    symm; refine Finset.sum_image fun a ha b hb hab => ?_
                    have ha_d : d ∣ a := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2 ▸ Nat.gcd_dvd_left a n
                    have hb_d : d ∣ b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2 ▸ Nat.gcd_dvd_left b n
                    rw [← Nat.mul_div_cancel' ha_d, ← Nat.mul_div_cancel' hb_d, hab]
                _ ≤ ∑ m ∈ T_odd, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
                    have hne_d : u ≠ d := Finset.ne_of_mem_erase hu
                    have huf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)
                    have huU := Finset.mem_filter.mp huf.1
                    have huq := Finset.mem_filter.mp huU.1
                    have hu_le : u ≤ q := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp huq.1).1
                    have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp huq.1).1 (by omega)
                    have hdu : d ∣ u := huf.2 ▸ Nat.gcd_dvd_left u n
                    have hdiv_ge2 : 2 ≤ u / d := by
                      have hpos := Nat.div_pos (Nat.le_of_dvd hu1 hdu) hd1
                      by_contra hlt; have h1 : u / d = 1 := by omega
                      exact hne_d (by have := Nat.mul_div_cancel' hdu; rw [h1, mul_one] at this; exact this.symm)
                    have hdiv_odd : (u / d) % 2 = 1 := by
                      by_contra hne; have h2d : 2 ∣ u / d := Nat.dvd_of_mod_eq_zero (by omega)
                      have h2u : 2 ∣ u := h2d.trans (Nat.div_dvd_of_dvd hdu)
                      have := huU.2; omega
                    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.div_le_self u d).trans hu_le⟩, hdiv_odd⟩⟩
            have h1_in : 1 ∈ (Finset.Icc 1 q).filter (fun m => m % 2 = 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by norm_num⟩
            have htot_32 := sum_odd_mu_sq_div_totient_sq_lt q
            rw [← Finset.add_sum_erase _ _ h1_in] at htot_32
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, Nat.totient_one,
              Nat.cast_one, div_one] at htot_32
            linarith
        _ = (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by ring
    have h1 := (abs_le.mp hrest_bd).1
    linarith only [h1, show (1 : ℝ) / (Nat.totient d : ℝ) - (1 / 2 : ℝ) / (Nat.totient d : ℝ) = (1 / 2 : ℝ) / (Nat.totient d : ℝ) by ring]
  have hnn : ∀ d ∈ Dset, 0 ≤ ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
      (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := fun d hd => by
    have : 0 ≤ (1 / 2 : ℝ) / (Nat.totient d : ℝ) := by positivity
    linarith [hinner_ge d hd]
  have hhalf : (1 / 2 : ℝ) ≤ ∑ d ∈ Dset, ∑ u ∈ U_odd.filter (fun u => Nat.gcd u n = d),
      (ArithmeticFunction.moebius (u / d) : ℝ) * (Nat.totient d : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) / (Nat.totient 1 : ℝ) := by simp
      _ ≤ _ := (hinner_ge 1 h1D).trans (Finset.single_le_sum hnn h1D)
  linarith


lemma sum_mu_sq_div_totient_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
      12 * Real.log (M : ℝ) := by

  have hratio : ∀ m : ℕ, Squarefree m →
      ((m : ℝ) / (Nat.totient m : ℝ)) =
        ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
    intro m hm
    have h1 := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hm.ne_zero).ne'
    have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
      rw [Nat.cast_prod]
    have htot_prod : (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      rw [h1, Finsupp.prod, Nat.support_factorization]; push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpf := Nat.mem_primeFactors.mp hp
      have he1 : m.factorization p = 1 := by
        have hpos := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
        have hle1 : m.factorization p ≤ 1 := by
          by_contra hgt
          have hd2 : p ^ 2 ∣ m := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
          exact hpf.1.not_isUnit (hm p (by simpa [sq] using hd2))
        omega
      simp [he1, Nat.cast_sub hpf.1.one_le]
    rw [hm_prod, htot_prod, ← Finset.prod_div_distrib]
    have hstep : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hstep, Finset.prod_one_add]
    symm
    refine Finset.sum_bij (fun d _ => d.primeFactors)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hm.ne_zero))
      (fun a ha b hb hab => ?_)
      (fun s hs => ⟨∏ p ∈ s, p, ?_, ?_⟩)
      (fun d hd => ?_)
    · have ha_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp ha).1
      have hb_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp hb).1
      rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
    · have hs_sub := Finset.mem_powerset.mp hs
      have hdvd : (∏ p ∈ s, p) ∣ m := by
        rw [← Nat.prod_primeFactors_of_squarefree hm]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
      exact Nat.mem_divisors.mpr ⟨hdvd, hm.ne_zero⟩
    · have hs_sub := Finset.mem_powerset.mp hs
      exact Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (hs_sub hp)).1)
    · have hd_sq := hm.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
      have hμ : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hd_sq
      have hd_tot : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        have h1' := Nat.totient_eq_prod_factorization (Nat.pos_of_ne_zero hd_sq.ne_zero).ne'
        rw [h1', Finsupp.prod, Nat.support_factorization]; push_cast
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpf := Nat.mem_primeFactors.mp hp
        have he1 : d.factorization p = 1 := by
          have hpos := Nat.Prime.factorization_pos_of_dvd hpf.1 hpf.2.2 hpf.2.1
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have hd2 : p ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization hpf.1 hpf.2.2).mpr (by omega)
            exact hpf.1.not_isUnit (hd_sq p (by simpa [sq] using hd2))
          omega
        simp [he1, Nat.cast_sub hpf.1.one_le]
      rw [hμ, hd_tot, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm

  have hswap :
      ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ))) *
      (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) := by
    have h1 :
        ∑ m ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((m : ℝ) * (Nat.totient d : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      by_cases hsq : Squarefree m
      · have hμ : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
        rw [hμ]
        have hr := hratio m hsq
        have hdiv : 1 / (Nat.totient m : ℝ) = (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) := by
          field_simp [hmpos.ne']
        rw [hdiv, hr, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun d _ => by ring)
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        exact Finset.sum_nonneg fun _ _ => by positivity
    refine h1.trans ?_

    have h2 :
        (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((m : ℝ) * (Nat.totient d : ℝ))) ≤
        ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (((d * k : ℕ) : ℝ) * (Nat.totient d : ℝ)) := by
      rw [Finset.sum_sigma', ← Finset.sum_product']
      let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
      have hterm_eq : ∀ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
          ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / ((p.1 : ℝ) * (Nat.totient p.2 : ℝ)) =
          ((ArithmeticFunction.moebius (f p).1 : ℝ) ^ 2) / ((((f p).1 * (f p).2 : ℕ) : ℝ) * (Nat.totient (f p).1 : ℝ)) := by
        intro p hp
        have hdm := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
        dsimp only [f]; rw [Nat.mul_div_cancel' hdm]
      calc ∑ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
            ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / ((p.1 : ℝ) * (Nat.totient p.2 : ℝ))
          = ∑ p ∈ (Finset.Icc 1 M).sigma Nat.divisors,
            ((ArithmeticFunction.moebius (f p).1 : ℝ) ^ 2) / ((((f p).1 * (f p).2 : ℕ) : ℝ) * (Nat.totient (f p).1 : ℝ)) :=
              Finset.sum_congr rfl hterm_eq
        _ = ∑ q ∈ ((Finset.Icc 1 M).sigma Nat.divisors).image f,
            ((ArithmeticFunction.moebius q.1 : ℝ) ^ 2) / (((q.1 * q.2 : ℕ) : ℝ) * (Nat.totient q.1 : ℝ)) := by
              symm; refine Finset.sum_image fun a ha b hb hab => ?_
              have hda := (Nat.mem_divisors.mp (Finset.mem_sigma.mp ha).2).1
              have hdb := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hb).2).1
              have hpair : a.2 = b.2 ∧ a.1 / a.2 = b.1 / b.2 := Prod.mk.inj hab
              have h1eq : a.1 = b.1 := by rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hpair.2, hpair.1]
              exact Sigma.ext h1eq (heq_of_eq hpair.1)
        _ ≤ ∑ q ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius q.1 : ℝ) ^ 2) / (((q.1 * q.2 : ℕ) : ℝ) * (Nat.totient q.1 : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              have hp1 := Finset.mem_sigma.mp hp
              have hmI := Finset.mem_Icc.mp hp1.1
              have hdm := (Nat.mem_divisors.mp hp1.2).1
              have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdm hmI.1
              have hk1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hmI.1 hdm) hd1
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hmI.1 hdm).trans hmI.2⟩,
                Finset.mem_Icc.mpr ⟨hk1, (Nat.div_le_self p.1 p.2).trans hmI.2⟩⟩
    refine h2.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring

  have hd_sum : ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 3 := by
    have hle_phi : ∀ d ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        if d % 2 = 1 then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ^ 2
        else if (d / 2) % 2 = 1 then
          (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
        else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have htot_le : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      split_ifs with hodd hhalf
      · rw [sq (Nat.totient d : ℝ)]
        exact div_le_div_of_nonneg_left (sq_nonneg ((ArithmeticFunction.moebius d : ℝ))) (mul_pos htot_pos htot_pos) (mul_le_mul_of_nonneg_right htot_le htot_pos.le)
      · by_cases hsq : Squarefree d
        · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          have hcop2 : Nat.Coprime 2 (d / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
            Nat.prime_two.not_isUnit (hsq 2 (by rw [← Nat.mul_div_cancel' h2d]; exact mul_dvd_mul_left 2 h2))
          have htot2 : Nat.totient 2 = 1 := by decide
          have htot_eq : Nat.totient d = Nat.totient (d / 2) := by
            conv_lhs => rw [← Nat.mul_div_cancel' h2d]
            rw [Nat.totient_mul hcop2, htot2, one_mul]
          have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h2d).symm
          have hsq2 : Squarefree (d / 2) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2d)
          have hμ1 : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq
          have hμ2 : (ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hsq2
          rw [hμ1, hμ2, htot_eq, hd_eq]
          have htot2_le : (Nat.totient (d / 2) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
          have htot2_pos : (0 : ℝ) < (Nat.totient (d / 2) : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 h2d) (by norm_num))
          rw [show (1 / 2 : ℝ) * (1 / (Nat.totient (d / 2) : ℝ) ^ 2) = 1 / (2 * (Nat.totient (d / 2) : ℝ) ^ 2) by ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith only [htot2_le, htot2_pos])
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp; positivity
      · have hnot_sq : ¬ Squarefree d := by
          intro hsq
          have h4 : 4 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          exact Nat.prime_two.not_isUnit (hsq 2 (by simpa using h4))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
    refine (Finset.sum_le_sum hle_phi).trans ?_
    rw [Finset.sum_ite]
    have h1 := sum_odd_mu_sq_div_totient_sq_lt M
    have h2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1),
        (if (d / 2) % 2 = 1 then
          (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
        else 0) ≤ 3 / 4 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      have hinj : ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
          ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2 ≤
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
            ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
        calc ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
              ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2
            = ∑ m ∈ (((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1)).image (fun d => d / 2),
              ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                symm; refine Finset.sum_image fun a ha b hb hab => ?_
                have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
                omega
          _ ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
              ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
                have h1' := Finset.mem_filter.mp hd
                have h2' := Finset.mem_filter.mp h1'.1
                have h3' := Finset.mem_Icc.mp h2'.1
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1'.2⟩
      linarith [h1, hinj]
    linarith

  have hharm : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 4 * Real.log (M : ℝ) := by
    have hle : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have h1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Nat.cast_one, div_one]
      have hpt : ∀ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hkR2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hkm1]
        have hlog := Real.add_one_le_exp (-(1 / (k : ℝ)))
        have hinv : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkpos.ne']
        have h2 : ((k : ℝ) - 1) / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by linarith
        have h3 := Real.log_le_log (div_pos hkm1_pos hkpos) h2
        rw [Real.log_exp, Real.log_div hkm1_pos.ne' hkpos.ne'] at h3
        linarith
      have htele : ∑ k ∈ Finset.Icc 2 M, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log (M : ℝ) := by
        clear hpt hswap hd_sum hratio h1
        induction M, hM using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
      linarith [Finset.sum_le_sum hpt, htele]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)
      linarith [Real.log_two_gt_d9]
    linarith
  calc _ ≤ 3 * (4 * Real.log (M : ℝ)) :=
        hswap.trans (mul_le_mul hd_sum hharm (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
    _ = 12 * Real.log (M : ℝ) := by ring

end SingleN2sMain
end
end Reused1

section Reused2
open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain


lemma sum_mu_sq_div_mul_totient_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 3 := by
  have hle_phi : ∀ d ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
      if d % 2 = 1 then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ^ 2
      else if (d / 2) % 2 = 1 then
        (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
      else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have htot_le : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    split_ifs with hodd hhalf
    · rw [sq (Nat.totient d : ℝ)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos htot_pos htot_pos) (mul_le_mul_of_nonneg_right htot_le htot_pos.le)
    · by_cases hsq : Squarefree d
      · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        have hcop2 : Nat.Coprime 2 (d / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          Nat.prime_two.not_isUnit (hsq 2 (by rw [← Nat.mul_div_cancel' h2d]; exact mul_dvd_mul_left 2 h2))
        have htot2 : Nat.totient 2 = 1 := by decide
        have htot_eq : Nat.totient d = Nat.totient (d / 2) := by
          conv_lhs => rw [← Nat.mul_div_cancel' h2d]
          rw [Nat.totient_mul hcop2, htot2, one_mul]
        have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h2d).symm
        have hsq2 : Squarefree (d / 2) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2d)
        have hμ1 : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
          have h := ArithmeticFunction.moebius_apply_of_squarefree hsq
          rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hμ2 : (ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2 = 1 := by
          have h := ArithmeticFunction.moebius_apply_of_squarefree hsq2
          rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        rw [hμ1, hμ2, htot_eq, hd_eq]
        have htot2_le : (Nat.totient (d / 2) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
        have htot2_pos : (0 : ℝ) < (Nat.totient (d / 2) : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 h2d) (by norm_num))
        rw [show (1 / 2 : ℝ) * (1 / (Nat.totient (d / 2) : ℝ) ^ 2) = 1 / (2 * (Nat.totient (d / 2) : ℝ) ^ 2) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [htot2_le, htot2_pos])
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp; positivity
    · have hnot_sq : ¬ Squarefree d := by
        intro hsq
        have h4 : 4 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        exact Nat.prime_two.not_isUnit (hsq 2 (by simpa using h4))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
  refine (Finset.sum_le_sum hle_phi).trans ?_
  rw [Finset.sum_ite]
  have h1 := sum_odd_mu_sq_div_totient_sq_lt M
  have h2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1),
      (if (d / 2) % 2 = 1 then
        (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
      else 0) ≤ 3 / 4 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    have hinj : ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
        ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2 ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
          ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
      calc _ = ∑ m ∈ (((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1)).image (fun d => d / 2),
            ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
              symm; refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
              have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
              omega
        _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
              have h1' := Finset.mem_filter.mp hd
              have h2' := Finset.mem_filter.mp h1'.1
              have h3' := Finset.mem_Icc.mp h2'.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1'.2⟩
    linarith [h1, hinj]
  linarith


lemma squarefree_div_totient_eq_sum {m : ℕ} (hm : Squarefree m) :
    (m : ℝ) / (Nat.totient m : ℝ) =
      ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
  have h1 : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hm).symm
  have h2 : (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have hprod : Nat.totient m = ∏ p ∈ m.primeFactors, (p - 1) := by
      have hm_eq := (Nat.prod_primeFactors_of_squarefree hm).symm
      have htot_prod : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
          Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hpr
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hpp : Nat.Prime p := hpr p (Finset.mem_insert_self p s)
          have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hpp (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))
          rw [Nat.totient_mul hcop, Nat.totient_prime hpp, ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]
      conv_lhs => rw [hm_eq]
      exact htot_prod m.primeFactors fun p hp => (Nat.mem_primeFactors.mp hp).1
    rw [hprod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
  rw [h1, h2, ← Finset.prod_div_distrib]
  have hstep : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [hstep, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_) (fun d hd => ?_) (fun s hs => ?_)
  · have hsub : s ⊆ m.primeFactors := Finset.mem_powerset.mp hs
    have hdvd : (∏ p ∈ s, p) ∣ m := by
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      exact Finset.prod_dvd_prod_of_subset s m.primeFactors id hsub
    exact Nat.mem_divisors.mpr ⟨hdvd, hm.ne_zero⟩
  · have hsub1 := Finset.mem_powerset.mp hs₁
    have hsub2 := Finset.mem_powerset.mp hs₂
    ext p; constructor <;> intro hp
    · have hpp := (Nat.mem_primeFactors.mp (hsub1 hp)).1
      have hdvd : p ∣ ∏ q ∈ s₂, q := heq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp := (Nat.mem_primeFactors.mp (hsub2 hq)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
    · have hpp := (Nat.mem_primeFactors.mp (hsub2 hp)).1
      have hdvd : p ∣ ∏ q ∈ s₁, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp := (Nat.mem_primeFactors.mp (hsub1 hq)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
  · have hdm := (Nat.mem_divisors.mp hd).1
    have hsqd : Squarefree d := hm.squarefree_of_dvd hdm
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdm hm.ne_zero),
      Nat.prod_primeFactors_of_squarefree hsqd⟩
  · have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1
    have hsq : Squarefree (∏ p ∈ s, p) := hm.squarefree_of_dvd (by
      rw [← Nat.prod_primeFactors_of_squarefree hm]; exact Finset.prod_dvd_prod_of_subset s m.primeFactors id hsub)
    have hμ : (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) ^ 2 = 1 := by
      have h := ArithmeticFunction.moebius_apply_of_squarefree hsq
      rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have htot_s : (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
      have htot_prod : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
          Nat.totient (∏ p ∈ t, p) = ∏ p ∈ t, (p - 1) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert p t hp ih =>
          intro hpt
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hpp : Nat.Prime p := hpt p (Finset.mem_insert_self p t)
          have hcop : Nat.Coprime p (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hpp (hpt q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))
          rw [Nat.totient_mul hcop, Nat.totient_prime hpp, ih fun q hq => hpt q (Finset.mem_insert_of_mem hq)]
      rw [htot_prod s hpr, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hpr p hp).one_le, Nat.cast_one]
    rw [hμ, htot_s, Finset.prod_div_distrib, Finset.prod_const_one]


lemma sum_mu_sq_mul_self_div_totient_le (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ) ≤
      3 * (M : ℝ) := by
  have h1 :
      ∑ r ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hsq : Squarefree r
    · have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_apply_of_squarefree hsq
        rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [hμ, one_mul, squarefree_div_totient_eq_sum hsq]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact Finset.sum_nonneg fun _ _ => by positivity
  have h2 :
      ∑ r ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ≤
      (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) := by
    have hrewrite :
        ∑ r ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun r => d ∣ r)).card : ℝ) *
          (((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ)) := by
      have hstep : ∀ r ∈ Finset.Icc 1 M,
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) =
          ∑ d ∈ Finset.Icc 1 M, if d ∣ r then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) else 0 := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrM : r ≤ M := (Finset.mem_Icc.mp hr).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdr, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdr hr1, (Nat.le_of_dvd hr1 hdr).trans hrM⟩, hdr⟩
        · rintro ⟨_, hdr⟩; exact ⟨hdr, by omega⟩
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hcard : ((Finset.Icc 1 M).filter (fun r => d ∣ r)).card ≤ M / d := by
      have hinj : ((Finset.Icc 1 M).filter (fun r => d ∣ r)).card =
          (((Finset.Icc 1 M).filter (fun r => d ∣ r)).image (fun r => r / d)).card := by
        symm; refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
        have hda := (Finset.mem_filter.mp ha).2
        have hdb := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
      rw [hinj]
      refine (Finset.card_le_card (t := Finset.Icc 1 (M / d)) fun k hk => ?_).trans (by simp [Nat.card_Icc])
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hrf := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp hrf.1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hrI.1 hrf.2) hd1, Nat.div_le_div_right hrI.2⟩
    have hcardR : (((Finset.Icc 1 M).filter (fun r => d ∣ r)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
      have h1' : (((Finset.Icc 1 M).filter (fun r => d ∣ r)).card : ℝ) ≤ ((M / d : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2' : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self M d
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcardR (show (0 : ℝ) ≤ ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) by positivity)
    calc _ ≤ (M : ℝ) / (d : ℝ) * (((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ)) := hmul
      _ = (M : ℝ) * (((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ))) := by ring
  exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left (sum_mu_sq_div_mul_totient_le M) (Nat.cast_nonneg M)).trans_eq (by ring))


def fareyArcsAux (leftMed : ℝ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℝ × ℝ)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
      let rightMed : ℝ := ((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)
      (x.1, x.2, leftMed, rightMed) :: fareyArcsAux rightMed (y :: rest)


def fareyArcs (Q : ℕ) : List (ℕ × ℕ × ℝ × ℝ) :=
  fareyArcsAux (-(1 / ((Q : ℝ) + 1))) (fareyList Q)


lemma integral_eq_list_sum_of_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) :
    ∀ (arcs : List (ℕ × ℕ × ℝ × ℝ)) (a b : ℝ),
      (∀ t ∈ arcs, IntervalIntegrable f volume t.2.2.1 t.2.2.2) →
      arcs ≠ [] →
      (∀ t, arcs.head? = some t → t.2.2.1 = a) →
      (∀ t, arcs.getLast? = some t → t.2.2.2 = b) →
      arcs.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) →
      ∫ α in a..b, f α = (arcs.map fun t => ∫ α in t.2.2.1..t.2.2.2, f α).sum := by
  intro arcs
  induction arcs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons t ts ih =>
    intro a b hint _ hhead hlast hchain
    have ha : t.2.2.1 = a := hhead t rfl
    cases ts with
    | nil =>
      have hb : t.2.2.2 = b := hlast t rfl
      simp [ha, hb]
    | cons t' rest =>
      have hrel := List.isChain_cons_cons.mp hchain
      have hlast' : ∀ u, (t' :: rest).getLast? = some u → u.2.2.2 = b := fun u hu =>
        hlast u (by rwa [List.getLast?_cons_cons])
      have hrec := ih t.2.2.2 b (fun u hu => hint u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _)
        (fun u hu => by simp at hu; subst hu; exact hrel.1.symm) hlast' hrel.2
      have hint_rest : IntervalIntegrable f volume t.2.2.2 b := by

        clear hrec ih
        suffices ∀ (xs : List (ℕ × ℕ × ℝ × ℝ)) (x y : ℝ),
            (∀ u ∈ xs, IntervalIntegrable f volume u.2.2.1 u.2.2.2) →
            xs ≠ [] → (∀ u, xs.head? = some u → u.2.2.1 = x) →
            (∀ u, xs.getLast? = some u → u.2.2.2 = y) →
            xs.IsChain (fun u₁ u₂ => u₁.2.2.2 = u₂.2.2.1) →
            IntervalIntegrable f volume x y from
          this (t' :: rest) t.2.2.2 b (fun u hu => hint u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _)
            (fun u hu => by simp at hu; subst hu; exact hrel.1.symm) hlast' hrel.2
        intro xs
        induction xs with
        | nil => intro _ _ _ hne; exact absurd rfl hne
        | cons u us ihu =>
          intro x y hu_int _ hu_h hu_l hu_c
          have hx : u.2.2.1 = x := hu_h u rfl
          cases us with
          | nil =>
            have hy : u.2.2.2 = y := hu_l u rfl
            rw [← hx, ← hy]; exact hu_int u List.mem_cons_self
          | cons v vs =>
            have hrc := List.isChain_cons_cons.mp hu_c
            have h1 : IntervalIntegrable f volume x u.2.2.2 := by rw [← hx]; exact hu_int u List.mem_cons_self
            have h2 := ihu u.2.2.2 y (fun w hw => hu_int w (List.mem_cons_of_mem _ hw)) (List.cons_ne_nil _ _)
              (fun w hw => by simp at hw; subst hw; exact hrc.1.symm)
              (fun w hw => hu_l w (by rwa [List.getLast?_cons_cons])) hrc.2
            exact h1.trans h2
      have h1 : IntervalIntegrable f volume a t.2.2.2 := by rw [← ha]; exact hint t List.mem_cons_self
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 hint_rest, hrec, ← ha]
      simp


structure FareyArcsProps (Q : ℕ) : Prop where
  nonempty : fareyArcs Q ≠ []
  head_left : ∀ t, (fareyArcs Q).head? = some t → t.2.2.1 = -(1 / ((Q : ℝ) + 1))
  last_right : ∀ t, (fareyArcs Q).getLast? = some t → t.2.2.2 = 1 - 1 / ((Q : ℝ) + 1)
  chain : (fareyArcs Q).IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1)
  valid : ∀ t ∈ fareyArcs Q,
    1 ≤ t.2.1 ∧ t.2.1 ≤ Q ∧ t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
    1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ∧
    (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
    1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ∧
    t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
    -(1 / ((Q : ℝ) + 1)) ≤ t.2.2.1 ∧ t.2.2.2 ≤ 1 - 1 / ((Q : ℝ) + 1)
  nodup_cr : ((fareyArcs Q).map fun t => (t.1, t.2.1)).Nodup
  mem_cr : ∀ c r : ℕ, (c, r) ∈ (fareyArcs Q).map (fun t => (t.1, t.2.1)) ↔
    1 ≤ r ∧ r ≤ Q ∧ c < r ∧ Nat.Coprime c r

private lemma fareyArcsAux_chain (L : List (ℕ × ℕ)) (a : ℝ) :
    (fareyArcsAux a L).IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) := by
  induction L generalizing a with
  | nil => simp [fareyArcsAux]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fareyArcsAux]
    | cons y rest =>
      cases rest with
      | nil => simp [fareyArcsAux]
      | cons z rest' =>
        dsimp only [fareyArcsAux]
        rw [List.isChain_cons_cons]
        exact ⟨rfl, ih _⟩

private lemma fareyArcsAux_map_cr (L : List (ℕ × ℕ)) (a : ℝ) :
    (fareyArcsAux a L).map (fun t => (t.1, t.2.1)) = L.dropLast := by
  induction L generalizing a with
  | nil => simp [fareyArcsAux]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fareyArcsAux]
    | cons y rest =>
      simp only [fareyArcsAux, List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest)]
      rw [ih]

private lemma fareyArcsAux_last_right {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ),
      L.getLast? = some (1, 1) →
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      ∀ t, (fareyArcsAux a L).getLast? = some t → t.2.2.2 = 1 - 1 / ((Q : ℝ) + 1) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
  | cons x xs ih =>
    cases xs with
    | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
    | cons y rest =>
      intro a hlast hval hadj t ht
      have hrel := List.isChain_cons_cons.mp hadj
      cases rest with
      | nil =>
        have hy : y = (1, 1) := by simp at hlast; exact hlast
        subst hy
        have hx := hval x List.mem_cons_self
        have hxy := hrel.1
        have hx2 : x.2 = Q := by simp at hxy; omega
        have hx1 : x.1 = Q - 1 := by simp at hxy; omega
        simp only [fareyArcsAux, List.getLast?_singleton, Option.some.injEq] at ht
        subst ht
        dsimp only
        rw [hx1, hx2, Nat.sub_add_cancel hQ]
        push_cast
        have hQ1 : (Q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hQ1]; ring
      | cons z rest' =>
        have ht' : (fareyArcsAux (((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)) (y :: z :: rest')).getLast? = some t := by
          dsimp only [fareyArcsAux] at ht
          rwa [List.getLast?_cons_cons] at ht
        exact ih _ (by rwa [List.getLast?_cons_cons] at hlast)
          (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hrel.2 t ht'

private lemma fareyArcsAux_valid_step {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ),
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      (∀ x xs, L = x :: xs →
        1 / (2 * (x.2 : ℝ) * (Q : ℝ)) ≤ (x.1 : ℝ) / (x.2 : ℝ) - a ∧
        (x.1 : ℝ) / (x.2 : ℝ) - a ≤ 1 / ((x.2 : ℝ) * (Q : ℝ)) ∧
        -(1 / ((Q : ℝ) + 1)) ≤ a) →
      ∀ t ∈ fareyArcsAux a L,
        1 ≤ t.2.1 ∧ t.2.1 ≤ Q ∧ t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
        1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ∧
        (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
        1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ∧
        t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
        -(1 / ((Q : ℝ) + 1)) ≤ t.2.2.1 ∧ t.2.2.2 ≤ 1 - 1 / ((Q : ℝ) + 1) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
  | cons x xs ih =>
    cases xs with
    | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
    | cons y rest =>
      intro a hval hadj ha t ht
      have hrel := List.isChain_cons_cons.mp hadj
      have hxy := hrel.1
      have hx := hval x List.mem_cons_self
      have hy := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha' := ha x (y :: rest) rfl
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have hx2pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hx.1
      have hy2pos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast hy.1
      have hsum_lo : (Q : ℝ) < (x.2 : ℝ) + (y.2 : ℝ) := by exact_mod_cast hxy.2
      have hsum_hi : (x.2 : ℝ) + (y.2 : ℝ) ≤ 2 * (Q : ℝ) := by
        have h1 : (x.2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hx.2.1
        have h2 : (y.2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hy.2.1
        linarith
      have hdetR : (y.1 : ℝ) * (x.2 : ℝ) - (x.1 : ℝ) * (y.2 : ℝ) = 1 := by
        have h : (y.1 : ℝ) * (x.2 : ℝ) = (x.1 : ℝ) * (y.2 : ℝ) + 1 := by exact_mod_cast hxy.1
        linarith
      let m : ℝ := ((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)
      have hm_diff_x : m - (x.1 : ℝ) / (x.2 : ℝ) = 1 / ((x.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) := by
        dsimp only [m]; push_cast
        rw [div_sub_div _ _ (by positivity) hx2pos.ne', div_eq_div_iff (by positivity) (by positivity)]
        linear_combination ((x.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) * hdetR
      have hm_diff_y : (y.1 : ℝ) / (y.2 : ℝ) - m = 1 / ((y.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) := by
        dsimp only [m]; push_cast
        rw [div_sub_div _ _ hy2pos.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
        linear_combination ((y.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) * hdetR
      have hrm_lo : 1 / (2 * (x.2 : ℝ) * (Q : ℝ)) ≤ m - (x.1 : ℝ) / (x.2 : ℝ) := by
        rw [hm_diff_x]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_hi, hx2pos])
      have hrm_hi : m - (x.1 : ℝ) / (x.2 : ℝ) ≤ 1 / ((x.2 : ℝ) * (Q : ℝ)) := by
        rw [hm_diff_x]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_lo, hx2pos])
      have hlm_lo : 1 / (2 * (y.2 : ℝ) * (Q : ℝ)) ≤ (y.1 : ℝ) / (y.2 : ℝ) - m := by
        rw [hm_diff_y]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_hi, hy2pos])
      have hlm_hi : (y.1 : ℝ) / (y.2 : ℝ) - m ≤ 1 / ((y.2 : ℝ) * (Q : ℝ)) := by
        rw [hm_diff_y]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_lo, hy2pos])
      have hx1lt : x.1 < x.2 := by
        have : x.1 * y.2 + 1 = y.1 * x.2 := hxy.1.symm
        have : y.1 * x.2 ≤ y.2 * x.2 := Nat.mul_le_mul_right x.2 hy.2.2.1
        nlinarith [hy.1]
      have hm_le_top : m ≤ 1 - 1 / ((Q : ℝ) + 1) := by
        dsimp only [m]; push_cast
        rw [show 1 - 1 / ((Q : ℝ) + 1) = (Q : ℝ) / ((Q : ℝ) + 1) by field_simp [show (Q : ℝ) + 1 ≠ 0 by positivity]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        by_cases hy12 : y.1 = y.2
        · have hy2_eq1 : y.2 = 1 := by
            have := hy.2.2.2; rw [hy12, Nat.coprime_self] at this; exact this
          have hy1_eq1 : y.1 = 1 := by omega
          have hx2_eqQ : x.2 = Q := by omega
          have hx1_eq : x.1 = Q - 1 := by
            have h1 : x.1 * y.2 + 1 = y.1 * x.2 := hxy.1.symm
            rw [hy1_eq1, hy2_eq1] at h1
            omega
          have hx1R : (x.1 : ℝ) = (Q : ℝ) - 1 := by rw [hx1_eq, Nat.cast_sub hQ, Nat.cast_one]
          have hx2R : (x.2 : ℝ) = (Q : ℝ) := by exact_mod_cast hx2_eqQ
          have hy1R : (y.1 : ℝ) = 1 := by exact_mod_cast hy1_eq1
          have hy2R : (y.2 : ℝ) = 1 := by exact_mod_cast hy2_eq1
          rw [hx1R, hx2R, hy1R, hy2R]; linarith
        · have hy1lt : y.1 < y.2 := lt_of_le_of_ne hy.2.2.1 hy12
          have hnum2 : (x.1 + y.1 : ℕ) + 2 ≤ x.2 + y.2 := by omega
          have hnum2R : (x.1 : ℝ) + (y.1 : ℝ) + 2 ≤ (x.2 : ℝ) + (y.2 : ℝ) := by
            have : ((x.1 + y.1 : ℕ) : ℝ) + 2 ≤ ((x.2 + y.2 : ℕ) : ℝ) := by exact_mod_cast hnum2
            push_cast at this; linarith
          nlinarith only [hnum2R, hsum_hi, hQpos]
      unfold fareyArcsAux at ht
      rcases List.mem_cons.mp ht with rfl | ht_tail
      · exact ⟨hx.1, hx.2.1, hx1lt, hx.2.2.2, ha'.1, ha'.2.1, hrm_lo, hrm_hi, ha'.2.2, hm_le_top⟩
      · refine ih m (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hrel.2 ?_ t ht_tail
        intro w ws heq
        injection heq with hwy _
        subst hwy
        have hm_ge : -(1 / ((Q : ℝ) + 1)) ≤ m := by
          have : 0 ≤ m := by dsimp only [m]; positivity
          linarith [show (0 : ℝ) < 1 / ((Q : ℝ) + 1) by positivity]
        exact ⟨hlm_lo, hlm_hi, hm_ge⟩

lemma fareyArcs_props {Q : ℕ} (hQ : 1 ≤ Q) : FareyArcsProps Q := by
  have hinv := fareyList_inv Q hQ
  have hL_cons : ∃ y rest, fareyList Q = (0, 1) :: y :: rest := by
    cases h : fareyList Q with
    | nil => have := hinv.head_eq; rw [h] at this; simp at this
    | cons x xs =>
      have hx : x = (0, 1) := by have := hinv.head_eq; rw [h] at this; injection this
      subst hx
      cases xs with
      | nil => have := hinv.last_eq; rw [h] at this; simp at this
      | cons y rest => exact ⟨y, rest, rfl⟩
  obtain ⟨y₀, rest₀, hfl_eq⟩ := hL_cons
  have hnonempty : fareyArcs Q ≠ [] := by unfold fareyArcs; rw [hfl_eq]; simp [fareyArcsAux]
  have hhead : ∀ t, (fareyArcs Q).head? = some t → t.2.2.1 = -(1 / ((Q : ℝ) + 1)) := by
    intro t ht; unfold fareyArcs at ht; rw [hfl_eq] at ht; simp [fareyArcsAux] at ht; subst ht; simp [one_div]
  have hlast : ∀ t, (fareyArcs Q).getLast? = some t → t.2.2.2 = 1 - 1 / ((Q : ℝ) + 1) :=
    fareyArcsAux_last_right hQ (fareyList Q) _ hinv.last_eq hinv.valid hinv.adj
  have hchain := fareyArcsAux_chain (fareyList Q) (-(1 / ((Q : ℝ) + 1)))
  have hvalid : ∀ t ∈ fareyArcs Q,
      1 ≤ t.2.1 ∧ t.2.1 ≤ Q ∧ t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
      1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ∧
      (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
      1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ∧
      t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
      -(1 / ((Q : ℝ) + 1)) ≤ t.2.2.1 ∧ t.2.2.2 ≤ 1 - 1 / ((Q : ℝ) + 1) := by
    refine fareyArcsAux_valid_step hQ (fareyList Q) _ hinv.valid hinv.adj ?_
    intro x xs heq
    rw [hfl_eq] at heq; injection heq with hx0 _
    subst hx0
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    refine ⟨?_, ?_, le_rfl⟩
    · simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, neg_neg, mul_one]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    · simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, neg_neg, one_mul]
      exact div_le_div_of_nonneg_left zero_le_one hQpos (by linarith)

  have hpair_lt : (fareyList Q).Pairwise (fun x y => x.1 * y.2 < y.1 * x.2) := by
    have hchain_lt : (fareyList Q).IsChain (fun x y => x.1 * y.2 < y.1 * x.2) :=
      hinv.adj.imp fun _ _ h => by omega

    have haux : ∀ L : List (ℕ × ℕ),
        (∀ z ∈ L, 1 ≤ z.2) → L.IsChain (fun x y => x.1 * y.2 < y.1 * x.2) →
        L.Pairwise (fun x y => x.1 * y.2 < y.1 * x.2) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hpos hc
        cases xs with
        | nil => simp
        | cons y rest =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨?_, hpw⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hrel.1
          · have hyz : y.1 * z.2 < z.1 * y.2 := (List.pairwise_cons.mp hpw).1 z hzr
            have hy_pos : 1 ≤ y.2 := hpos y (List.mem_cons_of_mem _ List.mem_cons_self)
            have hmul : x.1 * z.2 * y.2 < z.1 * x.2 * y.2 := by
              calc x.1 * z.2 * y.2 = (x.1 * y.2) * z.2 := by ring
                _ < (y.1 * x.2) * z.2 := Nat.mul_lt_mul_of_pos_right hrel.1 (hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzr)))
                _ = (y.1 * z.2) * x.2 := by ring
                _ < (z.1 * y.2) * x.2 := Nat.mul_lt_mul_of_pos_right hyz (hpos x List.mem_cons_self)
                _ = z.1 * x.2 * y.2 := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
    exact haux (fareyList Q) (fun z hz => (hinv.valid z hz).1) hchain_lt
  have hnodup_fl : (fareyList Q).Nodup := hpair_lt.imp fun h heq => by rw [heq] at h; exact lt_irrefl _ h
  have hmap_dl : (fareyArcs Q).map (fun t => (t.1, t.2.1)) = (fareyList Q).dropLast :=
    fareyArcsAux_map_cr (fareyList Q) _
  have hnodup_cr : ((fareyArcs Q).map fun t => (t.1, t.2.1)).Nodup := by
    rw [hmap_dl]
    exact hnodup_fl.sublist (List.dropLast_sublist _)
  have hmem_cr : ∀ c r : ℕ, (c, r) ∈ (fareyArcs Q).map (fun t => (t.1, t.2.1)) ↔
      1 ≤ r ∧ r ≤ Q ∧ c < r ∧ Nat.Coprime c r := by
    intro c r
    constructor
    · intro hm
      obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hm
      have htv := hvalid t ht
      have h1 : t.1 = c := congrArg Prod.fst hteq
      have h2 : t.2.1 = r := congrArg Prod.snd hteq
      rw [← h1, ← h2]
      exact ⟨htv.1, htv.2.1, htv.2.2.1, htv.2.2.2.1⟩
    · rintro ⟨hr1, hrQ, hcr, hcop⟩
      have hmem_fl : (c, r) ∈ fareyList Q := hinv.complete c r hr1 hrQ hcr.le hcop
      have hne_last : (c, r) ≠ (1, 1) := fun heq => by injection heq with hc hr; omega
      have hsplit : fareyList Q = (fareyList Q).dropLast ++ [(1, 1)] := by
        have hne : fareyList Q ≠ [] := by rw [hfl_eq]; simp
        have h1 := List.dropLast_append_getLast hne
        have h2 : (fareyList Q).getLast hne = (1, 1) := by
          have := hinv.last_eq; rw [List.getLast?_eq_some_getLast hne] at this; injection this
        rw [h2] at h1; exact h1.symm
      rw [hmap_dl]
      rw [hsplit, List.mem_append, List.mem_singleton] at hmem_fl
      exact hmem_fl.resolve_right hne_last
  exact ⟨hnonempty, hhead, hlast, hchain, hvalid, hnodup_cr, hmem_cr⟩


def combCoef (q r c j : ℕ) : ℝ :=
  (ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
    (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ)


lemma combCoef_eq_zero_of_not_coprime {q r c : ℕ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hcr : Nat.Coprime c r) (hnc : ¬ Nat.Coprime q r) (j : ℕ) :
    combCoef q r c j = 0 := by
  unfold combCoef
  set g : ℕ := Nat.gcd (c + r * j) (q * r)
  set m : ℕ := (q * r) / g
  have hcop_r : Nat.Coprime (c + r * j) r := by
    rw [mul_comm r j, Nat.coprime_add_mul_right_left]; exact hcr
  have hg_eq : g = Nat.gcd (c + r * j) q := by
    dsimp only [g]
    rw [Nat.gcd_comm, hcop_r.symm.gcd_mul_right_cancel q, Nat.gcd_comm]
  have hg_dvd_q : g ∣ q := hg_eq ▸ Nat.gcd_dvd_right _ q
  have hd_ne1 : Nat.gcd q r ≠ 1 := hnc
  set p : ℕ := (Nat.gcd q r).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hd_ne1
  have hpd : p ∣ Nat.gcd q r := Nat.minFac_dvd _
  have hpq : p ∣ q := hpd.trans (Nat.gcd_dvd_left q r)
  have hpr : p ∣ r := hpd.trans (Nat.gcd_dvd_right q r)
  have hp_ndvd_g : ¬ p ∣ g := by
    intro hpg
    have hpa : p ∣ c + r * j := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ c := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpr j)).mp hpa
    exact hp.not_dvd_one (hcr.gcd_eq_one ▸ Nat.dvd_gcd hpc hpr)
  have hcop_pg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr hp_ndvd_g
  have hp_dvd_qg : p ∣ q / g := by
    have hmul : p ∣ g * (q / g) := by rwa [Nat.mul_div_cancel' hg_dvd_q]
    exact hcop_pg.dvd_of_dvd_mul_left hmul
  have hm_eq : m = (q / g) * r := by
    dsimp only [m]
    exact (Nat.div_mul_right_comm hg_dvd_q r).symm
  have hnot_sq : ¬ Squarefree m := by
    intro hsq
    have hp2 : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul hp_dvd_qg hpr
    exact hp.not_isUnit (hsq p hp2)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp


lemma ramanujanSum_eq_ofReal_re {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    ramanujanSum u n = ((ramanujanSum u n).re : ℂ) := by
  rw [ramanujanSum_eq_moebius_sum hu n]
  have hreal : ∑ d ∈ u.divisors, (if d ∣ n then ((d : ℝ) * (ArithmeticFunction.moebius (u / d) : ℝ) : ℂ) else 0) =
      (((∑ d ∈ u.divisors, if d ∣ n then (d : ℝ) * (ArithmeticFunction.moebius (u / d) : ℝ) else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [hreal, Complex.ofReal_re]


lemma comb_coef_sq_sum_coprime {q r c : ℕ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hqr : Nat.Coprime q r) (hcr : Nat.Coprime c r) :
    ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 =
      ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
        ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
  have hterm : ∀ j : ℕ, (combCoef q r c j) ^ 2 =
      ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
        (((ArithmeticFunction.moebius (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) := by
    intro j
    unfold combCoef
    have hcop_r : Nat.Coprime (c + r * j) r := by rw [mul_comm r j, Nat.coprime_add_mul_right_left]; exact hcr
    have hg_eq : Nat.gcd (c + r * j) (q * r) = Nat.gcd (c + r * j) q := by
      rw [Nat.gcd_comm, hcop_r.symm.gcd_mul_right_cancel q, Nat.gcd_comm]
    have hg_dvd_q : Nat.gcd (c + r * j) q ∣ q := Nat.gcd_dvd_right _ q
    have hm_eq : (q * r) / Nat.gcd (c + r * j) (q * r) = (q / Nat.gcd (c + r * j) q) * r := by
      rw [hg_eq]; exact (Nat.div_mul_right_comm hg_dvd_q r).symm
    have hcop_ur : Nat.Coprime (q / Nat.gcd (c + r * j) q) r :=
      hqr.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_q)
    rw [hm_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ur, Nat.totient_mul hcop_ur]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1

  haveI : NeZero q := ⟨by omega⟩
  have hbij_q :
      ∑ j ∈ Finset.range q, (((ArithmeticFunction.moebius (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) /
        (Nat.totient (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) =
      ∑ b ∈ Finset.range q, (((ArithmeticFunction.moebius (q / Nat.gcd b q) : ℝ) ^ 2) /
        (Nat.totient (q / Nat.gcd b q) : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun j _ => (c + r * j) % q) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))
      (fun j₁ hj₁ j₂ hj₂ hab => ?_) (fun b hb => ?_) (fun j _ => ?_)
    · have h1 : (c + r * j₁ : ZMod q) = (c + r * j₂ : ZMod q) := by
        have := (ZMod.natCast_eq_natCast_iff' (c + r * j₁) (c + r * j₂) q).mpr hab
        simpa using this
      have h2 : (r : ZMod q) * (j₁ : ZMod q) = (r : ZMod q) * (j₂ : ZMod q) := by
        have := sub_eq_zero.mpr h1; simp only [add_sub_add_left_eq_sub] at this; exact sub_eq_zero.mp this
      have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hqr.symm
      have hjZ : (j₁ : ZMod q) = (j₂ : ZMod q) := hu.mul_left_cancel h2
      have := congrArg ZMod.val hjZ
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at this
    · have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hqr.symm
      let jZ : ZMod q := ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * ((b : ZMod q) - (c : ZMod q))
      refine ⟨jZ.val, Finset.mem_range.mpr (ZMod.val_lt jZ), ?_⟩
      have heqZ : ((c + r * jZ.val : ℕ) : ZMod q) = (b : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
        have hmul_u : (r : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          have h1 : ((hu.unit : (ZMod q)ˣ) : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv hu.unit
          rwa [hu.unit_spec] at h1
        rw [← mul_assoc, hmul_u, one_mul, add_sub_cancel]
      have hval := congrArg ZMod.val heqZ
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval
    · have hgcd_mod : Nat.gcd ((c + r * j) % q) q = Nat.gcd (c + r * j) q := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd_mod]
  rw [hbij_q]

  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => q / Nat.gcd b q) (t := q.divisors) (fun b _ =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b q), by omega⟩)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huq : u ∣ q := (Nat.mem_divisors.mp hu).1
  have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos huq hq1
  have hcongr : ∀ b ∈ (Finset.range q).filter (fun b => q / Nat.gcd b q = u),
      (((ArithmeticFunction.moebius (q / Nat.gcd b q) : ℝ) ^ 2) / (Nat.totient (q / Nat.gcd b q) : ℝ) ^ 2) =
      (((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) ^ 2) := fun b hb => by
    rw [(Finset.mem_filter.mp hb).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range q).filter (fun b => q / Nat.gcd b q = u)).card = Nat.totient u := by
    have hbij : ((Finset.range q).filter (fun b => q / Nat.gcd b q = u)).card =
        ((Finset.range u).filter (fun v => Nat.Coprime v u)).card := by
      refine Finset.card_bij (fun b _ => b / (q / u)) (fun b hb => ?_) (fun a ha b hb hab => ?_) (fun v hv => ?_)
      · have hbf := Finset.mem_filter.mp hb
        have hbq := Finset.mem_range.mp hbf.1
        have hgd : Nat.gcd b q = q / u := by
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b q)
          rw [hbf.2] at h1
          have h2 : u * (q / u) = q := Nat.mul_div_cancel' huq
          have : Nat.gcd b q * u = (q / u) * u := by linarith
          exact Nat.eq_of_mul_eq_mul_right hu1 this
        have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq1 huq) hu1
        have hqu_dvd_b : q / u ∣ b := hgd ▸ Nat.gcd_dvd_left b q
        have hlt : b / (q / u) < u := Nat.div_lt_of_lt_mul (by rwa [mul_comm, Nat.mul_div_cancel' huq])
        have hcop_vu : Nat.Coprime (b / (q / u)) u := by
          have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right b hq1) (m := b) (n := q)
          rwa [hgd, Nat.div_div_self huq (by omega)] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop_vu⟩
      · have haf := Finset.mem_filter.mp ha
        have hbf := Finset.mem_filter.mp hb
        have hgd_a : Nat.gcd a q = q / u := by
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q); rw [haf.2] at h1
          have h2 := Nat.mul_div_cancel' huq
          exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
        have hgd_b : Nat.gcd b q = q / u := by
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b q); rw [hbf.2] at h1
          have h2 := Nat.mul_div_cancel' huq
          exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
        have hda : q / u ∣ a := hgd_a ▸ Nat.gcd_dvd_left a q
        have hdb : q / u ∣ b := hgd_b ▸ Nat.gcd_dvd_left b q
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
      · have hvf := Finset.mem_filter.mp hv
        have hvu := Finset.mem_range.mp hvf.1
        have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq1 huq) hu1
        refine ⟨(q / u) * v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Nat.mul_div_cancel_left v hqu_pos⟩
        · calc (q / u) * v < (q / u) * u := Nat.mul_lt_mul_of_pos_left hvu hqu_pos
            _ = q := by rw [mul_comm, Nat.mul_div_cancel' huq]
        · have hgcd : Nat.gcd ((q / u) * v) q = q / u := by
            conv_lhs => arg 2; rw [← Nat.mul_div_cancel' huq, mul_comm u (q / u)]
            rw [Nat.gcd_mul_left, hvf.2.gcd_eq_one, mul_one]
          rw [hgcd, Nat.div_div_self huq (by omega)]
    rw [hbij, Nat.totient_eq_card_coprime]
    refine congrArg Finset.card (by ext v; simp [Nat.coprime_comm])
  rw [hcard]
  have htot_ne : (Nat.totient u : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hu1).ne'
  field_simp [htot_ne]


lemma comb_sing_series_factor {q r c : ℕ} (hq2 : 2 ≤ q) (hr1 : 1 ≤ r)
    (hqr : Nat.Coprime q r) (hcr : Nat.Coprime c r) (n : ℕ) :
    ∃ q' : ℕ, Nat.Coprime q' r ∧ (q * q') % r = 1 % r ∧
      ∑ j ∈ Finset.range q, (((combCoef q r c j) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ))) * (localSingSeries q n : ℂ) := by
  haveI : NeZero r := ⟨by omega⟩
  haveI : NeZero q := ⟨by omega⟩
  have hq1 : 1 ≤ q := by omega

  have hu_qr : IsUnit (q : ZMod r) := (ZMod.isUnit_iff_coprime q r).mpr hqr
  have hu_rq : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hqr.symm
  let q' : ℕ := ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r).val
  let r' : ℕ := ((hu_rq.unit⁻¹ : (ZMod q)ˣ) : ZMod q).val
  have hqq' : (q * q') % r = 1 % r := by
    have hZ : ((q * q' : ℕ) : ZMod r) = (1 : ZMod r) := by
      push_cast; dsimp only [q']; rw [ZMod.natCast_zmod_val]
      have h1 : ((hu_qr.unit : (ZMod r)ˣ) : ZMod r) * ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := Units.mul_inv hu_qr.unit
      rwa [hu_qr.unit_spec] at h1
    have h1 := congrArg ZMod.val hZ
    have hv1 : (1 : ZMod r).val = 1 % r := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [ZMod.val_natCast, hv1] at h1
    exact h1
  have hrr' : (r * r') % q = 1 % q := by
    have hZ : ((r * r' : ℕ) : ZMod q) = (1 : ZMod q) := by
      push_cast; dsimp only [r']; rw [ZMod.natCast_zmod_val]
      have h1 : ((hu_rq.unit : (ZMod q)ˣ) : ZMod q) * ((hu_rq.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv hu_rq.unit
      rwa [hu_rq.unit_spec] at h1
    have h1 := congrArg ZMod.val hZ
    have hv1 : (1 : ZMod q).val = 1 % q := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [ZMod.val_natCast, hv1] at h1
    exact h1
  have hcop_q'r : Nat.Coprime q' r := by
    refine (ZMod.isUnit_iff_coprime q' r).mp ?_
    dsimp only [q']; rw [ZMod.natCast_zmod_val]; exact (hu_qr.unit⁻¹).isUnit
  have hcop_r'q : Nat.Coprime r' q := by
    refine (ZMod.isUnit_iff_coprime r' q).mp ?_
    dsimp only [r']; rw [ZMod.natCast_zmod_val]; exact (hu_rq.unit⁻¹).isUnit
  refine ⟨q', hcop_q'r, hqq', ?_⟩

  have hbez : q * r ∣ (q * q' + r * r' - 1) ∧ 1 ≤ q * q' + r * r' := by
    have h1 : r ∣ q * q' + r * r' - 1 := by
      by_cases hr_eq : r = 1
      · rw [hr_eq]; exact one_dvd _
      · have hmod1 : (q * q') % r = 1 := by rw [hqq', Nat.mod_eq_of_lt (by omega)]
        have hpos : 1 ≤ q * q' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod1; simp at hmod1
        have h1' : r ∣ q * q' - 1 := by
          have h := Nat.mod_add_div (q * q') r; rw [hmod1] at h; exact ⟨q * q' / r, by omega⟩
        have h2' : q * q' + r * r' - 1 = (q * q' - 1) + r * r' := by omega
        rw [h2']; exact dvd_add h1' (dvd_mul_right r r')
    have h2 : q ∣ q * q' + r * r' - 1 := by
      have hmod1 : (r * r') % q = 1 := by rw [hrr', Nat.mod_eq_of_lt (by omega)]
      have hpos : 1 ≤ r * r' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod1; simp at hmod1
      have h1' : q ∣ r * r' - 1 := by
        have h := Nat.mod_add_div (r * r') q; rw [hmod1] at h; exact ⟨r * r' / q, by omega⟩
      have h2' : q * q' + r * r' - 1 = q * q' + (r * r' - 1) := by omega
      rw [h2']; exact dvd_add (dvd_mul_right q q') h1'
    have hpos : 1 ≤ q * q' + r * r' := by
      have hmod1 : (r * r') % q = 1 := by rw [hrr', Nat.mod_eq_of_lt (by omega)]
      have hrr_pos : 1 ≤ r * r' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod1; simp at hmod1
      omega
    exact ⟨hqr.mul_dvd_of_dvd_of_dvd h2 h1, hpos⟩
  obtain ⟨K, hK⟩ := hbez.1
  have hphase : ∀ j : ℕ,
      e (-(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      e (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ))) * e (-(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ))) := by
    intro j
    rw [← e_add]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hmul : (q : ℝ) * (q' : ℝ) + (r : ℝ) * (r' : ℝ) = (q : ℝ) * (r : ℝ) * (K : ℝ) + 1 := by
      have h1 : q * q' + r * r' = q * r * K + 1 := by omega
      have h2 : ((q * q' + r * r' : ℕ) : ℝ) = ((q * r * K + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h2
    set shift : ℤ := ((n * (c + r * j) * K : ℕ) : ℤ) - ((n * j * q' : ℕ) : ℤ)
    have harg : -(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) =
        (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ)) + -(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ))) +
        (shift : ℝ) := by
      dsimp only [shift]; push_cast
      field_simp [hqR, hrR]
      linear_combination ((n : ℝ) * ((c : ℝ) + (r : ℝ) * (j : ℝ))) * hmul
    rw [harg, e_periodic]
  have hcoef_sq : ∀ j : ℕ, (((combCoef q r c j) ^ 2 : ℝ) : ℂ) =
      (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
        ((((ArithmeticFunction.moebius (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro j
    unfold combCoef
    have hcop_r : Nat.Coprime (c + r * j) r := by rw [mul_comm r j, Nat.coprime_add_mul_right_left]; exact hcr
    have hg_eq : Nat.gcd (c + r * j) (q * r) = Nat.gcd (c + r * j) q := by
      rw [Nat.gcd_comm, hcop_r.symm.gcd_mul_right_cancel q, Nat.gcd_comm]
    have hg_r' : Nat.gcd ((c + r * j) * r') q = Nat.gcd (c + r * j) q :=
      hcop_r'q.gcd_mul_right_cancel (c + r * j)
    have hg_dvd_q : Nat.gcd (c + r * j) q ∣ q := Nat.gcd_dvd_right _ q
    have hm_eq : (q * r) / Nat.gcd (c + r * j) (q * r) = (q / Nat.gcd (c + r * j) q) * r := by
      rw [hg_eq]; exact (Nat.div_mul_right_comm hg_dvd_q r).symm
    have hcop_ur : Nat.Coprime (q / Nat.gcd (c + r * j) q) r :=
      hqr.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_q)
    rw [hm_eq, hg_r', ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ur, Nat.totient_mul hcop_ur]
    push_cast; ring
  have hterm_all : ∀ j : ℕ,
      (((combCoef q r c j) ^ 2 : ℝ) : ℂ) * e (-(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      ((((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ)))) *
      (((((ArithmeticFunction.moebius (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ)))) := fun j => by
    rw [hcoef_sq j, hphase j]; ring
  simp_rw [hterm_all, ← Finset.mul_sum]
  congr 1

  have hbij_w :
      ∑ j ∈ Finset.range q,
        (((((ArithmeticFunction.moebius (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2 : ℝ) : ℂ) *
          e (-(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ)))) =
      ∑ w ∈ Finset.range q,
        (((((ArithmeticFunction.moebius (q / Nat.gcd w q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd w q) : ℝ) ^ 2 : ℝ) : ℂ) *
          e (-(((n * w : ℕ) : ℝ) / (q : ℝ)))) := by
    refine Finset.sum_bij (fun j _ => ((c + r * j) * r') % q) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))
      (fun j₁ hj₁ j₂ hj₂ hab => ?_) (fun w hw => ?_) (fun j _ => ?_)
    · have h1 : (((c + r * j₁) * r' : ℕ) : ZMod q) = (((c + r * j₂) * r' : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hab
      have hu1 : IsUnit (r' : ZMod q) := (ZMod.isUnit_iff_coprime r' q).mpr hcop_r'q
      push_cast at h1
      have h2 : (c : ZMod q) + (r : ZMod q) * (j₁ : ZMod q) = (c : ZMod q) + (r : ZMod q) * (j₂ : ZMod q) :=
        hu1.mul_right_cancel h1
      have h3 : (r : ZMod q) * (j₁ : ZMod q) = (r : ZMod q) * (j₂ : ZMod q) := by
        have := sub_eq_zero.mpr h2; simp only [add_sub_add_left_eq_sub] at this; exact sub_eq_zero.mp this
      have hjZ : (j₁ : ZMod q) = (j₂ : ZMod q) := hu_rq.mul_left_cancel h3
      have := congrArg ZMod.val hjZ
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at this
    · let jZ : ZMod q := (w : ZMod q) - (c : ZMod q) * (r' : ZMod q)
      refine ⟨jZ.val, Finset.mem_range.mpr (ZMod.val_lt jZ), ?_⟩
      have hrr'Z : (r : ZMod q) * (r' : ZMod q) = 1 := by
        dsimp only [r']; rw [ZMod.natCast_zmod_val]
        have h1 : ((hu_rq.unit : (ZMod q)ˣ) : ZMod q) * ((hu_rq.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv hu_rq.unit
        rwa [hu_rq.unit_spec] at h1
      have heqZ : (((c + r * jZ.val) * r' : ℕ) : ZMod q) = (w : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
        calc ((c : ZMod q) + (r : ZMod q) * ((w : ZMod q) - (c : ZMod q) * (r' : ZMod q))) * (r' : ZMod q)
            = (c : ZMod q) * (r' : ZMod q) + ((r : ZMod q) * (r' : ZMod q)) * ((w : ZMod q) - (c : ZMod q) * (r' : ZMod q)) := by ring
          _ = (w : ZMod q) := by rw [hrr'Z, one_mul, add_sub_cancel]
      have hval := congrArg ZMod.val heqZ
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hw)] at hval
    · have hgcd_mod : Nat.gcd (((c + r * j) * r') % q) q = Nat.gcd ((c + r * j) * r') q := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd_mod]
      congr 1
      set A : ℕ := (c + r * j) * r'
      have hdiv : (A : ℝ) = ((A % q : ℕ) : ℝ) + (q : ℝ) * ((A / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div A q).symm
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      set sh : ℤ := -((n * (A / q) : ℕ) : ℤ)
      have harg : -(((n * A : ℕ) : ℝ) / (q : ℝ)) =
          -(((n * (A % q) : ℕ) : ℝ) / (q : ℝ)) + (sh : ℝ) := by
        dsimp only [sh]
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul n A, hdiv, Nat.cast_mul n (A % q), Nat.cast_mul n (A / q)]
        field_simp [hqR]; ring
      rw [harg, e_periodic]
  rw [hbij_w]

  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => q / Nat.gcd w q) (t := q.divisors) (fun w _ =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right w q), by omega⟩)]
  unfold localSingSeries
  have hre_sum : (∑ u ∈ q.divisors, (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re =
      ∑ u ∈ q.divisors, ((((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re :=
    Complex.re_sum _ _
  rw [hre_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huq : u ∣ q := (Nat.mem_divisors.mp hu).1
  have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos huq hq1
  have hcongr : ∀ w ∈ (Finset.range q).filter (fun w => q / Nat.gcd w q = u),
      (((((ArithmeticFunction.moebius (q / Nat.gcd w q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd w q) : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((n * w : ℕ) : ℝ) / (q : ℝ)))) =
      (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((n * w : ℕ) : ℝ) / (q : ℝ))) :=
    fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have hram_conj : ∑ w ∈ (Finset.range q).filter (fun w => q / Nat.gcd w q = u), e (-(((n * w : ℕ) : ℝ) / (q : ℝ))) =
      ramanujanSum u n := by
    have hconj_eq : ramanujanSum u n = starRingEnd ℂ (ramanujanSum u n) := by
      rw [ramanujanSum_eq_ofReal_re hu1 n, Complex.conj_ofReal]
    rw [hconj_eq]
    unfold ramanujanSum
    rw [map_sum]
    have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq1 huq) hu1
    refine Finset.sum_bij (fun w _ => if w = 0 then u else w / (q / u)) (fun w hw => ?_)
      (fun a ha b hb hab => ?_) (fun v hv => ?_) (fun w hw => ?_)
    · have hwf := Finset.mem_filter.mp hw
      have hwq := Finset.mem_range.mp hwf.1
      have hgd : Nat.gcd w q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right w q); rw [hwf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      split_ifs with hw0
      · subst hw0; simp only [Nat.gcd_zero_left] at hgd
        have hu_eq : u = 1 := by
          have : q / 1 = q := Nat.div_one q
          have h1 := Nat.mul_div_cancel' huq; rw [← hgd] at h1
          have : u * q = 1 * q := by linarith
          exact Nat.eq_of_mul_eq_mul_right hq1 this
        rw [hu_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
      · have hqu_dvd_w : q / u ∣ w := hgd ▸ Nat.gcd_dvd_left w q
        have hpos : 1 ≤ w / (q / u) := Nat.div_pos (Nat.le_of_dvd (by omega) hqu_dvd_w) hqu_pos
        have hlt : w / (q / u) < u := Nat.div_lt_of_lt_mul (by rwa [mul_comm, Nat.mul_div_cancel' huq])
        have hcop_vu : Nat.Coprime (w / (q / u)) u := by
          have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right w hq1) (m := w) (n := q)
          rwa [hgd, Nat.div_div_self huq (by omega)] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hcop_vu⟩
    · have haf := Finset.mem_filter.mp ha
      have hbf := Finset.mem_filter.mp hb
      have hgd_a : Nat.gcd a q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q); rw [haf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      have hgd_b : Nat.gcd b q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b q); rw [hbf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      have hlt_a : a / (q / u) < u := Nat.div_lt_of_lt_mul (by have := Finset.mem_range.mp haf.1; rwa [mul_comm, Nat.mul_div_cancel' huq])
      have hlt_b : b / (q / u) < u := Nat.div_lt_of_lt_mul (by have := Finset.mem_range.mp hbf.1; rwa [mul_comm, Nat.mul_div_cancel' huq])
      split_ifs at hab with ha0 hb0 hb0
      · omega
      · omega
      · omega
      · have hda : q / u ∣ a := hgd_a ▸ Nat.gcd_dvd_left a q
        have hdb : q / u ∣ b := hgd_b ▸ Nat.gcd_dvd_left b q
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
    · have hvf := Finset.mem_filter.mp hv
      have hvI := Finset.mem_Icc.mp hvf.1
      by_cases hvu : v = u
      · have hv1 : v = 1 := (Nat.coprime_self v).mp (hvu ▸ hvf.2)
        have hu_eq : u = 1 := hvu.symm.trans hv1
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq1, by rw [hu_eq]; simp [Nat.div_self hq1]⟩,
          by simp [hv1, hu_eq]⟩
      · have hvlt : v < u := by omega
        refine ⟨(q / u) * v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · calc (q / u) * v < (q / u) * u := Nat.mul_lt_mul_of_pos_left hvlt hqu_pos
            _ = q := by rw [mul_comm, Nat.mul_div_cancel' huq]
        · have hgcd : Nat.gcd ((q / u) * v) q = q / u := by
            conv_lhs => arg 2; rw [← Nat.mul_div_cancel' huq, mul_comm u (q / u)]
            rw [Nat.gcd_mul_left, hvf.2.gcd_eq_one, mul_one]
          rw [hgcd, Nat.div_div_self huq (by omega)]
        · have hne0 : (q / u) * v ≠ 0 := Nat.mul_ne_zero hqu_pos.ne' (by omega)
          rw [if_neg hne0, Nat.mul_div_cancel_left v hqu_pos]
    · rw [← e_neg]
      have hwf := Finset.mem_filter.mp hw
      have hgd : Nat.gcd w q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right w q); rw [hwf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      have hqu_dvd_w : q / u ∣ w := hgd ▸ Nat.gcd_dvd_left w q
      split_ifs with hw0
      · subst hw0
        have hu_eq : u = 1 := by
          simp only [Nat.gcd_zero_left] at hgd
          have h1 := Nat.mul_div_cancel' huq; rw [← hgd] at h1
          exact Nat.eq_of_mul_eq_mul_right hq1 (by linarith)
        rw [hu_eq]
        simp only [mul_zero, Nat.cast_zero, zero_div, neg_zero, e_zero, Nat.cast_one, div_one, one_mul]
        rw [show -((n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, e_int]
      · congr 1
        have h1 : (q / u) * (w / (q / u)) = w := Nat.mul_div_cancel' hqu_dvd_w
        have h2 : (q / u) * u = q := by rw [mul_comm, Nat.mul_div_cancel' huq]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
        have h1R : ((q / u : ℕ) : ℝ) * ((w / (q / u) : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast h1
        have h2R : ((q / u : ℕ) : ℝ) * (u : ℝ) = (q : ℝ) := by exact_mod_cast h2
        push_cast; field_simp [hqR, huR]; rw [← h1R, ← h2R]; ring
  rw [hram_conj]
  rw [ramanujanSum_eq_ofReal_re hu1 n, ← Complex.ofReal_mul, Complex.ofReal_re]


end SingleN2sMain
end
end Reused2

section Reused3
open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → ℝ → E) (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma intervalIntegrable_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ => (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp h.1, Complex.reCLM.integrable_comp h.2⟩


def P (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t)

lemma continuous_P (X : ℕ) : Continuous (P X) := by
  unfold P
  exact continuous_sum_finset _ _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma P_periodic (X : ℕ) (t : ℝ) (k : ℤ) : P X (t + (k : ℝ)) = P X t := by
  unfold P
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [mul_add, ← Int.cast_natCast n, ← Int.cast_mul, e_periodic]

lemma chebyshev_psi_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤ 6 * (X : ℝ) := by
  have hI : Finset.Icc 1 X = Finset.Ioc 0 ⌊(X : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  change Chebyshev.psi (X : ℝ) ≤ 6 * (X : ℝ)
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [← Real.log_exp 2]
    exact Real.log_le_log (by norm_num) h4
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  nlinarith only [h1, hlog4, hXnn]

lemma exists_prime_power_sum_le :
    ∃ C_pp : ℝ, 0 < C_pp ∧ ∀ X : ℕ,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n ≤
        C_pp * Real.sqrt (X : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun X => ?_⟩
  have hI : Finset.Icc 1 X = Finset.Ioc 0 ⌊(X : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hpsi : Chebyshev.psi (X : ℝ) = ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi; rw [hI]
  have htheta : Chebyshev.theta (X : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    unfold Chebyshev.theta
    rw [← hI]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hsplit : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime _).symm
  have hdiff : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
    rw [hpsi, htheta]; linarith
  rw [hdiff]
  exact (hC (X : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _))

lemma integral_P_sq_le {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (0 : ℝ)..1, ‖P X t‖ ^ 2 ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n
  have hexp : ∀ t : ℝ, ‖P X t‖ ^ 2 =
      (∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)).re := by
    intro t
    have h1 : ((‖P X t‖ ^ 2 : ℝ) : ℂ) = P X t * starRingEnd ℂ (P X t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hre : ‖P X t‖ ^ 2 = (P X t * starRingEnd ℂ (P X t)).re := by rw [← h1, Complex.ofReal_re]
    rw [hre]
    congr 1
    unfold P
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← e_neg]
    have he : e ((n₁ : ℝ) * t) * e (-((n₂ : ℝ) * t)) = e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add]; congr 1; push_cast; ring
    have hw1 : ((tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) = ((w n₁ : ℝ) : ℂ) := rfl
    have hw2 : ((tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) = ((w n₂ : ℝ) : ℂ) := rfl
    rw [hw1, hw2]
    calc (((w n₁ : ℝ) : ℂ) * e ((n₁ : ℝ) * t)) * (((w n₂ : ℝ) : ℂ) * e (-((n₂ : ℝ) * t)))
        = (((w n₁ : ℝ) : ℂ) * ((w n₂ : ℝ) : ℂ)) * (e ((n₁ : ℝ) * t) * e (-((n₂ : ℝ) * t))) := by ring
      _ = ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by rw [← Complex.ofReal_mul, he]
  have hparseval : ∫ t in (0 : ℝ)..1, ‖P X t‖ ^ 2 = ∑ n ∈ Finset.Icc 1 X, (w n) ^ 2 := by
    have hintC : ∀ n₁ n₂ : ℕ, IntervalIntegrable
        (fun t : ℝ => ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := fun n₁ n₂ =>
      (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hsum_int : IntervalIntegrable
        (fun t : ℝ => ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) volume 0 1 :=
      intervalIntegrable_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hintC n₁ n₂
    simp_rw [hexp]
    have hclm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hsum_int
    change ∫ t in (0 : ℝ)..1, Complex.reCLM _ = _
    rw [hclm, intervalIntegral_sum_finset _ _ 0 1 (fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hintC n₁ n₂)]
    have hinner : ∀ n₁ ∈ Finset.Icc 1 X,
        (∫ t in (0 : ℝ)..1, ∑ n₂ ∈ Finset.Icc 1 X,
          ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) = (((w n₁) ^ 2 : ℝ) : ℂ) := by
      intro n₁ hn₁
      rw [intervalIntegral_sum_finset _ _ 0 1 (fun n₂ _ => hintC n₁ n₂)]
      rw [Finset.sum_eq_single n₁]
      · rw [intervalIntegral.integral_const_mul, integral_e_int ((n₁ : ℤ) - (n₁ : ℤ)), sub_self, if_pos rfl]
        simp [sq]
      · intro n₂ _ hne
        rw [intervalIntegral.integral_const_mul, integral_e_int ((n₁ : ℤ) - (n₂ : ℤ)),
          if_neg (sub_ne_zero.mpr (by exact_mod_cast hne.symm)), mul_zero]
      · intro h; exact absurd hn₁ h
    rw [Finset.sum_congr rfl hinner]
    change (∑ n ∈ Finset.Icc 1 X, (((w n) ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Complex.ofReal_re _
  rw [hparseval]
  calc ∑ n ∈ Finset.Icc 1 X, (w n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp only [w]
        rw [mul_pow]
        have h1 : 0 ≤ tentW ((n : ℝ) / (X : ℝ)) := tentW_nonneg _
        have h2 : tentW ((n : ℝ) / (X : ℝ)) ≤ 1 := tentW_le_one _
        have hsq : tentW ((n : ℝ) / (X : ℝ)) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
        nlinarith only [hsq, sq_nonneg (ArithmeticFunction.vonMangoldt n)]
    _ ≤ ∑ n ∈ Finset.Icc 1 X, Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hv : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnX)
        have h3 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        nlinarith only [hv, h3]
    _ = Real.log (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (X : ℝ) * (6 * (X : ℝ)) := mul_le_mul_of_nonneg_left (chebyshev_psi_le X) hlog_nn
    _ = 6 * (X : ℝ) * Real.log (X : ℝ) := by ring

lemma euler_loss_sum_le {X : ℕ} (hX : 100 ≤ X) {m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m),
      ArithmeticFunction.vonMangoldt n ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let S := ((Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m)).filter IsPrimePow
  have hsum_S :
      ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) (fun n hn hns => ?_)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos (Finset.mem_filter.mp hn).2]
    · have hnp : ¬ IsPrimePow n := fun hp => hns (Finset.mem_filter.mpr ⟨hn, hp⟩)
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnp]
  rw [hsum_S]
  let K : ℕ := ⌊3 * Real.log (X : ℝ)⌋₊
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hpow_eq : ∀ n ∈ S, n.minFac ^ (n.factorization n.minFac) = n ∧ Nat.Prime n.minFac ∧
      1 ≤ n.factorization n.minFac := by
    intro n hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (Finset.mem_filter.mp hn).2
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have hmf : (p ^ k).minFac = p := by
      have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
      have hne1 : p ^ k ≠ 1 := by
        have hp2 : 2 ≤ p := hpN.two_le
        have : 2 ^ 1 ≤ p ^ k := (Nat.pow_le_pow_left hp2 1).trans (Nat.pow_le_pow_right (by omega) hk)
        omega
      have hpm : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
      have hdp : (p ^ k).minFac ∣ p := hpm.dvd_of_dvd_pow hdvd
      exact (hpN.eq_one_or_self_of_dvd _ hdp).resolve_left hpm.ne_one
    have hfac : (p ^ k).factorization p = k := by
      rw [Nat.Prime.factorization_pow hpN, Finsupp.single_eq_same]
    rw [hmf, hfac]
    exact ⟨rfl, hpN, hk⟩
  calc ∑ n ∈ S, Real.log (n.minFac : ℝ)
      = ∑ n ∈ S, Real.log ((f n).1 : ℝ) := rfl
    _ = ∑ pk ∈ S.image f, Real.log (pk.1 : ℝ) := by
        symm; refine Finset.sum_image fun a ha b hb hab => ?_
        have h1 := (hpow_eq a ha).1
        have h2 := (hpow_eq b hb).1
        have hpair := Prod.mk.inj hab
        rw [← h1, ← h2, hpair.2, hpair.1]
    _ ≤ ∑ pk ∈ m.primeFactors ×ˢ Finset.Icc 1 K, Real.log (pk.1 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun pk hpk => ?_) (fun pk hpk _ => ?_)
        · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpk
          obtain ⟨heq, hp, hk1⟩ := hpow_eq n hn
          have hnf := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
          have hnle : n ≤ 4 * X := (Finset.mem_Icc.mp hnf.1).2
          have hncop : ¬ Nat.Coprime n m := hnf.2
          have hpm : n.minFac ∣ m := by
            by_contra hnd
            have hcop_p : Nat.Coprime n.minFac m := hp.coprime_iff_not_dvd.mpr hnd
            have hcop_n : Nat.Coprime n m := by rw [← heq]; exact hcop_p.pow_left _
            exact hncop hcop_n
          have hmem_pf : n.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
          have hk_le : n.factorization n.minFac ≤ K := by
            have h2pow : 2 ^ (n.factorization n.minFac) ≤ 4 * X := by
              calc 2 ^ (n.factorization n.minFac) ≤ n.minFac ^ (n.factorization n.minFac) :=
                    Nat.pow_le_pow_left hp.two_le _
                _ = n := heq
                _ ≤ 4 * X := hnle
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by
              have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
              nlinarith only [hX100]
            have h2R : ((2 : ℝ) ^ (n.factorization n.minFac)) ≤ (X : ℝ) ^ 2 := by
              have : ((2 ^ (n.factorization n.minFac) : ℕ) : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by exact_mod_cast h2pow
              push_cast at this; linarith
            have hlog_ineq : (n.factorization n.minFac : ℝ) * Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
              have h := Real.log_le_log (by positivity) h2R
              rwa [Real.log_pow, Real.log_pow] at h
            have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hkR : (n.factorization n.minFac : ℝ) ≤ 3 * Real.log (X : ℝ) := by
              nlinarith only [hlog_ineq, hlog2, Nat.cast_nonneg (α := ℝ) (n.factorization n.minFac)]
            exact Nat.le_floor hkR
          exact Finset.mem_product.mpr ⟨hmem_pf, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩
        · have hp := (Nat.mem_primeFactors.mp (Finset.mem_product.mp hpk).1).1
          exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    _ = (K : ℝ) * ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [← Finset.mul_sum]
    _ ≤ (3 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
        have hK_le : (K : ℝ) ≤ 3 * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hprod_le : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
          have hne0 : ∀ p ∈ m.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
            exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
          rw [← Real.log_prod hne0]
          have hprod_nat : (∏ p ∈ m.primeFactors, (p : ℝ)) = ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hprod_nat]
          have hdvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
          have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
            Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
          have hle_X : (∏ p ∈ m.primeFactors, p) ≤ X := (Nat.le_of_dvd hm1 hdvd).trans hmX
          exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle_X)
        have hsum_nn : 0 ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
        exact mul_le_mul hK_le hprod_le hsum_nn (by positivity)
    _ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (Real.log (X : ℝ))]

private lemma gallagher_orth_e {M : ℕ} (hMpos : (0 : ℝ) < (M : ℝ)) (h : ℝ) (k l : ℤ) :
    ∫ x in (-h)..((M : ℝ) - h), e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))) =
    if k = l then (M : ℂ) else 0 := by
  have hprod : ∀ x : ℝ, e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))) =
      e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * x) := fun x => by
    rw [← e_neg, ← e_add]; congr 1; push_cast; ring
  simp_rw [hprod]
  have heq1 : (M : ℝ) * (-h / (M : ℝ)) = -h := by field_simp [hMpos.ne']
  have heq_fn : ∀ u : ℝ, e (((k - l : ℤ) : ℝ) * u) = e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * ((M : ℝ) * u)) := fun u => by
    congr 1; field_simp [hMpos.ne']
  have hsub_int : ∫ x in (-h)..((M : ℝ) - h), e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * x) =
      (M : ℂ) * ∫ u in (-h / (M : ℝ))..((-h / (M : ℝ)) + 1), e (((k - l : ℤ) : ℝ) * u) := by
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * x))
      (a := -h / (M : ℝ)) (b := (-h / (M : ℝ)) + 1) hMpos.ne'
    have hb : (M : ℝ) * ((-h / (M : ℝ)) + 1) = (M : ℝ) - h := by field_simp [hMpos.ne']; ring
    rw [heq1, hb] at hch
    simp_rw [← heq_fn] at hch
    have hmul := congrArg (fun z : ℂ => (M : ℂ) * z) hch
    rw [Complex.real_smul] at hmul
    have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hcancel : (M : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hM_neC]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  rw [hsub_int]
  have hper : Function.Periodic (fun u : ℝ => e (((k - l : ℤ) : ℝ) * u)) 1 := fun u => by
    dsimp only; rw [mul_add, mul_one, e_periodic]
  rw [hper.intervalIntegral_add_eq (-h / (M : ℝ)) 0, zero_add, integral_e_int (k - l)]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · omega
  · omega
  · rw [mul_zero]

private lemma gallagher_G2_val {M : ℕ} (hMpos : (0 : ℝ) < (M : ℝ)) (h : ℝ) (K : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x in (-h)..((M : ℝ) - h), ‖∑ k ∈ K, c k * e (x * ((k : ℝ) / (M : ℝ)))‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 := by
  let G (x : ℝ) : ℂ := ∑ k ∈ K, c k * e (x * ((k : ℝ) / (M : ℝ)))
  have hexpG : ∀ x : ℝ, ‖G x‖ ^ 2 =
      (∑ k ∈ K, ∑ l ∈ K, (c k * starRingEnd ℂ (c l)) *
        (e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))))).re := fun x => by
    have h1 : ((‖G x‖ ^ 2 : ℝ) : ℂ) = G x * starRingEnd ℂ (G x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show ‖G x‖ ^ 2 = (G x * starRingEnd ℂ (G x)).re by rw [← h1, Complex.ofReal_re]]
    congr 1; dsimp only [G]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  have hint_kl : ∀ k l : ℤ, IntervalIntegrable
      (fun x : ℝ => (c k * starRingEnd ℂ (c l)) *
        (e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ))))))
      volume (-h) ((M : ℝ) - h) := fun k l =>
    (continuous_const.mul ((continuous_e.comp (continuous_id.mul continuous_const)).mul
      (Complex.continuous_conj.comp (continuous_e.comp (continuous_id.mul continuous_const))))).intervalIntegrable _ _
  change ∫ x in (-h)..((M : ℝ) - h), ‖G x‖ ^ 2 = _
  simp_rw [hexpG]
  change ∫ x in (-h)..((M : ℝ) - h), Complex.reCLM _ = _
  rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
    (intervalIntegrable_sum_finset _ _ _ _ fun k _ => intervalIntegrable_sum_finset _ _ _ _ fun l _ => hint_kl k l)]
  rw [intervalIntegral_sum_finset _ _ _ _ (fun k _ => intervalIntegrable_sum_finset _ _ _ _ fun l _ => hint_kl k l)]
  have hinner : ∀ k ∈ K,
      (∫ x in (-h)..((M : ℝ) - h), ∑ l ∈ K, (c k * starRingEnd ℂ (c l)) *
        (e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))))) =
      (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    rw [intervalIntegral_sum_finset _ _ _ _ (fun l _ => hint_kl k l)]
    rw [Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_const_mul, gallagher_orth_e hMpos h k k, if_pos rfl,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro l _ hne
      rw [intervalIntegral.integral_const_mul, gallagher_orth_e hMpos h k l, if_neg hne.symm, mul_zero]
    · intro h'; exact absurd hk h'
  rw [Finset.sum_congr rfl hinner]
  change (∑ k ∈ K, (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _


private lemma gallagher_bessel_step {X : ℕ} (hX : 1 ≤ X) (a : ℕ → ℂ) {h Δ : ℝ}
    (hh : 0 < h) (hΔ : Δ = 1 / (2 * h))
    (hker_ge : ∀ θ : ℝ, |θ| ≤ Δ →
      (2 * h / Real.pi) * ‖∑ n ∈ Finset.Icc 1 X, a n * e ((n : ℝ) * (-θ))‖ ≤
        ‖∫ x in (-h)..(X : ℝ), (∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))‖)
    (M : ℕ) (hM : (X : ℝ) + h ≤ (M : ℝ)) :
    let S (θ : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 X, a n * e ((n : ℝ) * θ)
    let T (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
    let N : ℕ := ⌊(M : ℝ) * Δ⌋₊
    (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 ≤
      (Real.pi / (2 * h)) ^ 2 * ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
  intro S T N
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hXleM : (X : ℝ) ≤ (M : ℝ) - h := by linarith
  have hT_zero_hi : ∀ x : ℝ, (X : ℝ) < x → T x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    rw [if_neg (fun hc => by linarith [hc.1])]
  have hT_int2_M : IntervalIntegrable (fun x : ℝ => ‖T x‖ ^ 2) volume (-h) ((M : ℝ) - h) := by
    have hmeas : Measurable T := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 X, ‖a n‖) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    split_ifs <;> simp
  have hT_ext_L2 : ∫ x in (-h)..((M : ℝ) - h), ‖T x‖ ^ 2 = ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hT_int2_M.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩))))
      (hT_int2_M.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩)) (Set.right_mem_uIcc)))).symm
    rw [hsplit]
    have hzero : ∫ x in (X : ℝ)..((M : ℝ) - h), ‖T x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hXleM]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hT_zero_hi x hx.1, norm_zero, zero_pow two_ne_zero]
    linarith
  have hT_int_M : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => T x * e (-(x * ((k : ℝ) / (M : ℝ))))) volume (-h) ((M : ℝ) - h) := by
    intro k
    have hmeas : Measurable T := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := ∑ n ∈ Finset.Icc 1 X, ‖a n‖)).mono_fun'
      (hmeas.mul (continuous_e.comp (continuous_id.mul continuous_const).neg).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_mul, norm_e, mul_one]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)
  have hT_ext_FT : ∀ k : ℤ,
      ∫ x in (-h)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) =
      ∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) := by
    intro k
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((hT_int_M k).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩))))
      ((hT_int_M k).mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩)) Set.right_mem_uIcc))).symm
    rw [hsplit]
    have hzero : ∫ x in (X : ℝ)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) = 0 := by
      rw [intervalIntegral.integral_of_le hXleM]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hT_zero_hi x hx.1, zero_mul]
    rw [hzero, add_zero]
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let c (k : ℤ) : ℂ := ((1 / (M : ℝ) : ℝ) : ℂ) * ∫ x in (-h)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ))))
  let G (x : ℝ) : ℂ := ∑ k ∈ K, c k * e (x * ((k : ℝ) / (M : ℝ)))
  have hG_cont : Continuous G := continuous_sum_finset _ _ fun k _ =>
    continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))
  have hnn : 0 ≤ ∫ x in (-h)..((M : ℝ) - h), ‖T x - G x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hexp_bessel : ∀ x : ℝ, ‖T x - G x‖ ^ 2 =
      ‖T x‖ ^ 2 - 2 * (T x * starRingEnd ℂ (G x)).re + ‖G x‖ ^ 2 := by
    intro x
    have h1 : ((‖T x - G x‖ ^ 2 : ℝ) : ℂ) = (T x - G x) * starRingEnd ℂ (T x - G x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : (T x - G x) * starRingEnd ℂ (T x - G x) =
        ((‖T x‖ ^ 2 : ℝ) : ℂ) + ((‖G x‖ ^ 2 : ℝ) : ℂ) -
          (T x * starRingEnd ℂ (G x) + starRingEnd ℂ (T x * starRingEnd ℂ (G x))) := by
      have hT : T x * starRingEnd ℂ (T x) = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hG : G x * starRingEnd ℂ (G x) = ((‖G x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hc : starRingEnd ℂ (T x * starRingEnd ℂ (G x)) = G x * starRingEnd ℂ (T x) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [map_sub, hc, ← hT, ← hG]; ring
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.conj_re] at hre
    linarith
  have hcross_C : IntervalIntegrable (fun x : ℝ => T x * starRingEnd ℂ (G x)) volume (-h) ((M : ℝ) - h) := by
    have hsum : ∀ x, T x * starRingEnd ℂ (G x) =
        ∑ k ∈ K, starRingEnd ℂ (c k) * (T x * e (-(x * ((k : ℝ) / (M : ℝ))))) := fun x => by
      dsimp only [G]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, ← e_neg]; ring
    simp_rw [hsum]
    exact intervalIntegrable_sum_finset _ _ _ _ fun k _ => (hT_int_M k).const_mul _
  have hcross_int : IntervalIntegrable (fun x : ℝ => (T x * starRingEnd ℂ (G x)).re) volume (-h) ((M : ℝ) - h) :=
    intervalIntegrable_re hcross_C
  have hG2_int : IntervalIntegrable (fun x : ℝ => ‖G x‖ ^ 2) volume (-h) ((M : ℝ) - h) :=
    (hG_cont.norm.pow 2).intervalIntegrable _ _
  simp_rw [hexp_bessel] at hnn
  rw [intervalIntegral.integral_add (hT_int2_M.sub (hcross_int.const_mul 2)) hG2_int,
    intervalIntegral.integral_sub hT_int2_M (hcross_int.const_mul 2),
    intervalIntegral.integral_const_mul] at hnn
  have hcross_val : ∫ x in (-h)..((M : ℝ) - h), (T x * starRingEnd ℂ (G x)).re =
      (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 := by
    have hsum : ∀ x, T x * starRingEnd ℂ (G x) =
        ∑ k ∈ K, starRingEnd ℂ (c k) * (T x * e (-(x * ((k : ℝ) / (M : ℝ))))) := fun x => by
      dsimp only [G]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, ← e_neg]; ring
    change ∫ x in (-h)..((M : ℝ) - h), Complex.reCLM (T x * starRingEnd ℂ (G x)) = _
    rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hcross_C]
    simp_rw [hsum]
    rw [intervalIntegral_sum_finset _ _ _ _ (fun k _ => (hT_int_M k).const_mul _)]
    have hterm : ∀ k ∈ K,
        (∫ x in (-h)..((M : ℝ) - h), starRingEnd ℂ (c k) * (T x * e (-(x * ((k : ℝ) / (M : ℝ)))))) =
        (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      intro k _
      rw [intervalIntegral.integral_const_mul]
      have hck : ∫ x in (-h)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) = (M : ℂ) * c k := by
        dsimp only [c]; rw [← mul_assoc]
        have hMneC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, mul_one_div_cancel hMneC, one_mul]
      rw [hck, show starRingEnd ℂ (c k) * ((M : ℂ) * c k) = (M : ℂ) * (c k * starRingEnd ℂ (c k)) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm]
    change (∑ k ∈ K, (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  have hG2_val : ∫ x in (-h)..((M : ℝ) - h), ‖G x‖ ^ 2 = (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 :=
    gallagher_G2_val hMpos h K c
  have hB_raw : (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 ≤ ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
    rw [hcross_val, hG2_val, hT_ext_L2] at hnn; linarith
  have hsum_S : (1 / (M : ℝ)) * ∑ k ∈ K, ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 =
      (1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2 := by
    apply congrArg ((1 / (M : ℝ)) * ·)
    refine Finset.sum_bij (fun k _ => -k) (fun k hk => ?_) (fun a _ b _ h => by omega)
      (fun l hl => ⟨-l, ?_, neg_neg l⟩) (fun k _ => by
        apply congrArg (fun x : ℝ => ‖S x‖ ^ 2)
        push_cast; rw [neg_div, neg_neg])
    · rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hsum_S]
  have hterm_le : ∀ k ∈ K,
      (2 * h / Real.pi) ^ 2 * ((1 / (M : ℝ)) * ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2) ≤ (M : ℝ) * ‖c k‖ ^ 2 := by
    intro k hk
    have hk_abs : |(k : ℝ) / (M : ℝ)| ≤ Δ := by
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      have hN_le : (N : ℝ) ≤ (M : ℝ) * Δ := Nat.floor_le (by positivity)
      rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
      have hkN : |(k : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      linarith
    have hge := hker_ge ((k : ℝ) / (M : ℝ)) hk_abs
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    rw [mul_pow] at hsq
    have hck_norm : ‖c k‖ = (1 / (M : ℝ)) * ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ))))‖ := by
      dsimp only [c]; rw [hT_ext_FT k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hck_norm, mul_pow]
    have hscale : (M : ℝ) * ((1 / (M : ℝ)) ^ 2 * ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ))))‖ ^ 2) =
        (1 / (M : ℝ)) * ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ))))‖ ^ 2 := by
      have h1 : (M : ℝ) * (1 / (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by field_simp [hMpos.ne']
      rw [← mul_assoc, h1]
    rw [hscale]
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity)
    linarith
  have hcomb : (2 * h / Real.pi) ^ 2 * ((1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2) ≤
      ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    exact hsum_le.trans hB_raw
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (Real.pi / (2 * h)) ^ 2 by positivity)
  have hcancel : (Real.pi / (2 * h)) ^ 2 * ((2 * h / Real.pi) ^ 2 * ((1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2)) =
      (1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2 := by
    field_simp [Real.pi_ne_zero, hh.ne']
  rwa [hcancel] at hmul


lemma gallagher_L2_interval {X : ℕ} (hX : 1 ≤ X) (a : ℕ → ℂ) {h Δ : ℝ}
    (hh : 0 < h) (hΔ : Δ = 1 / (2 * h)) :
    let S (θ : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 X, a n * e ((n : ℝ) * θ)
    let T (x : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
    ∫ θ in (-Δ)..Δ, ‖S θ‖ ^ 2 ≤ (Real.pi / (2 * h)) ^ 2 * ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
  intro S T
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity

  have hFT : ∀ θ : ℝ,
      ∫ x in (-h)..(X : ℝ), T x * e (-(x * θ)) =
        S (-θ) * (if θ = 0 then (h : ℂ) else (1 - e (h * θ)) / (-(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))) := by
    intro θ
    have hT_int : ∀ n ∈ Finset.Icc 1 X,
        IntervalIntegrable (fun x : ℝ => (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ)))
          volume (-h) (X : ℝ) := by
      intro n _
      have hmeas : Measurable (fun x : ℝ => (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))) :=
        (Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const)))
          measurable_const measurable_const).mul
          (continuous_e.comp (continuous_id.mul continuous_const).neg).measurable
      refine (intervalIntegrable_const (c := ‖a n‖)).mono_fun' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_mul, norm_e, mul_one]; split_ifs <;> simp
    have hsum_eq : ∀ x : ℝ, T x * e (-(x * θ)) =
        ∑ n ∈ Finset.Icc 1 X, (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ)) := fun x => by
      dsimp only [T]; rw [Finset.sum_mul]
    simp_rw [hsum_eq]
    rw [intervalIntegral_sum_finset _ _ _ _ hT_int]
    have hterm : ∀ n ∈ Finset.Icc 1 X,
        (∫ x in (-h)..(X : ℝ), (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))) =
        a n * e ((n : ℝ) * (-θ)) *
          (if θ = 0 then (h : ℂ) else (1 - e (h * θ)) / (-(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hle_hX : -h ≤ (X : ℝ) := by linarith
      have hsub1 : (n : ℝ) - h ≤ (n : ℝ) := by linarith
      have h1 : (∫ x in (-h)..(X : ℝ), (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))) =
          a n * ∫ x in ((n : ℝ) - h)..(n : ℝ), e (-(x * θ)) := by
        rw [intervalIntegral.integral_of_le hle_hX, intervalIntegral.integral_of_le hsub1]
        have hind : ∀ x ∈ Set.Ioc (-h) (X : ℝ),
            (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ)) =
            (Set.Ico ((n : ℝ) - h) (n : ℝ)).indicator (fun x => a n * e (-(x * θ))) x := by
          intro x _
          by_cases hcond : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
          · rw [if_pos hcond, Set.indicator_of_mem (s := Set.Ico ((n : ℝ) - h) (n : ℝ)) ⟨by linarith [hcond.2], hcond.1⟩]
          · rw [if_neg hcond, zero_mul,
              Set.indicator_of_notMem (s := Set.Ico ((n : ℝ) - h) (n : ℝ)) (fun hx => hcond ⟨hx.2, by linarith [hx.1]⟩)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hind]
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
        have hinter : Set.Ioc (-h) (X : ℝ) ∩ Set.Ico ((n : ℝ) - h) (n : ℝ) = Set.Ico ((n : ℝ) - h) (n : ℝ) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
          exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1, hn1], by linarith [h.2, hnX]⟩, h⟩⟩
        rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_const_mul]
      rw [h1]
      by_cases hθ : θ = 0
      · subst hθ; simp [e_zero, sub_sub_cancel]
      · rw [if_neg hθ]
        set c : ℂ := -(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
        have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hθ)) Complex.I_ne_zero)
        have hderiv : ∀ x ∈ Set.uIcc ((n : ℝ) - h) (n : ℝ),
            HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c) (e (-(x * θ))) x := by
          intro x _
          have hd1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := ((hasDerivAt_id x).ofReal_comp).const_mul c
          convert (hd1.cexp).div_const c using 1
          rw [mul_one, mul_div_cancel_right₀ _ hc_ne]
          unfold e; dsimp only [c]; congr 1; push_cast; ring
        have hcont : Continuous (fun x : ℝ => e (-(x * θ))) :=
          continuous_e.comp (continuous_id.mul continuous_const).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        have he1 : Complex.exp (c * ((n : ℝ) : ℂ)) = e ((n : ℝ) * (-θ)) := by
          unfold e; dsimp only [c]; congr 1; push_cast; ring
        have he2 : Complex.exp (c * (((n : ℝ) - h : ℝ) : ℂ)) = e ((n : ℝ) * (-θ)) * e (h * θ) := by
          rw [← e_add]; unfold e; dsimp only [c]; congr 1; push_cast; ring
        rw [he1, he2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

  have hker_ge : ∀ θ : ℝ, |θ| ≤ Δ →
      (2 * h / Real.pi) * ‖S (-θ)‖ ≤ ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * θ))‖ := by
    intro θ hθ
    rw [hFT θ, norm_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hθ0 : θ = 0
    · subst hθ0; rw [if_pos rfl, Complex.norm_real, Real.norm_of_nonneg hh.le]
      have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ Real.pi_pos]; nlinarith only [hpi, hh]
    · rw [if_neg hθ0, norm_div, norm_one_sub_e, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos Real.pi_pos]
      have hθpos : 0 < |θ| := abs_pos.mpr hθ0
      have hu_le : Real.pi * h * |θ| ≤ Real.pi / 2 := by
        have h1 : h * |θ| ≤ 1 / 2 := by
          rw [hΔ] at hθ
          have hm := mul_le_mul_of_nonneg_left hθ hh.le
          have h2 : h * (1 / (2 * h)) = 1 / 2 := by field_simp [hh.ne']
          linarith
        nlinarith [Real.pi_pos]
      have hsin_ge : (2 / Real.pi) * (Real.pi * h * |θ|) ≤ |Real.sin (Real.pi * (h * θ))| := by
        have habs_sin : |Real.sin (Real.pi * (h * θ))| = Real.sin (Real.pi * h * |θ|) := by
          rcases le_or_gt 0 θ with hge | hlt
          · rw [abs_of_nonneg hge, show Real.pi * (h * θ) = Real.pi * h * θ by ring,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by linarith [Real.pi_pos, abs_of_nonneg hge ▸ hu_le]))]
          · rw [abs_of_neg hlt]
            have hθneg : 0 < -θ := neg_pos.mpr hlt
            have hnn : 0 ≤ Real.sin (Real.pi * h * (-θ)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by linarith [Real.pi_pos, abs_of_neg hlt ▸ hu_le])
            rw [show Real.pi * (h * θ) = -(Real.pi * h * (-θ)) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
        rw [habs_sin]
        exact Real.mul_le_sin (by positivity) hu_le
      rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
      have h2 : (2 / Real.pi) * (Real.pi * h * |θ|) = 2 * h * |θ| := by field_simp [Real.pi_ne_zero]
      rw [h2] at hsin_ge
      nlinarith only [hsin_ge, Real.pi_pos]
  have hbessel : ∀ M : ℕ, (X : ℝ) + h ≤ (M : ℝ) →
      let N : ℕ := ⌊(M : ℝ) * Δ⌋₊
      (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 ≤
        (Real.pi / (2 * h)) ^ 2 * ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 :=
    fun M hM => gallagher_bessel_step hX a hh hΔ hker_ge M hM

  set A : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS_bd : ∀ θ : ℝ, ‖S θ‖ ≤ A := fun θ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by rw [norm_mul, norm_e, mul_one])
  have hS_lip : ∀ θ₁ θ₂ : ℝ, |‖S θ₁‖ ^ 2 - ‖S θ₂‖ ^ 2| ≤ 4 * Real.pi * (X : ℝ) * A ^ 2 * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have hdiff : ‖S θ₁ - S θ₂‖ ≤ 2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂| := by
      have hsub : S θ₁ - S θ₂ = ∑ n ∈ Finset.Icc 1 X, a n * (e ((n : ℝ) * θ₁) - e ((n : ℝ) * θ₂)) := by
        dsimp only [S]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 X, ‖a n * (e ((n : ℝ) * θ₁) - e ((n : ℝ) * θ₂))‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖a n‖ * (2 * Real.pi * (X : ℝ) * |θ₁ - θ₂|) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
            have hfac : e ((n : ℝ) * θ₁) - e ((n : ℝ) * θ₂) =
                e ((n : ℝ) * θ₁) * (1 - e ((n : ℝ) * (θ₂ - θ₁))) := by
              rw [mul_sub, mul_one, ← e_add]; congr 2; ring
            rw [hfac, norm_mul, norm_e, one_mul, norm_one_sub_e]
            have hsin := Real.abs_sin_le_abs (x := Real.pi * ((n : ℝ) * (θ₂ - θ₁)))
            have habs_arg : |Real.pi * ((n : ℝ) * (θ₂ - θ₁))| = Real.pi * (n : ℝ) * |θ₁ - θ₂| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm]; ring
            rw [habs_arg] at hsin
            have hnn_pi : 0 ≤ Real.pi * |θ₁ - θ₂| := by positivity
            nlinarith only [hsin, hnX, hnn_pi]
        _ = 2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂| := by rw [← Finset.sum_mul]; ring
    have hsq_diff : |‖S θ₁‖ ^ 2 - ‖S θ₂‖ ^ 2| = |‖S θ₁‖ - ‖S θ₂‖| * (‖S θ₁‖ + ‖S θ₂‖) := by
      rw [show ‖S θ₁‖ ^ 2 - ‖S θ₂‖ ^ 2 = (‖S θ₁‖ - ‖S θ₂‖) * (‖S θ₁‖ + ‖S θ₂‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsq_diff]
    have h1 : |‖S θ₁‖ - ‖S θ₂‖| ≤ 2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂| :=
      (abs_norm_sub_norm_le _ _).trans hdiff
    have h2 : ‖S θ₁‖ + ‖S θ₂‖ ≤ 2 * A := by linarith [hS_bd θ₁, hS_bd θ₂]
    calc |‖S θ₁‖ - ‖S θ₂‖| * (‖S θ₁‖ + ‖S θ₂‖)
        ≤ (2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂|) * (2 * A) :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 4 * Real.pi * (X : ℝ) * A ^ 2 * |θ₁ - θ₂| := by ring
  have hS_cont : Continuous (fun θ : ℝ => ‖S θ‖ ^ 2) :=
    (continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).norm.pow 2
  set L : ℝ := 4 * Real.pi * (X : ℝ) * A ^ 2
  have hLnn : 0 ≤ L := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let M : ℕ := max (⌈(X : ℝ) + h + 1⌉₊) (⌈(2 * Δ * L + 2 * A ^ 2 + 1) / ε + 1⌉₊)
  have hM_Xh : (X : ℝ) + h ≤ (M : ℝ) := by
    have h1 : (⌈(X : ℝ) + h + 1⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left _ _
    linarith [Nat.le_ceil ((X : ℝ) + h + 1)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_eps : (2 * Δ * L + 2 * A ^ 2) / (M : ℝ) ≤ ε := by
    have h1 : (⌈(2 * Δ * L + 2 * A ^ 2 + 1) / ε + 1⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
    have h2 : (2 * Δ * L + 2 * A ^ 2 + 1) / ε + 1 ≤ (M : ℝ) := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hMpos]
    have h3 : 2 * Δ * L + 2 * A ^ 2 + 1 ≤ ((M : ℝ) - 1) * ε := by
      have := (div_le_iff₀ hε).mp (by linarith : (2 * Δ * L + 2 * A ^ 2 + 1) / ε ≤ (M : ℝ) - 1)
      linarith
    nlinarith only [h3, hε]
  let N : ℕ := ⌊(M : ℝ) * Δ⌋₊
  have hNM_le : (N : ℝ) / (M : ℝ) ≤ Δ :=
    (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
  have hΔ_sub : Δ - (N : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((M : ℝ) * Δ)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]
    linarith

  have hsplit : ∫ θ in (-Δ)..Δ, ‖S θ‖ ^ 2 =
      (∫ θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), ‖S θ‖ ^ 2) +
      (∫ θ in (-((N : ℝ) / (M : ℝ)))..((N : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2) +
      (∫ θ in ((N : ℝ) / (M : ℝ))..Δ, ‖S θ‖ ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hS_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hS_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _)]
  have htailL : ∫ θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), ‖S θ‖ ^ 2 ≤ A ^ 2 / (M : ℝ) := by
    calc ∫ θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), ‖S θ‖ ^ 2
        ≤ ∫ _θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), A ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) (hS_cont.intervalIntegrable _ _) intervalIntegrable_const
            fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hS_bd θ) 2
      _ = (Δ - (N : ℝ) / (M : ℝ)) * A ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (1 / (M : ℝ)) * A ^ 2 := mul_le_mul_of_nonneg_right hΔ_sub (sq_nonneg A)
      _ = A ^ 2 / (M : ℝ) := by ring
  have htailR : ∫ θ in ((N : ℝ) / (M : ℝ))..Δ, ‖S θ‖ ^ 2 ≤ A ^ 2 / (M : ℝ) := by
    calc ∫ θ in ((N : ℝ) / (M : ℝ))..Δ, ‖S θ‖ ^ 2
        ≤ ∫ _θ in ((N : ℝ) / (M : ℝ))..Δ, A ^ 2 :=
          intervalIntegral.integral_mono_on hNM_le (hS_cont.intervalIntegrable _ _) intervalIntegrable_const
            fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hS_bd θ) 2
      _ = (Δ - (N : ℝ) / (M : ℝ)) * A ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (1 / (M : ℝ)) * A ^ 2 := mul_le_mul_of_nonneg_right hΔ_sub (sq_nonneg A)
      _ = A ^ 2 / (M : ℝ) := by ring
  have hmid : ∫ θ in (-((N : ℝ) / (M : ℝ)))..((N : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 ≤
      (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 +
      2 * Δ * L / (M : ℝ) := by

    have htele : ∫ θ in (-((N : ℝ) / (M : ℝ)))..((N : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 =
        ∑ i ∈ Finset.range (2 * N),
          ∫ θ in ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))..((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 := by
      have hind : ∀ m : ℕ,
          ∫ θ in (-((N : ℝ) / (M : ℝ)))..((((m : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 =
          ∑ i ∈ Finset.range m,
            ∫ θ in ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))..((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 := by
        intro m
        induction m with
        | zero => simp [neg_div]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih]
          have heq_top : ((((m + 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) = ((((m : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ)) := by
            push_cast; ring
          rw [heq_top]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hS_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _)).symm
      have h2N := hind (2 * N)
      have htop : ((((2 * N : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ) = (N : ℝ) / (M : ℝ) := by
        push_cast; ring
      rwa [htop] at h2N
    rw [htele]
    have hcell : ∀ i ∈ Finset.range (2 * N),
        (∫ θ in ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))..((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2) ≤
        (1 / (M : ℝ)) * ‖S ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 + L / (M : ℝ) ^ 2 := by
      intro i _
      set x₀ : ℝ := ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))
      set x₁ : ℝ := ((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))
      have hdx : x₁ - x₀ = 1 / (M : ℝ) := by dsimp [x₀, x₁]; push_cast; field_simp [hMpos.ne']; ring
      have hle : x₀ ≤ x₁ := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
      calc ∫ θ in x₀..x₁, ‖S θ‖ ^ 2
          ≤ ∫ _θ in x₀..x₁, (‖S x₀‖ ^ 2 + L / (M : ℝ)) := by
            refine intervalIntegral.integral_mono_on hle (hS_cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
            have hlip := hS_lip θ x₀
            have habs : |θ - x₀| ≤ 1 / (M : ℝ) := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2, hdx]
            have h1 := (le_abs_self (‖S θ‖ ^ 2 - ‖S x₀‖ ^ 2)).trans hlip
            have h2 : L * |θ - x₀| ≤ L * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left habs hLnn
            rw [mul_one_div] at h2
            linarith
        _ = (1 / (M : ℝ)) * (‖S x₀‖ ^ 2 + L / (M : ℝ)) := by rw [intervalIntegral.integral_const, smul_eq_mul, hdx]
        _ = (1 / (M : ℝ)) * ‖S x₀‖ ^ 2 + L / (M : ℝ) ^ 2 := by ring
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_sub :
        ∑ i ∈ Finset.range (2 * N), ‖S ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
      calc ∑ i ∈ Finset.range (2 * N), ‖S ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))‖ ^ 2
          = ∑ k ∈ (Finset.range (2 * N)).image (fun i : ℕ => (i : ℤ) - (N : ℤ)), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
            symm; exact Finset.sum_image fun a _ b _ h => by omega
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => sq_nonneg _)
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
            have hi' := Finset.mem_range.mp hi
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have herr_le : ((2 * N : ℕ) : ℝ) * (L / (M : ℝ) ^ 2) ≤ 2 * Δ * L / (M : ℝ) := by
      have hN_le : (N : ℝ) ≤ (M : ℝ) * Δ := Nat.floor_le (by positivity)
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h1 : 2 * (N : ℝ) * (L / (M : ℝ) ^ 2) ≤ 2 * ((M : ℝ) * Δ) * (L / (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * ((M : ℝ) * Δ) * (L / (M : ℝ) ^ 2) = 2 * Δ * L / (M : ℝ) := by field_simp [hMpos.ne']
      linarith
    have hmul_sub := mul_le_mul_of_nonneg_left hsum_sub (show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity)
    linarith
  have hB := hbessel M hM_Xh
  have hsum_err : A ^ 2 / (M : ℝ) + (2 * Δ * L / (M : ℝ)) + A ^ 2 / (M : ℝ) = (2 * Δ * L + 2 * A ^ 2) / (M : ℝ) := by ring
  linarith [hsplit, htailL, htailR, hmid, hB, hM_eps, hsum_err]


end SingleN2sMain
end
end Reused3

section Reused4
open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain


def G (X a q : ℕ) (α : ℝ) : ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range q,
      P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))

lemma continuous_G (X a q : ℕ) : Continuous (G X a q) := by
  unfold G
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (((continuous_P X).comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
    (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)

lemma G_periodic (X a q : ℕ) (hq : 1 ≤ q) (α : ℝ) : G X a q (α + 1) = G X a q α := by
  unfold G; apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
  have h1 : ∀ j : ℕ, (α + 1 + (j : ℝ)) / (q : ℝ) = (α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ) := fun j => by
    push_cast; ring
  simp_rw [h1]
  have hshift := Finset.sum_range_succ' (fun j => P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
    e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) q
  have hshift2 := Finset.sum_range_succ (fun j => P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
    e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) q
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have htop : P X ((α + (q : ℝ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (q : ℝ)) / (q : ℝ)))) =
      P X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) := by
    have harg : (α + (q : ℝ)) / (q : ℝ) = α / (q : ℝ) + (1 : ℤ) := by
      push_cast; field_simp [hqR]
    rw [harg, P_periodic X (α / (q : ℝ)) 1, mul_add, neg_add, e_add]
    have ha1 : e (-((a : ℝ) * (1 : ℤ))) = 1 := by
      rw [show -((a : ℝ) * ((1 : ℤ) : ℝ)) = ((-(a : ℤ) : ℤ) : ℝ) by push_cast; ring, e_int]
    rw [ha1, mul_one]; simp
  rw [htop] at hshift2

  have hfin : (∑ j ∈ Finset.range q, P X ((α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ))))) +
      P X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) =
      (∑ j ∈ Finset.range q, P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) +
      P X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) := by
    rw [← hshift, hshift2]
  exact add_right_cancel hfin


lemma integral_G_norm_le {X a q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) :
    ∫ α in (0 : ℝ)..1, ‖G X a q α‖ ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpt : ∀ α : ℝ, ‖G X a q α‖ ≤ (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, ‖P X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2 := by
    intro α; unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    rw [norm_mul, norm_pow, norm_e, mul_one]
  have hcont_j : ∀ j : ℕ, Continuous (fun α : ℝ => ‖P X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2) := fun j =>
    ((continuous_P X).comp ((continuous_id.add continuous_const).div_const _)).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (zero_le_one)
    ((continuous_G X a q).norm.intervalIntegrable 0 1)
    ((intervalIntegrable_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1).const_mul _)
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1] at hmono
  have hsub : ∀ j : ℕ,
      (1 / (q : ℝ)) * ∫ α in (0 : ℝ)..1, ‖P X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2 =
      ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 := by
    intro j
    have hc1 := intervalIntegral.integral_comp_div (f := fun t : ℝ => ‖P X t‖ ^ 2) (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (c := (q : ℝ))
    have hc2 := intervalIntegral.integral_comp_add_right (f := fun y : ℝ => ‖P X (y / (q : ℝ))‖ ^ 2) (a := (0 : ℝ)) (b := 1) (j : ℝ)
    rw [zero_add, show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hc2
    rw [← hc2, smul_eq_mul] at hc1
    rw [hc1 hqpos.ne', ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hsub j] at hmono
  have htele : ∑ j ∈ Finset.range q, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ‖P X t‖ ^ 2 := by
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 =
        ∫ t in (0 : ℝ)..((m : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (((continuous_P X).norm.pow 2).intervalIntegrable _ _)
          (((continuous_P X).norm.pow 2).intervalIntegrable _ _)
    rw [hind q, div_self hqpos.ne']
  rw [htele] at hmono
  exact hmono.trans (integral_P_sq_le hX)


def goldbachR (X : ℕ) (n : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
    if n₁ + n₂ = n then
      tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ *
      (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) else 0

lemma integral_G_mul_e_eq_R {X a q : ℕ} (hq : 1 ≤ q) {k : ℤ} {n : ℕ}
    (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, G X a q α * e (-((k : ℝ) * α)) = (goldbachR X n : ℂ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq

  have hrew : ∀ α : ℝ, G X a q α * e (-((k : ℝ) * α)) =
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range q,
        P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ)))) := by
    intro α; unfold G
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    apply congrArg (P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * ·)
    rw [← e_add]
    have hnR : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hn
    have harg : -((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))) + -((k : ℝ) * α) =
        -((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ))) + ((k * (j : ℤ) : ℤ) : ℝ) := by
      push_cast; rw [hnR]; field_simp [hqpos.ne']; ring
    rw [harg, e_periodic]
  simp_rw [hrew]
  have hcont_j : ∀ j : ℕ, Continuous (fun α : ℝ => P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
      e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) := fun j =>
    (((continuous_P X).comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
      (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1, Finset.mul_sum]
  have hsub : ∀ j : ℕ,
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..1, P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ)))) =
      ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), P X t ^ 2 * e (-((n : ℝ) * t)) := by
    intro j
    have hc1 := intervalIntegral.integral_comp_div
      (f := fun t : ℝ => P X t ^ 2 * e (-((n : ℝ) * t))) (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (c := (q : ℝ))
    have hc2 := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => P X (y / (q : ℝ)) ^ 2 * e (-((n : ℝ) * (y / (q : ℝ))))) (a := (0 : ℝ)) (b := 1) (j : ℝ)
    rw [zero_add, show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hc2
    rw [← hc2, Complex.real_smul] at hc1
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
    rw [hc1 hqpos.ne', ← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div_mul_cancel hqC, one_mul]
  rw [Finset.sum_congr rfl fun j _ => hsub j]
  have htele : ∑ j ∈ Finset.range q, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)),
      P X t ^ 2 * e (-((n : ℝ) * t)) = ∫ t in (0 : ℝ)..1, P X t ^ 2 * e (-((n : ℝ) * t)) := by
    have hcont : Continuous (fun t : ℝ => P X t ^ 2 * e (-((n : ℝ) * t))) :=
      ((continuous_P X).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)),
        P X t ^ 2 * e (-((n : ℝ) * t)) = ∫ t in (0 : ℝ)..((m : ℝ) / (q : ℝ)), P X t ^ 2 * e (-((n : ℝ) * t)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    rw [hind q, div_self hqpos.ne']
  rw [htele]

  let w (m : ℕ) : ℝ := tentW ((m : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt m
  have hexp : ∀ t : ℝ, P X t ^ 2 * e (-((n : ℝ) * t)) =
      ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := fun t => by
    unfold P; rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have he : e ((n₁ : ℝ) * t) * e ((n₂ : ℝ) * t) * e (-((n : ℝ) * t)) =
        e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add, ← e_add]; apply congrArg e; push_cast; ring
    calc _ = ((w n₁ * w n₂ : ℝ) : ℂ) * (e ((n₁ : ℝ) * t) * e ((n₂ : ℝ) * t) * e (-((n : ℝ) * t))) := by
          dsimp only [w]; push_cast; ring
      _ = _ := by rw [he]
  have hint_term : ∀ n₁ n₂ : ℕ, IntervalIntegrable
      (fun t : ℝ => ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := fun n₁ n₂ =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  simp_rw [hexp]
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint_term n₁ n₂]
  unfold goldbachR; rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint_term n₁ n₂, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  set d : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ)
  have hd_eq : (fun t : ℝ => e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) = fun t : ℝ => e ((d : ℝ) * t) := rfl
  rw [intervalIntegral.integral_const_mul, hd_eq, integral_e_int d]
  have hiff : d = 0 ↔ n₁ + n₂ = n := by dsimp only [d]; omega
  by_cases h : n₁ + n₂ = n
  · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero, Complex.ofReal_zero]


lemma goldbachR_le_prime_power {C_pp : ℝ}
    (hCpp : ∀ m : ℕ, ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ Nat.Prime j), ArithmeticFunction.vonMangoldt j ≤
      C_pp * Real.sqrt (m : ℝ))
    {X n : ℕ} (hX : 2 ≤ X)
    (hno : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = n) :
    goldbachR X n ≤ 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  unfold goldbachR
  have hpt : ∀ n₁ ∈ Finset.Icc 1 X, ∀ n₂ ∈ Finset.Icc 1 X,
      (if n₁ + n₂ = n then
        tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ *
        (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) else 0) ≤
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0) +
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₂ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₂ else 0) := by
    intro n₁ hn₁ n₂ hn₂
    by_cases hsum : n₁ + n₂ = n
    · rw [if_pos hsum]
      have h1 : tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ ≤ ArithmeticFunction.vonMangoldt n₁ := by
        have := tentW_le_one ((n₁ : ℝ) / (X : ℝ)); have := ArithmeticFunction.vonMangoldt_nonneg (n := n₁)
        nlinarith
      have h2 : tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂ ≤ ArithmeticFunction.vonMangoldt n₂ := by
        have := tentW_le_one ((n₂ : ℝ) / (X : ℝ)); have := ArithmeticFunction.vonMangoldt_nonneg (n := n₂)
        nlinarith
      have hv1 : ArithmeticFunction.vonMangoldt n₁ ≤ Real.log (X : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn₁).1) (by exact_mod_cast (Finset.mem_Icc.mp hn₁).2))
      have hv2 : ArithmeticFunction.vonMangoldt n₂ ≤ Real.log (X : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn₂).1) (by exact_mod_cast (Finset.mem_Icc.mp hn₂).2))
      have hprod_le : tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ *
          (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) ≤
          ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ :=
        mul_le_mul h1 h2 (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
      by_cases hp1 : Nat.Prime n₁
      · have hnp2 : ¬ Nat.Prime n₂ := fun hp2 => hno ⟨n₁, n₂, hp1, hp2, hsum⟩
        rw [if_neg (fun h => h.2 hp1), if_pos ⟨hsum, hnp2⟩, zero_add]
        exact hprod_le.trans (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n₂)])
      · rw [if_pos ⟨hsum, hp1⟩]
        have hnn2 : 0 ≤ if n₁ + n₂ = n ∧ ¬ Nat.Prime n₂ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₂ else 0 := by
          split_ifs <;> [exact mul_nonneg hlog_nn ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        have hle1 : ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ ≤
            Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ := by
          nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n₁)]
        linarith
    · rw [if_neg hsum, if_neg (fun h => hsum h.1), if_neg (fun h => hsum h.1), add_zero]
  refine (Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hpt n₁ hn₁ n₂ hn₂).trans ?_
  simp_rw [Finset.sum_add_distrib]
  have hpart1 : ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0) ≤
      Real.log (X : ℝ) * (C_pp * Real.sqrt (X : ℝ)) := by
    have hinner : ∀ n₁ ∈ Finset.Icc 1 X,
        (∑ n₂ ∈ Finset.Icc 1 X, if n₁ + n₂ = n ∧ ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0) ≤
        if ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0 := by
      intro n₁ _
      by_cases hnp : ¬ Nat.Prime n₁
      · rw [if_pos hnp]
        by_cases hmem : n - n₁ ∈ Finset.Icc 1 X ∧ n₁ ≤ n
        · rw [Finset.sum_eq_single (n - n₁)]
          · split_ifs <;> [exact le_rfl; exact mul_nonneg hlog_nn ArithmeticFunction.vonMangoldt_nonneg]
          · intro n₂ _ hne; rw [if_neg (fun hc => hne (by omega))]
          · intro h; exact absurd hmem.1 h
        · have hz : ∀ n₂ ∈ Finset.Icc 1 X, ¬ (n₁ + n₂ = n ∧ ¬ Nat.Prime n₁) := fun n₂ hn₂ hc =>
            hmem ⟨by rwa [show n - n₁ = n₂ by omega], by omega⟩
          rw [Finset.sum_eq_zero fun n₂ hn₂ => if_neg (hz n₂ hn₂)]
          exact mul_nonneg hlog_nn ArithmeticFunction.vonMangoldt_nonneg
      · rw [if_neg hnp]
        exact le_of_eq (Finset.sum_eq_zero fun _ _ => if_neg (fun hc => hnp hc.2))
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCpp X) hlog_nn
  have hpart2 : ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₂ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₂ else 0) ≤
      Real.log (X : ℝ) * (C_pp * Real.sqrt (X : ℝ)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ n₂ n₁ : ℕ, (n₁ + n₂ = n ∧ ¬ Nat.Prime n₂) ↔ (n₂ + n₁ = n ∧ ¬ Nat.Prime n₂) := by
      intro n₂ n₁; rw [add_comm]
    simp_rw [hcomm]
    exact hpart1
  linarith


def M_arc (X a q c r : ℕ) (β : ℝ) : ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range q,
      (((combCoef q r c j) ^ 2 : ℝ) : ℂ) * vSum X (β / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + β / (q : ℝ))))

lemma continuous_M_arc (X a q c r : ℕ) : Continuous (M_arc X a q c r) := by
  unfold M_arc
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (continuous_const.mul (((continuous_vSum X).comp (continuous_id.div_const _)).pow 2)).mul
    (continuous_e.comp (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).neg)


def G_M_base (X a q Q : ℕ) (α : ℝ) : ℂ :=
  ((fareyArcs Q).map fun t =>
    (Set.Ico t.2.2.1 t.2.2.2).indicator (fun x => M_arc X a q t.1 t.2.1 (x - (t.1 : ℝ) / (t.2.1 : ℝ))) α).sum


def G_M (X a q Q : ℕ) (α : ℝ) : ℂ :=
  G_M_base X a q Q (α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ))

lemma G_M_periodic (X a q Q : ℕ) (α : ℝ) : G_M X a q Q (α + 1) = G_M X a q Q α := by
  unfold G_M
  have hfl : ⌊(α + 1) + 1 / ((Q : ℝ) + 1)⌋ = ⌊α + 1 / ((Q : ℝ) + 1)⌋ + 1 := by
    rw [show (α + 1) + 1 / ((Q : ℝ) + 1) = (α + 1 / ((Q : ℝ) + 1)) + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]
  rw [hfl]; push_cast; congr 1; ring

lemma G_M_eq_base_of_mem {X a q Q : ℕ} {α : ℝ}
    (h1 : -(1 / ((Q : ℝ) + 1)) ≤ α) (h2 : α < 1 - 1 / ((Q : ℝ) + 1)) :
    G_M X a q Q α = G_M_base X a q Q α := by
  unfold G_M
  have hfl : ⌊α + 1 / ((Q : ℝ) + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp


lemma G_M_base_eq_on_arc {X a q Q : ℕ} (hQ : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q)
    {α : ℝ} (hα : α ∈ Set.Ico t.2.2.1 t.2.2.2) :
    G_M_base X a q Q α = M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hp := fareyArcs_props hQ

  have hpos_len : ∀ u ∈ fareyArcs Q, u.2.2.1 < u.2.2.2 := fun u hu => by
    have hv := hp.valid u hu
    have hu1 : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hv.1
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have h1 : (0 : ℝ) < 1 / (2 * (u.2.1 : ℝ) * (Q : ℝ)) := by positivity
    linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
  have hdisj : (fareyArcs Q).Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ u ∈ L, u.2.2.1 < u.2.2.2) → L.IsChain (fun u v => u.2.2.2 = v.2.2.1) →
        L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons u us ih =>
        intro hpl hc
        cases us with
        | nil => simp
        | cons v vs =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨fun w hw => ?_, hpw⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · exact le_of_eq hrel.1
          · have hvw := (List.pairwise_cons.mp hpw).1 w hws
            have hv := hpl v (List.mem_cons_of_mem _ List.mem_cons_self)
            linarith [hrel.1]
    exact haux (fareyArcs Q) hpos_len hp.chain

  have hsum_single : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)),
      L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) →
      ∀ u ∈ L, α ∈ Set.Ico u.2.2.1 u.2.2.2 →
      (L.map fun v => (Set.Ico v.2.2.1 v.2.2.2).indicator (fun x => M_arc X a q v.1 v.2.1 (x - (v.1 : ℝ) / (v.2.1 : ℝ))) α).sum =
        M_arc X a q u.1 u.2.1 (α - (u.1 : ℝ) / (u.2.1 : ℝ)) := by
    intro L
    induction L with
    | nil => intro _ _ hu; simp at hu
    | cons v vs ih =>
      intro hpw u hu hαu
      have hpw_c := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | huvs
      · rw [Set.indicator_of_mem hαu]
        have htail0 : (vs.map fun w => (Set.Ico w.2.2.1 w.2.2.2).indicator
            (fun x => M_arc X a q w.1 w.2.1 (x - (w.1 : ℝ) / (w.2.1 : ℝ))) α).sum = 0 := by
          refine List.sum_eq_zero fun z hz => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          have hvw := hpw_c.1 w hw
          exact Set.indicator_of_notMem (fun hmem => by linarith [hαu.2, hmem.1]) _
        rw [htail0, add_zero]
      · have hvu := hpw_c.1 u huvs
        rw [Set.indicator_of_notMem (fun hmem => by linarith [hmem.2, hαu.1]), zero_add]
        exact ih hpw_c.2 u huvs hαu
  exact hsum_single (fareyArcs Q) hdisj t ht hα


lemma integral_GM_norm_le {X a q Q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hqQX : q * Q ≤ X) :
    ∫ α in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖G_M X a q Q α‖ ≤
      12 * (X : ℝ) * Real.log (X : ℝ) := by
  have hp := fareyArcs_props hQ
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq

  have harc_eq : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖G_M X a q Q α‖ =
      ∫ α in t.2.2.1..t.2.2.2, ‖M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    have hlow : -(1 / ((Q : ℝ) + 1)) ≤ α := hv.2.2.2.2.2.2.2.2.1.trans hmem.1
    have hhi : α < 1 - 1 / ((Q : ℝ) + 1) := lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2
    rw [G_M_eq_base_of_mem hlow hhi, G_M_base_eq_on_arc hQ ht hmem]
  have harc_int : ∀ t ∈ fareyArcs Q, IntervalIntegrable (fun α => ‖G_M X a q Q α‖) volume t.2.2.1 t.2.2.2 := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hcont : IntervalIntegrable (fun α => ‖M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖) volume t.2.2.1 t.2.2.2 :=
      (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).norm).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [G_M_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      G_M_base_eq_on_arc hQ ht hmem]
  rw [integral_eq_list_sum_of_chain (fun α => ‖G_M X a q Q α‖) (fareyArcs Q) _ _
    harc_int hp.nonempty hp.head_left hp.last_right hp.chain]

  have harc_bd : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖G_M X a q Q α‖ ≤
      (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) := by
    intro t ht
    rw [harc_eq t ht]
    have hv := hp.valid t ht
    have hL_le_R : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hpt : ∀ α : ℝ, ‖M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ≤
        (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
          ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := by
      intro α; unfold M_arc
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))‖ ≤
          (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_e, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
      linarith
    have hv_cont : Continuous (fun α : ℝ => ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2) :=
      ((continuous_vSum X).comp ((continuous_id.sub continuous_const).div_const _)).norm.pow 2
    have hmono := intervalIntegral.integral_mono_on hL_le_R
      ((((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).norm).intervalIntegrable t.2.2.1 t.2.2.2 (μ := volume))
      ((hv_cont.intervalIntegrable t.2.2.1 t.2.2.2 (μ := volume)).const_mul _)
      (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hmono

    have hsub : (1 / (q : ℝ)) * ∫ α in t.2.2.1..t.2.2.2, ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 ≤ (X : ℝ) := by
      have hc1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => ‖vSum X (β / (q : ℝ))‖ ^ 2) (a := t.2.2.1) (b := t.2.2.2) ((t.1 : ℝ) / (t.2.1 : ℝ))
      have hc2 := intervalIntegral.integral_comp_div
        (f := fun θ : ℝ => ‖vSum X θ‖ ^ 2)
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) (c := (q : ℝ))
      rw [hc1, hc2 hqpos.ne', smul_eq_mul, ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
      have hlen_le : (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) ≤
          (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) + 1 := by
        have hlen1 : t.2.2.2 - t.2.2.1 ≤ 1 := by linarith [hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2]
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        rw [show (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) + 1 =
          ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) + (q : ℝ)) / (q : ℝ) by field_simp [hqpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hqpos.le
      have hlo_le_hi : (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) ≤ (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqpos.le
      have hv_per : Function.Periodic (fun θ : ℝ => ‖vSum X θ‖ ^ 2) 1 := fun θ => by
        dsimp only; apply congrArg (fun z : ℂ => ‖z‖ ^ 2); unfold vSum
        refine Finset.sum_congr rfl fun n _ => by rw [mul_add, mul_one, ← Int.cast_natCast n, e_periodic]
      calc _ ≤ ∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..
              (((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) + 1), ‖vSum X θ‖ ^ 2 :=
            intervalIntegral.integral_mono_interval le_rfl hlo_le_hi hlen_le
              (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((continuous_vSum X).norm.pow 2).intervalIntegrable _ _)
        _ = ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 := by rw [hv_per.intervalIntegral_add_eq _ 0, zero_add]
        _ ≤ (X : ℝ) := integral_vSum_sq_le X
    calc _ ≤ (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
              ∫ α in t.2.2.1..t.2.2.2, ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := hmono
      _ = (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
            ((1 / (q : ℝ)) * ∫ α in t.2.2.1..t.2.2.2, ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2) := by ring
      _ ≤ (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _)

  have hlist_sum_le :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, ‖G_M X a q Q α‖).sum ≤
      ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)).sum := by
    have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f g : ℕ × ℕ × ℝ × ℝ → ℝ),
        (∀ t ∈ L, f t ≤ g t) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hle
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hle t List.mem_cons_self, ih fun u hu => hle u (List.mem_cons_of_mem _ hu)]
    exact haux (fareyArcs Q) _ _ harc_bd
  refine hlist_sum_le.trans ?_

  let CR : Finset (ℕ × ℕ) := (Finset.range (Q + 1) ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  have hlist_to_finset :
      ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)).sum =
      (∑ p ∈ CR, ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2) * (X : ℝ) := by
    have hmap : ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p => (∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2) * (X : ℝ)) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.sum_mul]
  rw [hlist_to_finset]
  have hcoef_sum_le : ∑ p ∈ CR, ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 ≤ 12 * Real.log (X : ℝ) := by

    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r), ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 =
        if Nat.Coprime r q then
          (((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) *
            ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
        else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      split_ifs with hcop
      · have hcongr : ∀ p ∈ CR.filter (fun p => p.2 = r),
            ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 =
            ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
              ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
          intro p hp'
          have hpf := Finset.mem_filter.mp hp'
          have hcr := (Finset.mem_filter.mp hpf.1).2.2
          rw [hpf.2] at hcr ⊢
          exact comb_coef_sq_sum_coprime hq hr1 hcop.symm hcr
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard : (CR.filter (fun p => p.2 = r)).card = Nat.totient r := by
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij (fun p _ => p.1) (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun c hc => ?_)
          · have hpf := Finset.mem_filter.mp hp'
            have hpC := (Finset.mem_filter.mp hpf.1).2
            rw [hpf.2] at hpC
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpC.1, hpC.2.symm⟩
          · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          · have hcf := Finset.mem_filter.mp hc
            have hcr := Finset.mem_range.mp hcf.1
            exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), hr⟩, hcr, hcf.2.symm⟩, rfl⟩, rfl⟩
        rw [hcard]
        have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
        field_simp [htot_ne]
      · refine Finset.sum_eq_zero fun p hp' => Finset.sum_eq_zero fun j _ => ?_
        have hpf := Finset.mem_filter.mp hp'
        have hcr := (Finset.mem_filter.mp hpf.1).2.2
        rw [hpf.2] at hcr ⊢
        rw [combCoef_eq_zero_of_not_coprime hq hr1 hcr (fun hc => hcop hc.symm) j, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_filter, ← Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product']

    calc ∑ p ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors,
          (((ArithmeticFunction.moebius p.1 : ℝ) ^ 2) / (Nat.totient p.1 : ℝ)) *
            (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / (Nat.totient p.2 : ℝ))
        = ∑ p ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors,
          ((ArithmeticFunction.moebius (p.1 * p.2) : ℝ) ^ 2) / (Nat.totient (p.1 * p.2) : ℝ) := by
          refine Finset.sum_congr rfl fun p hp' => ?_
          have h1 := Finset.mem_product.mp hp'
          have hcop_ru : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp h1.1).2.coprime_dvd_right (Nat.mem_divisors.mp h1.2).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ru, Nat.totient_mul hcop_ru]
          push_cast; ring
      _ = ∑ m ∈ ((Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors).image (fun p => p.1 * p.2),
          ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
          symm; refine Finset.sum_image fun a ha b hb hab => ?_
          have ha1 := Finset.mem_product.mp ha
          have hb1 := Finset.mem_product.mp hb
          have ha_cop := (Finset.mem_filter.mp ha1.1).2
          have hb_cop := (Finset.mem_filter.mp hb1.1).2
          have ha_dvd := (Nat.mem_divisors.mp ha1.2).1
          have hb_dvd := (Nat.mem_divisors.mp hb1.2).1
          have hg_a : Nat.gcd (a.1 * a.2) q = a.2 := by
            rw [ha_cop.gcd_mul_left_cancel a.2, Nat.gcd_eq_left ha_dvd]
          have hg_b : Nat.gcd (b.1 * b.2) q = b.2 := by
            rw [hb_cop.gcd_mul_left_cancel b.2, Nat.gcd_eq_left hb_dvd]
          have h2eq : a.2 = b.2 := by rw [← hg_a, ← hg_b, hab]
          have hpos2 : 0 < a.2 := Nat.pos_of_dvd_of_pos ha_dvd hq
          have h1eq : a.1 = b.1 := Nat.eq_of_mul_eq_mul_right hpos2 (by rwa [← h2eq] at hab)
          exact Prod.ext h1eq h2eq
      _ ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
          obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hm
          have h1 := Finset.mem_product.mp hp'
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
          have hu_dvd := (Nat.mem_divisors.mp h1.2).1
          have hu1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hu_dvd hq
          have huq : p.2 ≤ q := Nat.le_of_dvd hq hu_dvd
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hrI.1 hu1, (Nat.mul_le_mul hrI.2 huq).trans (by rw [mul_comm]; exact hqQX)⟩
      _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le hX
  exact (mul_le_mul_of_nonneg_right hcoef_sum_le (Nat.cast_nonneg X)).trans_eq (by ring)


private lemma vSum_sq_tail_bound {X n : ℕ} {c d : ℝ} (hX : 100 ≤ X)
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ 1 / 2) :
    ∫ θ in c..d, ‖vSum X θ‖ ^ 2 ≤ (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * c ^ 3) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpt_bd : ∀ θ ∈ Set.Icc c d, ‖vSum X θ‖ ^ 2 ≤ (100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4) := by
    intro θ hθ
    have hθpos : 0 < θ := lt_of_lt_of_le hc hθ.1
    have hsin_ge : 2 * θ ≤ |Real.sin (Real.pi * θ)| := by
      have hpi_le : Real.pi * θ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hθ.2, hd]
      have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * θ) hpi_le
      have hnn : 0 ≤ Real.sin (Real.pi * θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hnn]
      have h2 : (2 / Real.pi) * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
      linarith
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsin_ge; linarith
    have hv_bd := norm_vSum_le_inv_sin_sq hX hsin_ne
    have hinv : 10 / ((X : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) ≤ 10 / ((X : ℝ) * (2 * θ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin_ge 2) hXpos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hv_bd.trans hinv) 2
    calc ‖vSum X θ‖ ^ 2 ≤ (10 / ((X : ℝ) * (2 * θ) ^ 2)) ^ 2 := hsq
      _ = (100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4) := by ring
  have hcont_rhs : ContinuousOn (fun θ : ℝ => (100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4)) (Set.Icc c d) :=
    continuousOn_const.div (continuousOn_const.mul (continuous_pow 4).continuousOn)
      (fun θ hθ => (mul_pos (sq_pos_of_pos hXpos) (pow_pos (lt_of_lt_of_le hc hθ.1) 4)).ne')
  have h1 := intervalIntegral.integral_mono_on hcd (((continuous_vSum X).norm.pow 2).intervalIntegrable c d (μ := volume))
    (hcont_rhs.intervalIntegrable_of_Icc hcd) hpt_bd
  have hderiv : ∀ θ ∈ Set.uIcc c d,
      HasDerivAt (fun x : ℝ => -((100 / 48 : ℝ) / ((X : ℝ) ^ 2 * x ^ 3)))
        ((100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4)) θ := by
    intro θ hθ; rw [Set.uIcc_of_le hcd] at hθ
    have hθpos : 0 < θ := lt_of_lt_of_le hc hθ.1
    have hd1 : HasDerivAt (fun x : ℝ => (X : ℝ) ^ 2 * x ^ 3) ((X : ℝ) ^ 2 * (3 * θ ^ 2)) θ := by
      simpa using (hasDerivAt_pow 3 θ).const_mul ((X : ℝ) ^ 2)
    have hd2 := ((hasDerivAt_const θ (100 / 48 : ℝ)).div hd1 (by positivity)).neg
    convert hd2 using 1; field_simp [hXpos.ne', hθpos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_rhs.intervalIntegrable_of_Icc hcd)] at h1
  simp only [Pi.pow_apply] at h1
  have hdpos : 0 < d := lt_of_lt_of_le hc hcd
  have hd_nn : 0 ≤ (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * d ^ 3) := by positivity
  linarith



theorem farey_main_term_lower {X a q H : ℕ} (hX : 2000 ≤ X) (hXa : X ≤ 2 * a) (haX : a ≤ X)
    (ha_even : Even a) (hq2 : 2 ≤ q) (hq_even : Even q) (hH : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    {k : ℤ} (hk1 : -(H : ℤ) ≤ k) (hk2 : k ≤ (H : ℤ)) :
    let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
    (1 / 40000 : ℝ) * (X : ℝ) ≤
      (∫ α in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)),
        G_M X a q Q α * e (-((k : ℝ) * α))).re := by
  intro Q
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsqrtH : 20 ≤ Real.sqrt (H : ℝ) := by
    have : (20 : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast (show 400 ≤ H by omega)
    exact Real.le_sqrt_of_sq_le this
  have hQ5 : 5 ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg H)] at h1; linarith

  have hnqH : (q : ℤ) * (H : ℤ) * 2000 ≤ (X : ℤ) := by exact_mod_cast (by linarith : q * H * 2000 ≤ X)
  have hn_posZ : 0 ≤ (a : ℤ) + (q : ℤ) * k := by nlinarith
  let n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat
  have hnZ : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hn_posZ
  have hn_even : Even n := by
    obtain ⟨a', ha'⟩ := ha_even
    obtain ⟨q', hq'⟩ := hq_even
    have h2Z : (2 : ℤ) ∣ (n : ℤ) := ⟨(a' : ℤ) + (q' : ℤ) * k, by rw [hnZ, ha', hq']; push_cast; ring⟩
    exact even_iff_two_dvd.mpr (by exact_mod_cast h2Z)
  have hn_lo : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ) := by
    have h1 : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
    have h2 : (X : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hXa
    have h3 : -((H : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h4 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
    nlinarith only [h1, h2, h3, h4, hqpos]
  have hn_hi : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ) := by
    have h1 : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
    have h2 : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
    have h3 : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast hk2
    have h4 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
    nlinarith only [h1, h2, h3, h4, hqpos]

  have hp := fareyArcs_props hQ1
  have harc_eq : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α)) =
      ∫ α in t.2.2.1..t.2.2.2, M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α)) := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [G_M_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      G_M_base_eq_on_arc hQ1 ht hmem]
  have harc_int : ∀ t ∈ fareyArcs Q,
      IntervalIntegrable (fun α => G_M X a q Q α * e (-((k : ℝ) * α))) volume t.2.2.1 t.2.2.2 := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hcont : IntervalIntegrable (fun α => M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α))) volume t.2.2.1 t.2.2.2 :=
      (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).mul
        (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [G_M_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      G_M_base_eq_on_arc hQ1 ht hmem]
  rw [integral_eq_list_sum_of_chain (fun α => G_M X a q Q α * e (-((k : ℝ) * α))) (fareyArcs Q) _ _
    harc_int hp.nonempty hp.head_left hp.last_right hp.chain]


  let I_full : ℂ := ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))
  let I_arc (t : ℕ × ℕ × ℝ × ℝ) : ℂ :=
    ∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..((t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)),
      vSum X θ ^ 2 * e (-((n : ℝ) * θ))
  have hI_full_val : I_full =
      ((∑ n₁ ∈ Finset.Icc 1 X, if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 : ℝ) : ℂ) := by
    have hper : Function.Periodic (fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ))) 1 := fun θ => by
      dsimp only
      have hv1 : vSum X (θ + 1) = vSum X θ := by
        unfold vSum; refine Finset.sum_congr rfl fun m _ => by rw [mul_add, mul_one, ← Int.cast_natCast m, e_periodic]
      have he1 : e (-((n : ℝ) * (θ + 1))) = e (-((n : ℝ) * θ)) := by
        rw [show -((n : ℝ) * (θ + 1)) = -((n : ℝ) * θ) + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, e_periodic]
      rw [hv1, he1]
    have hshift : I_full = ∫ θ in (0 : ℝ)..1, vSum X θ ^ 2 * e (-((n : ℝ) * θ)) := by
      dsimp only [I_full]
      have h1 := hper.intervalIntegral_add_eq (-1 / 2) 0
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
      exact h1
    rw [hshift]
    have hexp : ∀ θ : ℝ, vSum X θ ^ 2 * e (-((n : ℝ) * θ)) =
        ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) := fun θ => by
      unfold vSum; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      have he : e ((n₁ : ℝ) * θ) * e ((n₂ : ℝ) * θ) * e (-((n : ℝ) * θ)) =
          e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) := by
        rw [← e_add, ← e_add]; apply congrArg e; push_cast; ring
      rw [Complex.ofReal_mul]
      calc _ = (((tentW ((n₁ : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ((tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ)) *
            (e ((n₁ : ℝ) * θ) * e ((n₂ : ℝ) * θ) * e (-((n : ℝ) * θ))) := by ring
        _ = _ := by rw [he]
    have hint_t : ∀ n₁ n₂ : ℕ, IntervalIntegrable
        (fun θ : ℝ => ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₁ n₂ =>
      (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    simp_rw [hexp]
    rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint_t n₁ n₂,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint_t n₁ n₂]
    have hinner : ∀ n₂ : ℕ,
        ∫ θ in (0 : ℝ)..1, ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) =
        if n₁ + n₂ = n then ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) else 0 := fun n₂ => by
      set d : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ)
      have hd_eq : (fun θ : ℝ => e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ)) = fun θ : ℝ => e ((d : ℝ) * θ) := rfl
      rw [intervalIntegral.integral_const_mul, hd_eq, integral_e_int d]
      have hiff : d = 0 ↔ n₁ + n₂ = n := by dsimp only [d]; omega
      by_cases h : n₁ + n₂ = n
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    simp_rw [hinner]
    by_cases hle : n₁ ≤ n
    · rw [if_pos hle]
      by_cases hmem : n - n₁ ∈ Finset.Icc 1 X
      · rw [Finset.sum_eq_single (n - n₁)]
        · rw [if_pos (Nat.add_sub_of_le hle)]
        · intro n₂ _ hne; rw [if_neg (fun hc => hne (by omega))]
        · intro h; exact absurd hmem h
      · have hz : ∀ n₂ ∈ Finset.Icc 1 X, n₁ + n₂ ≠ n := fun n₂ hn₂ hc => hmem (by rwa [show n - n₁ = n₂ by omega])
        rw [Finset.sum_eq_zero fun n₂ hn₂ => if_neg (hz n₂ hn₂)]

        have ht0 : tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) = 0 := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with h0 | hgt
          · have hsub0 : n - n₁ = 0 := by omega
            rw [hsub0, Nat.cast_zero, zero_div]; exact tentW_eq_zero_of_le (by norm_num)
          · exact tentW_eq_zero_of_ge (by
              rw [le_div_iff₀ hXpos]
              have hlt : (X : ℝ) < ((n - n₁ : ℕ) : ℝ) := by exact_mod_cast hgt
              linarith [hXpos])
        rw [ht0, mul_zero, Complex.ofReal_zero]
    · rw [if_neg hle, Complex.ofReal_zero]
      exact Finset.sum_eq_zero fun n₂ _ => if_neg (by omega)
  have hI_full_ge : (1 / 10000 : ℝ) * (X : ℝ) ≤ I_full.re := by
    rw [hI_full_val, Complex.ofReal_re]
    exact tentW_conv_lower hX hn_lo hn_hi

  have harc_eval : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α)) =
      (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_arc t := by
    intro t ht
    rw [harc_eq t ht]
    have hv := hp.valid t ht
    have hrR : (t.2.1 : ℝ) ≠ 0 := by exact_mod_cast (show t.2.1 ≠ 0 by omega)
    have hrew : ∀ α : ℝ,
        M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α)) =
        ((1 / (q : ℝ) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
          (vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))) := by
      intro α; unfold M_arc
      rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul]
      apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      have hphase : e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) *
          e (-((k : ℝ) * α)) =
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ))) *
          e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) := by
        rw [← e_add, ← e_add]
        have hnR : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
        have harg : -((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))) + -((k : ℝ) * α) =
            (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + -((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) +
            ((k * (j : ℤ) : ℤ) : ℝ) := by
          push_cast; rw [hnR]; field_simp [hqpos.ne', hrR]; ring
        rw [harg, e_periodic]
      calc _ = (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) * vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            (e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) * e (-((k : ℝ) * α))) := by ring
        _ = _ := by rw [hphase]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hsub : ((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in t.2.2.1..t.2.2.2,
        vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
          e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) = I_arc t := by
      have hc1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => vSum X (β / (q : ℝ)) ^ 2 * e (-((n : ℝ) * (β / (q : ℝ)))))
        (a := t.2.2.1) (b := t.2.2.2) ((t.1 : ℝ) / (t.2.1 : ℝ))
      have hc2 := intervalIntegral.integral_comp_div
        (f := fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ)))
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) (c := (q : ℝ))
      rw [hc1, hc2 hqpos.ne', Complex.real_smul]
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div_mul_cancel hqC, one_mul]
    calc ((1 / (q : ℝ) : ℝ) : ℂ) *
            (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
            ∫ α in t.2.2.1..t.2.2.2,
              vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
                e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))
        = (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
            (((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in t.2.2.1..t.2.2.2,
              vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
                e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))) := by ring
      _ = _ := by rw [hsub]

  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have htail_bd : ∀ t ∈ fareyArcs Q,
      ‖I_arc t - I_full‖ ≤ 40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2 := by
    intro t ht
    have hv := hp.valid t ht
    have hr1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hv.1
    have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by linarith
    set a₁ : ℝ := (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)
    set b₁ : ℝ := (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)
    have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have ha₁_lo : -1 / 2 ≤ a₁ := by
      dsimp only [a₁]
      have h1 : (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) := hv.2.2.2.2.2.1
      have h2 : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hr1, hQ1R]
      rw [le_div_iff₀ hqpos]; nlinarith only [h1, h2, hq2R]
    have ha₁_hi : a₁ ≤ -(1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) := by
      dsimp only [a₁]
      have h1 : 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 := hv.2.2.2.2.1
      rw [div_le_iff₀ hqpos]
      have h2 : -(1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) * (q : ℝ) = -(1 / (2 * (t.2.1 : ℝ) * (Q : ℝ))) := by
        field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
      linarith
    have hb₁_lo : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ≤ b₁ := by
      dsimp only [b₁]
      have h1 : 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) := hv.2.2.2.2.2.2.1
      rw [le_div_iff₀ hqpos]
      have h2 : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) * (q : ℝ) = 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
      linarith
    have hb₁_hi : b₁ ≤ 1 / 2 := by
      dsimp only [b₁]
      have h1 : t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) := hv.2.2.2.2.2.2.2.1
      have h2 : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hr1, hQ1R]
      rw [div_le_iff₀ hqpos]; nlinarith only [h1, h2, hq2R]
    have hcont : Continuous (fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ))) :=
      ((continuous_vSum X).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hsplit : I_full =
        (∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))) + I_arc t +
        (∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))) := by
      dsimp only [I_full, I_arc]
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hdiff : I_arc t - I_full =
        -(∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))) -
        (∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))) := by
      rw [hsplit]; ring
    rw [hdiff]
    have hδ_pos : 0 < 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) := by positivity
    have hR_bd : ‖∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) := by
      have h1 : ‖∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
          ∫ θ in b₁..(1 / 2 : ℝ), ‖vSum X θ‖ ^ 2 :=
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun θ => vSum X θ ^ 2 * e (-((n : ℝ) * θ))) hb₁_hi).trans_eq
          (intervalIntegral.integral_congr fun θ _ => by rw [norm_mul, norm_pow, norm_e, mul_one])
      have h2 := h1.trans (vSum_sq_tail_bound (n := n) (by omega) (lt_of_lt_of_le hδ_pos hb₁_lo) hb₁_hi le_rfl)
      exact h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hb₁_lo 3) (sq_nonneg _)))
    have hL_bd : ‖∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) := by
      have hch := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ)))
        (a := -a₁) (b := 1 / 2)
      rw [neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hch
      rw [← hch]
      have ha_lo : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ≤ -a₁ := by linarith
      have ha_hi : -a₁ ≤ 1 / 2 := by linarith
      have hconj_v : ∀ θ : ℝ, ‖vSum X (-θ) ^ 2 * e (-((n : ℝ) * (-θ)))‖ = ‖vSum X θ‖ ^ 2 := fun θ => by
        rw [norm_mul, norm_pow, norm_e, mul_one]
        apply congrArg (fun r : ℝ => r ^ 2)
        have hvc : vSum X (-θ) = starRingEnd ℂ (vSum X θ) := by
          unfold vSum; rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => by
            rw [map_mul, Complex.conj_ofReal, ← e_neg]
            apply congrArg (((tentW ((m : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ·)
            apply congrArg e; ring
        rw [hvc, Complex.norm_conj]
      have h1 : ‖∫ θ in (-a₁)..(1 / 2 : ℝ), vSum X (-θ) ^ 2 * e (-((n : ℝ) * (-θ)))‖ ≤
          ∫ θ in (-a₁)..(1 / 2 : ℝ), ‖vSum X θ‖ ^ 2 :=
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun θ => vSum X (-θ) ^ 2 * e (-((n : ℝ) * (-θ)))) ha_hi).trans_eq
          (intervalIntegral.integral_congr fun θ _ => hconj_v θ)
      have h2 := h1.trans (vSum_sq_tail_bound (n := n) (by omega) (lt_of_lt_of_le hδ_pos ha_lo) ha_hi le_rfl)
      exact h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le ha_lo 3) (sq_nonneg _)))
    have htri : ‖-(∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))) -
          (∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ)))‖ ≤
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) +
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) :=
      (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hL_bd hR_bd)
    have hsimp : (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) +
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) =
        (100 / 3 : ℝ) * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2 := by
      field_simp [hXpos.ne', hqpos.ne', hrpos.ne', hQpos.ne']; ring
    rw [hsimp] at htri
    have hnn : 0 ≤ ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2 := by positivity
    rw [mul_div_assoc] at htri ⊢
    nlinarith only [htri, hnn]

  have hLSS_ge : (1 : ℝ) ≤ localSingSeries q n := localSingSeries_ge_one hq2 hq_even hn_even
  have hsum_split :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α))).sum =
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum +
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ t ∈ L, ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α)) =
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_arc t) →
        (L.map fun t => ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α))).sum =
        (L.map fun t => (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum +
        (L.map fun t => (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum := by
      intro L hev
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, hev t List.mem_cons_self]
        rw [ih fun u hu => hev u (List.mem_cons_of_mem _ hu)]; ring
    exact haux (fareyArcs Q) harc_eval
  rw [hsum_split, Complex.add_re]

  let CR : Finset (ℕ × ℕ) := (Finset.range (Q + 1) ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  have hmain_eq :
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum =
      (localSingSeries q n : ℂ) *
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) * I_full := by
    have hmap : ((fareyArcs Q).map fun t =>
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p =>
          (∑ j ∈ Finset.range q, (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ)))) * I_full) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r), ∑ j ∈ Finset.range q,
          (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) * e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ))) =
        if Nat.Coprime r q then
          (localSingSeries q n : ℂ) * ((((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n)
        else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      split_ifs with hcop
      · obtain ⟨q', hcop_q', _, _⟩ := comb_sing_series_factor hq2 hr1 hcop.symm (Nat.coprime_one_left r) n

        haveI : NeZero r := ⟨by omega⟩
        have hu_qr : IsUnit (q : ZMod r) := (ZMod.isUnit_iff_coprime q r).mpr hcop.symm
        let q₀' : ℕ := ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r).val
        have hcongr_p : ∀ p ∈ CR.filter (fun p => p.2 = r),
            ∑ j ∈ Finset.range q, (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ))) =
            (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
              (localSingSeries q n : ℂ) * e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) := by
          intro p hp'
          have hpf := Finset.mem_filter.mp hp'
          have hcr := (Finset.mem_filter.mp hpf.1).2.2
          rw [hpf.2] at hcr ⊢
          obtain ⟨q₁', _, hqq₁, hfac⟩ := comb_sing_series_factor hq2 hr1 hcop.symm hcr n
          rw [hfac]
          have hqeq : e (-(((n * (p.1 * q₁') : ℕ) : ℝ) / (r : ℝ))) = e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) := by
            have hqq₀ : (q * q₀') % r = 1 % r := by
              have hZ : ((q * q₀' : ℕ) : ZMod r) = (1 : ZMod r) := by
                push_cast; dsimp only [q₀']; rw [ZMod.natCast_zmod_val]
                have h1 : ((hu_qr.unit : (ZMod r)ˣ) : ZMod r) * ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := Units.mul_inv hu_qr.unit
                rwa [hu_qr.unit_spec] at h1
              have h1 := congrArg ZMod.val hZ
              have hv1 : (1 : ZMod r).val = 1 % r := by rw [← Nat.cast_one, ZMod.val_natCast]
              rw [ZMod.val_natCast, hv1] at h1; exact h1
            have hmod : q₁' % r = q₀' % r := by
              have hZ : (q : ZMod r) * (q₁' : ZMod r) = (q : ZMod r) * (q₀' : ZMod r) := by
                have h1 : ((q * q₁' : ℕ) : ZMod r) = ((q * q₀' : ℕ) : ZMod r) :=
                  (ZMod.natCast_eq_natCast_iff' _ _ r).mpr (hqq₁.trans hqq₀.symm)
                simpa using h1
              have h2 : (q₁' : ZMod r) = (q₀' : ZMod r) := hu_qr.mul_left_cancel hZ
              exact (ZMod.natCast_eq_natCast_iff' _ _ r).mp h2
            have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            set t : ℤ := ((q₁' / r : ℕ) : ℤ) - ((q₀' / r : ℕ) : ℤ)
            have ht : (q₁' : ℤ) - (q₀' : ℤ) = (r : ℤ) * t := by
              have h1 : (q₁' : ℤ) = ((q₁' % r : ℕ) : ℤ) + (r : ℤ) * ((q₁' / r : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mod_add_div q₁' r).symm
              have h2 : (q₀' : ℤ) = ((q₀' % r : ℕ) : ℤ) + (r : ℤ) * ((q₀' / r : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mod_add_div q₀' r).symm
              dsimp only [t]; rw [h1, h2, hmod]; ring
            set sh : ℤ := -(((n * p.1 : ℕ) : ℤ) * t)
            have harg : -(((n * (p.1 * q₁') : ℕ) : ℝ) / (r : ℝ)) =
                -(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
              have htR : (q₁' : ℝ) - (q₀' : ℝ) = (r : ℝ) * (t : ℝ) := by exact_mod_cast ht
              dsimp only [sh]
              rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
              field_simp [hrR]
              linear_combination -((n : ℝ) * (p.1 : ℝ)) * htR
            rw [harg, e_periodic]
          rw [hqeq]; ring
        rw [Finset.sum_congr rfl hcongr_p, ← Finset.mul_sum]
        have hsum_e : ∑ p ∈ CR.filter (fun p => p.2 = r), e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) =
            ramanujanSum r n := by
          rw [ramanujanSum_eq_ofReal_re hr1 n, ← Complex.conj_ofReal, ← ramanujanSum_eq_ofReal_re hr1 n]
          unfold ramanujanSum; rw [map_sum]
          have hcop_q₀ : Nat.Coprime q₀' r := by
            refine (ZMod.isUnit_iff_coprime q₀' r).mp ?_
            dsimp only [q₀']; rw [ZMod.natCast_zmod_val]; exact (hu_qr.unit⁻¹).isUnit
          let uq₀ : (ZMod r)ˣ := ZMod.unitOfCoprime q₀' hcop_q₀
          refine Finset.sum_bij (fun p _ => if (p.1 * q₀') % r = 0 then r else (p.1 * q₀') % r)
            (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun b hb => ?_) (fun p _ => ?_)
          · have hpf := Finset.mem_filter.mp hp'
            have hcr := (Finset.mem_filter.mp hpf.1).2.2
            rw [hpf.2] at hcr
            have hcop_prod : Nat.Coprime (p.1 * q₀') r := hcr.mul_left hcop_q₀
            have hcop_mod : Nat.Coprime ((p.1 * q₀') % r) r := by
              unfold Nat.Coprime
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop_prod
            split_ifs with h0
            · rw [h0] at hcop_mod
              have hr_eq : r = 1 := (Nat.coprime_zero_left r).mp hcop_mod
              rw [hr_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.mod_lt _ hr1).le⟩, hcop_mod⟩
          · have haf := Finset.mem_filter.mp ha
            have hbf := Finset.mem_filter.mp hb
            have haI := (Finset.mem_filter.mp haf.1).2.1
            have hbI := (Finset.mem_filter.mp hbf.1).2.1
            rw [haf.2] at haI; rw [hbf.2] at hbI
            have hmod_eq : (a.1 * q₀') % r = (b.1 * q₀') % r := by
              have hlt1 := Nat.mod_lt (a.1 * q₀') hr1
              have hlt2 := Nat.mod_lt (b.1 * q₀') hr1
              split_ifs at hab <;> omega
            have hZ : (a.1 : ZMod r) * (q₀' : ZMod r) = (b.1 : ZMod r) * (q₀' : ZMod r) := by
              have := (ZMod.natCast_eq_natCast_iff' (a.1 * q₀') (b.1 * q₀') r).mpr hmod_eq
              simpa using this
            have ha1 : (a.1 : ZMod r) = (b.1 : ZMod r) :=
              ((ZMod.isUnit_iff_coprime q₀' r).mpr hcop_q₀).mul_right_cancel hZ
            have hval := congrArg ZMod.val ha1
            rw [ZMod.val_natCast_of_lt haI, ZMod.val_natCast_of_lt hbI] at hval
            exact Prod.ext hval (haf.2.trans hbf.2.symm)
          · have hbf := Finset.mem_filter.mp hb
            have hbI := Finset.mem_Icc.mp hbf.1
            let cZ : ZMod r := (b : ZMod r) * (uq₀⁻¹ : (ZMod r)ˣ)
            have hc_cop : Nat.Coprime cZ.val r := by
              refine (ZMod.isUnit_iff_coprime cZ.val r).mp ?_
              rw [ZMod.natCast_zmod_val]; exact ((ZMod.isUnit_iff_coprime b r).mpr hbf.2).mul (uq₀⁻¹).isUnit
            have hclt : cZ.val < r := ZMod.val_lt cZ
            refine ⟨(cZ.val, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), hr⟩, hclt, hc_cop⟩, rfl⟩, ?_⟩
            have hprodZ : ((cZ.val * q₀' : ℕ) : ZMod r) = (b : ZMod r) := by
              push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [cZ]
              have hq₀_eq : (q₀' : ZMod r) = (uq₀ : (ZMod r)ˣ) := by simp [uq₀]
              rw [hq₀_eq, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
            have hval := congrArg ZMod.val hprodZ
            rw [ZMod.val_natCast] at hval
            by_cases hbr : b = r
            · subst hbr; rw [ZMod.natCast_self, ZMod.val_zero] at hval; simp [hval]
            · rw [ZMod.val_natCast_of_lt (by omega)] at hval
              rw [hval, if_neg (by omega)]
          · rw [← e_neg]
            have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            set A : ℕ := p.1 * q₀'
            have hdiv : (A : ℝ) = ((A % r : ℕ) : ℝ) + (r : ℝ) * ((A / r : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div A r).symm
            split_ifs with h0
            · set sh : ℤ := (n : ℤ) - ((n * (A / r) : ℕ) : ℤ)
              have harg : -(((n * A : ℕ) : ℝ) / (r : ℝ)) =
                  -(((r * n : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
                dsimp only [sh]
                rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul n A, hdiv, h0,
                  Nat.cast_zero, zero_add, Nat.cast_mul r n, Nat.cast_mul n (A / r)]
                field_simp [hrR]; ring
              rw [harg, e_periodic]
            · set sh : ℤ := -((n * (A / r) : ℕ) : ℤ)
              have harg : -(((n * A : ℕ) : ℝ) / (r : ℝ)) =
                  -((((A % r) * n : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
                dsimp only [sh]
                rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul n A, hdiv, Nat.cast_mul (A % r) n, Nat.cast_mul n (A / r)]
                field_simp [hrR]; ring
              rw [harg, e_periodic]
        rw [hsum_e]; ring
      · refine Finset.sum_eq_zero fun p hp' => Finset.sum_eq_zero fun j _ => ?_
        have hpf := Finset.mem_filter.mp hp'
        have hcr := (Finset.mem_filter.mp hpf.1).2.2
        rw [hpf.2] at hcr ⊢
        rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcr (fun hc => hcop hc.symm) j, zero_pow two_ne_zero]; simp
    rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_filter, ← Finset.mul_sum]

  have hmain_ge : localSingSeries q n * ((1 / 20000 : ℝ) * (X : ℝ)) ≤
      (((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum).re := by
    rw [hmain_eq]
    have hsing_real : (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) =
        (((∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re : ℝ) : ℂ) := by
      rw [Complex.re_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      rw [ramanujanSum_eq_ofReal_re hr1 n, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hI_real : I_full = (I_full.re : ℂ) := by rw [hI_full_val, Complex.ofReal_re]
    rw [hsing_real, hI_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hcs := coprime_singular_series_ge_half hq_even hn_even hQ1
    have hprod : (1 / 2 : ℝ) * ((1 / 10000 : ℝ) * (X : ℝ)) ≤
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re * I_full.re :=
      mul_le_mul hcs hI_full_ge (by positivity) (by linarith)
    calc localSingSeries q n * ((1 / 20000 : ℝ) * (X : ℝ))
        = localSingSeries q n * ((1 / 2 : ℝ) * ((1 / 10000 : ℝ) * (X : ℝ))) := by ring
      _ ≤ localSingSeries q n * (_ * I_full.re) := mul_le_mul_of_nonneg_left hprod (by linarith)
      _ = _ := by ring

  have htail_norm :
      ‖((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum‖ ≤
      localSingSeries q n * ((1 / 100000 : ℝ) * (X : ℝ)) := by

    have hlist_norm : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f : ℕ × ℕ × ℝ × ℝ → ℂ),
        ‖(L.map f).sum‖ ≤ (L.map fun t => ‖f t‖).sum := by
      intro L f; induction L with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
    refine (hlist_norm _ _).trans ?_
    have hterm_le : ∀ t ∈ fareyArcs Q,
        ‖(∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)‖ ≤
        localSingSeries q n *
          (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) := by
      intro t ht
      have hv := hp.valid t ht
      rw [norm_mul]
      by_cases hcop : Nat.Coprime q t.2.1
      · obtain ⟨q', _, _, hfac⟩ := comb_sing_series_factor hq2 hv.1 hcop hv.2.2.2.1 n
        rw [hfac, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
        have h1 := mul_le_mul_of_nonneg_left (htail_bd t ht) (by positivity : (0 : ℝ) ≤
          ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * localSingSeries q n)
        linarith
      · have hz : ∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ))) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [combCoef_eq_zero_of_not_coprime hq1 hv.1 hv.2.2.2.1 hcop j, zero_pow two_ne_zero]; simp
        rw [hz, norm_zero, zero_mul]; positivity
    have hsum_le : ((fareyArcs Q).map fun t => ‖(∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)‖).sum ≤
        ((fareyArcs Q).map fun t => localSingSeries q n *
          (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2))).sum := by
      have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f g : ℕ × ℕ × ℝ × ℝ → ℝ),
          (∀ t ∈ L, f t ≤ g t) → (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hle; induction L with
        | nil => simp
        | cons t ts ih => simp only [List.map_cons, List.sum_cons]; linarith [hle t List.mem_cons_self, ih fun u hu => hle u (List.mem_cons_of_mem _ hu)]
      exact haux (fareyArcs Q) _ _ hterm_le
    refine hsum_le.trans ?_
    have hmap : ((fareyArcs Q).map fun t => localSingSeries q n *
          (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2))) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p => localSingSeries q n *
          (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2))) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r),
          (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) ≤
        (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 5 / (X : ℝ) ^ 2) *
          (((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      have hcongr : ∀ p ∈ CR.filter (fun p => p.2 = r),
          (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) =
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) := fun p hp' => by
        rw [(Finset.mem_filter.mp hp').2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : (CR.filter (fun p => p.2 = r)).card = Nat.totient r := by
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_bij (fun p _ => p.1) (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun c hc => ?_)
        · have hpf := Finset.mem_filter.mp hp'
          have hpC := (Finset.mem_filter.mp hpf.1).2; rw [hpf.2] at hpC
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpC.1, hpC.2.symm⟩
        · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · have hcf := Finset.mem_filter.mp hc
          have hcr := Finset.mem_range.mp hcf.1
          exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), hr⟩, hcr, hcf.2.symm⟩, rfl⟩, rfl⟩
      rw [hcard]
      have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
      have hr_le_Q : (r : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hrQ) 2
      have heq : (Nat.totient r : ℝ) * (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
          (40 * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) =
          (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 3 * (r : ℝ) ^ 2 / (X : ℝ) ^ 2) *
            (((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)) := by
        field_simp [htot_ne, hXpos.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hnn : 0 ≤ 40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 3 := by positivity
      nlinarith only [hr_le_Q, hnn]
    refine (Finset.sum_le_sum hinner_r).trans ?_
    rw [← Finset.mul_sum]
    have hsum_r := sum_mu_sq_mul_self_div_totient_le Q
    have hqQ2 : (q : ℝ) * (Q : ℝ) ^ 2 ≤ (X : ℝ) / 32000 := by
      have h1 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
      nlinarith only [hQsq_le, h1, hqpos]
    calc (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 5 / (X : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)
        ≤ (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 5 / (X : ℝ) ^ 2) * (3 * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = 120 * ((q : ℝ) * (Q : ℝ) ^ 2) ^ 3 / (X : ℝ) ^ 2 := by ring
      _ ≤ 120 * ((X : ℝ) / 32000) ^ 3 / (X : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqQ2 3) (by norm_num)) (sq_nonneg _)
      _ = (120 / 32000 ^ 3 : ℝ) * (X : ℝ) := by field_simp [hXpos.ne']
      _ ≤ (1 / 100000 : ℝ) * (X : ℝ) := by nlinarith only [hXpos]
  have hre_ge_neg : -(localSingSeries q n * ((1 / 100000 : ℝ) * (X : ℝ))) ≤
      (((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum).re := by
    have h1 := Complex.abs_re_le_norm (((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum)
    have h2 := (neg_le_abs _).trans (h1.trans htail_norm)
    linarith
  have hnet : localSingSeries q n * ((1 / 40000 : ℝ) * (X : ℝ)) ≤
      localSingSeries q n * ((1 / 20000 : ℝ) * (X : ℝ)) - localSingSeries q n * ((1 / 100000 : ℝ) * (X : ℝ)) := by
    have hnn : 0 ≤ localSingSeries q n * (X : ℝ) := by nlinarith only [hLSS_ge, hXpos]
    linarith
  have hfinal : (1 / 40000 : ℝ) * (X : ℝ) ≤ localSingSeries q n * ((1 / 40000 : ℝ) * (X : ℝ)) := by
    nlinarith only [hLSS_ge, hXpos]
  linarith

end SingleN2sMain
end
end Reused4

section Reused5
open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace SingleN2sSelberg

abbrev GRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2


def zetaLowZeroFinset : Finset ℂ :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose

lemma mem_zetaLowZeroFinset {s : ℂ} :
    s ∈ zetaLowZeroFinset ↔
      0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ 3 ∧
        (1 : DirichletCharacter ℂ 1).LFunction s = 0 :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose_spec s

def zetaLowZeroConst : ℝ :=
  ((∑ ρ ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction ρ : ℕ) : ℝ)

lemma zetaLowZeroConst_nonneg : 0 ≤ zetaLowZeroConst := Nat.cast_nonneg _


lemma primitive_unit_zero_count_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) :
    ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) ≤
      zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|t| + 3)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_nn : 0 ≤ Real.log (96 * (q : ℝ) * (|t| + 3)) := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg t]
  by_cases ht : (5 / 2 : ℝ) ≤ |t|
  · have h1 := primitive_window_order_le χ hχ t ht Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
    have hz0 := zetaLowZeroConst_nonneg
    have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
        ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
    rw [hnat]
    linarith
  · push_neg at ht
    by_cases h1 : χ = 1
    · subst h1
      have hqeq : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hχ.symm
      subst hqeq
      have hsub : Z ⊆ zetaLowZeroFinset := by
        intro z hz
        obtain ⟨hre, him, hzero⟩ := hZ z hz
        rw [mem_zetaLowZeroFinset]
        refine ⟨by linarith, by linarith, ?_, hzero⟩
        have htri : |z.im| ≤ |z.im - t| + |t| := by
          have := abs_add_le (z.im - t) t
          simpa [sub_add_cancel] using this
        linarith
      have hle : (∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z) ≤
          ∑ z ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z :=
        Finset.sum_le_sum_of_subset hsub
      have hleR : ((∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℕ) : ℝ) ≤
          zetaLowZeroConst := by dsimp [zetaLowZeroConst]; exact_mod_cast hle
      linarith
    · have h2 := nonprincipal_window_order_le χ h1 t Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
      have hz0 := zetaLowZeroConst_nonneg
      have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
          ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
      rw [hnat]
      linarith


lemma norm_mellin_le_exp {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    ‖mellin δ s‖ ≤ Real.exp (δ * |s.re|) := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ s hδ hs]
  exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int δ s hδ


lemma norm_mellin_one_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖mellin δ 1 - 1‖ ≤ 2 * δ := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ 1 hδ one_ne_zero]
  have h1 : (1 : ℂ) = ∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1 := by
    simp only [mul_one, intervalIntegral.integral_ofReal]
    rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ]
    simp
  have hf : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ))) := by
    fun_prop
  have hg : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1) := by
    fun_prop
  have hsub := (intervalIntegral.integral_sub (μ := volume)
    (hf.intervalIntegrable (-δ) δ) (hg.intervalIntegrable (-δ) δ)).symm
  rw [← h1] at hsub
  rw [hsub]
  calc
    ‖∫ v in (-δ)..δ,
        ((((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
         (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1)‖
      ≤ ∫ v in (-δ)..δ,
          ‖(((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
           (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ) * (2 * δ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_norm.comp (hf.sub hg)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun v : ℝ => (1 / δ) * (1 - |v| / δ) * (2 * δ)).intervalIntegrable _ _) ?_
        intro v hv
        have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
        have hker : 0 ≤ (1 / δ) * (1 - |v| / δ) :=
          Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ habs
        rw [← mul_sub, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hker]
        apply mul_le_mul_of_nonneg_left _ hker
        rw [show Complex.exp (v : ℂ) - 1 = ((Real.exp v - 1 : ℝ) : ℂ) by
          rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hup : Real.exp v - 1 ≤ 2 * δ := by
          have h1e := Real.exp_bound (x := v) (n := 1) (by linarith : |v| ≤ 1) (by omega)
          simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            pow_one, Nat.factorial_one, mul_one] at h1e
          have h2 : |Real.exp v - 1| ≤ 2 * |v| := by
            have h3 : (2 : ℝ) * |v| = |v| * ((1 + 1) / (1 * 1)) := by ring
            have h4 : |Real.exp v - 1| ≤ |v| * ((1 + 1 : ℕ) / ((1 : ℕ).factorial * (1 : ℕ))) := by
              simpa [sub_eq_add_neg] using h1e
            norm_num at h4
            linarith
          have := le_abs_self (Real.exp v - 1)
          linarith
        have hlo : -(2 * δ) ≤ Real.exp v - 1 := by
          have := Real.add_one_le_exp v
          have := neg_le_of_abs_le habs
          linarith
        exact abs_le.mpr ⟨hlo, hup⟩
    _ = (∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ)) * (2 * δ) :=
        intervalIntegral.integral_mul_const _ _
    _ = 2 * δ := by
        rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ, one_mul]



lemma smoothed_diff_explicit_formula (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x h δ T : ℝ} (hx : 4 ≤ x) (hh : 0 < h) (hhx : h ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) ∧
      ‖mangoldtSum χ H -
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
          ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ))‖ ≤
        5 * (Real.log (x + h) + δ - 1 / 8) +
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
  intro H
  classical
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ T
  refine ⟨Z, hZ, ?_⟩
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_gt_d9]
  have hlogxh : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha_le : (1 / 8 : ℝ) ≤ min (Real.log (x + h) - δ) (Real.log x - δ) :=
    le_min (by linarith) (by linarith)
  have hb_le : max (Real.log (x + h) + δ) (Real.log x + δ) ≤ Real.log (x + h) + δ :=
    max_le le_rfl (by linarith)
  have hab : (1 / 8 : ℝ) ≤ Real.log (x + h) + δ := by linarith
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log (x + h)) (c₀ := Real.log x) hδ hδ t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log (x + h) + δ) :=
    difference_tsupport hδ hδ ha_le hb_le
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log (x + h) + δ) :=
    laplace_difference_cubic_decay hδ hδ ha_le hb_le
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)

  have hlap : ∀ {z : ℂ}, z ≠ 0 →
      laplaceTransform H z = ((((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) * mellin δ z) / z := by
    intro z hz
    change laplace (difference (Real.log (x + h)) δ (Real.log x) δ) z = _
    rw [laplace_difference hδ hδ hz]
    have hex1 : Complex.exp ((Real.log (x + h) : ℂ) * z) = ((x + h : ℝ) : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    have hex2 : Complex.exp ((Real.log x : ℂ) * z) = (x : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    rw [hex1, hex2]; ring
  have hlap1 : laplaceTransform H 1 = (h : ℂ) * mellin δ 1 := by
    rw [hlap one_ne_zero, Complex.cpow_one, Complex.cpow_one, div_one]
    push_cast; ring

  have hdirOrder : ∀ {z : ℂ}, z.re < 1 →
      dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    intro z hz
    have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he; norm_num [he] at hz))
    have hm := meromorphicOrderAt_dirichletL_ne_top χ z
    rw [ha.meromorphicOrderAt_eq] at hm
    have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => by simp [ht] at hm
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
    simp
  have hcrit_eq : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z =
      criticalWeighted χ (laplaceTransform H) z := by
    intro z
    by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
    · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
      · simp only [criticalWeighted, hz.1, hz.2, hzero, and_self, ↓reduceIte, dirichletCriticalZeroTerm, hz]
        rw [
          hdirOrder hz.2, Int.cast_natCast]
      · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
        have horder := (ha.analyticOrderAt_eq_zero).2 hzero
        simp [criticalWeighted, hzero, dirichletCriticalZeroTerm, hz, hdirOrder hz.2,
          analyticOrderNatAt, horder]
    · rw [criticalWeighted, if_neg (fun h' => hz ⟨h'.1, h'.2.1⟩), dirichletCriticalZeroTerm, if_neg hz]

  let V (z : ℂ) : ℂ := if z ∈ Z then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z else 0
  let U (z : ℂ) : ℂ := if T < |z.im| then criticalWeighted χ (laplaceTransform H) z else 0
  let A : ℝ := 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU_spec : ∀ z : ℂ, ‖U z‖ ≠ 0 → z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by by_contra h'; exact hz (by simp [U, h'])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      by_contra h'; exact hz (by simp [U, hTz, criticalWeighted, h'])
    have hRe : z.re = 1 / 2 := hGRH q χ z hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hzne : z ≠ 0 := fun h' => by simp [h'] at hRoot
    have hnorm_z : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hM : ‖mellin δ z‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2) := by
      have h1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hzne
      rw [hRe, show |((1 / 2 : ℝ))| = 1 / 2 by norm_num, mul_one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hnorm_z 2) (by positivity)))
    have hcp1 : ‖((x + h : ℝ) : ℂ) ^ z‖ = Real.sqrt (x + h) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hcp2 : ‖(x : ℂ) ^ z‖ = Real.sqrt x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hdiff_cp : ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 2 * Real.sqrt (x + h) := by
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ z‖ + ‖(x : ℂ) ^ z‖ := norm_sub_le _ _
        _ = Real.sqrt (x + h) + Real.sqrt x := by rw [hcp1, hcp2]
        _ ≤ Real.sqrt (x + h) + Real.sqrt (x + h) :=
            by linarith [Real.sqrt_le_sqrt (show x ≤ x + h by linarith)]
        _ = 2 * Real.sqrt (x + h) := by ring
    have hlap_bd : ‖laplaceTransform H z‖ ≤ A / |z.im| ^ 3 := by
      rw [hlap hzne, norm_div, norm_mul]
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ * ‖mellin δ z‖ / ‖z‖
          ≤ (2 * Real.sqrt (x + h)) * (4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2)) / |z.im| := by
            refine div_le_div₀ (by positivity) (mul_le_mul hdiff_cp hM (norm_nonneg _) (by positivity)) hi hnorm_z
        _ = A / |z.im| ^ 3 := by dsimp [A]; field_simp [hδ.ne', hi.ne']; ring
    dsimp only [U]
    rw [if_pos hTz, criticalWeighted, if_pos hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hlap_bd (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbd⟩ := primitive_tsum_tail_norm_bound χ hχ hT hA (fun z => ‖U z‖) (fun _ => norm_nonneg _) hU_spec
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) (fun z hz => if_neg hz)
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z := by
    rw [tsum_eq_sum (s := Z) (fun z hz => if_neg hz)]
    exact Finset.sum_congr rfl fun z hz => if_pos hz
  have hsplit : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z = V z + U z := by
    intro z
    rw [hcrit_eq z]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [if_pos (hZz.mpr ht), if_neg (not_lt.mpr ht), criticalWeighted, if_pos hRoot, add_zero]
      · rw [if_neg (fun h' => (not_le.mpr ht) (hZz.mp h')), if_pos ht, criticalWeighted, if_pos hRoot, zero_add]
    · have hZz : z ∉ Z := fun hm => by
        have h' := (hZ z).mp hm; exact hRoot ⟨h'.1, h'.2.1, h'.2.2.2⟩
      simp [criticalWeighted, hRoot, U, V, hZz]
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) = (∑' z, V z) + (∑' z, U z) := by
    simp_rw [hsplit]
    exact hVsum.tsum_add hUsum.of_norm
  have hV_final : (∑' z, V z) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ) := by
    rw [hVeq]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρne : ρ ≠ 0 := fun h' => by have := ((hZ ρ).mp hρ).1; simp [h'] at this
    rw [hlap hρne]

  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log (x + h) + δ - 1 / 8) := by
    change ‖∑' n, laplace H (dirichletTrivialZero χ n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp (norm_difference_le_one hδ hδ)
      (dirichletTrivialZero χ) ?_
    intro n
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re] <;> linarith
  have hif1 : (if q = 1 then laplaceTransform H 1 else 0) = if q = 1 then (h : ℂ) * mellin δ 1 else 0 := by
    split_ifs <;> simp [hlap1]
  rw [hmain, hcrit, hV_final, hif1]
  have halg :
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑' n, laplaceTransform H (dirichletTrivialZero χ n) -
        ((∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) + ∑' z, U z)) -
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      -(∑' n, laplaceTransform H (dirichletTrivialZero χ n)) + -(∑' z, U z) := by ring
  rw [halg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  exact add_le_add htriv ((norm_tsum_le_tsum_norm hUsum).trans hUbd)



lemma norm_mangoldtSum_diff_sub_sharp_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X x h δ : ℝ} (hX : 10 ≤ X) (hx : 4 ≤ x) (hh : 0 < h) (hxh : x + h ≤ 3 * X)
    (hδ : δ = 1 / (100 * X)) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    let Nmax := ⌊4 * X⌋₊
    ‖mangoldtSum χ H -
      ∑ n ∈ Finset.Icc 1 Nmax,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0‖ ≤
      6 * Real.log (4 * X) := by
  intro H Nmax
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_hi : Real.exp δ * (x + h) ≤ 4 * X := by
    have h1 : Real.exp δ ≤ 1 + 2 * δ := by
      have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one] at h2
      have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
      norm_num at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have h2 : (1 + 2 * δ) * (x + h) ≤ 4 * X := by
      have : 2 * δ * (x + h) ≤ 1 := by
        rw [hδ]; field_simp [show X ≠ 0 by linarith]; linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h2
  have hmang_fin : mangoldtSum χ H =
      ∑ n ∈ Finset.Icc 1 Nmax,
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) := by
    unfold mangoldtSum
    rw [tsum_eq_sum (s := Finset.Icc 1 Nmax)]
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : Nmax < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨by omega, not_lt.mp hle⟩)
      have hn_gt : 4 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
      have h1 : Real.exp δ * (x + h) < (n : ℝ) := lt_of_le_of_lt hexp_hi hn_gt
      have h2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
        exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr h1.le)
      have h3 : δ ≤ Real.log (n : ℝ) - Real.log x := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith)
        linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]
        rw [window_eq_zero hδpos h2, window_eq_zero hδpos h3, sub_self]
      rw [hH0, Complex.ofReal_zero, mul_zero]
  rw [hmang_fin, ← Finset.sum_sub_distrib]

  let B := (Finset.Icc 1 Nmax).filter (fun n : ℕ =>
    (Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
    (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h)))
  have hzero_off : ∀ n ∈ Finset.Icc 1 Nmax, n ∉ B →
      (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) = 0 := by
    intro n hn hnB
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnot : ¬ ((Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
        (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))) := by
      intro h'; exact hnB (Finset.mem_filter.mpr ⟨hn, h'⟩)
    have hnx : (n : ℝ) ≤ Real.exp (-δ) * x ∨ Real.exp δ * x ≤ (n : ℝ) := by
      by_contra hc; push_neg at hc; exact hnot (Or.inl hc)
    have hnxh : (n : ℝ) ≤ Real.exp (-δ) * (x + h) ∨ Real.exp δ * (x + h) ≤ (n : ℝ) := by
      by_contra hc; push_neg at hc; exact hnot (Or.inr hc)
    have hex_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hex_gt1 : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδpos
    rcases hnx with hlo_x | hhi_x
    ·
      have hlt_x : (n : ℝ) < x := lt_of_le_of_lt hlo_x (by nlinarith)
      have hlog1 : Real.log (n : ℝ) - Real.log x ≤ -δ := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_x)
      have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith); linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_one hlog1, sub_self]
      rw [hH0, if_neg (by intro hc; linarith [hc.1])]; simp
    · rcases hnxh with hlo_xh | hhi_xh
      ·
        have hgt_x : x < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_x
        have hle_xh : (n : ℝ) ≤ x + h := hlo_xh.trans (by nlinarith)
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
          exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_xh)
        have hH1 : H (Real.log (n : ℝ)) = 1 := by
          dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_zero hδpos hlog1, sub_zero]
        rw [hH1, if_pos ⟨hgt_x, hle_xh⟩]; simp
      ·
        have hgt_xh : x + h < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_xh
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_xh)
        have hH0 : H (Real.log (n : ℝ)) = 0 := by
          dsimp only [H, difference]; rw [window_eq_zero hδpos hlog2, window_eq_zero hδpos hlog1, sub_self]
        rw [hH0, if_neg (by intro hc; linarith [hc.2])]; simp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_off]

  have hinterval_card : ∀ y : ℝ, 0 < y → y ≤ 3 * X →
      ((Finset.Icc 1 Nmax).filter (fun n : ℕ =>
        Real.exp (-δ) * y < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * y)).card ≤ 1 := by
    intro y hy hyX
    have hgap : Real.exp δ * y - Real.exp (-δ) * y < 1 := by
      have he1 : Real.exp δ ≤ 1 + 2 * δ := by
        have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at h2
        have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
        norm_num at h2; rw [abs_of_pos hδpos] at h2; linarith
      have he2 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have hdiff : Real.exp δ - Real.exp (-δ) ≤ 3 * δ := by linarith
      calc Real.exp δ * y - Real.exp (-δ) * y
          = (Real.exp δ - Real.exp (-δ)) * y := by ring
        _ ≤ (3 * δ) * (3 * X) := mul_le_mul hdiff hyX hy.le (by positivity)
        _ = 9 / 100 := by rw [hδ]; field_simp [show X ≠ 0 by linarith]; ring
        _ < 1 := by norm_num
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hab1 : (a : ℝ) - (b : ℝ) < 1 := by linarith
    have hab2 : (b : ℝ) - (a : ℝ) < 1 := by linarith
    have hle1 : a ≤ b := by
      by_contra hlt; have : b + 1 ≤ a := by omega
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have hle2 : b ≤ a := by
      by_contra hlt; have : a + 1 ≤ b := by omega
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    omega
  have hB_card : B.card ≤ 2 := by
    let B1 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x)
    let B2 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))
    have hsub : B ⊆ B1 ∪ B2 := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h2⟩)
    calc B.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
      _ ≤ B1.card + B2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hinterval_card x (by linarith) (by linarith)) (hinterval_card (x + h) (by linarith) hxh)
      _ = 2 := rfl
  calc
    ‖∑ n ∈ B, ((χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖
      ≤ ∑ n ∈ B, ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (2 * Real.log (4 * X)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (4 * X) := by
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          apply Real.log_le_log (by exact_mod_cast hnI.1)
          exact (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by positivity))
        have hχ_le : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hH_le : ‖(H (Real.log (n : ℝ)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real]; exact norm_difference_le_one hδpos hδpos _
        have hterm1 : ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ)‖ ≤
            Real.log (4 * X) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n * ‖(H (Real.log (n : ℝ)) : ℂ)‖
              ≤ 1 * Real.log (4 * X) * 1 := by
                have h1 := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
                exact mul_le_mul h1 hH_le (norm_nonneg _) (mul_nonneg zero_le_one (Real.log_nonneg (by linarith)))
            _ = Real.log (4 * X) := by ring
        have hterm2 : ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
              χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ ≤ Real.log (4 * X) := by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
                ≤ 1 * Real.log (4 * X) := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
              _ = Real.log (4 * X) := one_mul _
          · rw [norm_zero]; exact Real.log_nonneg (by linarith)
        exact (norm_sub_le _ _).trans (by linarith)
    _ = (B.card : ℝ) * (2 * Real.log (4 * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * Real.log (4 * X)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
    _ ≤ 6 * Real.log (4 * X) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * X by linarith)]



lemma gaussian_exp_sum_L2_bound (Z : Finset ℂ) (c : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 4) :
    ∫ u in a..b, ‖∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      500 * ∑ k ∈ Z.image (fun ρ => ⌊ρ.im⌋),
        (∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), ‖c ρ‖) ^ 2 := by
  let u₀ : ℝ := (a + b) / 2
  let f (u : ℝ) : ℂ := ∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop

  have hdom : ∀ u ∈ Set.Icc a b,
      ‖f u‖ ^ 2 ≤ Real.exp 2 * (Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) := by
    intro u hu
    have hdu : |u - u₀| ≤ 2 := by
      rw [abs_le]; dsimp only [u₀]; constructor <;> linarith [hu.1, hu.2]
    have hsq : (u - u₀) ^ 2 / 2 ≤ 2 := by
      have : (u - u₀) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |u - u₀| ≤ |(2 : ℝ)| by simpa using hdu)
        norm_num at this; exact this
      linarith
    have h1 : 1 ≤ Real.exp 2 * Real.exp (-((u - u₀) ^ 2 / 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖f u‖ ^ 2 = 1 * ‖f u‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.exp 2 * Real.exp (-((u - u₀) ^ 2 / 2))) * ‖f u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring

  have hgauss_term : ∀ (γ : ℝ),
      ∫ u : ℝ, Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ) =
      Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt (2 * Real.pi) * Real.exp (-(γ ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro γ
    have hshift :
        (∫ u : ℝ, Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) =
        ∫ v : ℝ, Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) := by
      have h0 := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) u₀
      simp only [add_sub_cancel_right] at h0
      exact h0.symm
    rw [hshift]
    have hfactor : ∀ v : ℝ,
        Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) =
        Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ)) * Complex.exp (-((1 / 2 : ℂ)) * (v : ℂ) ^ 2)) := by
      intro v
      have h1 : Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) = Complex.exp (-((1 / 2 : ℂ)) * (v : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1, h2, mul_assoc]
    simp_rw [hfactor]
    rw [MeasureTheory.integral_const_mul]
    have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
    have hfg := fourierIntegral_gaussian hb (γ : ℂ)
    rw [hfg]
    congr 1
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      symm
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      congr 1
      · push_cast; ring
      · push_cast; ring
    have h2 : Complex.exp (-(γ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) = (Real.exp (-(γ ^ 2 / 2)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, Complex.ofReal_mul]
  have hint_pair : ∀ (ρ₁ ρ₂ : ℂ),
      Integrable (fun u : ℝ =>
        (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
          (Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ))) := by
    intro ρ₁ ρ₂
    have hreal_int : Integrable (fun u : ℝ => ‖c ρ₁ * starRingEnd ℂ (c ρ₂)‖ * Real.exp (-((u - u₀) ^ 2 / 2))) := by
      have h0 : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))) := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using h0.comp_sub_right u₀
      exact h1.const_mul _
    refine hreal_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, le_refl]
  have hint_fn : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) := by
    have hbound_f : ∃ M : ℝ, ∀ u : ℝ, ‖f u‖ ^ 2 ≤ M := by
      refine ⟨(∑ ρ ∈ Z, ‖c ρ‖) ^ 2, fun u => ?_⟩
      have h1 : ‖f u‖ ≤ ∑ ρ ∈ Z, ‖c ρ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    obtain ⟨M, hM⟩ := hbound_f
    have h0 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * M) := by
      have hbase : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))) := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using hbase.comp_sub_right u₀
      exact h1.mul_const M
    refine h0.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hM u) (Real.exp_pos _).le
  have hstep1 :
      ∫ u in a..b, ‖f u‖ ^ 2 ≤ Real.exp 2 * ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 := by
    calc ∫ u in a..b, ‖f u‖ ^ 2
        ≤ ∫ u in a..b, Real.exp 2 * (Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hab
            ((continuous_norm.comp hf_cont |>.pow 2).intervalIntegrable a b)
            ((continuous_const.mul ((by fun_prop : Continuous fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))).mul
              (continuous_norm.comp hf_cont |>.pow 2))).intervalIntegrable a b)
            hdom
      _ = Real.exp 2 * ∫ u in a..b, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp 2 * ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [intervalIntegral.integral_of_le hab]
          exact setIntegral_le_integral hint_fn (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

  have hnorm_sq_eq : ∀ u : ℝ,
      ((Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
          (Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (Real.exp _ : ℂ)]
    dsimp only [f]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hex : Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I) =
        Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c ρ₁ * Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
          ((starRingEnd ℂ) (c ρ₂) * Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I)) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)
        = (c ρ₁ * (starRingEnd ℂ) (c ρ₂)) *
            ((Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I)) *
              ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hex]
  have hint_full :
      ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 ≤
        Real.sqrt (2 * Real.pi) *
          ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) := by
    have hnn : 0 ≤ ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 :=
      integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hceq :
        (((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ)) =
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
            (Complex.exp ((((ρ₁.im - ρ₂.im) * u₀ : ℝ) : ℂ) * Complex.I) *
              (((Real.sqrt (2 * Real.pi) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) : ℝ) : ℂ))) := by
      have hint_sum : ∀ (S : Finset ℂ) (g : ℂ → ℝ → ℂ), (∀ z ∈ S, Integrable (g z)) →
          Integrable (fun u : ℝ => ∑ z ∈ S, g z u) ∧
          (∫ u : ℝ, ∑ z ∈ S, g z u) = ∑ z ∈ S, ∫ u : ℝ, g z u := by
        intro S g hg
        classical
        induction S using Finset.induction_on with
        | empty => simp [integrable_zero]
        | insert z S hz ih =>
          obtain ⟨hi, heq⟩ := ih fun w hw => hg w (Finset.mem_insert_of_mem hw)
          have hz_int := hg z (Finset.mem_insert_self z S)
          simp_rw [Finset.sum_insert hz]
          exact ⟨hz_int.add hi, by rw [MeasureTheory.integral_add hz_int hi, heq]⟩
      have hof : (((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ)) =
          ∫ u : ℝ, ((Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (f := fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2)).symm
      rw [hof]
      simp_rw [hnorm_sq_eq]
      rw [(hint_sum Z _ fun ρ₁ _ => (hint_sum Z _ fun ρ₂ _ => hint_pair ρ₁ ρ₂).1).2]
      refine Finset.sum_congr rfl fun ρ₁ _ => ?_
      rw [(hint_sum Z _ fun ρ₂ _ => hint_pair ρ₁ ρ₂).2]
      refine Finset.sum_congr rfl fun ρ₂ _ => ?_
      rw [integral_const_mul, hgauss_term (ρ₁.im - ρ₂.im)]
    calc ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2
        = ‖(((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ))‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
            ‖(c ρ₁ * starRingEnd ℂ (c ρ₂)) *
              (Complex.exp ((((ρ₁.im - ρ₂.im) * u₀ : ℝ) : ℂ) * Complex.I) *
                (((Real.sqrt (2 * Real.pi) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) : ℝ) : ℂ)))‖ := by
            rw [hceq]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ₁ _ => norm_sum_le _ _)
      _ = Real.sqrt (2 * Real.pi) *
            ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₂ _ => ?_
            rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
            ring

  let K := Z.image (fun ρ => ⌊ρ.im⌋)
  let A (k : ℤ) : ℝ := ∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), ‖c ρ‖
  have hA_nn : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdecay_bin : ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z,
      Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * Real.exp (-((((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ)) ^ 2 / 4)) := by
    intro ρ₁ _ ρ₂ _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1a : ((⌊ρ₁.im⌋ : ℤ) : ℝ) ≤ ρ₁.im := Int.floor_le _
    have h1b : ρ₁.im < ((⌊ρ₁.im⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h2a : ((⌊ρ₂.im⌋ : ℤ) : ℝ) ≤ ρ₂.im := Int.floor_le _
    have h2b : ρ₂.im < ((⌊ρ₂.im⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    set d : ℝ := (⌊ρ₁.im⌋ : ℝ) - (⌊ρ₂.im⌋ : ℝ)
    set e : ℝ := (ρ₁.im - (⌊ρ₁.im⌋ : ℝ)) - (ρ₂.im - (⌊ρ₂.im⌋ : ℝ))
    have he : |e| ≤ 1 := abs_le.mpr ⟨by dsimp only [e]; linarith only [h1a, h1b, h2a, h2b],
      by dsimp only [e]; linarith only [h1a, h1b, h2a, h2b]⟩
    have he2 : e ^ 2 ≤ 1 := by nlinarith only [abs_le.mp he]
    have hde : ρ₁.im - ρ₂.im = d + e := by dsimp only [d, e]; ring
    have hcast : ((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) = d := by push_cast; rfl
    rw [hde, hcast]
    nlinarith only [sq_nonneg (d + 2 * e), he2]
  have hbin_sum :
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
    have h1 :
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-(((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) ^ 2 / 4)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ₁ hρ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ₂ hρ₂ => ?_
      exact (mul_le_mul_of_nonneg_left (hdecay_bin ρ₁ hρ₁ ρ₂ hρ₂) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    refine h1.trans_eq ?_
    congr 1
    have hfiber : ∀ g : ℂ → ℝ,
        ∑ ρ ∈ Z, g ρ = ∑ k ∈ K, ∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), g ρ := fun g =>
      (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem _ hρ) g).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hinner : ∀ ρ₁ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k₁),
        (∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-(((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) ^ 2 / 4))) =
        ∑ k₂ ∈ K, ‖c ρ₁‖ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
      intro ρ₁ hρ₁
      have hk1 : ⌊ρ₁.im⌋ = k₁ := (Finset.mem_filter.mp hρ₁).2
      rw [hfiber]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      dsimp only [A]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ₂ hρ₂ => ?_
      have hk2 : ⌊ρ₂.im⌋ = k₂ := (Finset.mem_filter.mp hρ₂).2
      rw [hk1, hk2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [A]
    simp_rw [← Finset.sum_mul]

  have hrow_exp : ∀ k₁ : ℤ, ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
    intro k₁
    let K_nonneg := (K.image (fun k₂ => (k₁ - k₂).natAbs))

    have hexp_geom : ∀ m : ℕ, Real.exp (-((m : ℝ) ^ 2 / 4)) ≤ (4 / 5 : ℝ) ^ m := by
      intro m
      rcases m with _ | _ | m'
      · simp
      · norm_num
        have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        exact h1
      · have hm : (2 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m' + 2 by omega)
        have h1 : -(((m' + 2 : ℕ) : ℝ) ^ 2 / 4) ≤ -(1 / 4 : ℝ) * ((m' + 2 : ℕ) : ℝ) := by nlinarith
        calc Real.exp (-(((m' + 2 : ℕ) : ℝ) ^ 2 / 4))
            ≤ Real.exp (-(1 / 4 : ℝ) * ((m' + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (-(1 / 4 : ℝ))) ^ (m' + 2) := by
              rw [mul_comm, ← Real.exp_nat_mul]
          _ ≤ (4 / 5 : ℝ) ^ (m' + 2) := by
              refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
              rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
              nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]

    have hsplit_K :
        ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          1 + 2 * (∑ m ∈ Finset.Icc 1 (K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1), (4 / 5 : ℝ) ^ m) := by
      let M := K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1
      let K0 := K.filter (fun k₂ => k₂ = k₁)
      let Kp := K.filter (fun k₂ => k₁ < k₂)
      let Km := K.filter (fun k₂ => k₂ < k₁)
      have hdisj1 : Disjoint K0 Kp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hdisj2 : Disjoint (K0 ∪ Kp) Km := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hunion : K = (K0 ∪ Kp) ∪ Km := by
        ext k₂; simp only [Finset.mem_union, Finset.mem_filter, K0, Kp, Km]
        constructor
        · intro hk; rcases lt_trichotomy k₂ k₁ with h | h | h
          · exact Or.inr ⟨hk, h⟩
          · exact Or.inl (Or.inl ⟨hk, h⟩)
          · exact Or.inl (Or.inr ⟨hk, h⟩)
        · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
      have h0 : ∑ k₂ ∈ K0, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 1 := by
        by_cases hmem : k₁ ∈ K
        · have : K0 = {k₁} := by
            ext x; simp only [K0, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
          rw [this]; simp
        · have : K0 = ∅ := by ext x; simp [K0]; intro hx heq; subst heq; exact hmem hx
          rw [this]; simp
      have hp_bd : ∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
        calc ∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
            ≤ ∑ k₂ ∈ Kp, (4 / 5 : ℝ) ^ ((k₁ - k₂).natAbs) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              have hsq : (((k₁ - k₂ : ℤ) : ℝ)) ^ 2 = (((k₁ - k₂).natAbs : ℕ) : ℝ) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hsq]; exact hexp_geom _
          _ = ∑ m ∈ Kp.image (fun k₂ => (k₁ - k₂).natAbs), (4 / 5 : ℝ) ^ m := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
              have hk := Finset.mem_filter.mp hk₂
              have h1 : 1 ≤ (k₁ - k₂).natAbs := by omega
              have h2 : (k₁ - k₂).natAbs ≤ M := by
                have := Finset.le_sup (f := fun k => (k₁ - k).natAbs) hk.1
                dsimp [M]; omega
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hm_bd : ∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
        calc ∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
            ≤ ∑ k₂ ∈ Km, (4 / 5 : ℝ) ^ ((k₁ - k₂).natAbs) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              have hsq : (((k₁ - k₂ : ℤ) : ℝ)) ^ 2 = (((k₁ - k₂).natAbs : ℕ) : ℝ) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hsq]; exact hexp_geom _
          _ = ∑ m ∈ Km.image (fun k₂ => (k₁ - k₂).natAbs), (4 / 5 : ℝ) ^ m := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
              have hk := Finset.mem_filter.mp hk₂
              have h1 : 1 ≤ (k₁ - k₂).natAbs := by omega
              have h2 : (k₁ - k₂).natAbs ≤ M := by
                have := Finset.le_sup (f := fun k => (k₁ - k).natAbs) hk.1
                dsimp [M]; omega
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hsum_eq : ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) =
          (∑ k₂ ∈ K0, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
          (∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
          (∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
        rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      rw [hsum_eq]
      dsimp only [M] at hp_bd hm_bd
      linarith only [h0, hp_bd, hm_bd]
    have hgeom_le : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m ≤ 4 := by
      intro M
      have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
        intro m hm; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
      have hsum : ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m ≤ 5 := by
        rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (M + 1) := by positivity
        have hrew : ((4 / 5 : ℝ) ^ (M + 1) - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ (M + 1)) := by ring
        rw [hrew]
        linarith
      have h0 : ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m + 1 ≤ ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m := by
        have hdisj : Disjoint (Finset.Icc 1 M) {0} := by
          rw [Finset.disjoint_singleton_right]; simp
        have hsub2 : Finset.Icc 1 M ∪ {0} ⊆ Finset.range (M + 1) := by
          intro m hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hsub h1
          · rw [Finset.mem_singleton.mp h2]; simp
        calc ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m + 1
            = ∑ m ∈ Finset.Icc 1 M ∪ {0}, (4 / 5 : ℝ) ^ m := by
                rw [Finset.sum_union hdisj, Finset.sum_singleton, pow_zero]
          _ ≤ ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      linarith




    have htight : ∑ m ∈ Finset.Icc 1 (K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1), (4 / 5 : ℝ) ^ m ≤ 4 :=
      hgeom_le _
    linarith [hsplit_K, htight]



  have hrow_exp9 : ∀ k₁ : ℤ, ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
    intro k₁; linarith [hrow_exp k₁]
  have hquad :
      ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
        9 * ∑ k ∈ K, (A k) ^ 2 := by
    have h1 : ∀ k₁ ∈ K, ∀ k₂ ∈ K,
        A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ((A k₁) ^ 2 / 2 + (A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
      intro k₁ _ k₂ _
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A k₁ - A k₂)]) (Real.exp_pos _).le
    have hsum1 :
        ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
        (∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
        (∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
      calc ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
          ≤ ∑ k₁ ∈ K, ∑ k₂ ∈ K, (((A k₁) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) +
              ((A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
            refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
            exact (h1 k₁ hk₁ k₂ hk₂).trans_eq (by ring)
        _ = (∑ k₁ ∈ K, ∑ k₂ ∈ K, ((A k₁) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
            (∑ k₁ ∈ K, ∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
            simp_rw [Finset.sum_add_distrib]
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum _ _ _).symm
    have hsym : ∀ k₂ : ℤ, ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
      intro k₂
      have heq : ∀ k₁ : ℤ, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) =
          Real.exp (-(((k₂ - k₁ : ℤ) : ℝ) ^ 2 / 4)) := by
        intro k₁; congr 2; push_cast; ring
      simp_rw [heq]; exact hrow_exp9 k₂
    have h2 : (∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) ≤
        (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by
      calc _ ≤ ∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * 9 :=
              Finset.sum_le_sum fun k₁ _ => mul_le_mul_of_nonneg_left (hrow_exp9 k₁) (by positivity)
        _ = (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h3 : (∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) ≤
        (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by
      calc _ ≤ ∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * 9 :=
              Finset.sum_le_sum fun k₂ _ => mul_le_mul_of_nonneg_left (hsym k₂) (by positivity)
        _ = (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith



  have hconst : Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9 ≤ 500 := by
    have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 2 * Real.exp 1 ≤ 21 := by
      rw [← Real.exp_add, show (2 : ℝ) + 1 = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have : (2.72 : ℝ) ^ 3 ≤ 21 := by norm_num
      exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 3).trans this
    have hpi : Real.sqrt (2 * Real.pi) ≤ 2.6 := by
      have : 2 * Real.pi ≤ 2.6 ^ 2 := by linarith [Real.pi_lt_d4]
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
    nlinarith [Real.exp_pos 2, Real.exp_pos 1, Real.sqrt_nonneg (2 * Real.pi)]
  calc ∫ u in a..b, ‖f u‖ ^ 2
      ≤ Real.exp 2 * (Real.sqrt (2 * Real.pi) * (Real.exp 1 * (9 * ∑ k ∈ K, (A k) ^ 2))) := by
        exact hstep1.trans (mul_le_mul_of_nonneg_left
          (hint_full.trans (mul_le_mul_of_nonneg_left (hbin_sum.trans (mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le))
            (Real.sqrt_nonneg _))) (Real.exp_pos _).le)
    _ = (Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9) * ∑ k ∈ K, (A k) ^ 2 := by ring
    _ ≤ 500 * ∑ k ∈ K, (A k) ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ => sq_nonneg _)


end SingleN2sSelberg
end
end Reused5

section Reused6
open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace SingleN2sSelberg

private lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) ^ c)) (c * ((x : ℂ) ^ (c - 1))) x := by
  have heq : (fun y : ℝ => ((y : ℂ) ^ c)) =ᶠ[nhds x] (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le, mul_comm]
  have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hd_exp : HasDerivAt (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ)))
      (Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ))) x :=
    (hd_log.const_mul c).cexp
  have hval : Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ)) = c * ((x : ℂ) ^ (c - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
    have hlogx : Complex.exp (-(Real.log x : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx, Complex.ofReal_inv]
    rw [show (Real.log x : ℂ) * (c - 1) = c * (Real.log x : ℂ) + -(Real.log x : ℂ) by ring,
      Complex.exp_add, hlogx]; ring
  rw [hval] at hd_exp
  exact hd_exp.congr_of_eventuallyEq heq

private lemma continuousAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => ((y : ℂ) ^ c)) x :=
  (hasDerivAt_ofReal_cpow_const hx c).continuousAt

private lemma continuousAt_ofReal_add_cpow_const {a x : ℝ} (hx : 0 < a + x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (((a + y : ℝ) : ℂ) ^ c)) x :=
  (continuousAt_ofReal_cpow_const hx c).comp (f := fun y : ℝ => a + y) (continuousAt_const.add continuousAt_id)

private lemma continuousAt_ofReal_add_right_cpow_const {a x : ℝ} (hx : 0 < x + a) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (((y + a : ℝ) : ℂ) ^ c)) x :=
  (continuousAt_ofReal_cpow_const hx c).comp (f := fun y : ℝ => y + a) (continuousAt_id.add continuousAt_const)

private lemma continuousOn_zero_diff_sum (Z : Finset ℂ) (c : ℂ → ℂ) {a b h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    ContinuousOn (fun x : ℝ => ‖∑ ρ ∈ Z, c ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ))‖ ^ 2) (Set.Icc a b) := by
  refine (ContinuousOn.norm ?_).pow 2
  intro x hx
  refine (continuousAt_sum_finset Z _ x fun ρ _ => ?_).continuousWithinAt
  exact continuousAt_const.mul ((continuousAt_ofReal_add_right_cpow_const (by linarith [hx.1]) ρ).sub
    (continuousAt_ofReal_cpow_const (by linarith [hx.1]) ρ))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

private lemma log_24_le_4 : Real.log (24 : ℝ) ≤ 4 := by
  have h24 : (24 : ℝ) ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (24 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [← Real.log_exp 4]
  exact Real.log_le_log (by norm_num) h24

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma telescoping_inv_sq_sum (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpt : ∀ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show 2 ≤ m by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm_pos) (mul_pos hm1_pos hm_pos)]
    nlinarith only [hm2]
  refine (Finset.sum_le_sum hpt).trans ?_
  by_cases hle : a ≤ b
  · have heq : ∀ n : ℕ, a ≤ n → ∑ m ∈ Finset.Icc a n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    rw [heq b hle]
    have hnn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    exact div_nonneg zero_le_one (by linarith)


private lemma selberg_low_zero_L2 (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h δ T : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) :
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    let S_lo (x : ℝ) : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
    ∫ x in (X / 8)..(2 * X), ‖S_lo x‖ ^ 2 ≤
      500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * h * X * (Real.log X) ^ 2 := by
  intro Z_lo mult S_lo
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hmellin_le2 : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hρZ := (hZ ρ).mp hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
    have hne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
    refine (norm_mellin_le_exp hδpos hne).trans ?_
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  let F (y : ℝ) : ℂ := ∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * ((y : ℂ) ^ (ρ - 1))
  have hftc : ∀ (x : ℝ), X / 8 ≤ x → S_lo x = ∫ τ in (0 : ℝ)..h, F (x + τ) := by
    intro x hx
    dsimp only [S_lo, F]
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      have hρne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ) ^ ρ) / ρ) (((x + τ : ℝ) : ℂ) ^ (ρ - 1)) τ := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        have hpos : 0 < x + τ := by linarith [hτ.1]
        have h2 : HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ) ^ ρ)) (ρ * (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) τ := by
          have hadd : HasDerivAt (fun t : ℝ => x + t) 1 τ := by simpa using (hasDerivAt_id τ).const_add x
          have hc := (hasDerivAt_ofReal_cpow_const hpos ρ).scomp τ hadd
          simpa only [Function.comp_def, one_smul] using hc
        convert h2.div_const ρ using 1
        field_simp [hρne]
      have hcont_t : ContinuousOn (fun τ : ℝ => (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) (Set.uIcc 0 h) := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (continuousAt_ofReal_add_cpow_const (by linarith [hτ.1]) (ρ - 1)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_t.intervalIntegrable]
      simp only [add_zero]; ring
    · intro ρ _
      have hcont_t : ContinuousOn (fun τ : ℝ => (mult ρ * mellin δ ρ) * (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) (Set.uIcc 0 h) := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (continuousAt_const.mul (continuousAt_ofReal_add_cpow_const (by linarith [hτ.1]) (ρ - 1))).continuousWithinAt
      exact hcont_t.intervalIntegrable
  have hF_cont : ContinuousOn F (Set.Icc (X / 8) (3 * X)) := by
    intro y hy
    refine (continuousAt_sum_finset Z_lo _ y fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) (ρ - 1))
  have hcs_tau : ∀ x ∈ Set.Icc (X / 8) (2 * X),
      ‖S_lo x‖ ^ 2 ≤ h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 := by
    intro x hx
    rw [hftc x hx.1]
    have hcont_tau : ContinuousOn (fun τ : ℝ => F (x + τ)) (Set.Icc 0 h) :=
      hF_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩)
    have hI1 : IntervalIntegrable (fun τ => ‖F (x + τ)‖) volume 0 h :=
      hcont_tau.norm.intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun τ => ‖F (x + τ)‖ ^ 2) volume 0 h :=
      (hcont_tau.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hnorm_le : ‖∫ τ in (0 : ℝ)..h, F (x + τ)‖ ≤ ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hcs : (∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖) ^ 2 ≤ h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 := by
      have hvar : 0 ≤ ∫ τ in (0 : ℝ)..h, (h * ‖F (x + τ)‖ - ∫ t in (0 : ℝ)..h, ‖F (x + t)‖) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      set I := ∫ t in (0 : ℝ)..h, ‖F (x + t)‖
      have hexp : ∀ τ, (h * ‖F (x + τ)‖ - I) ^ 2 =
          h ^ 2 * ‖F (x + τ)‖ ^ 2 - 2 * h * I * ‖F (x + τ)‖ + I ^ 2 := fun τ => by ring
      simp_rw [hexp] at hvar
      rw [intervalIntegral.integral_add ((hI2.const_mul _).sub (hI1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hI2.const_mul _) (hI1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hvar
      nlinarith only [hvar, hh1]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => ‖F (p.1 + p.2)‖ ^ 2) (Set.Icc (X / 8) (2 * X) ×ˢ Set.Icc 0 h) := by
    refine (hF_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2).continuousOn ?_).norm.pow 2
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩; exact ⟨by linarith [hx.1, hτ.1], by linarith [hx.2, hτ.2]⟩
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => ‖F (p.1 + p.2)‖ ^ 2) (Set.Ioc (X / 8) (2 * X) ×ˢ Set.Ioc 0 h) (volume.prod volume) :=
    (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_r : Integrable (Function.uncurry fun x τ => ‖F (x + τ)‖ ^ 2)
      ((volume.restrict (Set.Ioc (X / 8) (2 * X))).prod (volume.restrict (Set.Ioc 0 h))) := by
    rw [Measure.prod_restrict]; exact hint2
  have hFub :
      ∫ x in (X / 8)..(2 * X), (∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2) =
      ∫ τ in (0 : ℝ)..h, (∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le (show X / 8 ≤ 2 * X by linarith),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact MeasureTheory.integral_integral_swap hint_r
  have hF_L2 :
      ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 ≤
        500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 := by
    have hlog_le : Real.log (X / 8) ≤ Real.log (3 * X) := Real.log_le_log (by linarith) (by linarith)
    have hsub_u :
        ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 =
        ∫ u in Real.log (X / 8)..Real.log (3 * X),
          ‖∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      have hF_exp_cont : ContinuousOn (fun y => ‖F y‖ ^ 2) (Real.exp '' Set.uIcc (Real.log (X / 8)) (Real.log (3 * X))) := by
        refine (hF_cont.mono ?_).norm.pow 2
        intro y hy
        rcases hy with ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hlog_le] at hu
        exact ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr hu.1,
               by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2⟩
      have hch := intervalIntegral.integral_comp_mul_deriv'
        (a := Real.log (X / 8)) (b := Real.log (3 * X))
        (f := Real.exp) (f' := Real.exp) (g := fun y => ‖F y‖ ^ 2)
        (fun u _ => Real.hasDerivAt_exp u)
        Real.continuous_exp.continuousOn hF_exp_cont
      rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hch
      rw [← hch]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have heq_sum :
          F (Real.exp u) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) *
            ∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
        have hcp : ((Real.exp u : ℝ) : ℂ) ^ (ρ - 1) =
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [hre] <;> ring
        rw [hcp]; ring
      dsimp only [Function.comp_apply]
      rw [mul_comm, heq_sum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * -(u / 2) = -u by push_cast; ring, ← mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hsub_u]
    have hlog_len : Real.log (3 * X) - Real.log (X / 8) ≤ 4 := by
      rw [← Real.log_div (by linarith) (by linarith), show 3 * X / (X / 8) = 24 by field_simp [hXpos.ne']; ring]
      exact log_24_le_4
    refine (gaussian_exp_sum_L2_bound Z_lo (fun ρ => mult ρ * mellin δ ρ) _ _ hlog_le hlog_len).trans ?_
    let K_lo := Z_lo.image (fun ρ => ⌊ρ.im⌋)
    have hcard_K : (K_lo.card : ℝ) ≤ 3 * (X / h) := by
      have hsub_K : K_lo ⊆ Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋ := by
        intro k hk
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
        have h1 : -(X / h) ≤ ρ.im ∧ ρ.im ≤ X / h := abs_le.mp (Finset.mem_filter.mp hρ).2
        refine Finset.mem_Icc.mpr ⟨?_, Int.floor_le_floor h1.2⟩
        have hlt := Int.lt_floor_add_one (X / h)
        exact Int.le_floor.mpr (by push_cast; linarith)
      have hle_c : K_lo.card ≤ (Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card := Finset.card_le_card hsub_K
      have hXh100 : (100 : ℝ) ≤ X / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hfl_pos : (0 : ℤ) ≤ ⌊X / h⌋ := Int.floor_nonneg.mpr (by positivity)
      have hcard_icc : ((Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card : ℝ) = 2 * ((⌊X / h⌋ : ℤ) : ℝ) + 2 := by
        rw [Int.card_Icc]
        have hZeq : (((⌊X / h⌋ + 1 - (-⌊X / h⌋ - 1)).toNat : ℕ) : ℤ) = 2 * ⌊X / h⌋ + 2 := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        have hReq : (((⌊X / h⌋ + 1 - (-⌊X / h⌋ - 1)).toNat : ℕ) : ℝ) = ((2 * ⌊X / h⌋ + 2 : ℤ) : ℝ) := by
          exact_mod_cast hZeq
        rw [hReq]; push_cast; ring
      have hfl_le : ((⌊X / h⌋ : ℤ) : ℝ) ≤ X / h := Int.floor_le _
      have hcast : (K_lo.card : ℝ) ≤ ((Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card : ℝ) := by exact_mod_cast hle_c
      linarith only [hcast, hcard_icc, hfl_le, hXh100]
    have hbin_bd : ∀ k ∈ K_lo,
        (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ≤
          2 * (zetaLowZeroConst + 40) * Real.log X := by
      intro k hk
      obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hk
      have hρ₀_im : |ρ₀.im| ≤ X / h := (Finset.mem_filter.mp hρ₀).2
      have hterm : ∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), ‖mult ρ * mellin δ ρ‖ ≤
          2 * ((∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [norm_mul, Complex.norm_natCast]
        have h2 := hmellin_le2 ρ (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
        nlinarith only [h2, Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χ.LFunction ρ)]
      have hcnt : ((∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
          zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) := by
        refine primitive_unit_zero_count_all χ hχ ((⌊ρ₀.im⌋ : ℝ) + 1 / 2) _ fun z hz => ?_
        have hzf := Finset.mem_filter.mp hz
        have hzZ := (hZ z).mp (Finset.mem_filter.mp hzf.1).1
        have hre : z.re = 1 / 2 := hGRH q χ z hzZ.1 hzZ.2.1 hzZ.2.2.2
        have h1 : ((⌊ρ₀.im⌋ : ℤ) : ℝ) ≤ z.im := by rw [← hzf.2]; exact Int.floor_le _
        have h2 : z.im < ((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 := by rw [← hzf.2]; exact Int.lt_floor_add_one _
        exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩, hzZ.2.2.2⟩
      have harg : 96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3) ≤ X ^ 4 := by
        have hk_abs : |((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| ≤ X + 2 := by
          have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
          have h3 := abs_le.mp (hρ₀_im.trans (div_le_self hXpos.le hh1))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hX2 : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX]
        have hX3 : 100 * X ^ 2 ≤ X ^ 4 := by nlinarith only [hX, hX2]
        nlinarith only [hk_abs, hqnn, hqX, hX, hX3]
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      have hlog_arg : Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) ≤ 4 * Real.log X := by
        calc _ ≤ Real.log (X ^ 4) := Real.log_le_log (by positivity) harg
          _ = 4 * Real.log X := by rw [Real.log_pow]; norm_num
      have hz0 := zetaLowZeroConst_nonneg
      nlinarith only [hterm, hcnt, hlog_arg, hlogX_ge4, hz0]
    have hsum_K : ∑ k ∈ K_lo, (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ^ 2 ≤
        (3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 := by
      calc ∑ k ∈ K_lo, (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ^ 2
          ≤ ∑ _k ∈ K_lo, (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 :=
            Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbin_bd k hk) 2
        _ = (K_lo.card : ℝ) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_K (sq_nonneg _)
    have hz0 := zetaLowZeroConst_nonneg
    have hXh_nn : 0 ≤ X / h := div_nonneg hXpos.le (by linarith)
    have hlog_sq : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
    have hmul : 500 * ((3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2) ≤
        500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 := by
      have hcoef : 500 * 3 * (2 * (zetaLowZeroConst + 40)) ^ 2 ≤ 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 := by
        nlinarith only [hz0]
      have hr1 : 500 * ((3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2) =
          (500 * 3 * (2 * (zetaLowZeroConst + 40)) ^ 2) * ((X / h) * (Real.log X) ^ 2) := by ring
      have hr2 : 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 =
          (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) * ((X / h) * (Real.log X) ^ 2) := by ring
      rw [hr1, hr2]
      exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg hXh_nn hlog_sq)
    exact (mul_le_mul_of_nonneg_left hsum_K (by norm_num)).trans hmul
  have hS_lo_cont : ContinuousOn (fun x => ‖S_lo x‖ ^ 2) (Set.Icc (X / 8) (2 * X)) := by
    refine (ContinuousOn.norm ?_).pow 2
    intro x hx
    refine (continuousAt_sum_finset Z_lo _ x fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul ((ContinuousAt.sub
      (continuousAt_ofReal_add_right_cpow_const (by linarith [hx.1]) ρ)
      (continuousAt_ofReal_cpow_const (by linarith [hx.1]) ρ)).mul continuousAt_const |>.div_const _)
  have hinner_intg : IntervalIntegrable (fun x => h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2) volume (X / 8) (2 * X) := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact hint_r.integral_prod_left
  have houter_intg : IntervalIntegrable (fun τ => ∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show X / 8 ≤ 2 * X by linarith)]
    exact hint_r.integral_prod_right
  calc ∫ x in (X / 8)..(2 * X), ‖S_lo x‖ ^ 2
      ≤ ∫ x in (X / 8)..(2 * X), h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hS_lo_cont.intervalIntegrable_of_Icc (by linarith)) hinner_intg hcs_tau
    _ = h * ∫ τ in (0 : ℝ)..h, ∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hFub]
    _ ≤ h * ∫ _τ in (0 : ℝ)..h, ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine intervalIntegral.integral_mono_on (by linarith) houter_intg intervalIntegrable_const fun τ hτ => ?_
        rw [intervalIntegral.integral_comp_add_right (fun y => ‖F y‖ ^ 2) τ]
        exact intervalIntegral.integral_mono_interval (by linarith [hτ.1]) (by linarith [hτ.2, hhX])
          (by linarith [hτ.2, hhX]) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          ((hF_cont.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    _ = h ^ 2 * ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    _ ≤ h ^ 2 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_left hF_L2 (sq_nonneg _)
    _ = 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * h * X * (Real.log X) ^ 2 := by
        field_simp [show h ≠ 0 by linarith]


private lemma selberg_high_zero_L2 (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h δ : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 4 ∧ χ.LFunction s = 0) :
    let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    ∫ y in (X / 8)..(3 * X), ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
  intro Z_hi mult
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hmellin_le2 : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hρZ := (hZ ρ).mp hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
    have hne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
    refine (norm_mellin_le_exp hδpos hne).trans ?_
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  let G (y : ℝ) : ℂ := ∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * ((y : ℂ) ^ ρ)
  have hG_eq : ∀ y : ℝ, (∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)) = G y := by
    intro y; refine Finset.sum_congr rfl fun ρ _ => by ring
  simp_rw [hG_eq]
  have hG_cont : ContinuousOn G (Set.Icc (X / 8) (3 * X)) := by
    intro y hy
    refine (continuousAt_sum_finset Z_hi _ y fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) ρ)
  have hlog_le : Real.log (X / 8) ≤ Real.log (3 * X) := Real.log_le_log (by linarith) (by linarith)
  have hsub_u :
      ∫ y in (X / 8)..(3 * X), ‖G y‖ ^ 2 ≤
      (3 * X) ^ 2 * ∫ u in Real.log (X / 8)..Real.log (3 * X),
        ‖∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hG_exp_cont : ContinuousOn (fun y => ‖G y‖ ^ 2) (Real.exp '' Set.uIcc (Real.log (X / 8)) (Real.log (3 * X))) := by
      refine (hG_cont.mono ?_).norm.pow 2
      intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hlog_le] at hu
      exact ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr hu.1,
             by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2⟩
    have hch := intervalIntegral.integral_comp_mul_deriv'
      (a := Real.log (X / 8)) (b := Real.log (3 * X))
      (f := Real.exp) (f' := Real.exp) (g := fun y => ‖G y‖ ^ 2)
      (fun u _ => Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn hG_exp_cont
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hch
    rw [← hch, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlog_le ?_ ?_ fun u hu => ?_
    · have hcG : ContinuousOn (fun t => ‖G (Real.exp t)‖ ^ 2) (Set.Icc (Real.log (X / 8)) (Real.log (3 * X))) :=
        (hG_cont.comp Real.continuous_exp.continuousOn (fun t ht =>
          ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr ht.1,
           by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr ht.2⟩)).norm.pow 2
      exact (hcG.mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc hlog_le
    · exact ((by fun_prop : Continuous fun u : ℝ =>
        (3 * X) ^ 2 * ‖∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2).intervalIntegrable _ _)
    · have hG_exp :
          G (Real.exp u) = ((Real.exp (u / 2) : ℝ) : ℂ) *
            ∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [G]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
        have hcp : ((Real.exp u : ℝ) : ℂ) ^ ρ =
            ((Real.exp (u / 2) : ℝ) : ℂ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [hre] <;> ring
        rw [hcp]; ring
      dsimp only [Function.comp_apply]
      rw [mul_comm, hG_exp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring, ← mul_assoc]
      have heu : Real.exp u ≤ 3 * X := by
        rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2
      exact mul_le_mul_of_nonneg_right (by nlinarith only [heu, Real.exp_pos u]) (sq_nonneg _)
  have hlog_len : Real.log (3 * X) - Real.log (X / 8) ≤ 4 := by
    rw [← Real.log_div (by linarith) (by linarith), show 3 * X / (X / 8) = 24 by field_simp [hXpos.ne']; ring]
    exact log_24_le_4
  let K_hi := Z_hi.image (fun ρ => ⌊ρ.im⌋)
  have hXh100 : (100 : ℝ) ≤ X / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hbin_hi : ∀ k ∈ K_hi,
      (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ≤
        (2 * (zetaLowZeroConst + 60) * Real.log X) / (k.natAbs : ℝ) ∧
      ⌊X / h⌋₊ - 1 ≤ k.natAbs := by
    intro k hk
    obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hk
    have hρ₀f := Finset.mem_filter.mp hρ₀
    have hρ₀Z := (hZ ρ₀).mp hρ₀f.1
    have hXh_lt : X / h < |ρ₀.im| := hρ₀f.2
    have hk_ge : ⌊X / h⌋₊ - 1 ≤ (⌊ρ₀.im⌋).natAbs := by
      have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h2 : X / h - 1 < |(⌊ρ₀.im⌋ : ℝ)| := by
        rcases le_or_gt 0 ρ₀.im with hp | hn
        · rw [abs_of_nonneg hp] at hXh_lt
          rw [abs_of_nonneg (show 0 ≤ (⌊ρ₀.im⌋ : ℝ) by linarith)]; linarith
        · rw [abs_of_neg hn] at hXh_lt
          rw [abs_of_nonpos (show (⌊ρ₀.im⌋ : ℝ) ≤ 0 by linarith)]; linarith
      have h3 : |(⌊ρ₀.im⌋ : ℝ)| = ((⌊ρ₀.im⌋).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h4 : (⌊X / h⌋₊ : ℝ) ≤ X / h := Nat.floor_le (by positivity)
      by_contra hlt
      have hnat : (⌊ρ₀.im⌋).natAbs + 1 ≤ ⌊X / h⌋₊ - 1 := by omega
      have hfl1 : 1 ≤ ⌊X / h⌋₊ := Nat.le_floor (by linarith)
      have hsub_cast : ((⌊X / h⌋₊ - 1 : ℕ) : ℝ) = (⌊X / h⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hcast : ((⌊ρ₀.im⌋).natAbs : ℝ) + 1 ≤ ((⌊X / h⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [h2, h3, h4, hsub_cast, hcast]
    refine ⟨?_, hk_ge⟩
    have hk_pos : (2 : ℝ) ≤ ((⌊ρ₀.im⌋).natAbs : ℝ) := by
      have hfl100 : 100 ≤ ⌊X / h⌋₊ := Nat.le_floor hXh100
      exact_mod_cast (show 2 ≤ (⌊ρ₀.im⌋).natAbs by omega)
    have hsum_bd :
        ∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), ‖mult ρ * mellin δ ρ / ρ‖ ≤
        (2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1)) *
          ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hρf := Finset.mem_filter.mp hρ
      have hρZ := (Finset.mem_filter.mp hρf.1).1
      rw [norm_div, norm_mul, Complex.norm_natCast]
      have h2 := hmellin_le2 ρ hρZ
      have hρ_im_ge : ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 ≤ ‖ρ‖ := by
        have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ.im ∧ ρ.im < (⌊ρ₀.im⌋ : ℝ) + 1 := by
          rw [← hρf.2]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have h3 : |(⌊ρ₀.im⌋ : ℝ)| = ((⌊ρ₀.im⌋).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h4 : ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 ≤ |ρ.im| := by
          rw [← h3]
          rcases le_or_gt 0 (⌊ρ₀.im⌋ : ℝ) with hp | hn
          · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg hn]; linarith [neg_le_abs ρ.im]
        exact h4.trans (Complex.abs_im_le_norm ρ)
      have hden_pos : 0 < ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 := by linarith
      calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellin δ ρ‖ / ‖ρ‖
          ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * 2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hden_pos hρ_im_ge
        _ = _ := by ring
    have hcnt : ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
        zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) := by
      refine primitive_unit_zero_count_all χ hχ ((⌊ρ₀.im⌋ : ℝ) + 1 / 2) _ fun z hz => ?_
      have hzf := Finset.mem_filter.mp hz
      have hzZ := (hZ z).mp (Finset.mem_filter.mp hzf.1).1
      have hre : z.re = 1 / 2 := hGRH q χ z hzZ.1 hzZ.2.1 hzZ.2.2.2
      have h1 : ((⌊ρ₀.im⌋ : ℤ) : ℝ) ≤ z.im := by rw [← hzf.2]; exact Int.floor_le _
      have h2 : z.im < ((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 := by rw [← hzf.2]; exact Int.lt_floor_add_one _
      exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩, hzZ.2.2.2⟩
    have harg : 96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3) ≤ X ^ 6 := by
      have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h3 := abs_le.mp hρ₀Z.2.2.1
      have hk_abs : |((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| ≤ X ^ 4 + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hX2 : 1000 * X ≤ X ^ 2 := by nlinarith only [hX]
      have hX4 : 1 ≤ X ^ 4 := by
        have hXsq : 1 ≤ X ^ 2 := by nlinarith only [hX]
        nlinarith only [hXsq]
      have h100 : 96 * X * (X ^ 4 + 5) ≤ X ^ 6 := by
        have hX6 : X ^ 6 = X ^ 2 * X ^ 4 := by ring
        rw [hX6]; nlinarith only [hX, hX2, hX4]
      nlinarith only [hk_abs, hqnn, hqX, h100, hX4]
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog_arg : Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) ≤ 6 * Real.log X := by
      calc _ ≤ Real.log (X ^ 6) := Real.log_le_log (by positivity) harg
        _ = 6 * Real.log X := by rw [Real.log_pow]; norm_num
    have h2over : 2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1) ≤ 4 / ((⌊ρ₀.im⌋).natAbs : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hcnt_le : ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
        (zetaLowZeroConst + 60) / 2 * Real.log X := by
      have hz0 := zetaLowZeroConst_nonneg
      nlinarith only [hcnt, hlog_arg, hlogX_ge4, hz0]
    calc _ ≤ (4 / ((⌊ρ₀.im⌋).natAbs : ℝ)) * ((zetaLowZeroConst + 60) / 2 * Real.log X) :=
          hsum_bd.trans (mul_le_mul h2over hcnt_le (Nat.cast_nonneg _) (by positivity))
      _ = (2 * (zetaLowZeroConst + 60) * Real.log X) / ((⌊ρ₀.im⌋).natAbs : ℝ) := by ring
  let m₀ := ⌊X / h⌋₊ - 1
  have hm₀_ge : 50 ≤ m₀ := by have : 100 ≤ ⌊X / h⌋₊ := Nat.le_floor hXh100; dsimp [m₀]; omega
  let M_hi := K_hi.sup Int.natAbs + 1
  have hinv_sq_sum : ∑ k ∈ K_hi, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) ≤ 4 * (h / X) := by
    let Kp := K_hi.filter (fun k => 0 ≤ k)
    let Km := K_hi.filter (fun k => k < 0)
    have hdisj : Disjoint Kp Km := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : K_hi = Kp ∪ Km := by
      ext k; simp only [Kp, Km, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases le_or_gt 0 k with h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hpart : ∀ S : Finset ℤ, (S = Kp ∨ S = Km) →
        ∑ k ∈ S, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) ≤ ∑ m ∈ Finset.Icc m₀ M_hi, (1 : ℝ) / ((m : ℝ) ^ 2) := by
      intro S hS
      calc ∑ k ∈ S, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2)
          = ∑ m ∈ S.image Int.natAbs, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            symm
            refine Finset.sum_image fun a ha b hb hab => ?_
            rcases hS with rfl | rfl
            · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
            · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
        _ ≤ ∑ m ∈ Finset.Icc m₀ M_hi, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            have hkK : k ∈ K_hi := by rcases hS with rfl | rfl <;> exact (Finset.mem_filter.mp hk).1
            exact Finset.mem_Icc.mpr ⟨(hbin_hi k hkK).2, (Finset.le_sup (f := Int.natAbs) hkK).trans (Nat.le_succ _)⟩
    have htele := telescoping_inv_sq_sum m₀ M_hi (by omega)
    have hm₀_bd : 1 / ((m₀ : ℝ) - 1) ≤ 2 * (h / X) := by
      have hfl_gt : X / h - 1 < (⌊X / h⌋₊ : ℝ) := Nat.sub_one_lt_floor (X / h)
      have hfl1 : 1 ≤ ⌊X / h⌋₊ := Nat.le_floor (by linarith)
      have hm₀_cast : (m₀ : ℝ) = (⌊X / h⌋₊ : ℝ) - 1 := by dsimp [m₀]; rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hhalf : X / (2 * h) ≤ (m₀ : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ X / (2 * h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith only [hfl_gt, hm₀_cast, h3, show X / (2 * h) = X / h - X / (2 * h) by ring]
      rw [div_le_iff₀ (by linarith only [hhalf, show 0 < X / (2 * h) by positivity])]
      calc (1 : ℝ) = (2 * (h / X)) * (X / (2 * h)) := by field_simp [hXpos.ne', show h ≠ 0 by linarith]
        _ ≤ (2 * (h / X)) * ((m₀ : ℝ) - 1) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    rw [hunion, Finset.sum_union hdisj]
    linarith only [hpart Kp (Or.inl rfl), hpart Km (Or.inr rfl), htele, hm₀_bd]
  have htail_sum :
      ∑ k ∈ K_hi, (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ^ 2 ≤
        4 * (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (h / X) := by
    calc ∑ k ∈ K_hi, (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ^ 2
        ≤ ∑ k ∈ K_hi, ((2 * (zetaLowZeroConst + 60) * Real.log X) / (k.natAbs : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk =>
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbin_hi k hk).1 2
      _ = (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * ∑ k ∈ K_hi, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (4 * (h / X)) :=
          mul_le_mul_of_nonneg_left hinv_sq_sum (sq_nonneg _)
      _ = _ := by ring
  calc ∫ y in (X / 8)..(3 * X), ‖G y‖ ^ 2
      ≤ (3 * X) ^ 2 * (500 * (4 * (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (h / X))) :=
        hsub_u.trans (mul_le_mul_of_nonneg_left
          ((gaussian_exp_sum_L2_bound Z_hi (fun ρ => mult ρ * mellin δ ρ / ρ) _ _ hlog_le hlog_len).trans
            (mul_le_mul_of_nonneg_left htail_sum (by norm_num))) (sq_nonneg _))
    _ = 500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
        field_simp [hXpos.ne']; ring


private lemma selberg_pointwise_decomp (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h x : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hx : x ∈ Set.Icc (X / 8) (2 * X))
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 4 ∧ χ.LFunction s = 0) :
    let δ : ℝ := 1 / (100 * X)
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
    let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    let S_sharp : ℂ := ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let S_lo : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
    let S_hi1 : ℂ := ∑ ρ ∈ Z_hi, mult ρ * (((x + h : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
    let S_hi2 : ℂ := ∑ ρ ∈ Z_hi, mult ρ * ((x : ℂ) ^ ρ * mellin δ ρ / ρ)
    ‖S_sharp - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      4 * (120 * Real.log X) ^ 2 + 4 * ‖S_lo‖ ^ 2 + 4 * ‖S_hi1‖ ^ 2 + 4 * ‖S_hi2‖ ^ 2 := by
  intro δ Z_lo Z_hi mult S_sharp S_lo S_hi1 S_hi2
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hT2 : 2 ≤ X ^ 4 := by
    have hX2 : 2 ≤ X ^ 2 := by nlinarith only [hX]
    nlinarith only [hX2]
  have hx4 : 4 ≤ x := by linarith [hx.1]
  have hxh : x + h ≤ 3 * X := by linarith [hx.2]
  have hhx : h ≤ x := by linarith [hx.1]
  obtain ⟨Z', hZ', hexp⟩ := smoothed_diff_explicit_formula hGRH χ hχ hx4 (by linarith) hhx hδpos hδ4 hT2
  have hZ_eq : Z' = Z := by ext s; rw [hZ', hZ]
  rw [hZ_eq] at hexp
  have hsharp := norm_mangoldtSum_diff_sub_sharp_le χ (by linarith) hx4 (by linarith) hxh rfl
  have hZ_split :
      (∑ ρ ∈ Z, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      S_lo + S_hi1 - S_hi2 := by
    have hnot : Z_hi = Z.filter (fun ρ => ¬ |ρ.im| ≤ X / h) := by ext ρ; simp [Z_hi, not_le]
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => |ρ.im| ≤ X / h), ← hnot]
    dsimp only [S_lo, S_hi1, S_hi2]
    rw [add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hm1_err : ‖(if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [show (h : ℂ) * mellin δ 1 - (h : ℂ) = (h : ℂ) * (mellin δ 1 - 1) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc h * ‖mellin δ 1 - 1‖ ≤ h * (2 * δ) := mul_le_mul_of_nonneg_left (norm_mellin_one_sub_one_le hδpos hδ4) (by linarith)
        _ ≤ 1 := by dsimp [δ]; field_simp [hXpos.ne']; linarith
    · simp
  have herr_scalar :
      6 * Real.log (4 * X) + 1 +
        (5 * (Real.log (x + h) + δ - 1 / 8) +
         (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
           (8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2)) ≤ 120 * Real.log X := by
    have hlog4 : Real.log (4 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ X by linarith)]
    have hlogxh : Real.log (x + h) ≤ 2 * Real.log X := (Real.log_le_log (by linarith) (by linarith)).trans hlog4
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlogqT : Real.log ((q : ℝ) * X ^ 4) ≤ 5 * Real.log X := by
      have hqT : (q : ℝ) * X ^ 4 ≤ X ^ 5 := by rw [show X ^ 5 = X * X ^ 4 by ring]; exact mul_le_mul_of_nonneg_right hqX (by positivity)
      calc Real.log ((q : ℝ) * X ^ 4) ≤ Real.log (X ^ 5) := Real.log_le_log (by positivity) hqT
        _ = 5 * Real.log X := by rw [Real.log_pow]; norm_num
    have hexpd : Real.exp (δ / 2) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
    have hsqxh : Real.sqrt (x + h) ≤ 2 * Real.sqrt X := by
      calc Real.sqrt (x + h) ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have htail :
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2) ≤ 10 * Real.log X := by
      have hnum1 : 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2 ≤ 320000 * X ^ 2 * Real.sqrt X := by
        dsimp [δ]
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow]
        have h1 : 8 * Real.sqrt (x + h) * Real.exp (δ / 2) ≤ 32 * Real.sqrt X := by
          nlinarith only [hsqxh, hexpd, Real.sqrt_nonneg X, Real.exp_pos (δ / 2)]
        have h2 : (100 : ℝ) ^ 2 = 10000 := by norm_num
        nlinarith only [h1, h2, sq_nonneg X, Real.sqrt_nonneg X]
      have hnum2 : 8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2 ≤ 80 * Real.log X / X ^ 8 := by
        rw [← pow_mul]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hlogqT_nn : 0 ≤ Real.log ((q : ℝ) * X ^ 4) := Real.log_nonneg (by nlinarith only [hq1, hT2])
      have hprod := mul_le_mul hnum1 hnum2 (div_nonneg (by linarith) (by positivity)) (by positivity)
      have hX5 : 320000 * 80 * Real.sqrt X ≤ 10 * X ^ 6 := by
        have hsqX : Real.sqrt X ≤ X := by nlinarith only [Real.sq_sqrt hXpos.le, hX]
        have hX2 : 1000 * X ≤ X ^ 2 := by nlinarith only [hX]
        have hX3 : 1000 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX, sq_nonneg X]
        have hX6 : X ^ 6 = X ^ 3 * X ^ 3 := by ring
        rw [hX6]
        nlinarith only [hsqX, hX, hX2, hX3]
      calc _ ≤ (320000 * X ^ 2 * Real.sqrt X) * (80 * Real.log X / X ^ 8) := hprod
        _ = (320000 * 80 * Real.sqrt X) / X ^ 6 * Real.log X := by field_simp [hXpos.ne']
        _ ≤ 10 * Real.log X := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hX5) hlogX_pos.le
    linarith only [hlog4, hlogxh, htail, hδ4, hlogX_ge4]
  have htri : ‖S_sharp - (if q = 1 then (h : ℂ) else 0)‖ ≤ 120 * Real.log X + ‖S_lo‖ + ‖S_hi1‖ + ‖S_hi2‖ := by
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    have hid :
        S_sharp - (if q = 1 then (h : ℂ) else 0) =
        -(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) -
        S_lo - S_hi1 + S_hi2 := by ring
    rw [hid]
    have h1 := norm_add_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) -
        S_lo - S_hi1) S_hi2
    have h2 := norm_sub_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) - S_lo) S_hi1
    have h3 := norm_sub_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0))) S_lo
    have h4 := norm_add_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))))
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0))
    have h5 := norm_add_le
      (-(mangoldtSum χ H - S_sharp))
      (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2)))
    rw [norm_neg] at h5
    rw [hZ_split] at hexp
    linarith only [h1, h2, h3, h4, h5, hsharp, hexp, hm1_err, herr_scalar]
  have h4sq : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := fun a b c d => by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
                    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h4sq _ _ _ _)

private lemma intervalIntegrable_S_sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℝ} (hh : 0 ≤ h) :
    let S_sharp (x : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) := by
  intro S_sharp
  have hmeas : Measurable S_sharp := Finset.measurable_sum _ fun n _ =>
    Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
  have hbdd : ∀ x : ℝ,
      ‖‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2‖ ≤
        ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    apply add_le_add
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
    · split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg hh]
      · rw [norm_zero]; exact hh
  exact (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2)).mono_fun'
    ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)

private lemma continuousOn_zero_hi_sum (Z : Finset ℂ) (c : ℂ → ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => ‖∑ ρ ∈ Z, c ρ * ((y : ℂ) ^ ρ)‖ ^ 2) (Set.Icc a b) := by
  refine (ContinuousOn.norm ?_).pow 2
  intro y hy
  refine (continuousAt_sum_finset Z _ y fun ρ _ => ?_).continuousWithinAt
  exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) ρ)


theorem selberg_primitive_mean_square (hGRH : GRHProp) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (X h : ℝ), 1000 ≤ X → (q : ℝ) ≤ X → 1 ≤ h → h ≤ X / 100 →
      let S_sharp (x : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
      ∫ x in (X / 8)..(2 * X), ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * X * (Real.log X) ^ 2 := by
  have hz0_pos : 0 < zetaLowZeroConst + 100 := by linarith [zetaLowZeroConst_nonneg]
  refine ⟨10 ^ 8 * (zetaLowZeroConst + 100) ^ 2, by positivity, ?_⟩
  intro q _ χ hχ X h hX hqX hh1 hhX S_sharp
  classical
  have hXpos : 0 < X := by linarith
  set δ : ℝ := 1 / (100 * X)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ (X ^ 4)
  let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
  let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
  let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
  let c_z (ρ : ℂ) : ℂ := mult ρ * mellin δ ρ / ρ
  let S_lo (x : ℝ) : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
  let S_hi1 (x : ℝ) : ℂ := ∑ ρ ∈ Z_hi, mult ρ * (((x + h : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
  let S_hi2 (x : ℝ) : ℂ := ∑ ρ ∈ Z_hi, mult ρ * ((x : ℂ) ^ ρ * mellin δ ρ / ρ)
  have hpt_err : ∀ x ∈ Set.Icc (X / 8) (2 * X),
      ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
        4 * (120 * Real.log X) ^ 2 + 4 * ‖S_lo x‖ ^ 2 + 4 * ‖S_hi1 x‖ ^ 2 + 4 * ‖S_hi2 x‖ ^ 2 :=
    fun x hx => selberg_pointwise_decomp hGRH χ hχ hX hqX hh1 hhX hx Z hZ
  have hS_lo_int := selberg_low_zero_L2 hGRH χ hχ hX hqX hh1 hhX hδpos hδ4 Z hZ
  have hS_hi_L2 := selberg_high_zero_L2 hGRH χ hχ hX hqX hh1 hhX hδpos hδ4 Z hZ
  have hG_eq : (fun y : ℝ => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) =
      (fun y : ℝ => ‖∑ ρ ∈ Z_hi, c_z ρ * ((y : ℂ) ^ ρ)‖ ^ 2) := by
    ext y; apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    exact Finset.sum_congr rfl fun ρ _ => by dsimp only [c_z]; ring
  have hG_cont : ContinuousOn (fun y : ℝ => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) (Set.Icc (X / 8) (3 * X)) := by
    rw [hG_eq]; exact continuousOn_zero_hi_sum Z_hi c_z (by linarith)
  have hS_hi1_int : ∫ x in (X / 8)..(2 * X), ‖S_hi1 x‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
    have hcomp : ∫ x in (X / 8)..(2 * X), ‖S_hi1 x‖ ^ 2 =
        ∫ y in (X / 8 + h)..(2 * X + h), ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2 :=
      intervalIntegral.integral_comp_add_right (fun y => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) h
    rw [hcomp]
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG_cont.intervalIntegrable_of_Icc (by linarith))).trans hS_hi_L2
  have hS_hi2_int : ∫ x in (X / 8)..(2 * X), ‖S_hi2 x‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 :=
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG_cont.intervalIntegrable_of_Icc (by linarith))).trans hS_hi_L2
  have hS_sharp_int : IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) :=
    intervalIntegrable_S_sharp χ (by linarith)
  have hS_lo_intg : IntervalIntegrable (fun x => ‖S_lo x‖ ^ 2) volume (X / 8) (2 * X) := by
    have hEq : (fun x : ℝ => ‖S_lo x‖ ^ 2) =
        (fun x : ℝ => ‖∑ ρ ∈ Z_lo, c_z ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ))‖ ^ 2) := by
      ext x; apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
      exact Finset.sum_congr rfl fun ρ _ => by dsimp only [c_z]; ring
    rw [hEq]
    exact (continuousOn_zero_diff_sum Z_lo c_z (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith)
  have hS_hi1_intg : IntervalIntegrable (fun x => ‖S_hi1 x‖ ^ 2) volume (X / 8) (2 * X) :=
    (hG_cont.comp (by fun_prop : Continuous fun x : ℝ => x + h).continuousOn
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hhX]⟩)).intervalIntegrable_of_Icc (by linarith)
  have hS_hi2_intg : IntervalIntegrable (fun x => ‖S_hi2 x‖ ^ 2) volume (X / 8) (2 * X) :=
    (hG_cont.mono (fun x (hx : x ∈ Set.Icc (X / 8) (2 * X)) => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable_of_Icc (by linarith)
  have hmono := intervalIntegral.integral_mono_on (by linarith : X / 8 ≤ 2 * X) hS_sharp_int
    (((intervalIntegrable_const.add (hS_lo_intg.const_mul 4)).add (hS_hi1_intg.const_mul 4)).add (hS_hi2_intg.const_mul 4))
    hpt_err
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add (hS_lo_intg.const_mul 4)).add (hS_hi1_intg.const_mul 4)) (hS_hi2_intg.const_mul 4),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hS_lo_intg.const_mul 4)) (hS_hi1_intg.const_mul 4),
    intervalIntegral.integral_add intervalIntegrable_const (hS_lo_intg.const_mul 4),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hconst_term : (2 * X - X / 8) * (4 * (120 * Real.log X) ^ 2) ≤ 200000 * h * X * (Real.log X) ^ 2 := by
    have h1 : (2 * X - X / 8) * (4 * (120 * Real.log X) ^ 2) = 108000 * X * (Real.log X) ^ 2 := by ring
    have hnn : 0 ≤ X * (Real.log X) ^ 2 := by positivity
    rw [h1]
    nlinarith only [hh1, hnn]
  have hz0 := zetaLowZeroConst_nonneg
  have hfinal_c :
      200000 + 4 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) +
      8 * (500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2) ≤
      10 ^ 8 * (zetaLowZeroConst + 100) ^ 2 := by nlinarith only [hz0]
  have hsum_all :
      ∫ x in (X / 8)..(2 * X), ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      (200000 + 4 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) +
        8 * (500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2)) * (h * X * (Real.log X) ^ 2) := by
    linarith only [hmono, hconst_term, hS_lo_int, hS_hi1_int, hS_hi2_int]
  exact (hsum_all.trans (mul_le_mul_of_nonneg_right hfinal_c (by positivity))).trans_eq (by ring)

end SingleN2sSelberg
end
end Reused6

section Reused7
open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace SingleN2sMain


private lemma selberg_imprimitive_unweighted_L2 (hGRH : GRHProp) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h L : ℝ),
      1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 → 0 ≤ L → L ≤ h →
      let U (z : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 (4 * X),
          if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
            (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0
      ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := selberg_primitive_mean_square hGRH
  refine ⟨4 * C_S + 1000, by positivity, ?_⟩
  intro X M _ χ h L hX hMX hh1 hhX hL0 hLh U
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ (X : ℝ) by linarith)]
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; linarith
    have h2 := pow_le_pow_left₀ (by linarith) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith
  have hU_int : IntervalIntegrable (fun z : ℝ => ‖U z‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
    have hmeas : Measurable U := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), (ArithmeticFunction.vonMangoldt n + 1)) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
    · rw [if_pos hc]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      linarith
    · rw [if_neg hc, norm_zero]; linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  by_cases hL1 : L < 1
  · have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ (3 * Real.log (X : ℝ)) ^ 2 := by
      intro z _
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hcard : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hab1 : (a : ℝ) < (b : ℝ) + 1 := by linarith
        have hab2 : (b : ℝ) < (a : ℝ) + 1 := by linarith
        have hlt1 : a < b + 1 := by exact_mod_cast hab1
        have hlt2 : b < a + 1 := by exact_mod_cast hab2
        omega
      dsimp only [U]; rw [← Finset.sum_filter]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L),
            ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0‖
          ≤ ∑ _n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L), (3 * Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith only [hXR]
            have hv : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (X : ℝ) := by
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
              have h2 : (n : ℝ) ≤ (X : ℝ) ^ 2 := (show (n : ℝ) ≤ (4 * X : ℝ) by exact_mod_cast hnI.2).trans h4X
              have h3 := Real.log_le_log (by exact_mod_cast hnI.1) h2
              rw [Real.log_pow] at h3; push_cast at h3; linarith
            refine (norm_sub_le _ _).trans ?_
            have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
            have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
            linarith
        _ = ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card * (3 * Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (3 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
        _ = 3 * Real.log (X : ℝ) := one_mul _
    calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2
        ≤ ∫ _z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (3 * Real.log (X : ℝ)) ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hU_int intervalIntegrable_const hpt
      _ = (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (4 * C_S + 1000) * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hsq_nn : 0 ≤ (Real.log (X : ℝ)) ^ 2 := sq_nonneg _
          have h1 : (2 * (X : ℝ) - (X : ℝ) / 8) * 9 ≤ 1000 * h * (X : ℝ) := by nlinarith only [hXR, hh1]
          have h2 : (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) ≤
              1000 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [h1, hsq_nn]
          have hnn : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          nlinarith only [h2, hCS_pos, hnn]
  · push_neg at hL1
    let q₀ : ℕ := χ.conductor
    haveI : NeZero q₀ := ⟨χ.conductor_ne_zero⟩
    let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hq₀_dvd : q₀ ∣ M := χ.conductor_dvd_level
    have hMpos : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hq₀_leX : (q₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.le_of_dvd hMpos hq₀_dvd).trans hMX
    have hχ_one_iff : χ = 1 ↔ q₀ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one
    have hfloor4X : ⌊4 * (X : ℝ)⌋₊ = 4 * X := by
      have : (4 * (X : ℝ)) = ((4 * X : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hprim := hCS q₀ χ₀ χ.primitiveCharacter_isPrimitive (X : ℝ) L hXR hq₀_leX hL1 (hLh.trans hhX)
    simp only [hfloor4X] at hprim
    let S_prim (z : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 (4 * X),
        if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
          (χ₀ (n : ZMod q₀) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let Bad : Finset ℕ := (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n M)
    let B (z : ℝ) : ℝ := ∑ n ∈ Bad, if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0
    have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)),
        ‖U z‖ ^ 2 ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 := by
      intro z hz
      have hcnt : ‖(∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
          (if q₀ = 1 then (L : ℂ) else 0)‖ ≤ 1 := by
        by_cases h1 : χ = 1
        · have hq1 : q₀ = 1 := hχ_one_iff.mp h1
          rw [if_pos hq1]
          simp only [if_pos h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_eq : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card =
              ⌊z + L⌋₊ - ⌊z⌋₊ := by
            have hset : (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L) =
                Finset.Ioc ⌊z⌋₊ ⌊z + L⌋₊ := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              have hz_nn : 0 ≤ z := by linarith [hz.1]
              have hzL_nn : 0 ≤ z + L := by linarith [hz.1]
              constructor
              · rintro ⟨_, hlt, hle⟩
                exact ⟨(Nat.floor_lt hz_nn).mpr hlt, (Nat.le_floor_iff hzL_nn).mpr hle⟩
              · rintro ⟨h1', h2'⟩
                have hlt : z < (n : ℝ) := (Nat.floor_lt hz_nn).mp h1'
                have hle : (n : ℝ) ≤ z + L := (Nat.le_floor_iff hzL_nn).mp h2'
                have hn1 : 1 ≤ n := by omega
                have hn4 : (n : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by push_cast; linarith [hz.2]
                exact ⟨⟨hn1, by exact_mod_cast hn4⟩, hlt, hle⟩
            rw [hset, Nat.card_Ioc]
          rw [hcard_eq]
          have hfl_le : ⌊z⌋₊ ≤ ⌊z + L⌋₊ := Nat.floor_mono (by linarith)
          have hcast : ((⌊z + L⌋₊ - ⌊z⌋₊ : ℕ) : ℂ) - (L : ℂ) = (((⌊z + L⌋₊ : ℝ) - (⌊z⌋₊ : ℝ) - L : ℝ) : ℂ) := by
            rw [Nat.cast_sub hfl_le]; push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          have h1a : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith [hz.1])
          have h1b : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
          have h2a : (⌊z + L⌋₊ : ℝ) ≤ z + L := Nat.floor_le (by linarith [hz.1])
          have h2b : z + L < (⌊z + L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (z + L)
          rw [abs_le]; constructor <;> linarith
        · have hqne : q₀ ≠ 1 := fun hq1 => h1 (hχ_one_iff.mpr hq1)
          simp [if_neg h1, if_neg hqne]
      have hdiff_eu : ‖(∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤ B z := by
        refine (norm_sum_le _ _).trans ?_
        have hsub :
            (∑ n ∈ Finset.Icc 1 (4 * X),
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖) =
            ∑ n ∈ Bad,
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnb => ?_
          have hcop : Nat.Coprime n M := by
            by_contra hnc; exact hnb (Finset.mem_filter.mpr ⟨hn, hnc⟩)
          have hcopZ : IsCoprime (n : ℤ) (M : ℤ) := by exact_mod_cast hcop.isCoprime
          have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
          simp only [Int.cast_natCast] at heq
          dsimp only [χ₀]; rw [heq, sub_self, zero_mul]; split_ifs <;> simp
        rw [hsub]
        refine Finset.sum_le_sum fun n hn => ?_
        have hncop : ¬ Nat.Coprime n M := (Finset.mem_filter.mp hn).2
        have hχ0 : χ (n : ZMod M) = 0 := by
          apply MulChar.map_nonunit
          intro hu
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        rw [hχ0, zero_sub]
        split_ifs
        · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
        · rw [norm_zero]
      have hdecomp : U z =
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) -
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0)) := by
        dsimp only [U, S_prim]
        have hcancel : ∀ a b c d : ℂ, (a - c) + b - (d - c) = a + b - d := fun a b c d => by ring
        rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      have htri : ‖U z‖ ≤ ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1 := by
        rw [hdecomp]
        have h1 := norm_sub_le
          ((S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
            ∑ n ∈ Finset.Icc 1 (4 * X),
              if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0))
        have h2 := norm_add_le
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0))
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
        linarith only [h1, h2, hdiff_eu, hcnt]
      have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := fun a b c => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
          sq_nonneg a, sq_nonneg b, sq_nonneg c]
      calc ‖U z‖ ^ 2 ≤ (‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 * 1 ^ 2 := h3sq _ _ _
        _ = _ := by ring

    have hB_int : IntervalIntegrable (fun z : ℝ => (B z) ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable B := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2)).mono_fun'
        (hmeas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
      exact pow_le_pow_left₀ hBnn (Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]) 2
    have hB_L2 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2 ≤ 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hexpB : ∀ z : ℝ, (B z) ^ 2 ≤
          (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z := fun z => by
        have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        have hBle : B z ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
        nlinarith only [hBnn, hBle]
      have hB1_int : ∀ n ∈ Bad, IntervalIntegrable
          (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0)
          volume ((X : ℝ) / 8) (2 * (X : ℝ)) := fun n _ => by
        have hmeas : Measurable (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) :=
          Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
        refine (intervalIntegrable_const (c := ArithmeticFunction.vonMangoldt n)).mono_fun' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs
        · rw [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      have hB_int1 : IntervalIntegrable B volume ((X : ℝ) / 8) (2 * (X : ℝ)) :=
        intervalIntegrable_sum_finset Bad _ _ _ hB1_int
      have hB_L1 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z ≤ L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n := by
        dsimp only [B]
        rw [intervalIntegral_sum_finset Bad _ _ _ hB1_int, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hind : ∀ z : ℝ, (if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) =
            (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z := fun z => by
          by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
          · rw [if_pos hc, Set.indicator_of_mem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) ⟨by linarith [hc.2], hc.1⟩]
          · rw [if_neg hc, Set.indicator_of_notMem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) (fun hx => hc ⟨hx.2, by linarith [hx.1]⟩)]
        simp_rw [hind]
        calc ∫ z in Set.Ioc ((X : ℝ) / 8) (2 * (X : ℝ)), (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z
            ≤ ∫ z in Set.Ico ((n : ℝ) - L) (n : ℝ), ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
              exact MeasureTheory.setIntegral_mono_set
                (integrableOn_const (by simp [Real.volume_Ico]))
                (Filter.Eventually.of_forall fun _ => ArithmeticFunction.vonMangoldt_nonneg)
                (Filter.Eventually.of_forall fun _ hx => hx.2)
          _ = L * ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      have heu := euler_loss_sum_le (by omega : 100 ≤ X) hMpos hMX
      have hBad_nn : 0 ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2
          ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z :=
            intervalIntegral.integral_mono_on (by linarith) hB_int (hB_int1.const_mul _) fun z _ => hexpB z
        _ = (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * (L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) :=
            mul_le_mul_of_nonneg_left hB_L1 hBad_nn
        _ = L * (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2 := by ring
        _ ≤ h * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 :=
            mul_le_mul hLh (pow_le_pow_left₀ hBad_nn heu 2) (sq_nonneg _) (by linarith)
        _ = 16 * h * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ 16 * h * (4 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (sq_nonneg _)
        _ = 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hSp_int : IntervalIntegrable (fun z : ℝ => ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2)
        volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable S_prim := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n) + L) ^ 2)).mono_fun'
        ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have h1 : ‖S_prim z‖ ≤ ∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
          · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg)
      have h2 : ‖if q₀ = 1 then (L : ℂ) else 0‖ ≤ L := by split_ifs <;> [rw [Complex.norm_real, Real.norm_of_nonneg hL0]; simp [hL0]]
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith : (X : ℝ) / 8 ≤ 2 * (X : ℝ)) hU_int
      (((hSp_int.const_mul 4).add (hB_int.const_mul 4)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add ((hSp_int.const_mul 4).add (hB_int.const_mul 4)) intervalIntegrable_const,
      intervalIntegral.integral_add (hSp_int.const_mul 4) (hB_int.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hprim_h : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
      hprim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLh hCS_pos.le) hXpos.le) (sq_nonneg _))
    have h4_bd : (2 * (X : ℝ) - (X : ℝ) / 8) * 4 ≤ 10 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
      have h1 : 1 ≤ h * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hh1, hsq]
      nlinarith only [h1, hXpos]
    have hnn_tot : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    linarith only [hmono, hprim_h, hB_L2, h4_bd, hnn_tot]


theorem selberg_imprimitive_weighted_L2 (hGRH : GRHProp) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ),
      1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 →
      let T (x : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 X,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0
      ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 ≤ C_W * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_U, hCU_pos, hCU⟩ := selberg_imprimitive_unweighted_L2 hGRH
  refine ⟨4 * C_U, by positivity, ?_⟩
  intro X M _ χ h hX hMX hh1 hhX T
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  let f (n : ℕ) : ℂ := χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0
  let U (z L : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then f n else 0

  have hT_zero_lo : ∀ x : ℝ, x < (X : ℝ) / 8 → T x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hc : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
    · rw [if_pos hc]
      have hle : (n : ℝ) / (X : ℝ) ≤ 1 / 5 := by
        rw [div_le_iff₀ hXpos]; linarith [hc.2, hhX, hx]
      rw [tentW_eq_zero_of_le hle, Complex.ofReal_zero, zero_mul]
    · rw [if_neg hc]
  have hT_zero_hi : ∀ x : ℝ, 4 * (X : ℝ) / 5 < x → T x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hc : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
    · rw [if_pos hc]
      have hge : 4 / 5 ≤ (n : ℝ) / (X : ℝ) := by
        rw [le_div_iff₀ hXpos]; linarith [hc.1, hx]
      rw [tentW_eq_zero_of_ge hge, Complex.ofReal_zero, zero_mul]
    · rw [if_neg hc]
  have hT_int_all : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖T x‖ ^ 2) volume a b := fun a b => by
    have hmeas : Measurable T := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    by_cases hc : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
    · rw [if_pos hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (tentW_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
    · rw [if_neg hc, norm_zero]; exact norm_nonneg _
  have hred : ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 = ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖T x‖ ^ 2 := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (hT_int_all (-h) ((X : ℝ) / 8)) (hT_int_all ((X : ℝ) / 8) (X : ℝ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (hT_int_all ((X : ℝ) / 8) (4 * (X : ℝ) / 5)) (hT_int_all (4 * (X : ℝ) / 5) (X : ℝ))).symm
    have hz1 : ∫ x in (-h)..((X : ℝ) / 8), ‖T x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hae : ∀ᵐ x ∂volume.restrict (Set.Ioc (-h) ((X : ℝ) / 8)), ‖T x‖ ^ 2 = 0 := by
        have hne : ∀ᵐ x ∂volume, x ≠ (X : ℝ) / 8 := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with x hne' hx
        rw [hT_zero_lo x (lt_of_le_of_ne hx.2 hne'), norm_zero, zero_pow two_ne_zero]
      exact MeasureTheory.integral_eq_zero_of_ae hae
    have hz2 : ∫ x in (4 * (X : ℝ) / 5)..(X : ℝ), ‖T x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        rw [hT_zero_hi x hx.1, norm_zero, zero_pow two_ne_zero]
    linarith
  rw [hred]

  have hpt : ∀ x ∈ Set.Icc ((X : ℝ) / 8) (4 * (X : ℝ) / 5),
      ‖T x‖ ^ 2 ≤ 2 * ‖U x h‖ ^ 2 + 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2 := by
    intro x hx
    have htd_meas : Measurable (fun s : ℝ => tentWDeriv ((x + s) / (X : ℝ))) := by
      unfold tentWDeriv
      have hm : Measurable (fun s : ℝ => (x + s) / (X : ℝ)) := (measurable_const.add measurable_id).div_const _
      exact Measurable.ite (measurableSet_Ioo.preimage hm) measurable_const
        (Measurable.ite (measurableSet_Ioo.preimage hm) measurable_const measurable_const)
    have htd_bd : ∀ s : ℝ, ‖tentWDeriv ((x + s) / (X : ℝ))‖ ≤ 10 / 3 := fun s => by
      unfold tentWDeriv; split_ifs <;> norm_num
    have htent_rep : ∀ n ∈ Finset.Icc 1 X, x < (n : ℝ) → (n : ℝ) ≤ x + h →
        tentW ((n : ℝ) / (X : ℝ)) = tentW (x / (X : ℝ)) +
          (1 / (X : ℝ)) * ∫ s in (0 : ℝ)..h, if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0 := by
      intro n _ hlt hle
      have hsub := tentW_sub_eq_integral (x / (X : ℝ)) ((n : ℝ) / (X : ℝ))
      have hch : ∫ t in (x / (X : ℝ))..((n : ℝ) / (X : ℝ)), tentWDeriv t =
          (1 / (X : ℝ)) * ∫ s in (0 : ℝ)..((n : ℝ) - x), tentWDeriv ((x + s) / (X : ℝ)) := by
        have hc1 := intervalIntegral.integral_comp_div (f := tentWDeriv) (a := x) (b := (n : ℝ)) (c := (X : ℝ))
        have hc2 := intervalIntegral.integral_comp_add_left (f := fun y : ℝ => tentWDeriv (y / (X : ℝ))) (d := x) (a := 0) (b := (n : ℝ) - x)
        rw [add_zero, add_sub_cancel] at hc2
        rw [← hc2, smul_eq_mul] at hc1
        rw [hc1 hXpos.ne', ← mul_assoc, one_div_mul_cancel hXpos.ne', one_mul]
      have hind : ∫ s in (0 : ℝ)..h, (if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) =
          ∫ s in (0 : ℝ)..((n : ℝ) - x), tentWDeriv ((x + s) / (X : ℝ)) := by
        have hint_fn : IntervalIntegrable (fun s : ℝ => if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) volume 0 h := by
          refine (intervalIntegrable_const (c := (10 / 3 : ℝ))).mono_fun'
            (Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const) htd_meas measurable_const).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s => by dsimp only; split_ifs <;> [exact htd_bd s; norm_num])
        have hsub1 : Set.uIcc (0 : ℝ) ((n : ℝ) - x) ⊆ Set.uIcc (0 : ℝ) h := by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_right (by linarith)
        have hsub2 : Set.uIcc ((n : ℝ) - x) h ⊆ Set.uIcc (0 : ℝ) h := by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_left (by linarith)
        have hsp := (intervalIntegral.integral_add_adjacent_intervals (hint_fn.mono_set hsub1) (hint_fn.mono_set hsub2)).symm
        rw [hsp]
        have h1 : ∫ s in (0 : ℝ)..((n : ℝ) - x), (if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) =
            ∫ s in (0 : ℝ)..((n : ℝ) - x), tentWDeriv ((x + s) / (X : ℝ)) := by
          rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
          have hne : ∀ᵐ s ∂volume, s ≠ (n : ℝ) - x := by rw [ae_iff]; simp
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with s hne' hs
          rw [if_pos (by have := lt_of_le_of_ne hs.2 hne'; linarith)]
        have h2 : ∫ s in ((n : ℝ) - x)..h, (if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [if_neg (by linarith [hs.1])]
        linarith
      rw [hind, ← hch, ← hsub]; ring
    have hT_eq : T x = ((tentW (x / (X : ℝ)) : ℝ) : ℂ) * U x h +
        ((1 / (X : ℝ) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s) := by

      have hU_eq : ∀ s : ℝ, 0 ≤ s → s ≤ h →
          U (x + s) (h - s) = ∑ n ∈ Finset.Icc 1 X, if x + s < (n : ℝ) ∧ (n : ℝ) ≤ x + h then f n else 0 := by
        intro s hs0 hsh
        dsimp only [U]
        have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 (4 * X) := Finset.Icc_subset_Icc_right (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n _ => by rw [show x + s + (h - s) = x + h by ring]
        · intro n hn hnx
          have hnI := Finset.mem_Icc.mp hn
          have hngt : X < n := by by_contra hle; exact hnx (Finset.mem_Icc.mpr ⟨hnI.1, by omega⟩)
          have hngtR : (X : ℝ) < (n : ℝ) := by exact_mod_cast hngt
          rw [if_neg (fun hc => by linarith [hc.2, hx.2, hhX])]
      have hUh : U x h = ∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then f n else 0 := by
        simpa using hU_eq 0 le_rfl (by linarith)
      have hterm_int : ∀ n ∈ Finset.Icc 1 X, IntervalIntegrable
          (fun s : ℝ => (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (if x + s < (n : ℝ) then ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) else 0) * f n else 0)) volume 0 h := by
        intro n _
        have hmeas : Measurable (fun s : ℝ => if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (if x + s < (n : ℝ) then ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) else 0) * f n else 0) :=
          Measurable.ite (by by_cases h' : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h <;> simp [h'])
            ((Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
              (Complex.continuous_ofReal.measurable.comp htd_meas) measurable_const).mul measurable_const)
            measurable_const
        refine (intervalIntegrable_const (c := (10 / 3 : ℝ) * ‖f n‖)).mono_fun' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        split_ifs
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (htd_bd s) (norm_nonneg _)
        · rw [zero_mul, norm_zero]; positivity
        · rw [norm_zero]; positivity
      have hsum_int :
          (∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)) =
          ∑ n ∈ Finset.Icc 1 X,
            if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
              ((∫ s in (0 : ℝ)..h, if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0 : ℝ) : ℂ) * f n else 0 := by
        have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) h,
            ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s) =
            ∑ n ∈ Finset.Icc 1 X,
              if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
                (if x + s < (n : ℝ) then ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) else 0) * f n else 0 := by
          intro s hs
          rw [Set.uIcc_of_le (by linarith)] at hs
          rw [hU_eq s hs.1 hs.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases h1 : x + s < (n : ℝ) ∧ (n : ℝ) ≤ x + h
          · rw [if_pos h1, if_pos ⟨by linarith [h1.1, hs.1], h1.2⟩, if_pos h1.1]
          · rw [if_neg h1, mul_zero]
            by_cases h2 : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
            · rw [if_pos h2, if_neg (fun h3 => h1 ⟨h3, h2.2⟩), zero_mul]
            · rw [if_neg h2]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral_sum_finset _ _ _ _ hterm_int]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h2 : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
        · rw [if_pos h2]
          simp only [if_pos h2, intervalIntegral.integral_mul_const]
          congr 1
          rw [← intervalIntegral.integral_ofReal]
          exact intervalIntegral.integral_congr fun s _ => by split_ifs <;> simp
        · simp [if_neg h2]
      rw [hUh, hsum_int, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h2 : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
      · rw [if_pos h2, if_pos h2, if_pos h2, htent_rep n hn h2.1 h2.2]
        push_cast; ring
      · simp [if_neg h2]
    rw [hT_eq]
    have htri : ‖((tentW (x / (X : ℝ)) : ℝ) : ℂ) * U x h +
        ((1 / (X : ℝ) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖ ≤
        ‖U x h‖ + ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖((tentW (x / (X : ℝ)) : ℝ) : ℂ) * U x h‖ ≤ ‖U x h‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (tentW_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
      have hU_s_int : IntervalIntegrable (fun s : ℝ => ‖U (x + s) (h - s)‖) volume 0 h := by
        have hmeas : Measurable (fun s : ℝ => U (x + s) (h - s)) := Finset.measurable_sum _ fun n _ => by
          simp_rw [show ∀ s : ℝ, x + s + (h - s) = x + h by intro s; ring]
          exact Measurable.ite ((measurableSet_lt (f := fun s : ℝ => x + s) (g := fun _ => (n : ℝ))
            (measurable_const.add measurable_id) measurable_const).inter (MeasurableSet.const _))
            measurable_const measurable_const
        refine (intervalIntegrable_const (c := ∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖)).mono_fun' hmeas.norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)
      have h2 : ‖((1 / (X : ℝ) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖ ≤
          ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := h) (by linarith)
          (f := fun s => ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s))
        have htdU_int : IntervalIntegrable (fun s : ℝ => ‖((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖) volume 0 h := by
          have hmeas : Measurable (fun s : ℝ => ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)) := by
            refine (Complex.continuous_ofReal.measurable.comp htd_meas).mul (Finset.measurable_sum _ fun n _ => ?_)
            simp_rw [show ∀ s : ℝ, x + s + (h - s) = x + h by intro s; ring]
            exact Measurable.ite ((measurableSet_lt (f := fun s : ℝ => x + s) (g := fun _ => (n : ℝ))
              (measurable_const.add measurable_id) measurable_const).inter (MeasurableSet.const _))
              measurable_const measurable_const
          refine (intervalIntegrable_const (c := (10 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖)).mono_fun'
            hmeas.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real]
          exact mul_le_mul (htd_bd s) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp))
            (norm_nonneg _) (by positivity)
        have hmono_s : ∫ s in (0 : ℝ)..h, ‖((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖ ≤
            (10 / 3 : ℝ) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith) htdU_int (hU_s_int.const_mul _) fun s _ => ?_
          rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (htd_bd s) (norm_nonneg _)
        have hcomb := hni.trans hmono_s
        have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (X : ℝ) by positivity)
        linarith [show (1 / (X : ℝ)) * ((10 / 3 : ℝ) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) =
          ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ by ring]
      linarith
    have hcs : (∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2 := by
      have hmeas : Measurable (fun s : ℝ => U (x + s) (h - s)) := Finset.measurable_sum _ fun n _ => by
        simp_rw [show ∀ s : ℝ, x + s + (h - s) = x + h by intro s; ring]
        exact Measurable.ite ((measurableSet_lt (f := fun s : ℝ => x + s) (g := fun _ => (n : ℝ))
          (measurable_const.add measurable_id) measurable_const).inter (MeasurableSet.const _))
          measurable_const measurable_const
      have hI1 : IntervalIntegrable (fun s : ℝ => ‖U (x + s) (h - s)‖) volume 0 h :=
        (intervalIntegrable_const (c := ∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖)).mono_fun' hmeas.norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp))
      have hI2 : IntervalIntegrable (fun s : ℝ => ‖U (x + s) (h - s)‖ ^ 2) volume 0 h :=
        (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun' (hmeas.norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => by dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2)
      set I := ∫ t in (0 : ℝ)..h, ‖U (x + t) (h - t)‖
      have hvar : 0 ≤ ∫ s in (0 : ℝ)..h, (h * ‖U (x + s) (h - s)‖ - I) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hexp : ∀ s, (h * ‖U (x + s) (h - s)‖ - I) ^ 2 =
          h ^ 2 * ‖U (x + s) (h - s)‖ ^ 2 - 2 * h * I * ‖U (x + s) (h - s)‖ + I ^ 2 := fun s => by ring
      simp_rw [hexp] at hvar
      rw [intervalIntegral.integral_add ((hI2.const_mul _).sub (hI1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hI2.const_mul _) (hI1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hvar
      nlinarith only [hvar, hh1]
    have h2sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith only [sq_nonneg (a - b)]
    calc _ ≤ (‖U x h‖ + ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖U x h‖ ^ 2 + 2 * (((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 := h2sq _ _
      _ = 2 * ‖U x h‖ ^ 2 + 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * (∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 := by ring
      _ ≤ 2 * ‖U x h‖ ^ 2 + 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * (h * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 by positivity)
          linarith
      _ = _ := by ring

  have hjoint_int : Integrable (Function.uncurry fun x s : ℝ => ‖U (x + s) (h - s)‖ ^ 2)
      ((volume.restrict (Set.Ioc ((X : ℝ) / 8) (4 * (X : ℝ) / 5))).prod (volume.restrict (Set.Ioc 0 h))) := by
    rw [Measure.prod_restrict]
    have hmeas2 : Measurable (Function.uncurry fun x s : ℝ => U (x + s) (h - s)) := by
      change Measurable (fun p : ℝ × ℝ => ∑ n ∈ Finset.Icc 1 (4 * X), if p.1 + p.2 < (n : ℝ) ∧ (n : ℝ) ≤ p.1 + p.2 + (h - p.2) then f n else 0)
      refine Finset.measurable_sum _ fun n _ => ?_
      simp_rw [show ∀ p : ℝ × ℝ, p.1 + p.2 + (h - p.2) = p.1 + h by intro p; ring]
      exact Measurable.ite ((measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_const))) measurable_const measurable_const
    have hfin : (volume.prod volume) (Set.Ioc ((X : ℝ) / 8) (4 * (X : ℝ) / 5) ×ˢ Set.Ioc 0 h) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc ((X : ℝ) / 8) (4 * (X : ℝ) / 5) ×ˢ Set.Ioc 0 h)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin⟩
    refine (integrable_const ((∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono'
      (hmeas2.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
  have hU_h_int : IntervalIntegrable (fun x : ℝ => ‖U x h‖ ^ 2) volume ((X : ℝ) / 8) (4 * (X : ℝ) / 5) := by
    have hmeas : Measurable (fun x : ℝ => U x h) := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
  have hinner_int : IntervalIntegrable (fun x : ℝ => ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2)
      volume ((X : ℝ) / 8) (4 * (X : ℝ) / 5) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact hjoint_int.integral_prod_left
  have houter_int : IntervalIntegrable (fun s : ℝ => ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2)
      volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (X : ℝ) / 8 ≤ 4 * (X : ℝ) / 5 by linarith)]
    exact hjoint_int.integral_prod_right
  have hFub :
      ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), (∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2) =
      ∫ s in (0 : ℝ)..h, (∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le (show (X : ℝ) / 8 ≤ 4 * (X : ℝ) / 5 by linarith),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact MeasureTheory.integral_integral_swap hjoint_int
  have hterm1 : ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U x h‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hU_big_int : IntervalIntegrable (fun x : ℝ => ‖U x h‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable (fun x : ℝ => U x h) := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun'
        (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
    exact (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hU_big_int).trans (hCU X M χ h h hX hMX hh1 hhX (by linarith) le_rfl)
  have hterm2 : ∫ s in (0 : ℝ)..h, (∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2) ≤
      h * (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
    calc ∫ s in (0 : ℝ)..h, (∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2)
        ≤ ∫ _s in (0 : ℝ)..h, (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) houter_int intervalIntegrable_const fun s hs => ?_
          rw [intervalIntegral.integral_comp_add_right (fun z => ‖U z (h - s)‖ ^ 2) s]
          have hU_s_big : IntervalIntegrable (fun z : ℝ => ‖U z (h - s)‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
            have hmeas : Measurable (fun z : ℝ => U z (h - s)) := Finset.measurable_sum _ fun n _ =>
              Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
                (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
            refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun'
              (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
          exact (intervalIntegral.integral_mono_interval (by linarith [hs.1]) (by linarith [hs.2, hhX]) (by linarith [hs.2, hhX])
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) hU_s_big).trans
            (hCU X M χ h (h - s) hX hMX hh1 hhX (by linarith [hs.2]) (by linarith [hs.1]))
      _ = h * (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hmono := intervalIntegral.integral_mono_on (by linarith : (X : ℝ) / 8 ≤ 4 * (X : ℝ) / 5)
    (hT_int_all _ _) ((hU_h_int.const_mul 2).add (hinner_int.const_mul (2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h))) hpt
  rw [intervalIntegral.integral_add (hU_h_int.const_mul 2) (hinner_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFub] at hmono
  have hcoef : 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * h ≤ 1 := by
    have h1 : h / (X : ℝ) ≤ 1 / 100 := (div_le_iff₀ hXpos).mpr (by linarith)
    have h2 : (h / (X : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * h = (200 / 9 : ℝ) * (h / (X : ℝ)) ^ 2 := by
      field_simp [hXpos.ne']; ring
    rw [h3]; nlinarith only [h2]
  have h2_bd : 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * (h * (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) ≤
      C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hnn : 0 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    nlinarith only [hcoef, hnn]
  have hterm2_scaled := mul_le_mul_of_nonneg_left hterm2 (show (0 : ℝ) ≤ 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h by positivity)
  have hnn_tot : 0 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
  linarith only [hmono, hterm1, hterm2_scaled, h2_bd, hnn_tot]


end SingleN2sMain
end
end Reused7

section Reused8
open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace SingleN2sMain



lemma ramanujanSum_div_totient_eq {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    ramanujanSum M a / (Nat.totient M : ℂ) =
      ((ArithmeticFunction.moebius (M / Nat.gcd a M) : ℝ) / (Nat.totient (M / Nat.gcd a M) : ℝ) : ℂ) := by
  haveI : NeZero M := ⟨by omega⟩
  set g : ℕ := Nat.gcd a M
  set m : ℕ := M / g
  set a' : ℕ := a / g
  have hgM : g ∣ M := Nat.gcd_dvd_right a M
  have hga : g ∣ a := Nat.gcd_dvd_left a M
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right a hM
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hM hgM) hg1
  haveI : NeZero m := ⟨by omega⟩
  have hmM : m ∣ M := Nat.div_dvd_of_dvd hgM
  have hcop_am : Nat.Coprime a' m := by
    have h := Nat.coprime_div_gcd_div_gcd hg1 (m := a) (n := M)
    exact h

  have hsum_units : ∀ (N : ℕ) [NeZero N] (b : ℕ),
      ramanujanSum N b = ∑ v : (ZMod N)ˣ, e (((((v : ZMod N).val) * b : ℕ) : ℝ) / (N : ℝ)) := by
    intro N _ b
    unfold ramanujanSum
    refine Finset.sum_bij (fun k hk => ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2)
      (fun _ _ => Finset.mem_univ _) (fun x hx y hy hxy => ?_) (fun v _ => ?_) (fun k hk => ?_)
    · have hval := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hxy
      simp only [ZMod.coe_unitOfCoprime] at hval
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      by_cases hN_eq : N = 1
      · omega
      · have hxlt : x < N := by
          by_contra hge; have hxN : x = N := by omega
          have hcop := (Finset.mem_filter.mp hx).2; rw [hxN] at hcop
          have := (Nat.coprime_self N).mp hcop; omega
        have hylt : y < N := by
          by_contra hge; have hyN : y = N := by omega
          have hcop := (Finset.mem_filter.mp hy).2; rw [hyN] at hcop
          have := (Nat.coprime_self N).mp hcop; omega
        have h1 := congrArg ZMod.val hval
        rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at h1
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      let k := if (v : ZMod N).val = 0 then N else (v : ZMod N).val
      have hk_cop : Nat.Coprime k N := by
        have hv_cop : Nat.Coprime (v : ZMod N).val N := (ZMod.isUnit_iff_coprime _ N).mp (by simpa using v.isUnit)
        dsimp only [k]; split_ifs with h0
        · rw [h0] at hv_cop; have hN1' := (Nat.coprime_zero_left N).mp hv_cop; rw [hN1']; exact Nat.coprime_one_left 1
        · exact hv_cop
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_cop⟩, ?_⟩
      · dsimp only [k]; split_ifs <;> omega
      · dsimp only [k]; split_ifs with h0
        · exact le_rfl
        · exact (ZMod.val_lt (v : ZMod N)).le
      · apply Units.ext; simp only [ZMod.coe_unitOfCoprime]
        dsimp only [k]; split_ifs with h0
        · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (v : ZMod N), h0, Nat.cast_zero]
        · exact ZMod.natCast_zmod_val (v : ZMod N)
    · have hmod : (((ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2 : (ZMod N)ˣ) : ZMod N).val) = k % N := by
        simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      rw [hmod]
      have h1 : (k : ℝ) = ((k % N : ℕ) : ℝ) + (N : ℝ) * ((k / N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div k N).symm
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
      set sh : ℤ := (((k / N) * b : ℕ) : ℤ)
      have heq : (((k * b : ℕ) : ℝ) / (N : ℝ)) = (((((k % N) * b : ℕ) : ℝ) / (N : ℝ))) + (sh : ℝ) := by
        dsimp only [sh]
        rw [Int.cast_natCast, Nat.cast_mul k b, h1, Nat.cast_mul (k % N) b, Nat.cast_mul (k / N) b]
        field_simp [hNne]
      rw [heq, e_periodic]

  let proj : (ZMod M)ˣ →* (ZMod m)ˣ := ZMod.unitsMap hmM
  have hsurj : Function.Surjective proj := ZMod.unitsMap_surjective hmM
  have hfib_card : ∀ u : (ZMod m)ˣ, (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u)).card * Nat.totient m = Nat.totient M := by
    intro u
    obtain ⟨v₀, rfl⟩ := hsurj u
    have hbij : (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = proj v₀)).card =
        (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = 1)).card := by
      refine Finset.card_bij (fun v _ => v * v₀⁻¹) (fun v hv => ?_) (fun a _ b _ h => mul_right_cancel h)
        (fun k hk => ⟨k * v₀, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [map_mul, map_inv, hv, mul_inv_cancel]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [map_mul, hk, one_mul]
    have htot_eq : (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = 1)).card * Fintype.card (ZMod m)ˣ =
        Fintype.card (ZMod M)ˣ := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have heq_all : ∀ w ∈ (Finset.univ : Finset (ZMod m)ˣ),
          (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = w)).card =
          (Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = 1)).card := by
        intro w _; obtain ⟨v₁, rfl⟩ := hsurj w
        refine Finset.card_bij (fun v _ => v * v₁⁻¹) (fun v hv => ?_) (fun a _ b _ h => mul_right_cancel h)
          (fun k hk => ⟨k * v₁, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [map_mul, map_inv, hv, mul_inv_cancel]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [map_mul, hk, one_mul]
      rw [Finset.sum_congr rfl heq_all, Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.card_univ, mul_comm] at hpart
      exact hpart.symm
    rw [hbij, ← ZMod.card_units_eq_totient m, ← ZMod.card_units_eq_totient M]
    exact htot_eq
  have hval_e : ∀ v : (ZMod M)ˣ,
      e (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) =
      e ((((((proj v : (ZMod m)ˣ) : ZMod m).val) * a' : ℕ) : ℝ) / (m : ℝ)) := by
    intro v
    have hcast : ((proj v : (ZMod m)ˣ) : ZMod m) = ((v : ZMod M).val : ZMod m) := by
      dsimp only [proj]
      rw [ZMod.unitsMap_val]
      conv_lhs => rw [← ZMod.natCast_zmod_val (v : ZMod M)]
      rw [ZMod.cast_natCast hmM]
    have hmod : (((proj v : (ZMod m)ˣ) : ZMod m).val) = (v : ZMod M).val % m := by
      rw [hcast, ZMod.val_natCast]
    rw [hmod]
    have ha_eq : (a : ℝ) / (M : ℝ) = (a' : ℝ) / (m : ℝ) := by
      have h1 : g * a' = a := Nat.mul_div_cancel' hga
      have h2 : g * m = M := Nat.mul_div_cancel' hgM
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      rw [div_eq_div_iff hMR hmR]
      have : ((a * m : ℕ) : ℝ) = ((a' * M : ℕ) : ℝ) := by
        exact_mod_cast (by calc a * m = (g * a') * m := by rw [h1]
          _ = a' * (g * m) := by ring
          _ = a' * M := by rw [h2])
      push_cast at this; exact this
    have hdiv : ((v : ZMod M).val : ℝ) = (((v : ZMod M).val % m : ℕ) : ℝ) + (m : ℝ) * (((v : ZMod M).val / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (v : ZMod M).val m).symm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    set sh : ℤ := ((((v : ZMod M).val / m) * a' : ℕ) : ℤ)
    have harg : (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) =
        (((((v : ZMod M).val % m) * a' : ℕ) : ℝ) / (m : ℝ)) + (sh : ℝ) := by
      dsimp only [sh]
      rw [Int.cast_natCast, Nat.cast_mul ((v : ZMod M).val) a, mul_div_assoc, ha_eq, ← mul_div_assoc, hdiv,
        Nat.cast_mul ((v : ZMod M).val % m) a', Nat.cast_mul ((v : ZMod M).val / m) a']
      field_simp [hmR]
    rw [harg, e_periodic]
  have hram_M : ramanujanSum M a =
      (((Nat.totient M : ℝ) / (Nat.totient m : ℝ) : ℝ) : ℂ) * ramanujanSum m a' := by
    rw [hsum_units M a, hsum_units m a']
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hinner : ∀ u ∈ (Finset.univ : Finset (ZMod m)ˣ),
        ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u), e (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) =
        (((Nat.totient M : ℝ) / (Nat.totient m : ℝ) : ℝ) : ℂ) * e (((((u : ZMod m).val) * a' : ℕ) : ℝ) / (m : ℝ)) := by
      intro u _
      have hcongr : ∀ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u),
          e (((((v : ZMod M).val) * a : ℕ) : ℝ) / (M : ℝ)) = e (((((u : ZMod m).val) * a' : ℕ) : ℝ) / (m : ℝ)) := by
        intro v hv; rw [hval_e v, (Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfc := hfib_card u
      have htot_m_ne : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
      have hR : ((Finset.univ.filter (fun v : (ZMod M)ˣ => proj v = u)).card : ℝ) =
          (Nat.totient M : ℝ) / (Nat.totient m : ℝ) := by
        rw [eq_div_iff htot_m_ne]; exact_mod_cast hfc
      rw [← hR]; simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

  have hram_m : ramanujanSum m a' = (ArithmeticFunction.moebius m : ℂ) := by
    have hperm : ramanujanSum m a' = ramanujanSum m 1 := by
      rw [hsum_units m a', hsum_units m 1]
      let u_a : (ZMod m)ˣ := ZMod.unitOfCoprime a' hcop_am
      refine Finset.sum_bij (fun u _ => u * u_a) (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => mul_right_cancel h) (fun w _ => ⟨w * u_a⁻¹, Finset.mem_univ _, by simp⟩) (fun u _ => ?_)
      have hmod : (((u * u_a : (ZMod m)ˣ) : ZMod m).val) = ((u : ZMod m).val * a') % m := by
        rw [Units.val_mul, ZMod.coe_unitOfCoprime]
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod m)]
        rw [← Nat.cast_mul, ZMod.val_natCast]
      rw [hmod, mul_one]
      have hdiv : (((u : ZMod m).val * a' : ℕ) : ℝ) = ((((u : ZMod m).val * a') % m : ℕ) : ℝ) +
          (m : ℝ) * ((((u : ZMod m).val * a') / m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div ((u : ZMod m).val * a') m).symm
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      set sh : ℤ := ((((u : ZMod m).val * a') / m : ℕ) : ℤ)
      have harg : ((((u : ZMod m).val * a' : ℕ) : ℝ) / (m : ℝ)) =
          (((((u : ZMod m).val * a') % m : ℕ) : ℝ) / (m : ℝ)) + (sh : ℝ) := by
        dsimp only [sh]; rw [Int.cast_natCast, hdiv]; field_simp [hmR]
      rw [harg, e_periodic]
    rw [hperm, ramanujanSum_eq_moebius_sum hm1 1]
    have h1m : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hne; rw [if_neg (fun h => hne (Nat.dvd_one.mp h))]
    · intro h; exact absurd h1m h
  rw [hram_M, hram_m]
  have htotM_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM).ne'
  have htotm_ne : (Nat.totient m : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
  push_cast
  field_simp [htotM_ne, htotm_ne]


theorem comb_delta_L2_bound (hGRH : GRHProp) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ (X q r c : ℕ) (Δ : ℝ),
      1000 ≤ X → 1 ≤ q → 1 ≤ r → q * r ≤ X → 0 < Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q,
        ∫ θ in (-Δ)..Δ,
          ‖P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
            ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
              (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_W, hCW_pos, hCW⟩ := selberg_imprimitive_weighted_L2 hGRH
  refine ⟨20 * C_W + 2000, by positivity, ?_⟩
  intro X q r c Δ hX hq1 hr1 hqrX hΔpos hhX hh1
  set M : ℕ := q * r
  have hM1 : 1 ≤ M := Nat.mul_pos hq1 hr1
  haveI : NeZero M := ⟨by omega⟩
  set h : ℝ := 1 / (2 * Δ)
  have hh_pos : 0 < h := by linarith
  have hΔ_eq : Δ = 1 / (2 * h) := by dsimp only [h]; field_simp [hΔpos.ne']
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; linarith
    have h2 := pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by linarith)]) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith

  let S_χ (χ : DirichletCharacter ℂ M) (θ : ℝ) : ℂ :=
    ∑ n ∈ Finset.Icc 1 X,
      ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
        (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) * e ((n : ℝ) * θ)
  let P_cop (j : ℕ) (θ : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n M),
      ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))
  let P_bad (j : ℕ) (θ : ℝ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n M),
      ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))
  let coef (j : ℕ) : ℂ :=
    ((ArithmeticFunction.moebius (M / Nat.gcd (c + r * j) M) : ℝ) /
      (Nat.totient (M / Nat.gcd (c + r * j) M) : ℝ) : ℂ)

  have hP_bad_le : ∀ j θ, ‖P_bad j θ‖ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    intro j θ
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n M),
        ‖((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          e ((n : ℝ) * ((((c + r * j : ℕ) : ℝ) / (M : ℝ)) + θ))‖ ≤
        ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n M), ArithmeticFunction.vonMangoldt n := by
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n M), ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_e, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
            exact (mul_le_mul_of_nonneg_right (tentW_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact h1.trans (euler_loss_sum_le (by omega) hM1 hqrX)

  let A (θ : ℝ) (v : (ZMod M)ˣ) : ℂ :=
    (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * S_χ χ θ
  have hcop_expand : ∀ (j : ℕ) (θ : ℝ),
      P_cop j θ - coef j * vSum X θ =
      ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v := by
    intro j θ

    have hRHS : ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v =
        (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
          (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) * S_χ χ θ := by
      dsimp only [A]
      simp_rw [← mul_assoc, mul_comm (e _) (1 / (Nat.totient M : ℂ)), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring

    have hPcop_eq : P_cop j θ =
        (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
          (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
          (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) := by

      have hswap :
          (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
            (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
            (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) =
          ∑ n ∈ Finset.Icc 1 X,
            ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) := by
        have hLHS :
            (1 / (Nat.totient M : ℂ)) * ∑ χ : DirichletCharacter ℂ M,
              (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹) *
              (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) =
            ∑ χ : DirichletCharacter ℂ M, ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 X,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hRHS' :
            ∑ n ∈ Finset.Icc 1 X,
              ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
              ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
                (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) =
            ∑ n ∈ Finset.Icc 1 X, ∑ v : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ))) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by rw [Complex.ofReal_mul]; ring
        rw [hLHS, hRHS']
        calc ∑ χ : DirichletCharacter ℂ M, ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 X,
              (1 / (Nat.totient M : ℂ)) *
                (e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * χ (v : ZMod M)⁻¹ *
                  (((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)))
            = ∑ v : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M, ∑ n ∈ Finset.Icc 1 X, _ := Finset.sum_comm
          _ = ∑ v : (ZMod M)ˣ, ∑ n ∈ Finset.Icc 1 X, ∑ χ : DirichletCharacter ℂ M, _ :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      dsimp only [P_cop]
      have hred_sum :
          ∑ n ∈ Finset.Icc 1 X,
            ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) =
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n M),
            ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * θ) *
            ((1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
              (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnc => ?_
        have hncop : ¬ Nat.Coprime n M := fun hc => hnc (Finset.mem_filter.mpr ⟨hn, hc⟩)
        have hzero : ∀ v : (ZMod M)ˣ, (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) = 0 := fun v => by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (n : ZMod M), if_neg]
          intro heq
          have hu : IsUnit (n : ZMod M) := heq ▸ v.isUnit
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        simp only [hzero, mul_zero, Finset.sum_const_zero]
      rw [hred_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hcop : Nat.Coprime n M := (Finset.mem_filter.mp hn).2
      have htot_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      let v_n : (ZMod M)ˣ := ZMod.unitOfCoprime n hcop
      have hsum_v : (1 / (Nat.totient M : ℂ)) * ∑ v : (ZMod M)ˣ,
          e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) *
            (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) =
          e (((n : ℝ) * ((c + r * j : ℕ) : ℝ)) / (M : ℝ)) := by
        have horth : ∀ v : (ZMod M)ˣ,
            (∑ χ : DirichletCharacter ℂ M, χ (v : ZMod M)⁻¹ * χ (n : ZMod M)) =
            if v = v_n then (Nat.totient M : ℂ) else 0 := fun v => by
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit (n : ZMod M)]
          have hiff : (v : ZMod M) = (n : ZMod M) ↔ v = v_n := by
            constructor
            · intro heq; apply Units.ext; rw [heq]; simp [v_n]
            · intro heq; rw [heq]; simp [v_n]
          simp only [hiff]
        simp_rw [horth]
        rw [Finset.sum_eq_single v_n]
        · rw [if_pos rfl, ← mul_assoc, mul_comm (1 / _) _, mul_assoc, one_div_mul_cancel htot_ne, mul_one]
          have hmod : ((v_n : (ZMod M)ˣ) : ZMod M).val = n % M := by simp [v_n, ZMod.val_natCast]
          rw [hmod]
          have hdiv : (n : ℝ) = ((n % M : ℕ) : ℝ) + (M : ℝ) * ((n / M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div n M).symm
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          set sh : ℤ := (((n / M) * (c + r * j) : ℕ) : ℤ)
          have harg : ((n : ℝ) * ((c + r * j : ℕ) : ℝ)) / (M : ℝ) =
              ((((n % M) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) + (sh : ℝ) := by
            dsimp only [sh]
            rw [Int.cast_natCast, hdiv, Nat.cast_mul (n % M) (c + r * j), Nat.cast_mul (n / M) (c + r * j)]
            field_simp [hMR]
          rw [harg, e_periodic]
        · intro v _ hne; rw [if_neg hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ v_n) h
      rw [hsum_v, mul_add, e_add, mul_div_assoc]; ring

    have hmain_sub :
        (1 / (Nat.totient M : ℂ)) * (∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * (1 : DirichletCharacter ℂ M) (v : ZMod M)⁻¹) =
        coef j := by
      have hv_inv_unit : ∀ v : (ZMod M)ˣ, IsUnit ((v : ZMod M)⁻¹) := fun v =>
        isUnit_iff_exists_inv.mpr ⟨(v : ZMod M), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ v.isUnit⟩
      have h1 : ∀ v : (ZMod M)ˣ, (1 : DirichletCharacter ℂ M) (v : ZMod M)⁻¹ = 1 := fun v => by
        rw [MulChar.one_apply (hv_inv_unit v)]
      simp_rw [h1, mul_one]
      have hram_eq : ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          ramanujanSum M (c + r * j) := by
        unfold ramanujanSum
        symm
        refine Finset.sum_bij (fun k hk => ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2)
          (fun _ _ => Finset.mem_univ _) (fun x hx y hy hxy => ?_) (fun v _ => ?_) (fun k hk => ?_)
        · have hval := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hxy
          simp only [ZMod.coe_unitOfCoprime] at hval
          have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
          by_cases hM_eq : M = 1
          · omega
          · have hxlt : x < M := by
              by_contra hge; have hxM : x = M := by omega
              have hcop := (Finset.mem_filter.mp hx).2; rw [hxM] at hcop
              have := (Nat.coprime_self M).mp hcop; omega
            have hylt : y < M := by
              by_contra hge; have hyM : y = M := by omega
              have hcop := (Finset.mem_filter.mp hy).2; rw [hyM] at hcop
              have := (Nat.coprime_self M).mp hcop; omega
            have h1' := congrArg ZMod.val hval
            rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at h1'
        · let k := if (v : ZMod M).val = 0 then M else (v : ZMod M).val
          have hk_cop : Nat.Coprime k M := by
            have hv_cop : Nat.Coprime (v : ZMod M).val M := (ZMod.isUnit_iff_coprime _ M).mp (by simpa using v.isUnit)
            dsimp only [k]; split_ifs with h0
            · rw [h0] at hv_cop; have hM1' := (Nat.coprime_zero_left M).mp hv_cop; rw [hM1']; exact Nat.coprime_one_left 1
            · exact hv_cop
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_cop⟩, ?_⟩
          · dsimp only [k]; split_ifs <;> omega
          · dsimp only [k]; split_ifs with h0
            · exact le_rfl
            · exact (ZMod.val_lt (v : ZMod M)).le
          · apply Units.ext; simp only [ZMod.coe_unitOfCoprime]
            dsimp only [k]; split_ifs with h0
            · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (v : ZMod M), h0, Nat.cast_zero]
            · exact ZMod.natCast_zmod_val (v : ZMod M)
        · have hmod : (((ZMod.unitOfCoprime k (Finset.mem_filter.mp hk).2 : (ZMod M)ˣ) : ZMod M).val) = k % M := by
            simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
          rw [hmod]
          have hdiv : (k : ℝ) = ((k % M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div k M).symm
          have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
          set sh : ℤ := (((k / M) * (c + r * j) : ℕ) : ℤ)
          have harg : (((k * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
              (((((k % M) * (c + r * j) : ℕ) : ℝ) / (M : ℝ))) + (sh : ℝ) := by
            dsimp only [sh]
            rw [Int.cast_natCast, Nat.cast_mul k (c + r * j), hdiv, Nat.cast_mul (k % M) (c + r * j), Nat.cast_mul (k / M) (c + r * j)]
            field_simp [hMR]
          rw [harg, e_periodic]
      rw [hram_eq, one_div_mul_eq_div, ramanujanSum_div_totient_eq hM1 (c + r * j)]
    rw [hRHS, hPcop_eq]
    have hS_split : ∀ χ : DirichletCharacter ℂ M,
        S_χ χ θ = (∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)) * e ((n : ℝ) * θ)) -
          (if χ = 1 then vSum X θ else 0) := by
      intro χ
      dsimp only [S_χ, vSum]
      split_ifs with h1
      · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
      · rw [sub_zero]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hS_split, mul_sub, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ M)]
    · rw [if_pos rfl, ← mul_assoc, hmain_sub]
    · intro χ _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

  have hcomb_pt : ∀ θ : ℝ,
      ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2 ≤
      ((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
    intro θ
    simp_rw [hcop_expand]

    let B (u : ℕ) : ℂ :=
      ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u),
        e (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ)) * A θ v
    have hgroup : ∀ j ∈ Finset.range q,
        ∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v =
        ∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u := by
      intro j _
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := fun v : (ZMod M)ˣ => (v : ZMod M).val % q)
        (t := Finset.range q) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [B]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hmod : (v : ZMod M).val % q = u := (Finset.mem_filter.mp hv).2
      have hdiv : ((v : ZMod M).val : ℝ) = (u : ℝ) + (q : ℝ) * (((v : ZMod M).val / q : ℕ) : ℝ) := by
        have := (Nat.mod_add_div (v : ZMod M).val q).symm; rw [hmod] at this; exact_mod_cast this
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      set sh : ℤ := ((((v : ZMod M).val / q) * j : ℕ) : ℤ)
      have harg : (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          (((u * j : ℕ) : ℝ) / (q : ℝ) + (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ))) + (sh : ℝ) := by
        dsimp only [M, sh]
        rw [Int.cast_natCast, Nat.cast_mul ((v : ZMod M).val) (c + r * j), Nat.cast_add, Nat.cast_mul r j,
          Nat.cast_mul q r, Nat.cast_mul u j, Nat.cast_mul ((v : ZMod M).val) c, Nat.cast_mul ((v : ZMod M).val / q) j]
        have h1 : ((v : ZMod M).val : ℝ) * ((c : ℝ) + (r : ℝ) * (j : ℝ)) / ((q : ℝ) * (r : ℝ)) =
            ((v : ZMod M).val : ℝ) * (c : ℝ) / ((q : ℝ) * (r : ℝ)) + ((v : ZMod M).val : ℝ) * (j : ℝ) / (q : ℝ) := by
          field_simp [hqR, hrR]
        rw [h1, hdiv]; field_simp [hqR, hrR]; ring
      have heq : e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) =
          e (((u * j : ℕ) : ℝ) / (q : ℝ)) * e (((((v : ZMod M).val) * c : ℕ) : ℝ) / (M : ℝ)) := by
        rw [harg, e_periodic, e_add]
      rw [heq, mul_assoc]
    have hparseval_j :
        ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2 =
        (q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 := by
      have hcongr :
          ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2 =
          ∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hgroup j hj]
      rw [hcongr]
      have hC : ((∑ j ∈ Finset.range q, ‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 : ℝ) : ℂ) =
          (((q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        have h1 : ∀ j : ℕ, ((‖∑ u ∈ Finset.range q, e (((u * j : ℕ) : ℝ) / (q : ℝ)) * B u‖ ^ 2 : ℝ) : ℂ) =
            ∑ u₁ ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
              B u₁ * starRingEnd ℂ (B u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun j => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [map_mul, ← e_neg]
          have he : e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ))) =
              e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
            rw [← e_add]; congr 1; push_cast; ring
          calc _ = (B u₁ * starRingEnd ℂ (B u₂)) * (e (((u₁ * j : ℕ) : ℝ) / (q : ℝ)) * e (-(((u₂ * j : ℕ) : ℝ) / (q : ℝ)))) := by ring
            _ = _ := by rw [he]
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ u₁ ∈ Finset.range q,
            ∑ j ∈ Finset.range q, ∑ u₂ ∈ Finset.range q,
              B u₁ * starRingEnd ℂ (B u₂) * e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
            (q : ℂ) * ((‖B u₁‖ ^ 2 : ℝ) : ℂ) := by
          intro u₁ hu₁
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single u₁]
          · simp only [sub_self, zero_mul, Int.cast_zero, zero_div, e_zero, mul_one,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro u₂ hu₂ hne
            rw [← Finset.mul_sum]
            set ζ : ℂ := e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
            have hζ_ne : ζ ≠ 1 := by
              intro h1'
              have hnorm := norm_one_sub_e ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))
              rw [show e _ = ζ from rfl, h1', sub_self, norm_zero] at hnorm
              have hsin0 : Real.sin (Real.pi * ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))) = 0 := abs_eq_zero.mp (by linarith)
              rw [Real.sin_eq_zero_iff] at hsin0
              obtain ⟨k, hk⟩ := hsin0
              have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
              have hk' : (k : ℝ) * (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
                have := mul_right_cancel₀ Real.pi_ne_zero (by linarith : (k : ℝ) * Real.pi = ((((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) / (q : ℝ)) * Real.pi)
                field_simp [hqR] at this; exact this
              have hkZ : k * (q : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by exact_mod_cast hk'
              have hu1' := Finset.mem_range.mp hu₁
              have hu2' := Finset.mem_range.mp hu₂
              have hk0 : k = 0 := by
                by_contra hkne
                have habs : 1 ≤ |k| := Int.one_le_abs hkne
                have h1'' : (q : ℤ) ≤ |k| * (q : ℤ) := by nlinarith
                have h2'' : |k * (q : ℤ)| < (q : ℤ) := by rw [hkZ]; exact abs_lt.mpr ⟨by omega, by omega⟩
                rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (q : ℤ) by omega)] at h2''; omega
              subst hk0; simp at hkZ; exact hne (by omega)
            have hpow : ∀ j : ℕ, e (((((u₁ : ℤ) - (u₂ : ℤ)) * (j : ℤ) : ℤ) : ℝ) / (q : ℝ)) = ζ ^ j := fun j => by
              induction j with
              | zero => simp [e_zero]
              | succ m ih => rw [pow_succ, ← ih]; dsimp [ζ]; rw [← e_add]; congr 1; push_cast; ring
            simp_rw [hpow]
            have hgeom : (1 - ζ) * ∑ j ∈ Finset.range q, ζ ^ j = 0 := by
              rw [mul_comm, geom_sum_mul_neg]
              have hζq : ζ ^ q = 1 := by
                rw [← hpow q]
                have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
                have harg : ((((u₁ : ℤ) - (u₂ : ℤ)) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = (((u₁ : ℤ) - (u₂ : ℤ) : ℤ) : ℝ) := by
                  push_cast; field_simp [hqR]
                rw [harg, e_int]
              rw [hζq, sub_self]
            rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne.symm), mul_zero]
          · intro h; exact absurd hu₁ h
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      exact_mod_cast hC

    have hfib_le : ∀ u ∈ Finset.range q,
        ‖B u‖ ^ 2 ≤ (r : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u), ‖A θ v‖ ^ 2 := by
      intro u _
      let F := Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u)
      have hcard_F : F.card ≤ r := by
        have hinj : F.card = (F.image (fun v : (ZMod M)ˣ => (v : ZMod M).val / q)).card := by
          symm; refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq => ?_
          have hm1 : (v₁ : ZMod M).val % q = u := (Finset.mem_filter.mp hv₁).2
          have hm2 : (v₂ : ZMod M).val % q = u := (Finset.mem_filter.mp hv₂).2
          have hval_eq : (v₁ : ZMod M).val = (v₂ : ZMod M).val := by
            rw [← Nat.mod_add_div (v₁ : ZMod M).val q, ← Nat.mod_add_div (v₂ : ZMod M).val q, hm1, hm2, heq]
          exact Units.ext ((ZMod.val_injective M) hval_eq)
        rw [hinj]
        refine (Finset.card_le_card (s := F.image (fun v : (ZMod M)ˣ => (v : ZMod M).val / q)) (t := Finset.range r) ?_).trans (by simp)
        intro t ht
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
        have hvlt : (v : ZMod M).val < q * r := ZMod.val_lt (v : ZMod M)
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hvlt)
      have htri : ‖B u‖ ≤ ∑ v ∈ F, ‖A θ v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => by rw [norm_mul, norm_e, one_mul])
      have hcs : (∑ v ∈ F, ‖A θ v‖) ^ 2 ≤ (F.card : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 := by
        simpa [one_mul, mul_one] using sq_sum_le_card_mul_sum_sq (s := F) (f := fun v => ‖A θ v‖)
      calc ‖B u‖ ^ 2 ≤ (∑ v ∈ F, ‖A θ v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (F.card : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 := hcs
        _ ≤ (r : ℝ) * ∑ v ∈ F, ‖A θ v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

    have hplanch : ∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 =
        (1 / (Nat.totient M : ℝ)) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
      have htot_ne : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      have hC : ((∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 : ℝ) : ℂ) =
          (((1 / (Nat.totient M : ℝ)) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast, Complex.ofReal_sum]
        have hv_inv_unit : ∀ v : (ZMod M)ˣ, IsUnit ((v : ZMod M)⁻¹) := fun v =>
          isUnit_iff_exists_inv.mpr ⟨(v : ZMod M), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ v.isUnit⟩
        have hnorm_unit : ∀ (χ : DirichletCharacter ℂ M) (x : ZMod M), IsUnit x → ‖χ x‖ = 1 := by
          intro χ x hx
          have hle : ‖χ x‖ ≤ 1 := DirichletCharacter.norm_le_one χ x
          have hge : 1 ≤ ‖χ x‖ := by
            have h1 : χ x * χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
              rw [← map_mul]; have hm : x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
                have := Units.mul_inv hx.unit; rwa [hx.unit_spec] at this
              rw [hm, map_one]
            have h2 := congrArg norm h1
            rw [norm_mul, norm_one] at h2
            have h3 := DirichletCharacter.norm_le_one χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M)
            nlinarith [norm_nonneg (χ x), norm_nonneg (χ ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M))]
          exact le_antisymm hle hge
        have h1 : ∀ v : (ZMod M)ˣ, ((‖A θ v‖ ^ 2 : ℝ) : ℂ) =
            (1 / ((Nat.totient M : ℂ) ^ 2)) *
              ∑ χ₁ : DirichletCharacter ℂ M, ∑ χ₂ : DirichletCharacter ℂ M,
                S_χ χ₁ θ * starRingEnd ℂ (S_χ χ₂ θ) * (χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹)) := fun v => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          dsimp only [A]
          rw [map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast]
          have hpull : ∀ f : DirichletCharacter ℂ M → ℂ,
              (1 / (Nat.totient M : ℂ)) * (∑ χ₁, f χ₁) * ((1 / (Nat.totient M : ℂ)) * ∑ χ₂, starRingEnd ℂ (f χ₂)) =
              (1 / ((Nat.totient M : ℂ) ^ 2)) * ∑ χ₁, ∑ χ₂, f χ₁ * starRingEnd ℂ (f χ₂) := fun f => by
            have hprod : (∑ χ₁, f χ₁) * (∑ χ₂, starRingEnd ℂ (f χ₂)) = ∑ χ₁, ∑ χ₂, f χ₁ * starRingEnd ℂ (f χ₂) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ₁ _ => Finset.mul_sum _ _ _
            rw [← hprod]; ring
          have h' := hpull (fun χ => χ (v : ZMod M)⁻¹ * S_χ χ θ)
          calc _ = (1 / ((Nat.totient M : ℂ) ^ 2)) *
                ∑ χ₁ : DirichletCharacter ℂ M, ∑ χ₂ : DirichletCharacter ℂ M,
                  (χ₁ (v : ZMod M)⁻¹ * S_χ χ₁ θ) * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹ * S_χ χ₂ θ) := h'
            _ = _ := by
                apply congrArg ((1 / ((Nat.totient M : ℂ) ^ 2)) * ·)
                refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => by rw [map_mul]; ring
        simp_rw [h1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∀ χ₁ : DirichletCharacter ℂ M,
            ∑ v : (ZMod M)ˣ, ∑ χ₂ : DirichletCharacter ℂ M,
              S_χ χ₁ θ * starRingEnd ℂ (S_χ χ₂ θ) * (χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹)) =
            (Nat.totient M : ℂ) * ((‖S_χ χ₁ θ‖ ^ 2 : ℝ) : ℂ) := by
          intro χ₁
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single χ₁]
          · rw [← Finset.mul_sum]
            have hunit : ∀ v : (ZMod M)ˣ, χ₁ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₁ (v : ZMod M)⁻¹) = 1 := fun v => by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_unit χ₁ _ (hv_inv_unit v)]; norm_num
            simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ZMod.card_units_eq_totient, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
          · intro χ₂ _ hne
            rw [← Finset.mul_sum]

            have hconj : ∀ v : (ZMod M)ˣ, starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹) = χ₂⁻¹ (v : ZMod M)⁻¹ := fun v => by
              have hmul : χ₂ (v : ZMod M)⁻¹ * χ₂⁻¹ (v : ZMod M)⁻¹ = 1 := by
                rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (hv_inv_unit v)]
              have hunit : χ₂ (v : ZMod M)⁻¹ * starRingEnd ℂ (χ₂ (v : ZMod M)⁻¹) = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_unit χ₂ _ (hv_inv_unit v)]; norm_num
              have hnz : χ₂ (v : ZMod M)⁻¹ ≠ 0 := fun hz => by rw [hz, zero_mul] at hunit; exact zero_ne_one hunit
              exact mul_left_cancel₀ hnz (hunit.trans hmul.symm)
            simp_rw [hconj, ← MulChar.mul_apply]
            have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun heq => hne (mul_inv_eq_one.mp heq).symm
            have hsum0 : ∑ v : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (v : ZMod M)⁻¹ = 0 := by
              have hsum_all : ∑ v : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (v : ZMod M) = 0 := by
                have hnz : ∃ u : (ZMod M)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod M) ≠ 1 := by
                  by_contra hall; push_neg at hall
                  apply hne1; ext a
                  exact (hall a).trans (MulChar.one_apply a.isUnit).symm
                obtain ⟨u, hu⟩ := hnz
                refine eq_zero_of_mul_eq_self_left hu ?_
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun v _ => u * v) (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ h => mul_left_cancel h) (fun w _ => ⟨u⁻¹ * w, Finset.mem_univ _, by simp⟩) (fun v _ => ?_)
                rw [Units.val_mul, map_mul]
              rw [← hsum_all]
              refine Finset.sum_bij (fun v _ => v⁻¹) (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => inv_injective h) (fun w _ => ⟨w⁻¹, Finset.mem_univ _, inv_inv w⟩) (fun v _ => ?_)
              have hinv_eq : (v : ZMod M)⁻¹ = ((v⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                have h1 : (v : ZMod M) * (v : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ v.isUnit
                have h2 : (v : ZMod M) * ((v⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := Units.mul_inv v
                exact v.isUnit.mul_left_cancel (h1.trans h2.symm)
              rw [hinv_eq]
            rw [hsum0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ χ₁) h
        rw [Finset.sum_congr rfl (fun χ₁ _ => h2 χ₁), ← Finset.mul_sum]
        field_simp [htot_ne]
      exact_mod_cast hC
    calc ∑ j ∈ Finset.range q, ‖∑ v : (ZMod M)ˣ, e (((((v : ZMod M).val) * (c + r * j) : ℕ) : ℝ) / (M : ℝ)) * A θ v‖ ^ 2
        = (q : ℝ) * ∑ u ∈ Finset.range q, ‖B u‖ ^ 2 := hparseval_j
      _ ≤ (q : ℝ) * ∑ u ∈ Finset.range q,
            (r : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : (ZMod M)ˣ => (v : ZMod M).val % q = u), ‖A θ v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib_le) (Nat.cast_nonneg q)
      _ = ((q * r : ℕ) : ℝ) * ∑ v : (ZMod M)ˣ, ‖A θ v‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, Nat.cast_mul]
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (g := fun v : (ZMod M)ˣ => (v : ZMod M).val % q)
            (t := Finset.range q) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1)) _
      _ = ((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ) * ∑ χ : DirichletCharacter ℂ M, ‖S_χ χ θ‖ ^ 2 := by
          rw [hplanch]; ring

  have hSχ_cont : ∀ χ : DirichletCharacter ℂ M, Continuous (fun θ : ℝ => ‖S_χ χ θ‖ ^ 2) := fun χ =>
    (continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).norm.pow 2
  have hPcop_cont : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖P_cop j θ - coef j * vSum X θ‖ ^ 2) := fun j =>
    (((continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)))).sub
      (continuous_const.mul (continuous_vSum X))).norm.pow 2)
  have hP_full_cont : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2) := fun j =>
    ((((continuous_P X).comp (continuous_const.add continuous_id)).sub (continuous_const.mul (continuous_vSum X))).norm.pow 2)
  have hsplit_P : ∀ j θ, P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) = P_cop j θ + P_bad j θ := fun j θ => by
    dsimp only [P, P_cop, P_bad]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => Nat.Coprime n M) _).symm
  have h2sq : ∀ j θ,
      ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2 ≤
      2 * ‖P_cop j θ - coef j * vSum X θ‖ ^ 2 + 2 * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    intro j θ
    rw [hsplit_P j θ, add_sub_right_comm]
    set z₁ : ℂ := P_cop j θ - coef j * vSum X θ
    set z₂ : ℂ := P_bad j θ
    have htri : ‖z₁ + z₂‖ ≤ ‖z₁‖ + 4 * (Real.log (X : ℝ)) ^ 2 :=
      (norm_add_le z₁ z₂).trans (add_le_add le_rfl (hP_bad_le j θ))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖z₁‖ - 4 * (Real.log (X : ℝ)) ^ 2)]
  have hstep_int :
      ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ, ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2 ≤
      2 * (∫ θ in (-Δ)..Δ, ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2) +
      64 * (q : ℝ) * Δ * (Real.log (X : ℝ)) ^ 4 := by
    have h1 : ∀ j ∈ Finset.range q,
        ∫ θ in (-Δ)..Δ, ‖P X (((c + r * j : ℕ) : ℝ) / (M : ℝ) + θ) - coef j * vSum X θ‖ ^ 2 ≤
        2 * (∫ θ in (-Δ)..Δ, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2) + 64 * Δ * (Real.log (X : ℝ)) ^ 4 := by
      intro j _
      have hm := intervalIntegral.integral_mono_on (by linarith : -Δ ≤ Δ)
        ((hP_full_cont j).intervalIntegrable (-Δ) Δ)
        ((((hPcop_cont j).intervalIntegrable (-Δ) Δ).const_mul 2).add (intervalIntegrable_const (μ := volume)))
        (fun θ _ => h2sq j θ)
      rw [intervalIntegral.integral_add (((hPcop_cont j).intervalIntegrable (-Δ) Δ).const_mul 2) (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith [show (Δ - -Δ) * (2 * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2) = 64 * Δ * (Real.log (X : ℝ)) ^ 4 by ring]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← intervalIntegral_sum_finset _ _ _ _ (fun j _ => (hPcop_cont j).intervalIntegrable _ _)]
    linarith [show (q : ℝ) * (64 * Δ * (Real.log (X : ℝ)) ^ 4) = 64 * (q : ℝ) * Δ * (Real.log (X : ℝ)) ^ 4 by ring]
  have hmain_int :
      ∫ θ in (-Δ)..Δ, ∑ j ∈ Finset.range q, ‖P_cop j θ - coef j * vSum X θ‖ ^ 2 ≤
      (Real.pi ^ 2 / 2) * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -Δ ≤ Δ)
      (intervalIntegrable_sum_finset _ _ _ _ fun j _ => (hPcop_cont j).intervalIntegrable _ _)
      ((intervalIntegrable_sum_finset _ _ _ _ fun χ _ => (hSχ_cont χ).intervalIntegrable _ _).const_mul (((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ)))
      (fun θ _ => hcomb_pt θ)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_sum_finset _ _ _ _ (fun χ _ => (hSχ_cont χ).intervalIntegrable _ _)] at hmono
    have hχ_bd : ∀ χ : DirichletCharacter ℂ M,
        ∫ θ in (-Δ)..Δ, ‖S_χ χ θ‖ ^ 2 ≤ (Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      intro χ
      have hG := gallagher_L2_interval (by omega : 1 ≤ X)
        (fun n => ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0))
        hh_pos hΔ_eq
      have hW := hCW X M χ h hX hqrX hh1 hhX
      have hcomb := hG.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg _))
      have hscale : (Real.pi / (2 * h)) ^ 2 * (C_W * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) =
          (Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        dsimp only [h]; field_simp [hΔpos.ne']
      rwa [hscale] at hcomb
    have hsum_χ : ∑ χ : DirichletCharacter ℂ M, ∫ θ in (-Δ)..Δ, ‖S_χ χ θ‖ ^ 2 ≤
        (Nat.totient M : ℝ) * ((Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
      refine (Finset.sum_le_sum fun χ _ => hχ_bd χ).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M]
    have htot_ne : (Nat.totient M : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
    calc _ ≤ (((q * r : ℕ) : ℝ) / (Nat.totient M : ℝ)) *
            ((Nat.totient M : ℝ) * ((Real.pi ^ 2 / 2) * C_W * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_χ (by positivity))
      _ = (Real.pi ^ 2 / 2) * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [Nat.cast_mul]; field_simp [htot_ne]
  have hpi_sq : Real.pi ^ 2 ≤ 10 := by
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    nlinarith [Real.pi_pos]
  have hbad_absorb : 64 * (q : ℝ) * Δ * (Real.log (X : ℝ)) ^ 4 ≤
      256 * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h1 : (Real.log (X : ℝ)) ^ 4 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
    rw [h1]
    have h2 : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hlog_sq_le (sq_nonneg _)
    have h3 : 64 * (q : ℝ) * Δ * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2) ≤
        64 * (q : ℝ) * Δ * (4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 256 * (q : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
        256 * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hnn : 0 ≤ 256 * (q : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
      nlinarith only [hrR, hnn]
    linarith
  have hmain_2 : 2 * ((Real.pi ^ 2 / 2) * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
      10 * C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hnn : 0 ≤ C_W * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    nlinarith only [hpi_sq, hnn]
  have htot_nn : 0 ≤ (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
  nlinarith only [hstep_int, hmain_int, hmain_2, hbad_absorb, hCW_pos, htot_nn]

end SingleN2sMain
end
end Reused8

section Reused9
open Complex Real MeasureTheory Set Filter Finset
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace SingleN2sMain


def H_err (X a q H Q : ℕ) (α : ℝ) : ℂ :=
  ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
    ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))

private lemma measurable_G_M (X a q Q : ℕ) : Measurable (G_M X a q Q) := by
  have hbase : Measurable (G_M_base X a q Q) := by
    unfold G_M_base
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : Measurable (fun x : ℝ => (Set.Ico t.2.2.1 t.2.2.2).indicator
            (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x) :=
          ((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico
        exact h1.add ih
    exact haux (fareyArcs Q)
  unfold G_M
  have hshift : Measurable (fun α : ℝ => α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)) :=
    measurable_id.sub ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add measurable_const)))
  exact hbase.comp hshift

private lemma norm_G_M_le_const (X a q Q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖G_M X a q Q α‖ ≤ B := by
  let B_arc (t : ℕ × ℕ × ℝ × ℝ) : ℝ :=
    (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2 * (X : ℝ) ^ 2
  refine ⟨((fareyArcs Q).map B_arc).sum, List.sum_nonneg fun x hx => ?_, fun α => ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    dsimp only [B_arc]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  · unfold G_M G_M_base
    set β : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        ‖(L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) β).sum‖ ≤ (L.map B_arc).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        by_cases hmem : β ∈ Set.Ico t.2.2.1 t.2.2.2
        · rw [Set.indicator_of_mem hmem]
          unfold M_arc; dsimp only [B_arc]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
          rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_vSum_le_X X _) 2) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          dsimp only [B_arc]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    exact haux (fareyArcs Q)

private lemma norm_G_le_const (X a q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖G X a q α‖ ≤ B := by
  let S : ℝ := ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n
  refine ⟨S ^ 2, sq_nonneg S, fun α => ?_⟩
  unfold G
  by_cases hq0 : q = 0
  · subst hq0; simp; exact sq_nonneg S
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hP : ∀ θ : ℝ, ‖P X θ‖ ≤ S := fun θ => by
      unfold P
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
      have h1 := tentW_le_one ((n : ℝ) / (X : ℝ))
      have h2 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      nlinarith
    calc (1 / (q : ℝ)) * ‖∑ j ∈ Finset.range q, P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
          e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))‖
        ≤ (1 / (q : ℝ)) * ∑ _j ∈ Finset.range q, S ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
          rw [norm_mul, norm_pow, norm_e, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (hP _) 2
      _ = S ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hqpos.ne']



lemma integral_Herr_mul_e {X a q H Q : ℕ} (hq : 1 ≤ q) (hH : 1 ≤ H)
    {k : ℤ} {n : ℕ} (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
      ((phiPhys H k : ℝ) : ℂ) *
        ((∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), G_M X a q Q β * e (-((k : ℝ) * β))) -
          ((goldbachR X n : ℝ) : ℂ)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  let D (β : ℝ) : ℂ := G_M X a q Q β - G X a q β
  have hD_per : Function.Periodic D 1 := fun β => by
    dsimp only [D]; rw [G_M_periodic, G_periodic X a q hq]
  have hD_meas : Measurable D := (measurable_G_M X a q Q).sub (continuous_G X a q).measurable
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := norm_G_M_le_const X a q Q
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := norm_G_le_const X a q
  have hD_bd : ∀ β : ℝ, ‖D β‖ ≤ B₁ + B₂ := fun β =>
    (norm_sub_le _ _).trans (add_le_add (hB₁ β) (hB₂ β))
  have hjoint : Integrable (Function.uncurry fun α η : ℝ =>
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
    rw [Measure.prod_restrict]
    have hm : Measurable (Function.uncurry fun α η : ℝ =>
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) :=
      (((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
        (hD_meas.comp (measurable_fst.sub measurable_snd))).mul
        (continuous_e.measurable.comp (measurable_const.mul measurable_fst).neg)
    have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin⟩
    refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H _)]
    exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
  have hFub :
      ∫ α in (0 : ℝ)..1, (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), (∫ α in (0 : ℝ)..1,
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.integral_integral_swap hjoint
  have hL : ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
      ∫ α in (0 : ℝ)..1, ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)) := by
    refine intervalIntegral.integral_congr fun α _ => ?_
    unfold H_err; rw [← intervalIntegral.integral_mul_const]
  rw [hL, hFub]
  have hinner : ∀ η : ℝ,
      (∫ α in (0 : ℝ)..1, ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) =
      (((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * (∫ β in (0 : ℝ)..1, D β * e (-((k : ℝ) * β))) := by
    intro η
    have hfac : ∀ α : ℝ, ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)) =
        (((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * (D (α - η) * e (-((k : ℝ) * (α - η)))) := fun α => by
      have he : e (-((k : ℝ) * α)) = e (-((k : ℝ) * η)) * e (-((k : ℝ) * (α - η))) := by
        rw [← e_add]; congr 1; ring
      rw [he]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    apply congrArg ((((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * ·)
    have hcomp := intervalIntegral.integral_comp_sub_right (f := fun β => D β * e (-((k : ℝ) * β))) (d := η) (a := (0 : ℝ)) (b := 1)
    rw [hcomp]
    have hper : Function.Periodic (fun β : ℝ => D β * e (-((k : ℝ) * β))) 1 := fun β => by
      dsimp only
      rw [hD_per β, mul_add, mul_one, neg_add, e_add,
        show e (-((k : ℝ))) = e (((-k : ℤ) : ℝ)) by push_cast; rfl, e_int, mul_one]
    have hshift := hper.intervalIntegral_add_eq (0 - η) 0
    have htop : (0 - η) + 1 = 1 - η := by ring
    rw [htop, zero_add] at hshift
    exact hshift
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hphi_neg : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η)) =
      ((phiPhys H k : ℝ) : ℂ) := by
    rw [phiPhys_eq_complex hH k]
    have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    rw [hneg_eq]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun η : ℝ => ((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η)))
      (a := -(1 / (2 * (H : ℝ)))) (b := 1 / (2 * (H : ℝ)))
    have hfn : ∀ η : ℝ, ((phiHat H (-η) : ℝ) : ℂ) * e (-((k : ℝ) * -η)) =
        ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) := fun η => by
      unfold phiHat; rw [abs_neg, mul_neg, neg_neg]
    simp_rw [hfn, neg_neg] at hcomp
    exact hcomp.symm
  rw [hphi_neg]
  apply congrArg (((phiPhys H k : ℝ) : ℂ) * ·)
  have hGM_int : IntervalIntegrable (fun β : ℝ => G_M X a q Q β * e (-((k : ℝ) * β))) volume 0 1 := by
    refine (intervalIntegrable_const (c := B₁)).mono_fun'
      ((measurable_G_M X a q Q).mul (continuous_e.measurable.comp (measurable_const.mul measurable_id).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun β => by dsimp only; rw [norm_mul, norm_e, mul_one]; exact hB₁ β)
  have hG_int : IntervalIntegrable (fun β : ℝ => G X a q β * e (-((k : ℝ) * β))) volume 0 1 :=
    ((continuous_G X a q).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 1
  have hsplit : ∀ β : ℝ, D β * e (-((k : ℝ) * β)) =
      G_M X a q Q β * e (-((k : ℝ) * β)) - G X a q β * e (-((k : ℝ) * β)) := fun β => by
    dsimp only [D]; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub hGM_int hG_int, integral_G_mul_e_eq_R hq hn]
  apply congrArg (· - ((goldbachR X n : ℝ) : ℂ))
  have hperGM : Function.Periodic (fun β : ℝ => G_M X a q Q β * e (-((k : ℝ) * β))) 1 := fun β => by
    dsimp only
    rw [G_M_periodic, mul_add, mul_one, neg_add, e_add,
      show e (-((k : ℝ))) = e (((-k : ℤ) : ℝ)) by push_cast; rfl, e_int, mul_one]
  have hsh := hperGM.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
  have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
  rw [zero_add, htop] at hsh
  exact hsh


lemma integral_Herr_L1_le {X a q H Q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hQ : 1 ≤ Q) (hqQX : q * Q ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  let D (β : ℝ) : ℂ := G_M X a q Q β - G X a q β
  have hD_per : Function.Periodic D 1 := fun β => by
    dsimp only [D]; rw [G_M_periodic, G_periodic X a q hq]
  have hD_meas : Measurable D := (measurable_G_M X a q Q).sub (continuous_G X a q).measurable
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := norm_G_M_le_const X a q Q
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := norm_G_le_const X a q
  have hD_bd : ∀ β : ℝ, ‖D β‖ ≤ B₁ + B₂ := fun β =>
    (norm_sub_le _ _).trans (add_le_add (hB₁ β) (hB₂ β))
  have hjoint_norm : Integrable (Function.uncurry fun α η : ℝ => phiHat H η * ‖D (α - η)‖)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
    rw [Measure.prod_restrict]
    have hm : Measurable (Function.uncurry fun α η : ℝ => phiHat H η * ‖D (α - η)‖) :=
      ((phiHat_continuous H).measurable.comp measurable_snd).mul (hD_meas.norm.comp (measurable_fst.sub measurable_snd))
    have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin⟩
    refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (phiHat_nonneg H _) (norm_nonneg _))]
    exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
  have hHerr_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖) volume 0 1 := by
    have hjoint_C : Integrable (Function.uncurry fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * D (α - η))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
      rw [Measure.prod_restrict]
      have hm : Measurable (Function.uncurry fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * D (α - η)) :=
        ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
          (hD_meas.comp (measurable_fst.sub measurable_snd))
      have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin⟩
      refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H _)]
      exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h1 := hjoint_C.integral_prod_left.norm
    refine h1.congr (Filter.Eventually.of_forall fun α => ?_)
    dsimp only [Function.uncurry, H_err, D]
    rw [intervalIntegral.integral_of_le hlo_le_hi]
  have hpt : ∀ α : ℝ, ‖H_err X a q H Q α‖ ≤
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖ := by
    intro α
    unfold H_err
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun η => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) hlo_le_hi
    refine hni.trans_eq (intervalIntegral.integral_congr fun η _ => ?_)
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
  have hinner_int : IntervalIntegrable
      (fun α : ℝ => ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hlo_le_hi]
    exact hjoint_norm.integral_prod_left
  have hFub :
      ∫ α in (0 : ℝ)..1, (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), (∫ α in (0 : ℝ)..1, phiHat H η * ‖D (α - η)‖) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.integral_integral_swap hjoint_norm
  have hD_L1 : ∫ β in (0 : ℝ)..1, ‖D β‖ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := by
    have hGM_int : IntervalIntegrable (fun β : ℝ => ‖G_M X a q Q β‖) volume 0 1 :=
      (intervalIntegrable_const (c := B₁)).mono_fun' (measurable_G_M X a q Q).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB₁ β)
    have hG_int : IntervalIntegrable (fun β : ℝ => ‖G X a q β‖) volume 0 1 :=
      (continuous_G X a q).norm.intervalIntegrable 0 1
    have hD_int : IntervalIntegrable (fun β : ℝ => ‖D β‖) volume 0 1 :=
      (intervalIntegrable_const (c := B₁ + B₂)).mono_fun' hD_meas.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hD_bd β)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hD_int (hGM_int.add hG_int)
      (fun β _ => norm_sub_le _ _)
    rw [intervalIntegral.integral_add hGM_int hG_int] at hmono
    have hperGM : Function.Periodic (fun β : ℝ => ‖G_M X a q Q β‖) 1 := fun β => by
      dsimp only; rw [G_M_periodic]
    have hGM_shift : ∫ β in (0 : ℝ)..1, ‖G_M X a q Q β‖ =
        ∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖G_M X a q Q β‖ := by
      have hsh := hperGM.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
      have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
      rw [zero_add, htop] at hsh
      exact hsh
    linarith [hmono, hGM_shift, integral_GM_norm_le (a := a) hX hq hQ hqQX, integral_G_norm_le (a := a) hX hq]
  have hinner_val : ∀ η : ℝ,
      (∫ α in (0 : ℝ)..1, phiHat H η * ‖D (α - η)‖) = phiHat H η * ∫ β in (0 : ℝ)..1, ‖D β‖ := by
    intro η
    rw [intervalIntegral.integral_const_mul]
    apply congrArg (phiHat H η * ·)
    rw [intervalIntegral.integral_comp_sub_right (f := fun β => ‖D β‖) (d := η)]
    have hper : Function.Periodic (fun β : ℝ => ‖D β‖) 1 := fun β => by dsimp only; rw [hD_per β]
    have hshift := hper.intervalIntegral_add_eq (0 - η) 0
    have htop : (0 - η) + 1 = 1 - η := by ring
    rw [htop, zero_add] at hshift
    exact hshift
  calc ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖
      ≤ ∫ α in (0 : ℝ)..1, ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖ :=
        intervalIntegral.integral_mono_on zero_le_one hHerr_int hinner_int fun α _ => hpt α
    _ = ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ∫ β in (0 : ℝ)..1, ‖D β‖ := by
        rw [hFub]; exact intervalIntegral.integral_congr fun η _ => hinner_val η
    _ = (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η) * ∫ β in (0 : ℝ)..1, ‖D β‖ :=
        intervalIntegral.integral_mul_const _ _
    _ = ∫ β in (0 : ℝ)..1, ‖D β‖ := by rw [integral_phiHat hH, one_mul]
    _ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := hD_L1

private lemma vSum_periodic (X : ℕ) (θ : ℝ) : vSum X (θ + 1) = vSum X θ := by
  unfold vSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, show (n : ℝ) * θ + (n : ℝ) = (n : ℝ) * θ + ((n : ℤ) : ℝ) by push_cast; rfl, e_periodic]

private lemma integral_vSum_sq_subinterval {X : ℕ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (ha : -(1 / 2 : ℝ) ≤ a₀) (hb : b₀ ≤ 1 / 2) :
    ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hcont : Continuous (fun θ : ℝ => ‖vSum X θ‖ ^ 2) := (continuous_vSum X).norm.pow 2
  have hmono := intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2))
  have hper : Function.Periodic (fun θ : ℝ => ‖vSum X θ‖ ^ 2) 1 := fun θ => by
    dsimp only; rw [vSum_periodic]
  have hsh : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), ‖vSum X θ‖ ^ 2 = ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 := by
    have h1 := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h2, zero_add] at h1
    exact h1
  exact (hmono.trans_eq hsh).trans (integral_vSum_sq_le X)

private lemma integral_vSum_sq_away_from_zero {X : ℕ} {a₀ b₀ m L : ℝ} (hX : 100 ≤ X)
    (hab : a₀ ≤ b₀) (hm_pos : 0 < m) (hlen : b₀ - a₀ ≤ L)
    (hlo : ∀ θ ∈ Set.Icc a₀ b₀, m / 2 ≤ |θ|) (hhi : ∀ θ ∈ Set.Icc a₀ b₀, |θ| ≤ 1 / 2) :
    ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 ≤ L * (100 / ((X : ℝ) ^ 2 * m ^ 4)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hv_pt : ∀ θ ∈ Set.Icc a₀ b₀, ‖vSum X θ‖ ^ 2 ≤ 100 / ((X : ℝ) ^ 2 * m ^ 4) := by
    intro θ hθ
    have hθ_lo := hlo θ hθ
    have hθ_half := hhi θ hθ
    have hθ_pos : 0 < |θ| := by linarith only [hm_pos, hθ_lo]
    have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
      have harg_le : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hθ_half]
      have habs_sin : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
        rcases le_or_gt 0 θ with hge | hlt
        · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith only [Real.pi_pos, abs_of_nonneg hge ▸ harg_le]))]
        · have hθneg : 0 < -θ := neg_pos.mpr hlt
          rw [abs_of_neg hlt, show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by linarith only [Real.pi_pos, abs_of_neg hlt ▸ harg_le]))]
      rw [habs_sin]
      have hconc := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |θ|) harg_le
      have h2 : (2 / Real.pi) * (Real.pi * |θ|) = 2 * |θ| := by field_simp [Real.pi_ne_zero]
      rwa [h2] at hconc
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_ge; linarith only [hθ_pos, hsin_ge]
    have hv1 := norm_vSum_le_inv_sin_sq hX hsin_ne
    have hsin_mid : m ≤ |Real.sin (Real.pi * θ)| := by linarith only [hθ_lo, hsin_ge]
    have hv2 : ‖vSum X θ‖ ≤ 10 / ((X : ℝ) * m ^ 2) :=
      hv1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hsin_mid 2) hXpos.le))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv2 2
    refine hsq.trans_eq ?_; ring
  calc ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2
      ≤ ∫ _θ in a₀..b₀, (100 / ((X : ℝ) ^ 2 * m ^ 4)) :=
        intervalIntegral.integral_mono_on hab (((continuous_vSum X).norm.pow 2).intervalIntegrable (μ := volume) a₀ b₀)
          (intervalIntegrable_const (μ := volume)) hv_pt
    _ = (b₀ - a₀) * (100 / ((X : ℝ) ^ 2 * m ^ 4)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ L * (100 / ((X : ℝ) ^ 2 * m ^ 4)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)



private lemma sum_integral_mul_le_sqrt {q : ℕ} {a₀ b₀ A B : ℝ} (hab : a₀ ≤ b₀)
    (hApos : 0 < A) (hBpos : 0 < B)
    (M E : ℕ → ℝ → ℝ)
    (hM_cont : ∀ j, Continuous (M j)) (hE_cont : ∀ j, Continuous (E j))
    (hM_nn : ∀ j θ, 0 ≤ M j θ) (hE_nn : ∀ j θ, 0 ≤ E j θ)
    (hMA : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M j θ) ^ 2 ≤ A)
    (hEB : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E j θ) ^ 2 ≤ B) :
    ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, M j θ * E j θ ≤ Real.sqrt (A * B) := by
  set t : ℝ := Real.sqrt (B / A)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
  have hpt : ∀ j θ, M j θ * E j θ ≤ (t / 2) * (M j θ) ^ 2 + (1 / (2 * t)) * (E j θ) ^ 2 := fun j θ => by
    have hsq : 0 ≤ (t * M j θ - E j θ) ^ 2 := sq_nonneg _
    have hmul : 2 * t * (M j θ * E j θ) ≤ t ^ 2 * (M j θ) ^ 2 + (E j θ) ^ 2 := by nlinarith only [hsq]
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * t by positivity)
    have hL : 2 * t * (M j θ * E j θ) / (2 * t) = M j θ * E j θ := by field_simp [ht_pos.ne']
    have hR : (t ^ 2 * (M j θ) ^ 2 + (E j θ) ^ 2) / (2 * t) =
        (t / 2) * (M j θ) ^ 2 + (1 / (2 * t)) * (E j θ) ^ 2 := by field_simp [ht_pos.ne']
    rwa [hL, hR] at hdiv
  have hterm : ∀ j ∈ Finset.range q,
      (∫ θ in a₀..b₀, M j θ * E j θ) ≤
      (t / 2) * (∫ θ in a₀..b₀, (M j θ) ^ 2) + (1 / (2 * t)) * (∫ θ in a₀..b₀, (E j θ) ^ 2) := by
    intro j _
    have hm := intervalIntegral.integral_mono_on hab
      (((hM_cont j).mul (hE_cont j)).intervalIntegrable (μ := volume) a₀ b₀)
      ((((hM_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (t / 2) |>.add
        ((((hE_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (1 / (2 * t))))
      (fun θ _ => hpt j θ)
    rw [intervalIntegral.integral_add ((((hM_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (t / 2))
      ((((hE_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (1 / (2 * t))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have hsum := (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hcomb : (t / 2) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M j θ) ^ 2) +
      (1 / (2 * t)) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E j θ) ^ 2) ≤
      (t / 2) * A + (1 / (2 * t)) * B :=
    (add_le_add (mul_le_mul_of_nonneg_left hMA (by positivity)) (mul_le_mul_of_nonneg_left hEB (by positivity)))
  have heq_rt : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt (A * B) := by
    have htsq : t ^ 2 = B / A := Real.sq_sqrt (div_pos hBpos hApos).le
    have h1 : t * A = Real.sqrt (A * B) := by
      have hsq : (t * A) ^ 2 = A * B := by rw [mul_pow, htsq]; field_simp [hApos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ t * A), hsq]
    have h2 : B / t = Real.sqrt (A * B) := by
      have hsq : (B / t) ^ 2 = A * B := by rw [div_pow, htsq]; field_simp [hApos.ne', hBpos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B / t), hsq]
    have h3 : (t / 2) * A + (1 / (2 * t)) * B = (t * A + B / t) / 2 := by field_simp [ht_pos.ne']
    rw [h3, h1, h2]; ring
  exact (hsum.trans hcomb).trans_eq heq_rt



private lemma single_arc_piece2_bound {C_G : ℝ} (hCG_pos : 0 < C_G)
    {X q H c r : ℕ} {a₀ b₀ Δ_arc : ℝ}
    (hX : 2000 ≤ X) (hq2 : 2 ≤ q) (hH : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    (hr1 : 1 ≤ r) (hcop_cr : Nat.Coprime c r) (hqr_leX : q * r ≤ X)
    (hab : a₀ ≤ b₀) (hlen_ab : b₀ - a₀ ≤ 1 / ((q : ℝ) * (H : ℝ)))
    (ha_ge : -Δ_arc ≤ a₀) (hb_le : b₀ ≤ Δ_arc) (hΔarc_le : Δ_arc ≤ 1 / 10)
    (Ef : ℕ → ℝ → ℂ) (hEf_cont : ∀ j, Continuous (fun θ => ‖Ef j θ‖))
    (hE_bound : ∀ Δ : ℝ, 0 < Δ → -Δ ≤ a₀ → b₀ ≤ Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :
    let Mf (j : ℕ) (θ : ℝ) : ℂ := ((combCoef q r c j : ℝ) : ℂ) * vSum X θ
    4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖) ≤
      600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  intro Mf
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hMf_cont : ∀ j, Continuous (fun θ => ‖Mf j θ‖) := fun j =>
    (continuous_const.mul (continuous_vSum X)).norm
  by_cases hcop_qr : Nat.Coprime q r
  · by_cases hμr : ArithmeticFunction.moebius r = 0
    · have hsum0 : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 = 0 := by
        rw [comb_coef_sq_sum_coprime hq1 hr1 hcop_qr hcop_cr, hμr]; simp
      have hM0 : ∀ j ∈ Finset.range q, ∀ θ, ‖Mf j θ‖ = 0 := by
        intro j hj θ
        have hsq0 : (combCoef q r c j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j hj
        have hc0 : combCoef q r c j = 0 := sq_eq_zero_iff.mp hsq0
        dsimp only [Mf]; rw [hc0]; simp
      have hzero : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have : ∀ θ, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := fun θ => by rw [hM0 j hj θ, zero_mul]
        simp_rw [this, intervalIntegral.integral_zero]
      rw [hzero, mul_zero]; positivity
    · have hsq_r : Squarefree r := by
        by_contra hns; exact hμr (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
      have hμr_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_apply_of_squarefree hsq_r
        rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have htot_r_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have htot_r_ge1 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hsum_q_le : ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) ≤
          12 * Real.log (X : ℝ) := by
        calc ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ => by positivity)
              have huq := (Nat.mem_divisors.mp hu).1
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos huq hq1, (Nat.le_of_dvd hq1 huq).trans (by nlinarith [h2000, hH])⟩
          _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le (by omega)
      have hr_phi_le : (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤ 12 * Real.log (X : ℝ) := by
        calc (r : ℝ) / (Nat.totient r : ℝ) ^ 2
            ≤ (r : ℝ) / (Nat.totient r : ℝ) :=
              div_le_div_of_nonneg_left hrpos.le htot_r_pos (by nlinarith only [htot_r_ge1, htot_r_pos])
          _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) :=
              squarefree_div_totient_eq_sum hsq_r
          _ ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
              have hdr := (Nat.mem_divisors.mp hd).1
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdr hr1,
                (Nat.le_of_dvd hr1 hdr).trans (by nlinarith [hqr_leX, hq1])⟩
          _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le (by omega)
      have hM_sum_eq : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ ^ 2 =
          (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ∀ θ, ‖Mf j θ‖ ^ 2 = (combCoef q r c j) ^ 2 * ‖vSum X θ‖ ^ 2 := fun θ => by
          dsimp only [Mf]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [h1, intervalIntegral.integral_const_mul]
      have hcoef_le : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 ≤
          (1 / (Nat.totient r : ℝ) ^ 2) * (12 * Real.log (X : ℝ)) := by
        rw [comb_coef_sq_sum_coprime hq1 hr1 hcop_qr hcop_cr, hμr_sq]
        exact mul_le_mul_of_nonneg_left hsum_q_le (by positivity)
      set θ_mid : ℝ := (a₀ + b₀) / 2
      by_cases hreg : |θ_mid| ≤ 1 / ((q : ℝ) * (H : ℝ))
      · set Δ₁ : ℝ := 3 / (2 * (q : ℝ) * (H : ℝ))
        have hΔ₁_pos : 0 < Δ₁ := by positivity
        have ha1 : -Δ₁ ≤ a₀ := by
          have h1 := (abs_le.mp hreg).1
          dsimp only [θ_mid, Δ₁] at h1 ⊢
          have h3 : (3 : ℝ) / (2 * (q : ℝ) * (H : ℝ)) = 1 / ((q : ℝ) * (H : ℝ)) + (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
          linarith only [h1, h3, hlen_ab]
        have hb1 : b₀ ≤ Δ₁ := by
          have h1 := (abs_le.mp hreg).2
          dsimp only [θ_mid, Δ₁] at h1 ⊢
          have h3 : (3 : ℝ) / (2 * (q : ℝ) * (H : ℝ)) = 1 / ((q : ℝ) * (H : ℝ)) + (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
          linarith only [h1, h3, hlen_ab]
        have hh1_eq : 1 / (2 * Δ₁) = (q : ℝ) * (H : ℝ) / 3 := by
          dsimp only [Δ₁]; field_simp [hqpos.ne', hHpos.ne']
        have hh1_lo : 1 ≤ 1 / (2 * Δ₁) := by
          rw [hh1_eq]
          have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
          nlinarith only [hqR, hHR]
        have hh1_hi : 1 / (2 * Δ₁) ≤ (X : ℝ) / 100 := by
          rw [hh1_eq]
          have h1 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
          linarith only [h1]
        set A₁ : ℝ := (1 / (Nat.totient r : ℝ) ^ 2) * (12 * Real.log (X : ℝ)) * (X : ℝ)
        set B₁ : ℝ := C_G * (q : ℝ) * (r : ℝ) * Δ₁ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        have hA₁_pos : 0 < A₁ := by positivity
        have hB₁_pos : 0 < B₁ := by positivity
        have hMA₁ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ ^ 2 ≤ A₁ := by
          rw [hM_sum_eq]
          have hv := integral_vSum_sq_subinterval (X := X) hab (by linarith only [ha_ge, hΔarc_le]) (by linarith only [hb_le, hΔarc_le])
          exact mul_le_mul hcoef_le hv (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity)
        have hEB₁ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤ B₁ :=
          hE_bound Δ₁ hΔ₁_pos ha1 hb1 hh1_hi hh1_lo
        have hcs := sum_integral_mul_le_sqrt hab hA₁_pos hB₁_pos (fun j θ => ‖Mf j θ‖) (fun j θ => ‖Ef j θ‖)
          hMf_cont hEf_cont (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hMA₁ hEB₁
        have hprod_le : (4 * (H : ℝ)) ^ 2 * (A₁ * B₁) ≤
            (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          have hLHS : (4 * (H : ℝ)) ^ 2 * (A₁ * B₁) =
              288 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
            dsimp only [A₁, B₁, Δ₁]; field_simp [hqpos.ne', hHpos.ne', htot_r_pos.ne']; ring
          have hRHS : (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
              360000 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCG_pos.le, Real.sq_sqrt hHpos.le]; ring
          rw [hLHS, hRHS]
          have h1 : 288 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤
              288 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
            have hnn : 0 ≤ 288 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by positivity
            nlinarith only [hr_phi_le, hnn]
          have hnn2 : 0 ≤ C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by positivity
          linarith only [h1, hnn2, show 288 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 =
            3456 * (C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4) by ring]
        calc 4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖)
            ≤ 4 * (H : ℝ) * Real.sqrt (A₁ * B₁) := mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = Real.sqrt ((4 * (H : ℝ)) ^ 2 * (A₁ * B₁)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          _ ≤ Real.sqrt ((600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
          _ = 600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
              Real.sqrt_sq (by positivity)
      · push Not at hreg
        have hmid_pos : 0 < |θ_mid| := lt_trans (by positivity) hreg
        have hmid_le : |θ_mid| ≤ Δ_arc := abs_le.mpr ⟨by dsimp [θ_mid]; linarith only [ha_ge, hb_le, hab], by dsimp [θ_mid]; linarith only [ha_ge, hb_le, hab]⟩
        set Δ₂ : ℝ := (3 / 2 : ℝ) * |θ_mid|
        have hΔ₂_pos : 0 < Δ₂ := by positivity
        have hθ_bounds : ∀ θ ∈ Set.Icc a₀ b₀, |θ_mid| / 2 ≤ |θ| ∧ |θ| ≤ Δ₂ := by
          intro θ hθ
          have hdiff : |θ - θ_mid| ≤ 1 / (2 * (q : ℝ) * (H : ℝ)) := by
            rw [abs_le]; dsimp only [θ_mid]
            have hhalf : 1 / (2 * (q : ℝ) * (H : ℝ)) = (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
            constructor <;> linarith only [hθ.1, hθ.2, hlen_ab, hhalf]
          have hdiff_lt : |θ - θ_mid| ≤ |θ_mid| / 2 := by
            have hhalf : 1 / (2 * (q : ℝ) * (H : ℝ)) = (1 / ((q : ℝ) * (H : ℝ))) / 2 := by ring
            linarith only [hdiff, hreg, hhalf]
          constructor
          · have := abs_sub_abs_le_abs_sub θ_mid θ
            rw [abs_sub_comm] at this; linarith only [this, hdiff_lt]
          · have := abs_sub_abs_le_abs_sub θ θ_mid
            dsimp only [Δ₂]; linarith only [this, hdiff_lt]
        have ha2 : -Δ₂ ≤ a₀ := (abs_le.mp (hθ_bounds a₀ ⟨le_rfl, hab⟩).2).1
        have hb2 : b₀ ≤ Δ₂ := (abs_le.mp (hθ_bounds b₀ ⟨hab, le_rfl⟩).2).2
        have hh2_eq : 1 / (2 * Δ₂) = 1 / (3 * |θ_mid|) := by dsimp only [Δ₂]; ring
        have hh2_lo : 1 ≤ 1 / (2 * Δ₂) := by
          rw [hh2_eq, le_div_iff₀ (by positivity)]
          linarith only [hmid_le, hΔarc_le]
        have hh2_hi : 1 / (2 * Δ₂) ≤ (X : ℝ) / 100 := by
          rw [hh2_eq]
          have h1 : 1 / (3 * |θ_mid|) ≤ (q : ℝ) * (H : ℝ) / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h2 := (div_lt_iff₀ (show (0 : ℝ) < (q : ℝ) * (H : ℝ) by positivity)).mp hreg
            linarith only [h2]
          have h2 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
          linarith only [h1, h2]
        have hv_int_le : ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 ≤
            (1 / ((q : ℝ) * (H : ℝ))) * (100 / ((X : ℝ) ^ 2 * |θ_mid| ^ 4)) :=
          integral_vSum_sq_away_from_zero (by omega) hab hmid_pos hlen_ab
            (fun θ hθ => (hθ_bounds θ hθ).1)
            (fun θ hθ => abs_le.mpr ⟨by linarith only [hθ.1, ha_ge, hΔarc_le], by linarith only [hθ.2, hb_le, hΔarc_le]⟩)
        set A₂ : ℝ := (1 / (Nat.totient r : ℝ) ^ 2) * (12 * Real.log (X : ℝ)) *
            ((1 / ((q : ℝ) * (H : ℝ))) * (100 / ((X : ℝ) ^ 2 * |θ_mid| ^ 4)))
        set B₂ : ℝ := C_G * (q : ℝ) * (r : ℝ) * Δ₂ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        have hA₂_pos : 0 < A₂ := by positivity
        have hB₂_pos : 0 < B₂ := by positivity
        have hMA₂ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ ^ 2 ≤ A₂ := by
          rw [hM_sum_eq]
          exact mul_le_mul hcoef_le hv_int_le (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity)
        have hEB₂ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤ B₂ :=
          hE_bound Δ₂ hΔ₂_pos ha2 hb2 hh2_hi hh2_lo
        have hcs := sum_integral_mul_le_sqrt hab hA₂_pos hB₂_pos (fun j θ => ‖Mf j θ‖) (fun j θ => ‖Ef j θ‖)
          hMf_cont hEf_cont (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hMA₂ hEB₂
        have hinv_mid : 1 / |θ_mid| ^ 3 ≤ (X : ℝ) ^ 3 := by
          have h1 : 1 / |θ_mid| ≤ (q : ℝ) * (H : ℝ) := by
            rw [div_le_iff₀ hmid_pos]
            have := (div_lt_iff₀ (show (0 : ℝ) < (q : ℝ) * (H : ℝ) by positivity)).mp hreg
            linarith only [this]
          have h2 : (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
            have : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
            nlinarith only [this, hqpos, hHpos]
          have h3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 3
          simpa [one_div, inv_pow] using h3
        have hprod_le : (4 * (H : ℝ)) ^ 2 * (A₂ * B₂) ≤
            (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          have hLHS : (4 * (H : ℝ)) ^ 2 * (A₂ * B₂) =
              28800 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
            dsimp only [A₂, B₂, Δ₂]; field_simp [hqpos.ne', hHpos.ne', hXpos.ne', htot_r_pos.ne', hmid_pos.ne']; ring
          have hRHS : (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
              360000 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCG_pos.le, Real.sq_sqrt hHpos.le]; ring
          rw [hLHS, hRHS]
          have hX2 : (1 / |θ_mid| ^ 3) / (X : ℝ) ≤ (X : ℝ) ^ 2 := by
            rw [div_le_iff₀ hXpos]; exact hinv_mid.trans_eq (by ring)
          have h1 : 28800 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 ≤
              28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
            calc 28800 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3
                ≤ 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
                  have hnn : 0 ≤ 28800 * C_G * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by positivity
                  nlinarith only [hr_phi_le, hnn]
              _ ≤ 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
                  have hnn : 0 ≤ 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (Real.log (X : ℝ)) ^ 3 := by positivity
                  nlinarith only [hX2, hnn]
          have hnn2 : 0 ≤ C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by positivity
          linarith only [h1, hnn2, show 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 =
            345600 * (C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4) by ring]
        calc 4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖)
            ≤ 4 * (H : ℝ) * Real.sqrt (A₂ * B₂) := mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = Real.sqrt ((4 * (H : ℝ)) ^ 2 * (A₂ * B₂)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          _ ≤ Real.sqrt ((600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
          _ = 600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
              Real.sqrt_sq (by positivity)
  · have hM0 : ∀ j θ, ‖Mf j θ‖ = 0 := fun j θ => by
      dsimp only [Mf]; rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcop_cr hcop_qr j]; simp
    have hzero : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∀ θ, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := fun θ => by rw [hM0 j θ, zero_mul]
      simp_rw [this, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]; positivity



private lemma single_arc_error_bound {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hCG : ∀ (X q r c : ℕ) (Δ : ℝ),
      1000 ≤ X → 1 ≤ q → 1 ≤ r → q * r ≤ X → 0 < Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q,
        ∫ θ in (-Δ)..Δ,
          ‖P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
            ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
              (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    {X a q H c r : ℕ} {L R v₁ v₂ : ℝ}
    (hX : 2000 ≤ X) (hq2 : 2 ≤ q) (hH : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    (hr1 : 1 ≤ r) (hrQ : r ≤ ⌊Real.sqrt (H : ℝ) / 4⌋₊) (hcop_cr : Nat.Coprime c r)
    (hL_lo : (c : ℝ) / (r : ℝ) - L ≤ 1 / ((r : ℝ) * (⌊Real.sqrt (H : ℝ) / 4⌋₊ : ℝ)))
    (hR_hi : R - (c : ℝ) / (r : ℝ) ≤ 1 / ((r : ℝ) * (⌊Real.sqrt (H : ℝ) / 4⌋₊ : ℝ)))
    (hv_le : v₁ ≤ v₂) (hvL : L ≤ v₁) (hvR : v₂ ≤ R)
    (hv_len : v₂ - v₁ ≤ 1 / (H : ℝ)) :
    2 * (H : ℝ) * ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤
      (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ_ge5 : 5 ≤ Q := by
    dsimp only [Q]; exact Nat.le_floor (by linarith)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQ_ge_fifth : Real.sqrt (H : ℝ) / 5 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (H : ℝ) / 4)
    linarith
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hqQ2_le : (q : ℝ) * (Q : ℝ) ^ 2 ≤ (X : ℝ) / 32000 := by
    have h1 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
    nlinarith only [hQsq_le, h1, hqpos]
  have hqr_leX : q * r ≤ X := by
    have h1 : (q : ℝ) * (r : ℝ) ≤ (q : ℝ) * (Q : ℝ) ^ 2 := by
      have hrQ' : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
      have hrQ2 : (r : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hrQ', hQ1, hQpos]
      exact mul_le_mul_of_nonneg_left hrQ2 hqpos.le
    have h2 : ((q * r : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2

  set a₀ : ℝ := (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ)
  set b₀ : ℝ := (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ)
  have hab : a₀ ≤ b₀ := div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hlen_ab : b₀ - a₀ ≤ 1 / ((q : ℝ) * (H : ℝ)) := by
    dsimp only [a₀, b₀]
    rw [show (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ) - (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ) = (v₂ - v₁) / (q : ℝ) by ring,
      div_le_iff₀ hqpos]
    have h1 : 1 / ((q : ℝ) * (H : ℝ)) * (q : ℝ) = 1 / (H : ℝ) := by field_simp [hqpos.ne', hHpos.ne']
    linarith
  set Δ_arc : ℝ := 1 / ((q : ℝ) * (r : ℝ) * (Q : ℝ))
  have hΔarc_pos : 0 < Δ_arc := by positivity
  have ha_ge : -Δ_arc ≤ a₀ := by
    dsimp only [a₀, Δ_arc]
    rw [← neg_div, div_le_div_iff₀ (by positivity) hqpos]
    have h1 : (c : ℝ) / (r : ℝ) - v₁ ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) by positivity)
    have h3 : 1 / ((r : ℝ) * (Q : ℝ)) * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) = (q : ℝ) := by field_simp [hrpos.ne', hQpos.ne']
    nlinarith only [h2, h3]
  have hb_le : b₀ ≤ Δ_arc := by
    dsimp only [b₀, Δ_arc]
    rw [div_le_div_iff₀ hqpos (by positivity)]
    have h1 : v₂ - (c : ℝ) / (r : ℝ) ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) by positivity)
    have h3 : 1 / ((r : ℝ) * (Q : ℝ)) * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) = (q : ℝ) := by field_simp [hrpos.ne', hQpos.ne']
    nlinarith only [h2, h3]
  have hΔarc_le : Δ_arc ≤ 1 / 10 := by
    dsimp only [Δ_arc]
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hQR : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
    have hqQ : (10 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by nlinarith only [hqR, hQR]
    have hqrQ : (10 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) := by nlinarith only [hqQ, hrR]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hqrQ

  let Mf (j : ℕ) (θ : ℝ) : ℂ := ((combCoef q r c j : ℝ) : ℂ) * vSum X θ
  let Ef (j : ℕ) (θ : ℝ) : ℂ := P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) - Mf j θ
  have hMf_cont : ∀ j, Continuous (fun θ => ‖Mf j θ‖) := fun j =>
    (continuous_const.mul (continuous_vSum X)).norm
  have hEf_cont : ∀ j, Continuous (fun θ => ‖Ef j θ‖) := fun j =>
    (((continuous_P X).comp (continuous_const.add continuous_id)).sub (continuous_const.mul (continuous_vSum X))).norm
  have hch : ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q c r (β - (c : ℝ) / (r : ℝ))‖ =
      (q : ℝ) * ∫ θ in a₀..b₀, ‖G X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - M_arc X a q c r ((q : ℝ) * θ)‖ := by
    have hc1 := intervalIntegral.integral_comp_add_left
      (f := fun y : ℝ => ‖G X a q y - M_arc X a q c r (y - (c : ℝ) / (r : ℝ))‖)
      (d := (c : ℝ) / (r : ℝ)) (a := v₁ - (c : ℝ) / (r : ℝ)) (b := v₂ - (c : ℝ) / (r : ℝ))
    simp only [add_sub_cancel] at hc1
    have hc2 := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖)
      (a := a₀) (b := b₀) (c := (q : ℝ)) (hqpos.ne')
    have hqa : (q : ℝ) * a₀ = v₁ - (c : ℝ) / (r : ℝ) := by dsimp only [a₀]; field_simp [hqpos.ne']
    have hqb : (q : ℝ) * b₀ = v₂ - (c : ℝ) / (r : ℝ) := by dsimp only [b₀]; field_simp [hqpos.ne']
    rw [hqa, hqb, smul_eq_mul] at hc2
    rw [← hc1, show (∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
      ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r ((c : ℝ) / (r : ℝ) + y - (c : ℝ) / (r : ℝ))‖) =
      ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
      ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖ by
      refine intervalIntegral.integral_congr fun y _ => by simp only [add_sub_cancel_left]]
    have h1 : (q : ℝ) * ((q : ℝ)⁻¹ * ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
        ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖) =
        ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
        ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖ := by field_simp [hqpos.ne']
    rw [← hc2] at h1; exact h1.symm
  have hpt_sub : ∀ θ : ℝ,
      (q : ℝ) * ‖G X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - M_arc X a q c r ((q : ℝ) * θ)‖ ≤
      (∑ j ∈ Finset.range q, ‖Ef j θ‖ ^ 2) + 2 * (∑ j ∈ Finset.range q, ‖Mf j θ‖ * ‖Ef j θ‖) := by
    intro θ
    unfold G M_arc
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_one_div_cancel hqpos.ne', one_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have harg : ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ + (j : ℝ)) / (q : ℝ) =
        (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ := by
      push_cast; field_simp [hqpos.ne', hrpos.ne']; ring
    have harg2 : (q : ℝ) * θ / (q : ℝ) = θ := by field_simp [hqpos.ne']
    rw [harg, harg2,
      show P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) ^ 2 *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) -
        ((combCoef q r c j ^ 2 : ℝ) : ℂ) * vSum X θ ^ 2 *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) =
        (Ef j θ ^ 2 + 2 * Mf j θ * Ef j θ) *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) by
      dsimp only [Ef, Mf]; push_cast; ring]
    rw [norm_mul, norm_e, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
  have hGdiff_cont : Continuous (fun θ : ℝ =>
      (q : ℝ) * ‖G X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - M_arc X a q c r ((q : ℝ) * θ)‖) :=
    continuous_const.mul ((((continuous_G X a q).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      ((continuous_M_arc X a q c r).comp (continuous_const.mul continuous_id))).norm)
  have hsplit_int :
      ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤
      (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2) +
      2 * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖) := by
    rw [hch, ← intervalIntegral.integral_const_mul]
    have hE2_int : ∀ j ∈ Finset.range q, IntervalIntegrable (fun θ => ‖Ef j θ‖ ^ 2) volume a₀ b₀ :=
      fun j _ => ((hEf_cont j).pow 2).intervalIntegrable a₀ b₀
    have hME_int : ∀ j ∈ Finset.range q, IntervalIntegrable (fun θ => ‖Mf j θ‖ * ‖Ef j θ‖) volume a₀ b₀ :=
      fun j _ => ((hMf_cont j).mul (hEf_cont j)).intervalIntegrable a₀ b₀
    have hm := intervalIntegral.integral_mono_on hab (hGdiff_cont.intervalIntegrable a₀ b₀)
      ((intervalIntegrable_sum_finset _ _ _ _ hE2_int).add ((intervalIntegrable_sum_finset _ _ _ _ hME_int).const_mul 2))
      (fun θ _ => hpt_sub θ)
    rw [intervalIntegral.integral_add (intervalIntegrable_sum_finset _ _ _ _ hE2_int)
      ((intervalIntegrable_sum_finset _ _ _ _ hME_int).const_mul 2),
      intervalIntegral.integral_const_mul (2 : ℝ),
      intervalIntegral_sum_finset _ _ _ _ hE2_int,
      intervalIntegral_sum_finset _ _ _ _ hME_int] at hm
    exact hm

  have hEf_eq : ∀ j θ, Ef j θ = P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
      ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
        (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ := fun j θ => by
    dsimp only [Ef, Mf, combCoef]; rw [Complex.ofReal_div]
  have hE_bound : ∀ Δ : ℝ, 0 < Δ → -Δ ≤ a₀ → b₀ ≤ Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro Δ hΔp hΔa hΔb hhX hh1
    have hmono_j : ∀ j ∈ Finset.range q,
        ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤ ∫ θ in (-Δ)..Δ, ‖Ef j θ‖ ^ 2 := fun j _ =>
      intervalIntegral.integral_mono_interval hΔa hab hΔb
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((hEf_cont j).pow 2).intervalIntegrable (μ := volume) (-Δ) Δ)
    have hsum_eq : ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ, ‖Ef j θ‖ ^ 2 =
        ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ,
          ‖P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
            ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
              (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => intervalIntegral.integral_congr fun θ _ => by rw [hEf_eq]
    exact ((Finset.sum_le_sum hmono_j).trans_eq hsum_eq).trans (hCG X q r c Δ (by omega) hq1 hr1 hqr_leX hΔp hhX hh1)

  have hPiece3 : 2 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2) ≤
      10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hh_eq : 1 / (2 * Δ_arc) = (q : ℝ) * (r : ℝ) * (Q : ℝ) / 2 := by
      dsimp only [Δ_arc]; field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    have hh1 : 1 ≤ 1 / (2 * Δ_arc) := by
      rw [hh_eq]
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hQR : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
      have hqQ : (10 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by nlinarith only [hqR, hQR]
      nlinarith only [hqQ, hrR]
    have hhX : 1 / (2 * Δ_arc) ≤ (X : ℝ) / 100 := by
      rw [hh_eq]
      have hrQ' : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hrQ2 : (r : ℝ) * (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hrQ', hQpos]
      have h1 : (q : ℝ) * (r : ℝ) * (Q : ℝ) ≤ (q : ℝ) * (Q : ℝ) ^ 2 := by nlinarith only [hrQ2, hqpos]
      linarith
    have hE := hE_bound Δ_arc hΔarc_pos ha_ge hb_le hhX hh1
    have hcancel : C_G * (q : ℝ) * (r : ℝ) * Δ_arc * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
        C_G * ((X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
      dsimp only [Δ_arc]; field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    rw [hcancel] at hE
    have hHQ : (H : ℝ) / (Q : ℝ) ≤ 5 * Real.sqrt (H : ℝ) := by
      rw [div_le_iff₀ hQpos]
      have h1 : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      nlinarith only [hQ_ge_fifth, h1, Real.sqrt_nonneg (H : ℝ)]
    have hnn : 0 ≤ 2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    calc 2 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2)
        ≤ 2 * (H : ℝ) * (C_G * ((X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((H : ℝ) / (Q : ℝ)) := by ring
      _ ≤ (2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * (5 * Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hHQ hnn
      _ = 10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

  have hPiece2 : 4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖) ≤
      600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
    single_arc_piece2_bound hCG_pos hX hq2 hH h2000 hr1 hcop_cr hqr_leX hab hlen_ab ha_ge hb_le hΔarc_le Ef hEf_cont hE_bound
  have hmul := mul_le_mul_of_nonneg_left hsplit_int (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
  linarith only [hmul, hPiece3, hPiece2]



theorem norm_Herr_sup_le (hGRH : GRHProp) :
    ∃ C_sup : ℝ, 0 < C_sup ∧ ∀ (X a q H : ℕ) (α : ℝ),
      2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_G, hCG_pos, hCG⟩ := comb_delta_L2_bound hGRH
  refine ⟨4 * (10 * C_G + 600 * Real.sqrt C_G), by positivity, ?_⟩
  intro X a q H α hX hq2 hH h2000 Q
  have hq1 : 1 ≤ q := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ5 : 5 ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hp := fareyArcs_props hQ1
  set E_arc : ℝ := (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  have hE_arc_nn : 0 ≤ E_arc := by positivity

  have hsub_bd : ∀ u₁ u₂ : ℝ, -(1 / ((Q : ℝ) + 1)) ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 - 1 / ((Q : ℝ) + 1) →
      u₂ - u₁ ≤ 1 / (H : ℝ) →
      2 * (H : ℝ) * ∫ β in u₁..u₂, ‖G X a q β - G_M X a q Q β‖ ≤ 2 * E_arc := by
    intro u₁ u₂ hu1 hle hu2 hlen
    obtain ⟨B₁, _, hB₁⟩ := norm_G_M_le_const X a q Q
    obtain ⟨B₂, _, hB₂⟩ := norm_G_le_const X a q
    have hmeas_diff : Measurable (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) :=
      ((continuous_G X a q).measurable.sub (measurable_G_M X a q Q)).norm
    have hint_diff : ∀ x y : ℝ, IntervalIntegrable (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) volume x y := fun x y =>
      (intervalIntegrable_const (c := B₂ + B₁)).mono_fun' hmeas_diff.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by
          dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hB₂ β) (hB₁ β)))

    have hchain_cl : (fareyArcs Q).IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) := hp.chain
    have hpart : ∫ β in u₁..u₂, ‖G X a q β - G_M X a q Q β‖ =
        ((fareyArcs Q).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
      have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (x₀ y₀ : ℝ),
          L ≠ [] → (∀ t, L.head? = some t → t.2.2.1 = x₀) → (∀ t, L.getLast? = some t → t.2.2.2 = y₀) →
          L.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) →
          ∫ β in (min (max x₀ u₁) u₂)..(min (max y₀ u₁) u₂), ‖G X a q β - G_M X a q Q β‖ =
          (L.map fun t => ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
        intro L
        induction L with
        | nil => intro _ _ hne; exact absurd rfl hne
        | cons t rest ih =>
          intro x₀ y₀ _ hhead hlast hch
          have hx₀ : t.2.2.1 = x₀ := hhead t rfl
          cases rest with
          | nil =>
            have hy₀ : t.2.2.2 = y₀ := hlast t rfl
            simp [hx₀, hy₀]
          | cons t' rest' =>
            have hrel := List.isChain_cons_cons.mp hch
            have hrec := ih t.2.2.2 y₀ (List.cons_ne_nil _ _) (fun w hw => by simp at hw; subst hw; exact hrel.1.symm)
              (fun w hw => hlast w (by rwa [List.getLast?_cons_cons])) hrel.2
            rw [List.map_cons, List.sum_cons, ← hrec, ← hx₀]
            exact (intervalIntegral.integral_add_adjacent_intervals (hint_diff _ _) (hint_diff _ _)).symm
      have hres := haux (fareyArcs Q) (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1))
        hp.nonempty hp.head_left hp.last_right hp.chain
      rwa [max_eq_right hu1, min_eq_left hle, max_eq_left (hle.trans hu2), min_eq_right hu2] at hres

    have hfilt_eq :
        ((fareyArcs Q).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum =
        (((fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
          (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
          (L.map fun t => ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum =
          ((L.filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))).map fun t =>
            ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hord
          have hts := ih (fun w hw => hord w (List.mem_cons_of_mem _ hw))
          have ht_le := hord t List.mem_cons_self
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂
          · rw [decide_eq_true hact, if_pos rfl, List.map_cons, List.sum_cons, hts]
          · rw [decide_eq_false hact, if_neg Bool.false_ne_true, hts]
            have heq_end : min (max t.2.2.1 u₁) u₂ = min (max t.2.2.2 u₁) u₂ := by
              by_cases h1 : u₁ < t.2.2.2
              · have h2 : u₂ ≤ t.2.2.1 := by by_contra hlt; exact hact ⟨h1, not_le.mp hlt⟩
                rw [max_eq_left (hle.trans h2), min_eq_right h2, max_eq_left (hle.trans (h2.trans ht_le)), min_eq_right (h2.trans ht_le)]
              · push_neg at h1
                rw [max_eq_right (ht_le.trans h1), max_eq_right h1]
            rw [heq_end, intervalIntegral.integral_same, zero_add]
      exact haux (fareyArcs Q) fun t ht => by
        have hv := hp.valid t ht
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
          positivity
        linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]

    have hpw_disj : (fareyArcs Q).Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := by
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
          L.IsChain (fun a b => a.2.2.2 = b.2.2.1) → L.Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := by
        intro L
        induction L with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons x xs ih =>
          intro hord hc
          cases xs with
          | nil => simp
          | cons y rest =>
            have hrel := List.isChain_cons_cons.mp hc
            have hpw := ih (fun w hw => hord w (List.mem_cons_of_mem _ hw)) hrel.2
            rw [List.pairwise_cons]
            refine ⟨fun z hz => ?_, hpw⟩
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hrel.1.le
            · exact (hrel.1.le.trans (hord y (List.mem_cons_of_mem _ List.mem_cons_self))).trans
                ((List.pairwise_cons.mp hpw).1 z hzr)
      exact haux (fareyArcs Q) (fun t ht => by
        have hv := hp.valid t ht
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
          positivity
        linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]) hp.chain
    set active := (fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))
    have hact_pw : active.Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := hpw_disj.sublist (List.filter_sublist)
    have hact_len : active.length ≤ 2 := by
      cases hL : active with
      | nil => simp
      | cons a l1 =>
        cases l1 with
        | nil => simp
        | cons b l2 =>
          cases l2 with
          | nil => simp
          | cons c l3 =>
            exfalso
            rw [hL] at hact_pw
            have ha_mem : a ∈ active := by rw [hL]; simp
            have hb_mem : b ∈ active := by rw [hL]; simp
            have hc_mem : c ∈ active := by rw [hL]; simp
            have ha_act : u₁ < a.2.2.2 ∧ a.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp ha_mem).2
            have hc_act : u₁ < c.2.2.2 ∧ c.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp hc_mem).2
            have hab_le : a.2.2.2 ≤ b.2.2.1 := (List.pairwise_cons.mp hact_pw).1 b (by simp)
            have hbc_le : b.2.2.2 ≤ c.2.2.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hact_pw).2).1 c (by simp)
            have hbv := hp.valid b (List.mem_filter.mp hb_mem).1
            have hb_width : 1 / ((b.2.1 : ℝ) * (Q : ℝ)) ≤ b.2.2.2 - b.2.2.1 := by
              have h1 := hbv.2.2.2.2.1; have h2 := hbv.2.2.2.2.2.2.1
              have h3 : 1 / (2 * (b.2.1 : ℝ) * (Q : ℝ)) + 1 / (2 * (b.2.1 : ℝ) * (Q : ℝ)) = 1 / ((b.2.1 : ℝ) * (Q : ℝ)) := by ring
              linarith
            have hinv_ge : 16 / (H : ℝ) ≤ 1 / ((b.2.1 : ℝ) * (Q : ℝ)) := by
              have hbr : (b.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hbv.2.1
              have hbr_pos : (0 : ℝ) < (b.2.1 : ℝ) := by exact_mod_cast hbv.1
              rw [div_le_div_iff₀ hHpos (by positivity)]
              nlinarith only [hbr, hQsq_le, hQpos]
            linarith only [ha_act.1, hc_act.2, hab_le, hbc_le, hb_width, hinv_ge, hlen,
              show 16 / (H : ℝ) = 16 * (1 / (H : ℝ)) by ring, show (0 : ℝ) < 1 / (H : ℝ) by positivity]

    have hterm_le : ∀ t ∈ active,
        2 * (H : ℝ) * (∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖) ≤ E_arc := by
      intro t ht
      have htf := List.mem_filter.mp ht
      have htv := hp.valid t htf.1
      have hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂ := of_decide_eq_true htf.2
      set v₁ : ℝ := min (max t.2.2.1 u₁) u₂
      set v₂ : ℝ := min (max t.2.2.2 u₁) u₂
      have hv1_eq : v₁ = max t.2.2.1 u₁ := min_eq_left (max_le hact.2.le hle)
      have hv2_eq : v₂ = min t.2.2.2 u₂ := by dsimp only [v₂]; rw [max_eq_left hact.1.le]
      have hv_le : v₁ ≤ v₂ := by rw [hv1_eq, hv2_eq]; exact le_min (max_le (by
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
          positivity
        linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]) hact.1.le) (max_le hact.2.le hle)
      have hvL : t.2.2.1 ≤ v₁ := by rw [hv1_eq]; exact le_max_left _ _
      have hvR : v₂ ≤ t.2.2.2 := by rw [hv2_eq]; exact min_le_left _ _
      have hv_len : v₂ - v₁ ≤ 1 / (H : ℝ) := by
        have h1 : u₁ ≤ v₁ := by rw [hv1_eq]; exact le_max_right _ _
        have h2 : v₂ ≤ u₂ := by rw [hv2_eq]; exact min_le_right _ _
        linarith
      have hGM_eq_ae : ∫ β in v₁..v₂, ‖G X a q β - G_M X a q Q β‖ =
          ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q t.1 t.2.1 (β - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ β ∂volume, β ≠ t.2.2.2 := by rw [ae_iff]; simp
        filter_upwards [hne] with β hne' hβ
        rw [Set.uIoc_of_le hv_le] at hβ
        have hmem : β ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hvL.trans hβ.1.le, lt_of_le_of_ne (hβ.2.trans hvR) hne'⟩
        have hbig : β ∈ Set.Ico (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1)) :=
          ⟨htv.2.2.2.2.2.2.2.2.1.trans hmem.1, lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2⟩
        rw [G_M_eq_base_of_mem hbig.1 hbig.2, G_M_base_eq_on_arc hQ1 htf.1 hmem]
      rw [hGM_eq_ae]
      exact single_arc_error_bound hCG_pos hCG hX hq2 hH h2000 htv.1 htv.2.1 htv.2.2.2.1
        htv.2.2.2.2.2.1 htv.2.2.2.2.2.2.2.1 hv_le hvL hvR hv_len
    rw [hpart, hfilt_eq]
    have hmul_sum : 2 * (H : ℝ) * (active.map fun t =>
        ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum =
        (active.map fun t =>
          2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
      clear hact_len hterm_le
      induction active with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hmul_sum]
    have hsum_le : (active.map fun t =>
        2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum ≤
        (active.length : ℝ) * E_arc := by
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L,
          2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖ ≤ E_arc) →
          (L.map fun t =>
            2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum ≤
          (L.length : ℝ) * E_arc := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hle'
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hle' t List.mem_cons_self
          have h2 := ih fun w hw => hle' w (List.mem_cons_of_mem _ hw)
          linarith
      exact haux active hterm_le
    have hlenR : (active.length : ℝ) ≤ 2 := by exact_mod_cast hact_len
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlenR hE_arc_nn)

  set α₀ : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
  have hα₀_lo : -(1 / ((Q : ℝ) + 1)) ≤ α₀ := by
    dsimp only [α₀]; linarith [Int.floor_le (α + 1 / ((Q : ℝ) + 1))]
  have hα₀_hi : α₀ < 1 - 1 / ((Q : ℝ) + 1) := by
    dsimp only [α₀]; linarith [Int.lt_floor_add_one (α + 1 / ((Q : ℝ) + 1))]
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  obtain ⟨B₁, _, hB₁⟩ := norm_G_M_le_const X a q Q
  obtain ⟨B₂, _, hB₂⟩ := norm_G_le_const X a q
  have hD_per : Function.Periodic (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) 1 := fun β => by
    dsimp only; rw [G_periodic X a q hq1, G_M_periodic]
  have hint_diff : ∀ x y : ℝ, IntervalIntegrable (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) volume x y := fun x y =>
    (intervalIntegrable_const (c := B₂ + B₁)).mono_fun'
      (((continuous_G X a q).measurable.sub (measurable_G_M X a q Q)).norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun β => by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hB₂ β) (hB₁ β)))
  have hHerr_le_int : ‖H_err X a q H Q α‖ ≤
      2 * (H : ℝ) * ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), ‖G X a q β - G_M X a q Q β‖ := by
    unfold H_err
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun η => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) hlo_le_hi
    have hpt : ∀ η : ℝ, ‖((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))‖ ≤
        2 * (H : ℝ) * ‖G X a q (α₀ - η) - G_M X a q Q (α₀ - η)‖ := fun η => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η), norm_sub_rev]
      have hsh : α - η = (α₀ - η) + ((⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℤ) : ℝ) * 1 := by dsimp only [α₀]; ring
      have hper_eq := (hD_per.int_mul ⌊α + 1 / ((Q : ℝ) + 1)⌋) (α₀ - η)
      rw [hsh, hper_eq]
      exact mul_le_mul_of_nonneg_right (phiHat_le H η) (norm_nonneg _)
    have hintL : IntervalIntegrable (fun η : ℝ => ‖((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))‖)
        volume (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (intervalIntegrable_const (c := 2 * (H : ℝ) * (B₁ + B₂))).mono_fun'
        (((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).mul
          (((measurable_G_M X a q Q).sub (continuous_G X a q).measurable).comp (measurable_const.sub measurable_id))).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
          exact mul_le_mul (phiHat_le H η) ((norm_sub_le _ _).trans (add_le_add (hB₁ _) (hB₂ _))) (norm_nonneg _) (by positivity))
    have hintR : IntervalIntegrable (fun η : ℝ => ‖G X a q (α₀ - η) - G_M X a q Q (α₀ - η)‖)
        volume (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (intervalIntegrable_const (c := B₂ + B₁)).mono_fun'
        ((((continuous_G X a q).measurable.sub (measurable_G_M X a q Q)).comp (measurable_const.sub measurable_id)).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hB₂ _) (hB₁ _)))
    have hmono := intervalIntegral.integral_mono_on hlo_le_hi hintL (hintR.const_mul (2 * (H : ℝ))) (fun η _ => hpt η)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hch := intervalIntegral.integral_comp_sub_left
      (f := fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) (d := α₀)
      (a := -1 / (2 * (H : ℝ))) (b := 1 / (2 * (H : ℝ)))
    have h1 : α₀ - -1 / (2 * (H : ℝ)) = α₀ + 1 / (2 * (H : ℝ)) := by ring
    rw [h1] at hch
    rw [hch] at hmono
    exact hni.trans hmono

  set L₀ : ℝ := -(1 / ((Q : ℝ) + 1))
  set R₀ : ℝ := 1 - 1 / ((Q : ℝ) + 1)
  have h12H_pos : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
  have h1H_lt1 : 1 / (H : ℝ) < 1 := by
    rw [div_lt_one hHpos]
    have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have h12H_lt1 : 1 / (2 * (H : ℝ)) < 1 := by
    have h2 : 1 / (2 * (H : ℝ)) = (1 / (H : ℝ)) / 2 := by ring
    linarith
  have hlen_full : (α₀ + 1 / (2 * (H : ℝ))) - (α₀ - 1 / (2 * (H : ℝ))) = 1 / (H : ℝ) := by ring
  refine hHerr_le_int.trans ?_
  by_cases hleft : α₀ - 1 / (2 * (H : ℝ)) < L₀
  ·
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hint_diff (α₀ - 1 / (2 * (H : ℝ))) L₀) (hint_diff L₀ (α₀ + 1 / (2 * (H : ℝ))))).symm
    rw [hsp, mul_add]
    have hsh1 : ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..L₀, ‖G X a q β - G_M X a q Q β‖ =
        ∫ β in (α₀ - 1 / (2 * (H : ℝ)) + 1)..R₀, ‖G X a q β - G_M X a q Q β‖ := by
      have hc := intervalIntegral.integral_comp_add_right
        (f := fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) (d := (1 : ℝ))
        (a := α₀ - 1 / (2 * (H : ℝ))) (b := L₀)
      have hfn : ∀ β : ℝ, ‖G X a q (β + 1) - G_M X a q Q (β + 1)‖ = ‖G X a q β - G_M X a q Q β‖ := hD_per
      simp_rw [hfn] at hc
      have hLR : L₀ + 1 = R₀ := by dsimp only [L₀, R₀]; ring
      rwa [hLR] at hc
    rw [hsh1]
    have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ)) + 1) R₀
      (by dsimp only [L₀, R₀] at *; linarith) (by dsimp only [L₀, R₀] at *; linarith) le_rfl
      (by dsimp only [L₀, R₀] at *; linarith)
    have hb2 := hsub_bd L₀ (α₀ + 1 / (2 * (H : ℝ)))
      le_rfl (by linarith) (by dsimp only [L₀, R₀] at *; linarith) (by linarith)
    linarith [hb1, hb2, show 4 * (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 = 4 * E_arc by dsimp only [E_arc]; ring]
  · push_neg at hleft
    by_cases hright : R₀ < α₀ + 1 / (2 * (H : ℝ))
    ·
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hint_diff (α₀ - 1 / (2 * (H : ℝ))) R₀) (hint_diff R₀ (α₀ + 1 / (2 * (H : ℝ))))).symm
      rw [hsp, mul_add]
      have hsh2 : ∫ β in R₀..(α₀ + 1 / (2 * (H : ℝ))), ‖G X a q β - G_M X a q Q β‖ =
          ∫ β in L₀..(α₀ + 1 / (2 * (H : ℝ)) - 1), ‖G X a q β - G_M X a q Q β‖ := by
        have hc := intervalIntegral.integral_comp_add_right
          (f := fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) (d := (1 : ℝ))
          (a := L₀) (b := α₀ + 1 / (2 * (H : ℝ)) - 1)
        have hfn : ∀ β : ℝ, ‖G X a q (β + 1) - G_M X a q Q (β + 1)‖ = ‖G X a q β - G_M X a q Q β‖ := hD_per
        simp_rw [hfn] at hc
        have hLR : L₀ + 1 = R₀ := by dsimp only [L₀, R₀]; ring
        rw [hLR, sub_add_cancel] at hc
        exact hc.symm
      rw [hsh2]
      have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ))) R₀ hleft (by linarith) le_rfl (by linarith)
      have hb2 := hsub_bd L₀ (α₀ + 1 / (2 * (H : ℝ)) - 1) le_rfl (by dsimp only [L₀, R₀] at *; linarith)
        (by dsimp only [L₀, R₀] at *; linarith) (by dsimp only [L₀, R₀] at *; linarith)
      linarith [hb1, hb2, show 4 * (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 = 4 * E_arc by dsimp only [E_arc]; ring]
    · push_neg at hright
      have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ))) (α₀ + 1 / (2 * (H : ℝ))) hleft (by linarith) hright hlen_full.le
      linarith [hb1, hE_arc_nn, show 4 * (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 = 4 * E_arc by dsimp only [E_arc]; ring]

end SingleN2sMain
end
end Reused9

section Reused10
open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

private lemma singleN2s_parseval (D : Finset ℤ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 = (D.card : ℝ) := by
  have hceq :
      (((∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ)) = (D.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ α : ℝ, ((‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← e_neg, ← e_add]; congr 1; push_cast; ring
    simp_rw [hpt]
    have hint2 : ∀ k₁ k₂ : ℤ, IntervalIntegrable (fun α : ℝ => e (((k₁ - k₂ : ℤ) : ℝ) * α)) volume 0 1 :=
      fun k₁ k₂ => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [SingleN2sMain.intervalIntegral_sum_finset _ _ 0 1 fun k₁ _ => SingleN2sMain.intervalIntegrable_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
    calc ∑ k₁ ∈ D, ∫ α in (0 : ℝ)..1, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α)
        = ∑ k₁ ∈ D, ∑ k₂ ∈ D, (if k₁ - k₂ = 0 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [SingleN2sMain.intervalIntegral_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
          exact Finset.sum_congr rfl fun k₂ _ => integral_e_int (k₁ - k₂)
      _ = ∑ _k₁ ∈ D, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hne; rw [if_neg (sub_ne_zero.mpr hne.symm)]
          · intro hnot; exact absurd hk₁ hnot
      _ = (D.card : ℂ) := by simp
  have hre := congrArg Complex.re hceq
  simpa using hre

private lemma singleN2s_jensen_rpow {s : ℝ} (hs : 1 ≤ s) (D : Finset ℤ) (hDpos : 1 ≤ D.card) :
    (D.card : ℝ) ^ s ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
  have hparseval : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2 = (D.card : ℝ) := singleN2s_parseval D
  rcases eq_or_lt_of_le hs with rfl | hs1
  · simp only [Real.rpow_one, mul_one]
    have h2 : ∀ α : ℝ, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 : ℝ) = ‖E α‖ ^ 2 := fun α => Real.rpow_two ‖E α‖
    simp_rw [h2]; exact hparseval.ge
  · have hs_pos : 0 < s := by linarith
    have hw1 : 0 ≤ 1 / s := by positivity
    have hw2 : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := (div_le_one hs_pos).mpr hs
      linarith
    have hwsum : 1 / s + (1 - 1 / s) = 1 := by ring
    have hpt : ∀ α : ℝ, ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1) ≤
        (1 / s) * ‖E α‖ ^ (2 * s) + (1 - 1 / s) * (D.card : ℝ) ^ s := by
      intro α
      have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg (norm_nonneg (E α)) (2 * s)) (Real.rpow_nonneg hD_posR.le s) hwsum
      have hL1 : (‖E α‖ ^ (2 * s)) ^ (1 / s) = ‖E α‖ ^ 2 := by
        rw [← Real.rpow_mul (norm_nonneg _), show 2 * s * (1 / s) = (2 : ℝ) by field_simp [hs_pos.ne'], Real.rpow_two]
      have hL2 : ((D.card : ℝ) ^ s) ^ (1 - 1 / s) = (D.card : ℝ) ^ (s - 1) := by
        rw [← Real.rpow_mul hD_posR.le]; congr 1; field_simp [hs_pos.ne']
      rwa [hL1, hL2] at hy
    have hint1 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1)) volume 0 1 :=
      ((hE_cont.norm.pow 2).mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ (2 * s)) volume 0 1 :=
      (hE_cont.norm.rpow_const (fun _ => Or.inr (by linarith))).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint1
      ((hint2.const_mul (1 / s)).add intervalIntegrable_const) (fun α _ => hpt α)
    rw [intervalIntegral.integral_mul_const, hparseval,
      intervalIntegral.integral_add (hint2.const_mul (1 / s)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
    have hpow_add : (D.card : ℝ) * (D.card : ℝ) ^ (s - 1) = (D.card : ℝ) ^ s := by
      conv_lhs => arg 1; rw [← Real.rpow_one (D.card : ℝ)]
      rw [← Real.rpow_add hD_posR]; congr 1; ring
    rw [hpow_add] at hm
    have h1 : (1 / s) * (D.card : ℝ) ^ s ≤ (1 / s) * ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul, one_mul] at h2
    exact h2

private lemma singleN2s_holder_rpow {s : ℝ} (hs : 1 ≤ s) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hg_cont : Continuous g)
    (hf_nn : ∀ α, 0 ≤ f α) (hg_nn : ∀ α, 0 ≤ g α)
    (hf_bd : ∃ M : ℝ, ∀ α, f α ≤ M)
    (hI_f : ∫ α in (0 : ℝ)..1, (f α) ^ (2 * s / (2 * s - 1)) ≤ A)
    (hI_g : ∫ α in (0 : ℝ)..1, (g α) ^ (2 * s) ≤ B) :
    ∫ α in (0 : ℝ)..1, f α * g α ≤ A ^ ((2 * s - 1) / (2 * s)) * B ^ (1 / (2 * s)) := by
  set p : ℝ := 2 * s / (2 * s - 1)
  set q : ℝ := 2 * s
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp_pos : 0 < p := div_pos h2s_pos h2sm1_pos
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 / q := by positivity
  have hwsum : 1 / p + 1 / q = 1 := by dsimp only [p, q]; field_simp [h2s_pos.ne', h2sm1_pos.ne']; ring
  have hpt : ∀ α : ℝ, f α * g α / (A ^ (1 / p) * B ^ (1 / q)) ≤
      (1 / p) * ((f α) ^ p / A) + (1 / q) * ((g α) ^ q / B) := by
    intro α
    have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (div_nonneg (Real.rpow_nonneg (hf_nn α) p) hA.le)
      (div_nonneg (Real.rpow_nonneg (hg_nn α) q) hB.le) hwsum
    have hL1 : ((f α) ^ p / A) ^ (1 / p) = f α / A ^ (1 / p) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hf_nn α) p) hA.le,
        ← Real.rpow_mul (hf_nn α), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hL2 : ((g α) ^ q / B) ^ (1 / q) = g α / B ^ (1 / q) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hg_nn α) q) hB.le,
        ← Real.rpow_mul (hg_nn α), mul_one_div_cancel h2s_pos.ne', Real.rpow_one]
    rw [hL1, hL2, div_mul_div_comm] at hy
    exact hy
  obtain ⟨M, hM⟩ := hf_bd
  have hMnn : 0 ≤ M := (hf_nn 0).trans (hM 0)
  have hfg_int : IntervalIntegrable (fun α : ℝ => f α * g α) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hgb : ∃ Mg : ℝ, ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ Mg := by
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      exact ⟨Mg, fun α hα => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg α hα)⟩
    obtain ⟨Mg, hMg⟩ := hgb
    have hMgnn : 0 ≤ Mg := (hg_nn 0).trans (hMg 0 ⟨le_rfl, zero_le_one⟩)
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin⟩
    refine (integrable_const (M * Mg)).mono' (hf_meas.mul hg_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn α) (hg_nn α))]
    exact mul_le_mul (hM α) (hMg α ⟨hα.1.le, hα.2⟩) (hg_nn α) hMnn
  have hfp_int : IntervalIntegrable (fun α : ℝ => (f α) ^ p) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin⟩
    have hm_fp : AEStronglyMeasurable (fun α : ℝ => (f α) ^ p) (volume.restrict (Set.Ioc 0 1)) :=
      (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hf_meas
    refine (integrable_const (M ^ p)).mono' hm_fp (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn α) p)]
    exact Real.rpow_le_rpow (hf_nn α) (hM α) hp_pos.le
  have hgq_int : IntervalIntegrable (fun α : ℝ => (g α) ^ q) volume 0 1 :=
    (hg_cont.rpow_const (fun _ => Or.inr h2s_pos.le)).intervalIntegrable 0 1
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hfg_int.div_const _)
    (((hfp_int.div_const A).const_mul (1 / p)).add ((hgq_int.div_const B).const_mul (1 / q)))
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hfp_int.div_const A).const_mul (1 / p)) ((hgq_int.div_const B).const_mul (1 / q)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hm
  have hRHS1 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) + (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 := by
    have h1 : (∫ α in (0 : ℝ)..1, (f α) ^ p) / A ≤ 1 := (div_le_one hA).mpr hI_f
    have h2 : (∫ α in (0 : ℝ)..1, (g α) ^ q) / B ≤ 1 := (div_le_one hB).mpr hI_g
    have h3 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) ≤ 1 / p := by
      have := mul_le_mul_of_nonneg_left h1 hw1; rwa [mul_one] at this
    have h4 : (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 / q := by
      have := mul_le_mul_of_nonneg_left h2 hw2; rwa [mul_one] at this
    linarith
  have hcomb := hm.trans hRHS1
  have hden_pos : 0 < A ^ (1 / p) * B ^ (1 / q) := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hres := (div_le_one hden_pos).mp hcomb
  have h1p : 1 / p = (2 * s - 1) / (2 * s) := by dsimp only [p]; field_simp [h2s_pos.ne', h2sm1_pos.ne']
  rwa [h1p] at hres

private lemma aestronglyMeasurable_Herr (X a q H Q : ℕ) (hH : 1 ≤ H) :
    AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_meas : Measurable (fun β : ℝ => G_M X a q Q β - G X a q β) := by
    have hGM : Measurable (G_M X a q Q) := by
      have hbase : Measurable (G_M_base X a q Q) := by
        unfold G_M_base
        have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
            Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
              (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
          intro L
          induction L with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico).add ih
        exact haux (fareyArcs Q)
      unfold G_M
      exact hbase.comp (measurable_id.sub
        ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
          (Int.measurable_floor.comp (measurable_id.add measurable_const))))
    exact hGM.sub (continuous_G X a q).measurable
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  have hm2 : Measurable (Function.uncurry fun α η : ℝ =>
      ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) :=
    ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
      (hD_meas.comp (measurable_fst.sub measurable_snd))
  have hsm := hm2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))
  have heq : (fun α : ℝ => H_err X a q H Q α) =
      (fun α : ℝ => ∫ η in Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
        Function.uncurry (fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) (α, η)) := by
    ext α; unfold H_err; dsimp only [Function.uncurry]; exact intervalIntegral.integral_of_le hlo_le_hi
  rw [heq]
  exact hsm.aestronglyMeasurable

private lemma singleN2s_large_H_bound {C_sup C_pp s : ℝ} (hCsup_pos : 0 < C_sup) (hCpp_pos : 0 < C_pp) (hs : 1 ≤ s)
    (hCsup : ∀ (X a q H : ℕ) (α : ℝ), 2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hCpp : ∀ X : ℕ, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n ≤ C_pp * Real.sqrt (X : ℝ))
    {X a q H : ℕ} (hX0 : max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100) ≤ X)
    (hXa : X ≤ 2 * a) (haX : a ≤ X) (ha_even : Even a)
    (hq2 : 2 ≤ q) (hq_even : Even q) (hH400 : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    {D : Finset ℤ} (hD1 : 1 ≤ D.card)
    (hD_box : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ))
    (hD_no : ∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) :
    (D.card : ℝ) ^ (2 * s) ≤
      ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
        ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq1 : 1 ≤ q := by omega
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
  have hJ : (D.card : ℝ) ^ s ≤ I_E := singleN2s_jensen_rpow hs D hD1
  have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s) hJ
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hsqrtH_ge20 : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ1 : 1 ≤ Q := (show 1 ≤ 5 by omega).trans (Nat.le_floor (by linarith))
  have hqQ_leX : q * Q ≤ X := by
    have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
    have h1 : (Q : ℝ) ≤ (H : ℝ) := by
      have : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have h1' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hHpos.le] at this
      linarith
    have hQ_leH : Q ≤ H := by exact_mod_cast h1
    have hqQH : q * Q ≤ q * H := Nat.mul_le_mul_left q hQ_leH
    nlinarith [h2000, hqQH]
  have hpp_small : 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (1 / 80000 : ℝ) * (X : ℝ) := by
    have hX_ge : (640000 * C_pp + 10) ^ 4 ≤ (X : ℝ) := by
      have h1 : ⌈(640000 * C_pp + 10) ^ 4⌉₊ ≤ X :=
        (by omega : ⌈(640000 * C_pp + 10) ^ 4⌉₊ ≤ max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100)).trans hX0
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hrt2 : (640000 * C_pp + 10) ^ 2 ≤ Real.sqrt (X : ℝ) := by
      have h := Real.sqrt_le_sqrt hX_ge
      rwa [show (640000 * C_pp + 10) ^ 4 = ((640000 * C_pp + 10) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)] at h
    have hrt4 : 640000 * C_pp + 10 ≤ Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h := Real.sqrt_le_sqrt hrt2
      rwa [Real.sqrt_sq (by positivity)] at h
    have hlog_rt4 : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hXpos))).trans (by linarith)
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hXpos.le] at h1
      linarith
    have hsq4 : Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)) = Real.sqrt (X : ℝ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    calc 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
        ≤ 2 * C_pp * Real.sqrt (X : ℝ) * (4 * Real.sqrt (Real.sqrt (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_rt4 (by positivity)
      _ = (1 / 80000 : ℝ) * (640000 * C_pp) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by ring
      _ ≤ (1 / 80000 : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by
          have hnn : 0 ≤ (1 / 80000 : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by positivity
          nlinarith only [hrt4, hnn]
      _ = (1 / 80000 : ℝ) * (Real.sqrt (X : ℝ) * (Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)))) := by ring
      _ = (1 / 80000 : ℝ) * (X : ℝ) := by rw [hsq4, hsq2]
  have hk_lower : ∀ k ∈ D,
      (1 / 240000 : ℝ) * (X : ℝ) ≤ (∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := by
    intro k hk
    have hbox := hD_box k hk
    have hpos_n : (0 : ℤ) ≤ (a : ℤ) + (q : ℤ) * k := by
      have h1 : (q : ℤ) * (-(H : ℤ)) ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left hbox.1 (by omega)
      have h2 : (2000 : ℤ) * (q : ℤ) * (H : ℤ) ≤ (X : ℤ) := by exact_mod_cast h2000
      have h3 : (X : ℤ) ≤ 2 * (a : ℤ) := by exact_mod_cast hXa
      nlinarith only [h1, h2, h3, show (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) by positivity]
    set n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat
    have hn_eq : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hpos_n
    have hno_n : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = n := by
      rintro ⟨p₁, p₂, hp₁, hp₂, hsum⟩
      exact hD_no k hk ⟨p₁, p₂, hp₁, hp₂, by omega⟩
    have hfour := integral_Herr_mul_e (X := X) (Q := Q) hq1 hH1 hn_eq
    rw [hfour, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ofReal_re]
    have hM := farey_main_term_lower hX2000 hXa haX ha_even hq2 hq_even hH400 h2000 hbox.1 hbox.2
    have hR := goldbachR_le_prime_power hCpp (by omega : 2 ≤ X) hno_n
    have hphi := phiPhys_ge_on_H hH1 hbox.1 hbox.2
    have hdiff : (1 / 80000 : ℝ) * (X : ℝ) ≤
        (∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), G_M X a q Q β * e (-((k : ℝ) * β))).re -
          goldbachR X n := by linarith only [hM, hR, hpp_small]
    nlinarith only [hphi, hdiff, hXpos]
  have hH_meas : AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) :=
    aestronglyMeasurable_Herr X a q H Q hH1
  set M_inf : ℝ := C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  set M_1 : ℝ := 18 * (X : ℝ) * Real.log (X : ℝ)
  have hMinf_pos : 0 < M_inf := by positivity
  have hM1_pos : 0 < M_1 := by positivity
  have hH_sup : ∀ α : ℝ, ‖H_err X a q H Q α‖ ≤ M_inf := fun α =>
    hCsup X a q H α hX2000 hq2 hH400 h2000
  have hH_L1 : ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ≤ M_1 :=
    integral_Herr_L1_le (by omega) hq1 hH1 hQ1 hqQ_leX
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hH_int_e : ∀ k ∈ D, IntervalIntegrable (fun α : ℝ => H_err X a q H Q α * e (-((k : ℝ) * α))) volume 0 1 := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const M_inf).mono'
      (hH_meas.mul (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun α => by rw [norm_mul, norm_e, mul_one]; exact hH_sup α)
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hsum_lower : (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ)) ≤ ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ * ‖E α‖ := by
    have h1 : (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ)) ≤
        (∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := by
      rw [Complex.re_sum]
      calc (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ))
          = ∑ _k ∈ D, (1 / 240000 : ℝ) * (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ D, (∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := Finset.sum_le_sum hk_lower
    have hsum_eq : ∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
        ∫ α in (0 : ℝ)..1, H_err X a q H Q α * starRingEnd ℂ (E α) := by
      rw [← SingleN2sMain.intervalIntegral_sum_finset _ _ 0 1 hH_int_e]
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp only [E]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← e_neg]
    rw [hsum_eq] at h1
    have h2 := h1.trans (Complex.re_le_norm _)
    have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun α => H_err X a q H Q α * starRingEnd ℂ (E α)) zero_le_one
    have h4 : (∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α * starRingEnd ℂ (E α)‖) =
        ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ * ‖E α‖ :=
      intervalIntegral.integral_congr fun α _ => by rw [norm_mul, Complex.norm_conj]
    exact h2.trans (h3.trans_eq h4)
  set p' : ℝ := 2 * s / (2 * s - 1)
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp'_sub1 : p' - 1 = 1 / (2 * s - 1) := by dsimp only [p']; field_simp [h2sm1_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos h2s_pos h2sm1_pos
  set A_p : ℝ := M_inf ^ (p' - 1) * M_1
  have hAp_pos : 0 < A_p := mul_pos (Real.rpow_pos_of_pos hMinf_pos _) hM1_pos
  have hH_Lp : ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ^ p' ≤ A_p := by
    have hpt : ∀ α : ℝ, ‖H_err X a q H Q α‖ ^ p' ≤ M_inf ^ (p' - 1) * ‖H_err X a q H Q α‖ := fun α => by
      by_cases h0 : ‖H_err X a q H Q α‖ = 0
      · rw [h0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · have hpos : 0 < ‖H_err X a q H Q α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖H_err X a q H Q α‖ ^ p' = ‖H_err X a q H Q α‖ ^ (p' - 1) * ‖H_err X a q H Q α‖ := by
          conv_rhs => arg 2; rw [← Real.rpow_one ‖H_err X a q H Q α‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) (by rw [hp'_sub1]; positivity)) (norm_nonneg _)
    have hLp_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖ ^ p') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (M_inf ^ p')).mono'
        ((Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable hH_meas.norm)
        (Filter.Eventually.of_forall fun α => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p')]
          exact Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) hp'_pos.le)
    have hL1_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const M_inf).mono' hH_meas.norm
        (Filter.Eventually.of_forall fun α => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_sup α)
    have hm := intervalIntegral.integral_mono_on zero_le_one hLp_int (hL1_int.const_mul _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hH_L1 (Real.rpow_nonneg hMinf_pos.le _))
  have hhold := singleN2s_holder_rpow hs hAp_pos hI_E_pos
    (fun α => ‖H_err X a q H Q α‖) (fun α => ‖E α‖) hH_meas.norm hE_cont.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ⟨M_inf, hH_sup⟩ hH_Lp le_rfl
  have hmain := hsum_lower.trans hhold
  have hpow := Real.rpow_le_rpow (by positivity) hmain h2s_pos.le
  rw [Real.mul_rpow (Nat.cast_nonneg D.card) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hAp_pos.le _) (Real.rpow_nonneg hI_E_pos.le _),
    ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hI_E_pos.le,
    div_mul_cancel₀ _ h2s_pos.ne', one_div_mul_cancel h2s_pos.ne', Real.rpow_one] at hpow
  have hAp_pow : A_p ^ (2 * s - 1) =
      C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
    dsimp only [A_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_pos.le _) hM1_pos.le,
      ← Real.rpow_mul hMinf_pos.le, hp'_sub1, one_div_mul_cancel h2sm1_pos.ne', Real.rpow_one]
    dsimp only [M_inf, M_1]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 18 * (X : ℝ)) (by linarith),
      Real.mul_rpow (by norm_num) hXpos.le]
    have hX_comb : (X : ℝ) * (X : ℝ) ^ (2 * s - 1) = (X : ℝ) ^ (2 * s) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hL_comb : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1) = (Real.log (X : ℝ)) ^ (2 * s + 1) := by
      rw [← Real.rpow_two (Real.log (X : ℝ)), ← Real.rpow_add (by linarith)]; congr 1; ring
    calc C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          ((18 : ℝ) ^ (2 * s - 1) * (X : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s - 1))
        = C_sup * (18 : ℝ) ^ (2 * s - 1) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1)) *
            Real.sqrt (H : ℝ) * ((X : ℝ) * (X : ℝ) ^ (2 * s - 1)) := by ring
      _ = C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
          rw [hL_comb, hX_comb]
  rw [hAp_pow] at hpow
  have hX2s_pos : 0 < (X : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos hXpos (2 * s)
  have hscale_L : ((1 / 240000 : ℝ) * (X : ℝ)) ^ (2 * s) = ((240000 : ℝ) ^ (2 * s))⁻¹ * (X : ℝ) ^ (2 * s) := by
    rw [Real.mul_rpow (by norm_num) hXpos.le, one_div, Real.inv_rpow (by norm_num)]
  rw [hscale_L] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 240000) (2 * s))
  have h240_ne : (240000 : ℝ) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (2 * s)).ne'
  have hcancel_L : (D.card : ℝ) ^ (2 * s) * (((240000 : ℝ) ^ (2 * s))⁻¹ * (X : ℝ) ^ (2 * s)) * (240000 : ℝ) ^ (2 * s) =
      (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) := by
    calc _ = (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) * (((240000 : ℝ) ^ (2 * s))⁻¹ * (240000 : ℝ) ^ (2 * s)) := by ring
      _ = (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) := by rw [inv_mul_cancel₀ h240_ne, mul_one]
  have hcancel_R : C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) *
        I_E * (240000 : ℝ) ^ (2 * s) =
      ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) * (Real.log (X : ℝ)) ^ (2 * s + 1) *
        Real.sqrt (H : ℝ) * I_E * (X : ℝ) ^ (2 * s) := by ring
  rw [hcancel_L, hcancel_R] at hmul
  exact le_of_mul_le_mul_right hmul hX2s_pos

theorem Conjectures.Goldbach.SingleNGeneral2sEnergyGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ s : ℝ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X a q H : ℕ, X₀ ≤ X → X ≤ 2 * a → a ≤ X → Even a → 2 ≤ q → Even q → 1 ≤ H → 2000 * q * H ≤ X → (q : ℝ) * Real.sqrt (H : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 4 → ∀ D : Finset ℤ, (∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) → (∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) → ((D.card : ℝ) ^ (2 * s)) ≤ C * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * intervalIntegral (fun α : ℝ => ‖Finset.sum D (fun k => Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2 * s)) (0 : ℝ) 1 MeasureTheory.volume) := by
  classical
  intro hGRH s hs
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := norm_Herr_sup_le hGRH
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := exists_prime_power_sum_le
  set C : ℝ := max ((801 : ℝ) ^ (2 * s)) ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  set X₀ : ℕ := max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100)
  refine ⟨C, hC_pos, X₀, ?_⟩
  intro X a q H hX0 hXa haX ha_even hq2 hq_even hH1 h2000 _ D hD_box hD_no
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq1 : 1 ≤ q := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hsqrtH_ge1 : 1 ≤ Real.sqrt (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_eq : (fun α : ℝ => ‖Finset.sum D (fun k => Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2 * s)) =
      (fun α : ℝ => ‖E α‖ ^ (2 * s)) := by
    ext α; dsimp only [E, e]
    congr 2; refine Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring
  rw [hE_eq]
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s)
  have hI_E_nn : 0 ≤ I_E := intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hD0 : D.card = 0
  · rw [hD0, Nat.cast_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)) hI_E_nn
  · have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero hD0
    have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
    have hJ : (D.card : ℝ) ^ s ≤ I_E := singleN2s_jensen_rpow hs D hD1
    have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s) hJ
    by_cases hH400 : H < 400
    ·
      have hD_le801 : D.card ≤ 801 := by
        have hsub : D ⊆ Finset.Icc (-(H : ℤ)) (H : ℤ) := fun k hk => Finset.mem_Icc.mpr (hD_box k hk)
        have hcard : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
          rw [Int.card_Icc]; omega
        exact (Finset.card_le_card hsub).trans (by omega)
      have hD_le801R : (D.card : ℝ) ≤ 801 := by exact_mod_cast hD_le801
      have h801_leC : (801 : ℝ) ^ (2 * s) ≤ C := le_max_left _ _
      have hlog_ge1 : 1 ≤ (Real.log (X : ℝ)) ^ (2 * s + 1) := Real.one_le_rpow hlogX_ge1 (by linarith)
      have hsplit_pow : (D.card : ℝ) ^ (2 * s) = (D.card : ℝ) ^ s * (D.card : ℝ) ^ s := by
        rw [← Real.rpow_add hD_posR]; congr 1; ring
      have h801_s : (D.card : ℝ) ^ s ≤ (801 : ℝ) ^ (2 * s) := by
        calc (D.card : ℝ) ^ s ≤ (801 : ℝ) ^ s := Real.rpow_le_rpow hD_posR.le hD_le801R (by linarith)
          _ ≤ (801 : ℝ) ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (D.card : ℝ) ^ (2 * s)
          = (D.card : ℝ) ^ s * (D.card : ℝ) ^ s := hsplit_pow
        _ ≤ (801 : ℝ) ^ (2 * s) * I_E := mul_le_mul h801_s hJ (Real.rpow_nonneg hD_posR.le s) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ C * I_E := mul_le_mul_of_nonneg_right h801_leC hI_E_nn
        _ = C * 1 * 1 * I_E := by ring
        _ ≤ C * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * I_E := by
            refine mul_le_mul_of_nonneg_right ?_ hI_E_nn
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_ge1 hC_pos.le) hsqrtH_ge1 zero_le_one
              (mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _))
    ·
      push Not at hH400
      have hfin := singleN2s_large_H_bound hCsup_pos hCpp_pos hs hCsup hCpp hX0 hXa haX ha_even hq2 hq_even hH400 h2000 hD1 hD_box hD_no
      have hC_ge : (240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1) ≤ C := le_max_right _ _
      exact hfin.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)) hI_E_nn)
end Reused10

section Reused11
section PPScalar
namespace PrimePowerVM

lemma scalar_four {p s : ℕ} (hp : 17 ≤ p) (hs : 3 ≤ s) :
    (4 : ℝ)^s * p / (p : ℝ)^s ≤ 1 / 2 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hbase : (4 : ℝ)^3 * p ≤ (1 / 2 : ℝ) * (p : ℝ)^3 := by
    calc
      (4 : ℝ)^3 * p ≤ ((1 / 2 : ℝ) * (p : ℝ)^2) * p :=
        mul_le_mul_of_nonneg_right (by nlinarith) hp₀.le
      _ = _ := by ring
  apply (div_le_iff₀ (pow_pos hp₀ s)).mpr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add, pow_add]
  calc
    (4 : ℝ)^3 * 4^k * p = (4^3 * (p : ℝ)) * 4^k := by ring
    _ ≤ ((1 / 2 : ℝ) * (p : ℝ)^3) * (p : ℝ)^k :=
      mul_le_mul hbase
        (pow_le_pow_left₀ (by norm_num) (by linarith) k)
        (by positivity) (by positivity)
    _ = _ := by ring

lemma scalar_tail {p s u b : ℕ} (hp : 17 ≤ p)
    (hu : u < s) (hb : 5 * s + 4 ≤ b) :
    (p : ℝ)^(2*s + 2*u) * p * p * s / (p : ℝ)^b ≤ 1 / 2 := by
  have hp' : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 1 ≤ (p : ℝ) := by linarith
  have hs : (s : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ)^s := by
    have h := one_add_mul_le_pow (a := (p : ℝ) - 1) (by linarith) s
    rw [show 1 + ((p : ℝ) - 1) = (p : ℝ) by ring] at h
    nlinarith [mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ (s : ℝ) by positivity)]
  apply (div_le_iff₀ (pow_pos hp₀ b)).mpr
  calc
    (p : ℝ)^(2*s + 2*u) * p * p * s =
        (s : ℝ) * (p : ℝ)^(2*s + 2*u + 2) := by
      rw [pow_add (p : ℝ) (2*s + 2*u) 2]
      ring
    _ ≤ ((1 / 2 : ℝ) * (p : ℝ)^s) * (p : ℝ)^(2*s + 2*u + 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (1 / 2 : ℝ) * (p : ℝ)^(s + (2*s + 2*u + 2)) := by
      rw [pow_add (p : ℝ) s (2*s + 2*u + 2), mul_assoc]
    _ ≤ (1 / 2 : ℝ) * (p : ℝ)^b :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp₁ (by omega)) (by norm_num)

lemma scalar_gain {p d s u a b : ℕ} {g : ℝ}
    (hp : 17 ≤ p) (hd : 2 ≤ d)
    (hab : a ≤ d * b) (hu : u ≤ s)
    (hg : (d : ℝ) * s + 1 ≤ g) :
    (p : ℝ)^((a - 1) * u) *
      (p : ℝ)^((b - 1) * (s - u)) *
      (p : ℝ)^(-g * (b : ℝ)) ≤ 1 / (p : ℝ)^b := by
  have hp₁ : 1 ≤ (p : ℝ) := by
    exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hb' : b - 1 ≤ d * b :=
    (Nat.sub_le b 1).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hnat : (a - 1) * u + (b - 1) * (s - u) ≤ d * s * b := by
    calc
      (a - 1) * u + (b - 1) * (s - u) ≤
          d * b * u + d * b * (s - u) :=
        Nat.add_le_add
          (Nat.mul_le_mul_right u ((Nat.sub_le a 1).trans hab))
          (Nat.mul_le_mul_right (s - u) hb')
      _ = d * s * b := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hu]
        ring
  have hreal :
      (((a - 1) * u + (b - 1) * (s - u) : ℕ) : ℝ) ≤
        (d : ℝ) * s * b := by
    exact_mod_cast hnat
  rw [← pow_add, one_div,
      ← Real.rpow_natCast (p : ℝ) ((a - 1) * u + (b - 1) * (s - u)),
      ← Real.rpow_natCast (p : ℝ) b,
      ← Real.rpow_neg hp₀.le, ← Real.rpow_add hp₀]
  apply Real.rpow_le_rpow_of_exponent_le hp₁
  linarith only [hreal,
    mul_le_mul_of_nonneg_right hg (show 0 ≤ (b : ℝ) by positivity)]

end PrimePowerVM
end PPScalar

section PPPhase
open Finset Polynomial
open scoped Classical
noncomputable section
namespace PrimePowerVM

abbrev PolynomialFamily (d : ℕ) := Fin d → Polynomial ℤ
def regular {d : ℕ} (p : ℕ) (φ : PolynomialFamily d) : Prop :=
  ∃ u : ZMod p, u ≠ 0 ∧ ∀ j, (φ j).map (Int.castRingHom (ZMod p)) = C u * X^(j.val+1)

def scalePoly (p a l j : ℕ) (v : ℤ) (H : Polynomial ℤ) : Polynomial ℤ :=
  C v * X^(j+1) + C ((p:ℤ)^(a*(l-j))) * X^(l+1) * H.comp (C ((p:ℤ)^a)*X)

lemma scale_mod {p a l j : ℕ} (ha : 1 ≤ a) (hj : j < l) (v : ℤ) (H : Polynomial ℤ) :
    (scalePoly p a l j v H).map (Int.castRingHom (ZMod p)) =
      C (v : ZMod p) * X^(j+1) := by
  have hp : a*(l-j) ≠ 0 := by have := Nat.sub_pos_of_lt hj; positivity
  have hpP : (p : Polynomial (ZMod p)) = 0 := by
    rw [← Polynomial.C_eq_natCast p, ZMod.natCast_self, Polynomial.C_0]
  simp [scalePoly, hp, ZMod.natCast_self, hpP]

lemma scale_eq {p a l j : ℕ} (hj : j < l) {x v : ℤ} {G H : Polynomial ℤ}
    (hg : taylor x G = C (G.eval x) + C v * X^(j+1) + X^(l+1)*H)
    (z : ℤ) :
    G.eval (x+(p:ℤ)^a*z) - G.eval x =
      (p:ℤ)^(a*(j+1)) * (scalePoly p a l j v H).eval z := by
  rw [add_comm x, ← taylor_eval, hg]
  simp only [scalePoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp, mul_pow]
  rw [← pow_mul, ← pow_mul,
    show a*(l+1) = a*(j+1)+a*(l-j) by rw [← Nat.left_distrib]; congr 1;omega, pow_add]
  ring

lemma other_center {p b l d : ℕ} {y t : ℤ} {G K : Polynomial ℤ}
    (hg : taylor y G = C (G.eval y) + X^(d-l+1)*K)
    (ht : (p:ℤ)^b ∣ t-y) : (p:ℤ)^(b*(d-l+1)) ∣ G.eval t - G.eval y := by
  have he := taylor_eval_sub y G t
  rw [hg, eval_add, eval_C, eval_mul, eval_pow, eval_X] at he
  rw [← he, add_sub_cancel_left, pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _

abbrev RingP (p R : ℕ) := ZMod (p^R)
abbrev Freq (p R d : ℕ) := Fin d → RingP p R

def phase {p R d : ℕ} (n : ℕ) (φ : PolynomialFamily d) (t : ℤ) (α : Freq p R d) : RingP p R :=
  (p:RingP p R)^(R-d*n) * ∑ i, α i * (↑((φ i).eval t) : RingP p R)

def delta {p R d l : ℕ} (n a c : ℕ) (U : Fin l → Fin d → ℤ)
    (β : Freq p R l) : Freq p R d :=
  fun i => ∑ j, β j * (p:RingP p R)^(d*n - l*(c-a) - a*(j.val+1)) * (U j i : RingP p R)

def comb {d : ℕ} (φ : PolynomialFamily d) (v : Fin d → ℤ) : Polynomial ℤ :=
  ∑ i, C (v i) * φ i

lemma phase_add {p R d : ℕ} (n : ℕ) (φ : PolynomialFamily d) (t : ℤ) (α β : Freq p R d) :
    phase n φ t (α+β) = phase n φ t α + phase n φ t β := by
  simp only [phase, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

lemma delta_expand {p R d l : ℕ} (n a c : ℕ) (φ : PolynomialFamily d) (t x : ℤ)
    (U : Fin l → Fin d → ℤ) (β : Freq p R l) :
    phase n φ t (delta n a c U β) - phase n φ x (delta n a c U β) =
      ∑ j, β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((comb φ (U j)).eval t - (comb φ (U j)).eval x : ℤ) : RingP p R) := by
  unfold phase delta
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  simp only [sum_mul, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [comb, eval_finsetSum, eval_mul, eval_C, Int.cast_sub, Int.cast_sum,
    Int.cast_mul, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end PrimePowerVM
end
end PPPhase

section PPJets
open Polynomial Finset

namespace PrimePowerVM

lemma jet_dvd {K : Type*} [Field K] (f : K[X]) (a : K) (m : ℕ)
    (h : ∀ j < m, (taylor a f).coeff (j + 1) = 0) :
    (X - C a)^m ∣ derivative f := by
  have h' : X^m ∣ taylor a (derivative f) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [taylor_derivative, coeff_derivative, h j hj, zero_mul]
  obtain ⟨g, hg⟩ := h'
  refine ⟨taylor (-a) g, ?_⟩
  apply taylor_injective a
  rw [taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel, taylor_zero]
  exact hg

lemma two_jet_zero {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ξ η : ZMod p) (hne : ξ ≠ η) (f : Polynomial (ZMod p))
    (hf : f.natDegree ≤ d) (hc : f.coeff 0 = 0)
    (hξ : ∀ j < l, (taylor ξ f).coeff (j + 1) = 0)
    (hη : ∀ j < d-l, (taylor η f).coeff (j + 1) = 0) : f = 0 := by
  have hcop : IsCoprime ((X - C ξ)^l) ((X - C η)^(d-l)) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hdiv := hcop.mul_dvd (jet_dvd f ξ l hξ) (jet_dvd f η (d-l) hη)
  have hder : derivative f = 0 := by
    by_contra hn
    have hbd := natDegree_le_of_dvd hdiv hn
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero ξ))
      (pow_ne_zero _ (X_sub_C_ne_zero η)), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, Nat.mul_one, Nat.mul_one] at hbd
    have hlt := natDegree_derivative_le f
    omega
  ext j
  rw [coeff_zero]
  cases j with
  | zero => exact hc
  | succ j =>
    by_cases hj : j + 1 ≤ d
    · have hno : (j : ZMod p) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        intro hzero
        have hpj := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hzero
        have := Nat.le_of_dvd (Nat.succ_pos j) hpj
        omega
      have h : (derivative f).coeff j = 0 := by rw [hder, coeff_zero]
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right hno
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma jet_det_ne_zero {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : Fin d → Polynomial ℤ) (u : ZMod p) (hu : u ≠ 0)
    (hφ : ∀ j, (φ j).map (Int.castRingHom (ZMod p)) = C u * X^(j.val+1))
    (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, A i j = if i.val < l then (taylor x (φ j)).coeff (i.val+1)
                         else (taylor y (φ j)).coeff (i.val-l+1)) :
    (A.det : ZMod p) ≠ 0 := by
  classical
  let ι : ℤ →+* ZMod p := Int.castRingHom _
  change ι A.det ≠ 0
  rw [RingHom.map_det]
  intro hdet
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f : Polynomial (ZMod p) := ∑ i : Fin d, C (v i) * (φ i).map ι
  have hφ' (i : Fin d) : (φ i).map ι = C u * X^(i.val+1) := hφ i
  have hcoeff (j : ℕ) : f.coeff j =
      ∑ i : Fin d, v i * (if j = i.val+1 then u else 0) := by
    unfold f
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul, hφ', coeff_C_mul_X_pow]
  have hdeg : f.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hcoeff]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    rw [if_neg (show j ≠ i.val+1 by omega), mul_zero]
  have h0 : f.coeff 0 = 0 := by simp [hcoeff]
  have hjet (z : ℤ) (k : ℕ) : (taylor (ι z) f).coeff k =
      ∑ j : Fin d, ι ((taylor z (φ j)).coeff k) * v j := by
    unfold f
    rw [map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [taylor_mul, taylor_C, coeff_C_mul, ← Polynomial.map_taylor,
      Polynomial.coeff_map, mul_comm]
  have row (i : Fin d) : (if i.val < l then (taylor (ι x) f).coeff (i.val+1)
      else (taylor (ι y) f).coeff (i.val-l+1)) = 0 := by
    have hz := congrFun hker i
    change (∑ j : Fin d, ι (A i j) * v j) = 0 at hz
    by_cases hi : i.val < l
    · rw [if_pos hi, hjet]
      simpa only [hA, if_pos hi] using hz
    · rw [if_neg hi, hjet]
      simpa only [hA, if_neg hi] using hz
  have hx (j : ℕ) (hj : j < l) : (taylor (ι x) f).coeff (j+1) = 0 := by
    simpa [hj] using row ⟨j, by omega⟩
  have hy (j : ℕ) (hj : j < d-l) : (taylor (ι y) f).coeff (j+1) = 0 := by
    have hn : ¬ j+l < l := by omega
    simpa [hn] using row ⟨j+l, by omega⟩
  have hf := two_jet_zero hd hl₀ hl (ι x) (ι y) hne f hdeg h0 hx hy
  apply hv
  funext i
  have hi : f.coeff (i.val+1) = v i * u := by
    rw [hcoeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i.val+1 ≠ j.val+1 := fun he => hji (Fin.ext (by omega))
      rw [if_neg hij, mul_zero]
    · simp
  rw [hf, coeff_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right hu

end PrimePowerVM
end PPJets

section PPProjection
open Polynomial Finset

namespace PrimePowerVM

private lemma jet_remainder
    (G R : Polynomial ℤ) (z : ℤ) (m : ℕ)
    (h0 : R.coeff 0 = G.eval z)
    (hs : ∀ k < m, (taylor z G).coeff (k + 1) = R.coeff (k + 1)) :
    ∃ H : Polynomial ℤ, taylor z G = R + X^(m + 1) * H := by
  have hd : X^(m + 1) ∣ taylor z G - R := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub, sub_eq_zero]
    cases n with
    | zero =>
      rw [taylor_coeff_zero, h0]
    | succ k =>
      exact hs k (by omega)
  obtain ⟨H, hH⟩ := hd
  exact ⟨H, (sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)⟩

theorem jet_projection {p d l : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : Fin d → Polynomial ℤ) (u : ZMod p) (hu : u ≠ 0)
    (hφ : ∀ j, (φ j).map (Int.castRingHom (ZMod p)) =
      C u * X^(j.val + 1)) :
    ∃ U : Fin l → Fin d → ℤ, ∃ v : ℤ,
      (v : ZMod p) ≠ 0 ∧
      ∀ j : Fin l,
        let G : Polynomial ℤ := ∑ i : Fin d, C (U j i) * φ i
        (∃ H : Polynomial ℤ, taylor x G =
          C (G.eval x) + C v * X^(j.val + 1) + X^(l + 1) * H) ∧
        (∃ K : Polynomial ℤ, taylor y G =
          C (G.eval y) + X^(d - l + 1) * K) := by
  classical
  let A : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun r i =>
      if r.val < l then (taylor x (φ i)).coeff (r.val + 1)
      else (taylor y (φ i)).coeff (r.val - l + 1)
  have hA (r i : Fin d) :
      A r i = if r.val < l then (taylor x (φ i)).coeff (r.val + 1)
              else (taylor y (φ i)).coeff (r.val - l + 1) := by
    rfl
  have hdet : (A.det : ZMod p) ≠ 0 :=
    jet_det_ne_zero hd hl₀ hl x y hne φ u hu hφ A hA
  let emb : Fin l → Fin d := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hl⟩
  let U : Fin l → Fin d → ℤ := fun j i => A.adjugate i (emb j)
  refine ⟨U, A.det, hdet, ?_⟩
  intro j
  let G : Polynomial ℤ := ∑ i : Fin d, C (U j i) * φ i
  have hit (r : Fin d) :
      (∑ i : Fin d, A r i * U j i) =
        if r.val = j.val then A.det else 0 := by
    change (A * A.adjugate) r (emb j) =
      if r.val = j.val then A.det else 0
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_boole]
    by_cases he : r = emb j
    · subst r
      simp [emb]
    · have hv : r.val ≠ j.val := by
        intro h
        apply he
        exact Fin.ext h
      rw [if_neg he, if_neg hv]
  have row_sum (z : ℤ) (k : ℕ) :
      (taylor z G).coeff k =
        ∑ i : Fin d, (taylor z (φ i)).coeff k * U j i := by
    unfold G
    rw [map_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  have hx (k : ℕ) (hk : k < l) :
      (taylor x G).coeff (k + 1) =
        if k = j.val then A.det else 0 := by
    let r : Fin d := ⟨k, lt_of_lt_of_le hk hl⟩
    have hr : r.val = k := rfl
    rw [row_sum]
    simpa only [hA, hr, if_pos hk] using hit r
  have hy (k : ℕ) (hk : k < d - l) :
      (taylor y G).coeff (k + 1) = 0 := by
    let r : Fin d := ⟨k + l, by omega⟩
    have hr : r.val = k + l := rfl
    have hn : ¬ k + l < l := by omega
    have hj := j.isLt
    have hneq : k + l ≠ j.val := by omega
    rw [row_sum]
    simpa only [hA, hr, if_neg hn, if_neg hneq, Nat.add_sub_cancel]
      using hit r
  constructor
  · refine jet_remainder G (C (G.eval x) + C A.det * X^(j.val + 1)) x l ?_ ?_
    · rw [coeff_add, coeff_C_zero, coeff_C_mul_X_pow,
        if_neg (show 0 ≠ j.val + 1 by omega), add_zero]
    · intro k hk
      rw [hx k hk, coeff_add, coeff_C,
        if_neg (show k + 1 ≠ 0 by omega), zero_add, coeff_C_mul_X_pow]
      by_cases he : k = j.val
      · simp [he]
      · rw [if_neg he, if_neg (show k + 1 ≠ j.val + 1 by omega)]
  · refine jet_remainder G (C (G.eval y)) y (d - l) ?_ ?_
    · exact coeff_C_zero
    · intro k hk
      rw [hy k hk, coeff_C, if_neg (show k + 1 ≠ 0 by omega)]

end PrimePowerVM
end PPProjection

section PPBlocks
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

def block (p a : ℕ) (x t : ℤ) : Prop :=
  (p : ℤ)^a ∣ t-x

def center (p a : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  x + (p : ℤ)^a * i

private lemma scaled_dvd_iff {A B y j : ℤ} (hA : A ≠ 0) :
    A*B ∣ y-A*j ↔ A ∣ y ∧ B ∣ y/A-j := by
  constructor
  · rintro ⟨v,hv⟩
    have hy : y = A*(j+B*v) := by
      calc
        y = (y-A*j)+A*j := (sub_add_cancel _ _).symm
        _ = _ := by rw [hv]; ring
    refine ⟨⟨j+B*v,hy⟩,?_⟩
    rw [hy,Int.mul_ediv_cancel_left _ hA]
    exact ⟨v,by ring⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    rw [hu,Int.mul_ediv_cancel_left _ hA] at hv
    refine ⟨v,?_⟩
    rw [hu,← mul_sub,hv,mul_assoc]

lemma block_center_iff {p a c : ℕ} (hp : 2 ≤ p) (hac : a ≤ c)
    (x t : ℤ) (j : ℕ) :
    block p c (center p a x j) t ↔
      block p a x t ∧
      block p (c-a) (j : ℤ) ((t-x)/(p : ℤ)^a) := by
  have hp0 : 0 < p := by omega
  have hc : (p : ℤ)^c = (p : ℤ)^a * (p : ℤ)^(c-a) := by
    rw [← pow_add,Nat.add_sub_of_le hac]
  have he : t - center p a x j = (t-x) - (p : ℤ)^a*j := by
    unfold center
    ring
  unfold block
  rw [hc,he]
  exact scaled_dvd_iff (by positivity)


def blockDigit (p e : ℕ) (u : ℤ) : ℕ :=
  (u % (p : ℤ)^e).toNat

lemma blockDigit_mem {p : ℕ} (hp : 2 ≤ p) (e : ℕ) (u : ℤ) :
    blockDigit p e u ∈ range (p^e) := by
  have hp0 : 0 < p := by omega
  have hpow : (0 : ℤ) < (p : ℤ)^e := by positivity
  have hn := Int.emod_nonneg u hpow.ne'
  have hl := Int.emod_lt_of_pos u hpow
  have hc : (blockDigit p e u : ℤ) < (p : ℤ)^e := by
    unfold blockDigit
    rw [Int.toNat_of_nonneg hn]
    exact hl
  exact mem_range.mpr (by exact_mod_cast hc)

lemma block_digit_iff {p e j : ℕ} (hp : 2 ≤ p) (u : ℤ)
    (hj : j ∈ range (p^e)) :
    block p e (j : ℤ) u ↔ j = blockDigit p e u := by
  have hp0 : 0 < p := by omega
  have hpow : (0 : ℤ) < (p : ℤ)^e := by positivity
  have hju : (j : ℤ) < (p : ℤ)^e := by
    exact_mod_cast (mem_range.mp hj)
  have hn := Int.emod_nonneg u hpow.ne'
  unfold block
  rw [← Int.modEq_iff_dvd]
  change (j : ℤ) % (p : ℤ)^e = u % (p : ℤ)^e ↔
    j = blockDigit p e u
  rw [Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (j : ℤ)) hju]
  unfold blockDigit
  omega

lemma block_center_digit {p a c j : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x t : ℤ)
    (hj : j ∈ range (p^(c-a))) :
    block p c (center p a x j) t ↔
      block p a x t ∧ j = blockDigit p (c-a) ((t-x)/(p : ℤ)^a) := by
  rw [block_center_iff hp hac x t j,
    block_digit_iff hp ((t-x)/(p : ℤ)^a) hj]

variable {V : Type*} [AddCommMonoid V]

lemma block_weight {p a c : ℕ} (hp : 2 ≤ p) (hac : a ≤ c)
    (x t : ℤ) (v : V) :
    (if block p a x t then v else 0) =
      ∑ j ∈ range (p^(c-a)),
        if block p c (center p a x j) t then v else 0 := by
  classical
  let d := blockDigit p (c-a) ((t-x)/(p : ℤ)^a)
  have hd : d ∈ range (p^(c-a)) :=
    blockDigit_mem hp (c-a) ((t-x)/(p : ℤ)^a)
  symm
  calc
    _ = ∑ j ∈ range (p^(c-a)),
        if j = d then (if block p a x t then v else 0) else 0 := by
      refine sum_congr rfl ?_
      intro j hj
      rw [block_center_digit hp hac x t hj]
      by_cases hb : block p a x t <;> by_cases hjd : j = blockDigit p (c-a) ((t-x)/(p:ℤ)^a) <;> simp [d,hb,hjd]
    _ = _ := by simp [hd]

lemma block_sum_finset {ι : Type*} {p a c : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x : ℤ)
    (I : Finset ι) (t : ι → ℤ) (w : ι → V) :
    (∑ i ∈ I, if block p a x (t i) then w i else 0) =
      ∑ j ∈ range (p^(c-a)), ∑ i ∈ I,
        if block p c (center p a x j) (t i) then w i else 0 := by
  classical
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => block_weight hp hac x (t i) (w i))

lemma block_sum {ι : Type*} [Fintype ι] {p a c : ℕ}
    (hp : 2 ≤ p) (hac : a ≤ c) (x : ℤ)
    (t : ι → ℤ) (w : ι → V) :
    (∑ i, if block p a x (t i) then w i else 0) =
      ∑ j ∈ range (p^(c-a)), ∑ i,
        if block p c (center p a x j) (t i) then w i else 0 :=
  block_sum_finset hp hac x univ t w


lemma sum_radix (m n : ℕ) (f : ℕ → V) :
    (∑ t ∈ range (m*n), f t) =
      ∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    exact congrArg
      (fun v => (∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j)) + v)
      (sum_congr rfl (fun i _ => congrArg f (Nat.add_comm (m*n) i)))

lemma center_comp {p a c : ℕ} (hac : a ≤ c)
    (x : ℤ) (i j : ℕ) :
    center p a x (i + p^(c-a)*j) =
      center p c (center p a x i) j := by
  have hc : (p : ℤ)^c = (p : ℤ)^a * (p : ℤ)^(c-a) := by
    rw [← pow_add,Nat.add_sub_of_le hac]
  unfold center
  push_cast
  rw [hc]
  ring

def L (p n : ℕ) (f : ℤ → V) (a : ℕ) (x : ℤ) : V :=
  ∑ j ∈ range (p^(n-a)), f (center p a x j)

lemma L_split {p n a c : ℕ} (hac : a ≤ c) (hcn : c ≤ n)
    (f : ℤ → V) (x : ℤ) :
    L p n f a x =
      ∑ i ∈ range (p^(c-a)), L p n f c (center p a x i) := by
  have hrad : p^(n-a) = p^(c-a)*p^(n-c) := by
    rw [← pow_add,show c-a+(n-c)=n-a by omega]
  unfold L
  rw [hrad,sum_radix]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  exact congrArg f (center_comp hac x i j)

end PrimePowerVM
end
end PPBlocks

section PPTransport
open Finset Polynomial
open scoped Classical
noncomputable section
namespace PrimePowerVM

lemma project_phase {p R d n l a c : ℕ} [Fact p.Prime]
    (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (φ : PolynomialFamily d) (hφ : regular p φ) :
    ∃ ψ : PolynomialFamily l, regular p ψ ∧ ∃ τ : Freq p R l → Freq p R d,
    ∀ β, (∀ t : ℤ, block p a x t →
      phase n φ t (τ β) - phase n φ x (τ β) =
        phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) ∧
      (∀ b : ℕ, l*c ≤ (d-l+1)*b → ∀ t : ℤ, block p b y t →
        phase n φ t (τ β) = phase n φ y (τ β)) := by
  obtain ⟨u,hu,hφ⟩ := hφ
  obtain ⟨U,v,hv,hUV⟩ := jet_projection hd hl₀ hl x y hne φ u hu hφ
  let G (j : Fin l) := comb φ (U j)
  have hex (j : Fin l) : ∃ H : Polynomial ℤ, taylor x (G j) =
      C ((G j).eval x) + C v * X^(j.val+1) + X^(l+1)*H := (hUV j).1
  choose H hH using hex
  let ψ : PolynomialFamily l := fun j => scalePoly p a l j.val v (H j)
  refine ⟨ψ, ⟨(v:ZMod p), hv, fun j => scale_mod ha j.isLt v (H j)⟩, delta n a c U, ?_⟩
  have hb (j : Fin l) : l*(c-a) + a*(j.val+1) ≤ l*c := by
    rw [Nat.mul_sub, mul_comm a (j.val+1)]
    have h1 := Nat.mul_le_mul_right a (show j.val+1 ≤ l by omega)
    have h2 := Nat.mul_le_mul_left l hac
    omega
  have hc : l*c ≤ d*n := Nat.mul_le_mul hl hcn
  intro β
  constructor
  · intro t ht
    let z := (t-x)/(p:ℤ)^a
    have htz : t = x+(p:ℤ)^a*z := by
      dsimp only [z]
      rw [Int.mul_ediv_cancel' ht]; ring
    have hs (j : Fin l) : (G j).eval t - (G j).eval x =
        (p:ℤ)^(a*(j.val+1)) * (ψ j).eval z := by
      conv_lhs => lhs; rw [htz]
      exact scale_eq j.isLt (hH j) z
    rw [delta_expand]
    conv_rhs => unfold phase; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((G j).eval t - (G j).eval x : ℤ) : RingP p R) = _
    have he : R-l*(c-a) = R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + a*(j.val+1) := by
      have := hb j
      omega
    rw [hs, Int.cast_mul, Int.cast_pow, Int.cast_natCast, he, pow_add, pow_add]
    dsimp only [z]
    ring
  · intro b hbc t ht
    apply sub_eq_zero.mp
    rw [delta_expand]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨K,hK⟩ := (hUV j).2
    have hv := other_center (G:=G j) (b:=b) (p:=p) (l:=l) (d:=d) hK ht
    obtain ⟨q,hq⟩ := hv
    have hs : R ≤ R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + b*(d-l+1) := by
      have := hb j
      rw [mul_comm b]
      omega
    have hz : (p:RingP p R)^(R-d*n + (d*n-l*(c-a)-a*(j.val+1)) + b*(d-l+1)) = 0 := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
      rw [hr, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    rw [pow_add, pow_add] at hz
    change β j * ((p:RingP p R)^(R-d*n) * (p:RingP p R)^(d*n-l*(c-a)-a*(j.val+1))) *
        (((G j).eval t - (G j).eval y : ℤ) : RingP p R) = 0
    rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, mul_assoc (β j), hz,
      mul_zero, zero_mul]

end PrimePowerVM
end
end PPTransport

section PPModel
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

structure Packet (ι : Type) (d : ℕ) where
  φ : PolynomialFamily d
  t : ι → ℤ
  w : ι → ℂ

variable {p R n d l : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def amp (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) : ℂ :=
  ∑ i, if block p a x (D.t i) then
    D.w i * ZMod.stdAddChar (phase n D.φ (D.t i) α) else 0

def val (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) : ℝ :=
  ‖amp n D a x α‖^2 / (p:ℝ)^(n-a)

lemma val_nonneg (n : ℕ) (D : Packet ι d) (a : ℕ) (x : ℤ) (α : Freq p R d) :
    0 ≤ val n D a x α := by unfold val; positivity

lemma amp_split (n : ℕ) (D : Packet ι d) {a c : ℕ} (hac : a ≤ c)
    (x : ℤ) (α : Freq p R d) :
    amp n D a x α =
      ∑ j ∈ range (p^(c-a)), amp n D c (center p a x j) α := by
  unfold amp
  exact block_sum (Fact.out : p.Prime).two_le hac x D.t _

lemma phase_unit (z : RingP p R) : ‖ZMod.stdAddChar z‖ = 1 := by
  change ‖(ZMod.toCircle z : ℂ)‖ = 1
  exact Circle.norm_coe _

def zoom (n : ℕ) (D : Packet ι d) (ψ : PolynomialFamily l) (α : Freq p R d)
    (a : ℕ) (x : ℤ) : Packet ι l where
  φ := ψ
  t i := (D.t i-x)/(p:ℤ)^a
  w i := if block p a x (D.t i)
    then D.w i * ZMod.stdAddChar (phase n D.φ (D.t i) α) else 0

lemma flat_phase (D : Packet ι d) (b : ℕ) (y : ℤ) (α δ : Freq p R d)
    (h : ∀ t : ℤ, block p b y t → phase n D.φ t δ = phase n D.φ y δ) :
    val n D b y (α+δ) = val n D b y α := by
  have he : amp n D b y (α+δ) = amp n D b y α * ZMod.stdAddChar (phase n D.φ y δ) := by
    unfold amp
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : block p b y (D.t i)
    · rw [if_pos hi, if_pos hi, phase_add, h _ hi, AddChar.map_add_eq_mul, mul_assoc]
    · simp [hi]
  unfold val
  rw [he, norm_mul, phase_unit, mul_one]

lemma zoom_norm (D : Packet ι d) (ψ : PolynomialFamily l) (a c : ℕ) (x : ℤ)
    (α δ : Freq p R d) (β : Freq p R l)
    (h : ∀ t : ℤ, block p a x t → phase n D.φ t δ - phase n D.φ x δ =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β)
    (j : ℕ) (b : ℕ) (hab : a ≤ b) :
    ‖amp n D b (center p a x j) (α+δ)‖ =
      ‖amp (c-a) (zoom n D ψ α a x) (b-a) j β‖ := by
  have he : amp n D b (center p a x j) (α+δ) =
      amp (c-a) (zoom n D ψ α a x) (b-a) j β * ZMod.stdAddChar (phase n D.φ x δ) := by
    simp only [amp, zoom, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [block_center_iff (Fact.out : p.Prime).two_le hab]
    by_cases hi : block p a x (D.t i)
    · simp only [hi,true_and,ite_true,phase_add,sub_eq_iff_eq_add.mp (h _ hi),
        AddChar.map_add_eq_mul]
      split <;> simp [mul_assoc]
    · simp [hi]
  rw [he, norm_mul, phase_unit, mul_one]

lemma zoom_val (D : Packet ι d) (ψ : PolynomialFamily l) {a c : ℕ} (hac : a ≤ c) (hcn : c ≤ n)
    (x : ℤ) (α δ : Freq p R d) (β : Freq p R l)
    (h : ∀ t : ℤ, block p a x t → phase n D.φ t δ - phase n D.φ x δ =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β)
    (j : ℕ) (b : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    val n D b (center p a x j) (α+δ) =
      val (c-a) (zoom n D ψ α a x) (b-a) j β / (p:ℝ)^(n-c) := by
  unfold val
  rw [zoom_norm D ψ a c x α δ β h j b hab,
    show n-b = c-a-(b-a)+(n-c) by omega, pow_add]
  exact (div_div _ _ _).symm

def tri (d : ℕ) := d*(d+1)/2

def mass (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (a : ℕ) (x : ℤ) : ℝ :=
  L p n (fun y => ∑ α : Freq p R d, val n D n y α ^ tri d) a x / (p:ℝ)^(n-a)

def Linear (p d n : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    (∑ α : Freq p R d, val n D 0 0 α ^ tri d) ≤ K * mass p R n D 0 0

end PrimePowerVM
end
end PPModel

section PPInterp
open Finset

noncomputable section
namespace PrimePowerVM



def hmono (d l : ℕ) (X Y : ℝ) : ℝ :=
  X ^ (tri l) * Y ^ (tri d - tri l)

lemma interp_tri_cast (n : ℕ) :
    (tri n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  have h : tri n * 2 = n * (n + 1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  exact_mod_cast h

lemma interp_tri_mono {a b : ℕ} (h : a ≤ b) :
    tri a ≤ tri b := by
  unfold tri
  exact Nat.div_le_div_right
    (Nat.mul_le_mul h (Nat.succ_le_succ h))

lemma hmono_indices {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d) :
    tri l * (d - l + 1) =
      (tri d - tri (d - l)) + tri (l - 1) * (d - l) ∧
    (tri d - tri l) * (d - l + 1) =
      tri (d - l) + (tri d - tri (l - 1)) * (d - l) := by
  have ha := interp_tri_mono (show d - l ≤ d by omega)
  have hb := interp_tri_mono hl.le
  have hc := interp_tri_mono (show l - 1 ≤ d by omega)
  constructor <;>
    apply Nat.cast_injective (R := ℝ) <;>
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub hc,
      interp_tri_cast, Nat.cast_sub hl.le, Nat.cast_sub hl₀] <;>
    ring

lemma hmono_power {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    (X Y : ℝ) :
    hmono d l X Y ^ (d - l + 1) =
      hmono d (d - l) Y X * hmono d (l - 1) X Y ^ (d - l) := by
  obtain ⟨h₁, h₂⟩ := hmono_indices hl₀ hl
  unfold hmono
  rw [mul_pow, ← pow_mul, ← pow_mul, h₁, h₂,
      pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
  ring

private lemma interp_amgm {n : ℕ} (hn : 0 < n) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ^ (n + 1) = x * y ^ n) :
    ((n : ℝ) + 1) * z ≤ x + (n : ℝ) * y := by
  rcases eq_or_lt_of_le hy with h0 | hy'
  · subst y
    rw [zero_pow hn.ne', mul_zero] at h
    have hz0 := eq_zero_of_pow_eq_zero h
    simpa [hz0] using hx
  have hB := pow_add_mul_le_add_pow (a := y) (b := z - y)
    hy (by linarith) (n + 1)
  rw [show y + (z - y) = z by ring, h, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, pow_succ] at hB
  apply le_of_mul_le_mul_right _ (pow_pos hy' n)
  linarith only [hB]

lemma hmono_pointwise {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    {X Y P Q K : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d - l + 1) = P * Q ^ (d - l)) :
    (((d - l : ℕ) : ℝ) + 1) * (hmono d l X Y / K) ≤
      hmono d (d - l) Y X / P +
      ((d - l : ℕ) : ℝ) * (hmono d (l - 1) X Y / Q) := by
  apply interp_amgm (n := d - l) (by omega)
  · unfold hmono
    positivity
  · unfold hmono
    positivity
  · unfold hmono
    positivity
  · rw [div_pow, hpow, hmono_power hl₀ hl,
        div_pow, div_mul_div_comm]

theorem hmono_interp {Ω : Type*} [Fintype Ω]
    {d l : ℕ} (hl₀ : 1 ≤ l) (hl : l < d)
    (X Y : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    {A B P Q K : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d - l + 1) = P * Q ^ (d - l))
    (h₁ : (∑ ω, hmono d (d - l) (Y ω) (X ω)) ≤
      P * (((tri d - tri (d - l) : ℕ) : ℝ) * A +
           (tri (d - l) : ℝ) * B))
    (h₂ : (∑ ω, hmono d (l - 1) (X ω) (Y ω)) ≤
      Q * ((tri (l - 1) : ℝ) * A +
           ((tri d - tri (l - 1) : ℕ) : ℝ) * B)) :
    (∑ ω, hmono d l (X ω) (Y ω)) ≤
      K * ((tri l : ℝ) * A + ((tri d - tri l : ℕ) : ℝ) * B) := by
  classical
  have h₁' : (∑ ω, hmono d (d - l) (Y ω) (X ω)) / P ≤
      ((tri d - tri (d - l) : ℕ) : ℝ) * A +
      (tri (d - l) : ℝ) * B := by
    apply (div_le_iff₀ hP).mpr
    rw [mul_comm _ P]
    exact h₁
  have h₂' : (∑ ω, hmono d (l - 1) (X ω) (Y ω)) / Q ≤
      (tri (l - 1) : ℝ) * A +
      ((tri d - tri (l - 1) : ℕ) : ℝ) * B := by
    apply (div_le_iff₀ hQ).mpr
    rw [mul_comm _ Q]
    exact h₂
  obtain ⟨hi₁, hi₂⟩ := hmono_indices hl₀ hl
  have hr₁ := congrArg (fun t : ℕ => (t : ℝ)) hi₁
  have hr₂ := congrArg (fun t : ℕ => (t : ℝ)) hi₂
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hr₁ hr₂
  rw [mul_comm K]
  apply (div_le_iff₀ hK).mp
  apply le_of_mul_le_mul_left _
    (show 0 < ((d - l : ℕ) : ℝ) + 1 by positivity)
  calc
    (((d - l : ℕ) : ℝ) + 1) *
        ((∑ ω, hmono d l (X ω) (Y ω)) / K)
        ≤ (∑ ω, hmono d (d - l) (Y ω) (X ω)) / P +
          ((d - l : ℕ) : ℝ) *
            ((∑ ω, hmono d (l - 1) (X ω) (Y ω)) / Q) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_div,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ω _
      exact hmono_pointwise hl₀ hl (hX ω) (hY ω) hP hQ hK hpow
    _ ≤ (((tri d - tri (d - l) : ℕ) : ℝ) * A +
           (tri (d - l) : ℝ) * B) +
          ((d - l : ℕ) : ℝ) *
            ((tri (l - 1) : ℝ) * A +
             ((tri d - tri (l - 1) : ℕ) : ℝ) * B) :=
      by exact add_le_add h₁' (mul_le_mul_of_nonneg_left h₂' (by positivity))
    _ = (((d - l : ℕ) : ℝ) + 1) *
          ((tri l : ℝ) * A + ((tri d - tri l : ℕ) : ℝ) * B) := by
      linear_combination (-A) * hr₁ - B * hr₂

end PrimePowerVM
end
end PPInterp

section PPRefine
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma shift_sums {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [AddGroup A]
    (τ : B → A) (f g : A → ℝ)
    (h : ∀ α, (∑ β, f (α+τ β)) ≤ ∑ β, g (α+τ β)) :
    (∑ α, f α) ≤ ∑ α, g α := by
  have he (v : A → ℝ) : ∑ α, ∑ β, v (α+τ β) = (Fintype.card B:ℝ) * ∑ α, v α := by
    rw [sum_comm]
    have hi (β : B) : ∑ α, v (α+τ β) = ∑ α, v α :=
      Equiv.sum_comp (Equiv.addRight (τ β)) v
    simp_rw [hi]
    simp
  have hh := sum_le_sum (s:=univ) (fun α _ => h α)
  rw [he,he] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Fintype.card_pos)

lemma zoom_average {K : ℝ} (hlin : Linear p l (c-a) K)
    (hR : l*(c-a) ≤ R) (hac : a ≤ c) (hcn : c ≤ n)
    (D : Packet ι d) (ψ : PolynomialFamily l) (hψ : regular p ψ) (x : ℤ)
    (α : Freq p R d) (τ : Freq p R l → Freq p R d)
    (h : ∀ β t, block p a x t → phase n D.φ t (τ β) - phase n D.φ x (τ β) =
      phase (c-a) ψ ((t-x)/(p:ℤ)^a) β) :
    (∑ β, val n D a x (α+τ β) ^ tri l) ≤
     K * ((∑ j ∈ range (p^(c-a)), ∑ β,
       val n D c (center p a x j) (α+τ β) ^ tri l) / (p:ℝ)^(c-a)) := by
  let B := zoom n D ψ α a x
  have hroot (β : Freq p R l) :
      val n D a x (α+τ β) = val (c-a) B 0 0 β / (p:ℝ)^(n-c) := by
    simpa only [B,center,Nat.cast_zero,mul_zero,add_zero,Nat.sub_self]
      using zoom_val D ψ hac hcn x α (τ β) β (h β) 0 a le_rfl hac
  have hchild (j : ℕ) (β : Freq p R l) :
      val n D c (center p a x j) (α+τ β) =
        val (c-a) B (c-a) (j:ℤ) β / (p:ℝ)^(n-c) :=
    zoom_val D ψ hac hcn x α (τ β) β (h β) j c hac le_rfl
  have hl := hlin R hR B hψ
  simp only [mass,L,center,pow_zero,one_mul,zero_add,Nat.sub_zero] at hl
  simp only [hroot,hchild,div_pow, ← sum_div]
  exact (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ ((p:ℝ)^(n-c))^tri l)).trans_eq
    (by ring)

lemma lift_bound {K : ℝ} (hlin : Linear p l (c-a) K) (hd : d < p)
    (hl₀ : 1 ≤ l) (hl : l ≤ d) (hR : d*n ≤ R)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (x y : ℤ) (hne : (x : ZMod p) ≠ (y : ZMod p))
    (D : Packet ι d) (hD : regular p D.φ)
    (F : Freq p R d → ℝ) (hf : ∀ α, 0 ≤ F α)
    (hinv : ∀ δ : Freq p R d, (∀ t : ℤ, block p b y t →
      phase n D.φ t δ = phase n D.φ y δ) → ∀ α, F (α+δ) = F α) :
    (∑ α, val n D a x α ^ tri l * F α) ≤ K *
      ((∑ j ∈ range (p^(c-a)), ∑ α, val n D c (center p a x j) α ^ tri l * F α)
      / (p:ℝ)^(c-a)) := by
  obtain ⟨ψ,hψ,τ,hτ⟩ := project_phase hd hl₀ hl hR ha hac hcn x y hne D.φ hD
  have hR' : l*(c-a) ≤ R := (Nat.mul_le_mul hl (by omega : c-a ≤ n)).trans hR
  let G (j : ℕ) (α : Freq p R d) := val n D c (center p a x j) α ^ tri l
  let g (α : Freq p R d) := K * ((∑ j ∈ range (p^(c-a)), G j α * F α) / (p:ℝ)^(c-a))
  have he : ∑ α, g α = K * ((∑ j ∈ range (p^(c-a)), ∑ α, G j α * F α) / (p:ℝ)^(c-a)) := by
    unfold g
    rw [← mul_sum, ← sum_div, sum_comm]
  refine le_trans ?_ he.le
  apply shift_sums τ
  intro α
  have hi (β : Freq p R l) : F (α+τ β) = F α :=
    hinv (τ β) ((hτ β).2 b hbc) α
  have hh := zoom_average hlin hR' hac hcn D ψ hψ x α τ (fun β => (hτ β).1)
  simp only [g,hi, ← sum_mul, ← mul_sum, ← sum_div]
  refine (mul_le_mul_of_nonneg_right hh (hf α)).trans_eq ?_
  unfold G
  rw [sum_comm (s:=range _)]
  ring

lemma local_linear {K : ℝ} (hlin : Linear p d (n-a) K)
    (hd : d < p) (hd₀ : 1 ≤ d) (hR : d*n ≤ R) (ha : 1 ≤ a) (han : a ≤ n)
    (D : Packet ι d) (hD : regular p D.φ) (x : ℤ) :
    (∑ α : Freq p R d, val n D a x α ^ tri d) ≤ K * mass p R n D a x := by
  have hne : (x : ZMod p) ≠ ((x+1:ℤ) : ZMod p) := by simp
  have he := lift_bound hlin hd hd₀ le_rfl hR ha han le_rfl
    (b:=d*n) (by simp) x (x+1) hne D hD (fun _ => 1) (by simp) (by simp)
  simpa only [mass,L,mul_one] using he

end PrimePowerVM
end
end PPRefine

section PPBill
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def bill (d l : ℕ) (A B : ℝ) := (tri l:ℝ)*A + ((tri d-tri l:ℕ):ℝ)*B

def bil (p R n l : ℕ) [Fact p.Prime] (D : Packet ι d) (a b : ℕ) (x y : ℤ) : ℝ :=
  ∑ α : Freq p R d, hmono d l (val n D a x α) (val n D b y α)

def Mixed (p d n l a b : ℕ) [Fact p.Prime] (K : ℝ) : Prop :=
  ∀ (R : ℕ), d*n ≤ R → ∀ {ι : Type} [Fintype ι] (D : Packet ι d), regular p D.φ →
    ∀ x y : ℤ, (x:ZMod p) ≠ (y:ZMod p) →
    bil p R n l D a b x y ≤ K * bill d l (mass p R n D a x) (mass p R n D b y)

lemma mass_nonneg (p R n : ℕ) [Fact p.Prime] (D : Packet ι d) (a : ℕ) (x : ℤ) :
    0 ≤ mass p R n D a x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity)

lemma mass_mean (p R : ℕ) [Fact p.Prime] (D : Packet ι d) (x : ℤ) (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), mass p R n D c (center p a x j)) / (p:ℝ)^(c-a) =
      mass p R n D a x := by
  unfold mass
  rw [← sum_div,div_div,← L_split hac hcn,← pow_add, show n-c+(c-a)=n-a by omega]

lemma mass_bill (p R : ℕ) [Fact p.Prime] (D : Packet ι d) (x : ℤ) (B : ℝ) (l : ℕ)
    (hac : a ≤ c) (hcn : c ≤ n) :
    (∑ j ∈ range (p^(c-a)), bill d l (mass p R n D c (center p a x j)) B)
      / (p:ℝ)^(c-a) = bill d l (mass p R n D a x) B := by
  have hp := (Fact.out : p.Prime).pos
  unfold bill
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, add_div, mul_div_assoc, mass_mean p R D x hac hcn, mul_div_cancel_left₀ _ (by positivity)]

lemma lift_mixed {K T : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l ≤ d)
    (ha : 1 ≤ a) (hac : a ≤ c) (hcn : c ≤ n) (hbc : l*c ≤ (d-l+1)*b)
    (hT : 0 ≤ T) (hlin : Linear p l (c-a) T) (hmix : Mixed p d n l c b K) :
    Mixed p d n l a b (T*K) := by
  intro R hR ι inst D hD x y hxy
  have h := lift_bound hlin hd hl₀ hl hR ha hac hcn hbc x y hxy D hD
    (fun α => val n D b y α ^ (tri d-tri l))
    (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _)
    (fun δ he α => by rw [flat_phase D b y α δ he])
  refine h.trans ?_
  have hout (j : ℕ) : (center p a x j : ZMod p) ≠ (y : ZMod p) := by
    simpa only [center, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow (show a ≠ 0 by omega), zero_mul, add_zero] using hxy
  have hh := sum_le_sum (s:=range (p^(c-a))) (fun j _ =>
    hmix R hR D hD _ y (hout j))
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (p:ℝ)^(c-a))) hT).trans_eq ?_
  rw [mul_div_assoc, mass_bill p R D x _ l hac hcn, mul_assoc]

lemma mixed_mono {K T : ℝ} (h : Mixed p d n l a b K) (hk : K ≤ T) :
    Mixed p d n l a b T := by
  intro R hR ι inst D hD x y hxy
  refine (h R hR D hD x y hxy).trans (mul_le_mul_of_nonneg_right hk ?_)
  unfold bill
  exact add_nonneg (mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _))
    (mul_nonneg (by positivity) (mass_nonneg _ _ _ _ _ _))

lemma mixed_combine {P Q K : ℝ} (hl₀ : 1 ≤ l) (hl : l < d)
    (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hpow : K ^ (d-l+1) = P * Q ^ (d-l))
    (h₁ : Mixed p d n (d-l) b a P) (h₂ : Mixed p d n (l-1) a b Q) :
    Mixed p d n l a b K := by
  intro R hR ι inst D hD x y hxy
  apply hmono_interp hl₀ hl (val n D a x) (val n D b y)
    (val_nonneg _ _ _ _) (val_nonneg _ _ _ _) hP hQ hK hpow
  · simpa only [bil,bill,add_comm] using h₁ R hR D hD y x hxy.symm
  · exact h₂ R hR D hD x y hxy

end PrimePowerVM
end
end PPBill

section PPGain
open Finset

namespace PrimePowerVM

noncomputable def gain (d : ℕ) (e : ℝ) : ℕ → ℕ → ℝ
  | 0, l => if l = 0 then e else 0
  | r+1, l =>
      if l = 0 then e
      else gain d e r (d-l) / (l : ℝ)
        + ((d-l : ℕ) : ℝ) / (((d-l : ℕ) : ℝ) + 1) *
            gain d e r (l-1)
        - e / (2*d)

private lemma gain_at_zero (d r : ℕ) (e : ℝ) :
    gain d e r 0 = e := by
  cases r <;> simp [gain]

private lemma gain_sum_step (n r : ℕ) (e : ℝ) :
    (∑ i ∈ range n, gain (n+1) e (r+1) (i+1)) =
      (∑ i ∈ range n, gain (n+1) e r (i+1)) +
        (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
  let F : ℕ → ℝ := gain (n+1) e r
  let U : ℕ → ℝ := fun i =>
    F (n-i) / ((i : ℝ) + 1)
  let V : ℕ → ℝ := fun i =>
    ((n-i : ℕ) : ℝ) / (((n-i : ℕ) : ℝ) + 1) * F i

  have hflip :
      (∑ i ∈ range n, U i) =
        ∑ i ∈ range n, (F (i+1) - V (i+1)) := by
    rw [← Finset.sum_range_reflect U n]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he₁ : n - (n - 1 - i) = i + 1 := by omega
    have he₂ : n - 1 - i = n - (i + 1) := by omega
    dsimp only [U, V]
    rw [he₁, he₂]
    have hden : 0 < ((n - (i+1) : ℕ) : ℝ) + 1 := by
      positivity
    field_simp <;> ring

  have hv₀ : V 0 = (n : ℝ) / ((n : ℝ) + 1) * e := by
    simp [V, F, gain_at_zero]
  have hvn : V n = 0 := by
    simp [V]
  have htel := Finset.sum_range_sub' V n
  rw [Finset.sum_sub_distrib, hv₀, hvn] at htel
  have hc :
      (n : ℝ) / ((n : ℝ) + 1) * e =
        2 * (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    field_simp <;> ring
  rw [hc] at htel

  calc
    _ = ∑ i ∈ range n,
        (U i + V i - e / (2 * ((n : ℝ) + 1))) := by
      apply sum_congr rfl
      intro i hi
      simp [gain, U, V, F, Nat.succ_sub_succ_eq_sub]
    _ = (∑ i ∈ range n, F (i+1)) +
          (n : ℝ) * (e / (2 * ((n : ℝ) + 1))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hflip, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith only [htel]
    _ = _ := rfl

lemma gain_sum (n r : ℕ) (e : ℝ) :
    (∑ i ∈ range n, gain (n+1) e r (i+1)) =
      (n : ℝ) * ((r : ℝ) * (e / (2 * ((n : ℝ) + 1)))) := by
  induction r with
  | zero =>
    simp [gain]
  | succ r ih =>
    rw [gain_sum_step, ih, Nat.cast_succ]
    ring

theorem gain_large {d : ℕ} (hd : 2 ≤ d)
    {e : ℝ} (he : 0 < e) (T : ℝ) :
    ∃ r l, 1 ≤ l ∧ l < d ∧ T < gain d e r l := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hstep : 0 < e / (2 * ((n : ℝ) + 1)) := by
      positivity
    obtain ⟨r, hr⟩ :=
      exists_nat_gt (T / (e / (2 * ((n : ℝ) + 1))))
    have hr' : T < (r : ℝ) * (e / (2 * ((n : ℝ) + 1))) :=
      (div_lt_iff₀ hstep).mp hr
    have hsum :
        (n : ℝ) * T < ∑ i ∈ range n, gain (n+1) e r (i+1) := by
      rw [gain_sum]
      exact mul_lt_mul_of_pos_left hr' hn'
    by_contra h
    have hub :
        (∑ i ∈ range n, gain (n+1) e r (i+1)) ≤ (n : ℝ) * T := by
      calc
        _ ≤ ∑ _i ∈ range n, T := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          exact le_of_not_gt fun ht =>
            h ⟨r, i+1, by omega, by omega, ht⟩
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (not_lt_of_ge hub) hsum

end PrimePowerVM
end PPGain

section PPStart
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p R n d l a b c : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [interp_tri_cast,interp_tri_cast,Nat.cast_succ]
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

lemma tri_pos (h : 1 ≤ l) : 1 ≤ tri l :=
  interp_tri_mono h

lemma mixed_start {K : ℝ} (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hK : 0 ≤ K) (h₁ : Linear p d (n-a) K) (h₂ : Linear p d (n-b) K) :
    Mixed p d n l a b K := by
  have hd1 := hl₀.trans hl.le
  have hs := interp_tri_mono hl.le
  intro R hR ι inst D hD x y _
  have hpt (α : Freq p R d) :
      hmono d l (val n D a x α) (val n D b y α) ≤
      val n D a x α ^ tri d + val n D b y α ^ tri d := by
    let X := val n D a x α
    let Y := val n D b y α
    have hx : 0 ≤ X := val_nonneg _ _ _ _ _
    have hy : 0 ≤ Y := val_nonneg _ _ _ _ _
    change X^tri l * Y^(tri d-tri l) ≤ X^tri d + Y^tri d
    rcases le_total X Y with h | h
    · apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg hy _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_left (by positivity)
    · apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (pow_nonneg hx _))
      rw [← pow_add, Nat.add_sub_of_le hs]
      exact le_add_of_nonneg_right (by positivity)
  refine (sum_le_sum (s:=univ) (fun α _ => hpt α)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (local_linear h₁ hd hd1 hR ha han D hD x)
    (local_linear h₂ hd hd1 hR hb hbn D hD y)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add
    (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by exact_mod_cast tri_pos hl₀))
    (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by
      exact_mod_cast Nat.sub_pos_of_lt (tri_strict hl)))

lemma mixed_zero {K : ℝ} (hd : d < p) (hd₀ : 1 ≤ d)
    (hb : 1 ≤ b) (hbn : b ≤ n) (hK : 0 ≤ K)
    (h₂ : Linear p d (n-b) K) : Mixed p d n 0 a b K := by
  intro R hR ι inst D hD x y _
  have hz : tri 0 = 0 := rfl
  simp only [bil,hmono,bill,hz,pow_zero,one_mul,tsub_zero,Nat.cast_zero,zero_mul,zero_add]
  exact (local_linear h₂ hd hd₀ hR hb hbn D hD y).trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mass_nonneg _ _ _ _ _ _) (by exact_mod_cast tri_pos hd₀)) hK)

def charge (p d : ℕ) (e C : ℝ) (n r l b : ℕ) :=
  C * (p:ℝ)^(e*n - gain d e r l * b)

def fee (p d : ℕ) (e : ℝ) (b : ℕ) := (p:ℝ)^(e/(2*d)*b)

lemma charge_pos (d : ℕ) (e : ℝ) {C : ℝ} (hC : 0<C) (n r l b : ℕ) :
    0 < charge p d e C n r l b := by
  have := (Fact.out : p.Prime).pos
  unfold charge
  positivity

lemma fee_pos (d : ℕ) (e : ℝ) (b : ℕ) : 0 < fee p d e b := by
  have := (Fact.out : p.Prime).pos
  unfold fee
  positivity

lemma charge_step (n r : ℕ) (e C : ℝ)
    (hl₀ : 1 ≤ l) (hl : l < d) (ha : l*a = (d-l+1)*b) :
    charge p d e C n (r+1) l b ^ (d-l+1) =
      (fee p d e b * charge p d e C n r (d-l) a) *
        (fee p d e b * charge p d e C n r (l-1) b)^(d-l) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : (l:ℝ)*a = (((d-l:ℕ):ℝ)+1)*b := by exact_mod_cast ha
  have h₀ : 0 < (l:ℝ) := by positivity
  have h₁ : 0 < ((d-l:ℕ):ℝ)+1 := by positivity
  have hu : (gain d e r (d-l) / l) * b * (((d-l:ℕ):ℝ)+1) =
      gain d e r (d-l) * a := by
    field_simp
    linear_combination (gain d e r (d-l)) * (-he)
  have hv : ((d-l:ℕ):ℝ) / (((d-l:ℕ):ℝ)+1) * gain d e r (l-1) * b *
      (((d-l:ℕ):ℝ)+1) = ((d-l:ℕ):ℝ) * gain d e r (l-1) * b := by field_simp
  have hx : (e*n-gain d e (r+1) l*b)*((d-l+1:ℕ):ℝ) =
      (e/(2*d)*b + (e*n-gain d e r (d-l)*a)) +
      (e/(2*d)*b + (e*n-gain d e r (l-1)*b))*((d-l:ℕ):ℝ) := by
    rw [gain, if_neg (show l≠0 by omega), Nat.cast_add, Nat.cast_one]
    linear_combination -hu - hv
  unfold charge fee
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, hx,
    Real.rpow_add hp, Real.rpow_mul_natCast hp.le, Real.rpow_add hp, Real.rpow_add hp,
    pow_succ C]
  ring

end PrimePowerVM
end
end PPStart

section PPPairSum
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

variable {p R n d l : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι]

lemma mixed_root_sum {K : ℝ}
    (hn : 1 ≤ n) (_hl₀ : 1 ≤ l) (hl : l < d)
    (hK : 0 ≤ K) (hM : Mixed p d n l 1 1 K)
    (hR : d * n ≤ R) (D : Packet ι d) (hD : regular p D.φ) :
    (∑ i ∈ range p, ∑ j ∈ range p,
      if i ≠ j then bil p R n l D 1 1 i j else 0) ≤
      K * ((p : ℝ) * p * tri d * mass p R n D 0 0) := by
  let m (i : ℕ) := mass p R n D 1 (i : ℤ)
  let m₀ := mass p R n D 0 0
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hm (i : ℕ) : 0 ≤ m i :=
    mass_nonneg p R n D 1 i
  have hsum : (∑ i ∈ range p, m i) = m₀ * (p : ℝ) := by
    have h := mass_mean (a := 0) (c := 1) (n := n)
      p R D 0 (by omega) hn
    have h' : (∑ i ∈ range p, m i) / (p : ℝ) = m₀ := by
      simpa only [m, m₀, center, Nat.sub_zero, pow_zero, pow_one,
        one_mul, zero_add] using h
    exact (div_eq_iff hp.ne').mp h'
  have hrow (i : ℕ) :
      (∑ j ∈ range p, bill d l (m i) (m j)) =
        (p : ℝ) * ((tri l : ℝ) * m i) +
        ((tri d - tri l : ℕ) : ℝ) * (m₀ * p) := by
    unfold bill
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, hsum]
  have hbill :
      (∑ i ∈ range p, ∑ j ∈ range p, bill d l (m i) (m j)) =
        (p : ℝ) * p * tri d * m₀ := by
    simp_rw [hrow]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum,
      sum_const, card_range, nsmul_eq_mul,
      Nat.cast_sub (interp_tri_mono hl.le)]
    ring
  calc
    (∑ i ∈ range p, ∑ j ∈ range p,
        if i ≠ j then bil p R n l D 1 1 i j else 0)
        ≤ ∑ i ∈ range p, ∑ j ∈ range p,
            K * bill d l (m i) (m j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases hij : i ≠ j
      · rw [if_pos hij]
        apply hM R hR D hD (i : ℤ) (j : ℤ)
        intro he
        rw [Int.cast_natCast, Int.cast_natCast] at he
        have hv := congrArg (fun z : ZMod p => z.val) he
        change (i : ZMod p).val = (j : ZMod p).val at hv
        rw [ZMod.val_natCast_of_lt (mem_range.mp hi),
            ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv
        exact hij hv
      · rw [if_neg hij]
        apply mul_nonneg hK
        unfold bill
        exact add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hm i))
          (mul_nonneg (Nat.cast_nonneg _) (hm j))
    _ = K * ((p : ℝ) * p * tri d * m₀) := by
      rw [← hbill, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

end PrimePowerVM
end
end PPPairSum

section PPMoment
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate Classical

noncomputable section

namespace PrimePowerMoment

abbrev Vec (A : Finset ℕ) (s : ℕ) := Fin s → ↥A

def score (A : Finset ℕ) (k s : ℕ) (x : Vec A s) : ℕ :=
  ∑ i, (x i : ℕ)^k



def wave (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)



lemma wave_continuous (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

lemma wave_orth (m : ℤ) :
    intervalIntegral (wave m) (0 : ℝ) 1 volume =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    rw [show wave 0 = fun _ => 1 by ext t; simp [wave]]
    simp
  · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      simpa only [Ne, Complex.ofReal_eq_zero] using Real.pi_ne_zero
    have hc : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero hmc
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
    have he (t : ℝ) :
        wave m t =
          Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) := by
      unfold wave
      congr 1
      push_cast
      ring
    have hi :
        intervalIntegral (wave m) (0 : ℝ) 1 volume =
          ∫ t in (0 : ℝ)..1,
            Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) :=
      intervalIntegral.integral_congr fun t _ => he t
    rw [hi, integral_exp_mul_complex hc]
    simp [hm, Complex.exp_int_mul_two_pi_mul_I]

lemma neg_wave_prod {ι : Type*}
    (T : Finset ι) (n : ι → ℕ) (t : ℝ) :
    (∏ i ∈ T, wave (-(n i : ℤ)) t) =
      wave (-((∑ i ∈ T, n i : ℕ) : ℤ)) t := by
  induction T using Finset.induction_on with
  | empty => simp [wave]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma wave_pair (a b : ℕ) (t : ℝ) :
    wave (-(a : ℤ)) t * conj (wave (-(b : ℤ)) t) =
      wave ((b : ℤ) - (a : ℤ)) t := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring



lemma square_point {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (t : ℝ) :
    ((‖∑ i, wave (-(m i : ℤ)) t‖^2 : ℝ) : ℂ) =
      ∑ z : ι × ι, wave ((m z.2 : ℤ) - (m z.1 : ℤ)) t := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact wave_pair (m i) (m j) t

lemma ofReal_cancel {x y : ℝ} (h : (x : ℂ) = (y : ℂ)) :
    x = y := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

lemma square_integral_eq {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    intervalIntegral
      (fun t : ℝ => ‖∑ i, wave (-(m i : ℤ)) t‖^2)
      (0 : ℝ) 1 volume =
    (((univ : Finset (ι × ι)).filter
      (fun z => m z.1 = m z.2)).card : ℝ) := by
  let d : ι × ι → ℤ := fun z => (m z.2 : ℤ) - (m z.1 : ℤ)
  have hi : ∀ z ∈ (univ : Finset (ι × ι)),
      IntervalIntegrable (wave (d z)) volume (0 : ℝ) 1 :=
    fun z _ => (wave_continuous (d z)).intervalIntegrable 0 1
  have hterm (z : ι × ι) :
      intervalIntegral (wave (d z)) (0 : ℝ) 1 volume =
        if m z.1 = m z.2 then (1 : ℂ) else 0 := by
    rw [wave_orth]
    have hd : d z = 0 ↔ m z.1 = m z.2 := by
      unfold d
      omega
    simp only [hd]
  apply ofReal_cancel
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_natCast]
  calc
    _ = intervalIntegral
          (fun t : ℝ => ∑ z : ι × ι, wave (d z) t)
          (0 : ℝ) 1 volume := by
      exact intervalIntegral.integral_congr fun t _ => square_point m t
    _ = ∑ z : ι × ι,
          intervalIntegral (wave (d z)) (0 : ℝ) 1 volume := by
      exact intervalIntegral.integral_finsetSum
        (f := fun z => wave (d z)) hi
    _ = _ := by
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]



end PrimePowerMoment
end
end PPMoment

section PPCollisions
open Finset
open scoped Classical

noncomputable section

namespace PrimePowerMoment

def vectorScore (A : Finset ℕ) (k s : ℕ)
    (x : Vec A s) (i : Fin k) : ℕ :=
  score A (i.val+1) s x

def fullSolutions (A : Finset ℕ) (k s : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z =>
    vectorScore A k s z.1 = vectorScore A k s z.2















end PrimePowerMoment
end
end PPCollisions

section PPResidue
open Finset
open scoped BigOperators ComplexConjugate Classical

noncomputable section

namespace PrimePowerMoment

def residueScore (A : Finset ℕ) (k s Q : ℕ) (x : Vec A s) :
    Fin k → ZMod Q :=
  fun i => (vectorScore A k s x i : ZMod Q)

def residueSolutions (A : Finset ℕ) (k s Q : ℕ) :
    Finset (Vec A s × Vec A s) :=
  univ.filter fun z =>
    residueScore A k s Q z.1 = residueScore A k s Q z.2

def residueDot {k Q : ℕ} (α v : Fin k → ZMod Q) : ZMod Q :=
  ∑ i, v i * α i

def residueSum (A : Finset ℕ) {k Q : ℕ} [NeZero Q]
    (α : Fin k → ZMod Q) : ℂ :=
  ∑ x : ↥A, ZMod.stdAddChar
    (∑ i, α i * ((x : ℕ) : ZMod Q)^(i.val+1))

private lemma stdChar_sum {ι : Type*} {Q : ℕ} [NeZero Q]
    (T : Finset ι) (f : ι → ZMod Q) :
    ZMod.stdAddChar (∑ i ∈ T, f i) =
      ∏ i ∈ T, ZMod.stdAddChar (f i) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty,
      AddChar.map_zero_eq_one]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
        AddChar.map_add_eq_mul, ih]

private lemma stdChar_conj {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (↑(ZMod.toCircle x) : ℂ) =
    (↑(ZMod.toCircle (-x)) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma residue_orth {k Q : ℕ} [NeZero Q] (v : Fin k → ZMod Q) :
    (∑ α : Fin k → ZMod Q, ZMod.stdAddChar (residueDot α v)) =
      if v = 0 then (Fintype.card (Fin k → ZMod Q) : ℂ) else 0 := by
  by_cases hv : v = 0
  · subst v
    simp [residueDot, AddChar.map_zero_eq_one]
  · rw [ite_eq_right hv]
    have hex : ∃ i : Fin k, v i ≠ 0 := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hz : (∑ a : ZMod Q, ZMod.stdAddChar (v i * a)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q hi)
    calc
      _ = ∏ j : Fin k, ∑ a : ZMod Q, ZMod.stdAddChar (v j * a) := by
        rw [Fintype.prod_sum (κ := fun _ : Fin k => ZMod Q)
          (fun j : Fin k => fun a : ZMod Q => ZMod.stdAddChar (v j * a))]
        refine Finset.sum_congr rfl fun α _ => ?_
        exact stdChar_sum univ (fun j => v j * α j)
      _ = 0 := Finset.prod_eq_zero (mem_univ i) hz

lemma residueSum_pow (A : Finset ℕ) (s : ℕ) {k Q : ℕ}
    [NeZero Q] (α : Fin k → ZMod Q) :
    residueSum A α ^ s =
      ∑ x : Vec A s, ZMod.stdAddChar
        (residueDot α (residueScore A k s Q x)) := by
  unfold residueSum
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← stdChar_sum, Finset.sum_comm]
  apply congrArg (fun z : ZMod Q => ZMod.stdAddChar z)
  unfold residueDot
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold residueScore vectorScore score
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_pow, mul_comm]

lemma residue_pair {k Q : ℕ} [NeZero Q]
    (α u v : Fin k → ZMod Q) :
    ZMod.stdAddChar (residueDot α u) *
      conj (ZMod.stdAddChar (residueDot α v)) =
      ZMod.stdAddChar (residueDot α (u-v)) := by
  rw [stdChar_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  simp only [residueDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma residue_point (A : Finset ℕ) (s : ℕ) {k Q : ℕ}
    [NeZero Q] (α : Fin k → ZMod Q) :
    ((‖residueSum A α‖^(2*s) : ℝ) : ℂ) =
      ∑ z : Vec A s × Vec A s,
        ZMod.stdAddChar (residueDot α
          (residueScore A k s Q z.1 - residueScore A k s Q z.2)) := by
  rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow,
      Complex.ofReal_pow, ← Complex.mul_conj',
      residueSum_pow, map_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  exact residue_pair α
    (residueScore A k s Q x) (residueScore A k s Q y)

theorem residueMoment_eq (A : Finset ℕ) (k s Q : ℕ) [NeZero Q] :
    (∑ α : Fin k → ZMod Q, ‖residueSum A α‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ) =
    ((residueSolutions A k s Q).card : ℝ) := by
  have hpos : 0 < (Fintype.card (Fin k → ZMod Q) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_iff hpos.ne').mpr
  apply ofReal_cancel
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp_rw [residue_point A s]
  rw [Finset.sum_comm]
  simp_rw [residue_orth, sub_eq_zero]
  unfold residueSolutions
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma fullSolutions_subset_residueSolutions
    (A : Finset ℕ) (k s Q : ℕ) :
    fullSolutions A k s ⊆ residueSolutions A k s Q := by
  intro z hz
  have he : vectorScore A k s z.1 = vectorScore A k s z.2 :=
    (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  funext i
  exact congrArg (fun n : ℕ => (n : ZMod Q)) (congrFun he i)

theorem fullSolutions_le_residueMoment
    (A : Finset ℕ) (k s Q : ℕ) [NeZero Q] :
    ((fullSolutions A k s).card : ℝ) ≤
      (∑ α : Fin k → ZMod Q,
        ‖∑ x : ↥A, ZMod.stdAddChar
          (∑ i, α i * ((x : ℕ) : ZMod Q)^(i.val+1))‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ) := by
  change ((fullSolutions A k s).card : ℝ) ≤
    (∑ α : Fin k → ZMod Q, ‖residueSum A α‖^(2*s)) /
      (Fintype.card (Fin k → ZMod Q) : ℝ)
  rw [residueMoment_eq]
  exact_mod_cast Finset.card_le_card
    (fullSolutions_subset_residueSolutions A k s Q)

end PrimePowerMoment

end
end PPResidue

section PPRoot
open Finset
open scoped BigOperators Classical

noncomputable section

namespace PrimePowerMoment

lemma coarse_split {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {r : ℕ} (hr : 1 ≤ r) :
    ‖∑ i ∈ T, F i‖ ^ (2*r) ≤
      (T.card : ℝ) ^ (2*r-1) * ∑ i ∈ T, ‖F i‖ ^ (2*r) := by
  have hn : 1 ≤ 2*r := by omega
  have h := Real.rpow_sum_le_const_mul_sum_rpow T
    (fun i => ‖F i‖) (p := ((2*r : ℕ) : ℝ))
    (by exact_mod_cast hn)
  have he : ((2*r : ℕ) : ℝ) - 1 = ((2*r-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [he] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T F) (2*r)).trans ?_
  simpa only [abs_norm, Real.rpow_natCast] using h

lemma root_split (F : ℕ → ℂ) {p s u : ℕ}
    (hp : 17 ≤ p) (_hs : 3 ≤ s) (_hu : 0 < u) (hus : u < s) :
    ‖∑ i ∈ range p, F i‖ ^ (2*s) ≤
      (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖ ^ (2*s)) +
      (p : ℝ)^(2*s+2*u) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then ‖F i‖^(2*u) * ‖F j‖^(2*(s-u)) else 0) := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (range p)
    (fun i => ‖F i‖) ⟨0, mem_range.mpr hp0⟩
  let c : ℕ → ℕ → ℝ := fun a b =>
    if a ≠ b then ‖F a‖^(2*u) * ‖F b‖^(2*(s-u)) else 0
  have hc (a b : ℕ) : 0 ≤ c a b := by
    dsimp only [c]
    split <;> positivity
  have hC : 0 ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => hc a b
  have hd : 0 ≤ (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖^(2*s)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  change ‖∑ i ∈ range p, F i‖ ^ (2*s) ≤
    (4 : ℝ)^s * (∑ i ∈ range p, ‖F i‖^(2*s)) +
    (p : ℝ)^(2*s+2*u) * (∑ a ∈ range p, ∑ b ∈ range p, c a b)
  by_cases h : ∃ i ∈ range p, i ≠ j ∧ ‖F j‖ < (p : ℝ) * ‖F i‖
  · obtain ⟨i, hi, hij, hlarge⟩ := h
    have ht : ‖∑ a ∈ range p, F a‖ ≤ (p : ℝ) * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ range p, ‖F j‖ := sum_le_sum hmax
        _ = _ := by simp
    have hpair :
        ‖F i‖^(2*u) * ‖F j‖^(2*(s-u)) ≤
          ∑ a ∈ range p, ∑ b ∈ range p, c a b := by
      calc
        _ = c i j := by simp [c, hij]
        _ ≤ ∑ b ∈ range p, c i b :=
          single_le_sum (f := c i) (fun b _ => hc i b) hj
        _ ≤ ∑ a ∈ range p, ∑ b ∈ range p, c a b :=
          single_le_sum (f := fun a => ∑ b ∈ range p, c a b)
            (fun a _ => sum_nonneg fun b _ => hc a b) hi
    refine le_trans ?_ (le_add_of_nonneg_left hd)
    calc
      _ ≤ ((p : ℝ) * ‖F j‖)^(2*s) :=
        pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (p : ℝ)^(2*s) * (‖F j‖^(2*u) * ‖F j‖^(2*(s-u))) := by
        rw [mul_pow, ← pow_add, show 2*u + 2*(s-u) = 2*s by omega]
      _ ≤ (p : ℝ)^(2*s) *
          (((p : ℝ) * ‖F i‖)^(2*u) * ‖F j‖^(2*(s-u))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hlarge.le _) (by positivity))
          (by positivity)
      _ = (p : ℝ)^(2*s+2*u) *
          (‖F i‖^(2*u) * ‖F j‖^(2*(s-u))) := by
        rw [mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)
  · have hrest :
        (p : ℝ) * (∑ a ∈ (range p).erase j, ‖F a‖) ≤
          (p : ℝ) * ‖F j‖ := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _a ∈ (range p).erase j, ‖F j‖ := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨haj, ha'⟩ := mem_erase.mp ha
          exact le_of_not_gt fun hlt => h ⟨a, ha', haj, hlt⟩
        _ ≤ ∑ _a ∈ range p, ‖F j‖ :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            (fun _ _ _ => norm_nonneg _)
        _ = _ := by simp
    have hr : (∑ a ∈ (range p).erase j, ‖F a‖) ≤ ‖F j‖ :=
      le_of_mul_le_mul_left hrest hpR
    have ht : ‖∑ a ∈ range p, F a‖ ≤ 2 * ‖F j‖ := by
      calc
        _ ≤ ∑ a ∈ range p, ‖F a‖ := norm_sum_le _ _
        _ = ‖F j‖ + ∑ a ∈ (range p).erase j, ‖F a‖ :=
          (add_sum_erase (range p) (fun a => ‖F a‖) hj).symm
        _ ≤ ‖F j‖ + ‖F j‖ := add_le_add_right hr _
        _ = _ := (two_mul _).symm
    have hsingle : ‖F j‖^(2*s) ≤ ∑ a ∈ range p, ‖F a‖^(2*s) :=
      single_le_sum (f := fun a => ‖F a‖^(2*s)) (fun _ _ => by positivity) hj
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (by positivity) hC))
    calc
      _ ≤ (2 * ‖F j‖)^(2*s) :=
        pow_le_pow_left₀ (norm_nonneg _) ht _
      _ = (4 : ℝ)^s * ‖F j‖^(2*s) := by
        rw [mul_pow, pow_mul (2 : ℝ) 2 s]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

end PrimePowerMoment
end
end PPRoot

section PPValSplit
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

variable {p R n d l : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma root_val_split (hp : 17 ≤ p) (hn : 1 ≤ n)
    (hl₀ : 1 ≤ l) (hl : l < d)
    (D : Packet ι d) (α : Freq p R d) :
    val n D 0 0 α ^ tri d ≤
      (4 : ℝ)^tri d / (p : ℝ)^tri d *
        (∑ i ∈ range p, val n D 1 (i : ℤ) α ^ tri d) +
      (p : ℝ)^(2*tri d + 2*tri l) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then
            hmono d l (val n D 1 (i : ℤ) α) (val n D 1 (j : ℤ) α)
          else 0) := by
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p : ℝ) := by
    exact_mod_cast (show 1 ≤ p by omega)
  have hs : 3 ≤ tri d :=
    show tri 2 ≤ tri d from interp_tri_mono (by omega)
  have hu : tri l < tri d := tri_strict hl
  let q : ℝ := (p : ℝ)^(n-1)
  let F : ℕ → ℂ := fun i => amp n D 1 (i : ℤ) α
  let X : ℕ → ℝ := fun i => val n D 1 (i : ℤ) α
  let A : ℝ := ∑ i ∈ range p, X i ^ tri d
  let M : ℝ := ∑ i ∈ range p, ∑ j ∈ range p,
    if i ≠ j then hmono d l (X i) (X j) else 0
  have hq : 0 < q := pow_pos hp0 _
  have hpn : (p : ℝ)^n = q * (p : ℝ) := by
    dsimp only [q]
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hsplit : amp n D 0 0 α = ∑ i ∈ range p, F i := by
    simpa [F, center] using
      amp_split n D (show 0 ≤ (1 : ℕ) by omega) 0 α
  have hpow (i r : ℕ) : ‖F i‖^(2*r) = q^r * X i^r := by
    have h0 : q * X i = ‖F i‖^2 := by
      change q * (‖F i‖^2 / q) = ‖F i‖^2
      rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    rw [pow_mul, ← mul_pow, h0]
  have hA :
      (∑ i ∈ range p, ‖F i‖^(2*tri d)) = q^tri d * A := by
    dsimp only [A]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => hpow i (tri d)
  have hM :
      (∑ i ∈ range p, ∑ j ∈ range p,
        if i ≠ j then ‖F i‖^(2*tri l) * ‖F j‖^(2*(tri d-tri l))
        else 0) = q^tri d * M := by
    dsimp only [M]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij, hpow, hpow, hmono]
      have hqpow : q^tri d = q^tri l * q^(tri d-tri l) := by
        rw [← pow_add, Nat.add_sub_of_le hu.le]
      rw [hqpow]
      ring
    · simp [hij]
  have hm : 0 ≤ M := by
    have hx (i : ℕ) : 0 ≤ X i := val_nonneg _ _ _ _ _
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (pow_nonneg (hx i) _) (pow_nonneg (hx j) _)
    · exact le_rfl
  have hroot := PrimePowerMoment.root_split F hp hs (tri_pos hl₀) hu
  rw [← hsplit, hA, hM] at hroot
  have hv : val n D 0 0 α ^ tri d =
      ‖amp n D 0 0 α‖^(2*tri d) / (q^tri d * (p : ℝ)^tri d) := by
    rw [val, Nat.sub_zero, div_pow, ← pow_mul, hpn, mul_pow]
  change val n D 0 0 α ^ tri d ≤
    (4 : ℝ)^tri d / (p : ℝ)^tri d * A +
    (p : ℝ)^(2*tri d + 2*tri l) * M
  rw [hv]
  calc
    _ ≤ (4 : ℝ)^tri d / (p : ℝ)^tri d * A +
        (p : ℝ)^(2*tri d + 2*tri l) / (p : ℝ)^tri d * M := by
      apply (div_le_iff₀ (mul_pos (pow_pos hq _) (pow_pos hp0 _))).mpr
      refine hroot.trans_eq ?_
      field_simp
      <;> ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (one_le_pow₀ hp1)) hm)

lemma root_val_sum_split (p R : ℕ) [Fact p.Prime]
    (hp : 17 ≤ p) (hn : 1 ≤ n)
    (hl₀ : 1 ≤ l) (hl : l < d) (D : Packet ι d) :
    (∑ α : Freq p R d, val n D 0 0 α ^ tri d) ≤
      (4 : ℝ)^tri d / (p : ℝ)^tri d *
        (∑ i ∈ range p, ∑ α : Freq p R d,
          val n D 1 (i : ℤ) α ^ tri d) +
      (p : ℝ)^(2*tri d + 2*tri l) *
        (∑ i ∈ range p, ∑ j ∈ range p,
          if i ≠ j then bil p R n l D 1 1 (i : ℤ) (j : ℤ) else 0) := by
  refine (sum_le_sum (s := univ)
    (fun (α : Freq p R d) _ => root_val_split hp hn hl₀ hl D α)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine congrArg₂ (· + ·)
    (congrArg ((4 : ℝ)^tri d / (p : ℝ)^tri d * ·) Finset.sum_comm)
    (congrArg ((p : ℝ)^(2*tri d + 2*tri l) * ·) ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j <;> simp [hij, bil]


end PrimePowerVM
end
end PPValSplit

section PPCoarse
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM
variable {p R n d l a b c r : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma coarse_at (D : Packet ι d) (x : ℤ) (α : Freq p R d)
    (hr : 1 ≤ r) (hac : a ≤ c) (hcn : c ≤ n) :
    val n D a x α ^ r ≤ (p:ℝ)^((c-a)*r) *
      ((∑ j ∈ range (p^(c-a)), val n D c (center p a x j) α ^ r) / (p:ℝ)^(c-a)) := by
  have hp := (Fact.out : p.Prime).pos
  have hc := PrimePowerMoment.coarse_split (range (p^(c-a)))
    (fun j => amp n D c (center p a x j) α) hr
  simp only [card_range, Nat.cast_pow, ← amp_split n D hac x α, pow_mul _ 2 r] at hc
  have hd : (p:ℝ)^(n-a) = (p:ℝ)^(c-a)*(p:ℝ)^(n-c) := by
    rw [← pow_add, show c-a+(n-c)=n-a by omega]
  simp only [val,div_pow,← sum_div,hd]
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ ((p:ℝ)^(c-a)*(p:ℝ)^(n-c))^r)).trans_eq ?_
  rw [pow_mul (p:ℝ) (c-a), mul_pow]
  have hh : ((p:ℝ)^(c-a))^(2*r-1) * (p:ℝ)^(c-a) = ((p:ℝ)^(c-a))^r * ((p:ℝ)^(c-a))^r := by
    rw [← pow_succ, ← pow_add, show 2*r-1+1=r+r by omega]
  field_simp
  linear_combination (∑ j ∈ range (p^(c-a)), (‖amp n D c (center p a x j) α‖^2)^r) * hh

lemma coarse_avg {Ω : Type} [Fintype Ω] (V F : Ω → ℝ) (W : ℕ → Ω → ℝ)
    (bill' : ℕ → ℝ) (q B K : ℝ) (m : ℕ) (hF : ∀ α, 0 ≤ F α) (hq : 0 ≤ q)
    (hV : ∀ α, V α ≤ q * ((∑ j ∈ range m, W j α) / m))
    (hB : (∑ j ∈ range m, bill' j) / m = B)
    (hW : ∀ j, (∑ α, W j α * F α) ≤ K * bill' j) :
    (∑ α, V α * F α) ≤ q * K * B := by
  refine (sum_le_sum (s:=univ) (fun α _ => mul_le_mul_of_nonneg_right (hV α) (hF α))).trans ?_
  simp only [mul_assoc,div_mul_eq_mul_div, sum_mul, ← mul_sum, ← sum_div]
  rw [sum_comm]
  have hh := sum_le_sum (s:=range m) (fun j _ => hW j)
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) hq).trans_eq ?_
  rw [mul_div_assoc,hB]

lemma coarse_first {K : ℝ} (ha : 1 ≤ a) (hc : a ≤ c) (hcn : c ≤ n) (hl : 1 ≤ l)
    (h : Mixed p d n l c b K) :
    Mixed p d n l a b ((p:ℝ)^((c-a)*tri l)*K) := by
  intro R hR ι inst D hD x y hxy
  refine coarse_avg (fun α : Freq p R d => val n D a x α ^ tri l)
    (fun α => val n D b y α ^ (tri d-tri l))
    (fun j α => val n D c (center p a x j) α ^ tri l)
    (fun j => bill d l (mass p R n D c (center p a x j)) (mass p R n D b y))
    _ _ K (p^(c-a)) (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity) ?_ ?_ ?_
  · intro α
    rw [Nat.cast_pow]
    exact coarse_at D x α (tri_pos hl) hc hcn
  · rw [Nat.cast_pow]
    exact mass_bill p R D x _ l hc hcn
  · intro j
    exact h R hR D hD _ y (by simpa only [center, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow (show a ≠ 0 by omega), zero_mul, add_zero] using hxy)

lemma coarse_second {K : ℝ} (hb : 1 ≤ b) (hc : b ≤ c) (hcn : c ≤ n) (hl : l < d)
    (h : Mixed p d n l a c K) :
    Mixed p d n l a b ((p:ℝ)^((c-b)*(tri d-tri l))*K) := by
  intro R hR ι inst D hD x y hxy
  have hp := (Fact.out : p.Prime).pos
  unfold bil hmono
  simp_rw [mul_comm (val n D a x _ ^ tri l)]
  refine coarse_avg (fun α : Freq p R d => val n D b y α ^ (tri d-tri l))
    (fun α => val n D a x α ^ tri l)
    (fun j α => val n D c (center p b y j) α ^ (tri d-tri l))
    (fun j => bill d l (mass p R n D a x) (mass p R n D c (center p b y j)))
    _ _ K (p^(c-b)) (fun α => pow_nonneg (val_nonneg _ _ _ _ _) _) (by positivity) ?_ ?_ ?_
  · intro α
    rw [Nat.cast_pow]
    exact coarse_at D y α (Nat.sub_pos_of_lt (tri_strict hl)) hc hcn
  · unfold bill
    rw [Nat.cast_pow,sum_add_distrib, sum_const, ← mul_sum, card_range, nsmul_eq_mul,
      Nat.cast_pow, add_div, mul_div_assoc ((tri d-tri l:ℕ):ℝ),
      mass_mean p R D y hc hcn, mul_div_cancel_left₀ _ (by positivity)]
  · intro j
    have hne : (x:ZMod p) ≠ (center p b y j:ZMod p) := by
      simpa only [center, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow (show b ≠ 0 by omega), zero_mul, add_zero] using hxy
    simpa only [bil,hmono,mul_comm] using h R hR D hD _ _ hne

end PrimePowerVM
end
end PPCoarse

section PPDepth
namespace PrimePowerVM

private lemma depth_factor {d r b q : ℕ}
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hq : q ∣ d.factorial) :
    q * d.factorial ^ r ∣ b := by
  rw [pow_succ'] at hb
  exact (Nat.mul_dvd_mul hq (dvd_refl (d.factorial ^ r))).trans hb

lemma depth_initial {d l r b : ℕ}
    (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b) :
    ∃ a : ℕ, l * a = (d - l + 1) * b := by
  obtain ⟨m, hm⟩ :=
    depth_factor hb (Nat.dvd_factorial hl₀ hl.le)
  refine ⟨d.factorial ^ r * ((d - l + 1) * m), ?_⟩
  rw [hm]
  ring

lemma depth_cross_dvd {d l r a b : ℕ}
    (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b) :
    (d - l) * d.factorial ^ r ∣ a := by
  have hf : l * (d - l) ∣ d.factorial := by
    have h₁ : l ∣ l.factorial :=
      Nat.dvd_factorial hl₀ le_rfl
    have h₂ : d - l ∣ (d - l).factorial :=
      Nat.dvd_factorial (Nat.sub_pos_of_lt hl) le_rfl
    exact (Nat.mul_dvd_mul h₁ h₂).trans
      (Nat.factorial_mul_factorial_dvd_factorial hl.le)
  obtain ⟨m, hm⟩ := depth_factor hb hf
  refine ⟨(d - l + 1) * m, ?_⟩
  apply Nat.mul_left_cancel (show 0 < l from hl₀)
  rw [hab, hm]
  ring

lemma depth_bounds {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb₀ : 1 ≤ b)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hn : d ^ (r + 2) * b ≤ n) :
    1 ≤ a ∧
    d.factorial ^ r ∣ a ∧
    d.factorial ^ r ∣ b ∧
    a ≤ d * b ∧
    b ≤ d * a ∧
    d ^ (r + 1) * a ≤ n ∧
    d ^ (r + 1) * b ≤ n := by
  have ha' := depth_cross_dvd hl₀ hl hb hab
  have ha : d.factorial ^ r ∣ a :=
    (Nat.dvd_mul_left _ _).trans ha'
  have hb' : d.factorial ^ r ∣ b := by
    apply dvd_trans _ hb
    rw [pow_succ]
    exact Nat.dvd_mul_right _ _
  have hab' : a ≤ d * b := by
    calc
      a ≤ l * a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d - l + 1) * b := hab
      _ ≤ d * b := Nat.mul_le_mul_right b (by omega)
  have hba' : b ≤ d * a := by
    calc
      b ≤ (d - l + 1) * b :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = l * a := hab.symm
      _ ≤ d * a := Nat.mul_le_mul_right a hl.le
  have ha₀ : 1 ≤ a := by
    by_contra h
    have hz : a = 0 := by omega
    rw [hz, mul_zero] at hba'
    omega
  have hbnd (x : ℕ) (hx : x ≤ d * b) :
      d ^ (r + 1) * x ≤ n := by
    calc
      d ^ (r + 1) * x ≤ d ^ (r + 1) * (d * b) :=
        Nat.mul_le_mul_left _ hx
      _ = d ^ (r + 2) * b := by
        rw [show r + 2 = (r + 1) + 1 by omega,
          pow_succ d (r + 1), mul_assoc]
      _ ≤ n := hn
  exact ⟨ha₀, ha, hb', hab', hba', hbnd a hab',
    hbnd b (Nat.le_mul_of_pos_left _ (by omega))⟩

lemma depth_small {d r x n : ℕ}
    (hd : 2 ≤ d) (hx : d ^ (r + 1) * x ≤ n) :
    d * x ≤ n := by
  calc
    d * x ≤ d ^ r * (d * x) :=
      Nat.le_mul_of_pos_left _ (pow_pos (show 0 < d by omega) r)
    _ = d ^ (r + 1) * x := by rw [pow_succ, mul_assoc]
    _ ≤ n := hx

lemma depth_shift {d n q t x y m : ℕ}
    (hq : 0 < q) (ht : t ≤ d)
    (hdiv : q * m ∣ x)
    (hlo : q * y ≤ t * x)
    (hx : d * x ≤ n) :
    ∃ z : ℕ, y ≤ z ∧ z ≤ n ∧ q * z = t * x ∧
      z ≤ d * x ∧ m ∣ z := by
  obtain ⟨w, hw⟩ := hdiv
  let z := m * (t * w)
  have hz : q * z = t * x := by
    unfold z
    rw [hw]
    ring
  have hlow : y ≤ z :=
    Nat.le_of_mul_le_mul_left (hlo.trans_eq hz.symm) hq
  have hu : z ≤ d * x := by
    calc
      z ≤ q * z := Nat.le_mul_of_pos_left _ hq
      _ = t * x := hz
      _ ≤ d * x := Nat.mul_le_mul_right x ht
  exact ⟨z, hlow, hu.trans hx, hz, hu, ⟨t * w, rfl⟩⟩

lemma depth_swap {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hna : d ^ (r + 1) * a ≤ n) :
    ∃ c : ℕ, b ≤ c ∧ c ≤ n ∧
      (d - l) * c = (l + 1) * a ∧ c ≤ d * a := by
  have hdiv := depth_cross_dvd hl₀ hl hb hab
  have hlo : (d - l) * b ≤ (l + 1) * a := by
    calc
      (d - l) * b ≤ (d - l + 1) * b :=
        Nat.mul_le_mul_right b (by omega)
      _ = l * a := hab.symm
      _ ≤ (l + 1) * a := Nat.mul_le_mul_right a (by omega)
  obtain ⟨c, hbc, hcn, hce, hcu, _⟩ :=
    depth_shift (Nat.sub_pos_of_lt hl)
      (show l + 1 ≤ d by omega)
      hdiv hlo (depth_small hd hna)
  exact ⟨c, hbc, hcn, hce, hcu⟩

lemma depth_lower {d l r a b n : ℕ}
    (hd : 2 ≤ d) (hl₁ : 1 < l) (hl : l < d)
    (hb : d.factorial ^ (r + 1) ∣ b)
    (hab : l * a = (d - l + 1) * b)
    (hnb : d ^ (r + 1) * b ≤ n) :
    ∃ c' : ℕ, a ≤ c' ∧ c' ≤ n ∧
      (l - 1) * c' = (d - l + 2) * b ∧ c' ≤ d * b := by
  have hdiv : (l - 1) * d.factorial ^ r ∣ b :=
    depth_factor hb
      (Nat.dvd_factorial (show 0 < l - 1 by omega)
        (show l - 1 ≤ d by omega))
  have hlo : (l - 1) * a ≤ (d - l + 2) * b := by
    calc
      (l - 1) * a ≤ l * a :=
        Nat.mul_le_mul_right a (by omega)
      _ = (d - l + 1) * b := hab
      _ ≤ (d - l + 2) * b := Nat.mul_le_mul_right b (by omega)
  obtain ⟨c', hac, hcn, hce, hcu, _⟩ :=
    depth_shift (show 0 < l - 1 by omega)
      (show d - l + 2 ≤ d by omega)
      hdiv hlo (depth_small hd hnb)
  exact ⟨c', hac, hcn, hce, hcu⟩

end PrimePowerVM
end PPDepth

section PPAbsorb
open Finset Filter
open scoped Classical

noncomputable section
namespace PrimePowerVM

lemma linear_mono {p d n : ℕ} [Fact p.Prime] {K T : ℝ}
    (h : Linear p d n K) (hk : K ≤ T) :
    Linear p d n T := by
  intro R hR ι inst D hD
  exact (h R hR D hD).trans
    (mul_le_mul_of_nonneg_right hk (mass_nonneg p R n D 0 0))

lemma absorb_lower_dimensions {p d : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) {e : ℝ} (he : 0 < e)
    (hD : ∀ i : ℕ, 1 ≤ i → i < d → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Linear p i n (C * (p : ℝ)^(ε * (n : ℝ)))) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b →
        Linear p i t ((p : ℝ)^(e / (2 * (d : ℝ)) * (b : ℝ))) := by
  have hp : 1 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hd0 : 0 < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  let a : ℝ := e / (2 * (d : ℝ))
  let δ : ℝ := (a / 2) / ((d : ℝ) * (d : ℝ))
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδmul : δ * ((d : ℝ) * (d : ℝ)) = a / 2 := by
    dsimp only [δ]
    exact div_mul_cancel₀ _ (by positivity)
  have hg : 1 < (p : ℝ)^(a / 2) :=
    Real.one_lt_rpow hp (half_pos ha)
  have hall :
      ∀ᶠ b : ℕ in atTop, ∀ i ∈ Finset.Ico 1 d,
        ∀ t : ℕ, t ≤ d*d*b →
          Linear p i t ((p : ℝ)^(a * (b : ℝ))) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨hi1, hid⟩ := Finset.mem_Ico.mp hi
    obtain ⟨C, _, hC⟩ := hD i hi1 hid δ hδ
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hg
    filter_upwards [eventually_ge_atTop m] with b hb
    intro t ht
    have hc : C ≤ (p : ℝ)^(a / 2 * (b : ℝ)) := by
      rw [Real.rpow_mul_natCast hp0.le]
      exact hm.le.trans (pow_le_pow_right₀ hg.le hb)
    have ht' : (t : ℝ) ≤ (d : ℝ) * (d : ℝ) * (b : ℝ) := by
      exact_mod_cast ht
    have hδt : δ * (t : ℝ) ≤ a / 2 * (b : ℝ) := by
      calc
        _ ≤ δ * ((d : ℝ) * (d : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left ht' hδ.le
        _ = _ := by rw [← mul_assoc, hδmul]
    apply linear_mono (hC t)
    calc
      C * (p : ℝ)^(δ * (t : ℝ)) ≤
          (p : ℝ)^(a / 2 * (b : ℝ)) * (p : ℝ)^(δ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (p : ℝ)^(a / 2 * (b : ℝ) + δ * (t : ℝ)) :=
        (Real.rpow_add hp0 _ _).symm
      _ ≤ (p : ℝ)^(a * (b : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hp.le
        linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro b hb i t hi hid ht
  exact hB b ((le_max_right 1 B).trans hb) i
    (Finset.mem_Ico.mpr ⟨hi, hid⟩) t ht


end PrimePowerVM
end
end PPAbsorb

section PPIter
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p n d B : ℕ} [Fact p.Prime] {e C : ℝ}

def Lower (p d B : ℕ) [Fact p.Prime] (e : ℝ) : Prop :=
  ∀ b : ℕ, B ≤ b → ∀ i t : ℕ, 1 ≤ i → i < d → t ≤ d*d*b → Linear p i t (fee p d e b)

def Smaller (p d n : ℕ) [Fact p.Prime] (e C : ℝ) : Prop :=
  ∀ t < n, Linear p d t (C * (p:ℝ)^(e*t))

lemma smaller_le (hs : Smaller p d n e C) (he : 0 < e) (hC : 0 < C)
    {a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Linear p d (n-a) (C * (p:ℝ)^(e*n)) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  apply linear_mono (hs _ (by omega : n-a < n))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le n a) he.le)) hC.le

lemma zero_bill (hs : Smaller p d n e C) (he : 0 < e) (hC : 0 < C)
    (hd : d < p) (hd₀ : 2 ≤ d) (r a : ℕ) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    Mixed p d n 0 a b (fee p d e b * charge p d e C n r 0 b) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hf : 1 ≤ fee p d e b :=
    Real.one_le_rpow hp (by positivity)
  have hz : gain d e r 0 = e := by cases r <;> simp [gain]
  have heq : charge p d e C n r 0 b = C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by
    rw [charge,hz,Nat.cast_sub hbn,mul_sub]
  rw [heq]
  have hpos : 0 ≤ C * (p:ℝ)^(e*((n-b:ℕ):ℝ)) := by positivity
  exact mixed_mono (mixed_zero hd (by omega) hb hbn hpos (hs _ (by omega)))
    (le_mul_of_one_le_left hpos hf)

theorem iterate (hd : d < p) (hd₀ : 2 ≤ d) (he : 0 < e) (hC : 0 < C)
    (hB : 1 ≤ B) (hlow : Lower p d B e) (hs : Smaller p d n e C)
    (r l a b : ℕ) (hl₀ : 1 ≤ l) (hl : l < d)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^r ∣ b)
    (hab : l*a=(d-l+1)*b) (hn : d^(r+1)*b ≤ n) :
    Mixed p d n l a b (charge p d e C n r l b) := by
  have hpos : 0 < d := by omega
  have hp := (Fact.out : p.Prime).pos
  induction r generalizing l a b with
  | zero =>
    have hb₀ : 1 ≤ b := by simpa using (Nat.mul_le_mul_left (d^0) hB).trans hb
    rw [pow_one] at hn
    have ha : 1 ≤ a := by
      by_contra h
      rw [show a = 0 by omega, mul_zero] at hab
      exact (Nat.mul_pos (by omega : 0 < d-l+1) hb₀).ne' hab.symm
    have han : a ≤ n := calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = (d-l+1)*b := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := hn
    have hbn := (Nat.le_mul_of_pos_left b hpos).trans hn
    rw [charge,gain,if_neg (by omega : l ≠ 0),zero_mul,sub_zero]
    exact mixed_start hd hl₀ hl ha han hb₀ hbn (by positivity)
      (smaller_le hs he hC ha han) (smaller_le hs he hC hb₀ hbn)
  | succ r ih =>
    have hBb : B ≤ b := (Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb
    have hb₀ := hB.trans hBb
    obtain ⟨ha,hda,hdb,hab',hba',hna,hnb⟩ :=
      depth_bounds hd₀ hl₀ hl hb₀ hdiv hab hn
    have hb' : d^r*B ≤ b :=
      (Nat.mul_le_mul_right B (Nat.pow_le_pow_right hpos (Nat.le_succ r))).trans hb
    have ha' : d^r*B ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      rw [← mul_assoc, ← pow_succ']
      exact hb.trans hba'
    have hsmall (i t : ℕ) (hi : 1 ≤ i) (hid : i < d) (ht : t ≤ d*d*b) :=
      hlow b hBb i t hi hid ht
    have hfee : 0 < fee p d e b := fee_pos d e b
    refine mixed_combine hl₀ hl
      (mul_pos hfee (charge_pos d e hC n r (d-l) a))
      (mul_pos hfee (charge_pos d e hC n r (l-1) b))
      (charge_pos d e hC n (r+1) l b) (charge_step n r e C hl₀ hl hab) ?_ ?_
    · obtain ⟨c,hbc,hcn,hce,hcu⟩ := depth_swap hd₀ hl₀ hl hdiv hab hna
      rw [show l+1 = d-(d-l)+1 by omega] at hce
      have hc : c-b ≤ d*d*b :=
        (Nat.sub_le _ _).trans (hcu.trans ((Nat.mul_le_mul_left d hab').trans_eq (mul_assoc _ _ _).symm))
      refine lift_mixed hd (by omega) (by omega) hb₀ hbc hcn hce.le hfee.le
        (hsmall _ _ (by omega) (by omega) hc) ?_
      exact ih (d-l) c a (by omega) (by omega) ha' hda hce hna
    · by_cases h : 1 < l
      · obtain ⟨c,hac,hcn,hce,hcu⟩ := depth_lower hd₀ h hl hdiv hab hnb
        rw [show d-l+2 = d-(l-1)+1 by omega] at hce
        have hc : c-a ≤ d*d*b :=
          (Nat.sub_le _ _).trans (hcu.trans (Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left _ hpos)))
        refine lift_mixed hd (by omega) (by omega) ha hac hcn hce.le hfee.le
          (hsmall _ _ (by omega) (by omega) hc) ?_
        exact ih (l-1) c b (by omega) (by omega) hb' hdb hce hnb
      · rw [show l-1 = 0 by omega]
        exact zero_bill hs he hC hd hd₀ r a hb₀
          ((Nat.le_mul_of_pos_left _ (pow_pos hpos _)).trans hnb)

end PrimePowerVM
end
end PPIter

section PPAssemble
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

variable {p d l b n B r : ℕ} [Fact p.Prime] {K C e : ℝ}

lemma root_step (hp : 17 ≤ p) (hd : d < p) (hl₀ : 1 ≤ l) (hl : l < d)
    (hn : 1 ≤ n) (hb : 5*tri d+4 ≤ b) (hK : 0 < K)
    (hlin : Linear p d (n-1) K) (hmix : Mixed p d n l 1 1 (K/(p:ℝ)^b)) :
    Linear p d n K := by
  intro R hR ι _ D hD
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 3 ≤ tri d := show tri 2 ≤ tri d from interp_tri_mono (by omega)
  let M := mass p R n D 0 0
  have hm : 0 ≤ M := mass_nonneg _ _ _ _ _ _
  have hsum : (∑ i ∈ range p, mass p R n D 1 (i:ℤ)) = M * (p:ℝ) := by
    apply (div_eq_iff hp₀.ne').mp
    simpa [center,M] using mass_mean (a:=0) (c:=1) p R D 0 (by decide) hn
  have hdiag := sum_le_sum (s:=range p) (fun i _ =>
    local_linear hlin hd (by omega) hR (by decide : 1 ≤ 1) hn D hD (i:ℤ))
  rw [← mul_sum, hsum] at hdiag
  have hoff := mixed_root_sum hn hl₀ hl (by positivity) hmix hR D hD
  refine (root_val_sum_split p R hp hn hl₀ hl D).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
    (mul_le_mul_of_nonneg_left hoff (by positivity))).trans ?_
  have ha := mul_le_mul_of_nonneg_right (scalar_four hp hs) (mul_nonneg hK.le hm)
  have hc := mul_le_mul_of_nonneg_right (scalar_tail hp (tri_strict hl) hb) (mul_nonneg hK.le hm)
  dsimp only [M] at *
  linear_combination ha + hc

lemma small_mixed (hp : 17 ≤ p) (hd : d < p) (hd₀ : 2 ≤ d)
    (he : 0 < e) (hC : 0 < C) (hB : 1 ≤ B)
    (hlow : Lower p d B e) (hs : Smaller p d n e C)
    (hl₀ : 1 ≤ l) (hl : l < d) (hg : (d:ℝ) * tri d + 1 < gain d e r l)
    (hb : d^r * B ≤ b) (hdiv : d.factorial^(r+1) ∣ b) (hn : d^(r+1)*b ≤ n) :
    Mixed p d n l 1 1 (C * (p:ℝ)^(e*n)/(p:ℝ)^b) := by
  obtain ⟨a,hab⟩ := depth_initial hl₀ hl hdiv
  have hpos : 0 < d := by omega
  have hb₀ : 1 ≤ b := hB.trans ((Nat.le_mul_of_pos_left B (pow_pos hpos _)).trans hb)
  have ha₀ : 1 ≤ a := by
    have ht : 0 < l*a := by rw [hab]; exact Nat.mul_pos (by omega) hb₀
    exact Nat.pos_of_mul_pos_left ht
  have had : a ≤ d*b :=
    calc
      a ≤ l*a := Nat.le_mul_of_pos_left _ hl₀
      _ = _ := hab
      _ ≤ d*b := Nat.mul_le_mul_right _ (by omega)
  have hbn := depth_small hd₀ hn
  have hdb := dvd_trans (pow_dvd_pow d.factorial (Nat.le_succ r)) hdiv
  have H := iterate hd hd₀ he hC hB hlow hs r l a b hl₀ hl hb hdb hab hn
  have H' := coarse_second le_rfl hb₀ ((Nat.le_mul_of_pos_left b hpos).trans hbn) hl H
  refine mixed_mono (coarse_first le_rfl ha₀ (had.trans hbn) hl₀ H') ?_
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc := mul_le_mul_of_nonneg_right
    (scalar_gain hp hd₀ had (interp_tri_mono hl.le) hg.le)
    (by positivity : 0 ≤ C*(p:ℝ)^(e*n))
  rw [charge, sub_eq_add_neg, ← neg_mul, Real.rpow_add hp₀]
  convert hc using 1 <;> ring

end PrimePowerVM
end
end PPAssemble

section PPCrude
open Finset
open scoped Classical

noncomputable section
namespace PrimePowerVM

lemma crude_linear {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (n : ℕ) :
    Linear p d n (((p : ℝ)^n)^tri d) := by
  intro R _ ι inst D _
  have ht : 1 ≤ tri d := by
    unfold tri
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < (p : ℝ)^n := by positivity
  have h (α : Freq p R d) :
      val n D 0 0 α ^ tri d ≤
        ((p : ℝ)^n)^tri d *
          ((∑ j ∈ range (p^n),
            val n D n (center p 0 0 j) α ^ tri d) / (p : ℝ)^n) := by
    have hs : amp n D 0 0 α =
        ∑ j ∈ range (p^n), amp n D n (center p 0 0 j) α := by
      simpa only [Nat.sub_zero] using amp_split n D (Nat.zero_le n) 0 α
    have hc := PrimePowerMoment.coarse_split (range (p^n))
      (fun j => amp n D n (center p 0 0 j) α) ht
    simp only [card_range, Nat.cast_pow, ← hs, pow_mul _ 2 (tri d)] at hc
    simp only [val, Nat.sub_zero, Nat.sub_self, pow_zero, div_one, div_pow]
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hq _) hq]
    refine (mul_le_mul_of_nonneg_right hc hq.le).trans_eq ?_
    rw [mul_right_comm, ← pow_succ,
      show 2 * tri d - 1 + 1 = 2 * tri d by omega, two_mul, pow_add]
    ring
  refine (sum_le_sum (s := univ) (fun α _ => h α)).trans_eq ?_
  rw [← mul_sum, ← sum_div, Finset.sum_comm]
  simp only [mass, L, Nat.sub_zero]


end PrimePowerVM
end
end PPCrude

section PPBase
open Finset Polynomial
open scoped Classical

noncomputable section

namespace PrimePowerVM

lemma regular_one_lift {p : ℕ} (hp : p.Prime)
    {φ : PolynomialFamily 1} (hφ : regular p φ) :
    ∃ (v : ℤ) (G : Polynomial ℤ), ¬ (p : ℤ) ∣ v ∧
      φ 0 = C v * X + C (p : ℤ) * G := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu, hmap⟩ := hφ
  let v : ℤ := (u.val : ℤ)
  have hv : (v : ZMod p) = u := by
    simp [v]
  have hv' : ¬ (p : ℤ) ∣ v := by
    intro hd
    exact hu (hv.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr hd))
  have hlin : (φ 0).map (Int.castRingHom (ZMod p)) = C u * X := by
    simpa using hmap 0
  have hzero :
      (φ 0 - C v * X).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, hlin]
    have hv'' : (Int.castRingHom (ZMod p)) v = u := hv
    rw [hv'', sub_self]
  have hd : C (p : ℤ) ∣ φ 0 - C v * X := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have he := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) hzero
    change ((φ 0 - C v * X).map (Int.castRingHom (ZMod p))).coeff i =
      (0 : Polynomial (ZMod p)).coeff i at he
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at he
    exact he
  obtain ⟨G, hG⟩ := hd
  exact ⟨v, G, hv', (sub_eq_iff_eq_add.mp hG).trans (add_comm _ _)⟩

lemma regular_one_diff_dvd {p : ℕ} (hp : p.Prime)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (n : ℕ) (t t' : ℤ) :
    (p : ℤ)^n ∣ (φ 0).eval t - (φ 0).eval t' ↔
      (p : ℤ)^n ∣ t - t' := by
  obtain ⟨v, G, hv, hG⟩ := regular_one_lift hp hφ
  obtain ⟨w, hw⟩ := Polynomial.sub_dvd_eval_sub t t' G
  have hc : IsCoprime (p : ℤ) (v + (p : ℤ)*w) := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    intro hd
    apply hv
    simpa using dvd_sub hd (dvd_mul_right (p : ℤ) w)
  have hcn : IsCoprime ((p : ℤ)^n) (v + (p : ℤ)*w) := hc.pow_left
  have he :
      (φ 0).eval t - (φ 0).eval t' =
        (t - t') * (v + (p : ℤ)*w) := by
    rw [hG]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    calc
      _ = v * (t - t') + (p : ℤ) * (G.eval t - G.eval t') := by ring
      _ = _ := by rw [hw]; ring
  rw [he]
  exact ⟨hcn.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

lemma scaled_int_zero_iff {p R n : ℕ} (hp : p.Prime) (hn : n ≤ R)
    (z : ℤ) :
    (z : RingP p R) * (p : RingP p R)^(R-n) = 0 ↔
      (p : ℤ)^n ∣ z := by
  have he :
      ((z * (p : ℤ)^(R-n) : ℤ) : ZMod (p^R)) =
        (z : RingP p R) * (p : RingP p R)^(R-n) := by
    simp
  have hpow : (p : ℤ)^R = (p : ℤ)^n * (p : ℤ)^(R-n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← he, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, hpow]
  exact mul_dvd_mul_iff_right (pow_ne_zero _ hp0)

lemma regular_one_scaled_iff {p R n : ℕ}
    (hp : p.Prime) (hn : n ≤ R)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (t t' : ℤ) :
    ((↑((φ 0).eval t) : RingP p R) - (↑((φ 0).eval t') : RingP p R)) *
      (p : RingP p R)^(R-n) = 0 ↔ (p : ℤ)^n ∣ t - t' := by
  rw [← Int.cast_sub, scaled_int_zero_iff hp hn,
    regular_one_diff_dvd hp hφ n t t']

lemma regular_one_phase_iff {p R n : ℕ}
    (hp : p.Prime) (hn : n ≤ R)
    {φ : PolynomialFamily 1} (hφ : regular p φ) (t t' : ℤ) :
    (∀ α : Freq p R 1, phase n φ t α = phase n φ t' α) ↔
      (p : ℤ)^n ∣ t - t' := by
  have he (α : Freq p R 1) :
      phase n φ t α - phase n φ t' α =
        α 0 * (((↑((φ 0).eval t) : RingP p R) -
          (↑((φ 0).eval t') : RingP p R)) * (p : RingP p R)^(R-n)) := by
    simp only [phase, Fin.sum_univ_one, one_mul]
    ring
  constructor
  · intro h
    apply (regular_one_scaled_iff hp hn hφ t t').mp
    have hh := he (fun _ => 1)
    rw [h (fun _ => 1), sub_self, one_mul] at hh
    exact hh.symm
  · intro hd α
    apply sub_eq_zero.mp
    rw [he, (regular_one_scaled_iff hp hn hφ t t').mpr hd, mul_zero]

end PrimePowerVM

end
end PPBase

section PPOne
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerVM

variable {p R n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

lemma amp_one_shift (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) (x : ℤ) (α β : Freq p R 1) :
    amp n D n x (α + β) =
      amp n D n x α * ZMod.stdAddChar (phase n D.φ x β) := by
  unfold amp
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : block p n x (D.t i)
  · have he := (regular_one_phase_iff (Fact.out : p.Prime) hn
      hD (D.t i) x).mpr hi β
    rw [if_pos hi, if_pos hi, phase_add, he,
      AddChar.map_add_eq_mul, mul_assoc]
  · simp [hi]

lemma amp_one_cross_zero (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) {i j : ℕ}
    (hi : i ∈ range (p^n)) (hj : j ∈ range (p^n)) (hij : i ≠ j) :
    (∑ α : Freq p R 1,
      amp n D n (i : ℤ) α * conj (amp n D n (j : ℤ) α)) = 0 := by
  have hp : p.Prime := Fact.out
  have hsep : ¬ ∀ β : Freq p R 1,
      phase n D.φ (i : ℤ) β = phase n D.φ (j : ℤ) β := by
    intro he
    have hd : block p n (j : ℤ) (i : ℤ) :=
      (regular_one_phase_iff hp hn hD (i : ℤ) (j : ℤ)).mp he
    have hj' := (block_digit_iff hp.two_le (i : ℤ) hj).mp hd
    have hi' := (block_digit_iff hp.two_le (i : ℤ) hi).mp
      (by simp [block])
    exact hij (hi'.trans hj'.symm)
  obtain ⟨β, hβ⟩ := not_forall.mp hsep
  let u : ℂ := ZMod.stdAddChar (phase n D.φ (i : ℤ) β)
  let v : ℂ := ZMod.stdAddChar (phase n D.φ (j : ℤ) β)
  let f : Freq p R 1 → ℂ := fun α =>
    amp n D n (i : ℤ) α * conj (amp n D n (j : ℤ) α)
  have huv : u ≠ v := by
    intro h
    exact hβ (ZMod.injective_stdAddChar h)
  have hv : conj v * v = 1 := by
    have hv' : ‖v‖ = 1 :=
      phase_unit (phase n D.φ (j : ℤ) β)
    rw [Complex.conj_mul', hv']
    simp
  have hneq : u * conj v ≠ 1 := by
    intro h
    apply huv
    calc
      u = u * (conj v * v) := by rw [hv, mul_one]
      _ = (u * conj v) * v := by rw [mul_assoc]
      _ = v := by rw [h, one_mul]
  have hshift (α : Freq p R 1) :
      f (α + β) = f α * (u * conj v) := by
    dsimp only [f]
    rw [amp_one_shift hn D hD (i : ℤ) α β,
      amp_one_shift hn D hD (j : ℤ) α β, map_mul]
    dsimp only [u, v]
    ring
  have hsum : (∑ α, f α) * (u * conj v) = (∑ α, f α) * 1 := by
    rw [mul_one, sum_mul]
    calc
      _ = ∑ α, f (α + β) :=
        sum_congr rfl fun α _ => (hshift α).symm
      _ = ∑ α, f α :=
        Fintype.sum_equiv (Equiv.addRight β)
          (fun α => f (α + β)) f (fun _ => rfl)
  change (∑ α, f α) = 0
  by_contra hne
  exact hneq (mul_left_cancel₀ hne hsum)

lemma orthogonal_sum_sq {J K : Type*} [Fintype K]
    (T : Finset J) (f : J → K → ℂ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (∑ α, f i α * conj (f j α)) = 0) :
    (∑ α, ‖∑ i ∈ T, f i α‖^2) =
      ∑ i ∈ T, ∑ α, ‖f i α‖^2 := by
  have he (α : K) :
      ((‖∑ i ∈ T, f i α‖^2 : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ j ∈ T, f i α * conj (f j α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  suffices hc :
      ((∑ α, ‖∑ i ∈ T, f i α‖^2 : ℝ) : ℂ) =
        ((∑ i ∈ T, ∑ α, ‖f i α‖^2 : ℝ) : ℂ) by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hc
  simp only [Complex.ofReal_sum, he]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp only [Complex.ofReal_pow, ← Complex.mul_conj']
  · intro j hj hji
    exact h i hi j hj hji.symm

lemma amp_one_energy (hn : n ≤ R) (D : Packet ι 1)
    (hD : regular p D.φ) :
    (∑ α : Freq p R 1, ‖amp n D 0 0 α‖^2) =
      ∑ j ∈ range (p^n), ∑ α : Freq p R 1,
        ‖amp n D n (j : ℤ) α‖^2 := by
  have hsplit (α : Freq p R 1) :
      amp n D 0 0 α =
        ∑ j ∈ range (p^n), amp n D n (j : ℤ) α := by
    simpa [center] using amp_split n D (Nat.zero_le n) 0 α
  simp_rw [hsplit]
  exact orthogonal_sum_sq (range (p^n))
    (fun j (α : Freq p R 1) => amp n D n (j : ℤ) α)
    (fun _ hi _ hj hij => amp_one_cross_zero hn D hD hi hj hij)

lemma linear_one {p : ℕ} [Fact p.Prime] (n : ℕ) : Linear p 1 n 1 := by
  intro R hR ι inst D hD
  have hn : n ≤ R := by simpa using hR
  have he := amp_one_energy hn D hD
  have htri : tri 1 = 1 := by decide
  simp only [mass, L, val, htri, pow_one, Nat.sub_zero,
    Nat.sub_self, pow_zero, div_one, one_mul, center, zero_add]
  rw [← Finset.sum_div, he]


end PrimePowerVM
end
end PPOne

section PPSizes
open Filter Finset Real
open scoped Topology
noncomputable section
namespace PrimePowerShift















end PrimePowerShift
end
end PPSizes

section PPBudget
open Filter Finset Real
open scoped Topology
noncomputable section
namespace PrimePowerShift







end PrimePowerShift
end
end PPBudget

section PPMain
open Finset Real Filter MeasureTheory
open scoped Topology Classical
noncomputable section
namespace PrimePowerShift













def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ),
    0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2













end PrimePowerShift
end
end PPMain

section PPHua
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerHua
















































end PrimePowerHua
end
end PPHua

section PPMixed
open Finset MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section
namespace PrimePowerMoment






















end PrimePowerMoment
end
end PPMixed

section PPRec
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace PrimePowerMoment
open PrimePowerShift





end PrimePowerMoment
end
end PPRec

section PPStep
open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace PrimePowerHua











































end PrimePowerHua
end
end PPStep

section PPDiv
noncomputable section
namespace PrimePowerHua












end PrimePowerHua
end
end PPDiv

section PPLow
open Finset Real Filter
open scoped Classical
noncomputable section
namespace PrimePowerHua
open PrimePowerShift PrimePowerMoment







end PrimePowerHua
end
end PPLow

section PPFinish
open Finset Filter Real
open scoped Classical

noncomputable section
namespace PrimePowerVM

open PrimePowerMoment PrimePowerShift






lemma clog_window {p M : ℕ} (hp : 2 ≤ p) (hM : 1 ≤ M) :
    M ≤ p^(Nat.clog p M) ∧ p^(Nat.clog p M) ≤ p*M := by
  have hp1 : 1 < p := by omega
  refine ⟨Nat.le_pow_clog hp1 M,?_⟩
  by_cases hz : Nat.clog p M = 0
  · rw [hz,pow_zero]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hpred : Nat.clog p M - 1 < Nat.clog p M := by omega
  have hlt : p^(Nat.clog p M - 1) < M :=
    Nat.pow_lt_of_lt_clog hpred
  calc
    _ = p^(Nat.clog p M - 1 + 1) := by
      rw [Nat.sub_add_cancel (show 1 ≤ Nat.clog p M by omega)]
    _ = p * p^(Nat.clog p M - 1) := pow_succ' _ _
    _ ≤ p*M := Nat.mul_le_mul_left p hlt.le


















end PrimePowerVM
end
end PPFinish

section PPMono
open Finset Polynomial
open scoped Classical

noncomputable section
namespace PrimePowerVM

open PrimePowerMoment

def LinearInput : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], 1 ≤ d → d < p → 17 ≤ p →
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Linear p d n (C * (p : ℝ)^(e * (n : ℝ)))

def monoPacket (A : Finset ℕ) (d : ℕ) : Packet (↥A) d where
  φ i := Polynomial.X ^ (i.val + 1)
  t i := ((i : ℕ) : ℤ)
  w _ := 1

lemma mono_regular (p d : ℕ) [Fact p.Prime] (A : Finset ℕ) :
    regular p (monoPacket A d).φ := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro j
  simp [monoPacket]

variable {p n d R M : ℕ} [Fact p.Prime] {A : Finset ℕ}

lemma mono_root (A : Finset ℕ) (n : ℕ) (α : Freq p (d*n) d) :
    amp n (monoPacket A d) 0 0 α = residueSum A α := by
  simp [amp, monoPacket, block, phase, residueSum]

lemma mono_leaf_unique (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n)
    (y : ℤ) {i j : ↥A}
    (hi : block p n y ((i : ℕ) : ℤ))
    (hj : block p n y ((j : ℕ) : ℤ)) :
    i = j := by
  have h1 := mem_Icc.mp (hA i.property)
  have h2 := mem_Icc.mp (hA j.property)
  have hd : (p : ℤ)^n ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
    unfold block at hi hj
    rw [show ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) =
        (((i : ℕ) : ℤ) - y) - (((j : ℕ) : ℤ) - y) by ring]
    exact dvd_sub hi hj
  have hd' : p^n ∣ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)).natAbs := by
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow]
    exact hd
  apply Subtype.ext
  by_contra h
  have hpos : 0 < (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)).natAbs := by
    omega
  have hle := Nat.le_of_dvd hpos hd'
  omega

lemma mono_leaf_val (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n)
    (y : ℤ) (α : Freq p R d) :
    val n (monoPacket A d) n y α ≤ 1 := by
  classical
  let I := (univ : Finset ↥A).filter
    (fun i => block p n y ((monoPacket A d).t i))
  have hcard : I.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    exact mono_leaf_unique hA hM y
      (i := i) (j := j) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hnorm : ‖amp n (monoPacket A d) n y α‖ ≤ 1 := by
    unfold amp
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ I, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [norm_mul, phase_unit]
        simp [monoPacket]
      _ ≤ (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard
  simpa only [val, Nat.sub_self, pow_zero, div_one, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma mono_mass_le (R d : ℕ)
    (hA : A ⊆ Icc 1 M) (hM : M ≤ p^n) :
    mass p R n (monoPacket A d) 0 0 ≤
      (Fintype.card (Freq p R d) : ℝ) := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hleaf (y : ℤ) :
      (∑ α : Freq p R d, val n (monoPacket A d) n y α ^ tri d) ≤
        (Fintype.card (Freq p R d) : ℝ) := by
    calc
      _ ≤ ∑ _α : Freq p R d, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro α _
        simpa only [one_pow] using
          pow_le_pow_left₀ (val_nonneg n (monoPacket A d) n y α)
            (mono_leaf_val hA hM y α) (tri d)
      _ = _ := by simp
  unfold mass L
  simp only [Nat.sub_zero]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _j ∈ range (p^n), (Fintype.card (Freq p R d) : ℝ) :=
      Finset.sum_le_sum (fun j _ => hleaf (center p 0 0 j))
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, mul_comm]

lemma mono_full {K : ℝ} (hK : 0 ≤ K)
    (h : Linear p d n K) (hM : M ≤ p^n) (hA : A ⊆ Icc 1 M) :
    ((fullSolutions A d (tri d)).card : ℝ) ≤
      K * ((p : ℝ)^n)^tri d := by
  have hp0 : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlin :=
    h (d*n) le_rfl (monoPacket A d) (mono_regular p d A)
  have hz : 0 < (Fintype.card (Freq p (d*n) d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm :
      (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) /
          ((p : ℝ)^n)^tri d =
        ∑ α : Freq p (d*n) d, val n (monoPacket A d) 0 0 α ^ tri d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [val, Nat.sub_zero, div_pow, mono_root,
      pow_mul ‖residueSum A α‖ 2 (tri d)]
  have hm := hlin.trans
    (mul_le_mul_of_nonneg_left (mono_mass_le (d*n) d hA hM) hK)
  have hn := (div_le_iff₀
    (by positivity : 0 < ((p : ℝ)^n)^tri d)).mp (hnorm.trans_le hm)
  refine (fullSolutions_le_residueMoment A d (tri d) (p^(d*n))).trans ?_
  change
    (∑ α : Freq p (d*n) d, ‖residueSum A α‖^(2*tri d)) /
        (Fintype.card (Freq p (d*n) d) : ℝ) ≤ _
  apply (div_le_iff₀ hz).mpr
  exact hn.trans_eq (by ring)





end PrimePowerVM
end
end PPMono

section PPAll
open Finset
open scoped Classical
noncomputable section
namespace PrimePowerVM

theorem linear_all : LinearInput := by
  intro d p inst hd₁ hd hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro e he
    by_cases h : d = 1
    · subst d
      refine ⟨1,one_pos,fun n => linear_mono (linear_one n) ?_⟩
      rw [one_mul]
      exact Real.one_le_rpow hp₁ (by positivity)
    have hd₀ : 2 ≤ d := by omega
    obtain ⟨B,hB,hlow⟩ := absorb_lower_dimensions (p:=p) hd₀ he
      (fun i hi hid => ih i hid hi (hid.trans hd))
    obtain ⟨r,l,hl₀,hl,hg⟩ := gain_large hd₀ he ((d:ℝ)*tri d + 1)
    let b := d.factorial^(r+1) * max (d^r*B) (5*tri d+4)
    have hb : max (d^r*B) (5*tri d+4) ≤ b :=
      Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)
    have hb₁ := (le_max_left _ _).trans hb
    have hb₂ := (le_max_right _ _).trans hb
    have hdiv : d.factorial^(r+1) ∣ b := dvd_mul_right _ _
    let m := d^(r+1)*b
    let C := ((p:ℝ)^m)^tri d
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih' =>
      by_cases hn : n < m
      · refine linear_mono (crude_linear hd₁ n) ?_
        refine le_trans ?_ (le_mul_of_one_le_right hC.le (Real.one_le_rpow hp₁ (by positivity)))
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp₁ hn.le) _
      have hn' : m ≤ n := le_of_not_gt hn
      have h1 : 1 ≤ n :=
        (show 1 ≤ b by omega).trans ((Nat.le_mul_of_pos_left b
          (pow_pos (show 0 < d by omega) _)).trans hn')
      have hs : Smaller p d n e C := ih'
      exact root_step hp hd hl₀ hl h1 hb₂ (by positivity)
        (smaller_le hs he hC le_rfl h1)
        (small_mixed hp hd hd₀ he hC hB hlow hs hl₀ hl hg hb₁ hdiv hn')


end PrimePowerVM
end
end PPAll


end Reused11

section Reused12
open Finset

namespace SquareLocal

theorem joint_six_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ H : ℕ, 1 ≤ H →
      ∀ A : Finset ℕ, A ⊆ Icc 1 H →
        ((PrimePowerMoment.fullSolutions A 2 3).card : ℝ) ≤
          C * (H : ℝ) ^ (13 / 4 : ℝ) := by
  classical
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨C, hC, hlin⟩ :=
    PrimePowerVM.linear_all 2 17
      (by norm_num) (by norm_num) (by norm_num)
      (1 / 4 : ℝ) (by norm_num)
  refine ⟨C * (17 : ℝ) ^ (13 / 4 : ℝ), by positivity, ?_⟩
  intro H hH A hA
  let n := Nat.clog 17 H
  obtain ⟨hlo, hhi⟩ :=
    PrimePowerVM.clog_window (p := 17) (M := H) (by norm_num) hH
  have hlo' : H ≤ 17 ^ n := hlo
  have hhi' : 17 ^ n ≤ 17 * H := hhi
  have htri : PrimePowerVM.tri 2 = 3 := by decide
  have hbase :
      ((PrimePowerMoment.fullSolutions A 2 3).card : ℝ) ≤
        (C * (17 : ℝ) ^ ((1 / 4 : ℝ) * (n : ℝ))) *
          ((17 : ℝ) ^ n) ^ 3 := by
    convert
      (PrimePowerVM.mono_full
        (p := 17) (d := 2) (n := n) (M := H) (A := A)
        (by positivity : 0 ≤ C * (17 : ℝ) ^ ((1 / 4 : ℝ) * (n : ℝ)))
        (hlin n) hlo' hA) using 1 <;> norm_num [PrimePowerVM.tri]
    exact congrArg (fun t : ℕ => (PrimePowerMoment.fullSolutions A 2 t).card) htri.symm
  have hquarter :
      ((17 : ℝ) ^ n) ^ (1 / 4 : ℝ) =
        (17 : ℝ) ^ ((1 / 4 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 17)]
    rw [mul_comm (n : ℝ) (1 / 4 : ℝ)]
  have hfactor :
      ((17 : ℝ) ^ n) ^ (13 / 4 : ℝ) =
        ((17 : ℝ) ^ n) ^ 3 *
          (17 : ℝ) ^ ((1 / 4 : ℝ) * (n : ℝ)) := by
    rw [show (13 / 4 : ℝ) = (3 : ℝ) + (1 / 4 : ℝ) by norm_num,
      Real.rpow_add (by positivity)]
    norm_num [hquarter]
  have hround : (17 : ℝ) ^ n ≤ 17 * (H : ℝ) := by exact_mod_cast hhi'
  calc
    ((PrimePowerMoment.fullSolutions A 2 3).card : ℝ)
        ≤ (C * (17 : ℝ) ^ ((1 / 4 : ℝ) * (n : ℝ))) * ((17 : ℝ) ^ n) ^ 3 := hbase
    _ = C * ((17 : ℝ) ^ n) ^ (13 / 4 : ℝ) := by rw [hfactor]; ring
    _ ≤ C * (17 * (H : ℝ)) ^ (13 / 4 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (by positivity) hround (by norm_num)
    _ = (C * (17 : ℝ) ^ (13 / 4 : ℝ)) * (H : ℝ) ^ (13 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 17) (Nat.cast_nonneg H)]
      ring

end SquareLocal
end Reused12

section Reused13
open Finset PrimePowerMoment MeasureTheory
open scoped Classical BigOperators ComplexConjugate

namespace SquareLocal

def shortShift (M h : ℕ) : ℕ := 2 * M * h + h ^ 2

lemma shortShift_injective (M : ℕ) : Function.Injective (shortShift M) := by
  have hm : StrictMono (shortShift M) := by
    intro a b hab
    have hl : 2 * M * a ≤ 2 * M * b := Nat.mul_le_mul_left _ hab.le
    have hs : a ^ 2 < b ^ 2 := by nlinarith
    exact Nat.add_lt_add_of_le_of_lt hl hs
  exact hm.injective

lemma window_offsets (M H : ℕ) (P : ℕ → Prop) :
    (((Icc 1 H).filter (fun h => P (M + h))).image (fun h => M + h)) =
      (Ioc M (M + H)).filter P := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
    obtain ⟨hh, hP⟩ := mem_filter.mp hh
    obtain ⟨hl, hu⟩ := mem_Icc.mp hh
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hP⟩
  · intro hn
    obtain ⟨hn, hP⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    refine mem_image.mpr ⟨n - M, ?_, by omega⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [show M + (n - M) = n by omega] using hP

lemma window_offsets_card (M H : ℕ) (P : ℕ → Prop) :
    ((Ioc M (M + H)).filter P).card =
      ((Icc 1 H).filter (fun h => P (M + h))).card := by
  classical
  rw [← window_offsets M H P]
  exact card_image_of_injective _ (fun _ _ h => by omega)

lemma shortShift_score (M : ℕ) (S : Finset ℕ) (v : Vec S 3) :
    (∑ i, shortShift M (v i)) =
      2 * M * score S 1 3 v + score S 2 3 v := by
  simp only [shortShift, score, pow_one, sum_add_distrib, mul_sum]

lemma shortShift_collision (M H : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 H) (hshort : 3 * H ^ 2 < 2 * M) (x y : Vec S 3) :
    (∑ i, shortShift M (x i)) = (∑ i, shortShift M (y i)) ↔
      vectorScore S 2 3 x = vectorScore S 2 3 y := by
  classical
  have hb (v : Vec S 3) : score S 2 3 v < 2 * M := by
    have hs : score S 2 3 v ≤ 3 * H ^ 2 := by
      change (∑ i : Fin 3, (v i : ℕ) ^ 2) ≤ 3 * H ^ 2
      calc
        _ ≤ ∑ _i : Fin 3, H ^ 2 := by
          apply sum_le_sum
          intro i _
          have hi := (mem_Icc.mp (hS (v i).property)).2
          nlinarith
        _ = _ := by simp
    exact hs.trans_lt hshort
  constructor
  · intro heq
    rw [shortShift_score, shortShift_score] at heq
    have h2 : score S 2 3 x = score S 2 3 y := by
      have hmod := congrArg (fun z : ℕ => z % (2 * M)) heq
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (hb x),
        Nat.mod_eq_of_lt (hb y)] using hmod
    have h1 : score S 1 3 x = score S 1 3 y := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * M)
      omega
    funext i
    fin_cases i
    · simpa [vectorScore] using h1
    · simpa [vectorScore] using h2
  · intro heq
    have h1 := congrFun heq (0 : Fin 2)
    have h2 := congrFun heq (1 : Fin 2)
    change score S 1 3 x = score S 1 3 y at h1
    change score S 2 3 x = score S 2 3 y at h2
    rw [shortShift_score, shortShift_score, h1, h2]

lemma shortShift_sixth (M H : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 H) (hshort : 3 * H ^ 2 < 2 * M) :
    intervalIntegral (fun t : ℝ =>
      ‖∑ u ∈ S.image (fun h => -((shortShift M h : ℕ) : ℤ)), wave u t‖ ^ 6)
      (0 : ℝ) 1 volume = ((fullSolutions S 2 3).card : ℝ) := by
  classical
  let m : Vec S 3 → ℕ := fun v => ∑ i, shortShift M (v i)
  have hinj : Function.Injective (fun h => -((shortShift M h : ℕ) : ℤ)) := by
    intro a b hab
    apply shortShift_injective M
    exact_mod_cast (neg_inj.mp hab)
  have hp (t : ℝ) :
      (∑ u ∈ S.image (fun h => -((shortShift M h : ℕ) : ℤ)), wave u t) ^ 3 =
        ∑ v : Vec S 3, wave (-(m v : ℤ)) t := by
    have he : (∑ u ∈ S.image (fun h => -((shortShift M h : ℕ) : ℤ)), wave u t) =
        ∑ h : ↥S, wave (-((shortShift M h : ℕ) : ℤ)) t := by
      rw [sum_image hinj.injOn]
      exact (sum_coe_sort S (fun h => wave (-((shortShift M h : ℕ) : ℤ)) t)).symm
    rw [he, Fintype.sum_pow]
    refine sum_congr rfl fun v _ => ?_
    exact neg_wave_prod univ (fun i : Fin 3 => shortShift M (v i)) t
  have hset : ((univ : Finset (Vec S 3 × Vec S 3)).filter
      (fun z => m z.1 = m z.2)) = fullSolutions S 2 3 := by
    ext z
    simp only [fullSolutions, mem_filter, mem_univ, true_and]
    exact shortShift_collision M H S hS hshort z.1 z.2
  calc
    _ = intervalIntegral (fun t : ℝ => ‖∑ v : Vec S 3, wave (-(m v : ℤ)) t‖ ^ 2)
        (0 : ℝ) 1 volume := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, ← norm_pow, hp]
    _ = _ := by rw [square_integral_eq m, hset]

lemma wave_neg_eq_conj (z : ℤ) (t : ℝ) : wave (-z) t = conj (wave z t) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  ring

lemma shortShift_sixth_positive (M H : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 H) (hshort : 3 * H ^ 2 < 2 * M) :
    intervalIntegral (fun t : ℝ =>
      ‖∑ z ∈ A.image (fun h => (shortShift M h : ℤ)), wave z t‖ ^ 6)
      (0 : ℝ) 1 volume = ((fullSolutions A 2 3).card : ℝ) := by
  classical
  have hiPos : Function.Injective (fun h => (shortShift M h : ℤ)) := by
    intro a b hab
    apply shortShift_injective M
    exact Int.ofNat_inj.mp hab
  have hiNeg : Function.Injective (fun h => -(shortShift M h : ℤ)) := by
    intro a b hab
    apply hiPos
    exact neg_inj.mp hab
  have hn (t : ℝ) :
      ‖∑ z ∈ A.image (fun h => (shortShift M h : ℤ)), wave z t‖ =
      ‖∑ z ∈ A.image (fun h => -(shortShift M h : ℤ)), wave z t‖ := by
    rw [sum_image hiPos.injOn, sum_image hiNeg.injOn]
    have hc : (∑ h ∈ A, wave (-(shortShift M h : ℤ)) t) =
        conj (∑ h ∈ A, wave (shortShift M h : ℤ) t) := by
      simp only [map_sum, wave_neg_eq_conj]
    rw [hc, Complex.norm_conj]
  calc
    _ = intervalIntegral (fun t : ℝ =>
        ‖∑ z ∈ A.image (fun h => -(shortShift M h : ℤ)), wave z t‖ ^ 6)
        (0 : ℝ) 1 volume := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [hn t]
    _ = _ := shortShift_sixth M H A hA hshort

lemma shortShift_box (M H : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 H) :
    ∀ t ∈ A.image (fun h => (shortShift M h : ℤ)),
      -((2 * M * H + H ^ 2 : ℕ) : ℤ) ≤ t ∧ t ≤ ((2 * M * H + H ^ 2 : ℕ) : ℤ) := by
  classical
  intro t ht
  obtain ⟨h, hh, rfl⟩ := mem_image.mp ht
  have hu := (mem_Icc.mp (hA hh)).2
  have hbound : shortShift M h ≤ 2 * M * H + H ^ 2 := by
    have hlin : 2 * M * h ≤ 2 * M * H := Nat.mul_le_mul_left _ hu
    have hs : h ^ 2 ≤ H ^ 2 := by nlinarith
    unfold shortShift
    omega
  constructor
  · omega
  · exact_mod_cast hbound

lemma shortShift_no_rep (M : ℕ) (A : Finset ℕ)
    (hmiss : ∀ h ∈ A, ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * (M + h) ^ 2) :
    ∀ t ∈ A.image (fun h => (shortShift M h : ℤ)),
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        (p : ℤ) + (q : ℤ) = ((2 * M ^ 2 : ℕ) : ℤ) + (2 : ℤ) * t := by
  classical
  intro t ht
  obtain ⟨h, hh, rfl⟩ := mem_image.mp ht
  rintro ⟨p, q, hp, hq, he⟩
  apply hmiss h hh
  have heNat : p + q = 2 * M ^ 2 + 2 * shortShift M h := by exact_mod_cast he
  have hid : 2 * (M + h) ^ 2 = 2 * M ^ 2 + 2 * shortShift M h := by unfold shortShift; ring
  exact ⟨p, q, hp, hq, heNat.trans hid.symm⟩

end SquareLocal
end Reused13

section Reused14
namespace SquareIndexFinal

open Filter Real

noncomputable def length (M : ℕ) : ℕ := ⌈(M : ℝ) ^ (3 / 10 : ℝ)⌉₊
noncomputable def span (M : ℕ) : ℕ := 2 * M * length M + length M ^ 2

lemma eventually_mul_rpow_le (a b c : ℝ) (hab : a < b) :
    ∀ᶠ M : ℕ in atTop, c * (M : ℝ) ^ a ≤ (M : ℝ) ^ b := by
  have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop c, eventually_ge_atTop (1 : ℕ)] with M hm hM
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  calc
    c * (M : ℝ) ^ a ≤ (M : ℝ) ^ (b - a) * (M : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg M) _)
    _ = (M : ℝ) ^ b := by rw [← Real.rpow_add hp]; congr 1; ring

lemma log_power_small (k : ℕ) (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, (Real.log (M : ℝ)) ^ k ≤ c * (M : ℝ) ^ ρ := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hρ).bound hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,
    eventually_ge_atTop (1 : ℕ)] with M hm hM
  have hl : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hl _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)] using hm

lemma length_bounds (M : ℕ) (hM : 1 ≤ M) :
    1 ≤ length M ∧ (M : ℝ) ^ (3 / 10 : ℝ) ≤ (length M : ℝ) ∧
      (length M : ℝ) ≤ 2 * (M : ℝ) ^ (3 / 10 : ℝ) := by
  have hbase : 1 ≤ (M : ℝ) ^ (3 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hlo : (M : ℝ) ^ (3 / 10 : ℝ) ≤ (length M : ℝ) := Nat.le_ceil _
  have hhi : (length M : ℝ) < (M : ℝ) ^ (3 / 10 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  refine ⟨?_, hlo, ?_⟩
  · exact_mod_cast hbase.trans hlo
  · linarith

lemma log_center_le (M : ℕ) (hM : 2 ≤ M) :
    Real.log ((2 * M ^ 2 : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2 : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have he : Real.log ((2 * M ^ 2 : ℕ) : ℝ) = Real.log 2 + 2 * Real.log (M : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hp.ne'), Real.log_pow]
    norm_num
  linarith

lemma eventual_scales (X₀ : ℕ) :
    ∀ᶠ M : ℕ in atTop,
      4 ≤ M ∧ X₀ ≤ 2 * M ^ 2 ∧ 1 ≤ length M ∧
      12 * length M ^ 2 ≤ M ∧ length M ≤ M ∧
      2000 * 2 * span M ≤ 2 * M ^ 2 ∧
      (2 : ℝ) * Real.sqrt (span M : ℝ) ≤ ((2 * M ^ 2 : ℕ) : ℝ) /
        (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 4 := by
  have hA := eventually_mul_rpow_le (3 / 10 : ℝ) 1 12000 (by norm_num)
  have hB := eventually_mul_rpow_le (3 / 5 : ℝ) 1 48 (by norm_num)
  have hLog := log_power_small 4 1 (1 / 162) (by norm_num) (by norm_num)
  filter_upwards [hA, hB, hLog, eventually_ge_atTop (max 4 X₀)] with M hA hB hLog hM
  have hM4 : 4 ≤ M := (le_max_left _ _).trans hM
  have hMX : X₀ ≤ M := (le_max_right _ _).trans hM
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨hH1, hHlo, hHhi⟩ := length_bounds M (by omega)
  have hH0 : 0 ≤ (length M : ℝ) := Nat.cast_nonneg _
  have h6000R : 6000 * (length M : ℝ) ≤ M := by
    rw [Real.rpow_one] at hA
    nlinarith
  have h6000 : 6000 * length M ≤ M := by exact_mod_cast h6000R
  have hHM : length M ≤ M := by omega
  have hp2 : ((M : ℝ) ^ (3 / 10 : ℝ)) ^ 2 = (M : ℝ) ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hMp.le]
    norm_num
  have hHsq := pow_le_pow_left₀ hH0 hHhi 2
  have h12R : 12 * (length M : ℝ) ^ 2 ≤ M := by
    rw [mul_pow, hp2] at hHsq
    rw [Real.rpow_one] at hB
    nlinarith
  have h12 : 12 * length M ^ 2 ≤ M := by exact_mod_cast h12R
  have hS3 : span M ≤ 3 * M * length M := by
    dsimp [span]
    nlinarith [Nat.mul_le_mul_left (length M) hHM]
  have hS4 : span M ≤ 4 * M ^ 2 := by nlinarith [Nat.mul_le_mul_left M hHM]
  have h2000 : 2000 * 2 * span M ≤ 2 * M ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (2 * M) h6000]
  have hsqrt : Real.sqrt (span M : ℝ) ≤ 2 * (M : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · norm_num [mul_pow]
      exact_mod_cast hS4
  have hl := log_center_le M (by omega)
  have hl0 : 0 ≤ Real.log ((2 * M ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ 2 * M ^ 2))
  have hlp : 0 < Real.log ((2 * M ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < 2 * M ^ 2))
  have hl4 : (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 4 ≤
      81 * (Real.log (M : ℝ)) ^ 4 := by
    have h := pow_le_pow_left₀ hl0 hl 4
    norm_num [mul_pow] at h ⊢
    exact h
  have hroot : (2 : ℝ) * Real.sqrt (span M : ℝ) ≤
      ((2 * M ^ 2 : ℕ) : ℝ) / (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 4 := by
    apply (le_div_iff₀ (pow_pos hlp 4)).2
    have hmul : (2 : ℝ) * Real.sqrt (span M : ℝ) *
        (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 4 ≤
        324 * (M : ℝ) * (Real.log (M : ℝ)) ^ 4 := by
      calc
        _ ≤ 2 * (2 * (M : ℝ)) * (81 * (Real.log (M : ℝ)) ^ 4) := by gcongr
        _ = _ := by ring
    rw [Real.rpow_one] at hLog
    have hmulLog := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
    push_cast at hmul ⊢
    nlinarith
  exact ⟨hM4, by nlinarith, hH1, h12, hHM, h2000, hroot⟩

lemma finish_from_rate (Z : ℕ → ℕ) (K : ℝ) (hK : 0 < K)
    (hrate : ∀ᶠ M : ℕ in atTop, ((Z M : ℝ) / length M) ^ 6 ≤
      K * (Real.log (M : ℝ)) ^ 7 * (M : ℝ) ^ (-(7 : ℝ) / 40)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, (Z M : ℝ) ≤ ε * length M := by
  intro ε hε
  have hc : 0 < ε ^ 6 / K := div_pos (pow_pos hε 6) hK
  have hsmall := log_power_small 7 (7 / 40) (ε ^ 6 / K) (by norm_num) hc
  filter_upwards [hrate, hsmall, eventually_ge_atTop (2 : ℕ)] with M hrate hsmall hM
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hHp : 0 < (length M : ℝ) := by exact_mod_cast (length_bounds M (by omega)).1
  have hcancel : (M : ℝ) ^ (7 / 40 : ℝ) * (M : ℝ) ^ (-(7 : ℝ) / 40) = 1 := by
    rw [← Real.rpow_add hMp]
    norm_num
  have hpow : ((Z M : ℝ) / length M) ^ 6 ≤ ε ^ 6 := by
    calc
      _ ≤ K * (Real.log (M : ℝ)) ^ 7 * (M : ℝ) ^ (-(7 : ℝ) / 40) := hrate
      _ ≤ K * ((ε ^ 6 / K) * (M : ℝ) ^ (7 / 40 : ℝ)) * (M : ℝ) ^ (-(7 : ℝ) / 40) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hK.le) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      _ = (K * (ε ^ 6 / K)) * ((M : ℝ) ^ (7 / 40 : ℝ) * (M : ℝ) ^ (-(7 : ℝ) / 40)) := by ring
      _ = ε ^ 6 := by rw [hcancel, mul_one]; field_simp
  have hratio : (Z M : ℝ) / length M ≤ ε :=
    le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) hε.le hpow
  exact (div_le_iff₀ hHp).mp hratio

end SquareIndexFinal
end Reused14

section Reused15
namespace SquareIndexFinal
open Filter Real

lemma normalized_rate (Z : ℕ → ℕ) (Ce Cm : ℝ) (hCe : 0 < Ce) (hCm : 0 < Cm)
    (henergy : ∀ᶠ M : ℕ in atTop, (Z M : ℝ) ^ 6 ≤
      Ce * (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 7 * Real.sqrt (span M : ℝ) *
        (Cm * (length M : ℝ) ^ (13 / 4 : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℕ in atTop, ((Z M : ℝ) / length M) ^ 6 ≤
      K * (Real.log (M : ℝ)) ^ 7 * (M : ℝ) ^ (-(7 : ℝ) / 40) := by
  refine ⟨2 * (3 : ℝ) ^ 7 * Ce * Cm, by positivity, ?_⟩
  filter_upwards [henergy, eventual_scales 0] with M hE hsc
  rcases hsc with ⟨hM4, _, hH1, _, hHM, _, _⟩
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hHp : 0 < (length M : ℝ) := by exact_mod_cast hH1
  have hHM' : (length M : ℝ) ≤ (M : ℝ) := by exact_mod_cast hHM
  have hHlo : (M : ℝ) ^ (3 / 10 : ℝ) ≤ (length M : ℝ) :=
    (length_bounds M (by omega)).2.1
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hlogX : 0 ≤ Real.log ((2 * M ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ 2 * M ^ 2))
  have hspan : (span M : ℝ) ≤ 4 * (M : ℝ) * (length M : ℝ) := by
    dsimp [span]
    push_cast
    have hh := mul_le_mul_of_nonneg_left hHM' hHp.le
    nlinarith
  have hMhalf : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M : ℝ) := by
    rw [← Real.rpow_mul_natCast hMp.le]
    norm_num
  have hHhalf : ((length M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (length M : ℝ) := by
    rw [← Real.rpow_mul_natCast hHp.le]
    norm_num
  have hsqrt : Real.sqrt (span M : ℝ) ≤
      2 * (M : ℝ) ^ (1 / 2 : ℝ) * (length M : ℝ) ^ (1 / 2 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · calc
        (span M : ℝ) ≤ 4 * (M : ℝ) * (length M : ℝ) := hspan
        _ = (2 * (M : ℝ) ^ (1 / 2 : ℝ) * (length M : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, hMhalf, hHhalf]
          ring
  have hHpow : (M : ℝ) ^ (27 / 40 : ℝ) ≤ (length M : ℝ) ^ (9 / 4 : ℝ) := by
    calc
      (M : ℝ) ^ (27 / 40 : ℝ) = ((M : ℝ) ^ (3 / 10 : ℝ)) ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_mul hMp.le]
        norm_num
      _ ≤ (length M : ℝ) ^ (9 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hHlo (by norm_num)
  have hhalf_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤
      (M : ℝ) ^ (-(7 : ℝ) / 40) * (length M : ℝ) ^ (9 / 4 : ℝ) := by
    calc
      (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) ^ (-(7 : ℝ) / 40) * (M : ℝ) ^ (27 / 40 : ℝ) := by
        rw [← Real.rpow_add hMp]
        norm_num
      _ ≤ (M : ℝ) ^ (-(7 : ℝ) / 40) * (length M : ℝ) ^ (9 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hHpow (by positivity)
  have hH15 : (length M : ℝ) ^ (1 / 2 : ℝ) * (length M : ℝ) ^ (13 / 4 : ℝ) =
      (length M : ℝ) ^ (15 / 4 : ℝ) := by rw [← Real.rpow_add hHp]; norm_num
  have hH6 : (length M : ℝ) ^ (9 / 4 : ℝ) * (length M : ℝ) ^ (15 / 4 : ℝ) =
      (length M : ℝ) ^ 6 := by
    rw [← Real.rpow_add hHp, show (9 / 4 : ℝ) + 15 / 4 = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hcore : Real.sqrt (span M : ℝ) * (length M : ℝ) ^ (13 / 4 : ℝ) ≤
      2 * (M : ℝ) ^ (-(7 : ℝ) / 40) * (length M : ℝ) ^ 6 := by
    calc
      _ ≤ (2 * (M : ℝ) ^ (1 / 2 : ℝ) * (length M : ℝ) ^ (1 / 2 : ℝ)) *
          (length M : ℝ) ^ (13 / 4 : ℝ) := mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = 2 * (M : ℝ) ^ (1 / 2 : ℝ) *
          ((length M : ℝ) ^ (1 / 2 : ℝ) * (length M : ℝ) ^ (13 / 4 : ℝ)) := by ring
      _ = 2 * (M : ℝ) ^ (1 / 2 : ℝ) * (length M : ℝ) ^ (15 / 4 : ℝ) := by rw [hH15]
      _ ≤ 2 * ((M : ℝ) ^ (-(7 : ℝ) / 40) * (length M : ℝ) ^ (9 / 4 : ℝ)) *
          (length M : ℝ) ^ (15 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf_le (by norm_num)) (by positivity)
      _ = 2 * (M : ℝ) ^ (-(7 : ℝ) / 40) *
          ((length M : ℝ) ^ (9 / 4 : ℝ) * (length M : ℝ) ^ (15 / 4 : ℝ)) := by ring
      _ = _ := by rw [hH6]
  have hlog7 : (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 7 ≤
      (3 : ℝ) ^ 7 * (Real.log (M : ℝ)) ^ 7 := by
    calc
      _ ≤ (3 * Real.log (M : ℝ)) ^ 7 := pow_le_pow_left₀ hlogX (log_center_le M (by omega)) 7
      _ = _ := by rw [mul_pow]
  have hC : 0 ≤ Ce * Cm := mul_nonneg hCe.le hCm.le
  have hlogC : Ce * Cm * (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 7 ≤
      Ce * Cm * ((3 : ℝ) ^ 7 * (Real.log (M : ℝ)) ^ 7) := mul_le_mul_of_nonneg_left hlog7 hC
  have hE' : (Z M : ℝ) ^ 6 ≤ (2 * (3 : ℝ) ^ 7 * Ce * Cm) *
      (Real.log (M : ℝ)) ^ 7 * (M : ℝ) ^ (-(7 : ℝ) / 40) * (length M : ℝ) ^ 6 := by
    calc
      _ ≤ Ce * (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 7 * Real.sqrt (span M : ℝ) *
          (Cm * (length M : ℝ) ^ (13 / 4 : ℝ)) := hE
      _ = (Ce * Cm * (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 7) *
          (Real.sqrt (span M : ℝ) * (length M : ℝ) ^ (13 / 4 : ℝ)) := by ring
      _ ≤ (Ce * Cm * ((3 : ℝ) ^ 7 * (Real.log (M : ℝ)) ^ 7)) *
          (2 * (M : ℝ) ^ (-(7 : ℝ) / 40) * (length M : ℝ) ^ 6) := by
        exact mul_le_mul hlogC hcore (by positivity) (by positivity)
      _ = _ := by ring
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hHp 6)).2 hE'

end SquareIndexFinal
end Reused15

section Reused16
open Finset Filter MeasureTheory PrimePowerMoment
open scoped Classical BigOperators

namespace SquareIndexFinal

lemma density : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
    ((((Ioc M (M + length M)).filter (fun n =>
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ^ 2)).card : ℕ) : ℝ) ≤
        ε * (length M : ℝ) := by
  classical
  have hGRH : PrimePowerShift.GRH := LFunction_eq_zero_re
  obtain ⟨Ce, hCe, X₀, hEnergy⟩ :=
    Conjectures.Goldbach.SingleNGeneral2sEnergyGrh hGRH (3 : ℝ) (by norm_num)
  obtain ⟨Cm, hCm, hJoint⟩ := SquareLocal.joint_six_bound
  let Z (M : ℕ) : ℕ := ((Ioc M (M + length M)).filter (fun n =>
    ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ^ 2)).card
  have henergy : ∀ᶠ M : ℕ in atTop, (Z M : ℝ) ^ 6 ≤
      Ce * (Real.log ((2 * M ^ 2 : ℕ) : ℝ)) ^ 7 * Real.sqrt (span M : ℝ) *
        (Cm * (length M : ℝ) ^ (13 / 4 : ℝ)) := by
    filter_upwards [eventual_scales X₀] with M hsc
    rcases hsc with ⟨hM4, hX₀, hH1, hHsq, hHM, hSmall, hSqrt⟩
    let A := (Icc 1 (length M)).filter (fun h =>
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * (M + h) ^ 2)
    let D := A.image (fun h => (SquareLocal.shortShift M h : ℤ))
    have hA : A ⊆ Icc 1 (length M) := filter_subset _ _
    have hShort : 3 * length M ^ 2 < 2 * M := by nlinarith
    have hBox : ∀ t ∈ D, -(span M : ℤ) ≤ t ∧ t ≤ (span M : ℤ) :=
      SquareLocal.shortShift_box M (length M) A hA
    have hMiss : ∀ t ∈ D, ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        (p : ℤ) + (q : ℤ) = ((2 * M ^ 2 : ℕ) : ℤ) + (2 : ℤ) * t := by
      apply SquareLocal.shortShift_no_rep
      intro h hh
      exact (mem_filter.mp hh).2
    have hi : Function.Injective (fun h => (SquareLocal.shortShift M h : ℤ)) := by
      intro a b hab
      exact SquareLocal.shortShift_injective M (Int.ofNat_inj.mp hab)
    have hCard : D.card = Z M := by
      calc
        D.card = A.card := card_image_of_injective A hi
        _ = Z M := by
          convert (SquareLocal.window_offsets_card M (length M)
            (fun n => ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ^ 2)).symm using 1
          all_goals first | rfl | (apply congrArg Finset.card; ext n; simp [A, Z])
    have hSpan1 : 1 ≤ span M := by dsimp [span]; nlinarith
    have hE := hEnergy (2 * M ^ 2) (2 * M ^ 2) 2 (span M)
      hX₀ (by omega) le_rfl (by exact ⟨M ^ 2, by ring⟩)
      (by decide) (by decide) hSpan1 hSmall hSqrt D hBox hMiss
    rw [hCard, show 2 * (3 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      ← Nat.cast_add_one] at hE
    simp only [Real.rpow_natCast] at hE
    have hInt := SquareLocal.shortShift_sixth_positive M (length M) A hA hShort
    change intervalIntegral (fun α : ℝ =>
      ‖D.sum (fun k => Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ 6)
      (0 : ℝ) 1 volume = ((fullSolutions A 2 3).card : ℝ) at hInt
    rw [hInt] at hE
    exact hE.trans (mul_le_mul_of_nonneg_left (hJoint _ hH1 A hA) (by positivity))
  obtain ⟨K, hK, hRate⟩ := normalized_rate Z Ce Cm hCe hCm henergy
  exact finish_from_rate Z K hK hRate

end SquareIndexFinal

theorem Conjectures.Goldbach.SquareIndexLocalDensityThreeTenths : (by
  classical
  exact
    let H : ℕ → ℕ := fun M => ⌈Real.rpow (M : ℝ) (3 / 10)⌉₊
    let miss : ℕ → Prop := fun n =>
      ¬∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = 2 * n ^ 2
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re ≤ (7 / 8 : ℝ)) →
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        (((Finset.Ioc M (M + H M)).filter miss).card : ℝ) ≤ ε * (H M : ℝ)) := by
  classical
  dsimp only
  intro _ ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (SquareIndexFinal.density ε hε)
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro M hM
  exact hN M ((le_max_right _ _).trans hM)
end Reused16
