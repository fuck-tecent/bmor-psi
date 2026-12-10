import Mathlib

namespace KcSameLargest

open Finset

/-- Sum the estimates for the unchanged largest interval in Appendix C.5.
The reciprocal term is split at `|u| = Y`, so no dyadic estimates are needed. -/
theorem sum_same_largest {Z : Type*} (S : Finset Z)
    (U ratio count : Z → ℝ) (Y e g K : ℝ)
    (hY : 1 ≤ Y) (he : 1 ≤ e) (hg : 0 ≤ g) (hK : 0 ≤ K)
    (heSize : e ≤ 2 * Y ^ (17 / 50 : ℝ)) (hgSize : g ≤ 2 * Y ^ (17 / 50 : ℝ))
    (hU : ∀ z ∈ S, 0 < U z ∧ U z ≤ 144 * e * Y)
    (hstrip : ∀ T : ℝ, 0 ≤ T →
      ((S.filter (fun z => U z ≤ T)).card : ℝ) ≤ 2 + K * T / Y)
    (hsmall : ∀ z ∈ S, U z ≤ Y ^ (39 / 100 : ℝ) →
      count z ≤ 2 * e + 64 * Y ^ (9 / 10 : ℝ))
    (hlarge : ∀ z ∈ S, Y ^ (39 / 100 : ℝ) < U z →
      count z ≤ 1 + 2 * e + 4 * Y / e * ratio z + 8 * Y * g / U z)
    (hratio : ∀ z ∈ S, ratio z ≤ 1)
    (hratioLarge : ∀ z ∈ S, e * Y ^ (17 / 20 : ℝ) < U z →
      ratio z ≤ 16 * Y ^ (-1 / 10 : ℝ)) :
    ∑ z ∈ S, count z ≤ 20000 * (K + 2) * (Y ^ (19 / 20 : ℝ) + Y / e) := by
  classical
  have hy0 : 0 < Y := zero_lt_one.trans_le hY
  have he0 : 0 < e := zero_lt_one.trans_le he
  let P := Y ^ (19 / 20 : ℝ)
  have hp (a : ℝ) (ha : a ≤ 19 / 20) : Y ^ a ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hY ha
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpow (a b : ℝ) : Y ^ a * Y ^ b = Y ^ (a + b) := (Real.rpow_add hy0 a b).symm
  let t₀ := Y ^ (39 / 100 : ℝ)
  let t₁ := e * Y ^ (17 / 20 : ℝ)
  let Small := S.filter (fun z => U z ≤ t₀)
  let Medium := S.filter (fun z => U z ≤ t₁)
  let Lower := S.filter (fun z => t₀ < U z ∧ U z ≤ Y)
  have hall : (S.card : ℝ) ≤ (2 + 144 * K) * e := by
    have hh := hstrip (144 * e * Y) (by positivity)
    have hf : S.filter (fun z => U z ≤ 144 * e * Y) = S :=
      Finset.filter_true_of_mem fun z hz => (hU z hz).2
    rw [hf] at hh
    have hterm : K * (144 * e * Y) / Y = 144 * K * e := by field_simp
    rw [hterm] at hh
    linarith
  have ht₀ : t₀ ≤ Y := by
    dsimp [t₀]
    exact (Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (39 / 100 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one Y)
  have hSmall : (Small.card : ℝ) ≤ 2 + K := by
    have hh := hstrip t₀ (by dsimp [t₀]; positivity)
    have hdiv : K * t₀ / Y ≤ K := (div_le_iff₀ hy0).mpr
      (mul_le_mul_of_nonneg_left ht₀ hK)
    change (Small.card : ℝ) ≤ 2 + K * t₀ / Y at hh
    linarith
  have hMedium : (Medium.card : ℝ) ≤ 2 + K * e * Y ^ (-3 / 20 : ℝ) := by
    have hratioEq : Y ^ (17 / 20 : ℝ) / Y = Y ^ (-3 / 20 : ℝ) := by
      calc _ = Y ^ (17 / 20 : ℝ) / Y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hy0]; norm_num
    calc
      _ ≤ 2 + K * t₁ / Y := hstrip t₁ (by dsimp [t₁]; positivity)
      _ = _ := by dsimp [t₁]; rw [← hratioEq]; ring
  have hLower : (Lower.card : ℝ) ≤ 2 + K := by
    have hsubset : Lower ⊆ S.filter (fun z => U z ≤ Y) :=
      fun _ hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.2⟩
    have hh := hstrip Y hy0.le
    rw [mul_div_cancel_right₀ _ hy0.ne'] at hh
    exact (show (Lower.card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsubset).trans hh
  let smallCost := 2 * e + 64 * Y ^ (9 / 10 : ℝ)
  let mediumCost := 4 * Y / e
  let lowerCost := 8 * Y ^ (61 / 100 : ℝ) * g
  let constCost := (1 + 2 * e) + 64 * Y ^ (9 / 10 : ℝ) / e + 8 * g
  have hpoint (z : Z) (hz : z ∈ S) :
      count z ≤ (if U z ≤ t₀ then smallCost else 0) +
        (if U z ≤ t₁ then mediumCost else 0) +
        (if t₀ < U z ∧ U z ≤ Y then lowerCost else 0) + constCost := by
    have hConst : 0 ≤ constCost := by dsimp [constCost]; positivity
    by_cases hs : U z ≤ t₀
    · have hb := hsmall z hz hs
      change count z ≤ smallCost at hb
      have hm : 0 ≤ (if U z ≤ t₁ then mediumCost else 0) := by
        split_ifs
        · dsimp [mediumCost]; positivity
        · exact le_rfl
      have hnot : ¬ (t₀ < U z ∧ U z ≤ Y) := fun h => hs.not_gt h.1
      simp only [hs, hnot, ↓reduceIte, add_zero]
      linarith
    · have hs' := lt_of_not_ge hs
      have hu0 := (hU z hz).1
      have hL := hlarge z hz hs'
      have hm : 4 * Y / e * ratio z ≤
          (if U z ≤ t₁ then mediumCost else 0) + 64 * Y ^ (9 / 10 : ℝ) / e := by
        by_cases hm : U z ≤ t₁
        · rw [ite_eq_left hm]
          exact ((mul_le_mul_of_nonneg_left (hratio z hz) (by positivity)).trans_eq (mul_one _)).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hm, zero_add]
          refine (mul_le_mul_of_nonneg_left (hratioLarge z hz (lt_of_not_ge hm))
            (by positivity)).trans_eq ?_
          have hr : Y * Y ^ (-1 / 10 : ℝ) = Y ^ (9 / 10 : ℝ) := by
            calc _ = Y ^ (1 : ℝ) * Y ^ (-1 / 10 : ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [hpow]; norm_num
          calc 4 * Y / e * (16 * Y ^ (-1 / 10 : ℝ)) =
              64 * (Y * Y ^ (-1 / 10 : ℝ)) / e := by ring
            _ = _ := by rw [hr]
      have hR : 8 * Y * g / U z ≤
          (if t₀ < U z ∧ U z ≤ Y then lowerCost else 0) + 8 * g := by
        by_cases hzy : U z ≤ Y
        · rw [ite_eq_left ⟨hs', hzy⟩]
          have htpos : 0 < t₀ := by dsimp [t₀]; positivity
          refine (div_le_div_of_nonneg_left (by positivity) htpos hs'.le).trans ?_
          have hEq : Y / t₀ = Y ^ (61 / 100 : ℝ) := by
            dsimp [t₀]
            calc _ = Y ^ (1 : ℝ) / Y ^ (39 / 100 : ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_sub hy0]; norm_num
          calc 8 * Y * g / t₀ = 8 * (Y / t₀) * g := by ring
            _ ≤ _ := by rw [hEq]; exact le_add_of_nonneg_right (by positivity)
        · rw [ite_eq_right (fun hh => hzy hh.2), zero_add]
          exact (div_le_iff₀ hu0).mpr (by
            calc 8 * Y * g = (8 * g) * Y := by ring
              _ ≤ (8 * g) * U z := mul_le_mul_of_nonneg_left (le_of_not_ge hzy) (by positivity))
      rw [ite_eq_right hs, zero_add]
      dsimp only [constCost]
      linarith
  have hsum : ∑ z ∈ S, count z ≤
      (Small.card : ℝ) * smallCost + (Medium.card : ℝ) * mediumCost +
        (Lower.card : ℝ) * lowerCost + (S.card : ℝ) * constCost := by
    calc
      _ ≤ ∑ z ∈ S, ((if U z ≤ t₀ then smallCost else 0) +
            (if U z ≤ t₁ then mediumCost else 0) +
            (if t₀ < U z ∧ U z ≤ Y then lowerCost else 0) + constCost) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        simp [Small, Medium, Lower, Finset.sum_add_distrib, Finset.sum_ite, mul_comm]
  have hde : e ≤ 2 * P :=
    heSize.trans (mul_le_mul_of_nonneg_left (hp _ (by norm_num)) (by norm_num))
  have hpowPair : (2 * Y ^ (17 / 50 : ℝ)) * (2 * Y ^ (17 / 50 : ℝ)) ≤ 4 * P := by
    calc
      _ = 4 * (Y ^ (17 / 50 : ℝ) * Y ^ (17 / 50 : ℝ)) := by ring
      _ = 4 * Y ^ (17 / 25 : ℝ) := by rw [hpow]; norm_num
      _ ≤ 4 * P := mul_le_mul_of_nonneg_left (hp _ (by norm_num)) (by norm_num)
  have hEE : e * e ≤ 4 * P :=
    (mul_le_mul heSize heSize he0.le (by positivity)).trans hpowPair
  have hEG : e * g ≤ 4 * P :=
    (mul_le_mul heSize hgSize hg (by positivity)).trans hpowPair
  have hGL : Y ^ (61 / 100 : ℝ) * g ≤ 2 * P := by
    calc
      _ ≤ Y ^ (61 / 100 : ℝ) * (2 * Y ^ (17 / 50 : ℝ)) :=
        mul_le_mul_of_nonneg_left hgSize (by positivity)
      _ = 2 * (Y ^ (61 / 100 : ℝ) * Y ^ (17 / 50 : ℝ)) := by ring
      _ = 2 * P := by dsimp [P]; rw [hpow]; norm_num
  have Py := hp (9 / 10) (by norm_num)
  have hsm : (Small.card : ℝ) * smallCost ≤ 68 * (2 + K) * P := by
    calc
      _ ≤ (2 + K) * smallCost := mul_le_mul_of_nonneg_right hSmall (by dsimp [smallCost]; positivity)
      _ ≤ (2 + K) * (68 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [smallCost]
        linarith
      _ = _ := by ring
  have hmed : (Medium.card : ℝ) * mediumCost ≤ 8 * Y / e + 4 * K * P := by
    refine (mul_le_mul_of_nonneg_right hMedium (show 0 ≤ mediumCost by dsimp [mediumCost]; positivity)).trans ?_
    dsimp only [mediumCost]
    have hpowEq : Y ^ (-3 / 20 : ℝ) * Y = Y ^ (17 / 20 : ℝ) := by
      calc _ = Y ^ (-3 / 20 : ℝ) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [hpow]; norm_num
    calc (2 + K * e * Y ^ (-3 / 20 : ℝ)) * (4 * Y / e)
        = 8 * Y / e + 4 * K * (Y ^ (-3 / 20 : ℝ) * Y) := by
          field_simp
          ring
      _ ≤ 8 * Y / e + 4 * K * P := by
        rw [hpowEq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp _ (by norm_num)) (by positivity))
  have hlo : (Lower.card : ℝ) * lowerCost ≤ 16 * (2 + K) * P := by
    calc
      _ ≤ (2 + K) * lowerCost := mul_le_mul_of_nonneg_right hLower (by dsimp [lowerCost]; positivity)
      _ ≤ (2 + K) * (16 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [lowerCost]
        linarith
      _ = _ := by ring
  have hconst₁ : e * constCost ≤ 108 * P := by
    have hterm : e * (64 * Y ^ (9 / 10 : ℝ) / e) = 64 * Y ^ (9 / 10 : ℝ) := by field_simp
    have hE : 1 + 2 * e ≤ 3 * e := by linarith
    dsimp only [constCost]
    rw [mul_add, mul_add, hterm]
    have hh := mul_le_mul_of_nonneg_left hE he0.le
    nlinarith only [hh, hEE, hEG, Py]
  have hconst : (S.card : ℝ) * constCost ≤ 108 * (2 + 144 * K) * P := by
    calc
      _ ≤ ((2 + 144 * K) * e) * constCost :=
        mul_le_mul_of_nonneg_right hall (by dsimp [constCost]; positivity)
      _ = (2 + 144 * K) * (e * constCost) := by ring
      _ ≤ (2 + 144 * K) * (108 * P) := mul_le_mul_of_nonneg_left hconst₁ (by positivity)
      _ = _ := by ring
  have hYe : 0 ≤ Y / e := by positivity
  calc
    _ ≤ 68 * (2 + K) * P + (8 * Y / e + 4 * K * P) + 16 * (2 + K) * P +
          108 * (2 + 144 * K) * P := hsum.trans (add_le_add (add_le_add (add_le_add hsm hmed) hlo) hconst)
    _ = (15640 * K + 384) * P + 8 * (Y / e) := by ring
    _ ≤ 20000 * (K + 2) * P + 20000 * (K + 2) * (Y / e) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP)
        (mul_le_mul_of_nonneg_right (by linarith) hYe)
    _ = _ := by simp only [P]; ring

end KcSameLargest
