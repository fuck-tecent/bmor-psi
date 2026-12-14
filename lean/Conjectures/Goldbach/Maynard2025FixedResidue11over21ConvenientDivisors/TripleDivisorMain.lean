import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMainPart4
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset Filter
open scoped BigOperators Classical
noncomputable section
private lemma prop_strip_bd {Δ : ℝ} {L U : ℕ} (hΔ_ge : 1 ≤ Δ)
    (hAB' : (L : ℝ) + 5 * Δ ≤ (U : ℝ) - 5 * Δ) (I_r : ℕ → ℂ) (hIr_1 : ∀ n, ‖I_r n‖ ≤ 1) :
    let A' := (L : ℝ) + 5 * Δ
    let B' := (U : ℝ) - 5 * Δ
    (∀ n : ℕ, ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0) ∧
    (∑ n ∈ Finset.Icc L U, ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖) ≤ 12 * Δ := by
  intro A' B'
  have hΔp : 0 < Δ := by linarith only [hΔ_ge]
  have hpt (n : ℕ) : ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖ ≤ 1 := by
    rw [norm_mul]
    have h1 : ‖1 - trapBumpC A' B' Δ (n : ℝ)‖ ≤ 1 := by
      unfold trapBumpC
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hnn := trapBump_nonneg hAB' hΔp (n : ℝ)
      have hle := trapBump_le_one hAB' hΔp (n : ℝ)
      constructor <;> linarith only [hnn, hle]
    exact (mul_le_mul h1 (hIr_1 n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨fun n => by simpa only [pow_zero, mul_one] using hpt n, ?_⟩
  let S_bad := Finset.Icc L (L + ⌊5 * Δ⌋₊) ∪ Finset.Icc (U - ⌊5 * Δ⌋₊) U
  have hzero (n : ℕ) (hn : n ∈ Finset.Icc L U) (hnbad : n ∉ S_bad) :
      ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖ = 0 := by
    obtain ⟨hnL, hnU⟩ := mem_Icc.mp hn
    have hnot1 : ¬ n ≤ L + ⌊5 * Δ⌋₊ := fun h => hnbad (mem_union_left _ (mem_Icc.mpr ⟨hnL, h⟩))
    have hnot2 : ¬ U - ⌊5 * Δ⌋₊ ≤ n := fun h => hnbad (mem_union_right _ (mem_Icc.mpr ⟨h, hnU⟩))
    have hA_le : A' ≤ (n : ℝ) := by
      have h1 : (L : ℝ) + (⌊5 * Δ⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show L + ⌊5 * Δ⌋₊ + 1 ≤ n by omega)
      have h2 : 5 * Δ < (⌊5 * Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (5 * Δ)
      dsimp only [A']; linarith only [h1, h2]
    have hB_ge : (n : ℝ) ≤ B' := by
      have h1 : (n : ℝ) + (⌊5 * Δ⌋₊ : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast (show n + ⌊5 * Δ⌋₊ + 1 ≤ U by omega)
      have h2 : 5 * Δ < (⌊5 * Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (5 * Δ)
      dsimp only [B']; linarith only [h1, h2]
    unfold trapBumpC; rw [trapBump_eq_one hΔp hA_le hB_ge]; simp
  have hsum_eq : (∑ n ∈ Finset.Icc L U, ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖) =
      ∑ n ∈ (Finset.Icc L U).filter (fun n => n ∈ S_bad), ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖ := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases h : n ∈ S_bad
    · simp only [eq_true h, ↓reduceIte]
    · simp only [eq_false h, ↓reduceIte]; exact hzero n hn h
  rw [hsum_eq]
  calc
    _ ≤ ∑ _n ∈ (Finset.Icc L U).filter (fun n => n ∈ S_bad), (1 : ℝ) := sum_le_sum fun n _ => hpt n
    _ = (((Finset.Icc L U).filter (fun n => n ∈ S_bad)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (S_bad.card : ℝ) := by exact_mod_cast card_le_card (fun n hn => (mem_filter.mp hn).2)
    _ ≤ ((Finset.Icc L (L + ⌊5 * Δ⌋₊)).card : ℝ) + ((Finset.Icc (U - ⌊5 * Δ⌋₊) U).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ (5 * Δ + 1) + (5 * Δ + 1) := by
        have hc1' : ((Finset.Icc L (L + ⌊5 * Δ⌋₊)).card : ℝ) ≤ 5 * Δ + 1 := by
          have hfl := Nat.floor_le (by linarith only [hΔp] : 0 ≤ 5 * Δ)
          have hc : (Finset.Icc L (L + ⌊5 * Δ⌋₊)).card = ⌊5 * Δ⌋₊ + 1 := by simp; omega
          rw [hc]; push_cast; linarith only [hfl]
        have hc2' : ((Finset.Icc (U - ⌊5 * Δ⌋₊) U).card : ℝ) ≤ 5 * Δ + 1 := by
          have hfl := Nat.floor_le (by linarith only [hΔp] : 0 ≤ 5 * Δ)
          have hc : (Finset.Icc (U - ⌊5 * Δ⌋₊) U).card ≤ ⌊5 * Δ⌋₊ + 1 := by simp; omega
          exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith only [hfl])
        linarith only [hc1', hc2']
    _ ≤ 12 * Δ := by linarith only [hΔ_ge]


private lemma prop_brun_diff_l1 {x A_br C_br N A' B' Δ : ℝ} {L U : ℕ}
    (hAbr_pos : 0 < A_br) (hCbr : 0 < C_br) (hlogx_ge2 : 2 ≤ Real.log x)
    (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) (hAB' : A' ≤ B') (hΔp : 0 < Δ)
    (lamP lamM : ℕ → ℝ)
    (hlamP_supp : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hlamM_supp : ∀ d, lamM d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hlam_diff_nn : ∀ d, 0 ≤ lamP d - lamM d)
    (hlam_rough : ∀ n, 1 ≤ n → IsRoughGe (z0Param x) n → (∑ d ∈ n.divisors, lamP d) = 1 ∧ (∑ d ∈ n.divisors, lamM d) = 1)
    (hlam_nrough : ∀ n, 1 ≤ n → ¬ IsRoughGe (z0Param x) n → (∑ d ∈ n.divisors, lamM d) ≤ 0 ∧ 0 ≤ (∑ d ∈ n.divisors, lamP d))
    (hlam_sum : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤ C_br / (Real.log x) ^ A_br) :
    (∑ n ∈ Finset.Icc L U,
      ‖trapBumpC A' B' Δ (n : ℝ) * ((if IsRoughGe (z0Param x) n then (1 : ℂ) else 0) -
        (∑ d ∈ n.divisors, (lamP d : ℂ)))‖) ≤
    2 * C_br * (2 : ℝ) ^ A_br * N / (Real.log x + 1) ^ A_br := by
  have hI_sub : Finset.Icc L U ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hN1')
    exact mem_Icc.mpr ⟨by omega, hhi.trans hU⟩
  have hpw (n : ℕ) (hn1 : 1 ≤ n) :
      ‖trapBumpC A' B' Δ (n : ℝ) * ((if IsRoughGe (z0Param x) n then (1 : ℂ) else 0) -
        (∑ d ∈ n.divisors, (lamP d : ℂ)))‖ ≤ ∑ d ∈ n.divisors, (lamP d - lamM d) := by
    rw [norm_mul]
    have h1 := h5TripleDivisorMain_norm_trapBumpC_le_one hAB' hΔp (n : ℝ)
    have h2 : ‖(if IsRoughGe (z0Param x) n then (1 : ℂ) else 0) - (∑ d ∈ n.divisors, (lamP d : ℂ))‖ ≤
        ∑ d ∈ n.divisors, (lamP d - lamM d) := by
      by_cases hr : IsRoughGe (z0Param x) n
      · simp only [eq_true hr, ↓reduceIte]
        rw [← Complex.ofReal_sum, (hlam_rough n hn1 hr).1, Complex.ofReal_one, sub_self, norm_zero]
        exact sum_nonneg fun d _ => hlam_diff_nn d
      · simp only [eq_false hr, ↓reduceIte, zero_sub, norm_neg]
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (hlam_nrough n hn1 hr).2, sum_sub_distrib]
        linarith only [(hlam_nrough n hn1 hr).1]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let Yb : ℕ := ⌊y0Param x⌋₊
  have hdiv_to_Icc (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊2 * N⌋₊) :
      (∑ d ∈ n.divisors, (lamP d - lamM d)) =
      ∑ d ∈ Finset.Icc 1 Yb, if d ∣ n then (lamP d - lamM d) else 0 := by
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [← sum_filter]; symm
    refine Finset.sum_subset_zero_on_sdiff (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn0⟩)
      (fun d hd => ?_) (fun _ _ => rfl)
    obtain ⟨hd_div, hd_not⟩ := mem_sdiff.mp hd
    have hdn := (Nat.mem_divisors.mp hd_div).1
    by_contra hne
    have hne_or : lamP d ≠ 0 ∨ lamM d ≠ 0 := by by_contra h; push Not at h; exact hne (by linarith only [h.1, h.2])
    have hbounds : 1 ≤ d ∧ d ≤ Yb := by
      rcases hne_or with h | h
      · exact ⟨(hlamP_supp d h).1, Nat.le_floor (hlamP_supp d h).2⟩
      · exact ⟨(hlamM_supp d h).1, Nat.le_floor (hlamM_supp d h).2⟩
    exact hd_not (mem_filter.mpr ⟨mem_Icc.mpr hbounds, hdn⟩)
  have hlog_rat : 1 / (Real.log x) ^ A_br ≤ (2 : ℝ) ^ A_br / (Real.log x + 1) ^ A_br := by
    have h1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith only [hlogx_ge2]
    have h2 : (Real.log x + 1) ^ A_br ≤ (2 : ℝ) ^ A_br * (Real.log x) ^ A_br := by
      rw [← Real.mul_rpow zero_le_two (by linarith only [hlogx_ge2])]
      exact Real.rpow_le_rpow (by linarith only [hlogx_ge2]) h1 hAbr_pos.le
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hlogx_ge2]) _)
      (Real.rpow_pos_of_pos (by linarith only [hlogx_ge2]) _), one_mul]
    linarith only [h2]
  calc
    (∑ n ∈ Finset.Icc L U,
        ‖trapBumpC A' B' Δ (n : ℝ) * ((if IsRoughGe (z0Param x) n then (1 : ℂ) else 0) -
          (∑ d ∈ n.divisors, (lamP d : ℂ)))‖)
      ≤ ∑ n ∈ Finset.Icc L U, ∑ d ∈ n.divisors, (lamP d - lamM d) :=
        sum_le_sum fun n hn => hpw n (by have := (mem_Icc.mp (hI_sub hn)).1; omega)
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ d ∈ n.divisors, (lamP d - lamM d) :=
        sum_le_sum_of_subset_of_nonneg hI_sub fun _ _ _ => sum_nonneg fun d _ => hlam_diff_nn d
    _ = ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ d ∈ Finset.Icc 1 Yb, if d ∣ n then (lamP d - lamM d) else 0 :=
        sum_congr rfl hdiv_to_Icc
    _ = ∑ d ∈ Finset.Icc 1 Yb, (lamP d - lamM d) *
          (((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n => d ∣ n)).card : ℝ) := by
        rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ Finset.Icc 1 Yb, (lamP d - lamM d) * (2 * N / (d : ℝ)) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (hlam_diff_nn d)
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hsub_d : ((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n => d ∣ n)).image (fun n => n / d) ⊆
            Finset.Icc 1 (⌊2 * N⌋₊ / d) := fun k hk => by
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
          obtain ⟨hnI, hdn⟩ := mem_filter.mp hn
          obtain ⟨hn1, hnhi⟩ := mem_Icc.mp hnI
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1, Nat.div_le_div_right hnhi⟩
        have hinj_d : Set.InjOn (fun n => n / d)
            (((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n => d ∣ n)) : Set ℕ) := fun x hx y hy h => by
          have hdx := (mem_filter.mp hx).2; have hdy := (mem_filter.mp hy).2
          dsimp only at h
          rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, h]
        have hcard_nat : ((Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n => d ∣ n)).card ≤ ⌊2 * N⌋₊ / d := by
          rw [← card_image_of_injOn hinj_d]
          exact (card_le_card hsub_d).trans_eq (by simp)
        have hdiv_r : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self ⌊2 * N⌋₊ d
        exact (Nat.cast_le.mpr hcard_nat).trans
          (hdiv_r.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith only [hN1'])) hdpos.le))
    _ = (2 * N) * ∑ d ∈ Finset.Icc 1 Yb, (lamP d - lamM d) / (d : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ ≤ (2 * N) * (C_br / (Real.log x) ^ A_br) := mul_le_mul_of_nonneg_left hlam_sum (by linarith only [hN1'])
    _ = (2 * C_br * N) * (1 / (Real.log x) ^ A_br) := by ring
    _ ≤ (2 * C_br * N) * ((2 : ℝ) ^ A_br / (Real.log x + 1) ^ A_br) :=
        mul_le_mul_of_nonneg_left hlog_rat (mul_nonneg (mul_nonneg zero_le_two hCbr.le) (by linarith only [hN1']))
    _ = 2 * C_br * (2 : ℝ) ^ A_br * N / (Real.log x + 1) ^ A_br := by ring



private lemma prop_large_brun_err (a : ℤ) (k_tot : ℕ) {A c₂ D_α C_br : ℝ}
    (hc₂ : 0 < c₂) (hCbr : 0 < C_br)
    {x Q R N₁ N₂ N₃ M Δ₁ Δ₂ Δ₃ A₁ B₁ A₂ B₂ A₃ B₃ : ℝ}
    (hx16 : 16 ≤ x) (hlogx_ge2 : 2 ≤ Real.log x) (hM : 1 / 2 ≤ M)
    (hN3_ge1 : 1 ≤ N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁) (hN1_le_x : N₁ ≤ x)
    (hprod_hi : N₁ * N₂ * N₃ * M ≤ c₂ * x)
    (hΔ1_pos : 0 < Δ₁) (hΔ2_pos : 0 < Δ₂) (hΔ3_pos : 0 < Δ₃)
    (hAB1 : A₁ ≤ B₁) (hAB2 : A₂ ≤ B₂) (hAB3 : A₃ ≤ B₃)
    {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ}
    (hL1 : ⌊N₁⌋₊ ≤ L₁) (hU1 : U₁ ≤ ⌊2 * N₁⌋₊)
    (hL2 : ⌊N₂⌋₊ ≤ L₂) (hU2 : U₂ ≤ ⌊2 * N₂⌋₊)
    (hL3 : ⌊N₃⌋₊ ≤ L₃) (hU3 : U₃ ≤ ⌊2 * N₃⌋₊)
    (α_lo : ℕ → ℂ) (lamP lamM : ℕ → ℝ)
    (hsum_αlo : (∑ m ∈ dyadicIoc M, ‖α_lo m‖) ≤ (2 * M) * (Real.log x + 1) ^ D_α)
    (hlamP_supp : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hlamM_supp : ∀ d, lamM d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hlam_abs : ∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1)
    (hlam_diff_nn : ∀ d, 0 ≤ lamP d - lamM d)
    (hlam_rough : ∀ n : ℕ, 1 ≤ n → IsRoughGe (z0Param x) n →
      (∑ d ∈ n.divisors, lamP d) = 1 ∧ (∑ d ∈ n.divisors, lamM d) = 1)
    (hlam_nrough : ∀ n : ℕ, 1 ≤ n → ¬ IsRoughGe (z0Param x) n →
      (∑ d ∈ n.divisors, lamM d) ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hlam_sum : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
      C_br / (Real.log x) ^ (2 * A + 2 * (h5TripleDivisorMain_l1LogExp k_tot : ℝ) + (D_α + 1) + 20 + D_α + 5))
    (hA_br_pos : 0 < 2 * A + 2 * (h5TripleDivisorMain_l1LogExp k_tot : ℝ) + (D_α + 1) + 20 + D_α + 5)
    (hl1_3_x :
      ∀ (w₁' w₂' w₃' : ℕ → ℂ) {B₁' B₂' B₃' : ℝ},
        0 ≤ B₁' → 0 ≤ B₂' → 0 ≤ B₃' →
        (Real.log x + 1) ^ D_α * B₁' * B₂' * B₃' ≤ (Real.log x + 1) ^ (D_α + 1) →
        (∀ n ∈ Finset.Icc L₁ U₁, ‖w₁' n‖ ≤ B₁' * (n.divisors.card : ℝ) ^ 1) →
        (∀ n ∈ Finset.Icc L₂ U₂, ‖w₂' n‖ ≤ B₂' * (n.divisors.card : ℝ) ^ 1) →
        (∀ n ∈ Finset.Icc L₃ U₃, ‖w₃' n‖ ≤ B₃' * (n.divisors.card : ℝ) ^ 1) →
        (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
          (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) ≤
          256 * C_br * (2 : ℝ) ^ (2 * A + 2 * (h5TripleDivisorMain_l1LogExp k_tot : ℝ) + (D_α + 1) + 20 + D_α + 5) * c₂ * x /
            (Real.log x + 1) ^ (2 * A + 2 * (h5TripleDivisorMain_l1LogExp k_tot : ℝ) + (D_α + 1) + 20) →
        (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
            ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                w₁' n₁ * w₂' n₂ * w₃' n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
          x / (Real.log x) ^ A) :
    let Q1F := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
    let R1F := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
    let I_r (n : ℕ) : ℂ := if IsRoughGe (z0Param x) n then 1 else 0
    let t₁ (n : ℕ) : ℂ := trapBumpC A₁ B₁ Δ₁ (n : ℝ)
    let t₂ (n : ℕ) : ℂ := trapBumpC A₂ B₂ Δ₂ (n : ℝ)
    let t₃ (n : ℕ) : ℂ := trapBumpC A₃ B₃ Δ₃ (n : ℝ)
    let s_br (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (lamP d : ℂ)
    (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
        ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
          ((t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) -
           (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃)) *
            apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
      3 * (x / (Real.log x) ^ A) := by
  intro Q1F R1F I_r t₁ t₂ t₃ s_br
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith only [hlogx_ge2]
  have hlog_ge2 : 2 ≤ Real.log x + 1 := by linarith only [hlogx_ge2]
  have hlog_pos : 0 < Real.log x + 1 := by linarith only [hlog_ge1]
  have hN2_ge1 : 1 ≤ N₂ := hN3_ge1.trans hN32
  have hN1_ge1 : 1 ≤ N₁ := hN2_ge1.trans hN21
  have hN3_pos : 0 < N₃ := by linarith only [hN3_ge1]
  have hN2_pos : 0 < N₂ := by linarith only [hN2_ge1]
  have hN1_pos : 0 < N₁ := by linarith only [hN1_ge1]
  let E_pow_3 : ℝ := 2 * A + 2 * (h5TripleDivisorMain_l1LogExp k_tot : ℝ) + (D_α + 1) + 20
  let A_br : ℝ := E_pow_3 + D_α + 5
  let T_α : ℝ := (Real.log x + 1) ^ D_α
  have hTα_pos : 0 < T_α := Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) D_α
  have hI_sub (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
      Finset.Icc L U ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hN1')
    exact mem_Icc.mpr ⟨by omega, hhi.trans hU⟩
  have hI_card (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
      ((Finset.Icc L U).card : ℝ) ≤ 2 * N := by
    have h1 : (Finset.Icc L U).card ≤ (Finset.Icc 1 ⌊2 * N⌋₊).card := card_le_card (hI_sub N L U hN1' hL hU)
    have h2 : (Finset.Icc 1 ⌊2 * N⌋₊).card = ⌊2 * N⌋₊ := by simp
    exact (by exact_mod_cast h1.trans_eq h2 : ((Finset.Icc L U).card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by linarith only [hN1']))
  have hIr_1 (n : ℕ) : ‖I_r n‖ ≤ 1 := by dsimp only [I_r]; split_ifs <;> simp
  have ht_pt (A' B' Δ : ℝ) (hAB' : A' ≤ B') (hΔp : 0 < Δ) (n : ℕ) :
      ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (h5TripleDivisorMain_norm_trapBumpC_le_one hAB' hΔp (n : ℝ)) (hIr_1 n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht_sum (N A' B' Δ : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊)
      (hAB' : A' ≤ B') (hΔp : 0 < Δ) :
      (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖) ≤ 2 * N :=
    (sum_le_sum fun n _ => ht_pt A' B' Δ hAB' hΔp n).trans
      (by rw [sum_const, nsmul_eq_mul, mul_one]; exact hI_card N L U hN1' hL hU)
  have hs_pt (A' B' Δ : ℝ) (hAB' : A' ≤ B') (hΔp : 0 < Δ) (n : ℕ) :
      ‖trapBumpC A' B' Δ (n : ℝ) * s_br n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 1 := by
    rw [norm_mul, one_mul, pow_one]
    have h1 := h5TripleDivisorMain_norm_trapBumpC_le_one hAB' hΔp (n : ℝ)
    have h2 : ‖s_br n‖ ≤ (n.divisors.card : ℝ) := by
      calc ‖s_br n‖ ≤ ∑ d ∈ n.divisors, ‖(lamP d : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum fun d _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact (hlam_abs d).1
        _ = (n.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hIr_pt1 (A' B' Δ : ℝ) (hAB' : A' ≤ B') (hΔp : 0 < Δ) (n : ℕ) (hn1 : 1 ≤ n) :
      ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 1 := by
    have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    exact (ht_pt A' B' Δ hAB' hΔp n).trans (by rw [pow_one, one_mul]; exact htau1)
  have hdiff_pt (A' B' Δ : ℝ) (hAB' : A' ≤ B') (hΔp : 0 < Δ) (n : ℕ) (hn1 : 1 ≤ n) :
      ‖trapBumpC A' B' Δ (n : ℝ) * (I_r n - s_br n)‖ ≤ 2 * (n.divisors.card : ℝ) ^ 1 := by
    have h1 := h5TripleDivisorMain_norm_trapBumpC_le_one hAB' hΔp (n : ℝ)
    have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    have h2 : ‖I_r n‖ ≤ (n.divisors.card : ℝ) := (hIr_1 n).trans htau1
    have h3 : ‖s_br n‖ ≤ (n.divisors.card : ℝ) := by
      calc ‖s_br n‖ ≤ ∑ d ∈ n.divisors, ‖(lamP d : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum fun d _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact (hlam_abs d).1
        _ = (n.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    rw [norm_mul, pow_one]
    exact (mul_le_mul h1 ((norm_sub_le _ _).trans (by linarith only [h2, h3])) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs_l1 (N A' B' Δ : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hN_le : N ≤ x) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊)
      (hAB' : A' ≤ B') (hΔp : 0 < Δ) :
      (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * s_br n‖) ≤ 8 * N * (Real.log x + 1) ^ 2 := by
    have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hN1'])
    have hlog2N : Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 ≤ 2 * (Real.log x + 1) := by
      have h1 : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by linarith only [hN1'])).trans (by nlinarith only [hN_le, hx16])
      have h2 := Real.log_le_log (by exact_mod_cast h2N1 : (0 : ℝ) < (⌊2 * N⌋₊ : ℝ)) h1
      rw [Real.log_pow, Nat.cast_ofNat] at h2; linarith only [h2]
    have hlog2N_nn : 0 ≤ Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2N1
      linarith only [Real.log_nonneg h1]
    calc
      (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * s_br n‖)
        ≤ ∑ n ∈ Finset.Icc L U, (n.divisors.card : ℝ) ^ 1 :=
          sum_le_sum fun n _ => by simpa only [one_mul] using hs_pt A' B' Δ hAB' hΔp n
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, (n.divisors.card : ℝ) ^ 1 :=
          sum_le_sum_of_subset_of_nonneg (hI_sub N L U hN1' hL hU) fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 1
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1) ^ (2 ^ 1) := sum_divisors_pow_le_log 1 h2N1
      _ ≤ (2 * N) * (2 * (Real.log x + 1)) ^ 2 :=
          mul_le_mul (Nat.floor_le (by linarith only [hN1']))
            (pow_le_pow_left₀ hlog2N_nn hlog2N 2)
            (sq_nonneg _) (by linarith only [hN1'])
      _ = 8 * N * (Real.log x + 1) ^ 2 := by ring
  have hdiff_l1 (N A' B' Δ : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊)
      (hAB' : A' ≤ B') (hΔp : 0 < Δ) :
      (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * (I_r n - s_br n)‖) ≤
      2 * C_br * (2 : ℝ) ^ A_br * N / (Real.log x + 1) ^ A_br :=
    prop_brun_diff_l1 hA_br_pos hCbr hlogx_ge2 hN1' hL hU hAB' hΔp lamP lamM
      hlamP_supp hlamM_supp hlam_diff_nn hlam_rough hlam_nrough hlam_sum
  have hbr_tele (w₁' w₂' w₃' : ℕ → ℂ) {B₁' B₂' B₃' : ℝ}
      (hB1' : 0 ≤ B₁') (hB2' : 0 ≤ B₂') (hB3' : 0 ≤ B₃') (hBprod' : B₁' * B₂' * B₃' ≤ 2)
      (hw1 : ∀ n ∈ Finset.Icc L₁ U₁, ‖w₁' n‖ ≤ B₁' * (n.divisors.card : ℝ) ^ 1)
      (hw2 : ∀ n ∈ Finset.Icc L₂ U₂, ‖w₂' n‖ ≤ B₂' * (n.divisors.card : ℝ) ^ 1)
      (hw3 : ∀ n ∈ Finset.Icc L₃ U₃, ‖w₃' n‖ ≤ B₃' * (n.divisors.card : ℝ) ^ 1)
      (hl1_w : (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) * (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) *
        (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) ≤
        128 * C_br * (2 : ℝ) ^ A_br * N₁ * N₂ * N₃ * (Real.log x + 1) ^ 4 / (Real.log x + 1) ^ A_br) :
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            w₁' n₁ * w₂' n₂ * w₃' n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
      x / (Real.log x) ^ A := by
    have hBtot : T_α * B₁' * B₂' * B₃' ≤ (Real.log x + 1) ^ (D_α + 1) := by
      have hrhs : (Real.log x + 1) ^ (D_α + 1) = (Real.log x + 1) ^ D_α * (Real.log x + 1) := by
        rw [Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_one]
      dsimp only [T_α]
      rw [hrhs, mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hBprod')
          (Real.rpow_nonneg (by linarith only [hlog_ge1]) _)).trans
        (mul_le_mul_of_nonneg_left hlog_ge2 (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
    have hl1_all :
        (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
          (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) ≤
        256 * C_br * (2 : ℝ) ^ A_br * c₂ * x / (Real.log x + 1) ^ E_pow_3 := by
      have hmul := mul_le_mul hsum_αlo hl1_w
        (mul_nonneg (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
          (sum_nonneg fun _ _ => norm_nonneg _))
        (mul_nonneg (by linarith only [hM]) hTα_pos.le)
      have hassoc : (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
          (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) =
          (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * ((∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
            (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖)) := by ring
      rw [hassoc]
      have hlog_cancel : T_α * (Real.log x + 1) ^ 4 / (Real.log x + 1) ^ A_br ≤ 1 / (Real.log x + 1) ^ E_pow_3 := by
        have hden : (Real.log x + 1) ^ A_br =
            (Real.log x + 1) ^ E_pow_3 * (Real.log x + 1) ^ D_α * (Real.log x + 1) ^ (5 : ℝ) := by
          dsimp only [A_br]
          rw [Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_add (by linarith only [hlog_ge1])]
        have h45 : (Real.log x + 1) ^ (4 : ℕ) ≤ (Real.log x + 1) ^ (5 : ℝ) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have hne : (Real.log x + 1) ^ D_α ≠ 0 := (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne'
        have heq : (Real.log x + 1) ^ D_α * (Real.log x + 1) ^ (4 : ℕ) /
            ((Real.log x + 1) ^ E_pow_3 * (Real.log x + 1) ^ D_α * (Real.log x + 1) ^ (5 : ℝ)) =
            (Real.log x + 1) ^ (4 : ℕ) / ((Real.log x + 1) ^ E_pow_3 * (Real.log x + 1) ^ (5 : ℝ)) :=
          (fun d p4 pe p5 (hd : d ≠ 0) => by field_simp [hd])
            ((Real.log x + 1) ^ D_α) ((Real.log x + 1) ^ (4 : ℕ))
            ((Real.log x + 1) ^ E_pow_3) ((Real.log x + 1) ^ (5 : ℝ)) hne
        dsimp only [T_α]
        rw [hden, heq,
          div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)
            (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _))
            (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _), one_mul]
        rw [mul_comm ((Real.log x + 1) ^ (4 : ℕ))]
        exact mul_le_mul_of_nonneg_left h45 (Real.rpow_nonneg (by linarith only [hlog_ge1]) _)
      have hrew : (2 * M * T_α) * (128 * C_br * (2 : ℝ) ^ A_br * N₁ * N₂ * N₃ * (Real.log x + 1) ^ 4 / (Real.log x + 1) ^ A_br) =
          (256 * C_br * (2 : ℝ) ^ A_br * (N₁ * N₂ * N₃ * M)) * (T_α * (Real.log x + 1) ^ 4 / (Real.log x + 1) ^ A_br) := by ring
      refine (hmul.trans_eq hrew).trans ?_
      have hcoef_nn : 0 ≤ 256 * C_br * (2 : ℝ) ^ A_br :=
        mul_nonneg (mul_nonneg (by norm_num) hCbr.le) (Real.rpow_nonneg zero_le_two _)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (a := 256 * C_br * (2 : ℝ) ^ A_br) hprod_hi hcoef_nn) hlog_cancel
        (div_nonneg (mul_nonneg hTα_pos.le (pow_nonneg (by linarith only [hlog_ge1]) 4))
          (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
        (mul_nonneg hcoef_nn (mul_nonneg hc₂.le hx_pos.le))).trans_eq (by ring)
    exact hl1_3_x w₁' w₂' w₃' hB1' hB2' hB3' hBtot hw1 hw2 hw3 hl1_all
  have h1_le_log2 : (1 : ℝ) ≤ (Real.log x + 1) ^ 2 := one_le_pow₀ hlog_ge1
  have hI_l1_le (N A' B' Δ : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊)
      (hAB' : A' ≤ B') (hΔp : 0 < Δ) :
      (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖) ≤ 8 * N * (Real.log x + 1) ^ 2 := by
    calc (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖)
        ≤ 2 * N := ht_sum N A' B' Δ L U hN1' hL hU hAB' hΔp
      _ ≤ 2 * N * (Real.log x + 1) ^ 2 := le_mul_of_one_le_right (by linarith only [hN1']) h1_le_log2
      _ ≤ 8 * N * (Real.log x + 1) ^ 2 := by nlinarith only [hN1', h1_le_log2]
  have hI1_sub := hI_sub N₁ L₁ U₁ hN1_ge1 hL1 hU1
  have hI2_sub := hI_sub N₂ L₂ U₂ hN2_ge1 hL2 hU2
  have hI3_sub := hI_sub N₃ L₃ U₃ hN3_ge1 hL3 hU3
  have hB1 := hbr_tele (fun n => t₁ n * (I_r n - s_br n)) (fun n => t₂ n * I_r n) (fun n => t₃ n * I_r n)
    zero_le_two zero_le_one zero_le_one (by norm_num)
    (fun n hn => hdiff_pt A₁ B₁ Δ₁ hAB1 hΔ1_pos n (by have := (mem_Icc.mp (hI1_sub hn)).1; omega))
    (fun n hn => hIr_pt1 A₂ B₂ Δ₂ hAB2 hΔ2_pos n (by have := (mem_Icc.mp (hI2_sub hn)).1; omega))
    (fun n hn => hIr_pt1 A₃ B₃ Δ₃ hAB3 hΔ3_pos n (by have := (mem_Icc.mp (hI3_sub hn)).1; omega))
    (by
      have h1 := mul_le_mul (mul_le_mul (hdiff_l1 N₁ A₁ B₁ Δ₁ L₁ U₁ hN1_ge1 hL1 hU1 hAB1 hΔ1_pos)
        (hI_l1_le N₂ A₂ B₂ Δ₂ L₂ U₂ hN2_ge1 hL2 hU2 hAB2 hΔ2_pos)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        (hI_l1_le N₃ A₃ B₃ Δ₃ L₃ U₃ hN3_ge1 hL3 hU3 hAB3 hΔ3_pos)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact h1.trans_eq (by ring))
  have hB2 := hbr_tele (fun n => t₁ n * s_br n) (fun n => t₂ n * (I_r n - s_br n)) (fun n => t₃ n * I_r n)
    zero_le_one zero_le_two zero_le_one (by norm_num)
    (fun n _ => hs_pt A₁ B₁ Δ₁ hAB1 hΔ1_pos n)
    (fun n hn => hdiff_pt A₂ B₂ Δ₂ hAB2 hΔ2_pos n (by have := (mem_Icc.mp (hI2_sub hn)).1; omega))
    (fun n hn => hIr_pt1 A₃ B₃ Δ₃ hAB3 hΔ3_pos n (by have := (mem_Icc.mp (hI3_sub hn)).1; omega))
    (by
      have h1 := mul_le_mul (mul_le_mul (hs_l1 N₁ A₁ B₁ Δ₁ L₁ U₁ hN1_ge1 hN1_le_x hL1 hU1 hAB1 hΔ1_pos)
        (hdiff_l1 N₂ A₂ B₂ Δ₂ L₂ U₂ hN2_ge1 hL2 hU2 hAB2 hΔ2_pos)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        (hI_l1_le N₃ A₃ B₃ Δ₃ L₃ U₃ hN3_ge1 hL3 hU3 hAB3 hΔ3_pos)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact h1.trans_eq (by ring))
  have hB3 := hbr_tele (fun n => t₁ n * s_br n) (fun n => t₂ n * s_br n) (fun n => t₃ n * (I_r n - s_br n))
    zero_le_one zero_le_one zero_le_two (by norm_num)
    (fun n _ => hs_pt A₁ B₁ Δ₁ hAB1 hΔ1_pos n)
    (fun n _ => hs_pt A₂ B₂ Δ₂ hAB2 hΔ2_pos n)
    (fun n hn => hdiff_pt A₃ B₃ Δ₃ hAB3 hΔ3_pos n (by have := (mem_Icc.mp (hI3_sub hn)).1; omega))
    (by
      have h1 := mul_le_mul (mul_le_mul (hs_l1 N₁ A₁ B₁ Δ₁ L₁ U₁ hN1_ge1 hN1_le_x hL1 hU1 hAB1 hΔ1_pos)
        (hs_l1 N₂ A₂ B₂ Δ₂ L₂ U₂ hN2_ge1 (hN21.trans hN1_le_x) hL2 hU2 hAB2 hΔ2_pos)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        (hdiff_l1 N₃ A₃ B₃ Δ₃ L₃ U₃ hN3_ge1 hL3 hU3 hAB3 hΔ3_pos)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact h1.trans_eq (by ring))
  have htri_br :
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            ((t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) -
             (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃)) *
              apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (t₁ n₁ * (I_r n₁ - s_br n₁)) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (t₁ n₁ * s_br n₁) * (t₂ n₂ * (I_r n₂ - s_br n₂)) * (t₃ n₃ * I_r n₃) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * (I_r n₃ - s_br n₃)) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have hdecomp :
        (∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            ((t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) -
             (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃)) *
              apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
        ((∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (t₁ n₁ * (I_r n₁ - s_br n₁)) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) +
        (∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (t₁ n₁ * s_br n₁) * (t₂ n₂ * (I_r n₂ - s_br n₂)) * (t₃ n₃ * I_r n₃) * apWeightC a (q * r) (m * n₁ * n₂ * n₃))) +
        (∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * (I_r n₃ - s_br n₃)) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) := by
      simp_rw [← sum_add_distrib, ← mul_add]
      refine sum_congr rfl fun m _ => congrArg (α_lo m * ·) ?_
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ => by ring
    rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith only [htri_br, hB1, hB2, hB3]




private lemma prop_large_x_bound (a : ℤ) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hA : 0 < A) (_hB₀ : 0 ≤ B₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q R N₁ N₂ N₃ M : ℝ), x₀ ≤ x →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
        x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R →
        Q ^ 7 * R ^ 9 < x ^ 4 → Q ^ 9 * R < x ^ ((32 : ℝ) / 7) → Q * R < x ^ ((11 : ℝ) / 21) →
        x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
        (1 : ℝ) / 2 ≤ M → c₁ * x ≤ N₁ * N₂ * N₃ * M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
        M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) →
        ∀ (α : ℕ → ℂ), DivisorBounded B₀ α →
          ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
            ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
            ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
            ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
            (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
                ‖tripleDivisorDisc a (q * r) x M
                    (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖) ≤
              10 * x / (Real.log x) ^ A := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let k_α : ℕ := Nat.ceil B₀
  let k_tot : ℕ := k_α + 10
  have hk6 : 6 ≤ k_tot := by dsimp only [k_tot]; omega
  let P_log : ℕ := h5TripleDivisorMain_l1LogExp k_tot

  let E_pow_1 : ℝ := 2 * A + 2 * (P_log : ℝ) + 0 + 20
  let D_α : ℝ := E_pow_1 + ((2 ^ (2 * k_α) : ℕ) : ℝ) + 1
  let E_pow_2 : ℝ := 2 * A + 2 * (P_log : ℝ) + D_α + 20
  let C_sm : ℝ := E_pow_2 + D_α + 1
  let E_pow_3 : ℝ := 2 * A + 2 * (P_log : ℝ) + (D_α + 1) + 20
  let A_br : ℝ := E_pow_3 + D_α + 5
  have hDα_nn : 0 ≤ D_α := by dsimp only [D_α, E_pow_1]; positivity
  have hCsm_nn : 0 ≤ C_sm := by dsimp only [C_sm, E_pow_2]; positivity
  have hAbr_pos : 0 < A_br := by dsimp only [A_br, E_pow_3]; positivity

  obtain ⟨x_1, hx_1, hl1_1⟩ := h5TripleDivisorMain_l1_err_conv4_to_logA a k_tot hA hc₂ le_rfl
    (C_E := 16 * c₂ * (2 : ℝ) ^ (2 ^ (2 * k_α))) (by positivity)
  obtain ⟨x_2, hx_2, hl1_2⟩ := h5TripleDivisorMain_l1_err_conv4_to_logA a k_tot hA hc₂ hDα_nn (C_E := 96 * c₂) (by positivity)
  obtain ⟨x_br, hx_br, C_br, hCbr, hbrun⟩ := brun_fundamental_lemma_ge A_br hAbr_pos
  obtain ⟨x_3, hx_3, hl1_3⟩ := h5TripleDivisorMain_l1_err_conv4_to_logA a k_tot hA hc₂ (by linarith : 0 ≤ D_α + 1)
    (C_E := 256 * C_br * (2 : ℝ) ^ A_br * c₂) (by positivity)
  obtain ⟨x_main, hx_main, hmain_bd⟩ := h5TripleDivisorMain_smooth_brun_sqfull_main a k_tot hε hε_le hA hc₁ hc₁₂ hCsm_nn hDα_nn hk6
  obtain ⟨x_sm_l, hx_sm_l, hlog_csm⟩ := eventually_log_add_one_rpow_le C_sm hCsm_nn (η := ε / 2) (by linarith)
  let x_big : ℝ := max (max (2 * c₂ + 16) (4 : ℝ)) (Real.exp 2)
  let x₀ : ℝ := max (max (max x_1 x_2) (max x_br x_3)) (max (max x_main x_sm_l) x_big)
  refine ⟨x₀, ((hx_1.trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro x Q R N₁ N₂ N₃ M hx hQ hR hQR_lo hQ7R9 hQ9R hQR_hi hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
    α hα L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3
  have hx_1' : x_1 ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_2' : x_2 ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_br' : x_br ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_3' : x_3 ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_main' : x_main ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx
  have hx_sml' : x_sm_l ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx
  have hx_big' : x_big ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx16 : 16 ≤ x := hx_1.trans hx_1'
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 2 ≤ x := (le_max_right _ _).trans hx_big'
    rwa [← Real.exp_le_exp, Real.exp_log hx_pos]
  have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith
  have hlog_ge2 : 2 ≤ Real.log x + 1 := by linarith
  have h2c2_x : 2 * c₂ ≤ x := by
    have : 2 * c₂ + 16 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_big'
    linarith
  have hN3_ge1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
  have hN2_ge1 : 1 ≤ N₂ := hN3_ge1.trans hN32
  have hN1_ge1 : 1 ≤ N₁ := hN2_ge1.trans hN21
  have hN3_pos : 0 < N₃ := by linarith
  have hN2_pos : 0 < N₂ := by linarith
  have hN1_pos : 0 < N₁ := by linarith
  have hM_le_c2x : M ≤ c₂ * x := by
    have h1 : 1 ≤ N₁ * N₂ * N₃ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1_ge1 hN2_ge1) hN3_ge1
    exact (le_mul_of_one_le_left (by linarith only [hM]) h1).trans hprod_hi
  have hα_k (m : ℕ) (hm : 1 ≤ m) : ‖α m‖ ≤ (m.divisors.card : ℝ) ^ k_α := by
    have htau1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    exact (hα m hm).trans ((Real.rpow_le_rpow_of_exponent_le htau1 (Nat.le_ceil B₀)).trans_eq (Real.rpow_natCast _ k_α))
  let Q1F := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  let R1F := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  let I_r (n : ℕ) : ℂ := if IsRoughGe (z0Param x) n then 1 else 0
  have hM_sub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm => by
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm; exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hI_sub (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
      Finset.Icc L U ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hN1')
    exact mem_Icc.mpr ⟨by omega, hhi.trans hU⟩
  have hI1_sub := hI_sub N₁ L₁ U₁ hN1_ge1 hL1 hU1
  have hI2_sub := hI_sub N₂ L₂ U₂ hN2_ge1 hL2 hU2
  have hI3_sub := hI_sub N₃ L₃ U₃ hN3_ge1 hL3 hU3
  have hI_card (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
      ((Finset.Icc L U).card : ℝ) ≤ 2 * N := by
    have h1 : (Finset.Icc L U).card ≤ (Finset.Icc 1 ⌊2 * N⌋₊).card := card_le_card (hI_sub N L U hN1' hL hU)
    have h2 : (Finset.Icc 1 ⌊2 * N⌋₊).card = ⌊2 * N⌋₊ := by simp
    exact (by exact_mod_cast h1.trans_eq h2 : ((Finset.Icc L U).card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hM_card : ((dyadicIoc M).card : ℝ) ≤ 2 * M := by
    have h1 : (dyadicIoc M).card ≤ ⌊2 * M⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))

  have hdisc_eq (q : ℕ) (β : ℕ → ℂ) :
      tripleDivisorDisc a q x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) β =
      ∑ m ∈ dyadicIoc M, β m *
        ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
          I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a q (m * n₁ * n₂ * n₃) := by
    unfold tripleDivisorDisc
    refine sum_congr rfl fun m _ => congrArg (β m * ·) ?_
    rw [sum_filter]
    refine sum_congr rfl fun n₁ _ => ?_
    by_cases h1 : IsRoughGe (z0Param x) n₁
    · simp only [eq_true h1, ↓reduceIte, I_r, one_mul]
      rw [sum_filter]
      refine sum_congr rfl fun n₂ _ => ?_
      by_cases h2 : IsRoughGe (z0Param x) n₂
      · simp only [eq_true h2, ↓reduceIte, one_mul]
        rw [sum_filter]
        refine sum_congr rfl fun n₃ _ => ?_
        by_cases h3 : IsRoughGe (z0Param x) n₃ <;> simp [h3]
      · simp only [eq_false h2, ↓reduceIte, zero_mul, sum_const_zero]
    · simp only [eq_false h1, ↓reduceIte, I_r, zero_mul, sum_const_zero]

  let T_α : ℝ := (Real.log x + 1) ^ D_α
  have hTα_pos : 0 < T_α := by dsimp only [T_α]; positivity
  let α_lo (m : ℕ) : ℂ := if ‖α m‖ ≤ T_α then α m else 0
  let α_hi (m : ℕ) : ℂ := if ‖α m‖ ≤ T_α then 0 else α m
  have hα_split (m : ℕ) : α m = α_lo m + α_hi m := by dsimp only [α_lo, α_hi]; split_ifs <;> simp
  have hα_lo_bd (m : ℕ) (_hm : m ∈ dyadicIoc M) : ‖α_lo m‖ ≤ T_α := by
    dsimp only [α_lo]; split_ifs with h; exact h; rw [norm_zero]; exact hTα_pos.le
  have hstep1_tri :
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖tripleDivisorDisc a (q * r) x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖) ≤
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_hi m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_; rw [← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [hdisc_eq (q * r) α]
    have hadd :
        (∑ m ∈ dyadicIoc M, α m * ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
          I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
        (∑ m ∈ dyadicIoc M, α_hi m * ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
          I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) +
        (∑ m ∈ dyadicIoc M, α_lo m * ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
          I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => by rw [hα_split m]; ring
    rw [hadd]; exact norm_add_le _ _
  have hstep1_hi :
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_hi m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
      x / (Real.log x) ^ A := by
    have hIr_1 : ∀ n, ‖I_r n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0 := fun n => by
      dsimp only [I_r]; rw [pow_zero, mul_one]; split_ifs <;> simp
    have hαhi_pt : ∀ m ∈ dyadicIoc M, ‖α_hi m‖ ≤ 1 * (m.divisors.card : ℝ) ^ k_α := fun m hm => by
      rw [one_mul]
      by_cases h : ‖α m‖ ≤ T_α
      · simp only [α_hi, eq_true h, ↓reduceIte, norm_zero]
        exact pow_nonneg (Nat.cast_nonneg _) k_α
      · simp only [α_hi, eq_false h, ↓reduceIte]
        exact hα_k m (by have := (mem_Ioc.mp hm).1; omega)
    have hsum_hi : (∑ m ∈ dyadicIoc M, ‖α_hi m‖) ≤
        (2 * M) * (2 : ℝ) ^ (2 ^ (2 * k_α)) / (Real.log x + 1) ^ E_pow_1 := by
      have h2M1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hM])
      have h2M_x2 : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by linarith only [hM])).trans (by nlinarith only [hM_le_c2x, h2c2_x, hx_pos])
      have hlog2M : Real.log ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 ≤ 2 * (Real.log x + 1) := by
        have h1 := Real.log_le_log (by exact_mod_cast h2M1 : (0 : ℝ) < (⌊2 * M⌋₊ : ℝ)) h2M_x2
        rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1]
      have hpt_hi (m : ℕ) (hm : m ∈ dyadicIoc M) : ‖α_hi m‖ ≤ ((m.divisors.card : ℝ) ^ (2 * k_α)) / T_α := by
        by_cases h : ‖α m‖ ≤ T_α
        · simp only [α_hi, eq_true h, ↓reduceIte, norm_zero]
          exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hTα_pos.le
        · simp only [α_hi, eq_false h, ↓reduceIte]
          push Not at h
          have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
          have h1 : ‖α m‖ ≤ ‖α m‖ ^ 2 / T_α := by
            rw [le_div_iff₀ hTα_pos, sq]; exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
          have h2 : ‖α m‖ ^ 2 ≤ (m.divisors.card : ℝ) ^ (2 * k_α) := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hα_k m hm1) 2
            rw [← pow_mul, mul_comm k_α 2] at this; exact this
          exact h1.trans (div_le_div_of_nonneg_right h2 hTα_pos.le)
      calc
        (∑ m ∈ dyadicIoc M, ‖α_hi m‖)
          ≤ ∑ m ∈ dyadicIoc M, ((m.divisors.card : ℝ) ^ (2 * k_α)) / T_α := sum_le_sum hpt_hi
        _ = (∑ m ∈ dyadicIoc M, (m.divisors.card : ℝ) ^ (2 * k_α)) / T_α := (sum_div _ _ _).symm
        _ ≤ (∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, (m.divisors.card : ℝ) ^ (2 * k_α)) / T_α :=
            div_le_div_of_nonneg_right
              (sum_le_sum_of_subset_of_nonneg hM_sub fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _) hTα_pos.le
        _ ≤ ((⌊2 * M⌋₊ : ℝ) * (Real.log ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1) ^ (2 ^ (2 * k_α))) / T_α :=
            div_le_div_of_nonneg_right (sum_divisors_pow_le_log (2 * k_α) h2M1) hTα_pos.le
        _ ≤ ((2 * M) * (2 * (Real.log x + 1)) ^ (2 ^ (2 * k_α))) / T_α := by
            have hlog2M_nn : 0 ≤ Real.log ((⌊2 * M⌋₊ : ℕ) : ℝ) + 1 := by
              have h1 : (1 : ℝ) ≤ ((⌊2 * M⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2M1
              linarith only [Real.log_nonneg h1]
            refine div_le_div_of_nonneg_right (mul_le_mul (Nat.floor_le (by linarith only [hM]))
              (pow_le_pow_left₀ hlog2M_nn hlog2M _)
              (pow_nonneg hlog2M_nn _) (by linarith only [hM])) hTα_pos.le
        _ ≤ (2 * M) * (2 : ℝ) ^ (2 ^ (2 * k_α)) / (Real.log x + 1) ^ E_pow_1 := by
            rw [mul_pow]; dsimp only [T_α, D_α]
            rw [Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_add (by linarith only [hlog_ge1]),
              Real.rpow_natCast, Real.rpow_one]
            have h1 : (2 * M) * ((2 : ℝ) ^ (2 ^ (2 * k_α)) * (Real.log x + 1) ^ (2 ^ (2 * k_α))) /
                ((Real.log x + 1) ^ E_pow_1 * (Real.log x + 1) ^ (2 ^ (2 * k_α)) * (Real.log x + 1)) =
                (2 * M) * (2 : ℝ) ^ (2 ^ (2 * k_α)) / ((Real.log x + 1) ^ E_pow_1 * (Real.log x + 1)) := by
              have hne : (Real.log x + 1) ^ (2 ^ (2 * k_α)) ≠ 0 := (pow_pos (by linarith only [hlog_ge1]) _).ne'
              field_simp [hne]
            rw [h1]
            exact div_le_div_of_nonneg_left
              (mul_nonneg (by linarith only [hM]) (pow_nonneg zero_le_two _))
              (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)
              (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith only [hlog_ge1]) _) hlog_ge1)
    have hIr_sum (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
        (∑ n ∈ Finset.Icc L U, ‖I_r n‖) ≤ 2 * N :=
      (sum_le_sum fun n _ => by simpa only [pow_zero, mul_one] using hIr_1 n).trans
        (by rw [sum_const, nsmul_eq_mul, mul_one]; exact hI_card N L U hN1' hL hU)
    have hl1_prod :
        (∑ m ∈ dyadicIoc M, ‖α_hi m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖I_r n₁‖) *
          (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖I_r n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖I_r n₃‖) ≤
        16 * c₂ * (2 : ℝ) ^ (2 ^ (2 * k_α)) * x / (Real.log x + 1) ^ E_pow_1 := by
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul hsum_hi (hIr_sum N₁ L₁ U₁ hN1_ge1 hL1 hU1)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        (hIr_sum N₂ L₂ U₂ hN2_ge1 hL2 hU2) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
        (hIr_sum N₃ L₃ U₃ hN3_ge1 hL3 hU3) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      have hrew : ∀ (m n1 n2 n3 p d : ℝ), (2 * m * p / d) * (2 * n1) * (2 * n2) * (2 * n3) =
          16 * (n1 * n2 * n3 * m) * p / d := fun _ _ _ _ _ _ => by ring
      rw [hrew] at h1
      have hstep := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_hi (by norm_num : (0 : ℝ) ≤ 16))
          (pow_nonneg zero_le_two (2 ^ (2 * k_α))))
        (Real.rpow_nonneg (by linarith only [hlog_ge1] : (0 : ℝ) ≤ Real.log x + 1) E_pow_1)
      exact (h1.trans hstep).trans_eq
        ((fun a b c d : ℝ => (by ring : 16 * (a * b) * c / d = 16 * a * c * b / d))
          c₂ x ((2 : ℝ) ^ (2 ^ (2 * k_α))) ((Real.log x + 1) ^ E_pow_1))
    exact hl1_1 x Q R N₁ N₂ N₃ M hx_1' hQ hR hQR_hi hM hN1_ge1 hN2_ge1 hN3_ge1 hprod_hi
      (dyadicIoc M) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α_hi I_r I_r I_r
      hM_sub hI1_sub hI2_sub hI3_sub zero_le_one zero_le_one zero_le_one zero_le_one
      (by simp) (by dsimp only [k_tot]; omega) hαhi_pt (fun n _ => hIr_1 n) (fun n _ => hIr_1 n) (fun n _ => hIr_1 n) hl1_prod

  have hstep_lo :
      (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
      9 * x / (Real.log x) ^ A := by
    let Δ₁ : ℝ := N₁ / (Real.log x + 1) ^ C_sm
    let Δ₂ : ℝ := N₂ / (Real.log x + 1) ^ C_sm
    let Δ₃ : ℝ := N₃ / (Real.log x + 1) ^ C_sm
    let A₁ : ℝ := (L₁ : ℝ) + 5 * Δ₁; let B₁ : ℝ := (U₁ : ℝ) - 5 * Δ₁
    let A₂ : ℝ := (L₂ : ℝ) + 5 * Δ₂; let B₂ : ℝ := (U₂ : ℝ) - 5 * Δ₂
    let A₃ : ℝ := (L₃ : ℝ) + 5 * Δ₃; let B₃ : ℝ := (U₃ : ℝ) - 5 * Δ₃
    have hΔ_ge1 (N : ℝ) (hN : x ^ ε ≤ N) : 1 ≤ N / (Real.log x + 1) ^ C_sm := by
      rw [one_le_div (by positivity)]
      exact (hlog_csm x hx_sml').trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hN)
    have hΔ1_ge1 : 1 ≤ Δ₁ := hΔ_ge1 N₁ (hN3.trans (hN32.trans hN21))
    have hΔ2_ge1 : 1 ≤ Δ₂ := hΔ_ge1 N₂ (hN3.trans hN32)
    have hΔ3_ge1 : 1 ≤ Δ₃ := hΔ_ge1 N₃ hN3
    have hsum_αlo : (∑ m ∈ dyadicIoc M, ‖α_lo m‖) ≤ (2 * M) * T_α := by
      calc (∑ m ∈ dyadicIoc M, ‖α_lo m‖) ≤ ∑ _m ∈ dyadicIoc M, T_α := sum_le_sum hα_lo_bd
        _ = ((dyadicIoc M).card : ℝ) * T_α := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * M) * T_α := mul_le_mul_of_nonneg_right hM_card hTα_pos.le
    have hIr_1 : ∀ n, ‖I_r n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0 := fun n => by
      dsimp only [I_r]; rw [pow_zero, mul_one]; split_ifs <;> simp
    have hIr_sum (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
        (∑ n ∈ Finset.Icc L U, ‖I_r n‖) ≤ 2 * N :=
      (sum_le_sum fun n _ => by simpa only [pow_zero, mul_one] using hIr_1 n).trans
        (by rw [sum_const, nsmul_eq_mul, mul_one]; exact hI_card N L U hN1' hL hU)
    have hTα_div : T_α / (Real.log x + 1) ^ C_sm ≤ 1 / (Real.log x + 1) ^ E_pow_2 := by
      have hden : (Real.log x + 1) ^ C_sm =
          (Real.log x + 1) ^ E_pow_2 * (Real.log x + 1) ^ D_α * (Real.log x + 1) := by
        dsimp only [C_sm]
        rw [Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_one]
      have h1 : (Real.log x + 1) ^ D_α / ((Real.log x + 1) ^ E_pow_2 * (Real.log x + 1) ^ D_α * (Real.log x + 1)) =
          1 / ((Real.log x + 1) ^ E_pow_2 * (Real.log x + 1)) := by
        have hne : (Real.log x + 1) ^ D_α ≠ 0 := (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne'
        exact (fun d pe p1 (hd : d ≠ 0) => by field_simp [hd])
          ((Real.log x + 1) ^ D_α) ((Real.log x + 1) ^ E_pow_2) (Real.log x + 1) hne
      dsimp only [T_α]
      rw [hden, h1]
      exact div_le_div_of_nonneg_left zero_le_one
        (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)
        (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith only [hlog_ge1]) _) hlog_ge1)
    by_cases hAB : A₁ ≤ B₁ ∧ A₂ ≤ B₂ ∧ A₃ ≤ B₃
    ·
      obtain ⟨hAB1, hAB2, hAB3⟩ := hAB
      let t₁ (n : ℕ) : ℂ := trapBumpC A₁ B₁ Δ₁ (n : ℝ)
      let t₂ (n : ℕ) : ℂ := trapBumpC A₂ B₂ Δ₂ (n : ℝ)
      let t₃ (n : ℕ) : ℂ := trapBumpC A₃ B₃ Δ₃ (n : ℝ)

      have hstrip_bd (N : ℝ) (L U : ℕ) (hΔ_ge : 1 ≤ N / (Real.log x + 1) ^ C_sm)
          (hAB' : (L : ℝ) + 5 * (N / (Real.log x + 1) ^ C_sm) ≤ (U : ℝ) - 5 * (N / (Real.log x + 1) ^ C_sm)) :
          let Δ := N / (Real.log x + 1) ^ C_sm
          let A' := (L : ℝ) + 5 * Δ
          let B' := (U : ℝ) - 5 * Δ
          (∀ n : ℕ, ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0) ∧
          (∑ n ∈ Finset.Icc L U, ‖(1 - trapBumpC A' B' Δ (n : ℝ)) * I_r n‖) ≤ 12 * Δ :=
        prop_strip_bd hΔ_ge hAB' I_r (fun n => by simpa only [pow_zero, mul_one] using hIr_1 n)
      have ht_pt (A' B' Δ : ℝ) (hAB' : A' ≤ B') (hΔp : 0 < Δ) (n : ℕ) :
          ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0 := by
        rw [pow_zero, mul_one, norm_mul]
        have h1 := h5TripleDivisorMain_norm_trapBumpC_le_one hAB' hΔp (n : ℝ)
        have h2 : ‖I_r n‖ ≤ 1 := by simpa only [pow_zero, mul_one] using hIr_1 n
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have ht_sum (N A' B' Δ : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊)
          (hAB' : A' ≤ B') (hΔp : 0 < Δ) :
          (∑ n ∈ Finset.Icc L U, ‖trapBumpC A' B' Δ (n : ℝ) * I_r n‖) ≤ 2 * N :=
        (sum_le_sum fun n _ => by simpa only [pow_zero, mul_one] using ht_pt A' B' Δ hAB' hΔp n).trans
          (by rw [sum_const, nsmul_eq_mul, mul_one]; exact hI_card N L U hN1' hL hU)

      have hsm_err :
          (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                (I_r n₁ * I_r n₂ * I_r n₃ - (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃)) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
          3 * (x / (Real.log x) ^ A) := by
        have hst1 := hstrip_bd N₁ L₁ U₁ hΔ1_ge1 hAB1
        have hst2 := hstrip_bd N₂ L₂ U₂ hΔ2_ge1 hAB2
        have hst3 := hstrip_bd N₃ L₃ U₃ hΔ3_ge1 hAB3
        have htele (w₁' w₂' w₃' : ℕ → ℂ)
            (hw1 : ∀ n ∈ Finset.Icc L₁ U₁, ‖w₁' n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0)
            (hw2 : ∀ n ∈ Finset.Icc L₂ U₂, ‖w₂' n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0)
            (hw3 : ∀ n ∈ Finset.Icc L₃ U₃, ‖w₃' n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 0)
            (hl1_w : (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) * (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) *
              (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) ≤ 48 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm) :
            (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  w₁' n₁ * w₂' n₂ * w₃' n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
            x / (Real.log x) ^ A := by
          have hl1_all :
              (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
                (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) ≤
              96 * c₂ * x / (Real.log x + 1) ^ E_pow_2 := by
            have hmul := mul_le_mul hsum_αlo hl1_w (by positivity) (by positivity)
            have hassoc : (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
                (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖) =
                (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * ((∑ n₁ ∈ Finset.Icc L₁ U₁, ‖w₁' n₁‖) *
                  (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖w₂' n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖w₃' n₃‖)) := by ring
            rw [hassoc]
            have hrew : (2 * M * T_α) * (48 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm) =
                (96 * (N₁ * N₂ * N₃ * M)) * (T_α / (Real.log x + 1) ^ C_sm) := by ring
            refine (hmul.trans_eq hrew).trans ?_
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hprod_hi (by norm_num : (0 : ℝ) ≤ 96)) hTα_div
              (div_nonneg hTα_pos.le (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
              (mul_nonneg (by norm_num) (mul_nonneg hc₂.le hx_pos.le))).trans_eq
              (by ring)
          exact hl1_2 x Q R N₁ N₂ N₃ M hx_2' hQ hR hQR_hi hM hN1_ge1 hN2_ge1 hN3_ge1 hprod_hi
            (dyadicIoc M) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α_lo w₁' w₂' w₃'
            (k_α := 0) (k₁ := 0) (k₂ := 0) (k₃ := 0)
            hM_sub hI1_sub hI2_sub hI3_sub hTα_pos.le zero_le_one zero_le_one zero_le_one
            (by dsimp only [T_α]; simp) (by dsimp only [k_tot]; omega)
            (fun m hm => by simpa only [pow_zero, mul_one] using hα_lo_bd m hm) hw1 hw2 hw3 hl1_all
        have hE1 := htele (fun n => (1 - t₁ n) * I_r n) I_r I_r
          (fun n _ => hst1.1 n) (fun n _ => hIr_1 n) (fun n _ => hIr_1 n)
          (by
            have h1 := mul_le_mul (mul_le_mul hst1.2 (hIr_sum N₂ L₂ U₂ hN2_ge1 hL2 hU2)
              (sum_nonneg fun _ _ => norm_nonneg _) (by linarith only [hΔ1_ge1]))
              (hIr_sum N₃ L₃ U₃ hN3_ge1 hL3 hU3) (sum_nonneg fun _ _ => norm_nonneg _)
              (mul_nonneg (by linarith only [hΔ1_ge1]) (by linarith only [hN2_pos]))
            exact h1.trans_eq (by ring))
        have hE2 := htele (fun n => t₁ n * I_r n) (fun n => (1 - t₂ n) * I_r n) I_r
          (fun n _ => ht_pt A₁ B₁ Δ₁ hAB1 (by linarith only [hΔ1_ge1]) n) (fun n _ => hst2.1 n) (fun n _ => hIr_1 n)
          (by
            have h1 := mul_le_mul (mul_le_mul (ht_sum N₁ A₁ B₁ Δ₁ L₁ U₁ hN1_ge1 hL1 hU1 hAB1 (by linarith only [hΔ1_ge1])) hst2.2
              (sum_nonneg fun _ _ => norm_nonneg _) (by linarith only [hN1_pos]))
              (hIr_sum N₃ L₃ U₃ hN3_ge1 hL3 hU3) (sum_nonneg fun _ _ => norm_nonneg _)
              (mul_nonneg (by linarith only [hN1_pos]) (by linarith only [hΔ2_ge1]))
            exact h1.trans_eq (by ring))
        have hE3 := htele (fun n => t₁ n * I_r n) (fun n => t₂ n * I_r n) (fun n => (1 - t₃ n) * I_r n)
          (fun n _ => ht_pt A₁ B₁ Δ₁ hAB1 (by linarith only [hΔ1_ge1]) n)
          (fun n _ => ht_pt A₂ B₂ Δ₂ hAB2 (by linarith only [hΔ2_ge1]) n)
          (fun n _ => hst3.1 n)
          (by
            have h1 := mul_le_mul (mul_le_mul (ht_sum N₁ A₁ B₁ Δ₁ L₁ U₁ hN1_ge1 hL1 hU1 hAB1 (by linarith only [hΔ1_ge1]))
              (ht_sum N₂ A₂ B₂ Δ₂ L₂ U₂ hN2_ge1 hL2 hU2 hAB2 (by linarith only [hΔ2_ge1]))
              (sum_nonneg fun _ _ => norm_nonneg _) (by linarith only [hN1_pos]))
              hst3.2 (sum_nonneg fun _ _ => norm_nonneg _)
              (mul_nonneg (by linarith only [hN1_pos]) (by linarith only [hN2_pos]))
            exact h1.trans_eq (by ring))
        have htri :
            (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  (I_r n₁ * I_r n₂ * I_r n₃ - (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃)) *
                    apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
            (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  ((1 - t₁ n₁) * I_r n₁) * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
            (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  (t₁ n₁ * I_r n₁) * ((1 - t₂ n₂) * I_r n₂) * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
            (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * ((1 - t₃ n₃) * I_r n₃) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_le_sum fun q _ => ?_
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_le_sum fun r _ => ?_
          have hdecomp :
              (∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  (I_r n₁ * I_r n₂ * I_r n₃ - (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃)) *
                    apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
              ((∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  ((1 - t₁ n₁) * I_r n₁) * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) +
              (∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  (t₁ n₁ * I_r n₁) * ((1 - t₂ n₂) * I_r n₂) * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃))) +
              (∑ m ∈ dyadicIoc M, α_lo m *
                ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                  (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * ((1 - t₃ n₃) * I_r n₃) * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) := by
            simp_rw [← sum_add_distrib, ← mul_add]
            refine sum_congr rfl fun m _ => congrArg (α_lo m * ·) ?_
            simp_rw [← sum_add_distrib]
            refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ => by ring
          rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith only [htri, hE1, hE2, hE3]

      obtain ⟨lamP, lamM, hlamP_supp, hlamM_supp, hlam_abs, hlam_diff_nn, hlam_rough, hlam_nrough, hlam_sum⟩ :=
        hbrun x hx_br'
      let s_br (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (lamP d : ℂ)
      have hbr_err :
          (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                ((t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) -
                 (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃)) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
          3 * (x / (Real.log x) ^ A) :=
        prop_large_brun_err a k_tot hc₂ hCbr hx16 hlogx_ge2 hM
          hN3_ge1 hN32 hN21 (hN1.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε, hε_le])).trans_eq (Real.rpow_one x)))
          hprod_hi (by linarith only [hΔ1_ge1]) (by linarith only [hΔ2_ge1]) (by linarith only [hΔ3_ge1])
          hAB1 hAB2 hAB3 hL1 hU1 hL2 hU2 hL3 hU3 α_lo lamP lamM hsum_αlo
          hlamP_supp hlamM_supp hlam_abs hlam_diff_nn hlam_rough hlam_nrough hlam_sum hAbr_pos
          (fun w₁' w₂' w₃' {_ _ _} hB1' hB2' hB3' hBtot hw1 hw2 hw3 hl1_all =>
            hl1_3 x Q R N₁ N₂ N₃ M hx_3' hQ hR hQR_hi hM hN1_ge1 hN2_ge1 hN3_ge1 hprod_hi
              (dyadicIoc M) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α_lo w₁' w₂' w₃'
              (k_α := 0) (k₁ := 1) (k₂ := 1) (k₃ := 1)
              hM_sub hI1_sub hI2_sub hI3_sub hTα_pos.le hB1' hB2' hB3' hBtot (by dsimp only [k_tot]; omega)
              (fun m hm => by simpa only [pow_zero, mul_one] using hα_lo_bd m hm) hw1 hw2 hw3 hl1_all)

      have hmain := hmain_bd x Q R N₁ N₂ N₃ M hx_main' hQ hR hQR_lo hQ7R9 hQ9R hQR_hi
        hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
        L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3 hAB1 hAB2 hAB3 α_lo lamP
        hα_lo_bd hlamP_supp (fun d => (hlam_abs d).1)
      have htri_all :
          (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
          (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                (I_r n₁ * I_r n₂ * I_r n₃ - (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃)) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
          (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                ((t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) -
                 (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃)) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) +
          (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun q _ => ?_
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun r _ => ?_
        have hdecomp :
            (∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
            ((∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                (I_r n₁ * I_r n₂ * I_r n₃ - (t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃)) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)) +
            (∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                ((t₁ n₁ * I_r n₁) * (t₂ n₂ * I_r n₂) * (t₃ n₃ * I_r n₃) -
                 (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃)) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃))) +
            (∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)) := by
          simp_rw [← sum_add_distrib, ← mul_add]
          refine sum_congr rfl fun m _ => congrArg (α_lo m * ·) ?_
          simp_rw [← sum_add_distrib]
          refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ => by ring
        rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hpos_rhs : 0 ≤ x / (Real.log x) ^ A := div_nonneg hx_pos.le (Real.rpow_nonneg (by linarith) _)
      have hmain' : (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                (t₁ n₁ * s_br n₁) * (t₂ n₂ * s_br n₂) * (t₃ n₃ * s_br n₃) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤ 2 * (x / (Real.log x) ^ A) :=
        hmain.trans_eq (mul_div_assoc 2 x _)
      have h9 : (∑ q ∈ Q1F, ∑ r ∈ R1F, ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            I_r n₁ * I_r n₂ * I_r n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
          9 * (x / (Real.log x) ^ A) := by linarith only [htri_all, hsm_err, hbr_err, hmain', hpos_rhs]
      exact h9.trans_eq (mul_div_assoc 9 x _).symm
    ·
      have hdeg_card (L U : ℕ) (Δ : ℝ) (hΔ1 : 1 ≤ Δ) (hlt : (U : ℝ) - 5 * Δ < (L : ℝ) + 5 * Δ) :
          (∑ n ∈ Finset.Icc L U, ‖I_r n‖) ≤ 11 * Δ := by
        have h1 : (∑ n ∈ Finset.Icc L U, ‖I_r n‖) ≤ ((Finset.Icc L U).card : ℝ) :=
          (sum_le_sum fun n _ => by simpa only [pow_zero, mul_one] using hIr_1 n).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one])
        refine h1.trans ?_
        by_cases hLU : L ≤ U
        · have hc : ((Finset.Icc L U).card : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
            rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
          rw [hc]; linarith
        · have hemp : Finset.Icc L U = ∅ := Finset.Icc_eq_empty hLU
          rw [hemp, card_empty, Nat.cast_zero]; linarith
      have hl1_deg :
          (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖I_r n₁‖) *
            (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖I_r n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖I_r n₃‖) ≤
          96 * c₂ * x / (Real.log x + 1) ^ E_pow_2 := by
        have hprod3 :
            (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖I_r n₁‖) * (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖I_r n₂‖) *
              (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖I_r n₃‖) ≤
            48 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm := by
          have hor : B₁ < A₁ ∨ B₂ < A₂ ∨ B₃ < A₃ := by
            by_contra h; push Not at h; exact hAB ⟨h.1, h.2.1, h.2.2⟩
          rcases hor with h1 | h2 | h3
          · have ha := mul_le_mul (mul_le_mul (hdeg_card L₁ U₁ Δ₁ hΔ1_ge1 h1) (hIr_sum N₂ L₂ U₂ hN2_ge1 hL2 hU2)
              (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
              (hIr_sum N₃ L₃ U₃ hN3_ge1 hL3 hU3) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            have h44 : 11 * Δ₁ * (2 * N₂) * (2 * N₃) = 44 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm := by
              dsimp only [Δ₁]; ring
            exact (ha.trans_eq h44).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num : (44 : ℝ) ≤ 48) hN1_pos.le) hN2_pos.le) hN3_pos.le) (by positivity))
          · have ha := mul_le_mul (mul_le_mul (hIr_sum N₁ L₁ U₁ hN1_ge1 hL1 hU1) (hdeg_card L₂ U₂ Δ₂ hΔ2_ge1 h2)
              (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
              (hIr_sum N₃ L₃ U₃ hN3_ge1 hL3 hU3) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            have h44 : 2 * N₁ * (11 * Δ₂) * (2 * N₃) = 44 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm := by
              dsimp only [Δ₂]; ring
            exact (ha.trans_eq h44).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num : (44 : ℝ) ≤ 48) hN1_pos.le) hN2_pos.le) hN3_pos.le) (by positivity))
          · have ha := mul_le_mul (mul_le_mul (hIr_sum N₁ L₁ U₁ hN1_ge1 hL1 hU1) (hIr_sum N₂ L₂ U₂ hN2_ge1 hL2 hU2)
              (sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
              (hdeg_card L₃ U₃ Δ₃ hΔ3_ge1 h3) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
            have h44 : 2 * N₁ * (2 * N₂) * (11 * Δ₃) = 44 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm := by
              dsimp only [Δ₃]; ring
            exact (ha.trans_eq h44).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num : (44 : ℝ) ≤ 48) hN1_pos.le) hN2_pos.le) hN3_pos.le) (by positivity))
        have hmul := mul_le_mul hsum_αlo hprod3 (by positivity) (by positivity)
        have hassoc : (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * (∑ n₁ ∈ Finset.Icc L₁ U₁, ‖I_r n₁‖) *
            (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖I_r n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖I_r n₃‖) =
            (∑ m ∈ dyadicIoc M, ‖α_lo m‖) * ((∑ n₁ ∈ Finset.Icc L₁ U₁, ‖I_r n₁‖) *
              (∑ n₂ ∈ Finset.Icc L₂ U₂, ‖I_r n₂‖) * (∑ n₃ ∈ Finset.Icc L₃ U₃, ‖I_r n₃‖)) := by ring
        rw [hassoc]
        have hrew : (2 * M * T_α) * (48 * N₁ * N₂ * N₃ / (Real.log x + 1) ^ C_sm) =
            (96 * (N₁ * N₂ * N₃ * M)) * (T_α / (Real.log x + 1) ^ C_sm) := by ring
        refine (hmul.trans_eq hrew).trans ?_
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hprod_hi (by norm_num : (0 : ℝ) ≤ 96)) hTα_div
          (div_nonneg hTα_pos.le (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
          (mul_nonneg (by norm_num) (mul_nonneg hc₂.le hx_pos.le))).trans_eq (by ring)
      have h1 := hl1_2 x Q R N₁ N₂ N₃ M hx_2' hQ hR hQR_hi hM hN1_ge1 hN2_ge1 hN3_ge1 hprod_hi
        (dyadicIoc M) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α_lo I_r I_r I_r
        (k_α := 0) (k₁ := 0) (k₂ := 0) (k₃ := 0)
        hM_sub hI1_sub hI2_sub hI3_sub hTα_pos.le zero_le_one zero_le_one zero_le_one
        (by dsimp only [T_α]; simp) (by dsimp only [k_tot]; omega)
        (fun m hm => by simpa only [pow_zero, mul_one] using hα_lo_bd m hm)
        (fun n _ => hIr_1 n) (fun n _ => hIr_1 n) (fun n _ => hIr_1 n) hl1_deg
      have hnn : 0 ≤ x / (Real.log x) ^ A := div_nonneg hx_pos.le (Real.rpow_nonneg (by linarith) _)
      exact (h1.trans (by linarith only [hnn] : x / (Real.log x) ^ A ≤ 9 * (x / (Real.log x) ^ A))).trans_eq
        (mul_div_assoc 9 x _).symm
  have hcomb : x / (Real.log x) ^ A + 9 * x / (Real.log x) ^ A = 10 * x / (Real.log x) ^ A := by ring
  exact hstep1_tri.trans ((add_le_add hstep1_hi hstep_lo).trans_eq hcomb)


private lemma prop_small_x_bound (a : ℤ) {ε A B₀ c₂ x₀ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (_hB₀ : 0 ≤ B₀) (hc₂ : 0 < c₂) (hx₀ : 16 ≤ x₀) :
    let k_α : ℕ := Nat.ceil B₀
    let C_sm : ℝ := 128 * c₂ * x₀ * (2 * c₂ * x₀) ^ k_α * (Real.log x₀) ^ A + 1
    ∀ (x Q R N₁ N₂ N₃ M : ℝ), 16 ≤ x → x ≤ x₀ →
      (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → Q * R < x ^ ((11 : ℝ) / 21) →
      x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ →
      (1 : ℝ) / 2 ≤ M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
      ∀ (α : ℕ → ℂ), DivisorBounded B₀ α →
        ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
          ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
          ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
          ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
          (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
            ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
              ‖tripleDivisorDisc a (q * r) x M
                  (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖) ≤
            C_sm * x / (Real.log x) ^ A := by
  intro k_α C_sm x Q R N₁ N₂ N₃ M hx16 hx_le hQ hR hQR_hi hN3 hN32 hN21 hM hprod_hi
    α hα L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hN3_ge1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
  have hN2_ge1 : 1 ≤ N₂ := hN3_ge1.trans hN32
  have hN1_ge1 : 1 ≤ N₁ := hN2_ge1.trans hN21
  have hM_le : M ≤ c₂ * x := by
    have h1 : 1 ≤ N₁ * N₂ * N₃ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1_ge1 hN2_ge1) hN3_ge1
    nlinarith only [h1, hM, hprod_hi]
  have hQR_le : Q * R ≤ x₀ :=
    (hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))).trans hx_le
  have hcard_dy (T : ℝ) (hT : 1 / 2 ≤ T) : ((dyadicIoc T).card : ℝ) ≤ 2 * T := by
    have h1 : (dyadicIoc T).card ≤ ⌊2 * T⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hcard_I (N : ℝ) (L U : ℕ) (hN1' : 1 ≤ N) (hL : ⌊N⌋₊ ≤ L) (hU : U ≤ ⌊2 * N⌋₊) :
      (((Finset.Icc L U).filter (IsRoughGe (z0Param x))).card : ℝ) ≤ 2 * N := by
    have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hN1')
    have hsub : (Finset.Icc L U).filter (IsRoughGe (z0Param x)) ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn => by
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨by omega, hn2.trans hU⟩
    have h1 : ((Finset.Icc L U).filter (IsRoughGe (z0Param x))).card ≤ ⌊2 * N⌋₊ :=
      (card_le_card hsub).trans_eq (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have heach (q r : ℕ) (hq : q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs))
      (hr : r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)) :
      ‖tripleDivisorDisc a (q * r) x M (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖ ≤
      32 * c₂ * x * (2 * c₂ * x₀) ^ k_α := by
    have hqr_pos : 1 ≤ q * r := Nat.mul_pos (by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega)
      (by have := (mem_Ioc.mp (mem_filter.mp hr).1).1; omega)
    have hap2 (n : ℕ) : ‖apWeightC a (q * r) n‖ ≤ 2 := by
      have h1 := norm_apWeightC_le_elem a (q * r) n
      have hphi1 : (1 : ℝ) ≤ (Nat.totient (q * r) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqr_pos
      have hinv1 : (1 : ℝ) / (Nat.totient (q * r) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hphi1
      split_ifs at h1 <;> linarith
    have hα_bd (m : ℕ) (hm : m ∈ dyadicIoc M) : ‖α m‖ ≤ (2 * c₂ * x₀) ^ k_α := by
      have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
      have htau1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
      have htau_m : m.divisors.card ≤ m := by
        have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd => by
          obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
          exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdm hm1, Nat.le_of_dvd hm1 hdm⟩
        exact (card_le_card hsub).trans_eq (by simp)
      have hm_le : (m : ℝ) ≤ 2 * c₂ * x₀ :=
        ((Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))).trans (by nlinarith)
      calc ‖α m‖ ≤ (m.divisors.card : ℝ) ^ B₀ := hα m hm1
        _ ≤ (m.divisors.card : ℝ) ^ k_α :=
            (Real.rpow_le_rpow_of_exponent_le htau1 (Nat.le_ceil B₀)).trans_eq (Real.rpow_natCast _ k_α)
        _ ≤ (2 * c₂ * x₀) ^ k_α :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr htau_m).trans hm_le) k_α
    unfold tripleDivisorDisc
    calc
      _ ≤ ∑ m ∈ dyadicIoc M, ‖α m‖ *
            ∑ n₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGe (z0Param x)),
              ∑ n₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGe (z0Param x)),
                ∑ n₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGe (z0Param x)),
                  ‖apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_sum_le _ _).trans
              (sum_le_sum fun _ _ => norm_sum_le _ _))) (norm_nonneg _)
      _ ≤ ∑ _m ∈ dyadicIoc M, (2 * c₂ * x₀) ^ k_α *
            ∑ _n₁ ∈ (Finset.Icc L₁ U₁).filter (IsRoughGe (z0Param x)),
              ∑ _n₂ ∈ (Finset.Icc L₂ U₂).filter (IsRoughGe (z0Param x)),
                ∑ _n₃ ∈ (Finset.Icc L₃ U₃).filter (IsRoughGe (z0Param x)), (2 : ℝ) :=
          sum_le_sum fun m hm => mul_le_mul (hα_bd m hm)
            (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => hap2 _)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = ((dyadicIoc M).card : ℝ) * (((Finset.Icc L₁ U₁).filter (IsRoughGe (z0Param x))).card : ℝ) *
            (((Finset.Icc L₂ U₂).filter (IsRoughGe (z0Param x))).card : ℝ) *
            (((Finset.Icc L₃ U₃).filter (IsRoughGe (z0Param x))).card : ℝ) * (2 * (2 * c₂ * x₀) ^ k_α) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * M) * (2 * N₁) * (2 * N₂) * (2 * N₃) * (2 * (2 * c₂ * x₀) ^ k_α) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h12 := mul_le_mul (hcard_dy M hM) (hcard_I N₁ L₁ U₁ hN1_ge1 hL1 hU1) (Nat.cast_nonneg _) (by positivity)
          have h123 := mul_le_mul h12 (hcard_I N₂ L₂ U₂ hN2_ge1 hL2 hU2) (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul h123 (hcard_I N₃ L₃ U₃ hN3_ge1 hL3 hU3) (Nat.cast_nonneg _) (by positivity)
      _ = 32 * (N₁ * N₂ * N₃ * M) * (2 * c₂ * x₀) ^ k_α := by ring
      _ ≤ 32 * (c₂ * x) * (2 * c₂ * x₀) ^ k_α := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_hi (by norm_num)) (by positivity)
      _ = 32 * c₂ * x * (2 * c₂ * x₀) ^ k_α := by ring
  have hQ_card : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_dy Q hQ)
  have hR_card : (((dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)).card : ℝ) ≤ 2 * R :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_dy R hR)
  have hlog_le : (Real.log x) ^ A ≤ (Real.log x₀) ^ A :=
    Real.rpow_le_rpow (Real.log_nonneg hx1) (Real.log_le_log hx_pos hx_le) hA.le
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
  calc
    _ ≤ ((((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) *
          (((dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)).card : ℝ) *
          (32 * c₂ * x * (2 * c₂ * x₀) ^ k_α)) * (Real.log x) ^ A := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogx_pos.le A)
        calc
          _ ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
                ∑ _r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
                  32 * c₂ * x * (2 * c₂ * x₀) ^ k_α := sum_le_sum fun q hq => sum_le_sum fun r hr => heach q r hq hr
          _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ ((2 * Q) * (2 * R) * (32 * c₂ * x * (2 * c₂ * x₀) ^ k_α)) * (Real.log x₀) ^ A :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hQ_card hR_card (Nat.cast_nonneg _) (by positivity))
          (by positivity)) hlog_le (Real.rpow_nonneg hlogx_pos.le A) (by positivity)
    _ = 128 * c₂ * (Q * R) * (2 * c₂ * x₀) ^ k_α * (Real.log x₀) ^ A * x := by ring
    _ ≤ 128 * c₂ * x₀ * (2 * c₂ * x₀) ^ k_α * (Real.log x₀) ^ A * x := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQR_le (by positivity)) (by positivity))
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A)) hx_pos.le
    _ ≤ C_sm * x := by dsimp only [C_sm]; nlinarith



theorem propTripleDivisor_proved : PropTripleDivisorHyp := by
  intro a _ha ε A B₀ c₁ c₂ hε hε_le hA hB₀ hc₁ hc₁₂
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨x₀, hx₀, hlarge⟩ := prop_large_x_bound a hε hε_le hA hB₀ hc₁ hc₁₂
  let k_α : ℕ := Nat.ceil B₀
  let C_sm : ℝ := 128 * c₂ * x₀ * (2 * c₂ * x₀) ^ k_α * (Real.log x₀) ^ A + 1
  refine ⟨max 10 C_sm, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) (le_max_left 10 C_sm), ?_⟩
  intro x Q R N₁ N₂ N₃ M hx16 hQ hR hQR_lo hQ7R9 hQ9R hQR_hi hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
    α hα L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : x₀ ≤ x
  · exact (hlarge x Q R N₁ N₂ N₃ M hbig hQ hR hQR_lo hQ7R9 hQ9R hQR_hi hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
      α hα L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left 10 C_sm) hx_pos.le) (by positivity))
  · push Not at hbig
    exact (prop_small_x_bound a hε hA hB₀ hc₂ hx₀ x Q R N₁ N₂ N₃ M hx16 hbig.le hQ hR hQR_hi
      hN3 hN32 hN21 hM hprod_hi α hα L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 10 C_sm) hx_pos.le) (by positivity))

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor
