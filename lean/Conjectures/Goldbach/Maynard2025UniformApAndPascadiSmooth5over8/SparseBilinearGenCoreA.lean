import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearSieve

/-!
Layer 4 (Part 5a): Core `U₀`-scaled bilinear-difference weights, Lorentz peak integral,
diagonal bound, and single-pair `costAt` bound at `q = c * u * v` (`scale = 1`).
-/

noncomputable section

namespace PascadiTwf.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse
open PascadiTwf.Weighted
open PascadiTwf.Watt

/-! ### 1. `U₀`-scaled weights, Lorentz peak integral, and packet bound (`scale = 1`) -/

/-- Gap decay weight for pairs `u, v ∈ [U₀, 4 U₀]`. -/
def gapWeightU (B : ℝ) (U₀ : ℕ) (k : ℤ) : ℝ :=
  (max 1 ((B / (8 * (U₀ : ℝ))) * |(k : ℝ)|))⁻¹

theorem gapWeightU_pos (B : ℝ) (U₀ : ℕ) (k : ℤ) : 0 < gapWeightU B U₀ k := by
  unfold gapWeightU
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem gapWeightU_le_one (B : ℝ) (U₀ : ℕ) (k : ℤ) : gapWeightU B U₀ k ≤ 1 := by
  unfold gapWeightU
  exact inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Linear phase inflation factor for `u, v ∈ [U₀, 4 U₀]`, `scale = 1`. -/
def phaseFactorU (B N₀ α β : ℝ) (U₀ : ℕ) : ℝ :=
  (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4

theorem one_le_phaseFactorU {B N₀ α β : ℝ} {U₀ : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N₀) :
    1 ≤ phaseFactorU B N₀ α β U₀ := by
  unfold phaseFactorU
  have h1 : 1 ≤ 1 + 7 * |α| * N₀ := by linarith [mul_nonneg (show 0 ≤ 7 * |α| by positivity) hN]
  have h2 : 1 ≤ 1 + 28 * B * (U₀ : ℝ) * |α - β| := by
    have : 0 ≤ 28 * B * (U₀ : ℝ) * |α - β| := by positivity
    linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)

theorem sum_gapWeightU_sq_le {U₀ : ℕ} {B : ℝ} (hU₀ : 1 ≤ U₀) (hB : 1 ≤ B) :
    (∑ k ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ)), gapWeightU B U₀ k ^ 2) ≤
      49 * max 1 ((U₀ : ℝ) / B) := by
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  set L : ℕ := 4 * U₀
  set D : ℝ := 8 * (U₀ : ℝ) / B
  have hDpos : 0 < D := by unfold D; positivity
  have hsplit :
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), gapWeightU B U₀ k ^ 2) =
        1 + 2 * ∑ m ∈ Finset.Icc 1 L, gapWeightU B U₀ (m : ℤ) ^ 2 := by
    have heven (m : ℕ) : gapWeightU B U₀ (-(m : ℤ)) ^ 2 = gapWeightU B U₀ (m : ℤ) ^ 2 := by
      unfold gapWeightU; simp [abs_neg]
    have hdisj1 : Disjoint (Finset.Icc (1 : ℤ) (L : ℤ)) (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
      rw [Finset.disjoint_left]; intro x hx hy
      have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hy).2; omega
    have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hunion : Finset.Icc (-(L : ℤ)) (L : ℤ) =
        insert 0 (Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    rw [hunion, Finset.sum_insert h0not, Finset.sum_union hdisj1]
    have h0val : gapWeightU B U₀ 0 ^ 2 = 1 := by unfold gapWeightU; simp
    have hpos_eq :
        (∑ k ∈ Finset.Icc (1 : ℤ) (L : ℤ), gapWeightU B U₀ k ^ 2) =
          ∑ m ∈ Finset.Icc 1 L, gapWeightU B U₀ (m : ℤ) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).1
        congr 2; omega
    have hneg_eq :
        (∑ k ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), gapWeightU B U₀ k ^ 2) =
          ∑ m ∈ Finset.Icc 1 L, gapWeightU B U₀ (m : ℤ) ^ 2 := by
      refine Finset.sum_bij (fun k _ => (-k).toNat) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨-(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).2
        have hk_eq : k = -(((-k).toNat : ℕ) : ℤ) := by omega
        conv_lhs => rw [hk_eq]
        exact heven _
    rw [h0val, hpos_eq, hneg_eq]; ring
  have hLcast : (-(4 * (U₀ : ℤ))) = -(L : ℤ) ∧ (4 * (U₀ : ℤ)) = (L : ℤ) := by
    unfold L; push_cast; exact ⟨rfl, rfl⟩
  rw [hLcast.1, hLcast.2, hsplit]
  set M₀ : ℕ := ⌊D⌋₊
  have hM0_le : (M₀ : ℝ) ≤ D := Nat.floor_le hDpos.le
  have hD_lt : D < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one D
  have hsum_pos :
      (∑ m ∈ Finset.Icc 1 L, gapWeightU B U₀ (m : ℤ) ^ 2) ≤ (M₀ : ℝ) + D ^ 2 * (2 / ((M₀ : ℝ) + 1)) := by
    let S₁ := (Finset.Icc 1 L).filter (fun m => m ≤ M₀)
    let S₂ := (Finset.Icc 1 L).filter (fun m => ¬ m ≤ M₀)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 L) (fun m => m ≤ M₀)]
    refine add_le_add ?_ ?_
    · have hsub1 : S₁ ⊆ Finset.Icc 1 M₀ := fun m hm =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩
      have hc1 : (S₁.card : ℝ) ≤ (M₀ : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub1).trans_eq (by rw [Nat.card_Icc]; omega)
      refine (Finset.sum_le_card_nsmul S₁ _ 1 fun m _ =>
        (pow_le_pow_left₀ (gapWeightU_pos _ _ _).le (gapWeightU_le_one _ _ _) 2).trans_eq (one_pow 2)).trans ?_
      rw [nsmul_eq_mul, mul_one]; exact hc1
    · have hsub2 : S₂ ⊆ Finset.Icc (M₀ + 1) L := fun m hm => by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have h2 := (Finset.mem_filter.mp hm).2
        exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
      have hterm (m : ℕ) (hm : m ∈ S₂) :
          gapWeightU B U₀ (m : ℤ) ^ 2 ≤ D ^ 2 * ((m : ℝ) ^ 2)⁻¹ := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        unfold gapWeightU
        rw [Int.cast_natCast, abs_of_pos hm_pos]
        have hinv : (max 1 ((B / (8 * (U₀ : ℝ))) * (m : ℝ)))⁻¹ ≤ ((B / (8 * (U₀ : ℝ))) * (m : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (le_max_right _ _)
        refine (pow_le_pow_left₀ (by positivity) hinv 2).trans_eq ?_
        unfold D; field_simp [hUpos.ne', hBpos.ne', hm_pos.ne']
      refine ((Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity))).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le M₀ L) (sq_nonneg D)
  have hD2_M0 : D ^ 2 * (2 / ((M₀ : ℝ) + 1)) ≤ 2 * D := by
    calc
      D ^ 2 * (2 / ((M₀ : ℝ) + 1)) ≤ D ^ 2 * (2 / D) := by gcongr
      _ = 2 * D := by field_simp [hDpos.ne']
  have hDM : D ≤ 8 * max 1 ((U₀ : ℝ) / B) := by
    have hD_eq : D = 8 * ((U₀ : ℝ) / B) := by unfold D; ring
    rw [hD_eq]
    have := le_max_right (1 : ℝ) ((U₀ : ℝ) / B)
    linarith
  have h1M : (1 : ℝ) ≤ max 1 ((U₀ : ℝ) / B) := le_max_left _ _
  linarith

private theorem setIntegral_inv_max_sq_U {a b B V m : ℝ} (hB : 0 < B) (hV : 0 < V) :
    (∫ ξ in Set.Icc a b, (max 1 (B * |V * ξ - m|))⁻¹ ^ 2) ≤ 7 / (B * V) := by
  have hBV : 0 < B * V := mul_pos hB hV
  have hpw (ξ : ℝ) : (max 1 (B * |V * ξ - m|))⁻¹ ^ 2 ≤ 2 * (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹ := by
    have heq : B * |V * ξ - m| = |B * V * (ξ - m / V)| := by
      rw [← abs_of_pos hB, ← abs_mul]
      congr 1; rw [abs_of_pos hB]; field_simp [hV.ne']
    rw [heq]
    set w := B * V * (ξ - m / V)
    by_cases hw : |w| ≤ 1
    · rw [max_eq_left hw, inv_one, one_pow]
      have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      linarith
    · push Not at hw
      have hsq : 1 < w ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
      have hw2 : 0 < w ^ 2 := by linarith
      rw [max_eq_right hw.le, inv_pow, sq_abs, inv_eq_one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ hw2 (by positivity)]
      nlinarith
  have hint_maj : Integrable (fun ξ : ℝ => 2 * (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹) := by
    have h1 : Integrable (fun u : ℝ => (1 + (B * V * u) ^ 2)⁻¹) := by
      simpa [mul_pow] using integrable_inv_one_add_mul_sq hBV.ne'
    exact (h1.comp_sub_right (m / V)).const_mul 2
  have hcont_lhs : Continuous (fun ξ : ℝ => (max 1 (B * |V * ξ - m|))⁻¹ ^ 2) := by
    have h1 : Continuous (fun ξ : ℝ => max 1 (B * |V * ξ - m|)) :=
      continuous_const.max (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const).abs)
    exact (h1.inv₀ fun ξ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').pow 2
  have hint_lhs : Integrable (fun ξ : ℝ => (max 1 (B * |V * ξ - m|))⁻¹ ^ 2) :=
    hint_maj.mono' hcont_lhs.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpw ξ)
  have hchg_BV : (∫ u : ℝ, (1 + (B * V * u) ^ 2)⁻¹) = (B * V)⁻¹ * Real.pi := by
    have h := Measure.integral_comp_mul_left (fun w : ℝ => (1 + w ^ 2)⁻¹) (B * V)
    rw [abs_of_pos (inv_pos.mpr hBV), smul_eq_mul, integral_univ_inv_one_add_sq] at h
    exact h
  calc
    (∫ ξ in Set.Icc a b, (max 1 (B * |V * ξ - m|))⁻¹ ^ 2)
        ≤ ∫ ξ : ℝ, (max 1 (B * |V * ξ - m|))⁻¹ ^ 2 :=
      setIntegral_le_integral hint_lhs (Eventually.of_forall fun _ => by positivity)
    _ ≤ ∫ ξ : ℝ, 2 * (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹ :=
      integral_mono hint_lhs hint_maj hpw
    _ = 2 * ∫ ξ : ℝ, (1 + (B * V * (ξ - m / V)) ^ 2)⁻¹ := integral_const_mul _ _
    _ = 2 * ∫ u : ℝ, (1 + (B * V * u) ^ 2)⁻¹ := by
      congr 1
      exact integral_sub_right_eq_self (μ := volume) (fun u : ℝ => (1 + (B * V * u) ^ 2)⁻¹) (m / V)
    _ = 2 * Real.pi / (B * V) := by rw [hchg_BV]; ring
    _ ≤ 7 / (B * V) := by
      have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      exact div_le_div_of_nonneg_right hpi hBV.le

private theorem lorentz_peak4_single_cell_U {U₀ u v : ℕ} {B N₀ t₀ ξ : ℝ}
    (hU₀ : 1 ≤ U₀) (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * B * (U₀ : ℝ)) :
    let m₁ : ℤ := round ((u : ℝ) * ξ)
    let m₂ : ℤ := round ((v : ℝ) * ξ)
    |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) ∧
    (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
        (R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4) ≤
      289 * gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
        (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2 *
        (max 1 (B * |(v : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2 := by
  intro m₁ m₂
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hu1)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have hu_ge : (U₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have huR : (u : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hu2
  have hvR : (v : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hv2
  have hd₁ : |(u : ℝ) * ξ - (m₁ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hd₂ : |(v : ℝ) * ξ - (m₂ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hgap_bd : |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) := by
    have hreal : |(((v : ℤ) * m₁ - (u : ℤ) * m₂ : ℤ) : ℝ)| ≤ 4 * (U₀ : ℝ) := by
      have hid : (((v : ℤ) * m₁ - (u : ℤ) * m₂ : ℤ) : ℝ) =
          (u : ℝ) * ((v : ℝ) * ξ - (m₂ : ℝ)) - (v : ℝ) * ((u : ℝ) * ξ - (m₁ : ℝ)) := by
        push_cast; ring
      rw [hid]
      calc
        |(u : ℝ) * ((v : ℝ) * ξ - (m₂ : ℝ)) - (v : ℝ) * ((u : ℝ) * ξ - (m₁ : ℝ))|
            ≤ |(u : ℝ) * ((v : ℝ) * ξ - (m₂ : ℝ))| + |(v : ℝ) * ((u : ℝ) * ξ - (m₁ : ℝ))| :=
          abs_sub _ _
        _ = (u : ℝ) * |(v : ℝ) * ξ - (m₂ : ℝ)| + (v : ℝ) * |(u : ℝ) * ξ - (m₁ : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
        _ ≤ (u : ℝ) * (1 / 2) + (v : ℝ) * (1 / 2) := by gcongr
        _ ≤ 4 * (U₀ : ℝ) := by linarith
    have hcast : ((|(v : ℤ) * m₁ - (u : ℤ) * m₂| : ℤ) : ℝ) ≤ ((4 * (U₀ : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hreal
    exact_mod_cast hcast
  refine ⟨hgap_bd, ?_⟩
  set a := max (1 : ℝ) (B * |(u : ℝ) * ξ - (m₁ : ℝ)|)
  set b := max (1 : ℝ) (B * |(v : ℝ) * ξ - (m₂ : ℝ)|)
  set c := max (1 : ℝ) (N₀ * |ξ - t₀|)
  have ha1 : 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have hc1 : 1 ≤ c := le_max_left _ _
  have hlor_c : (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ ≤ c⁻¹ ^ 2 := by
    unfold c
    by_cases h : N₀ * |ξ - t₀| ≤ 1
    · rw [max_eq_left h, inv_one, one_pow]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    · push Not at h
      rw [max_eq_right h.le, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      rw [mul_pow, mul_pow, sq_abs]; linarith
  have hgap_ab : a⁻¹ ^ 2 * b⁻¹ ^ 2 ≤ gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 := by
    have hmax_le : max (1 : ℝ) ((B / (8 * (U₀ : ℝ))) * |(((u : ℤ) * m₂ - (v : ℤ) * m₁ : ℤ) : ℝ)|) ≤
        max a b := by
      refine max_le (ha1.trans (le_max_left _ _)) ?_
      have hid : (((u : ℤ) * m₂ - (v : ℤ) * m₁ : ℤ) : ℝ) =
          (v : ℝ) * ((u : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * ((v : ℝ) * ξ - (m₂ : ℝ)) := by
        push_cast; ring
      rw [hid]
      have htri :
          |(v : ℝ) * ((u : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * ((v : ℝ) * ξ - (m₂ : ℝ))| ≤
            (v : ℝ) * |(u : ℝ) * ξ - (m₁ : ℝ)| + (u : ℝ) * |(v : ℝ) * ξ - (m₂ : ℝ)| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos hu_pos]
      have hBa : B * |(u : ℝ) * ξ - (m₁ : ℝ)| ≤ a := le_max_right _ _
      have hBb : B * |(v : ℝ) * ξ - (m₂ : ℝ)| ≤ b := le_max_right _ _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        B * |(v : ℝ) * ((u : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * ((v : ℝ) * ξ - (m₂ : ℝ))|
            ≤ B * ((v : ℝ) * |(u : ℝ) * ξ - (m₁ : ℝ)| + (u : ℝ) * |(v : ℝ) * ξ - (m₂ : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri hBpos.le
        _ = (v : ℝ) * (B * |(u : ℝ) * ξ - (m₁ : ℝ)|) + (u : ℝ) * (B * |(v : ℝ) * ξ - (m₂ : ℝ)|) := by
          ring
        _ ≤ (4 * (U₀ : ℝ)) * a + (4 * (U₀ : ℝ)) * b := by gcongr
        _ ≤ (4 * (U₀ : ℝ)) * max a b + (4 * (U₀ : ℝ)) * max a b := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = max a b * (8 * (U₀ : ℝ)) := by ring
    have hinv1 : (max a b)⁻¹ ≤ gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) := by
      unfold gapWeightU
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    have hab_inv : a⁻¹ * b⁻¹ ≤ (max a b)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (ha1.trans (le_max_left _ _))) ?_
      rcases le_total a b with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) (hab_inv.trans hinv1) 2
    simpa [mul_pow] using hsq
  have hshift_ca :
      c⁻¹ ^ 2 * a⁻¹ ^ 2 ≤ 289 * (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2 := by
    have hmax_le : max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|) ≤ 17 * max c a := by
      refine max_le (by linarith [hc1.trans (le_max_left c a)]) ?_
      have htri : |((m₁ : ℝ) / (u : ℝ) - t₀)| ≤ |ξ - t₀| + |(u : ℝ) * ξ - (m₁ : ℝ)| / (u : ℝ) := by
        have hid : (m₁ : ℝ) / (u : ℝ) - t₀ = (ξ - t₀) - ((u : ℝ) * ξ - (m₁ : ℝ)) / (u : ℝ) := by
          field_simp [hu_pos.ne']; ring
        rw [hid]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hu_pos]
      have hratio : N₀ / (B * (u : ℝ)) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]
        calc
          N₀ ≤ 16 * B * (U₀ : ℝ) := hN2
          _ ≤ 16 * B * (u : ℝ) := mul_le_mul_of_nonneg_left hu_ge (by positivity)
          _ = 16 * (B * (u : ℝ)) := by ring
      have hN0_nn : 0 ≤ N₀ := by linarith
      calc
        N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|
            ≤ N₀ * (|ξ - t₀| + |(u : ℝ) * ξ - (m₁ : ℝ)| / (u : ℝ)) :=
          mul_le_mul_of_nonneg_left htri hN0_nn
        _ = N₀ * |ξ - t₀| + (N₀ / (B * (u : ℝ))) * (B * |(u : ℝ) * ξ - (m₁ : ℝ)|) := by
          field_simp [hBpos.ne', hu_pos.ne']
        _ ≤ c + 16 * a := by gcongr <;> exact le_max_right _ _
        _ ≤ max c a + 16 * max c a := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = 17 * max c a := by ring
    have hinv1 : (17 * max c a)⁻¹ ≤ (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ :=
      inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    have hca_inv : c⁻¹ * a⁻¹ ≤ (max c a)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (hc1.trans (le_max_left _ _))) ?_
      rcases le_total c a with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have h17 : c⁻¹ * a⁻¹ ≤ 17 * (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ := by
      have : (max c a)⁻¹ = 17 * (17 * max c a)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (17 : ℝ) ≠ 0), one_mul]
      rw [this] at hca_inv
      exact hca_inv.trans (mul_le_mul_of_nonneg_left hinv1 (by norm_num))
    have hsq := pow_le_pow_left₀ (by positivity) h17 2
    simpa [mul_pow, show (17 : ℝ) ^ 2 = 289 by norm_num] using hsq
  change (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * (a⁻¹ ^ 4 * b⁻¹ ^ 4) ≤ _
  calc
    (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * (a⁻¹ ^ 4 * b⁻¹ ^ 4)
        ≤ c⁻¹ ^ 2 * (a⁻¹ ^ 4 * b⁻¹ ^ 4) :=
      mul_le_mul_of_nonneg_right hlor_c (by positivity)
    _ = (c⁻¹ ^ 2 * a⁻¹ ^ 2) * (a⁻¹ ^ 2 * b⁻¹ ^ 2) * b⁻¹ ^ 2 := by ring
    _ ≤ (289 * (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2) *
          gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 * b⁻¹ ^ 2 := by gcongr
    _ = 289 * gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2 *
          (max 1 (B * |(v : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2 := by unfold b; ring

theorem lorentz_peak4_integral_U_le {U₀ u v : ℕ} {B N₀ t₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * B * (U₀ : ℝ)) :
    (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
        R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4) ≤
      26299 / (B * (U₀ : ℝ)) *
        ∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀,
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2
          else 0 := by
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have hv_ge : (U₀ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
  let g (ξ : ℝ) : ℝ := R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4
  have hg_cont : Continuous g :=
    (((continuous_peak B).comp (continuous_const.mul continuous_id)).pow 4).mul
      (((continuous_peak B).comp (continuous_const.mul continuous_id)).pow 4)
  have hg_nn (ξ : ℝ) : 0 ≤ g ξ := by unfold g; positivity
  have hg_per (ξ : ℝ) (j : ℤ) : g (ξ + (j : ℝ)) = g ξ := by
    unfold g
    have h1 : (u : ℝ) * (ξ + (j : ℝ)) = (u : ℝ) * ξ + (((u : ℤ) * j : ℤ) : ℝ) := by push_cast; ring
    have h2 : (v : ℝ) * (ξ + (j : ℝ)) = (v : ℝ) * ξ + (((v : ℤ) * j : ℤ) : ℝ) := by push_cast; ring
    rw [h1, h2, peak_periodic_int, peak_periodic_int]
  have hfold :
      (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
          R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4) ≤
        13 * ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by
    have heq :
        (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
            R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4) =
        fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by funext ξ; unfold g; ring
    rw [heq]
    exact periodize_lorentz_integral hN1 hg_cont hg_nn hg_per
  let coeff (m₁ m₂ : ℤ) : ℝ :=
    if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
      289 * gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
        (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2
    else 0
  let term (m₁ m₂ : ℤ) (ξ : ℝ) : ℝ :=
    coeff m₁ m₂ * (max 1 (B * |(v : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2
  have hcoeff_nn (m₁ m₂ : ℤ) : 0 ≤ coeff m₁ m₂ := by unfold coeff; split_ifs <;> positivity
  have hterm_nn (m₁ m₂ : ℤ) (ξ : ℝ) : 0 ≤ term m₁ m₂ ξ := mul_nonneg (hcoeff_nn m₁ m₂) (by positivity)
  have hpw (ξ : ℝ) (hξ : ξ ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :
      (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ ≤
        ∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀, term m₁ m₂ ξ := by
    obtain ⟨hgap, hcell⟩ := lorentz_peak4_single_cell_U (t₀ := t₀) (ξ := ξ)
      hU₀ hu1 hu2 hv1 hv2 hB hN1 hN2
    set m₁ : ℤ := round ((u : ℝ) * ξ)
    set m₂ : ℤ := round ((v : ℝ) * ξ)
    have hsingle : (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ ≤ term m₁ m₂ ξ := by
      unfold term coeff; rw [ite_eq_left hgap]; exact hcell
    refine hsingle.trans ?_
    have hinner : term m₁ m₂ ξ ≤ ∑ m₂' ∈ mBox v t₀, term m₁ m₂' ξ :=
      Finset.single_le_sum (fun m₂' _ => hterm_nn m₁ m₂' ξ) (round_mem_mBox hξ)
    exact hinner.trans (Finset.single_le_sum
      (fun m₁' _ => Finset.sum_nonneg fun m₂' _ => hterm_nn m₁' m₂' ξ) (round_mem_mBox hξ))
  have hterm_int (m₁ m₂ : ℤ) :
      IntegrableOn (fun ξ : ℝ => term m₁ m₂ ξ) (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) := by
    have h1 : Continuous (fun ξ : ℝ => max 1 (B * |(v : ℝ) * ξ - (m₂ : ℝ)|)) :=
      continuous_const.max (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const).abs)
    have hcont : Continuous (fun ξ : ℝ => term m₁ m₂ ξ) :=
      continuous_const.mul ((h1.inv₀ fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').pow 2)
    exact hcont.continuousOn.integrableOn_Icc
  have hint_lhs :
      IntegrableOn (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ)
        (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    (((continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).inv₀
      (fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).mul hg_cont).continuousOn.integrableOn_Icc
  have hint_rhs :
      IntegrableOn (fun ξ : ℝ => ∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀, term m₁ m₂ ξ)
        (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hterm_int m₁ m₂
  have hint_le :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
        ∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀,
          ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), term m₁ m₂ ξ := by
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpw).trans_eq ?_
    rw [integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hterm_int m₁ m₂]
    refine Finset.sum_congr rfl fun m₁ _ => integral_finsetSum _ fun m₂ _ => hterm_int m₁ m₂
  have h7' : 7 / (B * (v : ℝ)) ≤ 7 / (B * (U₀ : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hv_ge hBpos.le)
  have heach (m₁ m₂ : ℤ) :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), term m₁ m₂ ξ) ≤
        (7 / (B * (U₀ : ℝ))) * coeff m₁ m₂ := by
    unfold term
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((setIntegral_inv_max_sq_U (a := t₀ - 1 / 2) (b := t₀ + 1 / 2) (m := (m₂ : ℝ)) hBpos hv_pos).trans h7')
      (hcoeff_nn m₁ m₂)
  refine hfold.trans ?_
  have hsum_step :
      13 * (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
        13 * ((7 / (B * (U₀ : ℝ))) * ∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀, coeff m₁ m₂) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine hint_le.trans ((Finset.sum_le_sum fun m₁ _ =>
      Finset.sum_le_sum fun m₂ _ => heach m₁ m₂).trans_eq ?_)
    simp only [← Finset.mul_sum]
  refine hsum_step.trans_eq ?_
  have hpull289 :
      (∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀, coeff m₁ m₂) =
        289 * ∑ m₁ ∈ mBox u t₀, ∑ m₂ ∈ mBox v t₀,
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - t₀)|))⁻¹ ^ 2
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    unfold coeff; split_ifs <;> ring
  rw [hpull289]; ring

private theorem bilDiff_packet_collapse_U {χ W₁ W₂ : ℝ → ℂ} {B N₀ α β U d y z : ℝ}
    {u v : ℕ} {ε : ℤ} (hN1 : 1 ≤ N₀)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) :
    let χ_α (t : ℝ) : ℂ := χ t * Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ : ℝ) : ℂ) * (t : ℂ))
    let Φ (t : ℝ) : ℂ := χ_α t * R15Spec.profile U d (2 * Real.pi * N₀ * y * t)
    let W₂' (x : ℝ) : ℂ := W₂ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (x : ℂ))
    (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
        bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v n *
          R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
          cuspPhase (ε * (n : ℤ)) z) =
      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          Φ (((((u * h₁ : ℕ) : ℤ) - ((v * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
          cuspPhase (ε * (((u * h₁ : ℕ) : ℤ) - ((v * h₂ : ℕ) : ℤ))) z := by
  intro χ_α Φ W₂'
  have hNpos : 0 < N₀ := by linarith
  have hΦ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, Φ t = 0 := fun t ht => by
    unfold Φ χ_α; rw [hχ_supp t ht, zero_mul, zero_mul]
  simp_rw [bilDiffCoeff, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  set m : ℤ := ((u * h₁ : ℕ) : ℤ) - ((v * h₂ : ℕ) : ℤ)
  by_cases hm : ∃ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, u * h₁ = n + v * h₂
  · obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := hm
    have hsum_single :
        (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          χ ((n : ℝ) / N₀) *
            (if u * h₁ = n + v * h₂ then
              W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
            else 0) *
            R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
            cuspPhase (ε * (n : ℤ)) z) =
        χ ((n₀ : ℝ) / N₀) *
          (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))) *
          R15Spec.profile U d (2 * Real.pi * (n₀ : ℝ) * y) *
          cuspPhase (ε * (n₀ : ℤ)) z := by
      rw [Finset.sum_eq_single n₀]
      · rw [ite_eq_left hn₀_eq]
      · intro n _ hne; rw [ite_eq_right (by omega), mul_zero, zero_mul, zero_mul]
      · intro hnot; exact absurd hn₀_mem hnot
    rw [hsum_single]
    have hm_eq : (n₀ : ℤ) = m := by unfold m; omega
    have hm_real : (n₀ : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    have harg : 2 * Real.pi * N₀ * y * ((m : ℝ) / N₀) = 2 * Real.pi * (n₀ : ℝ) * y := by
      rw [← hm_real]; field_simp [hNpos.ne']
    have hexp :
        Complex.exp (2 * ↑Real.pi * Complex.I *
            ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (h₂ : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ : ℝ) : ℂ) * (((m : ℝ) / N₀ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hrel : (m : ℝ) = (u : ℝ) * (h₁ : ℝ) - (v : ℝ) * (h₂ : ℝ) := by unfold m; push_cast; ring
      have hr : α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) =
          (α - β) * (v : ℝ) * (h₂ : ℝ) + α * N₀ * ((m : ℝ) / N₀) := by
        rw [hrel]; field_simp [hNpos.ne']; ring
      have hcast := congrArg (fun r : ℝ => (2 * ↑Real.pi * Complex.I : ℂ) * (r : ℂ)) hr
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, mul_add, mul_assoc] using hcast
    unfold Φ χ_α W₂'
    rw [harg, hexp, ← hm_real, ← hm_eq]
    simp only [Complex.ofReal_natCast]; ring
  · have hzero_lhs :
        (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          χ ((n : ℝ) / N₀) *
            (if u * h₁ = n + v * h₂ then
              W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
            else 0) *
            R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
            cuspPhase (ε * (n : ℤ)) z) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [ite_eq_right (fun heq => hm ⟨n, hn, heq⟩), mul_zero, zero_mul, zero_mul]
    rw [hzero_lhs]
    have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
      intro hmem
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := by have := (le_div_iff₀ hNpos).mp hmem.1; linarith
        exact_mod_cast this
      have hm_le : m.toNat ≤ ⌊2 * N₀⌋₊ := by
        refine Nat.le_floor ?_
        have h1 := (div_le_iff₀ hNpos).mp hmem.2
        have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
        linarith
      apply hm
      refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, ?_⟩
      unfold m at hm_pos ⊢; omega
    rw [hΦ_supp _ hnot_mem, mul_zero, zero_mul]

private theorem bilDiff_fourier_factor_U {W₁ W₂' Φ : ℝ → ℂ} {B N₀ z : ℝ} {U' V' : ℕ} {ε : ℤ}
    (hF_int : Integrable (𝓕 Φ))
    (hF_inv : ∀ t : ℝ, Φ t = ∫ η : ℝ, Complex.exp (↑(2 * Real.pi * (η * t)) * Complex.I) * (𝓕 Φ η)) :
    (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          Φ (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) =
      ∫ η : ℝ, (𝓕 Φ η) *
        (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ((ε : ℝ) * z + η / N₀))) *
        (∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))) := by
  have hterm_int (h₁ h₂ : ℕ) :
      Integrable (fun η : ℝ =>
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
            Complex.I) * 𝓕 Φ η) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) := by
    have hc : Continuous (fun η : ℝ =>
        Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
          Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).mul continuous_const)
    have hmeas : AEStronglyMeasurable (fun η : ℝ =>
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
            Complex.I) * 𝓕 Φ η) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) volume :=
      (aestronglyMeasurable_const.mul
        (hc.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)).mul aestronglyMeasurable_const
    refine (hF_int.norm.const_mul (‖W₁ (h₁ : ℝ)‖ * ‖W₂' (h₂ : ℝ)‖)).mono' hmeas
      (Eventually.of_forall fun η => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, R15.seed_phase_norm, one_mul, mul_one, le_rfl]
  have h1 :
      (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          Φ (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) =
      ∫ η : ℝ, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
            Complex.I) * 𝓕 Φ η) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z := by
    rw [integral_finsetSum _ fun h₁ _ => integrable_finsetSum _ fun h₂ _ => hterm_int h₁ h₂]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [integral_finsetSum _ fun h₂ _ => hterm_int h₁ h₂]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [hF_inv _, ← integral_const_mul, ← integral_mul_const]
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  have hph :
      Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
          Complex.I) *
        cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z =
      cuspPhase (h₁ : ℤ) ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) *
        cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀))) := by
    unfold cuspPhase; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc
    W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
        (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
          Complex.I) * 𝓕 Φ η) *
        cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z
        = 𝓕 Φ η * (W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ)) *
            (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
              Complex.I) *
              cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) := by ring
    _ = 𝓕 Φ η * (W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ)) *
          (cuspPhase (h₁ : ℤ) ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) *
            cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))) := by rw [hph]
    _ = _ := by ring

theorem bilDiff_packet_bound_U {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d y z : ℝ}
    {U₀ u v : ℕ} {ε : ℤ}
    (hU₀ : 1 ≤ U₀) (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * B * (U₀ : ℝ))
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hy : 0 < y)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    ‖R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v) (R15Gram.point z y)‖ ≤
      Real.sqrt y * (bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B N₀ α β U₀ *
        (B * N₀ / (U₀ : ℝ))) *
        ∑ m₁ ∈ mBox u ((ε : ℝ) * z), ∑ m₂ ∈ mBox v ((ε : ℝ) * z),
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
          else 0 := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  rw [R15Gram.packet_point _ _ _ _ _ hy]
  have hfactor :
      (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v n *
            ((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y)) *
            cuspPhase (ε * (n : ℤ)) z) =
        (Real.sqrt y : ℂ) *
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v n *
              R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
              cuspPhase (ε * (n : ℤ)) z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y),
    mul_assoc (Real.sqrt y)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg y)
  let χ_α (t : ℝ) : ℂ := χ t * Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ : ℝ) : ℂ) * (t : ℂ))
  let Φ (t : ℝ) : ℂ := χ_α t * R15Spec.profile U d (2 * Real.pi * N₀ * y * t)
  let W₂' (x : ℝ) : ℂ := W₂ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (x : ℂ))
  have hχ_deriv' : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ * (1 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk t; simpa using hχ_deriv k hk t
  obtain ⟨hχα_sm, hχα_deriv⟩ := smooth_mul_exp_deriv_bound (M := 1) (K := Kχ)
    (γ := α * N₀) (n := 2) le_rfl hKχ hχ hχ_deriv'
  have hχα_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ_α t = 0 := fun t ht => by
    unfold χ_α; rw [hχ_supp t ht, zero_mul]
  have hχα_deriv1 : ∀ k : ℕ, k ≤ 2 → ∀ t,
      ‖iteratedDeriv k χ_α t‖ ≤ (Kχ * (1 + 7 * |α| * N₀) ^ 2) * (1 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk t
    have h := hχα_deriv k hk t
    have habs : |α * N₀| = |α| * N₀ := by rw [abs_mul, abs_of_pos hNpos]
    refine h.trans_eq ?_; rw [habs]; ring
  set MΦ : ℝ := 141 * hatC2 * (Kχ * (1 + 7 * |α| * N₀) ^ 2)
  have hΦ_ctrl : R15.SeedCtrl 2 Φ MΦ := by
    have hctrl := smooth_scaled_product_ctrl (W := χ_α) (M := 1)
      (K := Kχ * (1 + 7 * |α| * N₀) ^ 2) (U := U) (d := d) (y := N₀ * y)
      le_rfl (by positivity) hU hd (mul_pos hNpos hy) hχα_sm
      (by simpa using hχα_supp) hχα_deriv1
    have hfn : (fun s : ℝ => χ_α (1 * s) * R15Spec.profile U d (2 * Real.pi * 1 * (N₀ * y) * s)) = Φ := by
      funext s; unfold Φ; congr 1
      · simp
      · congr 1; ring
    rwa [hfn] at hctrl
  have hΦ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, Φ t = 0 := fun t ht => by
    unfold Φ; rw [hχα_supp t ht, zero_mul]
  obtain ⟨hF_int, hF_inv⟩ := fourier_inv_c2 hΦ_ctrl.nonneg hΦ_ctrl.smooth hΦ_supp hΦ_ctrl.bound
  obtain ⟨hW₂'_sm, hW₂'_deriv0⟩ := smooth_mul_exp_deriv_bound (M := B) (K := Kw)
    (γ := (α - β) * (v : ℝ)) (n := 4) hB hKw hW₂ hW₂_deriv
  have hW₂'_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂' x = 0 := fun x hx => by
    unfold W₂'; rw [hW₂_supp x hx, zero_mul]
  set Kw₂ : ℝ := Kw * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4
  have hKw₂_nn : 0 ≤ Kw₂ := by unfold Kw₂; positivity
  have hW₂'_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂' x‖ ≤ Kw₂ * B ^ (-(k : ℤ)) := by
    intro k hk x
    refine (hW₂'_deriv0 k hk x).trans ?_
    have hvR : (v : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hv2
    have h1 : 1 + 7 * B * |(α - β) * (v : ℝ)| ≤ 1 + 28 * B * (U₀ : ℝ) * |α - β| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (v : ℝ) from Nat.cast_nonneg v)]
      have : 7 * B * (|α - β| * (v : ℝ)) ≤ 7 * B * (|α - β| * (4 * (U₀ : ℝ))) := by gcongr
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) h1 4
    unfold Kw₂; gcongr
  rw [bilDiff_packet_collapse_U (W₁ := W₁) (W₂ := W₂) (B := B) (α := α) (β := β) (U := U) (d := d)
    (y := y) (z := z) (u := u) (v := v) (ε := ε) hN1 hχ_supp]
  change ‖∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
        Φ (((((u * h₁ : ℕ) : ℤ) - ((v * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
        cuspPhase (ε * (((u * h₁ : ℕ) : ℤ) - ((v * h₂ : ℕ) : ℤ))) z‖ ≤ _
  rw [bilDiff_fourier_factor_U (U' := u) (V' := v) (z := z) (ε := ε) hF_int hF_inv]
  let S₁ (ξ : ℝ) : ℂ := ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((u : ℝ) * ξ)
  let S₂ (ξ : ℝ) : ℂ := ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((v : ℝ) * ξ))
  have hpeak_neg (D θ : ℝ) : R15.peak D (-θ) = R15.peak D θ := R15.peak_neg_eq D θ
  have hS1_cont : Continuous S₁ := by
    unfold S₁
    have hfn : (fun ξ : ℝ => ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((u : ℝ) * ξ)) =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (fun ξ : ℝ => W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((u : ℝ) * ξ)) := by
      funext ξ; simp
    rw [hfn]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb => ha.add hb) continuous_const fun _ _ => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hS2_cont : Continuous S₂ := by
    unfold S₂
    have hfn : (fun ξ : ℝ => ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((v : ℝ) * ξ))) =
        ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (fun ξ : ℝ => W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((v : ℝ) * ξ))) := by
      funext ξ; simp
    rw [hfn]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb => ha.add hb) continuous_const fun _ _ => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).neg)))
  have hint_norm :
      Integrable (fun η : ℝ => ‖𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖) := by
    have hbd (η : ℝ) :
        ‖𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
          (49 * Kw * Kw₂ * B ^ 2) * ‖𝓕 Φ η‖ := by
      rw [norm_mul, norm_mul]
      have h1 := (smooth_exp_sum_peak4 hB hKw hW₁ hW₁_supp hW₁_deriv ((u : ℝ) * ((ε : ℝ) * z + η / N₀))).trans
        (mul_le_of_le_one_right (by positivity)
          ((pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)))
      have h2 := (smooth_exp_sum_peak4 hB hKw₂_nn hW₂'_sm hW₂'_supp hW₂'_deriv
        (-((v : ℝ) * ((ε : ℝ) * z + η / N₀)))).trans
        (mul_le_of_le_one_right (by positivity)
          ((pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)))
      have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      calc
        ‖𝓕 Φ η‖ * ‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖
            = ‖𝓕 Φ η‖ * (‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖) := by ring
        _ ≤ ‖𝓕 Φ η‖ * (7 * Kw * B * (7 * Kw₂ * B)) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = (49 * Kw * Kw₂ * B ^ 2) * ‖𝓕 Φ η‖ := by ring
    refine (hF_int.norm.const_mul (49 * Kw * Kw₂ * B ^ 2)).mono'
      (((hF_int.aestronglyMeasurable.mul
          ((hS1_cont.comp (continuous_const.add (continuous_id.div_const N₀))).aestronglyMeasurable)).mul
          ((hS2_cont.comp (continuous_const.add (continuous_id.div_const N₀))).aestronglyMeasurable)).norm)
      (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd η)
  have hmaj_int :
      Integrable (fun η : ℝ =>
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ((1 + η ^ 2)⁻¹ * R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4)) := by
    have hcont : Continuous (fun η : ℝ =>
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ((1 + η ^ 2)⁻¹ * R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4)) := by
      refine continuous_const.mul ((((continuous_const.add (continuous_id.pow 2)).inv₀
        (fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).mul ?_).mul ?_)
      · exact ((continuous_peak B).comp (continuous_const.mul
          (continuous_const.add (continuous_id.div_const N₀)))).pow 4
      · exact ((continuous_peak B).comp (continuous_const.mul
          (continuous_const.add (continuous_id.div_const N₀)))).pow 4
    refine (integrable_inv_one_add_sq.const_mul (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (by have := hΦ_ctrl.nonneg; positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hΦ_ctrl.nonneg; positivity)
    have hp1 : R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)
    have hp2 : R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)
    calc
      (1 + η ^ 2)⁻¹ * R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
          R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4
          ≤ (1 + η ^ 2)⁻¹ * 1 * 1 := by gcongr
      _ = (1 + η ^ 2)⁻¹ := by ring
  have hstep1 :
      ‖∫ η : ℝ, 𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ∫ η : ℝ, (1 + η ^ 2)⁻¹ *
            R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint_norm hmaj_int fun η => ?_)
    rw [norm_mul, norm_mul]
    have hF_bd := fourier_c2_decay hΦ_ctrl.nonneg hΦ_ctrl.smooth hΦ_supp hΦ_ctrl.bound η
    have hS1_bd := smooth_exp_sum_peak4 hB hKw hW₁ hW₁_supp hW₁_deriv ((u : ℝ) * ((ε : ℝ) * z + η / N₀))
    have hS2_bd := smooth_exp_sum_peak4 hB hKw₂_nn hW₂'_sm hW₂'_supp hW₂'_deriv
      (-((v : ℝ) * ((ε : ℝ) * z + η / N₀)))
    rw [hpeak_neg] at hS2_bd
    have hMΦ_nn : 0 ≤ MΦ := by
      have hhat : (0 : ℝ) < hatC2 := by linarith [hatC2_ge_one]
      unfold MΦ; positivity
    have hprod :
        ‖𝓕 Φ η‖ * ‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
          (4 * MΦ / (1 + η ^ 2)) *
            (7 * Kw * B * R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) *
            (7 * Kw₂ * B * R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) := by gcongr
    exact hprod.trans_eq (by ring)
  have hchg :
      (∫ η : ℝ, (1 + η ^ 2)⁻¹ *
          R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
          R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) =
        N₀ * ∫ ξ : ℝ, (1 + (N₀ * (ξ - (ε : ℝ) * z)) ^ 2)⁻¹ *
          R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4 := by
    have h1 := Measure.integral_comp_mul_left
      (fun s : ℝ => (1 + (N₀ * s) ^ 2)⁻¹ *
        R15.peak B ((u : ℝ) * ((ε : ℝ) * z + s)) ^ 4 *
        R15.peak B ((v : ℝ) * ((ε : ℝ) * z + s)) ^ 4) N₀⁻¹
    rw [inv_inv, abs_of_pos hNpos, smul_eq_mul] at h1
    have hsimp :
        (fun η : ℝ => (1 + (N₀ * (N₀⁻¹ * η)) ^ 2)⁻¹ *
            R15.peak B ((u : ℝ) * ((ε : ℝ) * z + N₀⁻¹ * η)) ^ 4 *
            R15.peak B ((v : ℝ) * ((ε : ℝ) * z + N₀⁻¹ * η)) ^ 4) =
        (fun η : ℝ => (1 + η ^ 2)⁻¹ *
            R15.peak B ((u : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((v : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) := by
      funext η; rw [mul_inv_cancel_left₀ hNpos.ne', show N₀⁻¹ * η = η / N₀ by ring]
    rw [hsimp] at h1
    rw [h1]
    congr 1
    have h2 := integral_add_left_eq_self (μ := volume)
      (fun ξ : ℝ => (1 + (N₀ * (ξ - (ε : ℝ) * z)) ^ 2)⁻¹ *
        R15.peak B ((u : ℝ) * ξ) ^ 4 * R15.peak B ((v : ℝ) * ξ) ^ 4) ((ε : ℝ) * z)
    simpa [add_sub_cancel_left] using h2
  refine hstep1.trans ?_
  rw [hchg]
  have hMΦ_nn : 0 ≤ MΦ := by
      have hhat : (0 : ℝ) < hatC2 := by linarith [hatC2_ge_one]
      unfold MΦ; positivity
  have hgrid := lorentz_peak4_integral_U_le (t₀ := (ε : ℝ) * z) hU₀ hu1 hu2 hv1 hv2 hB hN1 hN2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrid hNpos.le) (by positivity)).trans_eq ?_
  unfold bilPacketConst MΦ Kw₂ phaseFactorU
  field_simp [hBpos.ne', hUpos.ne']

/-! ### 2. Pair-averaged diagonal `L²` bound -/


end PascadiTwf.Bilinear
end
