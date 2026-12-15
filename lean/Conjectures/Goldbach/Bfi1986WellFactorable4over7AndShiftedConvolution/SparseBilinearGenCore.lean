import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.SparseBilinearSieve

/-!
Layer 4 (Part 5a): Core `U₀`-scaled bilinear-difference weights, Lorentz peak integral,
diagonal bound, and single-pair `costAt` bound at `q = c * u * v` (`scale = 1`).
-/

noncomputable section

namespace Bfi47Spec.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted
open Bfi47Spec.Watt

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

/-- Linear phase inflation factor for `u, v ∈ [U₀, 4 U₀]`, arbitrary `scale ≥ 1`. -/
def phaseFactorU (B N₀ α β : ℝ) (scale U₀ : ℕ) : ℝ :=
  (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4

theorem one_le_phaseFactorU {B N₀ α β : ℝ} {scale U₀ : ℕ} (hB : 0 ≤ B) (hN : 0 ≤ N₀) :
    1 ≤ phaseFactorU B N₀ α β scale U₀ := by
  unfold phaseFactorU
  have h1 : 1 ≤ 1 + 7 * |α| * N₀ / (scale : ℝ) := by
    have : 0 ≤ 7 * |α| * N₀ / (scale : ℝ) := by positivity
    linarith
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

private theorem lorentz_peak4_single_cell_U {U₀ scale u v : ℕ} {B N₀ t₀ ξ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)) :
    let m₁ : ℤ := round (((scale * u : ℕ) : ℝ) * ξ)
    let m₂ : ℤ := round (((scale * v : ℕ) : ℝ) * ξ)
    |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) ∧
    (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
        (R15.peak B (((scale * u : ℕ) : ℝ) * ξ) ^ 4 * R15.peak B (((scale * v : ℕ) : ℝ) * ξ) ^ 4) ≤
      289 * gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
        (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2 *
        (max 1 (B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2 := by
  intro m₁ m₂
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hu1)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have hsu_pos : (0 : ℝ) < ((scale * u : ℕ) : ℝ) := by push_cast; positivity
  have hu_ge : (U₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have huR : (u : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hu2
  have hvR : (v : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hv2
  have hd₁ : |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hd₂ : |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hgap_bd : |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) := by
    have hreal : |(((v : ℤ) * m₁ - (u : ℤ) * m₂ : ℤ) : ℝ)| ≤ 4 * (U₀ : ℝ) := by
      have hid : (((v : ℤ) * m₁ - (u : ℤ) * m₂ : ℤ) : ℝ) =
          (u : ℝ) * (((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)) - (v : ℝ) * (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)) := by
        push_cast; ring
      rw [hid]
      calc
        |(u : ℝ) * (((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)) - (v : ℝ) * (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ))|
            ≤ |(u : ℝ) * (((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ))| + |(v : ℝ) * (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ))| :=
          abs_sub _ _
        _ = (u : ℝ) * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)| + (v : ℝ) * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
        _ ≤ (u : ℝ) * (1 / 2) + (v : ℝ) * (1 / 2) := by gcongr
        _ ≤ 4 * (U₀ : ℝ) := by linarith
    have hcast : ((|(v : ℤ) * m₁ - (u : ℤ) * m₂| : ℤ) : ℝ) ≤ ((4 * (U₀ : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hreal
    exact_mod_cast hcast
  refine ⟨hgap_bd, ?_⟩
  set a := max (1 : ℝ) (B * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)|)
  set b := max (1 : ℝ) (B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|)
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
          (v : ℝ) * (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * (((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)) := by
        push_cast; ring
      rw [hid]
      have htri :
          |(v : ℝ) * (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * (((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ))| ≤
            (v : ℝ) * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| + (u : ℝ) * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos hu_pos]
      have hBa : B * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| ≤ a := le_max_right _ _
      have hBb : B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)| ≤ b := le_max_right _ _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        B * |(v : ℝ) * (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)) - (u : ℝ) * (((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ))|
            ≤ B * ((v : ℝ) * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| + (u : ℝ) * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri hBpos.le
        _ = (v : ℝ) * (B * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)|) + (u : ℝ) * (B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|) := by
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
      c⁻¹ ^ 2 * a⁻¹ ^ 2 ≤ 289 * (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2 := by
    have hmax_le : max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|) ≤ 17 * max c a := by
      refine max_le (by linarith [hc1.trans (le_max_left c a)]) ?_
      have htri : |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)| ≤ |ξ - t₀| + |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| / ((scale * u : ℕ) : ℝ) := by
        have hid : (m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀ = (ξ - t₀) - (((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)) / ((scale * u : ℕ) : ℝ) := by
          field_simp [hsu_pos.ne']; ring
        rw [hid]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_div, abs_of_pos hsu_pos]
      have hratio : N₀ / (B * ((scale * u : ℕ) : ℝ)) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]
        calc
          N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) := hN2
          _ ≤ 16 * (scale : ℝ) * B * (u : ℝ) := mul_le_mul_of_nonneg_left hu_ge (by positivity)
          _ = 16 * (B * ((scale * u : ℕ) : ℝ)) := by push_cast; ring
      have hN0_nn : 0 ≤ N₀ := by linarith
      calc
        N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|
            ≤ N₀ * (|ξ - t₀| + |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)| / ((scale * u : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htri hN0_nn
        _ = N₀ * |ξ - t₀| + (N₀ / (B * ((scale * u : ℕ) : ℝ))) * (B * |((scale * u : ℕ) : ℝ) * ξ - (m₁ : ℝ)|) := by
          field_simp [hBpos.ne', hsu_pos.ne']
        _ ≤ c + 16 * a := by gcongr <;> exact le_max_right _ _
        _ ≤ max c a + 16 * max c a := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = 17 * max c a := by ring
    have hinv1 : (17 * max c a)⁻¹ ≤ (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ :=
      inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    have hca_inv : c⁻¹ * a⁻¹ ≤ (max c a)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (hc1.trans (le_max_left _ _))) ?_
      rcases le_total c a with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have h17 : c⁻¹ * a⁻¹ ≤ 17 * (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ := by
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
    _ ≤ (289 * (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2) *
          gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 * b⁻¹ ^ 2 := by gcongr
    _ = 289 * gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2 *
          (max 1 (B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2 := by unfold b; ring

theorem lorentz_peak4_integral_U_le {U₀ scale u v : ℕ} {B N₀ t₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)) :
    (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
        R15.peak B (((scale * u : ℕ) : ℝ) * ξ) ^ 4 * R15.peak B (((scale * v : ℕ) : ℝ) * ξ) ^ 4) ≤
      26299 / ((scale : ℝ) * B * (U₀ : ℝ)) *
        ∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀,
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2
          else 0 := by
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have hsv_pos : (0 : ℝ) < ((scale * v : ℕ) : ℝ) := by push_cast; positivity
  have hv_ge : (U₀ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
  let g (ξ : ℝ) : ℝ := R15.peak B (((scale * u : ℕ) : ℝ) * ξ) ^ 4 * R15.peak B (((scale * v : ℕ) : ℝ) * ξ) ^ 4
  have hg_cont : Continuous g :=
    (((continuous_peak B).comp (continuous_const.mul continuous_id)).pow 4).mul
      (((continuous_peak B).comp (continuous_const.mul continuous_id)).pow 4)
  have hg_nn (ξ : ℝ) : 0 ≤ g ξ := by unfold g; positivity
  have hg_per (ξ : ℝ) (j : ℤ) : g (ξ + (j : ℝ)) = g ξ := by
    unfold g
    have h1 : ((scale * u : ℕ) : ℝ) * (ξ + (j : ℝ)) = ((scale * u : ℕ) : ℝ) * ξ + ((((scale * u : ℕ) : ℤ) * j : ℤ) : ℝ) := by push_cast; ring
    have h2 : ((scale * v : ℕ) : ℝ) * (ξ + (j : ℝ)) = ((scale * v : ℕ) : ℝ) * ξ + ((((scale * v : ℕ) : ℤ) * j : ℤ) : ℝ) := by push_cast; ring
    rw [h1, h2, peak_periodic_int, peak_periodic_int]
  have hfold :
      (∫ ξ : ℝ, (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
          R15.peak B (((scale * u : ℕ) : ℝ) * ξ) ^ 4 * R15.peak B (((scale * v : ℕ) : ℝ) * ξ) ^ 4) ≤
        13 * ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by
    have heq :
        (fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ *
            R15.peak B (((scale * u : ℕ) : ℝ) * ξ) ^ 4 * R15.peak B (((scale * v : ℕ) : ℝ) * ξ) ^ 4) =
        fun ξ : ℝ => (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ := by funext ξ; unfold g; ring
    rw [heq]
    exact periodize_lorentz_integral hN1 hg_cont hg_nn hg_per
  let coeff (m₁ m₂ : ℤ) : ℝ :=
    if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
      289 * gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
        (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2
    else 0
  let term (m₁ m₂ : ℤ) (ξ : ℝ) : ℝ :=
    coeff m₁ m₂ * (max 1 (B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|))⁻¹ ^ 2
  have hcoeff_nn (m₁ m₂ : ℤ) : 0 ≤ coeff m₁ m₂ := by unfold coeff; split_ifs <;> positivity
  have hterm_nn (m₁ m₂ : ℤ) (ξ : ℝ) : 0 ≤ term m₁ m₂ ξ := mul_nonneg (hcoeff_nn m₁ m₂) (by positivity)
  have hpw (ξ : ℝ) (hξ : ξ ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :
      (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ ≤
        ∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀, term m₁ m₂ ξ := by
    obtain ⟨hgap, hcell⟩ := lorentz_peak4_single_cell_U (t₀ := t₀) (ξ := ξ)
      hU₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2
    set m₁ : ℤ := round (((scale * u : ℕ) : ℝ) * ξ)
    set m₂ : ℤ := round (((scale * v : ℕ) : ℝ) * ξ)
    have hsingle : (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ ≤ term m₁ m₂ ξ := by
      unfold term coeff; rw [ite_eq_left hgap]; exact hcell
    refine hsingle.trans ?_
    have hinner : term m₁ m₂ ξ ≤ ∑ m₂' ∈ mBox (scale * v) t₀, term m₁ m₂' ξ :=
      Finset.single_le_sum (fun m₂' _ => hterm_nn m₁ m₂' ξ) (round_mem_mBox hξ)
    exact hinner.trans (Finset.single_le_sum
      (fun m₁' _ => Finset.sum_nonneg fun m₂' _ => hterm_nn m₁' m₂' ξ) (round_mem_mBox hξ))
  have hterm_int (m₁ m₂ : ℤ) :
      IntegrableOn (fun ξ : ℝ => term m₁ m₂ ξ) (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) := by
    have h1 : Continuous (fun ξ : ℝ => max 1 (B * |((scale * v : ℕ) : ℝ) * ξ - (m₂ : ℝ)|)) :=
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
      IntegrableOn (fun ξ : ℝ => ∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀, term m₁ m₂ ξ)
        (Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) :=
    integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hterm_int m₁ m₂
  have hint_le :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
        ∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀,
          ∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), term m₁ m₂ ξ := by
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpw).trans_eq ?_
    rw [integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hterm_int m₁ m₂]
    refine Finset.sum_congr rfl fun m₁ _ => integral_finsetSum _ fun m₂ _ => hterm_int m₁ m₂
  have h7' : 7 / (B * ((scale * v : ℕ) : ℝ)) ≤ 7 / ((scale : ℝ) * B * (U₀ : ℝ)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    push_cast; nlinarith [mul_pos hscpos hBpos]
  have heach (m₁ m₂ : ℤ) :
      (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), term m₁ m₂ ξ) ≤
        (7 / ((scale : ℝ) * B * (U₀ : ℝ))) * coeff m₁ m₂ := by
    unfold term
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((setIntegral_inv_max_sq_U (a := t₀ - 1 / 2) (b := t₀ + 1 / 2) (m := (m₂ : ℝ)) hBpos hsv_pos).trans h7')
      (hcoeff_nn m₁ m₂)
  refine hfold.trans ?_
  have hsum_step :
      13 * (∫ ξ in Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), (1 + (N₀ * (ξ - t₀)) ^ 2)⁻¹ * g ξ) ≤
        13 * ((7 / ((scale : ℝ) * B * (U₀ : ℝ))) * ∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀, coeff m₁ m₂) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine hint_le.trans ((Finset.sum_le_sum fun m₁ _ =>
      Finset.sum_le_sum fun m₂ _ => heach m₁ m₂).trans_eq ?_)
    simp only [← Finset.mul_sum]
  refine hsum_step.trans_eq ?_
  have hpull289 :
      (∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀, coeff m₁ m₂) =
        289 * ∑ m₁ ∈ mBox (scale * u) t₀, ∑ m₂ ∈ mBox (scale * v) t₀,
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - t₀)|))⁻¹ ^ 2
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    unfold coeff; split_ifs <;> ring
  rw [hpull289]; ring

set_option maxHeartbeats 600000 in
theorem bilDiff_packet_bound_U {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d y z : ℝ}
    {U₀ scale u v : ℕ} {ε : ℤ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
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
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) (R15Gram.point z y)‖ ≤
      Real.sqrt y * (bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B N₀ α β scale U₀ *
        (B * N₀ / ((scale : ℝ) * (U₀ : ℝ)))) *
        ∑ m₁ ∈ mBox (scale * u) ((ε : ℝ) * z), ∑ m₂ ∈ mBox (scale * v) ((ε : ℝ) * z),
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
          else 0 := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  set U' : ℕ := scale * u
  set V' : ℕ := scale * v
  rw [R15Gram.packet_point _ _ _ _ _ hy]
  have hfactor :
      (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n *
            ((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y)) *
            cuspPhase (ε * (n : ℤ)) z) =
        (Real.sqrt y : ℂ) *
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n *
              R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
              cuspPhase (ε * (n : ℤ)) z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y),
    mul_assoc (Real.sqrt y)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg y)
  let χ_α (t : ℝ) : ℂ := χ t * Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ / (scale : ℝ) : ℝ) : ℂ) * (t : ℂ))
  let Φ (t : ℝ) : ℂ := χ_α t * R15Spec.profile U d (2 * Real.pi * N₀ * y * t)
  let W₂' (x : ℝ) : ℂ := W₂ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (x : ℂ))
  have hχ_deriv' : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ * (1 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk t; simpa using hχ_deriv k hk t
  obtain ⟨hχα_sm, hχα_deriv⟩ := smooth_mul_exp_deriv_bound (M := 1) (K := Kχ)
    (γ := α * N₀ / (scale : ℝ)) (n := 2) le_rfl hKχ hχ hχ_deriv'
  have hχα_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ_α t = 0 := fun t ht => by
    unfold χ_α; rw [hχ_supp t ht, zero_mul]
  have hχα_deriv1 : ∀ k : ℕ, k ≤ 2 → ∀ t,
      ‖iteratedDeriv k χ_α t‖ ≤ (Kχ * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2) * (1 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk t
    have h := hχα_deriv k hk t
    have habs : |α * N₀ / (scale : ℝ)| = |α| * N₀ / (scale : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hNpos, abs_of_pos hscpos]
    refine h.trans_eq ?_; rw [habs]; ring
  set MΦ : ℝ := 141 * hatC2 * (Kχ * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2)
  have hΦ_ctrl : R15.SeedCtrl 2 Φ MΦ := by
    have hctrl := smooth_scaled_product_ctrl (W := χ_α) (M := 1)
      (K := Kχ * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2) (U := U) (d := d) (y := N₀ * y)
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
  rw [bilDiff_packet_collapse (W₁ := W₁) (W₂ := W₂) (B := B) (α := α) (β := β) (U := U) (d := d)
    (y := y) (z := z) (u := u) (v := v) (ε := ε) hscale hN1 hχ_supp]
  change ‖∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
        Φ (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
        cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z‖ ≤ _
  rw [bilDiff_fourier_factor (U' := U') (V' := V') (z := z) (ε := ε) hF_int hF_inv]
  let S₁ (ξ : ℝ) : ℂ := ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ξ)
  let S₂ (ξ : ℝ) : ℂ := ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ξ))
  have hpeak_neg (D θ : ℝ) : R15.peak D (-θ) = R15.peak D θ := R15.peak_neg_eq D θ
  have hS1_cont : Continuous S₁ := by
    unfold S₁
    have hfn : (fun ξ : ℝ => ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ξ)) =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (fun ξ : ℝ => W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ξ)) := by
      funext ξ; simp
    rw [hfn]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb => ha.add hb) continuous_const fun _ _ => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hS2_cont : Continuous S₂ := by
    unfold S₂
    have hfn : (fun ξ : ℝ => ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ξ))) =
        ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (fun ξ : ℝ => W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ξ))) := by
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
      have h1 := (smooth_exp_sum_peak4 hB hKw hW₁ hW₁_supp hW₁_deriv ((U' : ℝ) * ((ε : ℝ) * z + η / N₀))).trans
        (mul_le_of_le_one_right (by positivity)
          ((pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)))
      have h2 := (smooth_exp_sum_peak4 hB hKw₂_nn hW₂'_sm hW₂'_supp hW₂'_deriv
        (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))).trans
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
          ((1 + η ^ 2)⁻¹ * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4)) := by
    have hcont : Continuous (fun η : ℝ =>
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ((1 + η ^ 2)⁻¹ * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4)) := by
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
    have hp1 : R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)
    have hp2 : R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)
    calc
      (1 + η ^ 2)⁻¹ * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
          R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4
          ≤ (1 + η ^ 2)⁻¹ * 1 * 1 := by gcongr
      _ = (1 + η ^ 2)⁻¹ := by ring
  have hstep1 :
      ‖∫ η : ℝ, 𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ∫ η : ℝ, (1 + η ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint_norm hmaj_int fun η => ?_)
    rw [norm_mul, norm_mul]
    have hF_bd := fourier_c2_decay hΦ_ctrl.nonneg hΦ_ctrl.smooth hΦ_supp hΦ_ctrl.bound η
    have hS1_bd := smooth_exp_sum_peak4 hB hKw hW₁ hW₁_supp hW₁_deriv ((U' : ℝ) * ((ε : ℝ) * z + η / N₀))
    have hS2_bd := smooth_exp_sum_peak4 hB hKw₂_nn hW₂'_sm hW₂'_supp hW₂'_deriv
      (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))
    rw [hpeak_neg] at hS2_bd
    have hMΦ_nn : 0 ≤ MΦ := by
      have hhat : (0 : ℝ) < hatC2 := by linarith [hatC2_ge_one]
      unfold MΦ; positivity
    have hprod :
        ‖𝓕 Φ η‖ * ‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
          (4 * MΦ / (1 + η ^ 2)) *
            (7 * Kw * B * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) *
            (7 * Kw₂ * B * R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) := by gcongr
    exact hprod.trans_eq (by ring)
  have hchg :
      (∫ η : ℝ, (1 + η ^ 2)⁻¹ *
          R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
          R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) =
        N₀ * ∫ ξ : ℝ, (1 + (N₀ * (ξ - (ε : ℝ) * z)) ^ 2)⁻¹ *
          R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4 := by
    have h1 := Measure.integral_comp_mul_left
      (fun s : ℝ => (1 + (N₀ * s) ^ 2)⁻¹ *
        R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + s)) ^ 4 *
        R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + s)) ^ 4) N₀⁻¹
    rw [inv_inv, abs_of_pos hNpos, smul_eq_mul] at h1
    have hsimp :
        (fun η : ℝ => (1 + (N₀ * (N₀⁻¹ * η)) ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + N₀⁻¹ * η)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + N₀⁻¹ * η)) ^ 4) =
        (fun η : ℝ => (1 + η ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) := by
      funext η; rw [mul_inv_cancel_left₀ hNpos.ne', show N₀⁻¹ * η = η / N₀ by ring]
    rw [hsimp] at h1
    rw [h1]
    congr 1
    have h2 := integral_add_left_eq_self (μ := volume)
      (fun ξ : ℝ => (1 + (N₀ * (ξ - (ε : ℝ) * z)) ^ 2)⁻¹ *
        R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4) ((ε : ℝ) * z)
    simpa [add_sub_cancel_left] using h2
  refine hstep1.trans ?_
  rw [hchg]
  have hMΦ_nn : 0 ≤ MΦ := by
      have hhat : (0 : ℝ) < hatC2 := by linarith [hatC2_ge_one]
      unfold MΦ; positivity
  have hgrid := lorentz_peak4_integral_U_le (t₀ := (ε : ℝ) * z) hU₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrid hNpos.le) (by positivity)).trans_eq ?_
  unfold bilPacketConst MΦ Kw₂ phaseFactorU U' V'
  field_simp [hBpos.ne', hUpos.ne', hscpos.ne']

/-! ### 2. Pair-averaged diagonal `L²` bound -/

private theorem card_cong_Icc_U_le_anyB {B : ℝ} {U₀ v : ℕ}
    (hU₀ : 1 ≤ U₀) (hv : U₀ ≤ v) (hB1 : 1 ≤ B) (h₀ : ℕ) :
    (((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀ [MOD v])).card : ℝ) ≤
      9 * max 1 (B / (U₀ : ℝ)) := by
  have hvpos : 0 < v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv)
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hvposR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hvpos
  let F := (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀ [MOD v])
  have hinj : Set.InjOn (fun h : ℕ => h / v) (F : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : a % v = h₀ % v := (Finset.mem_filter.mp ha).2
    have hmb : b % v = h₀ % v := (Finset.mem_filter.mp hb).2
    rw [← Nat.div_add_mod' a v, ← Nat.div_add_mod' b v, hab, hma, hmb]
  have hsub : F.image (fun h : ℕ => h / v) ⊆ Finset.range (⌊2 * B⌋₊ / v + 1) := by
    intro q hq
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    have hle : h ≤ ⌊2 * B⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hcard : F.card ≤ ⌊2 * B⌋₊ / v + 1 := by
    calc F.card = (F.image (fun h : ℕ => h / v)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊2 * B⌋₊ / v + 1)).card := Finset.card_le_card hsub
      _ = ⌊2 * B⌋₊ / v + 1 := Finset.card_range _
  have hdiv : ((⌊2 * B⌋₊ / v : ℕ) : ℝ) ≤ 2 * (B / (U₀ : ℝ)) := by
    have h1 : ((⌊2 * B⌋₊ / v : ℕ) : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) / (v : ℝ) := by
      simpa using (Nat.cast_div_le (m := ⌊2 * B⌋₊) (n := v) (α := ℝ))
    have h2 : (⌊2 * B⌋₊ : ℝ) / (v : ℝ) ≤ (2 * B) / (U₀ : ℝ) :=
      div_le_div₀ (by linarith) (Nat.floor_le (by linarith)) hUpos (by exact_mod_cast hv)
    exact (h1.trans h2).trans_eq (mul_div_assoc 2 B (U₀ : ℝ))
  have hcR : (F.card : ℝ) ≤ ((⌊2 * B⌋₊ / v : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hm1 : (1 : ℝ) ≤ max 1 (B / (U₀ : ℝ)) := le_max_left _ _
  have hm2 : B / (U₀ : ℝ) ≤ max 1 (B / (U₀ : ℝ)) := le_max_right _ _
  linarith

private theorem card_v_dvd_U_le {U₀ m h₁ h₂ : ℕ} {B : ℝ}
    (hB1 : 1 ≤ B) (hh₁_lo : B / 2 ≤ (h₁ : ℝ)) :
    (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ) ≤
      12 * max 1 ((U₀ : ℝ) / B) * (Nat.gcd h₁ h₂ : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hh₁_pos : 0 < h₁ := by
    have : (0 : ℝ) < (h₁ : ℝ) := by linarith
    exact_mod_cast this
  set g : ℕ := Nat.gcd h₁ h₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left h₂ hh₁_pos
  set h₁' : ℕ := h₁ / g
  set h₂' : ℕ := h₂ / g
  have hh₁'_pos : 0 < h₁' := Nat.div_pos (Nat.le_of_dvd hh₁_pos (Nat.gcd_dvd_left h₁ h₂)) hg_pos
  have hcop : h₁'.Coprime h₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hh₁_eq : h₁' * g = h₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left h₁ h₂)
  have hh₂_eq : h₂' * g = h₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right h₁ h₂)
  let V := (Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)
  change (V.card : ℝ) ≤ _
  rcases V.eq_empty_or_nonempty with hempty | ⟨v₀, hv₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hmod (v : ℕ) (hv : v ∈ V) : v ≡ v₀ [MOD h₁'] := by
    have hd1 : h₁ ∣ m + v * h₂ := (Finset.mem_filter.mp hv).2
    have hd0 : h₁ ∣ m + v₀ * h₂ := (Finset.mem_filter.mp hv₀).2
    have hdZ : (h₁ : ℤ) ∣ ((v₀ : ℤ) - (v : ℤ)) * (h₂ : ℤ) := by
      have h1 : (h₁ : ℤ) ∣ (m : ℤ) + (v : ℤ) * (h₂ : ℤ) := by exact_mod_cast hd1
      have h0 : (h₁ : ℤ) ∣ (m : ℤ) + (v₀ : ℤ) * (h₂ : ℤ) := by exact_mod_cast hd0
      have hsub := dvd_sub h0 h1
      convert hsub using 1; ring
    have hdZ' : (h₁' : ℤ) ∣ ((v₀ : ℤ) - (v : ℤ)) * (h₂' : ℤ) := by
      rw [← hh₁_eq, ← hh₂_eq] at hdZ; push_cast at hdZ
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      obtain ⟨k, hk⟩ := hdZ
      refine ⟨k, mul_left_cancel₀ hgZ (by linarith)⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.isCoprime.dvd_of_dvd_mul_right hdZ'))
  have hinj : Set.InjOn (fun v : ℕ => v / h₁') (V : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    rw [← Nat.div_add_mod' a h₁', ← Nat.div_add_mod' b h₁', hab, hmod a ha, hmod b hb]
  have hsub : V.image (fun v : ℕ => v / h₁') ⊆ Finset.range (4 * U₀ / h₁' + 1) := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2))
  have hcard : V.card ≤ 4 * U₀ / h₁' + 1 := by
    calc
      V.card = (V.image (fun v : ℕ => v / h₁')).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (4 * U₀ / h₁' + 1)).card := Finset.card_le_card hsub
      _ = 4 * U₀ / h₁' + 1 := Finset.card_range _
  have hcardR : (V.card : ℝ) ≤ 4 * (U₀ : ℝ) / (h₁' : ℝ) + 1 := by
    have hc : (V.card : ℝ) ≤ ((4 * U₀ / h₁' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have hdiv : ((4 * U₀ / h₁' : ℕ) : ℝ) ≤ 4 * (U₀ : ℝ) / (h₁' : ℝ) := by
      simpa using (Nat.cast_div_le (m := 4 * U₀) (n := h₁') (α := ℝ))
    linarith
  have hh₁'_ge : B / (2 * (g : ℝ)) ≤ (h₁' : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have heq : (h₁' : ℝ) * (g : ℝ) = (h₁ : ℝ) := by exact_mod_cast hh₁_eq
    linarith
  have hterm1 : 4 * (U₀ : ℝ) / (h₁' : ℝ) ≤ 8 * max 1 ((U₀ : ℝ) / B) * (g : ℝ) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * (U₀ : ℝ)) (by positivity) hh₁'_ge
    have h2 : 4 * (U₀ : ℝ) / (B / (2 * (g : ℝ))) = 8 * ((U₀ : ℝ) / B) * (g : ℝ) := by
      field_simp [hBpos.ne', (show (g : ℝ) ≠ 0 by exact_mod_cast hg_pos.ne')]; ring
    refine (h1.trans_eq h2).trans ?_
    have hm : (U₀ : ℝ) / B ≤ max 1 ((U₀ : ℝ) / B) := le_max_right _ _
    gcongr
  have hterm2 : (1 : ℝ) ≤ 4 * max 1 ((U₀ : ℝ) / B) * (g : ℝ) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hUB : (1 : ℝ) ≤ max 1 ((U₀ : ℝ) / B) := le_max_left _ _
    nlinarith
  linarith

private theorem sum_gcd_Icc_U_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, (Nat.gcd h₁ h₂ : ℝ)) ≤
      (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) := by
  have hle :
      (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, (Nat.gcd h₁ h₂ : ℝ)) ≤
        ∑ g ∈ Finset.Icc 1 M, (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2 := by
    have hpt (h₁ h₂ : ℕ) (hh₁ : h₁ ∈ Finset.Icc 1 M) (_ : h₂ ∈ Finset.Icc 1 M) :
        (Nat.gcd h₁ h₂ : ℝ) ≤ ∑ g ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 := by
      have hg_pos : 0 < Nat.gcd h₁ h₂ := Nat.gcd_pos_of_pos_left h₂ (Finset.mem_Icc.mp hh₁).1
      have hg_le : Nat.gcd h₁ h₂ ≤ M :=
        (Nat.le_of_dvd (Finset.mem_Icc.mp hh₁).1 (Nat.gcd_dvd_left h₁ h₂)).trans (Finset.mem_Icc.mp hh₁).2
      have h1 := Finset.single_le_sum (f := fun g : ℕ => if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩)
      rwa [ite_eq_left ⟨Nat.gcd_dvd_left h₁ h₂, Nat.gcd_dvd_right h₁ h₂⟩] at h1
    refine (Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hpt h₁ h₂ hh₁ hh₂).trans_eq ?_
    have hswap (g : ℕ) :
        (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0) =
          (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2 := by
      have h1 :
          (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0) =
            ∑ h₁ ∈ Finset.Icc 1 M,
              (if g ∣ h₁ then (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        by_cases h : g ∣ h₁
        · simp [h, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm]
        · simp [h]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
    calc
      (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, ∑ g ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0)
          = ∑ h₁ ∈ Finset.Icc 1 M, ∑ g ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g ∈ Finset.Icc 1 M, ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ => hswap g
  refine hle.trans ?_
  have hmult (g : ℕ) (hg : g ∈ Finset.Icc 1 M) :
      (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ≤ (M : ℝ) / (g : ℝ) := by
    have hg_pos : 0 < g := (Finset.mem_Icc.mp hg).1
    have hsub : ((Finset.Icc 1 M).filter (fun h => g ∣ h)).image (fun h => h / g) ⊆ Finset.Icc 1 (M / g) := by
      intro q hq; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
      have hf := Finset.mem_filter.mp hh; have hi := Finset.mem_Icc.mp hf.1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi.1 hf.2) hg_pos, Nat.div_le_div_right hi.2⟩
    have hinj : Set.InjOn (fun h => h / g) (((Finset.Icc 1 M).filter (fun h => g ∣ h)) : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp ha).2, ← Nat.div_mul_cancel (Finset.mem_filter.mp hb).2, hab]
    have hc : ((Finset.Icc 1 M).filter (fun h => g ∣ h)).card ≤ M / g :=
      ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)).trans_eq
        (by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (M / g) 1)
    exact (Nat.cast_le.mpr hc).trans (Nat.cast_div_le (m := M) (n := g))
  have hsum2 :
      (∑ g ∈ Finset.Icc 1 M, (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2) ≤
        (M : ℝ) ^ 2 * ∑ g ∈ Finset.Icc 1 M, ((g : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).1
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmult g hg) 2
    calc
      (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2
          ≤ (g : ℝ) * ((M : ℝ) / (g : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hg_pos.le
      _ = (M : ℝ) ^ 2 * ((g : ℝ))⁻¹ := by field_simp [hg_pos.ne']
  refine hsum2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hharm := harmonic_sum_le M
  rwa [max_eq_right (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)] at hharm

set_option maxHeartbeats 600000 in
/-- Pair-averaged diagonal `L²` bound (no tuple-multiplicity `τ²` factor!). -/
theorem bilDiff_diag_pairs_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β : ℝ} {U₀ scale : ℕ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B)
    (hN1 : 1 ≤ N₀) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) :
    (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) ≤
      864 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * (max 1 (B / (U₀ : ℝ))) ^ 2 *
        (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  set M_B : ℝ := max 1 (B / (U₀ : ℝ))
  have hMB1 : 1 ≤ M_B := le_max_left _ _
  have hMB_nn : 0 ≤ M_B := by linarith
  set S : Finset ℕ := Finset.Icc 1 ⌊2 * N₀⌋₊
  set H : Finset ℕ := (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => B / 2 ≤ (h : ℝ))
  let Act (u v : ℕ) : Finset (ℕ × ℕ) :=
    (H ×ˢ H).filter (fun hh => ∃ n ∈ S, scale * u * hh.1 = n + scale * v * hh.2)
  have hper_pair (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      coeffSq S (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
        9 * M_B * Kχ ^ 2 * Kw ^ 4 * ((Act p.1 p.2).card : ℝ) := by
    have hpr := hPairs p hp
    have hv_ge : U₀ ≤ p.2 := hpr.2.2.1
    have hcop : p.1.Coprime p.2 := hpr.2.2.2.2
    have hper_n (n : ℕ) :
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n‖ ^ 2 ≤
          9 * M_B * Kχ ^ 2 * Kw ^ 4 *
            (((H ×ˢ H).filter (fun hh => scale * p.1 * hh.1 = n + scale * p.2 * hh.2)).card : ℝ) := by
      let Pn := (H ×ˢ H).filter (fun hh => scale * p.1 * hh.1 = n + scale * p.2 * hh.2)
      have hcardR : (Pn.card : ℝ) ≤ 9 * M_B := by
        rcases Pn.eq_empty_or_nonempty with hemp | ⟨h₀, hh₀⟩
        · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
        have hinj : Set.InjOn (fun hh : ℕ × ℕ => hh.1) (Pn : Set (ℕ × ℕ)) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha_eq := (Finset.mem_filter.mp ha).2
          have hb_eq := (Finset.mem_filter.mp hb).2
          have hsvpos : 0 < scale * p.2 := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv_ge))
          have heq2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hsvpos (by rw [hab] at ha_eq; omega)
          exact Prod.ext hab heq2
        have hsub : Pn.image (fun hh : ℕ × ℕ => hh.1) ⊆
            (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀.1 [MOD p.2]) := by
          intro h hh
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hh
          have hq_mem := (Finset.mem_filter.mp hq).1
          have hq_eq := (Finset.mem_filter.mp hq).2
          have h₀_eq := (Finset.mem_filter.mp hh₀).2
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hq_mem).1).1, ?_⟩
          have hdZ : (p.2 : ℤ) ∣ (p.1 : ℤ) * ((h₀.1 : ℤ) - (q.1 : ℤ)) := by
            refine ⟨(h₀.2 : ℤ) - (q.2 : ℤ), ?_⟩
            have haZ : (scale : ℤ) * (p.1 : ℤ) * (q.1 : ℤ) = (n : ℤ) + (scale : ℤ) * (p.2 : ℤ) * (q.2 : ℤ) := by exact_mod_cast hq_eq
            have hbZ : (scale : ℤ) * (p.1 : ℤ) * (h₀.1 : ℤ) = (n : ℤ) + (scale : ℤ) * (p.2 : ℤ) * (h₀.2 : ℤ) := by exact_mod_cast h₀_eq
            have hsc_ne : (scale : ℤ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale).ne'
            exact mul_left_cancel₀ hsc_ne (by linarith)
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.symm.isCoprime.dvd_of_dvd_mul_left hdZ))
        have hnat_le : Pn.card ≤ ((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀.1 [MOD p.2])).card := by
          rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
        exact (by exact_mod_cast hnat_le : (Pn.card : ℝ) ≤ _).trans (card_cong_Icc_U_le_anyB hU₀ hv_ge hB1 h₀.1)
      have hnorm_bd : ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n‖ ≤ Kχ * Kw ^ 2 * (Pn.card : ℝ) := by
        unfold bilDiffCoeff
        rw [norm_mul]
        have hsum_eq :
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if scale * p.1 * h₁ = n + scale * p.2 * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      ((α * (p.1 : ℝ) * (h₁ : ℝ) - β * (p.2 : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
                else 0) =
            ∑ hh ∈ Pn, W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ)) := by
          rw [← Finset.sum_product']
          have hpn_eq :
              (∑ hh ∈ Pn, W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))) =
              ∑ hh ∈ Pn, if scale * p.1 * hh.1 = n + scale * p.2 * hh.2 then
                W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))
              else 0 :=
            Finset.sum_congr rfl fun hh hhh => (ite_eq_left (Finset.mem_filter.mp hhh).2).symm
          rw [hpn_eq]; symm
          refine Finset.sum_subset ?_ ?_
          · intro hh hhh
            have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hhh).1
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1.1).1, (Finset.mem_filter.mp h1.2).1⟩
          · intro hh hhh hnot
            by_cases heq : scale * p.1 * hh.1 = n + scale * p.2 * hh.2
            · rw [ite_eq_left heq]
              have hp12 := Finset.mem_product.mp hhh
              by_cases h1 : B / 2 ≤ (hh.1 : ℝ)
              · by_cases h2 : B / 2 ≤ (hh.2 : ℝ)
                · exfalso; exact hnot (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp12.1, h1⟩,
                      Finset.mem_filter.mpr ⟨hp12.2, h2⟩⟩, heq⟩)
                · rw [hW₂_supp (hh.2 : ℝ) (fun hm => h2 hm.1), mul_zero, zero_mul]
              · rw [hW₁_supp (hh.1 : ℝ) (fun hm => h1 hm.1), zero_mul, zero_mul]
            · rw [ite_eq_right heq]
        rw [hsum_eq]
        have hinner :
            ‖∑ hh ∈ Pn, W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))‖ ≤
              (Pn.card : ℝ) * Kw ^ 2 := by
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ hh ∈ Pn, ‖W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) * _‖
                ≤ ∑ _hh ∈ Pn, Kw ^ 2 := by
              refine Finset.sum_le_sum fun hh _ => ?_
              rw [norm_mul, norm_mul]
              have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))‖ = 1 := by
                have hre : (2 * ↑Real.pi * Complex.I *
                    ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ)).re = 0 := by
                  simp [Complex.mul_re]
                rw [Complex.norm_exp, hre, Real.exp_zero]
              rw [hexp1, mul_one, sq]
              exact mul_le_mul (hW₁_bd _) (hW₂_bd _) (norm_nonneg _) hKw
            _ = (Pn.card : ℝ) * Kw ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        calc
          ‖χ ((n : ℝ) / N₀)‖ * ‖∑ hh ∈ Pn, _‖
              ≤ Kχ * ((Pn.card : ℝ) * Kw ^ 2) := mul_le_mul (hχ_bd _) hinner (norm_nonneg _) hKχ
          _ = Kχ * Kw ^ 2 * (Pn.card : ℝ) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_bd 2
      calc
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n‖ ^ 2
            ≤ (Kχ * Kw ^ 2 * (Pn.card : ℝ)) ^ 2 := hsq
        _ = Kχ ^ 2 * Kw ^ 4 * (Pn.card : ℝ) * (Pn.card : ℝ) := by ring
        _ ≤ Kχ ^ 2 * Kw ^ 4 * (9 * M_B) * (Pn.card : ℝ) := by gcongr
        _ = 9 * M_B * Kχ ^ 2 * Kw ^ 4 * (Pn.card : ℝ) := by ring
    unfold coeffSq
    refine (Finset.sum_le_sum fun n _ => hper_n n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_card :
        (∑ n ∈ S, ((H ×ˢ H).filter (fun hh => scale * p.1 * hh.1 = n + scale * p.2 * hh.2)).card) = (Act p.1 p.2).card := by
      have h1 :
          (∑ n ∈ S, ((H ×ˢ H).filter (fun hh => scale * p.1 * hh.1 = n + scale * p.2 * hh.2)).card) =
            ∑ hh ∈ H ×ˢ H, ∑ n ∈ S, if scale * p.1 * hh.1 = n + scale * p.2 * hh.2 then 1 else 0 := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [h1]; unfold Act; rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun hh _ => ?_
      by_cases hex : ∃ n ∈ S, scale * p.1 * hh.1 = n + scale * p.2 * hh.2
      · obtain ⟨n₀, hn₀, heq⟩ := hex
        rw [ite_eq_left ⟨n₀, hn₀, heq⟩, Finset.sum_eq_single n₀]
        · rw [ite_eq_left heq]
        · intro n _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hn₀ hnot
      · rw [ite_eq_right hex]
        exact Finset.sum_eq_zero fun n hn => ite_eq_right (fun heq => hex ⟨n, hn, heq⟩)
    exact_mod_cast hsum_card.le
  refine (Finset.sum_le_sum hper_pair).trans ?_
  rw [← Finset.mul_sum]
  have hlog_nn : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  set UV : Finset (ℕ × ℕ) := Finset.Icc U₀ (4 * U₀) ×ˢ Finset.Icc U₀ (4 * U₀)
  have hPsub : Pairs ⊆ UV := fun p hp => by
    have h := hPairs p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩
  have hmin_bound :
      (∑ p ∈ Pairs, ((Act p.1 p.2).card : ℝ)) ≤
        96 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by
    rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
    constructor
    · have hPcard : (Pairs.card : ℝ) ≤ 16 * (U₀ : ℝ) ^ 2 := by
        have hc : Pairs.card ≤ (3 * U₀ + 1) * (3 * U₀ + 1) := by
          refine (Finset.card_le_card hPsub).trans ?_
          rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
        have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
        have hcR : (Pairs.card : ℝ) ≤ (3 * (U₀ : ℝ) + 1) * (3 * (U₀ : ℝ) + 1) := by exact_mod_cast hc
        nlinarith
      have hAcard (u v : ℕ) : ((Act u v).card : ℝ) ≤ 4 * B ^ 2 := by
        have h1 : (Act u v).card ≤ (Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ Finset.Icc 1 ⌊2 * B⌋₊).card :=
          Finset.card_le_card (fun hh hhh => by
            have h := Finset.mem_product.mp (Finset.mem_filter.mp hhh).1
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2).1⟩)
        rw [Finset.card_product, Nat.card_Icc, show ⌊2 * B⌋₊ + 1 - 1 = ⌊2 * B⌋₊ by omega] at h1
        have hcast : ((Act u v).card : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
        exact hcast.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 2).trans_eq (by ring))
      calc
        ∑ p ∈ Pairs, ((Act p.1 p.2).card : ℝ)
            ≤ ∑ _p ∈ Pairs, (4 * B ^ 2) := Finset.sum_le_sum fun p _ => hAcard _ _
        _ = (Pairs.card : ℝ) * (4 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (U₀ : ℝ) ^ 2) * (4 * B ^ 2) := mul_le_mul_of_nonneg_right hPcard (by positivity)
        _ = 64 * 1 * 1 * (U₀ : ℝ) ^ 2 * B ^ 2 * 1 := by ring
        _ ≤ 96 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) ^ 2 * B ^ 2 * 1 := by
          have h1 : (1 : ℝ) ≤ 1 + Real.log (2 * B) := by linarith
          gcongr; norm_num
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
      set M_sc : ℕ := ⌊2 * N₀ / (scale : ℝ)⌋₊
      have hcount_nat :
          (∑ p ∈ UV, (Act p.1 p.2).card) ≤
            ∑ m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
              ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card := by
        have hleft :
            (∑ p ∈ UV, (Act p.1 p.2).card) =
              ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ p ∈ UV, if ∃ n ∈ S, scale * p.1 * h₁ = n + scale * p.2 * h₂ then 1 else 0 := by
          simp_rw [Act, Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_product]
        rw [hleft]
        have hswap :
            (∑ m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H, ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card) =
            ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ m ∈ Finset.Icc 1 M_sc, ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ _ => ?_
        have hh₁_pos : 0 < h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1).1
        let LHS := UV.filter (fun p => ∃ n ∈ S, scale * p.1 * h₁ = n + scale * p.2 * h₂)
        let RHS := (Finset.Icc 1 M_sc ×ˢ Finset.Icc U₀ (4 * U₀)).filter (fun mv => h₁ ∣ mv.1 + mv.2 * h₂)
        have hlhs_eq : (∑ p ∈ UV, if ∃ n ∈ S, scale * p.1 * h₁ = n + scale * p.2 * h₂ then 1 else 0) = LHS.card :=
          (Finset.card_filter _ _).symm
        have hrhs_eq :
            (∑ m ∈ Finset.Icc 1 M_sc, ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card) = RHS.card := by
          unfold RHS; rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        rw [hlhs_eq, hrhs_eq]
        refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 * h₁ - p.2 * h₂, p.2)) ?_ ?_
        · intro p hp
          obtain ⟨hpUV, n, hnS, heq⟩ := Finset.mem_filter.mp hp
          have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hnS).1
          have hn_le : n ≤ ⌊2 * N₀⌋₊ := (Finset.mem_Icc.mp hnS).2
          have hsc_pos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
          have hlt_prod : p.2 * h₂ < p.1 * h₁ :=
            Nat.lt_of_mul_lt_mul_left (a := scale) (by
              have : scale * (p.1 * h₁) = n + scale * (p.2 * h₂) := by
                rw [← mul_assoc, ← mul_assoc]; exact heq
              omega)
          have hm_mul : scale * (p.1 * h₁ - p.2 * h₂) = n := by
            have : scale * (p.1 * h₁) = n + scale * (p.2 * h₂) := by
              rw [← mul_assoc, ← mul_assoc]; exact heq
            rw [Nat.mul_sub_left_distrib]; omega
          have hm1 : 1 ≤ p.1 * h₁ - p.2 * h₂ := by omega
          have hm2 : p.1 * h₁ - p.2 * h₂ ≤ M_sc := by
            refine Nat.le_floor ?_
            rw [le_div_iff₀ hscpos]
            have hnR : (n : ℝ) ≤ 2 * N₀ := (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (by linarith))
            have heqR : ((p.1 * h₁ - p.2 * h₂ : ℕ) : ℝ) * (scale : ℝ) = (n : ℝ) := by
              have : (p.1 * h₁ - p.2 * h₂) * scale = n := by rw [mul_comm]; exact hm_mul
              exact_mod_cast this
            linarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩, (Finset.mem_product.mp hpUV).2⟩, ?_⟩
          dsimp only; refine ⟨p.1, ?_⟩; rw [mul_comm h₁ p.1]; omega
        · intro a ha b hb hab
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only at h1 h2
          obtain ⟨_, na, hna, haeq⟩ := Finset.mem_filter.mp ha
          obtain ⟨_, nb, hnb, hbeq⟩ := Finset.mem_filter.mp hb
          have h1lt : a.2 * h₂ < a.1 * h₁ :=
            Nat.lt_of_mul_lt_mul_left (a := scale) (by
              have hna1 := (Finset.mem_Icc.mp hna).1
              have : scale * (a.1 * h₁) = na + scale * (a.2 * h₂) := by
                rw [← mul_assoc, ← mul_assoc]; exact haeq
              omega)
          have h2lt : b.2 * h₂ < b.1 * h₁ :=
            Nat.lt_of_mul_lt_mul_left (a := scale) (by
              have hnb1 := (Finset.mem_Icc.mp hnb).1
              have : scale * (b.1 * h₁) = nb + scale * (b.2 * h₂) := by
                rw [← mul_assoc, ← mul_assoc]; exact hbeq
              omega)
          have ha1 : a.1 * h₁ = (a.1 * h₁ - a.2 * h₂) + a.2 * h₂ := (Nat.sub_add_cancel h1lt.le).symm
          have hb1 : b.1 * h₁ = (b.1 * h₁ - b.2 * h₂) + b.2 * h₂ := (Nat.sub_add_cancel h2lt.le).symm
          have hmul : a.1 * h₁ = b.1 * h₁ := by rw [ha1, h1, h2, ← hb1]
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hh₁_pos hmul) h2
      have hcast :
          (∑ p ∈ UV, ((Act p.1 p.2).card : ℝ)) ≤
            ∑ m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
              (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ) := by
        exact_mod_cast hcount_nat
      refine hcast.trans ?_
      have hinner (m : ℕ) :
          (∑ h₁ ∈ H, ∑ h₂ ∈ H, (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ)) ≤
            48 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) * B := by
        have hstep1 :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ)) ≤
              ∑ h₁ ∈ H, ∑ h₂ ∈ H, 12 * max 1 ((U₀ : ℝ) / B) * (Nat.gcd h₁ h₂ : ℝ) :=
          Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ _ =>
            card_v_dvd_U_le hB1 (Finset.mem_filter.mp hh₁).2
        refine hstep1.trans ?_
        have hpull :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, 12 * max 1 ((U₀ : ℝ) / B) * (Nat.gcd h₁ h₂ : ℝ)) =
              12 * max 1 ((U₀ : ℝ) / B) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        rw [hpull]
        have hHsub : H ⊆ Finset.Icc 1 ⌊2 * B⌋₊ := Finset.filter_subset _ _
        have hgcd_sub :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)) ≤
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (Nat.gcd h₁ h₂ : ℝ) :=
          (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hHsub
            (fun _ _ _ => Nat.cast_nonneg _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hHsub
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
        have h2B1 : 1 ≤ ⌊2 * B⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hgcd_bd := sum_gcd_Icc_U_le ⌊2 * B⌋₊ h2B1
        have hfl_le : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
        have hgcd_2B :
            (⌊2 * B⌋₊ : ℝ) ^ 2 * (1 + Real.log (⌊2 * B⌋₊ : ℝ)) ≤ (2 * B) ^ 2 * (1 + Real.log (2 * B)) := by
          have hfl_pos : (0 : ℝ) < (⌊2 * B⌋₊ : ℝ) := by exact_mod_cast h2B1
          have hlog_le : Real.log (⌊2 * B⌋₊ : ℝ) ≤ Real.log (2 * B) := Real.log_le_log hfl_pos hfl_le
          have h1 : 0 ≤ 1 + Real.log (⌊2 * B⌋₊ : ℝ) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) by exact_mod_cast h2B1); linarith
          gcongr
        have hmax_mul : max 1 ((U₀ : ℝ) / B) * B = M_B * (U₀ : ℝ) := by
          unfold M_B
          rw [max_mul_of_nonneg _ _ hBpos.le, one_mul, div_mul_cancel₀ _ hBpos.ne',
            max_mul_of_nonneg _ _ hUpos.le, one_mul, div_mul_cancel₀ _ hUpos.ne', max_comm]
        calc
          12 * max 1 ((U₀ : ℝ) / B) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)
              ≤ 12 * max 1 ((U₀ : ℝ) / B) * ((2 * B) ^ 2 * (1 + Real.log (2 * B))) :=
            mul_le_mul_of_nonneg_left (hgcd_sub.trans (hgcd_bd.trans hgcd_2B)) (by positivity)
          _ = 48 * (1 + Real.log (2 * B)) * (max 1 ((U₀ : ℝ) / B) * B) * B := by ring
          _ = 48 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) * B := by rw [hmax_mul]; ring
      refine (Finset.sum_le_sum fun m _ => hinner m).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hScard : ((Finset.Icc 1 M_sc).card : ℝ) ≤ 2 * N₀ / (scale : ℝ) := by
        rw [Nat.card_Icc, show M_sc + 1 - 1 = M_sc by omega]
        exact Nat.floor_le (by positivity)
      calc
        ((Finset.Icc 1 M_sc).card : ℝ) * (48 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) * B)
            ≤ (2 * N₀ / (scale : ℝ)) * (48 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) * B) :=
          mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = 96 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) ^ 2 * B ^ 2 * (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by
          field_simp [hBpos.ne', hUpos.ne', hscpos.ne']; ring
  calc
    9 * M_B * Kχ ^ 2 * Kw ^ 4 * ∑ p ∈ Pairs, ((Act p.1 p.2).card : ℝ)
        ≤ 9 * M_B * Kχ ^ 2 * Kw ^ 4 *
            (96 * (1 + Real.log (2 * B)) * M_B * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) :=
      mul_le_mul_of_nonneg_left hmin_bound (by positivity)
    _ = 864 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * M_B ^ 2 *
          (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by ring

/-! ### 3. Single-pair `costAt` bound at `q = c * u * v` (arbitrary `scale ≥ 1`) -/

private theorem grid_sum_le_rk_sum_U {U₀ scale c u v : ℕ} {B N₀ x : ℝ} {ε sgn : ℤ}
    [NeZero (c * u * v)] (w : (ZMod (c * u * v))ˣ)
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hN1 : 1 ≤ N₀) (hε : |ε| = 1) (_hsgn : |sgn| = 1)
    (hx : |x| ≤ heightK / ((c * u * v : ℕ) : ℝ)) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let q : ℕ := c * u * v
    let z : ℝ := x - (sgn : ℝ) * (unitRep w : ℝ) / (q : ℝ)
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    (∑ m₁ ∈ mBox (scale * u) ((ε : ℝ) * z), ∑ m₂ ∈ mBox (scale * v) ((ε : ℝ) * z),
      if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
        gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
      else 0) ≤
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
      else 0 := by
  intro Q_pair q z R_max K_box
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hsc_pos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hsc_pos
  have hu_pos : 0 < u := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hu1)
  have hv_pos : 0 < v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq_le : (q : ℝ) ≤ 16 * (c : ℝ) * Q_pair := by
    have huR : (u : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hu2
    have hvR : (v : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hv2
    unfold q Q_pair; push_cast
    calc
      (c : ℝ) * (u : ℝ) * (v : ℝ) ≤ (c : ℝ) * (4 * (U₀ : ℝ)) * (4 * (U₀ : ℝ)) := by gcongr
      _ = 16 * (c : ℝ) * (U₀ : ℝ) ^ 2 := by ring
  have hεR : |(ε : ℝ)| = 1 := by exact_mod_cast hε
  let φ : ℤ × ℤ → ℤ × ℤ := fun p =>
    (((c * v : ℕ) : ℤ) * p.1 + (ε * sgn) * (scale : ℤ) * unitRep w, (u : ℤ) * p.2 - (v : ℤ) * p.1)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only [φ] at h1 h2
    have hcv_ne : (((c * v : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hc) hv_pos).ne'
    have hu_ne : (u : ℤ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hp1 : a.1 = b.1 := mul_left_cancel₀ hcv_ne (by linarith)
    have hp2 : a.2 = b.2 := mul_left_cancel₀ hu_ne (by rw [hp1] at h2; linarith)
    exact Prod.ext hp1 hp2
  set Dom : Finset (ℤ × ℤ) :=
    (mBox (scale * u) ((ε : ℝ) * z) ×ˢ mBox (scale * v) ((ε : ℝ) * z)).filter
      (fun p => |(v : ℤ) * p.1 - (u : ℤ) * p.2| ≤ 4 * (U₀ : ℤ))
  set Cod : Finset (ℤ × ℤ) :=
    (Finset.Icc (-R_max) R_max ×ˢ K_box).filter (fun rk =>
      rk.1 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
      rk.1 + (c : ℤ) * rk.2 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)])
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_filter]
  have hmaps : ∀ p ∈ Dom, φ p ∈ Cod := by
    intro p hp
    obtain ⟨hpB, hgap⟩ := Finset.mem_filter.mp hp
    have hdiff : |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)| ≤ 3 :=
      abs_mBox_div_sub_le (Nat.mul_pos hsc_pos hu_pos) (Finset.mem_product.mp hpB).1
    have hratio : ((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) =
        ((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z) + (ε : ℝ) * x := by
      dsimp only [φ, z, q]; push_cast
      have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      field_simp [hcpos.ne', hscpos.ne', huR, hvR]; ring
    have hr_abs : |((φ p).1 : ℝ)| ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
      have h1 : |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ))| ≤ 4 * heightK := by
        rw [hratio]
        have hεx : |(ε : ℝ) * x| ≤ heightK := by
          rw [abs_mul, hεR, one_mul]
          exact hx.trans (div_le_self (by positivity) (by exact_mod_cast NeZero.pos q))
        exact (abs_add_le _ _).trans (by linarith)
      rw [abs_div, abs_of_pos (mul_pos hscpos hqpos), div_le_iff₀ (mul_pos hscpos hqpos)] at h1
      calc
        |((φ p).1 : ℝ)| ≤ 4 * heightK * ((scale : ℝ) * (q : ℝ)) := h1
        _ ≤ 4 * heightK * ((scale : ℝ) * (16 * (c : ℝ) * Q_pair)) := by gcongr
        _ = 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by ring
    have hr_mem : (φ p).1 ∈ Finset.Icc (-R_max) R_max := by
      have hcast : ((|(φ p).1| : ℤ) : ℝ) ≤ (R_max : ℝ) := by
        rw [Int.cast_abs]; exact hr_abs.trans (Int.le_ceil _)
      exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hcast))
    have hk_mem : (φ p).2 ∈ K_box := by
      dsimp only [φ, K_box]; refine Finset.mem_Icc.mpr (abs_le.mp ?_)
      simpa only [abs_sub_comm] using hgap
    have hmod1 : (φ p).1 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] := by
      dsimp only [φ]; rw [Int.modEq_iff_dvd]; exact ⟨-p.1, by ring⟩
    have hmod2 : (φ p).1 + (c : ℤ) * (φ p).2 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] := by
      dsimp only [φ]; rw [Int.modEq_iff_dvd]; exact ⟨-p.2, by push_cast; ring⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr_mem, hk_mem⟩, hmod1, hmod2⟩
  have hterm (p : ℤ × ℤ) (_ : p ∈ Dom) :
      gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
          (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2 ≤
        gapWeightU B U₀ (φ p).2 ^ 2 * radWeightQ N₀ scale c Q_pair (φ p).1 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold radWeightQ
    split_ifs with hsm
    · exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left _ _)) 2).trans_eq (one_pow 2)
    · push Not at hsm
      have hratio : ((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z) =
          ((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x := by
        dsimp only [φ, z, q]; push_cast
        have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
        have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
        field_simp [hcpos.ne', hscpos.ne', huR, hvR]; ring
      rw [hratio]
      have hlower : |((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair) ≤
          |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x| := by
        have htri : |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ))| - |(ε : ℝ) * x| ≤
            |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x| :=
          abs_sub_abs_le_abs_sub _ _
        have h1 : |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) ≤
            |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ))| - |(ε : ℝ) * x| := by
          rw [abs_div, abs_of_pos (mul_pos hscpos hqpos), abs_mul, hεR, one_mul]
          have hkx : heightK / (q : ℝ) ≤ |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) := by
            rw [div_le_div_iff₀ hqpos (by positivity)]; nlinarith
          have hhalf : |((φ p).1 : ℝ)| / ((scale : ℝ) * (q : ℝ)) - |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) =
              |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) := by field_simp [hscpos.ne', hqpos.ne']; ring
          linarith
        have h2 : |((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair) ≤
            |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
        linarith
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl ?_)
      calc
        N₀ * |((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair)
            = N₀ * (|((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair)) := by ring
        _ ≤ N₀ * |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x| := mul_le_mul_of_nonneg_left hlower hNpos.le
  calc
    ∑ p ∈ Dom, gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
        (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
        ≤ ∑ p ∈ Dom, gapWeightU B U₀ (φ p).2 ^ 2 * radWeightQ N₀ scale c Q_pair (φ p).1 :=
      Finset.sum_le_sum hterm
    _ = ∑ rk ∈ Dom.image φ, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1 :=
      (Finset.sum_image (f := fun rk : ℤ × ℤ =>
        gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1) (fun _ _ _ _ h => hφ_inj h)).symm
    _ ≤ ∑ rk ∈ Cod, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le)

private theorem packet_point_add_int_U (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    {z y : ℝ} (k : ℤ) (hy : 0 < y) :
    R15Gram.packet ε F S c (R15Gram.point (z + (k : ℝ)) y) =
      R15Gram.packet ε F S c (R15Gram.point z y) := by
  rw [R15Gram.packet_point _ _ _ _ _ hy, R15Gram.packet_point _ _ _ _ _ hy]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; unfold cuspPhase
  have hexp :
      2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * ↑(z + (k : ℝ)) =
        2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * (z : ℂ) +
          ((ε * (n : ℤ) * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem bilDiff_costAt_U_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d : ℝ}
    {U₀ scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let Z : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B N₀ α β scale U₀ * (B * N₀ / ((scale : ℝ) * (U₀ : ℝ)))
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let s : ℍ → ℂ := R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v)
    R15.costAt s s (lowHeight d N₀) (2 * highHeight d N₀) (c * u * v) ≤
      36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ *
        ∑ w : (ZMod (c * u * v))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c u v ε w r r' k l then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0 := by
  intro Q_pair Z R_max K_box s
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  set q := c * u * v
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ge : (c : ℝ) * Q_pair ≤ (q : ℝ) := by
    unfold q Q_pair; push_cast
    have huR : (U₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hvR : (U₀ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
    calc
      (c : ℝ) * (U₀ : ℝ) ^ 2 = (c : ℝ) * (U₀ : ℝ) * (U₀ : ℝ) := by ring
      _ ≤ (c : ℝ) * (u : ℝ) * (v : ℝ) := by gcongr
  obtain ⟨ha, hab, hlog_le⟩ := R15.broad_heights hd hNpos
  have hba : b ≤ heightK ^ 2 * a := two_highHeight_le_heightK_sq hd hNpos
  have hZ_nn : 0 ≤ Z := by
    have := bilPacketConst_pos
    have := one_le_phaseFactorU (B := B) (N₀ := N₀) (α := α) (β := β) (scale := scale) (U₀ := U₀) (by linarith) hNpos.le
    unfold Z; positivity
  have hs_cont : Continuous s := R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _
  have hs_eq_band : s = R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand N₀)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) := by
    funext z; unfold s R15Gram.packet; symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm; obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
    · intro m _ hnot
      have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
        intro hmem; apply hnot
        refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
        · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
        · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
      unfold bilDiffCoeff; rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
  have hs_supp : R15Gram.Supported s a b :=
    hs_eq_band ▸ R15Gram.packet_supported ε
      (R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm) _
  let F1 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
      else 0
  let F2 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box,
      if r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ l ^ 2 * radWeightQ N₀ scale c Q_pair r'
      else 0
  have hF1_nn (w : (ZMod q)ˣ) : 0 ≤ F1 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF2_nn (w : (ZMod q)ˣ) : 0 ≤ F2 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF_prod (w : (ZMod q)ˣ) :
      F1 w * F2 w =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            if bilValid scale c u v ε w r r' k l then
              gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
            else 0 := by
    unfold F1 F2
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    unfold bilValid
    by_cases h1 : r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]
    · by_cases h2 : r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
          r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)]
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  have hx_int (w : (ZMod q)ˣ) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      (∫ x, R15Gram.mixedKernel s s q w y x) ≤
        y * heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w) := by
    have hypos : 0 < y := ha.trans_le hy.1
    set Lx : ℝ := heightK / (q : ℝ)
    let Mval : ℝ := y * heightK * Z ^ 2 * (F1 w * F2 w)
    have hMval_nn : 0 ≤ Mval := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    let maj (x : ℝ) : ℝ := (Set.Icc (-Lx) Lx).indicator (fun _ => Mval) x
    have hint_k := R15Gram.mixed_integrable ha hs_cont hs_cont hs_supp hs_supp w hypos
    have hint_maj : Integrable maj :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, maj x := by
      refine integral_mono hint_k hint_maj fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
      · set Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
        have hΔpos : 0 < Δ := by unfold Δ; positivity
        have hyΔ : y / Δ ∈ Set.Icc a b := by
          by_contra hne
          have h0 := hs_supp (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))
            (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
          change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ at hpos
          simp [h0] at hpos
        have hret := R15.return_of_band ha hqpos hK1 hba hy hyΔ
        have hx1 : |x| ≤ Lx := by
          have h1 := hret.hx; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hx2 : |x / Δ| ≤ Lx := by
          have h1 := hret.ht; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hΔ_inv : Δ⁻¹ ≤ heightK ^ 2 := by
          have h1 : y / Δ ≤ heightK ^ 2 * y :=
            hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg heightK)))
          rw [div_eq_mul_inv] at h1
          exact le_of_mul_le_mul_left (show y * Δ⁻¹ ≤ y * heightK ^ 2 by linarith) hypos
        have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * heightK := by
          rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hypos.le
          rw [← Real.sqrt_inv]
          exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
        obtain ⟨k₁, hk₁⟩ := shift_sub_unitRep_div w
        obtain ⟨k₂, hk₂⟩ := shift_sub_unitRep_div w⁻¹
        have hs1_eq : s (R15Gram.point (x - R15Gram.shift q w) y) =
            s (R15Gram.point (x - (unitRep w : ℝ) / (q : ℝ)) y) := by
          have harg : x - R15Gram.shift q w = (x - (unitRep w : ℝ) / (q : ℝ)) + ((-k₁ : ℤ) : ℝ) := by
            push_cast; linarith
          rw [harg]; exact packet_point_add_int_U _ _ _ _ (-k₁) hypos
        have hs2_eq : s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ)) =
            s (R15Gram.point (-(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) (y / Δ)) := by
          have harg : R15Gram.shift q w⁻¹ - x / Δ =
              (-(x / Δ) - ((-1 : ℤ) : ℝ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) + (k₂ : ℝ) := by
            push_cast; rw [neg_mul, one_mul, neg_div, sub_neg_eq_add]; linarith
          rw [harg]; exact packet_point_add_int_U _ _ _ _ k₂ (div_pos hypos hΔpos)
        have hb1 : ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ ≤ Real.sqrt y * Z * F1 w := by
          rw [hs1_eq]
          have hpk := bilDiff_packet_bound_U (α := α) (β := β) (scale := scale)
            (z := x - (1 : ℤ) * (unitRep w : ℝ) / (q : ℝ))
            (ε := ε) hU₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2 hKχ hKw hU hd hypos
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum_U (B := B) (N₀ := N₀) (x := x) (ε := ε) (sgn := 1) w
            hU₀ hscale hc hu1 hu2 hv1 hv2 hN1 hε (by decide) hx1
          simp only [Int.cast_one, one_mul, mul_one] at hpk hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg y) hZ_nn))
        have hb2 : ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤
            Real.sqrt (y / Δ) * Z * F2 w := by
          rw [hs2_eq]
          have hpk := bilDiff_packet_bound_U (α := α) (β := β) (scale := scale)
            (z := -(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ))
            (ε := ε) hU₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2 hKχ hKw hU hd (div_pos hypos hΔpos)
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum_U (B := B) (N₀ := N₀) (x := -(x / Δ)) (ε := ε) (sgn := -1) w⁻¹
            hU₀ hscale hc hu1 hu2 hv1 hv2 hN1 hε (by decide) (by simpa only [abs_neg, Lx, q] using hx2)
          have heq_f2 :
              (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
                if r ≡ ε * -1 * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
                   r + (c : ℤ) * k ≡ ε * -1 * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
                  gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
                else 0) = F2 w := by
            unfold F2; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
            have hneg : ε * -1 * (scale : ℤ) * unitRep w⁻¹ = -ε * (scale : ℤ) * unitRep w⁻¹ := by ring
            rw [hneg]
          dsimp only at hgrid; rw [heq_f2] at hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg _) hZ_nn))
        unfold maj; rw [Set.indicator_of_mem (abs_le.mp hx1)]
        change ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ *
            ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤ Mval
        calc
          _ ≤ (Real.sqrt y * Z * F1 w) * (Real.sqrt (y / Δ) * Z * F2 w) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) ((norm_nonneg _).trans hb1)
          _ = (Real.sqrt y * Real.sqrt (y / Δ)) * (Z ^ 2 * (F1 w * F2 w)) := by ring
          _ ≤ (y * heightK) * (Z ^ 2 * (F1 w * F2 w)) :=
            mul_le_mul_of_nonneg_right hsqrt_prod (mul_nonneg (sq_nonneg Z) (mul_nonneg (hF1_nn w) (hF2_nn w)))
          _ = Mval := by unfold Mval; ring
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hMval_nn) x)
    refine hmono.trans ?_
    have hLx_nn : 0 ≤ Lx := by unfold Lx; positivity
    unfold maj
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    unfold Mval Lx; ring_nf; exact le_rfl
  have hy_int (w : (ZMod q)ˣ) :
      (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by
    have hf := R15Gram.mixed_orbital_integrable ha hs_cont hs_cont hs_supp hs_supp w
    set Cw : ℝ := heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w)
    have hCw_nn : 0 ≤ Cw := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne'
    have hint_inv : IntegrableOn (fun y : ℝ => Cw * y⁻¹) (Set.Icc a b) :=
      (continuousOn_const.mul hcont_inv).integrableOn_Icc
    have hmono_y :
        (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          ∫ y in Set.Icc a b, Cw * y⁻¹ := by
      refine integral_mono_ae hf hint_inv ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hypos : 0 < y := ha.trans_le hy.1
      refine (mul_le_mul_of_nonneg_left (hx_int w y hy) (by positivity)).trans_eq ?_
      unfold Cw; field_simp [hypos.ne', hqpos.ne']
    have hlog_eq : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
      have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
      rw [h1]
      have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := by
        intro y hy
        rw [Set.uIcc_of_le hab] at hy
        exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
      have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
        have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc a b) :=
          continuousOn_id.inv₀ fun y hy => by
            rw [Set.uIcc_of_le hab] at hy
            exact (ha.trans_le hy.1).ne'
        exact hcont.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        Real.log_div (ha.trans_le hab).ne' ha.ne']
    refine hmono_y.trans ?_
    rw [integral_const_mul, hlog_eq]
    have hq_inv : (q : ℝ)⁻¹ ≤ ((c : ℝ) * Q_pair)⁻¹ := inv_anti₀ (by positivity) hq_ge
    have hK_le : heightK ^ 2 ≤ heightK ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hK1
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    have hF_nn : 0 ≤ F1 w * F2 w := mul_nonneg (hF1_nn w) (hF2_nn w)
    calc
      Cw * Real.log (b / a)
          = Real.log (b / a) * (2 * heightK ^ 2) * Z ^ 2 * (q : ℝ)⁻¹ * (F1 w * F2 w) := by
            unfold Cw; rw [div_eq_mul_inv]; ring
      _ ≤ 18 * (2 * heightK ^ 3) * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by gcongr
      _ = 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by ring
  unfold R15.costAt
  refine (Finset.sum_le_sum fun w _ => hy_int w).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => hF_prod w

/-! ### 4. Per-`c` pair-averaged combinatorial bounds (Cases A, B, C1, C2, arbitrary `scale ≥ 1`) -/

theorem card_units_bilValidU_le {scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hc : 1 ≤ c) (hcop : u.Coprime v) (hscale : 1 ≤ scale) (hε : |ε| = 1) (r r' k l : ℤ) :
    ((Finset.univ : Finset (ZMod (c * u * v))ˣ).filter
      (fun w => bilValid scale c u v ε w r r' k l)).card ≤ scale := by
  have hsub :
      (Finset.univ : Finset (ZMod (c * u * v))ˣ).filter (fun w => bilValid scale c u v ε w r r' k l) ⊆
      (Finset.univ : Finset (ZMod (c * u * v))ˣ).filter (fun w =>
        r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]) :=
    fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2.1⟩
  exact (Finset.card_le_card hsub).trans (card_units_congruence_le hc hcop hscale hε)

theorem natAbs_MvU_le {scale : ℕ} {R_max r r' : ℤ} (hR : 0 ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max) :
    (r * r' + (scale : ℤ) ^ 2).natAbs ≤ R_max.toNat ^ 2 + scale ^ 2 := by
  have hr1 := Finset.mem_Icc.mp hr; have hr2 := Finset.mem_Icc.mp hr'
  have habs1 : r.natAbs ≤ R_max.toNat := by omega
  have habs2 : r'.natAbs ≤ R_max.toNat := by omega
  have hprod : (r * r').natAbs ≤ R_max.toNat ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul habs1 habs2
  have htri : (r * r' + (scale : ℤ) ^ 2).natAbs ≤ (r * r').natAbs + ((scale : ℤ) ^ 2).natAbs :=
    Int.natAbs_add_le _ _
  have hsc : ((scale : ℤ) ^ 2).natAbs = scale ^ 2 := by rw [Int.natAbs_pow, Int.natAbs_natCast]
  omega

theorem natAbs_MuU_le {U₀ scale c : ℕ} {R_max r r' k l : ℤ}
    (hR : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
    (hk : k ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ)))
    (hl : l ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))) :
    ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2).natAbs ≤ 4 * R_max.toNat ^ 2 + scale ^ 2 := by
  have hr1 := Finset.mem_Icc.mp hr; have hr2 := Finset.mem_Icc.mp hr'
  have hk1 := Finset.mem_Icc.mp hk; have hl1 := Finset.mem_Icc.mp hl
  have hR_nn : 0 ≤ R_max := le_trans (by positivity) hR
  have hck : |(c : ℤ) * k| ≤ R_max := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    have hka : |k| ≤ 4 * (U₀ : ℤ) := abs_le.mpr hk1
    calc (c : ℤ) * |k| ≤ (c : ℤ) * (4 * (U₀ : ℤ)) := mul_le_mul_of_nonneg_left hka (Int.natCast_nonneg c)
      _ = 4 * (c : ℤ) * (U₀ : ℤ) := by ring
      _ ≤ R_max := hR
  have hcl : |(c : ℤ) * l| ≤ R_max := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    have hla : |l| ≤ 4 * (U₀ : ℤ) := abs_le.mpr hl1
    calc (c : ℤ) * |l| ≤ (c : ℤ) * (4 * (U₀ : ℤ)) := mul_le_mul_of_nonneg_left hla (Int.natCast_nonneg c)
      _ = 4 * (c : ℤ) * (U₀ : ℤ) := by ring
      _ ≤ R_max := hR
  have hR_eq : (R_max.toNat : ℤ) = R_max := Int.toNat_of_nonneg hR_nn
  have hs1 : (r + (c : ℤ) * k).natAbs ≤ 2 * R_max.toNat := by
    have h1 : |r + (c : ℤ) * k| ≤ 2 * R_max := by
      have := abs_add_le r ((c : ℤ) * k); have := abs_le.mpr hr1; linarith
    have h2 : ((r + (c : ℤ) * k).natAbs : ℤ) ≤ 2 * R_max := by
      simpa [Int.natCast_natAbs] using h1
    omega
  have hs2 : (r' + (c : ℤ) * l).natAbs ≤ 2 * R_max.toNat := by
    have h1 : |r' + (c : ℤ) * l| ≤ 2 * R_max := by
      have := abs_add_le r' ((c : ℤ) * l); have := abs_le.mpr hr2; linarith
    have h2 : ((r' + (c : ℤ) * l).natAbs : ℤ) ≤ 2 * R_max := by
      simpa [Int.natCast_natAbs] using h1
    omega
  have hprod : ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)).natAbs ≤ 4 * R_max.toNat ^ 2 := by
    rw [Int.natAbs_mul]
    calc _ ≤ (2 * R_max.toNat) * (2 * R_max.toNat) := Nat.mul_le_mul hs1 hs2
      _ = 4 * R_max.toNat ^ 2 := by ring
  have htri := Int.natAbs_add_le ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)) ((scale : ℤ) ^ 2)
  have hsc : ((scale : ℤ) ^ 2).natAbs = scale ^ 2 := by rw [Int.natAbs_pow, Int.natAbs_natCast]
  omega

theorem bilDiff_pairs_caseA_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B) (hN1 : 1 ≤ N₀)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (U₀ : ℝ) ^ 2⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_pair / N₀
    (∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    (scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 *
      ((if c ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0) +
        (if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) +
        36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) +
        288 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) +
        512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ))) := by
  intro Q_pair R_max K_box R_star
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hQpos : 0 < Q_pair := by
    have : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
    unfold Q_pair; positivity
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hR_ge : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (U₀ : ℤ) : ℝ) ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
      unfold Q_pair; push_cast
      have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
      have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
      have hU12 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have h4_64 : (4 : ℝ) ≤ 64 * heightK * (scale : ℝ) := by nlinarith
      calc
        4 * (c : ℝ) * (U₀ : ℝ) ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (U₀ : ℝ) := by gcongr
        _ ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by gcongr
    exact_mod_cast h1.trans (Int.le_ceil _)
  let cntA (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
          (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
      else 0
  have hswap :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
      ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntA r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
    have hinner (p : ℕ × ℕ) :
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
            else 0) * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by
      split_ifs with hq
      · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hcntA (r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max)
      (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (k : ℤ) (hk : k ∈ K_box) (l : ℤ) (hl : l ∈ K_box) :
      cntA r r' k l ≤ if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
          (scale : ℝ) * (τ_div : ℝ) ^ 2 else 0 := by
    set Mv : ℤ := r * r' + (scale : ℤ) ^ 2
    set Mu : ℤ := (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2
    by_cases hcond : ((c : ℤ) ∣ Mv) ∧ Mv ≠ 0 ∧ Mu ≠ 0
    · rw [ite_eq_left ⟨hcond.1, hcond.2.1⟩]
      set Iuv := Finset.Icc U₀ (4 * U₀)
      set Uset := Iuv.filter (fun u : ℕ => (u : ℤ) ∣ Mu)
      set Vset := Iuv.filter (fun v : ℕ => (v : ℤ) ∣ Mv)
      have hU_card : Uset.card ≤ τ_div :=
        card_int_divisors_le hcond.2.2 ((natAbs_MuU_le hR_ge hr hr' hk hl).trans hX2) hτ Iuv
      have hV_card : Vset.card ≤ τ_div :=
        card_int_divisors_le hcond.2.1
          ((natAbs_MvU_le hRmax_nn hr hr').trans (by unfold R_max Q_pair at *; omega)) hτ Iuv
      let Good := Pairs.filter (fun p => p.1 ∈ Uset ∧ p.2 ∈ Vset)
      have hGood_card : Good.card ≤ τ_div ^ 2 := by
        have hsub : Good ⊆ Uset ×ˢ Vset := fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        calc Good.card ≤ (Uset ×ˢ Vset).card := Finset.card_le_card hsub
          _ = Uset.card * Vset.card := Finset.card_product _ _
          _ ≤ τ_div * τ_div := Nat.mul_le_mul hU_card hV_card
          _ = τ_div ^ 2 := by ring
      have hterm (p : ℕ × ℕ) (hp : p ∈ Pairs) :
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
              (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0)).card : ℝ)
          else 0) ≤ if p ∈ Good then (scale : ℝ) else 0 := by
        have hpr := hPairs p hp
        have hu_mem : p.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.1, hpr.2.1⟩
        have hv_mem : p.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.2.2.1, hpr.2.2.2.1⟩
        split_ifs with hq hG
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0) ⊆
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValidU_le hc hpr.2.2.2.2 hscale (hεp p hp) r r' k l)
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hv := (Finset.mem_filter.mp hw).2.1
            have hd_v : (p.2 : ℤ) ∣ Mv :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_rr' (hεp p hp) hv)
            have hd_u : (p.1 : ℤ) ∣ Mu :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_ss' (hεp p hp) hv)
            exact hG (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hu_mem, hd_u⟩,
              Finset.mem_filter.mpr ⟨hv_mem, hd_v⟩⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Pairs.filter (fun p => p ∈ Good) = Good by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hGood_card) (Nat.cast_nonneg _)
    · have hzero : cntA r r' k l = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hq
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            have hdc : (c : ℤ) ∣ Mv :=
              dvd_trans ⟨(p.2 : ℤ), by push_cast; ring⟩ (bilValid_dvd_rr' (hεp p hp) hwf.1)
            exact hcond ⟨hdc, hwf.2.1, hwf.2.2⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]; split_ifs <;> positivity
  have h1 :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntA r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r')) ≤
      (scale : ℝ) * (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 *
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
          else 0) := by
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            cntA r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
              (scale : ℝ) * (τ_div : ℝ) ^ 2 else 0) *
              (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_right (hcntA r hr r' hr' k hk l hl)
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (radWeightQ_pos _ _ _ _ _).le) (radWeightQ_pos _ _ _ _ _).le)
    refine hstep.trans_eq ?_
    have hkl : (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 =
        ∑ k ∈ K_box, ∑ l ∈ K_box, gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    rw [hkl, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases hcrr : ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0
    · simp only [ite_eq_left hcrr]
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [ite_eq_right hcrr, zero_mul, mul_zero, Finset.sum_const_zero]
  refine h1.trans ?_
  have hg_sq : (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 ≤ (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_gapWeightU_sq_le hU₀ hB1) 2
  have hhyp := sum_radWeightQ_hyperbola_le (N₀ := N₀) (Q_lev := Q_pair) (scale := scale) (c := c)
    (X := X) (τ_div := τ_div) (R_max := R_max) hNpos hQpos hscale hc hRmax_nn
    (by unfold R_max Q_pair at *; omega) hτ
  have hrr_nn : 0 ≤ ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
      if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
        radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
      else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (radWeightQ_pos _ _ _ _ _).le (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  gcongr


end Bfi47Spec.Bilinear
end
