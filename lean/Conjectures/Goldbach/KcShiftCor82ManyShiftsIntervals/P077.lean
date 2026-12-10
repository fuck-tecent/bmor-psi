import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P059
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Transfer.Cells.
Source SHA256 480f3de77b5fe43d2f03bcbd35ff7c21c24097f753df7da60fa28090cf4a1662; Git blob 5c9a4bc445ee59181149383721c7d48a2ffe42f6.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
Block H-C2 (Proposition 5.4 at a fixed shift): cell counts from FiberEquiShiftStmt
(TypeII/C1/FiberEquiShift, the base triple `(α, x, y)` corresponds to the matrix
`((x, x₀), (y, α x₀ + N k))` of determinant `-N`), the finitely many distInt tests deciding
goodState, and the mixed cells of a loop region (for a sheared box with `|a| ≤ b`).
Forked from KcTargetThm26BilinearV2/Minor/Transfer/Cells (itself copied from the verified
module Conjectures.Goldbach.ChowlaHadicMomentTransfer, sections G11 to G15).
-/

namespace KcShiftMTS

open scoped BigOperators
open Classical
open KcShiftTII (fiberRegion)
open KcShiftTII.C1 (mem_fiber)
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox mixedCells 
  mixed1D testAgree depPts natRec_path G1_merge G4_real distInt_add_int G4_distInt_shift 
  G6_prime_dvd_finset_prod G6_squarefree_prod_distinct_primes G6_mem_Pset G6_repIdx_spec 
  G6_not_dvd_both dvd_iff_line Sg_props ap_bp_not_both kappa_bounds G7_toNat2_natCast G9b_le 
  G9b_lt G9b_distInt_measurable G9b_r_rel_measurable G9b_boxSet_measurable G9b_sumfilter 
  G9b_bigBox_eq G9b_iter iter_integral_indicator G10_idx_bounds cellBox_subset G10_exists_idx 
  exists_cell G10_vol_box volume_cellBox G10_cellBox_finite G10_bigBox_finite G10_bigBox_vol 
  grid_transfer G11_coord_iff G12_cellBox_subset mixed_eq_of_inter_eq mixed_inter_le 
  mixed_iInter_le mixed_rOnly mixed1D_le_breakpoints G13_count1D G13_card_image_filter 
  G13_card_biUnion G13_card_filter_sq G13_U1 G13_U2 G13_U1_card G13_U2_card G13_cell_bounds 
  G13_F1_close G13_F2_close G13_l0_ge G13_mem mixed_boxSet_le G14_continuous_distInt 
  G14_r_rel_sub G14_r_rel_bound G14_injOn G14_level_finset G14_ell_iff G14_ell_between 
  G14_testAgree breakpoints_goodSet G15_sum_filter_congr G17_one_lt_log_of_four_le 
  G17_rpow_le_const_mul_exp G17_prod_le_prod_nonneg G17_sum_inv_primes_dyadic_le 
  G17_sum_biUnion_le_nonneg G17_sum_inv_primes_exp_interval_le G17_sum_inv_primes_quad_ge 
  G17_sum_inv_primes_exp_interval_ge G17_primeFactors_card_le_two_log G17_prod_le G18a_c G18a_add 
  G18a_mul G18a_pow G18a_powR G18a_final G18a_alg_NminB G18a_alg_base G18a_alg_SB G18a_alg_XB 
  G18b_H_of_L G18b_wt_core G18b_final_core combine_bound)

/-! ## G13'. Mixed cells of a sheared box with `|a| ≤ b` (copied from ChowlaMT, section G13,
where `0 ≤ a ≤ b`; only the bound `|a / b| ≤ 1` is used) -/

theorem G13_F2_close' (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : (0 : ℝ) < N) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) :
    |(q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)) -
      ((1 + (i.2.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) -
        (a / (b * (1 + 15 * (i.1 : ℝ) / N))) * (w.2 : ℝ))| ≤ 46 * W / N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    G13_cell_bounds N hN i hi1 hi2 hi3 q hq
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  set s0 := 1 + 15 * (i.1 : ℝ) / N with hs0
  set t0 := 1 + (i.2.1 : ℝ) / N with ht0
  set r0 := (i.2.2 : ℝ) / N with hr0
  have hl : |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ 2 * W := by
    calc |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ |(w.1 : ℝ)| + |q.2.2| * |(w.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ W + 1 * W := by
          gcongr
          rw [abs_of_nonneg (by linarith)]; exact h13
      _ = 2 * W := by ring
  have hdt : |q.2.1 - t0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have hdr : |q.2.2 - r0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have ht0' : |t0| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hK : |a / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb]; exact div_le_one_of_le₀ hab hb.le
  have hq1pos : 0 < q.1 := by linarith
  have hs0pos : 0 < s0 := by linarith
  have hinv : |1 / q.1 - 1 / s0| ≤ 15 / N := by
    rw [div_sub_div _ _ hq1pos.ne' hs0pos.ne', abs_div, abs_of_pos (mul_pos hq1pos hs0pos),
      div_le_iff₀ (mul_pos hq1pos hs0pos)]
    have hh : |1 * s0 - q.1 * 1| ≤ 15 / N := by
      rw [abs_le]; constructor <;> linarith
    have h1le : 1 ≤ q.1 * s0 := by nlinarith
    calc |1 * s0 - q.1 * 1| ≤ 15 / N := hh
      _ = 15 / N * 1 := by ring
      _ ≤ 15 / N * (q.1 * s0) := by gcongr
  clear_value s0 t0 r0
  have key : (q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)) -
      (t0 * ((w.1 : ℝ) + r0 * (w.2 : ℝ)) - (a / (b * s0)) * (w.2 : ℝ)) =
      ((q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + t0 * ((q.2.2 - r0) * (w.2 : ℝ))) -
        (a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ)) := by ring
  rw [key]
  calc _ ≤ |(q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + t0 * ((q.2.2 - r0) * (w.2 : ℝ))| +
        |(a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ))| := abs_sub _ _
    _ ≤ (|(q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ))| + |t0 * ((q.2.2 - r0) * (w.2 : ℝ))|) +
        |(a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ))| := by gcongr; exact abs_add_le _ _
    _ = (|q.2.1 - t0| * |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| + |t0| * (|q.2.2 - r0| * |(w.2 : ℝ)|)) +
        |a / b| * (|1 / q.1 - 1 / s0| * |(w.2 : ℝ)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ (1 / N * (2 * W) + 2 * (1 / N * W)) + 1 * (15 / N * W) := by gcongr
    _ = 19 * W / N := by ring
    _ ≤ 46 * W / N := by gcongr; norm_num

theorem G13_mem' (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ) (hN : 32 * W + 32 ≤ (N : ℝ))
    (i : ℕ × ℕ × ℕ) (hi : i ∈ mixedCells N (boxSet a b w)) :
    i ∈ (G13_U1 N w (46 * W / N) 1 ∪ G13_U1 N w (46 * W / N) 16) ∪
      (G13_U2 N a b w (46 * W / N) 1 ∪ G13_U2 N a b w (46 * W / N) 2) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  unfold mixedCells at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range] at hi
  obtain ⟨⟨hi1, hi2, hi3⟩, ⟨q1, hq1c, hq1b⟩, ⟨q2, hq2c, hq2b⟩⟩ := hi
  have c11 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q1 hq1c
  have c12 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q2 hq2c
  have c21 := G13_F2_close' a b hb hab w W hw1 hw2 N hNpos i hi1 hi2 hi3 q1 hq1c
  have c22 := G13_F2_close' a b hb hab w W hw1 hw2 N hNpos i hi1 hi2 hi3 q2 hq2c
  have hl0 := G13_l0_ge a b w W hw2 N hN i hi1 hi2 hi3 q1 hq1c hq1b
  have mem1 : ∀ β : ℝ, |(1 + 15 * (i.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) - β|
      ≤ 46 * W / N → i ∈ G13_U1 N w (46 * W / N) β := by
    intro β hβ
    unfold G13_U1
    rw [Finset.mem_biUnion]
    refine ⟨(i.2.1, i.2.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi2, hi3⟩, hl0⟩
    · rw [Finset.mem_image]
      refine ⟨i.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi1, hβ⟩
  have mem2 : ∀ β : ℝ, |(1 + (i.2.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) -
        (a / (b * (1 + 15 * (i.1 : ℝ) / N))) * (w.2 : ℝ) - β|
      ≤ 46 * W / N → i ∈ G13_U2 N a b w (46 * W / N) β := by
    intro β hβ
    unfold G13_U2
    rw [Finset.mem_biUnion]
    refine ⟨(i.1, i.2.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi1, hi3⟩, hl0⟩
    · rw [Finset.mem_image]
      refine ⟨i.2.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi2, hβ⟩
  simp only [boxSet, Set.mem_ofPred_eq] at hq1b hq2b
  obtain ⟨b1, b2, b3, b4⟩ := hq1b
  have a11 := abs_le.mp c11
  have a12 := abs_le.mp c12
  have a21 := abs_le.mp c21
  have a22 := abs_le.mp c22
  rw [not_and_or, not_and_or, not_and_or] at hq2b
  rcases hq2b with e | e | e | e
  · rw [not_le] at e
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (mem1 1 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (mem1 16 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (mem2 1 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (mem2 2 ?_))
    rw [abs_le]; constructor <;> linarith

theorem mixed_boxSet_le' (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ) (hN : 32 * W + 32 ≤ (N : ℝ)) :
    ((mixedCells N (boxSet a b w)).card : ℝ) ≤ (N : ℝ) ^ 2 * (10000 * (W + 1)) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  have hsub : mixedCells N (boxSet a b w) ⊆
      (G13_U1 N w (46 * W / N) 1 ∪ G13_U1 N w (46 * W / N) 16) ∪
        (G13_U2 N a b w (46 * W / N) 1 ∪ G13_U2 N a b w (46 * W / N) 2) :=
    fun i hi => G13_mem' a b hb hab w W hw1 hw2 N hN i hi
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hcR : ((mixedCells N (boxSet a b w)).card : ℝ) ≤
      ((G13_U1 N w (46 * W / N) 1).card : ℝ) + ((G13_U1 N w (46 * W / N) 16).card : ℝ) +
        (((G13_U2 N a b w (46 * W / N) 1).card : ℝ) +
          ((G13_U2 N a b w (46 * W / N) 2).card : ℝ)) := by
    exact_mod_cast hc
  have u1 := G13_U1_card N w W 1 hW hNpos
  have u2 := G13_U1_card N w W 16 hW hNpos
  have u3 := G13_U2_card N a b w W 1 hW hNpos
  have u4 := G13_U2_card N a b w W 2 hW hNpos
  have hsq : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hW]

variable (P : Prm)

/-! ## G11. Cell counts from FiberEquiShiftStmt -/

theorem G11_pos (hP : Hyp P) :
    0 < Areal P ∧ 0 < (P.N₀ : ℝ) ∧ P.x ^ P.δ ≤ Areal P ∧
      (P.N.natAbs : ℝ) ≤ Areal P * (P.N₀ : ℝ) ∧ 1 < Areal P := by
  have hx : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (1 : ℝ) < P.x ^ P.δ := Real.one_lt_rpow (by linarith) hP.hδ0
  have hM : (1 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by linarith [h1.trans_le hP.hN]
  have hD : (1 : ℝ) ≤ (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hDY : 1 ≤ (P.D : ℝ) * (P.Y : ℝ) := by nlinarith
  have hMA : (P.M : ℝ) ≤ Areal P := by
    unfold Areal
    calc (P.M : ℝ) = 1 * P.M := by ring
      _ ≤ (P.D : ℝ) * P.Y * P.M := mul_le_mul_of_nonneg_right hDY (by linarith)
  refine ⟨by linarith, hN, hP.hM.trans hMA, ?_, by linarith⟩
  calc (P.N.natAbs : ℝ) ≤ (P.M : ℝ) * (P.N₀ : ℝ) := hP.hNMN
    _ ≤ Areal P * (P.N₀ : ℝ) := mul_le_mul_of_nonneg_right hMA hN.le

theorem G11_mem {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (j : Fin (2 * RR P + 1)) :
    γ j ∈ WC P :=
  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1) j

theorem G11_cop (hP : Hyp P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Nat.Coprime (γ j).2 P.N.natAbs := fun j =>
  (C_set_props P hP (Finset.mem_product.mp (G11_mem P hγ j)).2).2.2.2

theorem G11_prim {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
  (Finset.mem_filter.mp (Finset.mem_product.mp (G11_mem P hγ j)).1).2

/-- the matrix of a base triple: first row `(x, x₀)`, second row `(y, α x₀ + N k)` -/
noncomputable def mat (t : ℕ × ℕ × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (((t.2.1 : ℤ), (x0Of P t : ℤ)), ((t.2.2 : ℤ), (t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t))

theorem mat_det (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.1 : ℤ) * ((t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t) - (x0Of P t : ℤ) * (t.2.2 : ℤ) =
      -P.N := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  rw [hy]
  linear_combination (-P.N) * hk

set_option maxHeartbeats 1000000 in
theorem Xg_cell_eq (hP : Hyp P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 16)
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 2) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1)
    (Wd : ℤ) (hWd : 16 * Areal P + 2 * (P.N₀ : ℝ) + (P.N.natAbs : ℝ) ≤ (Wd : ℝ)) :
    ((Xg P γ).filter (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card =
      (fiberRegion (-P.N) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (Sg γ) (apOf γ) (bpOf γ)
        Wd).card := by
  obtain ⟨hA, hN, -, -, hA1⟩ := G11_pos P hP
  have hH0 : P.N ≠ 0 := hP.hN0
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hNabs : ((P.N.natAbs : ℕ) : ℝ) = |(P.N : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine Finset.card_bij (fun t _ => mat P t) ?_ ?_ ?_
  · -- the image lies in the region
    intro t ht
    obtain ⟨htX, hphi⟩ := Finset.mem_filter.mp ht
    obtain ⟨htB, hline⟩ := Finset.mem_filter.mp htX
    simp only [phi, r_fib_eq, Set.mem_prod, Set.mem_Icc] at hphi
    obtain ⟨⟨hxa1, hxa2⟩, ⟨hyb1, hyb2⟩, ⟨hc1, hc2⟩⟩ := hphi
    have hx0lt := (x0Of_spec P hP htB).1
    have hxpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast G4_x_pos P hP htB
    have hdet := mat_det P hP htB
    have hk := kOf_spec P hP htB
    rw [mem_fiber]
    simp only [mat]
    have hxa1' : Areal P * a₁ ≤ (t.2.1 : ℝ) := by rwa [le_div_iff₀ hA, mul_comm] at hxa1
    have hxa2' : (t.2.1 : ℝ) ≤ Areal P * a₂ := by rwa [div_le_iff₀ hA, mul_comm] at hxa2
    have hyb1' : (P.N₀ : ℝ) * b₁ ≤ (t.2.2 : ℝ) := by rwa [le_div_iff₀ hN, mul_comm] at hyb1
    have hyb2' : (t.2.2 : ℝ) ≤ (P.N₀ : ℝ) * b₂ := by rwa [div_le_iff₀ hN, mul_comm] at hyb2
    have hc1' : c₁ * (t.2.1 : ℝ) ≤ (x0Of P t : ℝ) := by rwa [le_div_iff₀ hxpos] at hc1
    have hc2' : (x0Of P t : ℝ) ≤ c₂ * (t.2.1 : ℝ) := by rwa [div_le_iff₀ hxpos] at hc2
    have hx16 : (t.2.1 : ℝ) ≤ 16 * Areal P := by
      have := mul_le_mul_of_nonneg_left ha₂ hA.le
      linarith
    have hy2 : (t.2.2 : ℝ) ≤ 2 * (P.N₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hb₂ hN.le
      linarith
    have hx0R : (x0Of P t : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hx0lt
    -- the bound for the last entry
    set d : ℤ := (t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t with hd
    have hdetR : (t.2.1 : ℝ) * (d : ℝ) = (x0Of P t : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) := by
      have : (t.2.1 : ℤ) * d = (x0Of P t : ℤ) * (t.2.2 : ℤ) - P.N := by linarith
      exact_mod_cast this
    have hNle : |(P.N : ℝ)| ≤ (t.2.1 : ℝ) * |(P.N : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast G4_x_pos P hP htB
      exact le_mul_of_one_le_left (abs_nonneg _) h1
    have hy0 : (0 : ℝ) ≤ (t.2.2 : ℝ) := Nat.cast_nonneg _
    have hx00 : (0 : ℝ) ≤ (x0Of P t : ℝ) := Nat.cast_nonneg _
    have hdabs : |(d : ℝ)| ≤ (t.2.2 : ℝ) + |(P.N : ℝ)| := by
      have h1 : (t.2.1 : ℝ) * |(d : ℝ)| ≤ (t.2.1 : ℝ) * ((t.2.2 : ℝ) + |(P.N : ℝ)|) := by
        rw [← abs_of_pos hxpos, ← abs_mul, hdetR, abs_of_pos hxpos]
        calc |(x0Of P t : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ)| ≤
            |(x0Of P t : ℝ) * (t.2.2 : ℝ)| + |(P.N : ℝ)| := abs_sub _ _
          _ ≤ (t.2.1 : ℝ) * (t.2.2 : ℝ) + (t.2.1 : ℝ) * |(P.N : ℝ)| := by
            rw [abs_of_nonneg (mul_nonneg hx00 hy0)]
            have := mul_le_mul_of_nonneg_right hx0R.le hy0
            linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hxpos
    rw [← hNabs] at hdabs
    have hdl := (abs_le.mp hdabs)
    refine ⟨⟨by push_cast; linarith, by push_cast; linarith, ?_, ?_, by push_cast; linarith,
      by push_cast; linarith, ?_, ?_⟩, ?_, by push_cast; linarith, by push_cast; linarith,
      by linarith [hdet], ?_, ?_⟩
    · have : (-(Wd : ℝ)) ≤ ((x0Of P t : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((x0Of P t : ℤ) : ℝ) ≤ (Wd : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (-(Wd : ℝ)) ≤ (d : ℝ) := by linarith
      exact_mod_cast this
    · have : (d : ℝ) ≤ (Wd : ℝ) := by linarith
      exact_mod_cast this
    · have := G4_x_pos P hP htB
      omega
    · exact ⟨-kOf P t, zOf P t, by linear_combination hk⟩
    · intro p hp
      rw [(Sg_props γ P.N.natAbs (G11_cop P hP hγ)).2.2.1] at hp
      exact hline p hp
  · -- injectivity
    intro t ht t' ht' heq
    have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have htB' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht').1).1
    simp only [mat, Prod.mk.injEq] at heq
    obtain ⟨⟨hx, hx0⟩, hy, hdd⟩ := heq
    have hx' : t.2.1 = t'.2.1 := by exact_mod_cast hx
    have hy' : t.2.2 = t'.2.2 := by exact_mod_cast hy
    obtain ⟨hz, -⟩ := zOf_spec P hP htB
    obtain ⟨hz', -⟩ := zOf_spec P hP htB'
    have hk := kOf_spec P hP htB
    have hα1 : P.N ∣ ((t'.1 : ℤ) - (t.1 : ℤ)) * (t.2.1 : ℤ) :=
      ⟨zOf P t - zOf P t', by rw [hx] at hz ⊢; rw [hy] at hz; linear_combination hz - hz'⟩
    have hα2 : P.N ∣ ((t'.1 : ℤ) - (t.1 : ℤ)) * (x0Of P t : ℤ) :=
      ⟨kOf P t - kOf P t', by rw [hx0] at hdd ⊢; linear_combination -hdd⟩
    have hα : P.N ∣ (t'.1 : ℤ) - (t.1 : ℤ) := by
      have e : (t'.1 : ℤ) - (t.1 : ℤ) = zOf P t * (((t'.1 : ℤ) - (t.1 : ℤ)) * (x0Of P t : ℤ)) -
          kOf P t * (((t'.1 : ℤ) - (t.1 : ℤ)) * (t.2.1 : ℤ)) := by
        linear_combination (-((t'.1 : ℤ) - (t.1 : ℤ))) * hk
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hα2 _) (dvd_mul_of_dvd_right hα1 _)
    have hlt1 : t.1 < P.N.natAbs := (G3_base_mem P htB).1
    have hlt2 : t'.1 < P.N.natAbs := (G3_base_mem P htB').1
    have habs : |(t'.1 : ℤ) - (t.1 : ℤ)| < (P.N.natAbs : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd (Int.natAbs_dvd.mpr hα) habs
    have hα' : t.1 = t'.1 := by omega
    exact Prod.ext hα' (Prod.ext hx' hy')
  · -- surjectivity
    intro M hM
    obtain ⟨⟨x, c⟩, ⟨y, d⟩⟩ := M
    rw [mem_fiber] at hM
    obtain ⟨⟨hx1, hx2, -, -, hy1, hy2, -, -⟩, hx0, hc1, hc2, hdet, hcop, hline⟩ := hM
    have hAa1 : Areal P ≤ Areal P * a₁ := le_mul_of_one_le_right hA.le ha₁
    have hAa2 : Areal P * a₂ ≤ Areal P * 16 := mul_le_mul_of_nonneg_left ha₂ hA.le
    have hBb1 : (P.N₀ : ℝ) ≤ (P.N₀ : ℝ) * b₁ := le_mul_of_one_le_right hN.le hb₁
    have hBb2 : (P.N₀ : ℝ) * b₂ ≤ (P.N₀ : ℝ) * 2 := mul_le_mul_of_nonneg_left hb₂ hN.le
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hxZ : 0 < x := by exact_mod_cast hxpos
    have hyZ : 0 ≤ y := by
      have : (0 : ℝ) ≤ (y : ℝ) := by linarith
      exact_mod_cast this
    have hcZ : 0 ≤ c := by
      have : (0 : ℝ) ≤ (c : ℝ) := by
        have := mul_nonneg hc₁ hxpos.le
        linarith
      exact_mod_cast this
    have hx2' : (2 : ℝ) ≤ (x : ℝ) := by
      have h1 : (1 : ℝ) < (x : ℝ) := by linarith
      have h2 : (1 : ℤ) < x := by exact_mod_cast h1
      have h3 : (2 : ℤ) ≤ x := h2
      exact_mod_cast h3
    have hcx : c < x := by
      have hle : c ≤ x := by
        have : (c : ℝ) ≤ (x : ℝ) := by
          have := mul_le_of_le_one_left hxpos.le hc₂
          linarith
        exact_mod_cast this
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        rw [h] at hcop
        have hu := Int.isCoprime_iff_gcd_eq_one.mp hcop
        rw [Int.gcd_self] at hu
        have : x.natAbs = 1 := hu
        have : x = 1 := by omega
        rw [this] at hx2'
        norm_num at hx2'
    obtain ⟨u, v, huv⟩ := hcop
    set g : ℤ := (u * y + v * d) % P.N with hg
    have hg0 : 0 ≤ g := Int.emod_nonneg _ hH0
    have hglt : g < (P.N.natAbs : ℤ) := Int.emod_lt _ hH0
    set m : ℤ := -((u * y + v * d) / P.N) with hmdef
    have hg' : g = u * y + v * d + P.N * m := by
      have := Int.emod_add_ediv_mul (u * y + v * d) P.N
      rw [hmdef]; linarith
    set z : ℤ := v - m * x with hzdef
    set kk : ℤ := -u - m * c with hkkdef
    have hz : y - g * x = P.N * z := by
      rw [hg', hzdef]
      linear_combination (-y) * huv - v * hdet
    have hk : d - g * c = P.N * kk := by
      rw [hg', hkkdef]
      linear_combination (-d) * huv + u * hdet
    have hzc : z * c - kk * x = 1 := by
      have h1 : x * (g * c + P.N * kk) - c * (g * x + P.N * z) = -P.N := by
        have e1 : d = g * c + P.N * kk := by linarith
        have e2 : y = g * x + P.N * z := by linarith
        rw [← e1, ← e2]; exact hdet
      have h2 : P.N * (x * kk - c * z) = P.N * (-1) := by linear_combination h1
      have h3 := mul_left_cancel₀ hH0 h2
      linarith
    have egN : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0
    have exN : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hxZ.le
    have eyN : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hyZ
    have hxR : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast exN
    have hyR : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast eyN
    have hfib : inFiber P g.toNat (x.toNat, y.toNat) := by
      refine ⟨⟨z, ?_⟩, ?_⟩
      · show ((y.toNat : ℕ) : ℤ) - ((g.toNat : ℕ) : ℤ) * ((x.toNat : ℕ) : ℤ) = P.N * z
        rw [egN, exN, eyN]; linarith
      · show Int.gcd ((x.toNat : ℕ) : ℤ) ((((y.toNat : ℕ) : ℤ) - ((g.toNat : ℕ) : ℤ) *
          ((x.toNat : ℕ) : ℤ)) / P.N) = 1
        rw [egN, exN, eyN, hz, Int.mul_ediv_cancel_left _ hH0]
        exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-kk, c, by linear_combination hzc⟩
    have hxB : P.D * P.Y * P.M ≤ x.toNat ∧ x.toNat ≤ 16 * P.D * P.Y * P.M := by
      have h1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ ((x.toNat : ℕ) : ℝ) := by
        rw [hAeq, hxR]; linarith
      have h2 : ((x.toNat : ℕ) : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by
        have e : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * Areal P := by
          unfold Areal; push_cast; ring
        rw [hxR, e]; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hyB : P.N₀ ≤ y.toNat ∧ y.toNat ≤ 2 * P.N₀ := by
      have h1 : ((P.N₀ : ℕ) : ℝ) ≤ ((y.toNat : ℕ) : ℝ) := by rw [hyR]; linarith
      have h2 : ((y.toNat : ℕ) : ℝ) ≤ ((2 * P.N₀ : ℕ) : ℝ) := by
        rw [hyR]; push_cast; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have htB : (g.toNat, x.toNat, y.toNat) ∈ Base P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxB, Finset.mem_Icc.mpr hyB⟩⟩, hfib⟩
      have : g < (P.N.natAbs : ℤ) := hglt
      omega
    have hzOf : zOf P (g.toNat, x.toNat, y.toNat) = z := by
      show (((y.toNat : ℕ) : ℤ) - ((g.toNat : ℕ) : ℤ) * ((x.toNat : ℕ) : ℤ)) / P.N = z
      rw [egN, exN, eyN, hz, Int.mul_ediv_cancel_left _ hH0]
    obtain ⟨hlt, hdvd'⟩ := x0Of_spec P hP htB
    have hx0eq : (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) = c := by
      rw [hzOf] at hdvd'
      simp only at hlt hdvd'
      rw [exN] at hdvd'
      have hgz : IsCoprime x z := ⟨-kk, c, by linear_combination hzc⟩
      have h1 : x ∣ z * ((x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c) := by
        have h2 : z * ((x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c) =
            (z * (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - 1) - (z * c - 1) := by ring
        rw [h2]
        exact dvd_sub hdvd' ⟨kk, by linarith⟩
      have h2 : x ∣ (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c :=
        hgz.dvd_of_dvd_mul_left h1
      have hlt' : (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) < x := by
        rw [← exN]; exact_mod_cast hlt
      have h3 : |(x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c| < x := by
        rw [abs_lt]
        constructor <;> omega
      have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
      omega
    have hkOf : kOf P (g.toNat, x.toNat, y.toNat) = kk := by
      show (zOf P (g.toNat, x.toNat, y.toNat) * (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - 1) /
        ((x.toNat : ℕ) : ℤ) = kk
      rw [hzOf, hx0eq, exN, show z * c - 1 = kk * x by linarith,
        Int.mul_ediv_cancel _ hxZ.ne']
    refine ⟨(g.toNat, x.toNat, y.toNat), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htB, ?_⟩, ?_⟩
      · intro p hp
        have hp' : p ∈ (Sg γ).primeFactors := by
          rw [(Sg_props γ P.N.natAbs (G11_cop P hP hγ)).2.2.1]; exact hp
        have := hline p hp'
        simp only
        rw [exN, hx0eq]
        exact this
      · simp only [phi, Set.mem_prod, Set.mem_Icc]
        have hx0R : ((x0Of P (g.toNat, x.toNat, y.toNat) : ℕ) : ℝ) = (c : ℝ) := by
          exact_mod_cast hx0eq
        rw [show r_fib P g.toNat (x.toNat, y.toNat) = (x0Of P (g.toNat, x.toNat, y.toNat) : ℝ) /
          ((x.toNat : ℕ) : ℝ) from rfl]
        rw [hxR, hyR, hx0R]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [le_div_iff₀ hA]; linarith
        · rw [div_le_iff₀ hA]; linarith
        · rw [le_div_iff₀ hN]; linarith
        · rw [div_le_iff₀ hN]; linarith
        · rw [le_div_iff₀ hxpos]; linarith
        · rw [div_le_iff₀ hxpos]; linarith
    · simp only [mat]
      rw [hx0eq, hkOf, egN, exN, eyN]
      have e1 : d = g * c + P.N * kk := by linarith
      rw [e1]

theorem cell_count_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : Prm, Hyp P → ∀ γ ∈ Gam P,
      (Sg γ : ℝ) ≤ min (Areal P) (P.N₀ : ℝ) ^ (1 / 64 : ℝ) →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        |(((Xg P γ).filter
            (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card : ℝ) /
            (Areal P * (P.N₀ : ℝ)) -
          (6 / Real.pi ^ 2 * ChowlaMT.rho γ) * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁))| ≤
          C₀ * (Sg γ : ℝ) ^ 4 * (P.N.natAbs.divisors.card : ℝ) ^ 3 *
            min (Areal P) (P.N₀ : ℝ) ^ (-1 / 8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := KcShiftTII.C1.fiberEquiShift
  refine ⟨C, hC, ?_⟩
  intro P hP γ hγ hS a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  obtain ⟨hA, hN, -, hNAB, -⟩ := G11_pos P hP
  obtain ⟨hS1, hSsq, hpf, hScop⟩ := Sg_props γ P.N.natAbs (G11_cop P hP hγ)
  have hnb : ∀ p ∈ (Sg γ).primeFactors, ¬ ((p : ℤ) ∣ apOf γ p ∧ (p : ℤ) ∣ bpOf γ p) := by
    rw [hpf]; exact ap_bp_not_both γ (G11_prim P hγ)
  set Wd : ℤ := ⌈32 * (Areal P + 1) * ((P.N₀ : ℝ) + 1)⌉ with hWd
  have hWd1 : 32 * (Areal P + 1) * ((P.N₀ : ℝ) + 1) ≤ (Wd : ℝ) := Int.le_ceil _
  have hWd2 : 16 * Areal P + 2 * (P.N₀ : ℝ) + (P.N.natAbs : ℝ) ≤ (Wd : ℝ) := by nlinarith
  have hna : (-P.N).natAbs = P.N.natAbs := Int.natAbs_neg _
  have key := h (-P.N) (Sg γ) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (apOf γ) (bpOf γ) Wd
    (neg_ne_zero.mpr hP.hN0) hS1 hA hN (by rw [hna]; exact hNAB) hSsq (by rw [hna]; exact hScop)
    hS hnb ha₁ ha₁₂ ha₂ hb₁ hb₁₂ (by linarith) hc₁ hc₁₂ hc₂ hWd1
  rw [hna, hpf] at key
  rw [Xg_cell_eq P hP hγ a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂ Wd hWd2]
  have hAB : 0 < Areal P * (P.N₀ : ℝ) := mul_pos hA hN
  set X := ((fiberRegion (-P.N) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (Sg γ) (apOf γ) (bpOf γ)
    Wd).card : ℝ)
  have e : X / (Areal P * (P.N₀ : ℝ)) - 6 / Real.pi ^ 2 * ChowlaMT.rho γ *
      ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁)) =
      (X - Areal P * (P.N₀ : ℝ) * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        (∏ p ∈ Pset γ, (1 : ℝ) / ((p : ℝ) + 1)))) / (Areal P * (P.N₀ : ℝ)) := by
    unfold ChowlaMT.rho
    field_simp
  rw [e, abs_div, abs_of_pos hAB, div_le_iff₀ hAB]
  calc _ ≤ _ := key
    _ = _ := by ring

/-! ## G12. Generic mixed-cell bookkeeping -/

theorem Region_inter_bigBox (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Region P a γ ∩ bigBox =
      {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
        q ∈ boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2}} ∩ bigBox := by
  ext q
  constructor
  · rintro ⟨hR, hb⟩
    exact ⟨fun j _ => ⟨(hR j).1, fun _ => (hR j).2⟩, hb⟩
  · rintro ⟨hR, hb⟩
    refine ⟨fun j => ⟨(hR j (Finset.mem_univ _)).1, (hR j (Finset.mem_univ _)).2 ?_⟩, hb⟩
    have hbox := (hR j (Finset.mem_univ _)).1
    obtain ⟨h1, -, -, -⟩ := hbox
    obtain ⟨⟨hq1, hq16⟩, -⟩ := hb
    by_contra hlt
    push_neg at hlt
    nlinarith

/-! ## G13. Mixed cells of a sheared box -/

/-! ## G14. Breakpoints of the goodState condition along r̃ -/

/-! ## G15. goodState is decided by finitely many distInt tests -/

theorem G15_one_lt_Lg (hP : Hyp P) : (1 : ℝ) < Lg P := by
  have hHreal : (3 : ℝ) ≤ P.x := hP.hx
  unfold Lg
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem G15_Ymax_nonneg : 0 ≤ Ymax P := (Real.exp_pos _).le

theorem isProdOn_le (hP : Hyp P) {U : Finset (Fin P.k)} {n : ℕ} (hn : isProdOn P U n) :
    (n : ℝ) ≤ Ymax P := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hL : 0 ≤ Lg P ^ P.θ₂ := Real.rpow_nonneg (by linarith [G15_one_lt_Lg P hP]) _
  have hb : ∀ i ∈ U, (f i : ℝ) ≤ Real.exp (2 * Lg P ^ P.θ₂) := by
    intro i hi
    have hi' := i.isLt
    have h1 := ((mem_P_i P).mp (hf i hi)).2.2.2
    have h2 : P.lam ((i : ℕ) + 1) ≤ P.lam P.k := lam_mono P hP (by omega) (by omega) (by omega)
    have h3 : P.lam P.k ≤ Lg P ^ P.θ₂ := hP.hlamk
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hcard : U.card ≤ P.k := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
  rw [Nat.cast_prod]
  calc ∏ i ∈ U, (f i : ℝ) ≤ ∏ _i ∈ U, Real.exp (2 * Lg P ^ P.θ₂) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hb
    _ = Real.exp (2 * Lg P ^ P.θ₂) ^ U.card := Finset.prod_const _
    _ ≤ Real.exp (2 * Lg P ^ P.θ₂) ^ P.k :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hcard
    _ = Ymax P := by
        unfold Ymax
        rw [← Real.exp_nat_mul]
        congr 1
        ring

noncomputable section

/-- the divisors `b` of `c` used in the first goodState clause -/
def G15_Bset (c : ℕ) : Finset ℕ :=
  c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)

/-- the tests of the first goodState clause -/
def G15_TS1 (c : ℕ) : Finset (ℤ × ℝ) :=
  (G15_Bset P c ×ˢ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊).image
    (fun bl => (((bl.2 * (c / bl.1) : ℕ) : ℤ), (P.Y : ℝ) ^ (-(7 : ℝ) / 10)))

def G15_lam (I : Finset (Fin P.k)) : ℝ :=
  if hI : I.Nonempty then P.lam (((I.max' hI : Fin P.k) : ℕ) + 1) else 0

def G15_Zs (I : Finset (Fin P.k)) : Finset ℕ :=
  if hI : I.Nonempty then (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P (I.erase (I.max' hI))) else ∅

def G15_Ts (I : Finset (Fin P.k)) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P (Finset.univ \ I))

def G15_Dsub (c : ℕ) : Finset ℕ := (G15_Bset P c).image (fun b => c / b)

/-- the tests of the second goodState clause for one subset `I` -/
def G15_TS2I (c : ℕ) (I : Finset (Fin P.k)) : Finset (ℤ × ℝ) :=
  ((((G15_Dsub P c ×ˢ G15_Dsub P c) ×ˢ (G15_Zs P I ×ˢ G15_Zs P I)) ×ˢ G15_Ts P I).filter
      (fun q => q.1.1.1 * q.1.2.1 ≠ q.1.1.2 * q.1.2.2)).image
    (fun q => ((((q.1.1.1 * q.1.2.1 : ℕ) : ℤ) - ((q.1.1.2 * q.1.2.2 : ℕ) : ℤ)) * (q.2 : ℤ),
      100 * Real.exp (-(G15_lam P I))))

def G15_TS2 (c : ℕ) : Finset (ℤ × ℝ) :=
  (Finset.univ : Finset (Finset (Fin P.k))).biUnion (G15_TS2I P c)

end

theorem G15_floorY_le (hP : Hyp P) : ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ≤ P.Y := by
  apply Nat.floor_le_of_le
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  calc (P.Y : ℝ) ^ ((1 : ℝ) / 5) ≤ (P.Y : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ = P.Y := Real.rpow_one _

theorem G15_Bset_card (c : ℕ) : (G15_Bset P c).card ≤ c :=
  (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self c)

theorem G15_Dsub_card_le (c : ℕ) : (G15_Dsub P c).card ≤ c :=
  Finset.card_image_le.trans (G15_Bset_card P c)

theorem G15_filter_card (hP : Hyp P) (U : Finset (Fin P.k)) :
    (((Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P U)).card : ℝ) ≤ Ymax P := by
  have hsub : (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P U) ⊆ Finset.Icc 1 ⌊Ymax P⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, Nat.le_floor (isProdOn_le P hP hn.2)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : ((⌊Ymax P⌋₊ : ℕ) : ℝ) ≤ Ymax P := Nat.floor_le (G15_Ymax_nonneg P)
  have h3 : (((Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P U)).card : ℝ) ≤ ((⌊Ymax P⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

theorem G15_Zs_card (hP : Hyp P) (I : Finset (Fin P.k)) :
    ((G15_Zs P I).card : ℝ) ≤ Ymax P := by
  unfold G15_Zs
  split_ifs with hne
  · exact G15_filter_card P hP _
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact G15_Ymax_nonneg P

theorem G15_Ts_card (hP : Hyp P) (I : Finset (Fin P.k)) : ((G15_Ts P I).card : ℝ) ≤ Ymax P :=
  G15_filter_card P hP _

theorem G15_TS1_card (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS1 P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by
  have h : (G15_TS1 P c).card ≤ (8 * P.D * P.Y) * P.Y := by
    unfold G15_TS1
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul ((G15_Bset_card P c).trans hc8) (G15_floorY_le P hP)
  exact_mod_cast h

theorem G15_TS2I_card (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) (I : Finset (Fin P.k)) :
    ((G15_TS2I P c I).card : ℝ) ≤ (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by
  have h : (G15_TS2I P c I).card ≤ (G15_Dsub P c).card * (G15_Dsub P c).card *
      ((G15_Zs P I).card * (G15_Zs P I).card) * (G15_Ts P I).card := by
    unfold G15_TS2I
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, le_refl]
  have hD : ((G15_Dsub P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by
    exact_mod_cast (G15_Dsub_card_le P c).trans hc8
  have hZ := G15_Zs_card P hP I
  have hT := G15_Ts_card P hP I
  have hY0 := G15_Ymax_nonneg P
  have hZ' : ((G15_Zs P I).card : ℝ) ≤ Ymax P + 1 := by linarith
  have hT' : ((G15_Ts P I).card : ℝ) ≤ Ymax P + 1 := by linarith
  calc ((G15_TS2I P c I).card : ℝ)
      ≤ ((G15_Dsub P c).card : ℝ) * (G15_Dsub P c).card *
          (((G15_Zs P I).card : ℝ) * (G15_Zs P I).card) * (G15_Ts P I).card := by
        exact_mod_cast h
    _ ≤ (8 * (P.D : ℝ) * (P.Y : ℝ)) * (8 * (P.D : ℝ) * (P.Y : ℝ)) *
          ((Ymax P + 1) * (Ymax P + 1)) * (Ymax P + 1) := by gcongr
    _ = (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by ring

theorem G15_TS2_card (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS2 P c).card : ℝ) ≤ 2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by
  have h1 : (G15_TS2 P c).card ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))), (G15_TS2I P c I).card :=
    Finset.card_biUnion_le
  have h2 : ((G15_TS2 P c).card : ℝ) ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))), ((G15_TS2I P c I).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))), ((G15_TS2I P c I).card : ℝ) ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))),
        (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 :=
    Finset.sum_le_sum fun I _ => G15_TS2I_card P hP hc8 I
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul] at h3
  push_cast at h3
  linarith

theorem G15_TS1_bound (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
    (hx : x ∈ G15_TS1 P c) : x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P := by
  unfold G15_TS1 at hx
  obtain ⟨⟨b, l⟩, hbl, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb, hl⟩ := Finset.mem_product.mp hbl
  unfold G15_Bset at hb
  dsimp only at hb hl ⊢
  obtain ⟨-, -, hDb, -⟩ := Finset.mem_filter.mp hb
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
  have hD1 := hP.hD1
  refine ⟨?_, ?_⟩
  · have hpos : 0 < l * (c / b) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hpos.ne'
  · have hle : l * (c / b) ≤ P.Y * (8 * P.D * P.Y) :=
      Nat.mul_le_mul (hl2.trans (G15_floorY_le P hP)) ((Nat.div_le_self c b).trans hc8)
    have hle' : ((l * (c / b) : ℕ) : ℝ) ≤ (P.Y : ℝ) * (8 * (P.D : ℝ) * (P.Y : ℝ)) := by
      exact_mod_cast hle
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    unfold TB2
    have : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2 := by positivity
    linarith

theorem G15_TS2_bound (hP : Hyp P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
    (hx : x ∈ G15_TS2 P c) : x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P := by
  unfold G15_TS2 at hx
  obtain ⟨I, -, hxI⟩ := Finset.mem_biUnion.mp hx
  unfold G15_TS2I at hxI
  obtain ⟨⟨⟨⟨d₁, d₂⟩, ⟨Z₁, Z₂⟩⟩, Tf⟩, hq, rfl⟩ := Finset.mem_image.mp hxI
  obtain ⟨hq, hne⟩ := Finset.mem_filter.mp hq
  simp only [Finset.mem_product] at hq
  obtain ⟨⟨⟨hd₁, hd₂⟩, ⟨hZ₁, hZ₂⟩⟩, hTf⟩ := hq
  dsimp only at hne ⊢
  have hdle : ∀ d ∈ G15_Dsub P c, d ≤ 8 * P.D * P.Y := by
    intro d hd
    unfold G15_Dsub at hd
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.div_le_self c b).trans hc8
  have hZle : ∀ Z ∈ G15_Zs P I, (Z : ℝ) ≤ Ymax P := by
    intro Z hZ
    unfold G15_Zs at hZ
    split_ifs at hZ with hIne
    · exact isProdOn_le P hP (Finset.mem_filter.mp hZ).2
    · simp at hZ
  unfold G15_Ts at hTf
  obtain ⟨hTf1, hTf2⟩ := Finset.mem_filter.mp hTf
  have hTpos : 1 ≤ Tf := (Finset.mem_Icc.mp hTf1).1
  refine ⟨?_, ?_⟩
  · refine mul_ne_zero ?_ ?_
    · refine sub_ne_zero.mpr ?_
      intro h
      exact hne (by exact_mod_cast h)
    · have : (0 : ℤ) < (Tf : ℤ) := by exact_mod_cast hTpos
      exact this.ne'
  · have hD8 : (0 : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by positivity
    have hY0 := G15_Ymax_nonneg P
    have ha : (d₁ : ℝ) * (Z₁ : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P :=
      mul_le_mul (by exact_mod_cast hdle d₁ hd₁) (hZle Z₁ hZ₁) (Nat.cast_nonneg _) hD8
    have hb : (d₂ : ℝ) * (Z₂ : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P :=
      mul_le_mul (by exact_mod_cast hdle d₂ hd₂) (hZle Z₂ hZ₂) (Nat.cast_nonneg _) hD8
    have ha0 : 0 ≤ (d₁ : ℝ) * (Z₁ : ℝ) := by positivity
    have hb0 : 0 ≤ (d₂ : ℝ) * (Z₂ : ℝ) := by positivity
    have hT : (Tf : ℝ) ≤ Ymax P := isProdOn_le P hP hTf2
    have hT0 : (0 : ℝ) ≤ (Tf : ℝ) := Nat.cast_nonneg _
    have habs : |(d₁ : ℝ) * (Z₁ : ℝ) - (d₂ : ℝ) * (Z₂ : ℝ)| ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    push_cast
    rw [abs_mul, abs_of_nonneg hT0]
    have hM0 : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P := by positivity
    have e1 : |(d₁ : ℝ) * (Z₁ : ℝ) - (d₂ : ℝ) * (Z₂ : ℝ)| * (Tf : ℝ) ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P * Ymax P := mul_le_mul habs hT hT0 hM0
    have e2 : 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P * Ymax P) ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD8
    have e3 : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by positivity
    unfold TB2
    linarith

theorem goodState_tests (hP : Hyp P) {c : ℕ} (hc : c ∈ C_set P) :
    ∃ TS : Finset (ℤ × ℝ), (TS.card : ℝ) ≤ TB1 P ∧
      (∀ x ∈ TS, x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P) ∧
      ∀ r r' : ℝ, (∀ x ∈ TS, testAgree x r r') → (goodState P c r ↔ goodState P c r') := by
  have hc8 : c ≤ 8 * P.D * P.Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
  refine ⟨G15_TS1 P c ∪ G15_TS2 P c, ?_, ?_, ?_⟩
  · have h1 := G15_TS1_card P hP hc8
    have h2 := G15_TS2_card P hP hc8
    have h3 : ((G15_TS1 P c ∪ G15_TS2 P c).card : ℝ) ≤
        ((G15_TS1 P c).card : ℝ) + ((G15_TS2 P c).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (G15_TS1 P c) (G15_TS2 P c)
    unfold TB1
    linarith
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact G15_TS1_bound P hP hc8 hx
    · exact G15_TS2_bound P hP hc8 hx
  · intro r r' hT
    refine and_congr ?_ ?_
    · refine forall₂_congr (fun b hb => forall₂_congr (fun l hl => ?_))
      have hmem : (((l * (c / b) : ℕ) : ℤ), (P.Y : ℝ) ^ (-(7 : ℝ) / 10)) ∈
          G15_TS1 P c ∪ G15_TS2 P c := by
        refine Finset.mem_union_left _ ?_
        unfold G15_TS1
        exact Finset.mem_image.mpr ⟨(b, l), Finset.mem_product.mpr ⟨hb, hl⟩, rfl⟩
      have hx := (hT _ hmem).2
      dsimp only at hx
      rw [Int.cast_natCast, Nat.cast_mul] at hx
      exact hx
    · refine forall_congr' (fun I => forall_congr' (fun hne => ?_))
      dsimp only
      apply G15_sum_filter_congr
      intro Tf hTf
      refine exists_congr (fun d₁ => and_congr_right (fun hd₁ => ?_))
      refine exists_congr (fun d₂ => and_congr_right (fun hd₂ => ?_))
      refine exists_congr (fun Z₁ => and_congr_right (fun hZ₁ => ?_))
      refine exists_congr (fun Z₂ => and_congr_right (fun hZ₂ => ?_))
      refine and_congr_right (fun hne' => ?_)
      have hmem : ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℤ),
          100 * Real.exp (-(G15_lam P I))) ∈ G15_TS1 P c ∪ G15_TS2 P c := by
        refine Finset.mem_union_right _ ?_
        unfold G15_TS2
        refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ _, ?_⟩
        unfold G15_TS2I
        refine Finset.mem_image.mpr ⟨(((d₁, d₂), (Z₁, Z₂)), Tf), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, hne'⟩
        simp only [Finset.mem_product]
        refine ⟨⟨⟨hd₁, hd₂⟩, ⟨?_, ?_⟩⟩, hTf⟩
        · simp only [G15_Zs, hne, ↓reduceDIte]; exact hZ₁
        · simp only [G15_Zs, hne, ↓reduceDIte]; exact hZ₂
      have hx := (hT _ hmem).1
      have hlam : G15_lam P I = P.lam (((I.max' hne : Fin P.k) : ℕ) + 1) := by
        simp only [G15_lam, hne, ↓reduceDIte]
      dsimp only at hx
      rw [hlam, Int.cast_mul, Int.cast_natCast, Int.cast_sub] at hx
      exact hx

/-! ## G12b. Mixed cells of a loop region (assembly of G12-G15) -/

theorem G12_mixed_j (hP : Hyp P) (a : ℝ) (ha : |a| ≤ bden P) {w : ℤ × ℤ} {c : ℕ}
    (hw : w ∈ primW P) (hc : c ∈ C_set P) (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (boxSet a (bden P) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      (N : ℝ) ^ 2 *
        (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) := by
  obtain ⟨hwbox, hgcd⟩ := Finset.mem_filter.mp hw
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hwbox
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hwbox
  have hw1 : |(w.1 : ℝ)| ≤ (W_bound P : ℝ) := by
    have h' : |w.1| ≤ W_bound P := abs_le.mpr ⟨a1, a2⟩
    exact_mod_cast h'
  have hw2 : |(w.2 : ℝ)| ≤ (W_bound P : ℝ) := by
    have h' : |w.2| ≤ W_bound P := abs_le.mpr ⟨b1, b2⟩
    exact_mod_cast h'
  have hb : (0 : ℝ) < bden P := by
    have h1 := G11_pos P hP
    have e : bden P = Areal P * (P.N₀ : ℝ) := by unfold bden Areal; push_cast; ring
    rw [e]; exact mul_pos h1.1 h1.2.1
  have hNW : 32 * (W_bound P : ℝ) + 32 ≤ (N : ℝ) := by
    unfold NminB at hN
    exact hN
  have hbox := mixed_boxSet_le' a _ hb ha w (W_bound P : ℝ) hw1 hw2
    N hNW
  obtain ⟨TS, hTScard, hTS, hQ⟩ := goodState_tests P hP hc
  obtain ⟨Bk, hBkcard, hBk⟩ := breakpoints_goodSet w hgcd (goodState P c) TS (TB2 P) hTS hQ
  have h3 := mixed1D_le_breakpoints N (goodSet P w c) Bk hBk
  have h1 := mixed_inter_le N (boxSet a (bden P) w)
    {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c}
  rw [mixed_rOnly N (goodSet P w c)] at h1
  have h1' : ((mixedCells N (boxSet a (bden P) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      ((mixedCells N (boxSet a (bden P) w)).card : ℝ) +
        (N : ℝ) ^ 2 * ((mixed1D N (goodSet P w c)).card : ℝ) := by
    exact_mod_cast h1
  have h3' : ((mixed1D N (goodSet P w c)).card : ℝ) ≤ 2 * (Bk.card : ℝ) := by exact_mod_cast h3
  have hTB2 : 0 ≤ TB2 P := by unfold TB2; positivity
  have hfac : 0 ≤ 2 * (512 * TB2 P + 4) := by positivity
  have h5 : (TS.card : ℝ) * (2 * (512 * TB2 P + 4)) ≤ TB1 P * (2 * (512 * TB2 P + 4)) :=
    mul_le_mul_of_nonneg_right hTScard hfac
  have hm1 : ((mixed1D N (goodSet P w c)).card : ℝ) ≤
      2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))) := by linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hm1' := mul_le_mul_of_nonneg_left hm1 hN2
  calc _ ≤ _ := h1'
    _ ≤ (N : ℝ) ^ 2 * (10000 * ((W_bound P : ℝ) + 1)) +
        (N : ℝ) ^ 2 * (2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) := add_le_add hbox hm1'
    _ = _ := by ring

theorem mixed_Region_le (hP : Hyp P) (a : ℝ) (ha : |a| ≤ bden P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (Region P a γ)).card : ℝ) ≤ (N : ℝ) ^ 2 * XB P := by
  rw [mixed_eq_of_inter_eq N (Region_inter_bigBox P a γ)]
  have hmem : ∀ j, γ j ∈ WC P := by
    have h' := (Finset.mem_filter.mp hγ).1
    rw [Fintype.mem_piFinset] at h'
    exact h'
  have h1 := mixed_iInter_le N (Finset.univ : Finset (Fin (2 * RR P + 1)))
    (fun j => boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})
  have h1' : ((mixedCells N {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
        q ∈ boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2}}).card : ℝ) ≤
      ∑ j : Fin (2 * RR P + 1),
        ((mixedCells N (boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})).card : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans ?_
  calc ∑ j : Fin (2 * RR P + 1),
        ((mixedCells N (boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})).card : ℝ)
      ≤ ∑ _j : Fin (2 * RR P + 1), (N : ℝ) ^ 2 *
        (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) :=
        Finset.sum_le_sum (fun j _ => G12_mixed_j P hP a ha (Finset.mem_product.mp (hmem j)).1
          (Finset.mem_product.mp (hmem j)).2 N hN)
    _ = (N : ℝ) ^ 2 * XB P := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold XB
      push_cast
      ring

end KcShiftMTS

end SourcePart001

