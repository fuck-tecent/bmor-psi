import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.TransferW.Walk

/-!
Block B-Min-7: cell counts from Proposition 6.1 (taken as the hypothesis FiberEquiStmt),
the finitely many distInt tests deciding goodState, and the mixed cells of a loop region.
Copied (with the parameter changes of Transfer/Defs) from the verified module
Conjectures.Goldbach.ChowlaHadicMomentTransfer (origin/main 94ecfa98c), sections G11 to G15.
-/

namespace KcSec10.W.TR

open scoped BigOperators
open Classical
open KcThm26 (markSet Vmass AY majorArcs Family IsBump IsCutoff FiberEquiStmt)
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

variable (P : PrmW)

/-! ## G10. Generic grid-cell transfer -/

/-! ## G11. Cell counts from the verified fiber equidistribution -/

theorem G11_pos (hP : HypW P) :
    0 < Areal P ∧ 0 < (P.N₀ : ℝ) ∧ (P.H : ℝ) ^ P.δ ≤ Areal P ∧
      (P.H : ℝ) ≤ Areal P * (P.N₀ : ℝ) := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  have hD : (1 : ℝ) ≤ (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hDY : 1 ≤ (P.D : ℝ) * (P.Y : ℝ) := by nlinarith
  have hYMN : 0 ≤ (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ) := by positivity
  refine ⟨mul_pos (by linarith) hM, hN, ?_, ?_⟩
  · unfold Areal
    calc (P.H : ℝ) ^ P.δ ≤ P.M := hP.hM
      _ = 1 * P.M := by ring
      _ ≤ (P.D : ℝ) * P.Y * P.M := mul_le_mul_of_nonneg_right hDY hM.le
  · unfold Areal
    calc (P.H : ℝ) ≤ (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ) := hP.hHYMN
      _ = 1 * ((P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) := by ring
      _ ≤ (P.D : ℝ) * ((P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hD hYMN
      _ = (P.D : ℝ) * P.Y * P.M * P.N₀ := by ring

theorem G11_mem {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (j : Fin (2 * RR P + 1)) :
    γ j ∈ WC P :=
  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1) j

theorem G11_cop (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Nat.Coprime (γ j).2 P.H := fun j =>
  (C_set_props P hP (Finset.mem_product.mp (G11_mem P hγ j)).2).2.2.2

theorem G11_prim {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
  (Finset.mem_filter.mp (Finset.mem_product.mp (G11_mem P hγ j)).1).2

theorem Xg_cell_eq (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 16)
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 2) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1) :
    ((Xg P γ).filter (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card =
      (depPts P.H (Areal P) (P.N₀ : ℝ) (Sg γ) (apOf γ) (bpOf γ) a₁ a₂ b₁ b₂ c₁ c₂).card := by
  obtain ⟨hA, hN, -, -⟩ := G11_pos P hP
  have hpf : (Sg γ).primeFactors = Pset γ := (Sg_props γ P.H (G11_cop P hP hγ)).2.2.1
  have hH0 : (P.H : ℤ) ≠ 0 := by
    have := hP.hH
    omega
  congr 1
  ext ⟨α, x, y⟩
  have hxiff := G11_coord_iff (x := x) (K := P.D * P.Y * P.M) (K' := 16 * P.D * P.Y * P.M)
    (m := 16) hA (by unfold Areal; push_cast; ring) (by unfold Areal; push_cast; ring)
    ha₁ ha₁₂ ha₂
  have hyiff := G11_coord_iff (x := y) (K := P.N₀) (K' := 2 * P.N₀) (m := 2) hN rfl
    (by push_cast; ring) hb₁ hb₁₂ hb₂
  have hr : r_fib P α (x, y) = (x0Of P (α, x, y) : ℝ) / (x : ℝ) := r_fib_eq P (α, x, y)
  simp only [Xg, Base, depPts, B_D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, phi, Set.mem_prod, Set.mem_Icc, hpf, hr]
  constructor
  · rintro ⟨⟨⟨⟨hα, hxB, hyB⟩, hfib⟩, hcong⟩, hxa, hyb, hc⟩
    have ht : (α, x, y) ∈ Base P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hα,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxB, Finset.mem_Icc.mpr hyB⟩⟩, hfib⟩
    obtain ⟨hz, hg⟩ := zOf_spec P hP ht
    obtain ⟨hlt, hdvd⟩ := x0Of_spec P hP ht
    have hx : (0 : ℝ) < (x : ℝ) := by
      have h1 : (0 : ℝ) < (x : ℝ) / Areal P := by linarith [hxa.1]
      exact (div_pos_iff_of_pos_right hA).mp h1
    refine ⟨⟨hα, hxiff.mpr ⟨hxB, hxa⟩, hyiff.mpr ⟨hyB, hyb⟩⟩, zOf P (α, x, y), hz, ?_,
      x0Of P (α, x, y), hlt, hdvd, (le_div_iff₀ hx).mp hc.1,
      (div_le_iff₀ hx).mp hc.2, hcong⟩
    have := hg
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at this
    exact this
  · rintro ⟨⟨hα, hxI, hyI⟩, z, hz, hcop', x₀, hx₀, hdvd, hc1, hc2, hcong⟩
    obtain ⟨hxB, hxa⟩ := hxiff.mp hxI
    obtain ⟨hyB, hyb⟩ := hyiff.mp hyI
    have hx : (0 : ℝ) < (x : ℝ) := by
      have h1 : (0 : ℝ) < (x : ℝ) / Areal P := by linarith [hxa.1]
      exact (div_pos_iff_of_pos_right hA).mp h1
    have hsub : (y : ℤ) - (α : ℤ) * (x : ℤ) = (P.H : ℤ) * z := by linarith
    have hq : ((y : ℤ) - (α : ℤ) * (x : ℤ)) / (P.H : ℤ) = z := by
      rw [hsub]; exact Int.mul_ediv_cancel_left z hH0
    have hgz : Int.gcd (x : ℤ) z = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact hcop'
    have hfib : inFiber P α (x, y) := by
      refine ⟨⟨z, hsub⟩, ?_⟩
      show Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / (P.H : ℤ)) = 1
      rw [hq]; exact hgz
    have ht : (α, x, y) ∈ Base P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hα,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxB, Finset.mem_Icc.mpr hyB⟩⟩, hfib⟩
    obtain ⟨hz', -⟩ := zOf_spec P hP ht
    obtain ⟨hlt, hdvd'⟩ := x0Of_spec P hP ht
    have hzz : zOf P (α, x, y) = z := by
      have h1 : (P.H : ℤ) * zOf P (α, x, y) = (P.H : ℤ) * z := by
        simp only at hz'
        linarith
      exact mul_left_cancel₀ hH0 h1
    rw [hzz] at hdvd'
    have hx₀' : x₀ < x := hx₀
    have heq : x₀ = x0Of P (α, x, y) := by
      have h1 : (x : ℤ) ∣ z * ((x₀ : ℤ) - (x0Of P (α, x, y) : ℤ)) := by
        have h2 : z * ((x₀ : ℤ) - (x0Of P (α, x, y) : ℤ)) =
            (z * (x₀ : ℤ) - 1) - (z * (x0Of P (α, x, y) : ℤ) - 1) := by ring
        rw [h2]
        exact dvd_sub hdvd hdvd'
      have h2 : (x : ℤ) ∣ (x₀ : ℤ) - (x0Of P (α, x, y) : ℤ) :=
        (Int.isCoprime_iff_gcd_eq_one.mpr hgz).dvd_of_dvd_mul_left h1
      have h3 : |(x₀ : ℤ) - (x0Of P (α, x, y) : ℤ)| < (x : ℤ) := by
        simp only at hlt
        rw [abs_lt]
        constructor <;> omega
      have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
      omega
    subst heq
    exact ⟨⟨⟨⟨hα, hxB, hyB⟩, hfib⟩, hcong⟩, hxa, hyb, (le_div_iff₀ hx).mpr hc1,
      (div_le_iff₀ hx).mpr hc2⟩

theorem cell_count_bound (hF : FiberEquiStmt) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ H₀ : ℕ, ∀ P : PrmW, HypW P → P.δ = δ → H₀ ≤ P.H →
      ∀ γ ∈ Gam P, (Sg γ : ℝ) ≤ (P.H : ℝ) ^ c₀ →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        |(((Xg P γ).filter
            (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card : ℝ) /
            (Areal P * (P.N₀ : ℝ)) -
          (6 / Real.pi ^ 2 * ChowlaMT.rho γ) * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁))| ≤
          C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) := by
  obtain ⟨c₀, C, hc₀, hC, H₀, -, h⟩ := hF δ hδ0 hδ1
  refine ⟨c₀, C, hc₀, hC, H₀, ?_⟩
  intro P hP hPδ hH γ hγ hS a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  obtain ⟨-, -, hAH, hAB⟩ := G11_pos P hP
  have hN := hP.hN
  rw [hPδ] at hAH hN
  obtain ⟨hS1, hSsq, hpf, hScop⟩ := Sg_props γ P.H (G11_cop P hP hγ)
  have hnb : ∀ p ∈ (Sg γ).primeFactors, ¬ ((p : ℤ) ∣ apOf γ p ∧ (p : ℤ) ∣ bpOf γ p) := by
    rw [hpf]; exact ap_bp_not_both γ (G11_prim P hγ)
  have key : |((depPts P.H (Areal P) (P.N₀ : ℝ) (Sg γ) (apOf γ) (bpOf γ) a₁ a₂ b₁ b₂ c₁ c₂).card : ℝ) /
      (Areal P * (P.N₀ : ℝ)) - (6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        (∏ p ∈ (Sg γ).primeFactors, (1 : ℝ) / ((p : ℝ) + 1))| ≤
      C * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) := h P.H hH (Areal P) (P.N₀ : ℝ) hAH hN hAB (Sg γ) hS1 hSsq hScop hS
    (apOf γ) (bpOf γ) hnb a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  rw [Xg_cell_eq P hP hγ a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂]
  rw [hpf] at key
  have hrho : 6 / Real.pi ^ 2 * ChowlaMT.rho γ * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁)) =
      6 / Real.pi ^ 2 * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        ∏ p ∈ Pset γ, (1 : ℝ) / ((p : ℝ) + 1) := by
    unfold ChowlaMT.rho; ring
  rw [hrho]
  exact key

/-! ## G12. Generic mixed-cell bookkeeping -/

/-- The state set of one vertex: box, (relaxed) goodState and (relaxed) third test. -/
noncomputable def Sj (w : ℤ × ℤ) (c : ℕ) : Set (ℝ × ℝ × ℝ) :=
  boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
    {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c} ∩
    extSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (P.ext c)

/-- The two cell tests of one transition, relaxed outside the boxes. -/
noncomputable def cellPair (u u' : (ℤ × ℤ) × ℕ) : Set (ℝ × ℝ × ℝ) :=
  cellSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
      ((P.T (u'.2 / Nat.gcd u.2 u'.2)).1 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2))
      ((P.T (u'.2 / Nat.gcd u.2 u'.2)).2 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2))
      u.1 u'.1 ∩
    cellSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
      ((P.T (u.2 / Nat.gcd u.2 u'.2)).1 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))
      ((P.T (u.2 / Nat.gcd u.2 u'.2)).2 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))
      u'.1 u.1

theorem cellPt_F (hP : HypW P) (q : ℝ × ℝ × ℝ) (hq : q.1 ≠ 0) (u u' : (ℤ × ℤ) × ℕ)
    (hc : (u.2 : ℝ) ≠ 0) :
    cellPtW (((P.D * P.Y * P.M : ℕ) : ℝ) * q.1) ((P.N₀ : ℝ) * q.2.1) (P.H : ℝ) q.2.2 u u' =
      ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / (u.2 : ℝ)) *
        (F1 u.1 q * F2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) u'.1 q) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have hA : (((P.D * P.Y * P.M : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
    exact_mod_cast this.ne'
  have hN : (P.N₀ : ℝ) ≠ 0 := by exact_mod_cast hNp.ne'
  simp only [cellPtW, F1, F2]
  field_simp

theorem scale_iff {k X a b : ℝ} (hk : 0 < k) :
    (a ≤ k * X ∧ k * X ≤ b) ↔ (a / k ≤ X ∧ X ≤ b / k) := by
  rw [div_le_iff₀ hk, le_div_iff₀ hk, mul_comm X k]

theorem edge_iff (hP : HypW P) (q : ℝ × ℝ × ℝ) (hq : 1 ≤ q.1) (u u' : (ℤ × ℤ) × ℕ)
    (hc : 0 < u.2) (hc' : 0 < u'.2) :
    edgeCellOK P q u u' ↔
      (((P.T (u'.2 / Nat.gcd u.2 u'.2)).1 /
          ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2) ≤
          F1 u.1 q * F2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) u'.1 q ∧
        F1 u.1 q * F2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) u'.1 q ≤
          (P.T (u'.2 / Nat.gcd u.2 u'.2)).2 /
            ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2)) ∧
      ((P.T (u.2 / Nat.gcd u.2 u'.2)).1 /
          ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2) ≤
          F1 u'.1 q * F2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) u.1 q ∧
        F1 u'.1 q * F2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) u.1 q ≤
          (P.T (u.2 / Nat.gcd u.2 u'.2)).2 /
            ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have hK : 0 < ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := by
    have : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
    have h2 : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
    exact mul_pos (by exact_mod_cast this) h2
  have hcR : (0 : ℝ) < (u.2 : ℝ) := by exact_mod_cast hc
  have hcR' : (0 : ℝ) < (u'.2 : ℝ) := by exact_mod_cast hc'
  have hq0 : q.1 ≠ 0 := by linarith
  have e1 := cellPt_F P hP q hq0 u u' hcR.ne'
  have e2 := cellPt_F P hP q hq0 u' u hcR'.ne'
  show (_ ∧ _) ∧ (_ ∧ _) ↔ _
  rw [e1, e2, scale_iff (div_pos hK hcR), scale_iff (div_pos hK hcR')]

theorem RegionW_inter_bigBox (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ}
    (hγ : γ ∈ Gam P) :
    RegionW P γ ∩ bigBox =
      ({q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))), q ∈ Sj P (γ j).1 (γ j).2} ∩
        {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P))),
          q ∈ cellPair P (γ j.castSucc) (γ j.succ)}) ∩ bigBox := by
  have hc : ∀ j, 0 < (γ j).2 := fun j =>
    (C_set_props P hP (Finset.mem_product.mp (G11_mem P hγ j)).2).1
  ext q
  constructor
  · rintro ⟨⟨hR, hE⟩, hb⟩
    have hb' := hb
    obtain ⟨⟨hq1, -⟩, -⟩ := hb'
    refine ⟨⟨fun j _ => ⟨⟨(hR j).1, fun _ => (hR j).2.1⟩, fun _ => (hR j).2.2⟩,
      fun j _ => ?_⟩, hb⟩
    have h := (edge_iff P hP q hq1 _ _ (hc _) (hc _)).mp (hE j)
    exact ⟨fun _ _ => h.1, fun _ _ => h.2⟩
  · rintro ⟨⟨hR, hE⟩, hb⟩
    have hb' := hb
    obtain ⟨⟨hq1, hq16⟩, -⟩ := hb'
    have hbox : ∀ j, q ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 :=
      fun j => (hR j (Finset.mem_univ _)).1.1
    refine ⟨⟨fun j => ⟨hbox j, (hR j (Finset.mem_univ _)).1.2 ?_,
      (hR j (Finset.mem_univ _)).2 (hbox j)⟩, fun j => ?_⟩, hb⟩
    · obtain ⟨h1, -, -, -⟩ := hbox j
      by_contra hlt
      push_neg at hlt
      nlinarith
    · refine (edge_iff P hP q hq1 _ _ (hc _) (hc _)).mpr ⟨?_, ?_⟩
      · exact (hE j (Finset.mem_univ _)).1 (hbox _) (hbox _)
      · exact (hE j (Finset.mem_univ _)).2 (hbox _) (hbox _)

/-! ## G13. Mixed cells of a sheared box -/

/-! ## G14. Breakpoints of the goodState condition along r̃ -/

/-! ## G15. goodState is decided by finitely many distInt tests -/

theorem G15_one_lt_Lg (hP : HypW P) : (1 : ℝ) < Lg P := by
  have hHreal : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  unfold Lg
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem G15_Ymax_nonneg : 0 ≤ Ymax P := (Real.exp_pos _).le

theorem isProdOn_le (hP : HypW P) {U : Finset (Fin P.k)} {n : ℕ} (hn : isProdOn P U n) :
    (n : ℝ) ≤ Ymax P := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hL : 0 ≤ Lg P ^ P.θ₂ := Real.rpow_nonneg (by linarith [G15_one_lt_Lg P hP]) _
  have hb : ∀ i ∈ U, (f i : ℝ) ≤ Real.exp (2 * Lg P ^ P.θ₂) := by
    intro i hi
    have hi' := i.isLt
    have h1 := ((mem_P_i P).mp (hf i hi)).2.2.2.2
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
  (G15_Bset P c ×ˢ Finset.Icc 1 ⌊(P.Y : ℝ) ^ P.g₁⌋₊).image
    (fun bl => (((bl.2 * (c / bl.1) : ℕ) : ℤ), (P.Y : ℝ) ^ (-P.g₂)))

def G15_lam (I : Finset (Fin P.k)) : ℝ :=
  if hI : I.Nonempty then P.lam (((I.max' hI : Fin P.k) : ℕ) + 1) else 0

def G15_Zs (I : Finset (Fin P.k)) : Finset ℕ :=
  if hI : I.Nonempty then (Finset.Icc 1 P.H).filter (isProdOn P (I.erase (I.max' hI))) else ∅

def G15_Ts (I : Finset (Fin P.k)) : Finset ℕ :=
  (Finset.Icc 1 P.H).filter (isProdOn P (Finset.univ \ I))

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

theorem G15_floorY_le (hP : HypW P) : ⌊(P.Y : ℝ) ^ P.g₁⌋₊ ≤ P.Y := by
  apply Nat.floor_le_of_le
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  calc (P.Y : ℝ) ^ P.g₁ ≤ (P.Y : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY hP.hg₁
    _ = P.Y := Real.rpow_one _

theorem G15_Bset_card (c : ℕ) : (G15_Bset P c).card ≤ c :=
  (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self c)

theorem G15_Dsub_card_le (c : ℕ) : (G15_Dsub P c).card ≤ c :=
  Finset.card_image_le.trans (G15_Bset_card P c)

theorem G15_filter_card (hP : HypW P) (U : Finset (Fin P.k)) :
    (((Finset.Icc 1 P.H).filter (isProdOn P U)).card : ℝ) ≤ Ymax P := by
  have hsub : (Finset.Icc 1 P.H).filter (isProdOn P U) ⊆ Finset.Icc 1 ⌊Ymax P⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, Nat.le_floor (isProdOn_le P hP hn.2)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : ((⌊Ymax P⌋₊ : ℕ) : ℝ) ≤ Ymax P := Nat.floor_le (G15_Ymax_nonneg P)
  have h3 : (((Finset.Icc 1 P.H).filter (isProdOn P U)).card : ℝ) ≤ ((⌊Ymax P⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

theorem G15_Zs_card (hP : HypW P) (I : Finset (Fin P.k)) :
    ((G15_Zs P I).card : ℝ) ≤ Ymax P := by
  unfold G15_Zs
  split_ifs with hne
  · exact G15_filter_card P hP _
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact G15_Ymax_nonneg P

theorem G15_Ts_card (hP : HypW P) (I : Finset (Fin P.k)) : ((G15_Ts P I).card : ℝ) ≤ Ymax P :=
  G15_filter_card P hP _

theorem G15_TS1_card (hP : HypW P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS1 P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by
  have h : (G15_TS1 P c).card ≤ (8 * P.D * P.Y) * P.Y := by
    unfold G15_TS1
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul ((G15_Bset_card P c).trans hc8) (G15_floorY_le P hP)
  exact_mod_cast h

theorem G15_TS2I_card (hP : HypW P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) (I : Finset (Fin P.k)) :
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

theorem G15_TS2_card (hP : HypW P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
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

theorem G15_TS1_bound (hP : HypW P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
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

theorem G15_TS2_bound (hP : HypW P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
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

theorem goodState_tests (hP : HypW P) {c : ℕ} (hc : c ∈ C_set P) :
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
      have hmem : (((l * (c / b) : ℕ) : ℤ), (P.Y : ℝ) ^ (-P.g₂)) ∈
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

theorem G12_mixed_bg (hP : HypW P) {w : ℤ × ℤ} {c : ℕ} (hw : w ∈ primW P) (hc : c ∈ C_set P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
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
  have hD : (1 : ℝ) ≤ P.D := by exact_mod_cast hP.hD1
  have hHpos : (0 : ℝ) < P.H := by exact_mod_cast (show 0 < P.H by have := hP.hH; omega)
  have hab : (P.H : ℝ) ≤ ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := by
    have h := hP.hHYMN
    have hYMN : (0 : ℝ) ≤ (P.Y : ℝ) * P.M * P.N₀ := by positivity
    have hm := mul_le_mul_of_nonneg_right hD hYMN
    push_cast
    nlinarith
  have hb : (0 : ℝ) < ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := lt_of_lt_of_le hHpos hab
  have hNW : 32 * (W_bound P : ℝ) + 32 ≤ (N : ℝ) := by
    unfold NminB at hN
    have h0 : (0 : ℝ) ≤ (W_bound P : ℝ) := le_trans (abs_nonneg _) hw1
    linarith
  have hbox := mixed_boxSet_le (P.H : ℝ) _ (Nat.cast_nonneg _) hb hab w (W_bound P : ℝ) hw1 hw2
    N hNW
  obtain ⟨TS, hTScard, hTS, hQ⟩ := goodState_tests P hP hc
  obtain ⟨Bk, hBkcard, hBk⟩ := breakpoints_goodSet w hgcd (goodState P c) TS (TB2 P) hTS hQ
  have h3 := mixed1D_le_breakpoints N (goodSet P w c) Bk hBk
  have h1 := mixed_inter_le N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w)
    {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c}
  rw [mixed_rOnly N (goodSet P w c)] at h1
  have h1' : ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w)).card : ℝ) +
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

theorem W_bounds_of_primW {w : ℤ × ℤ} (hw : w ∈ primW P) :
    |(w.1 : ℝ)| ≤ (W_bound P : ℝ) ∧ |(w.2 : ℝ)| ≤ (W_bound P : ℝ) ∧ Int.gcd w.1 w.2 = 1 := by
  obtain ⟨hwbox, hgcd⟩ := Finset.mem_filter.mp hw
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hwbox
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hwbox
  refine ⟨?_, ?_, hgcd⟩
  · have h' : |w.1| ≤ W_bound P := abs_le.mpr ⟨a1, a2⟩
    exact_mod_cast h'
  · have h' : |w.2| ≤ W_bound P := abs_le.mpr ⟨b1, b2⟩
    exact_mod_cast h'

theorem HK_bounds (hP : HypW P) :
    0 ≤ (P.H : ℝ) ∧ 0 < ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) ∧
      (P.H : ℝ) ≤ ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := by
  have hD : (1 : ℝ) ≤ P.D := by exact_mod_cast hP.hD1
  have hHpos : (0 : ℝ) < P.H := by exact_mod_cast (show 0 < P.H by have := hP.hH; omega)
  have hab : (P.H : ℝ) ≤ ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) := by
    have h := hP.hHYMN
    have hYMN : (0 : ℝ) ≤ (P.Y : ℝ) * P.M * P.N₀ := by positivity
    have hm := mul_le_mul_of_nonneg_right hD hYMN
    push_cast
    nlinarith
  exact ⟨hHpos.le, lt_of_lt_of_le hHpos hab, hab⟩

theorem ZB_nonneg : 0 ≤ ZB P := by unfold ZB; positivity

theorem G12_mixed_j (hP : HypW P) {w : ℤ × ℤ} {c : ℕ} (hw : w ∈ primW P) (hc : c ∈ C_set P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (Sj P w c)).card : ℝ) ≤
      (N : ℝ) ^ 2 * (20000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))) +
        ZB P * (160000000 * ((W_bound P : ℝ) + 1))) := by
  obtain ⟨hw1, hw2, hgcd⟩ := W_bounds_of_primW P hw
  obtain ⟨ha, hb, hab⟩ := HK_bounds P hP
  have hW : (0 : ℝ) ≤ (W_bound P : ℝ) := le_trans (abs_nonneg _) hw1
  have hNW : 92 * (W_bound P : ℝ) + 92 ≤ (N : ℝ) := by unfold NminB at hN; exact hN
  have h0 := mixed_inter_le N
    (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
      {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})
    (extSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (P.ext c))
  have h0' : ((mixedCells N (Sj P w c)).card : ℝ) ≤
      ((mixedCells N (boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) +
      ((mixedCells N (extSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w
        (P.ext c))).card : ℝ) := by
    unfold Sj; exact_mod_cast h0
  have h1 := G12_mixed_bg P hP hw hc N hN
  obtain ⟨Z, hZc, hZ⟩ := hP.hext_sw c hc
  have h2 := mixed_extSet_le (P.H : ℝ) _ ha hb hab w hgcd (W_bound P : ℝ) hw1 hw2 (P.ext c) Z hZ
    N hNW
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have h3 : (Z.card : ℝ) * (160000000 * ((W_bound P : ℝ) + 1)) ≤
      ZB P * (160000000 * ((W_bound P : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hZc (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 hN2
  nlinarith

theorem mixed_cellPair_le (hP : HypW P) {u u' : (ℤ × ℤ) × ℕ} (hu : u ∈ WC P) (hu' : u' ∈ WC P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (cellPair P u u')).card : ℝ) ≤
      (N : ℝ) ^ 2 * (500000 * ((W_bound P : ℝ) + 1)) := by
  obtain ⟨hw1, hw2, -⟩ := W_bounds_of_primW P (Finset.mem_product.mp hu).1
  obtain ⟨hw1', hw2', -⟩ := W_bounds_of_primW P (Finset.mem_product.mp hu').1
  obtain ⟨ha, hb, hab⟩ := HK_bounds P hP
  have hNW : 92 * (W_bound P : ℝ) + 92 ≤ (N : ℝ) := by unfold NminB at hN; exact hN
  have h0 := mixed_inter_le N
    (cellSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
      ((P.T (u'.2 / Nat.gcd u.2 u'.2)).1 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2))
      ((P.T (u'.2 / Nat.gcd u.2 u'.2)).2 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2))
      u.1 u'.1)
    (cellSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
      ((P.T (u.2 / Nat.gcd u.2 u'.2)).1 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))
      ((P.T (u.2 / Nat.gcd u.2 u'.2)).2 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))
      u'.1 u.1)
  have h1 := mixed_cellSet_le (P.H : ℝ) _ ha hb hab
    ((P.T (u'.2 / Nat.gcd u.2 u'.2)).1 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2))
    ((P.T (u'.2 / Nat.gcd u.2 u'.2)).2 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u.2))
    u.1 u'.1 (W_bound P : ℝ) hw1 hw2 hw1' hw2' N hNW
  have h2 := mixed_cellSet_le (P.H : ℝ) _ ha hb hab
    ((P.T (u.2 / Nat.gcd u.2 u'.2)).1 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))
    ((P.T (u.2 / Nat.gcd u.2 u'.2)).2 / ((((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) / u'.2))
    u'.1 u.1 (W_bound P : ℝ) hw1' hw2' hw1 hw2 N hNW
  refine le_trans (Nat.cast_le.mpr h0) ?_
  rw [Nat.cast_add]
  linarith

theorem mixed_Region_le (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (RegionW P γ)).card : ℝ) ≤ (N : ℝ) ^ 2 * XB P := by
  rw [mixed_eq_of_inter_eq N (RegionW_inter_bigBox P hP hγ)]
  have hmem : ∀ j, γ j ∈ WC P := G11_mem P hγ
  set B1 : ℝ := (N : ℝ) ^ 2 * (20000 * ((W_bound P : ℝ) + 1) +
    2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))) + ZB P * (160000000 * ((W_bound P : ℝ) + 1)))
    with hB1
  set B2 : ℝ := (N : ℝ) ^ 2 * (500000 * ((W_bound P : ℝ) + 1)) with hB2
  have h0 := mixed_inter_le N
    {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))), q ∈ Sj P (γ j).1 (γ j).2}
    {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P))), q ∈ cellPair P (γ j.castSucc) (γ j.succ)}
  have h1 := mixed_iInter_le N (Finset.univ : Finset (Fin (2 * RR P + 1)))
    (fun j => Sj P (γ j).1 (γ j).2)
  have h2 := mixed_iInter_le N (Finset.univ : Finset (Fin (2 * RR P)))
    (fun j => cellPair P (γ j.castSucc) (γ j.succ))
  have h1' : ((mixedCells N {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
      q ∈ Sj P (γ j).1 (γ j).2}).card : ℝ) ≤ (2 * (RR P : ℝ) + 1) * B1 := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    calc ∑ j : Fin (2 * RR P + 1), ((mixedCells N (Sj P (γ j).1 (γ j).2)).card : ℝ)
        ≤ ∑ _j : Fin (2 * RR P + 1), B1 := Finset.sum_le_sum fun j _ =>
          G12_mixed_j P hP (Finset.mem_product.mp (hmem j)).1 (Finset.mem_product.mp (hmem j)).2
            N hN
      _ = (2 * (RR P : ℝ) + 1) * B1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h2' : ((mixedCells N {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P))),
      q ∈ cellPair P (γ j.castSucc) (γ j.succ)}).card : ℝ) ≤ (2 * (RR P : ℝ)) * B2 := by
    refine (Nat.cast_le.mpr h2).trans ?_
    push_cast
    calc ∑ j : Fin (2 * RR P), ((mixedCells N (cellPair P (γ j.castSucc) (γ j.succ))).card : ℝ)
        ≤ ∑ _j : Fin (2 * RR P), B2 := Finset.sum_le_sum fun j _ =>
          mixed_cellPair_le P hP (hmem _) (hmem _) N hN
      _ = (2 * (RR P : ℝ)) * B2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hB2nn : 0 ≤ B2 := by
    rw [hB2]
    have : (0 : ℝ) ≤ (W_bound P : ℝ) := by
      have h : (0 : ℤ) ≤ W_bound P := by unfold W_bound; positivity
      exact_mod_cast h
    positivity
  have hR0 : (0 : ℝ) ≤ (RR P : ℝ) := Nat.cast_nonneg _
  have hfin : (2 * (RR P : ℝ) + 1) * B1 + (2 * (RR P : ℝ)) * B2 ≤ (N : ℝ) ^ 2 * XB P := by
    have e : (N : ℝ) ^ 2 * XB P = (2 * (RR P : ℝ) + 1) * (B1 + B2) := by
      rw [hB1, hB2]; unfold XB; ring
    rw [e]
    nlinarith
  refine le_trans (Nat.cast_le.mpr h0) ?_
  rw [Nat.cast_add]
  linarith

end KcSec10.W.TR
