import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Vaughan
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Spacing
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SliceBounds
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5MinorTypeI

/-!
# Type II Minor-Arc Bounds and Main Minor-Arc Integral Estimate

Proves:
* Dyadic Cauchy-Schwarz + 4D lattice-slice + 1D Vinogradov spacing bound for `vaughan_TypeII`
* Uniform pointwise minor-arc bound `‖primeExpSum z t‖ ≪ N / (log N)^4`
* Measurability of `majorUnion` and 4D iterated integral comparison
* Target theorem `minor_arcs_upper_bound` via `parseval_primeExpSum_le`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory intervalIntegral

/-! ### Section 1: Type II Bilinear Minor-Arc Bound -/

set_option maxHeartbeats 800000 in
/-- Single dyadic shell `D < N(k) ≤ 2 D` bound for the Type II bilinear sum (`U ≤ D ≤ N / U`). -/
lemma min_typeII_shell_bound {z : Cyc5} (hz : IsPrimary z) (hL : MinLargeN z)
    {D : ℕ} (hD_lo : vaughan_param z ≤ D) (hD_hi : D ≤ cyc5Norm z / vaughan_param z)
    {t0 t1 t2 t3 : ℝ} {j : Fin 4} {a q : ℕ}
    (hq_gt : min_Q1 z < q) (hq_le : q ≤ min_T z) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
      1 / ((q : ℝ) * (min_T z : ℝ))) :
    ‖∑ k ∈ ((cPrimaryBall (cyc5Norm z / vaughan_param z)).filter (fun k => vaughan_param z < cyc5Norm k)).filter
        (fun k => D < cyc5Norm k ∧ cyc5Norm k ≤ 2 * D),
      ((vaughan_beta (vaughan_param z) k : ℤ) : ℂ) *
        ∑ y ∈ (vaughan_multSet z k).filter (fun y => vaughan_param z < cyc5Norm y),
          ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y)‖ ≤
      10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
  classical
  obtain ⟨_, hQ1_2, _, _, _, hQ1_half, _, _, _, hT_le⟩ := min_largeN_params hL
  have hN := hL.1
  let U := vaughan_param z
  have hU1 : 1 ≤ U := vaughan_param_ge_one hN
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hL18 : 18 ≤ Real.log (cyc5Norm z : ℝ) := min_log_ge_18 hL.1
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith
  have hD1 : 1 ≤ D := le_trans hU1 hD_lo
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  -- Bounds on U ~ N^(1/3) and D ∈ [N^(1/3)/2, 2 N^(2/3)]
  have hU_ge_half : (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (U : ℝ) := by
    have hlt : (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow3 : ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (cyc5Norm z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hN13_ge : (2 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (2 : ℝ) ^ 3 ≤ ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [hpow3]; norm_num; exact_mod_cast (by omega : 8 ≤ cyc5Norm z)
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h1
    linarith
  have hU_ge2 : 2 ≤ U := by
    have hpow3 : ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (cyc5Norm z : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h1 : (100 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow : (100 : ℝ) ^ 3 ≤ ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [hpow3]; norm_num; exact_mod_cast (by omega : 1000000 ≤ cyc5Norm z)
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow
    have : (2 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast this
  have hD_le_N : D ≤ cyc5Norm z := hD_hi.trans (Nat.div_le_self _ _)
  have h2D_le_N : 2 * D ≤ cyc5Norm z := by
    have h1 : 2 * D ≤ 2 * (cyc5Norm z / U) := Nat.mul_le_mul_left 2 hD_hi
    have h2 : 2 * (cyc5Norm z / U) ≤ U * (cyc5Norm z / U) := Nat.mul_le_mul_right _ hU_ge2
    exact h1.trans (h2.trans (Nat.mul_div_le _ _))
  -- Define K_D, bounding cube min_box4 Mk for k, and bounding set Y_D ⊆ min_box4 Ry for y
  let K_D := ((cPrimaryBall (cyc5Norm z / U)).filter (fun k => U < cyc5Norm k)).filter
    (fun k => D < cyc5Norm k ∧ cyc5Norm k ≤ 2 * D)
  let Mk : ℕ := Nat.ceil (3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ))
  let Ry : ℕ := Nat.ceil (3 * ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ))
  let Y_D : Finset Cyc5 := (min_box4 Ry).filter (fun y => U < cyc5Norm y ∧ cyc5Norm y ≤ cyc5Norm z)
  have hKD_sub_ball : K_D ⊆ cPrimaryBall (2 * D) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_filter, mem_cPrimaryBall] at hk
    exact mem_cPrimaryBall.mpr ⟨hk.1.1.1, hk.2.2⟩
  have hKD_sub_box : K_D ⊆ min_box4 Mk := by
    intro k hk
    have hkp := mem_cPrimaryBall.mp (hKD_sub_ball hk)
    rw [min_mem_box4]
    have hc := coord_bound_of_isPrimary hkp.1
    have hmono : (cyc5Norm k : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkp.2) (by norm_num)
    have hleB : 3 * (cyc5Norm k : ℝ) ^ (1 / 4 : ℝ) ≤ (Mk : ℝ) :=
      (by linarith : 3 * (cyc5Norm k : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ)).trans (Nat.le_ceil _)
    have hint : ∀ c : ℤ, |(c : ℝ)| ≤ (Mk : ℝ) → -(Mk : ℤ) ≤ c ∧ c ≤ (Mk : ℤ) := by
      intro c habs
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      exact ⟨by exact_mod_cast (show ((-(Mk : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) by simpa using h1),
             by exact_mod_cast h2⟩
    have hc0 := hint k.c0 (hc.1.trans hleB)
    have hc1 := hint k.c1 (hc.2.1.trans hleB)
    have hc2 := hint k.c2 (hc.2.2.1.trans hleB)
    have hc3 := hint k.c3 (hc.2.2.2.trans hleB)
    exact ⟨hc0.1, hc0.2, hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2⟩
  have hinner_eq : ∀ k ∈ K_D,
      (vaughan_multSet z k).filter (fun y => U < cyc5Norm y) =
      Y_D.filter (fun y => k * y ∈ primeBox z) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_filter, mem_cPrimaryBall] at hk
    have hk_prim : IsPrimary k := hk.1.1.1
    have hrad_le : min_multRadius z k ≤ Ry := by
      unfold min_multRadius
      refine Nat.ceil_mono ?_
      have hdiv : (cyc5Norm z : ℝ) / (cyc5Norm k : ℝ) ≤ (cyc5Norm z : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_left hNpos.le hDpos (by exact_mod_cast hk.2.1.le)
      have hr := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    ext y
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, min_multSet_eq_filter_box4 hz hL.1 hk_prim,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy_box, hky⟩, hyU⟩
      have hy_Ry : y ∈ min_box4 Ry := by
        rw [min_mem_box4] at hy_box ⊢
        have hle : (min_multRadius z k : ℤ) ≤ (Ry : ℤ) := by exact_mod_cast hrad_le
        omega
      have hyN : cyc5Norm y ≤ cyc5Norm z := by
        have h1 := (cyc5Norm_bounds_of_mem_primeBox hz hL.1 hky).2
        rw [cyc5Norm_mul] at h1
        exact (Nat.le_mul_of_pos_left _ (cyc5Norm_pos hk_prim.1)).trans h1
      exact ⟨⟨hy_Ry, hyU, hyN⟩, hky⟩
    · rintro ⟨⟨_, hyU, _⟩, hky⟩
      have hy_mem : y ∈ vaughan_multSet z k := (vaughan_mem_multSet hk_prim.1).mpr hky
      rw [min_multSet_eq_filter_box4 hz hL.1 hk_prim, Finset.mem_filter] at hy_mem
      exact ⟨hy_mem, hyU⟩
  -- Rewrite sum using Y_D and apply Cauchy-Schwarz + positivity enlargement K_D ⊆ min_box4 Mk
  let F : Cyc5 → ℂ := fun k =>
    ∑ y ∈ Y_D.filter (fun y => k * y ∈ primeBox z), ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y)
  have hsum_eq : ∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) *
        ∑ y ∈ (vaughan_multSet z k).filter (fun y => U < cyc5Norm y),
          ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y) =
      ∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) * F k :=
    Finset.sum_congr rfl fun k hk => by rw [hinner_eq k hk]
  rw [hsum_eq]
  have hCS : ‖∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) * F k‖ ^ 2 ≤
      (∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2) *
      (∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2) := by
    have htri : ‖∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) * F k‖ ≤
        ∑ k ∈ K_D, |(vaughan_beta U k : ℝ)| * ‖F k‖ := by
      calc ‖∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) * F k‖
          ≤ ∑ k ∈ K_D, ‖((vaughan_beta U k : ℤ) : ℂ) * F k‖ := norm_sum_le _ _
        _ = ∑ k ∈ K_D, |(vaughan_beta U k : ℝ)| * ‖F k‖ :=
            Finset.sum_congr rfl fun k _ => by rw [norm_mul, Complex.norm_intCast]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq K_D (fun k => |(vaughan_beta U k : ℝ)|) (fun k => ‖F k‖)
    have hfac1 : ∑ k ∈ K_D, |(vaughan_beta U k : ℝ)| ^ 2 ≤
        ∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2 := by
      calc ∑ k ∈ K_D, |(vaughan_beta U k : ℝ)| ^ 2
          ≤ ∑ k ∈ K_D, ((cDivisors k).card : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (vaughan_abs_beta_le U k) 2
        _ ≤ ∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hKD_sub_ball fun _ _ _ => sq_nonneg _
    have hfac2 : ∑ k ∈ K_D, ‖F k‖ ^ 2 ≤ ∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hKD_sub_box fun _ _ _ => sq_nonneg _
    exact (hsq1.trans hcs).trans (mul_le_mul hfac1 hfac2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Factor 1 bound: divisor mean-square on cPrimaryBall (2 * D)
  have hF1_bd : ∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2 ≤
      16 * 10000 * 40000 ^ 3 * (D : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 3 := by
    have hms := vaughan_sum_sq_card_cDivisors_le (X := 2 * D) (by omega)
    have hlog_le : Real.log ((2 * D : ℕ) : ℝ) + 1 ≤ 2 * Real.log (cyc5Norm z : ℝ) := by
      have h1 : Real.log ((2 * D : ℕ) : ℝ) ≤ Real.log (cyc5Norm z : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2D_le_N)
      linarith
    have hcube : (Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 3 ≤ (2 * Real.log (cyc5Norm z : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * D) : (1 : ℝ) ≤ ((2 * D : ℕ) : ℝ)); linarith) hlog_le 3
    calc ∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2
        ≤ (10000 : ℝ) * 40000 ^ 3 * ((2 * D : ℕ) : ℝ) * (Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 3 := hms
      _ ≤ (10000 : ℝ) * 40000 ^ 3 * ((2 * D : ℕ) : ℝ) * (2 * Real.log (cyc5Norm z : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = 16 * 10000 * 40000 ^ 3 * (D : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 3 := by push_cast; ring
  -- Factor 2 expansion: swap k with (y1, y2) and apply 4D lattice-slice bound
  let Hk : ℝ := ((2 * Mk + 1 : ℕ) : ℝ)
  have hHk_pos : 0 < Hk := by positivity
  have hF2_expand : ∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 ≤
      (Real.log (cyc5Norm z : ℝ)) ^ 2 * Hk ^ 3 *
        ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) := by
    have hC : ((∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 : ℝ) : ℂ) =
        ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, ((cLambda y1 * cLambda y2 : ℝ) : ℂ) *
          ∑ k ∈ (min_box4 Mk).filter (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z),
            e4 t0 t1 t2 t3 ((y1 - y2) * k) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ k ∈ min_box4 Mk, ((‖F k‖ ^ 2 : ℝ) : ℂ) =
          ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D,
            if k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z
            then ((cLambda y1 * cLambda y2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 ((y1 - y2) * k)
            else 0 := by
        intro k _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [F, map_sum]
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        by_cases h1 : k * y1 ∈ primeBox z
        · simp only [h1, true_and, ↓reduceIte]
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y2 _ => ?_
          by_cases h2 : k * y2 ∈ primeBox z
          · simp only [h2, ↓reduceIte]
            have hconj : starRingEnd ℂ (((cLambda y2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y2)) =
                ((cLambda y2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (-(k * y2)) := by
              rw [map_mul, Complex.conj_ofReal]
              congr 1
              unfold e4 e1
              rw [← Complex.exp_conj]
              congr 1
              simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
                Cyc5.neg_c0, Cyc5.neg_c1, Cyc5.neg_c2, Cyc5.neg_c3, Int.cast_neg]
              push_cast; ring
            rw [hconj]
            have hexp : e4 t0 t1 t2 t3 (k * y1) * e4 t0 t1 t2 t3 (-(k * y2)) =
                e4 t0 t1 t2 t3 ((y1 - y2) * k) := by
              rw [← e4_add]
              congr 1; ring
            calc ((cLambda y1 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y1) *
                  (((cLambda y2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 (-(k * y2)))
                = ((cLambda y1 : ℝ) : ℂ) * ((cLambda y2 : ℝ) : ℂ) *
                  (e4 t0 t1 t2 t3 (k * y1) * e4 t0 t1 t2 t3 (-(k * y2))) := by ring
              _ = ((cLambda y1 * cLambda y2 : ℝ) : ℂ) * e4 t0 t1 t2 t3 ((y1 - y2) * k) := by
                  rw [hexp, Complex.ofReal_mul]
          · simp [h2]
        · simp [h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    have hnonneg : 0 ≤ ∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : ∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 =
        ‖((∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hnorm_eq, hC]
    have hslice_y : ∀ y1 ∈ Y_D, ∀ y2 ∈ Y_D,
        ‖((cLambda y1 * cLambda y2 : ℝ) : ℂ) *
          ∑ k ∈ (min_box4 Mk).filter (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z),
            e4 t0 t1 t2 t3 ((y1 - y2) * k)‖ ≤
        (Real.log (cyc5Norm z : ℝ)) ^ 2 * Hk ^ 3 * min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) := by
      intro y1 hy1 y2 hy2
      rw [Finset.mem_filter] at hy1 hy2
      have hlam1 : cLambda y1 ≤ Real.log (cyc5Norm z : ℝ) := by
        have hy10 : y1 ≠ 0 := by intro h0; rw [h0, cyc5Norm_zero] at hy1; omega
        exact (cLambda_le_log_cyc5Norm y1).trans
          (Real.log_le_log (by exact_mod_cast cyc5Norm_pos hy10) (by exact_mod_cast hy1.2.2))
      have hlam2 : cLambda y2 ≤ Real.log (cyc5Norm z : ℝ) := by
        have hy20 : y2 ≠ 0 := by intro h0; rw [h0, cyc5Norm_zero] at hy2; omega
        exact (cLambda_le_log_cyc5Norm y2).trans
          (Real.log_le_log (by exact_mod_cast cyc5Norm_pos hy20) (by exact_mod_cast hy2.2.2))
      have hlam_prod : |cLambda y1 * cLambda y2| ≤ (Real.log (cyc5Norm z : ℝ)) ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (cLambda_nonneg _) (cLambda_nonneg _)), sq]
        exact mul_le_mul hlam1 hlam2 (cLambda_nonneg _) hLpos.le
      have hconv : ∀ (base : Cyc5) (a b c : ℤ),
          ((base + a • min_basis 0) * y1 ∈ primeBox z ∧ (base + a • min_basis 0) * y2 ∈ primeBox z) →
          ((base + c • min_basis 0) * y1 ∈ primeBox z ∧ (base + c • min_basis 0) * y2 ∈ primeBox z) →
          a ≤ b → b ≤ c →
          ((base + b • min_basis 0) * y1 ∈ primeBox z ∧ (base + b • min_basis 0) * y2 ∈ primeBox z) := by
        intro base a b c ha hc hab hbc
        constructor
        · rw [mul_comm] at ha hc ⊢
          exact min_primeBox_line_convex z y1 base (min_basis 0) a b c ha.1 hc.1 hab hbc
        · rw [mul_comm _ y2] at ha hc ⊢
          exact min_primeBox_line_convex z y2 base (min_basis 0) a b c ha.2 hc.2 hab hbc
      have hsl := min_norm_sum_e4_slice_le Mk 0 (y1 - y2) t0 t1 t2 t3
        (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z) hconv
      rw [min_freq_zero] at hsl
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |cLambda y1 * cLambda y2| *
            ‖∑ k ∈ (min_box4 Mk).filter (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z),
              e4 t0 t1 t2 t3 ((y1 - y2) * k)‖
          ≤ (Real.log (cyc5Norm z : ℝ)) ^ 2 *
              (Hk ^ 3 * min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2))) :=
            mul_le_mul hlam_prod hsl (norm_nonneg _) (sq_nonneg _)
        _ = (Real.log (cyc5Norm z : ℝ)) ^ 2 * Hk ^ 3 *
              min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) := by ring
    calc ‖∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, ((cLambda y1 * cLambda y2 : ℝ) : ℂ) *
            ∑ k ∈ (min_box4 Mk).filter (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z),
              e4 t0 t1 t2 t3 ((y1 - y2) * k)‖
        ≤ ∑ y1 ∈ Y_D, ‖∑ y2 ∈ Y_D, ((cLambda y1 * cLambda y2 : ℝ) : ℂ) *
            ∑ k ∈ (min_box4 Mk).filter (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z),
              e4 t0 t1 t2 t3 ((y1 - y2) * k)‖ := norm_sum_le _ _
      _ ≤ ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, ‖((cLambda y1 * cLambda y2 : ℝ) : ℂ) *
            ∑ k ∈ (min_box4 Mk).filter (fun k => k * y1 ∈ primeBox z ∧ k * y2 ∈ primeBox z),
              e4 t0 t1 t2 t3 ((y1 - y2) * k)‖ :=
          Finset.sum_le_sum fun y1 _ => norm_sum_le _ _
      _ ≤ ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, (Real.log (cyc5Norm z : ℝ)) ^ 2 * Hk ^ 3 *
            min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) :=
          Finset.sum_le_sum fun y1 hy1 => Finset.sum_le_sum fun y2 hy2 => hslice_y y1 hy1 y2 hy2
      _ = (Real.log (cyc5Norm z : ℝ)) ^ 2 * Hk ^ 3 *
            ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) := by
          simp_rw [← Finset.mul_sum]
  -- Bound the double sum ∑_{y1, y2 ∈ Y_D} min_geoBound Hk (min_dot4 t (y1 - y2)) via 1D spacing
  let Lw : ℝ := ((2 * (2 * Ry) + 1 : ℕ) : ℝ)
  have happrox_q2 : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) ^ 2) := by
    refine happrox.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hqT : (q : ℝ) ≤ (min_T z : ℝ) := by exact_mod_cast hq_le
    nlinarith
  have hw_sum : ∑ w ∈ min_box4 (2 * Ry), min_geoBound Hk (min_dot4 t0 t1 t2 t3 w) ≤
      Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
    rw [min_sum_box4_slice (2 * Ry) j]
    let Bw : ℕ := 2 * Ry
    let I3 := (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ) ×ˢ Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)) ×ˢ
              Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)
    have hcardI : (Finset.Icc (-(Bw : ℤ)) (Bw : ℤ)).card = 2 * Bw + 1 := by
      rw [Int.card_Icc]; omega
    have hcardI3 : I3.card = (2 * Bw + 1) ^ 3 := by
      simp only [I3, Finset.card_product, hcardI]; ring
    have hline : ∀ p ∈ I3,
        ∑ k ∈ Finset.Icc (-(Bw : ℤ)) (Bw : ℤ),
          min_geoBound Hk (min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2 + k • min_basis j)) ≤
        5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))) := by
      intro p _
      have harg : ∀ k : ℤ,
          min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2 + k • min_basis j) =
          min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2) +
            (k : ℝ) * min_coord4 j t0 t1 t2 t3 := by
        intro k; rw [min_dot4_add, min_dot4_zsmul, min_dot4_basis]
      simp_rw [harg]
      have hsp := min_vinogradov_spacing
        (min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2))
        (min_coord4 j t0 t1 t2 t3) (-(Bw : ℤ)) (Bw : ℤ) hq1 hcop happrox_q2 hHk_pos.le
      rw [hcardI] at hsp; exact hsp
    calc ∑ p ∈ I3, ∑ k ∈ Finset.Icc (-(Bw : ℤ)) (Bw : ℤ),
            min_geoBound Hk (min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2 + k • min_basis j))
        ≤ ∑ _p ∈ I3, (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) :=
          Finset.sum_le_sum hline
      _ = Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardI3]; simp only [Lw, Bw]; push_cast; ring
  have hy_double : ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) ≤
      ((2 * Ry + 1 : ℕ) : ℝ) ^ 4 *
        (Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by
    have hinner : ∀ y1 ∈ Y_D,
        ∑ y2 ∈ Y_D, min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2)) ≤
        ∑ w ∈ min_box4 (2 * Ry), min_geoBound Hk (min_dot4 t0 t1 t2 t3 w) := by
      intro y1 hy1
      have hy1_box : y1 ∈ min_box4 Ry := (Finset.mem_filter.mp hy1).1
      have hinj : Set.InjOn (fun y2 : Cyc5 => y1 - y2) (Y_D : Set Cyc5) := by
        intro a _ b _ hab; dsimp only at hab
        have : y1 - (y1 - a) = y1 - (y1 - b) := congrArg (fun x => y1 - x) hab
        simpa using this
      rw [← Finset.sum_image (f := fun w => min_geoBound Hk (min_dot4 t0 t1 t2 t3 w)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => min_geoBound_nonneg hHk_pos.le _)
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨y2, hy2, rfl⟩
      have hy2_box : y2 ∈ min_box4 Ry := (Finset.mem_filter.mp hy2).1
      rw [min_mem_box4] at hy1_box hy2_box ⊢
      simp only [Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3]
      omega
    have hcardY : (Y_D.card : ℝ) ≤ ((2 * Ry + 1 : ℕ) : ℝ) ^ 4 := by
      have h1 : Y_D.card ≤ (min_box4 Ry).card := Finset.card_filter_le _ _
      rw [min_card_box4] at h1
      exact_mod_cast h1
    have hpos_rhs : 0 ≤ Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
      have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := by
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        exact Real.log_nonneg (by linarith)
      positivity
    calc ∑ y1 ∈ Y_D, ∑ y2 ∈ Y_D, min_geoBound Hk (min_dot4 t0 t1 t2 t3 (y1 - y2))
        ≤ ∑ _y1 ∈ Y_D, (Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) :=
          Finset.sum_le_sum fun y1 hy1 => (hinner y1 hy1).trans hw_sum
      _ = (Y_D.card : ℝ) * (Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * Ry + 1 : ℕ) : ℝ) ^ 4 *
            (Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) :=
          mul_le_mul_of_nonneg_right hcardY hpos_rhs
  -- Size estimates for Hk, Ry, Lw
  have hHk_le : Hk ≤ 11 * (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.2 := by
      have h1 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (1.2 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h1
    have hD4_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hD1) (by norm_num)
    have h2D_rpow : ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hDpos.le]
    have hceil : (Mk : ℝ) ≤ 3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hprod : 3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 3.6 * (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [h2D_rpow]; nlinarith
    simp only [Hk]; push_cast; linarith
  have hND4_ge1 : (1 : ℝ) ≤ ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [one_le_div hDpos]; exact_mod_cast hD_le_N
  have hRy_side : ((2 * Ry + 1 : ℕ) : ℝ) ≤ 9 * ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ) := by
    have hceil : (Ry : ℝ) ≤ 3 * ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    push_cast; linarith
  have hRy_pow4 : ((2 * Ry + 1 : ℕ) : ℝ) ^ 4 ≤ 9 ^ 4 * ((cyc5Norm z : ℝ) / (D : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRy_side 4
    rw [mul_pow] at h1
    have h4 : (((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) / (D : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h4] at h1; exact h1
  have hLw_le : Lw ≤ 18 * ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 : Lw ≤ 2 * ((2 * Ry + 1 : ℕ) : ℝ) := by simp only [Lw]; push_cast; linarith
    linarith
  have hD4pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hHkLw : Hk * Lw ≤ 198 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    calc Hk * Lw ≤ (11 * (D : ℝ) ^ (1 / 4 : ℝ)) * (18 * ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hHk_le hLw_le (by positivity) (by positivity)
      _ = 198 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow hNpos.le hDpos.le]; field_simp [hD4pos.ne']; ring
  have hHk3Lw3 : Hk ^ 3 * Lw ^ 3 ≤ 198 ^ 3 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by
    have h3 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    calc Hk ^ 3 * Lw ^ 3 = (Hk * Lw) ^ 3 := by ring
      _ ≤ (198 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hHkLw 3
      _ = 198 ^ 3 * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := mul_pow _ _ 3
      _ = 198 ^ 3 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by rw [h3]
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ Real.log (cyc5Norm z : ℝ) := by
    have hq_le_N4 : (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
      have hQ1_1 : (1 : ℝ) ≤ (min_Q1 z : ℝ) := by exact_mod_cast (by omega : 1 ≤ min_Q1 z)
      calc (q : ℝ) ≤ (min_T z : ℝ) := by exact_mod_cast hq_le
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) := hT_le
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hQ1_1
        _ = (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := div_one _
    have h2q_le_N : 2 * (q : ℝ) ≤ (cyc5Norm z : ℝ) := by
      have hN34 : (2 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by
        have hpow4 : ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have h1 : (2 : ℝ) ^ 4 ≤ ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
          rw [hpow4]
          have h108 : (10 ^ 8 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast hL.1
          have h2 : (16 : ℝ) ≤ (cyc5Norm z : ℝ) := by linarith
          have h3 : (16 : ℝ) ^ 3 ≤ (cyc5Norm z : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
          norm_num at h3 ⊢; linarith
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
      calc 2 * (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hN34 hq_le_N4 (Nat.cast_nonneg _) (by positivity)
        _ = (cyc5Norm z : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    exact Real.log_le_log (by positivity) h2q_le_N
  -- Bound the 4 expanded terms of N^(7/4) * (Lw / q + 1) * (Hk + q * L) by O(N^2 / L^15)
  have hN34_14 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hN74_eq : (cyc5Norm z : ℝ) * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) = (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) := by
    calc (cyc5Norm z : ℝ) * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)
        = (cyc5Norm z : ℝ) ^ (1 : ℝ) * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hN74_14 : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) = (cyc5Norm z : ℝ) ^ 2 := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hL16_le_N12 : (Real.log (cyc5Norm z : ℝ)) ^ 16 ≤ (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) := by
    have h1 : (Real.log (cyc5Norm z : ℝ)) ^ 16 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 120 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have h2 : (cyc5Norm z : ℝ) ^ (1 / 24 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)
    exact h1.trans (hL.2.trans h2)
  have hN74_16_12 : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) *
      (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) = (cyc5Norm z : ℝ) ^ 2 := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h1 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h1
  have hT1 : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Lw / (q : ℝ) * Hk) ≤
      396 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by
    have hq_ge : (Real.log (cyc5Norm z : ℝ)) ^ 30 / 2 ≤ (q : ℝ) :=
      hQ1_half.trans (by exact_mod_cast hq_gt.le)
    have hL15_30 : (Real.log (cyc5Norm z : ℝ)) ^ 15 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 30 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    calc (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Lw / (q : ℝ) * Hk)
        = (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Hk * Lw) / (q : ℝ) := by ring
      _ ≤ (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (198 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) / (q : ℝ) := by gcongr
      _ = 198 * (cyc5Norm z : ℝ) ^ 2 / (q : ℝ) := by
          rw [← mul_assoc, mul_comm _ (198 : ℝ), mul_assoc, hN74_14]
      _ ≤ 198 * (cyc5Norm z : ℝ) ^ 2 / ((Real.log (cyc5Norm z : ℝ)) ^ 30 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hq_ge
      _ = 396 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 30 := by ring
      _ ≤ 396 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL15_30
  have hT2 : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Lw * Real.log (cyc5Norm z : ℝ)) ≤
      36 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by
    have hND_le : (cyc5Norm z : ℝ) / (D : ℝ) ≤ 2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by
      have hD_ge : (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (D : ℝ) :=
        hU_ge_half.trans (by exact_mod_cast hD_lo)
      calc (cyc5Norm z : ℝ) / (D : ℝ)
          ≤ (cyc5Norm z : ℝ) / ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) / 2) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) hD_ge
        _ = 2 * ((cyc5Norm z : ℝ) / (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = 2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by
            congr 1
            rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos]; norm_num
    have hLw_N16 : Lw ≤ 36 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
        calc ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ)
            ≤ (2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hND_le (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((cyc5Norm z : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ 2 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Lw * Real.log (cyc5Norm z : ℝ)) * (Real.log (cyc5Norm z : ℝ)) ^ 15
        ≤ (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((36 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            Real.log (cyc5Norm z : ℝ)) * (Real.log (cyc5Norm z : ℝ)) ^ 15 := by gcongr
      _ = 36 * ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            (Real.log (cyc5Norm z : ℝ)) ^ 16 := by ring
      _ ≤ 36 * ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) := by gcongr
      _ = 36 * (cyc5Norm z : ℝ) ^ 2 := by rw [mul_assoc, hN74_16_12]
  have hT3 : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * Hk ≤
      22 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by
    have hD_le_23 : (D : ℝ) ≤ 2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by
      calc (D : ℝ) ≤ ((cyc5Norm z / U : ℕ) : ℝ) := by exact_mod_cast hD_hi
        _ ≤ (cyc5Norm z : ℝ) / (U : ℝ) := Nat.cast_div_le
        _ ≤ (cyc5Norm z : ℝ) / ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) / 2) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) hU_ge_half
        _ = 2 * ((cyc5Norm z : ℝ) / (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = 2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by
            congr 1
            rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos]; norm_num
    have hHk_N16 : Hk ≤ 22 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : (D : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
        calc (D : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hDpos.le hD_le_23 (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ 2 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
      linarith
    have hL15_le : (Real.log (cyc5Norm z : ℝ)) ^ 15 ≤ (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) :=
      (pow_le_pow_right₀ (by linarith) (by decide : 15 ≤ 16)).trans hL16_le_N12
    rw [le_div_iff₀ (by positivity)]
    calc (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * Hk * (Real.log (cyc5Norm z : ℝ)) ^ 15
        ≤ (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (22 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) := by gcongr
      _ = 22 * ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) *
            (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ)) := by ring
      _ = 22 * (cyc5Norm z : ℝ) ^ 2 := by rw [hN74_16_12]
  have hT4 : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((q : ℝ) * Real.log (cyc5Norm z : ℝ)) ≤
      2 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by
    have hq_bd : (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) :=
      (by exact_mod_cast hq_le : (q : ℝ) ≤ (min_T z : ℝ)).trans hT_le
    have hL15_29 : (Real.log (cyc5Norm z : ℝ)) ^ 15 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 29 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    calc (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((q : ℝ) * Real.log (cyc5Norm z : ℝ))
        ≤ (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ)) *
            Real.log (cyc5Norm z : ℝ)) := by gcongr
      _ = (cyc5Norm z : ℝ) ^ 2 * Real.log (cyc5Norm z : ℝ) / (min_Q1 z : ℝ) := by
          have : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) *
              Real.log (cyc5Norm z : ℝ)) =
            ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) *
              Real.log (cyc5Norm z : ℝ) / (min_Q1 z : ℝ) := by ring
          rw [this, hN74_14]
      _ ≤ (cyc5Norm z : ℝ) ^ 2 * Real.log (cyc5Norm z : ℝ) / ((Real.log (cyc5Norm z : ℝ)) ^ 30 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ1_half
      _ = 2 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 29 := by
          field_simp [hLpos.ne']
      _ ≤ 2 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL15_29
  have hcomb : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) *
      ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) ≤
      456 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by
    have hlog_step : Hk + (q : ℝ) * Real.log (2 * (q : ℝ)) ≤ Hk + (q : ℝ) * Real.log (cyc5Norm z : ℝ) := by
      gcongr
    have hexpand : (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) *
        ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (cyc5Norm z : ℝ))) =
        (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Lw / (q : ℝ) * Hk) +
        (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * (Lw * Real.log (cyc5Norm z : ℝ)) +
        (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * Hk +
        (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((q : ℝ) * Real.log (cyc5Norm z : ℝ)) := by
      field_simp [hqpos.ne']; ring
    calc (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))
        ≤ (cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (cyc5Norm z : ℝ))) := by gcongr
      _ = _ := hexpand
      _ ≤ 396 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 +
          36 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 +
          22 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 +
          2 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by linarith
      _ = 456 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15 := by ring
  -- Assemble ‖S_shell‖^2 ≤ (10^19 * N / L^5)^2 and take square root
  have hsq_bd : ‖∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) * F k‖ ^ 2 ≤
      (10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) ^ 2 := by
    have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      exact Real.log_nonneg (by linarith)
    have hfac_nn : 0 ≤ (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))) := by positivity
    have hF2_bd : ∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2 ≤
        5 * 9 ^ 4 * 198 ^ 3 * (Real.log (cyc5Norm z : ℝ)) ^ 2 / (D : ℝ) *
          ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by
      calc ∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2
          ≤ (Real.log (cyc5Norm z : ℝ)) ^ 2 * Hk ^ 3 *
              (((2 * Ry + 1 : ℕ) : ℝ) ^ 4 * (Lw ^ 3 * (5 * (Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))))) :=
            hF2_expand.trans (mul_le_mul_of_nonneg_left hy_double (by positivity))
        _ = 5 * (Real.log (cyc5Norm z : ℝ)) ^ 2 * (((2 * Ry + 1 : ℕ) : ℝ) ^ 4) * (Hk ^ 3 * Lw ^ 3) *
              ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by ring
        _ ≤ 5 * (Real.log (cyc5Norm z : ℝ)) ^ 2 * (9 ^ 4 * ((cyc5Norm z : ℝ) / (D : ℝ))) *
              (198 ^ 3 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) *
              ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by gcongr
        _ = 5 * 9 ^ 4 * 198 ^ 3 * (Real.log (cyc5Norm z : ℝ)) ^ 2 / (D : ℝ) *
              (((cyc5Norm z : ℝ) * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) *
                ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by ring
        _ = 5 * 9 ^ 4 * 198 ^ 3 * (Real.log (cyc5Norm z : ℝ)) ^ 2 / (D : ℝ) *
              ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by
            rw [hN74_eq]
    have hprod_bd : (∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2) *
        (∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2) ≤
        (16 * 10000 * 40000 ^ 3 * 5 * 9 ^ 4 * 198 ^ 3 * 456 : ℝ) *
          (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 10 := by
      calc (∑ k ∈ cPrimaryBall (2 * D), ((cDivisors k).card : ℝ) ^ 2) * (∑ k ∈ min_box4 Mk, ‖F k‖ ^ 2)
          ≤ (16 * 10000 * 40000 ^ 3 * (D : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 3) *
              (5 * 9 ^ 4 * 198 ^ 3 * (Real.log (cyc5Norm z : ℝ)) ^ 2 / (D : ℝ) *
                ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ)))))) :=
            mul_le_mul hF1_bd hF2_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (16 * 10000 * 40000 ^ 3 * 5 * 9 ^ 4 * 198 ^ 3 : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 5 *
              ((cyc5Norm z : ℝ) ^ (7 / 4 : ℝ) * ((Lw / (q : ℝ) + 1) * (Hk + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by
            field_simp [hDpos.ne']
        _ ≤ (16 * 10000 * 40000 ^ 3 * 5 * 9 ^ 4 * 198 ^ 3 : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 5 *
              (456 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 15) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (16 * 10000 * 40000 ^ 3 * 5 * 9 ^ 4 * 198 ^ 3 * 456 : ℝ) *
              (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 10 := by
            field_simp [hLpos.ne']
    have hconst : (16 * 10000 * 40000 ^ 3 * 5 * 9 ^ 4 * 198 ^ 3 * 456 : ℝ) ≤ (10 ^ 19 : ℝ) ^ 2 := by
      norm_num
    calc ‖∑ k ∈ K_D, ((vaughan_beta U k : ℤ) : ℂ) * F k‖ ^ 2
        ≤ (16 * 10000 * 40000 ^ 3 * 5 * 9 ^ 4 * 198 ^ 3 * 456 : ℝ) *
            (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 10 := hCS.trans hprod_bd
      _ ≤ (10 ^ 19 : ℝ) ^ 2 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 10 := by gcongr
      _ = (10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_bd

/-- Combined Type II minor-arc upper bound via dyadic decomposition over `U < N(k) ≤ N / U`. -/
theorem min_typeII_upper_bound {z : Cyc5} (hz : IsPrimary z) (hL : MinLargeN z)
    {t0 t1 t2 t3 : ℝ} {j : Fin 4} {a q : ℕ}
    (hq_gt : min_Q1 z < q) (hq_le : q ≤ min_T z) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
      1 / ((q : ℝ) * (min_T z : ℝ))) :
    ‖vaughan_TypeII z t0 t1 t2 t3‖ ≤
      3 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by
  classical
  have hN := hL.1
  let U := vaughan_param z
  have hU1 : 1 ≤ U := vaughan_param_ge_one hN
  have hL18 : 18 ≤ Real.log (cyc5Norm z : ℝ) := min_log_ge_18 hL.1
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith
  let K_all := (cPrimaryBall (cyc5Norm z / U)).filter (fun k => U < cyc5Norm k)
  let K := Nat.log 2 (cyc5Norm z)
  let shell : ℕ → Finset Cyc5 := fun m =>
    K_all.filter (fun k => U * 2 ^ m < cyc5Norm k ∧ cyc5Norm k ≤ 2 * (U * 2 ^ m))
  let M_active := (Finset.range (K + 1)).filter (fun m => U * 2 ^ m ≤ cyc5Norm z / U)
  have hcover : K_all = M_active.biUnion shell := by
    ext k
    constructor
    · intro hk
      have hk' := hk
      rw [Finset.mem_filter, mem_cPrimaryBall] at hk'
      let r := (cyc5Norm k - 1) / U
      have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
      let m := Nat.log 2 r
      have h2m_le : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
      have hr_lt : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) r
      have hlo : U * 2 ^ m < cyc5Norm k := by
        have h1 : U * 2 ^ m ≤ U * r := Nat.mul_le_mul_left U h2m_le
        have h2 : U * r ≤ cyc5Norm k - 1 := Nat.mul_div_le (cyc5Norm k - 1) U
        omega
      have hhi : cyc5Norm k ≤ 2 * (U * 2 ^ m) := by
        have h1 : cyc5Norm k - 1 < U * (r + 1) := by
          have hmod : U * r + (cyc5Norm k - 1) % U = cyc5Norm k - 1 := Nat.div_add_mod (cyc5Norm k - 1) U
          have hlt := Nat.mod_lt (cyc5Norm k - 1) (by omega : 0 < U)
          nlinarith
        have h2 : r + 1 ≤ 2 ^ (m + 1) := by omega
        have h3 : U * (r + 1) ≤ U * 2 ^ (m + 1) := Nat.mul_le_mul_left U h2
        have h4 : U * 2 ^ (m + 1) = 2 * (U * 2 ^ m) := by rw [pow_succ]; ring
        omega
      have hm_le_K : m ≤ K := by
        have hr_le_N : r ≤ cyc5Norm z := (Nat.div_le_self _ _).trans (by
          have := hk'.1.2.trans (Nat.div_le_self _ _); omega)
        exact Nat.log_mono_right hr_le_N
      refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hm_le_K, (le_of_lt hlo).trans hk'.1.2⟩
      · rw [Finset.mem_filter]; exact ⟨hk, hlo, hhi⟩
    · intro hk
      rw [Finset.mem_biUnion] at hk
      rcases hk with ⟨m, _, hkm⟩
      exact (Finset.mem_filter.mp hkm).1
  have hdisj : Set.PairwiseDisjoint (↑M_active : Set ℕ) shell := by
    intro m1 _ m2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter] at hk1 hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ m1 ≤ 2 ^ m2 := by
        calc 2 * 2 ^ m1 = 2 ^ (m1 + 1) := by rw [pow_succ']
          _ ≤ 2 ^ m2 := Nat.pow_le_pow_right (by decide) hlt
      have : 2 * (U * 2 ^ m1) ≤ U * 2 ^ m2 := by nlinarith
      omega
    · have hpow : 2 * 2 ^ m2 ≤ 2 ^ m1 := by
        calc 2 * 2 ^ m2 = 2 ^ (m2 + 1) := by rw [pow_succ']
          _ ≤ 2 ^ m1 := Nat.pow_le_pow_right (by decide) hgt
      have : 2 * (U * 2 ^ m2) ≤ U * 2 ^ m1 := by nlinarith
      omega
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 3 * Real.log (cyc5Norm z : ℝ) := by
    have hpow : (2 : ℝ) ^ K ≤ (cyc5Norm z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : cyc5Norm z ≠ 0)
    have hlog_le : (K : ℝ) * Real.log 2 ≤ Real.log (cyc5Norm z : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [← Real.log_exp (1 / 2 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) h1
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  unfold vaughan_TypeII
  change ‖∑ k ∈ K_all, _‖ ≤ _
  rw [hcover, Finset.sum_biUnion hdisj]
  calc ‖∑ m ∈ M_active, ∑ k ∈ shell m, ((vaughan_beta U k : ℤ) : ℂ) *
          ∑ y ∈ (vaughan_multSet z k).filter (fun y => U < cyc5Norm y),
            ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y)‖
      ≤ ∑ m ∈ M_active, ‖∑ k ∈ shell m, ((vaughan_beta U k : ℤ) : ℂ) *
          ∑ y ∈ (vaughan_multSet z k).filter (fun y => U < cyc5Norm y),
            ((cLambda y : ℝ) : ℂ) * e4 t0 t1 t2 t3 (k * y)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ M_active, (10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_filter] at hm
        have hD_lo : U ≤ U * 2 ^ m := Nat.le_mul_of_pos_right U (by positivity)
        exact min_typeII_shell_bound hz hL hD_lo hm.2 hq_gt hq_le hcop happrox
    _ = (M_active.card : ℝ) * (10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K + 1 : ℕ) : ℝ) * (10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) := by
        have hcard : M_active.card ≤ K + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range (K + 1))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (3 * Real.log (cyc5Norm z : ℝ)) * (10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_right hK1_le (by positivity)
    _ = 3 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by
        field_simp [hLpos.ne']

/-! ### Section 2: Uniform Pointwise Minor-Arc Bound -/

/-- Uniform pointwise minor-arc upper bound on `primeExpSum z t0 t1 t2 t3`. -/
theorem min_primeExpSum_minor_bound {z : Cyc5} (hz : IsPrimary z) (hL : MinLargeN z)
    {t0 t1 t2 t3 : ℝ}
    (hmin : (t0, t1, t2, t3) ∉ majorUnion (circleQ z) (circleDelta z)) :
    ‖primeExpSum z t0 t1 t2 t3‖ ≤
      4 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by
  obtain ⟨_, hQ1_2, _, _, _, _, _, h2Q1_le, _, _⟩ := min_largeN_params hL
  obtain ⟨j, a, q, _, hq_gt, hq_le, hcop, happrox⟩ :=
    min_minor_arc_dichotomy hQ1_2 h2Q1_le hmin
  rw [vaughan_primeExpSum_decomp hz hL.1 t0 t1 t2 t3]
  have hI := min_typeI_upper_bound hz hL hq_gt hq_le hcop happrox
  have hII := min_typeII_upper_bound hz hL hq_gt hq_le hcop happrox
  have htri : ‖vaughan_TypeIa z t0 t1 t2 t3 - vaughan_TypeIb z t0 t1 t2 t3 - vaughan_TypeII z t0 t1 t2 t3‖ ≤
      ‖vaughan_TypeIa z t0 t1 t2 t3‖ + ‖vaughan_TypeIb z t0 t1 t2 t3‖ + ‖vaughan_TypeII z t0 t1 t2 t3‖ := by
    calc ‖vaughan_TypeIa z t0 t1 t2 t3 - vaughan_TypeIb z t0 t1 t2 t3 - vaughan_TypeII z t0 t1 t2 t3‖
        ≤ ‖vaughan_TypeIa z t0 t1 t2 t3 - vaughan_TypeIb z t0 t1 t2 t3‖ + ‖vaughan_TypeII z t0 t1 t2 t3‖ :=
          norm_sub_le _ _
      _ ≤ ‖vaughan_TypeIa z t0 t1 t2 t3‖ + ‖vaughan_TypeIb z t0 t1 t2 t3‖ + ‖vaughan_TypeII z t0 t1 t2 t3‖ := by
          gcongr; exact norm_sub_le _ _
  have hpos : 0 ≤ (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by
    have : 0 < Real.log (cyc5Norm z : ℝ) := by linarith [min_log_ge_18 hL.1]
    positivity
  calc ‖vaughan_TypeIa z t0 t1 t2 t3 - vaughan_TypeIb z t0 t1 t2 t3 - vaughan_TypeII z t0 t1 t2 t3‖
      ≤ ‖vaughan_TypeIa z t0 t1 t2 t3‖ + ‖vaughan_TypeIb z t0 t1 t2 t3‖ + ‖vaughan_TypeII z t0 t1 t2 t3‖ := htri
    _ ≤ 10100000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 +
        3 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := add_le_add hI hII
    _ = (10100000000000 + 3 * 10 ^ 19) * ((cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4) := by ring
    _ ≤ 4 * 10 ^ 19 * ((cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = 4 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by ring

/-! ### Section 3: Measurability and 4D Iterated Integral Estimate -/

lemma min_measurableSet_majorArc (q a0 a1 a2 a3 : ℕ) (δ : ℝ) :
    MeasurableSet (majorArc q a0 a1 a2 a3 δ) := by
  unfold majorArc
  have hc0 : Continuous (fun t : ℝ × ℝ × ℝ × ℝ => distToInt (t.1 - (a0 : ℝ) / (q : ℝ))) :=
    min_continuous_distToInt.comp (continuous_fst.sub continuous_const)
  have hc1 : Continuous (fun t : ℝ × ℝ × ℝ × ℝ => distToInt (t.2.1 - (a1 : ℝ) / (q : ℝ))) :=
    min_continuous_distToInt.comp ((continuous_fst.comp continuous_snd).sub continuous_const)
  have hc2 : Continuous (fun t : ℝ × ℝ × ℝ × ℝ => distToInt (t.2.2.1 - (a2 : ℝ) / (q : ℝ))) :=
    min_continuous_distToInt.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
  have hc3 : Continuous (fun t : ℝ × ℝ × ℝ × ℝ => distToInt (t.2.2.2 - (a3 : ℝ) / (q : ℝ))) :=
    min_continuous_distToInt.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
  have hcl : IsClosed {t : ℝ × ℝ × ℝ × ℝ |
      distToInt (t.1 - (a0 : ℝ) / (q : ℝ)) ≤ δ ∧
      distToInt (t.2.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ ∧
      distToInt (t.2.2.1 - (a2 : ℝ) / (q : ℝ)) ≤ δ ∧
      distToInt (t.2.2.2 - (a3 : ℝ) / (q : ℝ)) ≤ δ} := by
    have heq : {t : ℝ × ℝ × ℝ × ℝ |
        distToInt (t.1 - (a0 : ℝ) / (q : ℝ)) ≤ δ ∧
        distToInt (t.2.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ ∧
        distToInt (t.2.2.1 - (a2 : ℝ) / (q : ℝ)) ≤ δ ∧
        distToInt (t.2.2.2 - (a3 : ℝ) / (q : ℝ)) ≤ δ} =
      ({t | distToInt (t.1 - (a0 : ℝ) / (q : ℝ)) ≤ δ} ∩
       {t | distToInt (t.2.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ}) ∩
      ({t | distToInt (t.2.2.1 - (a2 : ℝ) / (q : ℝ)) ≤ δ} ∩
       {t | distToInt (t.2.2.2 - (a3 : ℝ) / (q : ℝ)) ≤ δ}) := by
      ext t; simp [and_assoc]
    rw [heq]
    exact ((isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)).inter
      ((isClosed_le hc2 continuous_const).inter (isClosed_le hc3 continuous_const))
  exact hcl.measurableSet

lemma min_measurableSet_majorUnion (Q : ℕ) (δ : ℝ) :
    MeasurableSet (majorUnion Q δ) := by
  unfold majorUnion
  refine MeasurableSet.biUnion (Set.to_countable _) fun q _ => ?_
  refine MeasurableSet.biUnion (Set.to_countable _) fun a _ => ?_
  exact min_measurableSet_majorArc q a.1 a.2.1 a.2.2.1 a.2.2.2 δ

/-- Helper: integrating a bounded strongly measurable function over `[0, 1]` preserves
strong measurability and uniform norm bounds. -/
lemma min_stronglyMeasurable_intervalIntegral_01 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α × ℝ → E} (hf : StronglyMeasurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ x t, ‖f (x, t)‖ ≤ B) :
    StronglyMeasurable (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) ∧
    ∀ x, ‖∫ t in (0 : ℝ)..1, f (x, t)‖ ≤ B := by
  have heq : (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) =
      fun x => ∫ t, f (x, t) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    ext x
    exact intervalIntegral.integral_of_le zero_le_one
  refine ⟨?_, ?_⟩
  · rw [heq]
    have hf' : StronglyMeasurable (Function.uncurry fun x t => f (x, t)) := hf
    exact hf'.integral_prod_right
  · intro x
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => f (x, t)) (C := B) (fun t _ => hbd x t)
    simpa using hle

/-- Helper: bounded measurable real function is `IntervalIntegrable` on `0..1`. -/
lemma min_intervalIntegrable_of_stronglyMeasurable_bounded
    {f : ℝ → ℝ} (hf : StronglyMeasurable f) {B : ℝ} (hbd : ∀ t, ‖f t‖ ≤ B) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B))
    hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => hbd t

/-- 4D iterated interval-integral norm comparison under uniform pointwise domination. -/
lemma min_norm_iterated_integral4_le
    {F : ℝ × ℝ × ℝ × ℝ → ℂ} {G : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hFm : StronglyMeasurable F) (hGm : StronglyMeasurable G)
    {B : ℝ} (hB : 0 ≤ B)
    (hFG : ∀ p, ‖F p‖ ≤ G p) (hGB : ∀ p, G p ≤ B) :
    ‖∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      F (t0, t1, t2, t3)‖ ≤
    ∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      G (t0, t1, t2, t3) := by
  have hGnn : ∀ p, 0 ≤ G p := fun p => (norm_nonneg _).trans (hFG p)
  have hGbd : ∀ p, ‖G p‖ ≤ B := fun p => by
    rw [Real.norm_of_nonneg (hGnn p)]; exact hGB p
  have hFbd : ∀ p, ‖F p‖ ≤ B := fun p => (hFG p).trans (hGB p)
  -- Layer 3: integrate out t3
  let F3 : (ℝ × ℝ × ℝ) × ℝ → ℂ := fun q => F (q.1.1, q.1.2.1, q.1.2.2, q.2)
  let G3 : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun q => G (q.1.1, q.1.2.1, q.1.2.2, q.2)
  have hF3m : StronglyMeasurable F3 :=
    hFm.comp_measurable (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd)))
  have hG3m : StronglyMeasurable G3 :=
    hGm.comp_measurable (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd)))
  obtain ⟨hI3F_m, hI3F_bd⟩ := min_stronglyMeasurable_intervalIntegral_01 hF3m hB (fun x t => hFbd _)
  obtain ⟨hI3G_m, hI3G_bd⟩ := min_stronglyMeasurable_intervalIntegral_01 hG3m hB (fun x t => hGbd _)
  have hI3_le : ∀ x : ℝ × ℝ × ℝ,
      ‖∫ t3 in (0 : ℝ)..1, F3 (x, t3)‖ ≤ ∫ t3 in (0 : ℝ)..1, G3 (x, t3) := by
    intro x
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t3 => F3 (x, t3)) zero_le_one
    have hfm_x : StronglyMeasurable (fun t3 => ‖F3 (x, t3)‖) :=
      (hF3m.comp_measurable (measurable_const.prodMk measurable_id)).norm
    have hgm_x : StronglyMeasurable (fun t3 => G3 (x, t3)) :=
      hG3m.comp_measurable (measurable_const.prodMk measurable_id)
    have hiF : IntervalIntegrable (fun t3 => ‖F3 (x, t3)‖) volume 0 1 :=
      min_intervalIntegrable_of_stronglyMeasurable_bounded hfm_x (fun t => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hFbd _)
    have hiG : IntervalIntegrable (fun t3 => G3 (x, t3)) volume 0 1 :=
      min_intervalIntegrable_of_stronglyMeasurable_bounded hgm_x (fun t => hGbd _)
    exact h1.trans (intervalIntegral.integral_mono_on zero_le_one hiF hiG fun t _ => hFG _)
  -- Layer 2: integrate out t2
  let F2 : (ℝ × ℝ) × ℝ → ℂ := fun q => ∫ t3 in (0 : ℝ)..1, F3 ((q.1.1, q.1.2, q.2), t3)
  let G2 : (ℝ × ℝ) × ℝ → ℝ := fun q => ∫ t3 in (0 : ℝ)..1, G3 ((q.1.1, q.1.2, q.2), t3)
  have hF2m : StronglyMeasurable F2 :=
    hI3F_m.comp_measurable (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hG2m : StronglyMeasurable G2 :=
    hI3G_m.comp_measurable (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨hI2F_m, hI2F_bd⟩ := min_stronglyMeasurable_intervalIntegral_01 hF2m hB (fun x t => hI3F_bd _)
  obtain ⟨hI2G_m, hI2G_bd⟩ := min_stronglyMeasurable_intervalIntegral_01 hG2m hB (fun x t => hI3G_bd _)
  have hI2_le : ∀ x : ℝ × ℝ,
      ‖∫ t2 in (0 : ℝ)..1, F2 (x, t2)‖ ≤ ∫ t2 in (0 : ℝ)..1, G2 (x, t2) := by
    intro x
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t2 => F2 (x, t2)) zero_le_one
    have hfm_x : StronglyMeasurable (fun t2 => ‖F2 (x, t2)‖) :=
      (hF2m.comp_measurable (measurable_const.prodMk measurable_id)).norm
    have hgm_x : StronglyMeasurable (fun t2 => G2 (x, t2)) :=
      hG2m.comp_measurable (measurable_const.prodMk measurable_id)
    have hiF : IntervalIntegrable (fun t2 => ‖F2 (x, t2)‖) volume 0 1 :=
      min_intervalIntegrable_of_stronglyMeasurable_bounded hfm_x (fun t => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hI3F_bd _)
    have hiG : IntervalIntegrable (fun t2 => G2 (x, t2)) volume 0 1 :=
      min_intervalIntegrable_of_stronglyMeasurable_bounded hgm_x (fun t => hI3G_bd _)
    exact h1.trans (intervalIntegral.integral_mono_on zero_le_one hiF hiG fun t _ => hI3_le _)
  -- Layer 1: integrate out t1
  let F1 : ℝ × ℝ → ℂ := fun q => ∫ t2 in (0 : ℝ)..1, F2 ((q.1, q.2), t2)
  let G1 : ℝ × ℝ → ℝ := fun q => ∫ t2 in (0 : ℝ)..1, G2 ((q.1, q.2), t2)
  have hF1m : StronglyMeasurable F1 :=
    hI2F_m.comp_measurable (measurable_fst.prodMk measurable_snd)
  have hG1m : StronglyMeasurable G1 :=
    hI2G_m.comp_measurable (measurable_fst.prodMk measurable_snd)
  obtain ⟨hI1F_m, hI1F_bd⟩ := min_stronglyMeasurable_intervalIntegral_01 hF1m hB (fun x t => hI2F_bd _)
  obtain ⟨hI1G_m, hI1G_bd⟩ := min_stronglyMeasurable_intervalIntegral_01 hG1m hB (fun x t => hI2G_bd _)
  have hI1_le : ∀ t0 : ℝ,
      ‖∫ t1 in (0 : ℝ)..1, F1 (t0, t1)‖ ≤ ∫ t1 in (0 : ℝ)..1, G1 (t0, t1) := by
    intro t0
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t1 => F1 (t0, t1)) zero_le_one
    have hfm_x : StronglyMeasurable (fun t1 => ‖F1 (t0, t1)‖) :=
      (hF1m.comp_measurable (measurable_const.prodMk measurable_id)).norm
    have hgm_x : StronglyMeasurable (fun t1 => G1 (t0, t1)) :=
      hG1m.comp_measurable (measurable_const.prodMk measurable_id)
    have hiF : IntervalIntegrable (fun t1 => ‖F1 (t0, t1)‖) volume 0 1 :=
      min_intervalIntegrable_of_stronglyMeasurable_bounded hfm_x (fun t => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hI2F_bd _)
    have hiG : IntervalIntegrable (fun t1 => G1 (t0, t1)) volume 0 1 :=
      min_intervalIntegrable_of_stronglyMeasurable_bounded hgm_x (fun t => hI2G_bd _)
    exact h1.trans (intervalIntegral.integral_mono_on zero_le_one hiF hiG fun t _ => hI2_le _)
  -- Layer 0: integrate out t0
  have h0 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun t0 => ∫ t1 in (0 : ℝ)..1, F1 (t0, t1)) zero_le_one
  have hiF0 : IntervalIntegrable (fun t0 => ‖∫ t1 in (0 : ℝ)..1, F1 (t0, t1)‖) volume 0 1 :=
    min_intervalIntegrable_of_stronglyMeasurable_bounded hI1F_m.norm (fun t0 => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hI1F_bd t0)
  have hiG0 : IntervalIntegrable (fun t0 => ∫ t1 in (0 : ℝ)..1, G1 (t0, t1)) volume 0 1 :=
    min_intervalIntegrable_of_stronglyMeasurable_bounded hI1G_m hI1G_bd
  exact h0.trans (intervalIntegral.integral_mono_on zero_le_one hiF0 hiG0 fun t0 _ => hI1_le t0)

/-! ### Section 4: Main Exported Minor-Arcs Theorem -/

open scoped Classical in
/-- Uniform minor-arcs upper bound on the 4-torus for Mitsui's ternary Goldbach theorem in `Cyc5`. -/
theorem minor_arcs_upper_bound :
    ∃ C_min : ℝ, 0 < C_min ∧ ∃ N_min : ℕ, 10 ^ 8 ≤ N_min ∧
      ∀ z : Cyc5, IsPrimary z → N_min ≤ cyc5Norm z →
        ‖∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z) then 0
          else (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z‖ ≤
        C_min * (cyc5Norm z : ℝ) ^ 2 / Real.log (cyc5Norm z : ℝ) := by
  obtain ⟨N0, hN0_108, hN0⟩ := min_exists_largeN
  refine ⟨4 * 10 ^ 19, by norm_num, N0, hN0_108, fun z hz hNz => ?_⟩
  have hL : MinLargeN z := hN0 z hNz
  have hL18 : 18 ≤ Real.log (cyc5Norm z : ℝ) := min_log_ge_18 hL.1
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith
  let M : ℝ := 4 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4
  have hMpos : 0 ≤ M := by positivity
  let F : ℝ × ℝ × ℝ × ℝ → ℂ := fun p =>
    if p ∈ majorUnion (circleQ z) (circleDelta z) then 0
    else (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 * e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z
  let G : ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    M * ‖primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2‖ ^ 2
  have hFm : StronglyMeasurable F := by
    have hcont_body : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3 *
          e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z) := by
      have h1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (primeExpSum z p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 3) :=
        (continuous_primeExpSum z).pow 3
      have h2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => e4 (-p.1) (-p.2.1) (-p.2.2.1) (-p.2.2.2) z) := by
        unfold e4 e1; fun_prop
      exact h1.mul h2
    exact StronglyMeasurable.ite (min_measurableSet_majorUnion (circleQ z) (circleDelta z))
      stronglyMeasurable_const hcont_body.stronglyMeasurable
  have hGm : StronglyMeasurable G :=
    (continuous_const.mul ((continuous_primeExpSum z).norm.pow 2)).stronglyMeasurable
  have hFG : ∀ p : ℝ × ℝ × ℝ × ℝ, ‖F p‖ ≤ G p := by
    intro p
    simp only [F, G]
    split_ifs with hp
    · rw [norm_zero]; exact mul_nonneg hMpos (sq_nonneg _)
    · rw [norm_mul, norm_pow, norm_e4, mul_one, pow_succ']
      have hsup := min_primeExpSum_minor_bound hz hL hp
      exact mul_le_mul_of_nonneg_right hsup (sq_nonneg _)
  -- Global uniform bound B on G
  let S_triv : ℝ := ((primeBox z).card : ℝ) * Real.log (cyc5Norm z : ℝ)
  let B : ℝ := M * S_triv ^ 2
  have hB : 0 ≤ B := by positivity
  have hGB : ∀ p : ℝ × ℝ × ℝ × ℝ, G p ≤ B := by
    intro p
    simp only [G, B]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hMpos
    unfold primeExpSum
    calc ‖∑ x ∈ primeBox z, ((cLambda x : ℝ) : ℂ) * e4 p.1 p.2.1 p.2.2.1 p.2.2.2 x‖
        ≤ ∑ x ∈ primeBox z, ‖((cLambda x : ℝ) : ℂ) * e4 p.1 p.2.1 p.2.2.1 p.2.2.2 x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ primeBox z, Real.log (cyc5Norm z : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x), norm_e4, mul_one]
          have hx0 := ne_zero_of_mem_primeBox hz hL.1 hx
          have hxN := (cyc5Norm_bounds_of_mem_primeBox hz hL.1 hx).2
          exact (cLambda_le_log_cyc5Norm x).trans
            (Real.log_le_log (by exact_mod_cast cyc5Norm_pos hx0) (by exact_mod_cast hxN))
      _ = S_triv := by simp [S_triv, Finset.sum_const, nsmul_eq_mul]
  have hint_le := min_norm_iterated_integral4_le hFm hGm hB hFG hGB
  have hpull : (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        G (t0, t1, t2, t3)) =
      M * (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
        ‖primeExpSum z t0 t1 t2 t3‖ ^ 2) := by
    simp only [G, intervalIntegral.integral_const_mul]
  have hpars := parseval_primeExpSum_le hz hL.1
  have hfinal : M * ((cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 2) ≤
      4 * 10 ^ 19 * (cyc5Norm z : ℝ) ^ 2 / Real.log (cyc5Norm z : ℝ) := by
    simp only [M]
    have heq : 4 * 10 ^ 19 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 *
        ((cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 2) =
        4 * 10 ^ 19 * (cyc5Norm z : ℝ) ^ 2 / (Real.log (cyc5Norm z : ℝ)) ^ 2 := by
      field_simp [hLpos.ne']
    rw [heq]
    have hLle : Real.log (cyc5Norm z : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hLpos hLle
  calc ‖∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          if (t0, t1, t2, t3) ∈ majorUnion (circleQ z) (circleDelta z) then 0
          else (primeExpSum z t0 t1 t2 t3) ^ 3 * e4 (-t0) (-t1) (-t2) (-t3) z‖
      ≤ ∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          G (t0, t1, t2, t3) := hint_le
    _ = M * (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
          ‖primeExpSum z t0 t1 t2 t3‖ ^ 2) := hpull
    _ ≤ M * ((cyc5Norm z : ℝ) * (Real.log (cyc5Norm z : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hpars hMpos
    _ ≤ 4 * 10 ^ 19 * (cyc5Norm z : ℝ) ^ 2 / Real.log (cyc5Norm z : ℝ) := hfinal

end Cyc5Mitsui
