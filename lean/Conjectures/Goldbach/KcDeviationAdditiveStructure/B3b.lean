import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3a

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter ArithmeticFunction DirichletCharacter
open scoped BigOperators Topology Interval Classical

/-! ### Reusable algebraic, sum, integral, and bump helpers for B3 -/

set_option maxHeartbeats 4000000 in
lemma b3_ZChar_l2_bound :
    ∃ CZ : ℝ, 0 < CZ ∧ ∀ (N ξ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      9 ≤ N → (q : ℝ) ≤ N → 0 < ξ → ξ ≤ 1 / 2 →
      (∫ u : ℝ in (-ξ)..ξ, ‖ZChar χ (wLap N u)‖ ^ 2) ≤ CZ * N * ξ * (LVal N) ^ 2 := by
  obtain ⟨Kz, hKz, hSlice⟩ := zeroSlice_bound
  obtain ⟨CK, cK, hCK, hcK, hKer⟩ := crossKernel_bound
  let S_int : ℝ := ∑' d : ℤ, (1 : ℝ) / (1 + (d : ℝ) ^ 2)
  have hS_nn : 0 ≤ S_int := tsum_nonneg fun _ => by positivity
  let C_opp : ℝ := 2 * Real.sqrt (2 * Real.pi) * Real.exp (Real.pi / 2) * Kz * 3 *
    (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2))
  let C_cent : ℝ := 2 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 7) * Kz * 3 *
    (1 + 4 / (1 / 7)) ^ 2 * (1 + 2 / (1 / 7))
  let C_same : ℝ := 6 * Real.pi * CK * S_int * (6 * Kz) ^ 2 * (1 + 2 / cK) ^ 2 * (1 + 1 / cK)
  let C0 : ℝ := max (C_cent ^ 2) (4 * C_opp ^ 2 + 4 * C_same) + 1
  refine ⟨6 * C0, by dsimp [C0]; positivity, ?_⟩
  intro N ξ q _ χ hN hqN hξ0 hξhalf
  have hN0 : 0 < N := by linarith
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hL_nn : 0 ≤ LVal N := le_trans (by norm_num) (b3_LVal_ge_two hN)
  have hZ_cont_fn : Continuous (fun u : ℝ => ZChar χ (wLap N u)) := b3_ZChar_continuous χ hN0
  have hZ_cont : Continuous (fun u : ℝ => ‖ZChar χ (wLap N u)‖ ^ 2) := (hZ_cont_fn.norm).pow 2
  have honesided_exp_sum : ∀ (c_dec : ℝ) (_hc_dec : 0 < c_dec) (z : ℂ) (_hz : 0 < z.re)
      (S : Set ℤ) (hdec : ∀ k ∈ S, ∀ ρ ∈ zeroSlice χ k,
        ‖GoldbachDensity.gammaKernel z ρ‖ ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp (-c_dec * |ρ.im|)),
      (∑' k : ℤ, if k ∈ S then ‖zeroSliceSum χ z k‖ else 0) ≤
        2 * Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp c_dec * Kz *
          3 * (1 + 4 / c_dec) ^ 2 * (1 + 2 / c_dec) * LVal N := by
    intro c_dec hc_dec z _hz S hdec
    let A_c : ℝ := Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp c_dec * Kz * 3 * LVal N
    have hA_nn : 0 ≤ A_c := by dsimp [A_c]; positivity
    have hk_bd : ∀ k : ℤ,
        (if k ∈ S then ‖zeroSliceSum χ z k‖ else 0) ≤
          A_c * ((1 + |(k : ℝ)|) * Real.exp (-c_dec * |(k : ℝ)|)) := by
      intro k
      split_ifs with hkS
      · obtain ⟨hfin, hcnt⟩ := hSlice q χ k
        rw [b3_zeroSliceSum_eq_finset χ z k hfin]
        let Mk := Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp c_dec * Real.exp (-c_dec * |(k : ℝ)|)
        have hstep : ‖∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
            GoldbachDensity.gammaKernel z ρ‖ ≤
            (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) * Mk := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum; intro ρ hρ
          have hmem := hfin.mem_toFinset.mp hρ
          have him_lb : |(k : ℝ)| - 1 ≤ |ρ.im| := by
            have h1 : |ρ.im - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.2.2.1], by linarith [hmem.2.2.2.1]⟩
            have h2 : |(k : ℝ)| - |ρ.im| ≤ |(k : ℝ) - ρ.im| := abs_sub_abs_le_abs_sub _ _
            rw [abs_sub_comm] at h2; linarith
          have hexp : Real.exp (-c_dec * |ρ.im|) ≤ Real.exp c_dec * Real.exp (-c_dec * |(k : ℝ)|) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hc_dec, him_lb]
          rw [norm_mul, Complex.norm_natCast]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc
            ‖GoldbachDensity.gammaKernel z ρ‖
                ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * Real.exp (-c_dec * |ρ.im|) := hdec k hkS ρ hmem
            _ ≤ Real.sqrt (2 * Real.pi) * ‖z‖ ^ (-(1 / 2) : ℝ) * (Real.exp c_dec * Real.exp (-c_dec * |(k : ℝ)|)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = Mk := by dsimp [Mk]; ring
        refine hstep.trans ?_
        rw [b3_zeroSliceCount_eq_finset χ k hfin]
        have hlog := b3_log_shift_bound hN hqN le_rfl (by linarith) (abs_nonneg (k : ℝ))
        rw [div_one] at hlog
        calc
          (∑ᶠ ρ : ℂ, (zeroSlice χ k).indicator (fun ρ => (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ρ) * Mk
              ≤ (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) * Mk :=
                mul_le_mul_of_nonneg_right hcnt (by dsimp [Mk]; positivity)
          _ ≤ (Kz * (3 * (1 + |(k : ℝ)|) * LVal N)) * Mk := by gcongr
          _ = A_c * ((1 + |(k : ℝ)|) * Real.exp (-c_dec * |(k : ℝ)|)) := by dsimp [A_c, Mk]; ring
      · exact mul_nonneg hA_nn (by positivity)
    have hnat_bd := b3_geom_weighted_sum (c := c_dec / 2) (T := 1) (half_pos hc_dec) le_rfl
    have h1nat : ∀ n : ℕ, (1 + (n : ℝ)) * Real.exp (-c_dec * (n : ℝ)) ≤
        (1 + (n : ℝ) / 1) ^ 2 * Real.exp (-2 * (c_dec / 2) * (n : ℝ) / 1) := by
      intro n
      have h1 : 1 + (n : ℝ) ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have he : -2 * (c_dec / 2) * (n : ℝ) / 1 = -c_dec * (n : ℝ) := by ring
      rw [div_one, he]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hsum_nat : Summable (fun n : ℕ => (1 + (n : ℝ)) * Real.exp (-c_dec * (n : ℝ))) :=
      hnat_bd.1.of_nonneg_of_le (fun _ => by positivity) h1nat
    have htsum_nat : (∑' n : ℕ, (1 + (n : ℝ)) * Real.exp (-c_dec * (n : ℝ))) ≤
        (1 + 4 / c_dec) ^ 2 * (1 + 2 / c_dec) := by
      have h1 := (hsum_nat.tsum_le_tsum h1nat hnat_bd.1).trans hnat_bd.2
      refine h1.trans_eq ?_
      have hc2 : 2 / (c_dec / 2) = 4 / c_dec := by field_simp [hc_dec.ne']; ring
      have hc1 : 1 / (c_dec / 2) = 2 / c_dec := by field_simp [hc_dec.ne']
      rw [hc2, hc1]
    have hsum_int : Summable (fun k : ℤ => (1 + |(k : ℝ)|) * Real.exp (-c_dec * |(k : ℝ)|)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hsum_nat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
        hsum_nat.congr fun n => by simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩
    have htsum_int : (∑' k : ℤ, (1 + |(k : ℝ)|) * Real.exp (-c_dec * |(k : ℝ)|)) ≤
        2 * ((1 + 4 / c_dec) ^ 2 * (1 + 2 / c_dec)) := by
      rw [b3_tsum_int_split hsum_int]
      have hpos_eq : (∑' n : ℕ, (1 + |((n : ℤ) : ℝ)|) * Real.exp (-c_dec * |((n : ℤ) : ℝ)|)) =
          ∑' n : ℕ, (1 + (n : ℝ)) * Real.exp (-c_dec * (n : ℝ)) := by
        apply tsum_congr; intro n; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have hneg_le : (∑' n : ℕ, (1 + |((-(n + 1 : ℕ) : ℤ) : ℝ)|) * Real.exp (-c_dec * |((-(n + 1 : ℕ) : ℤ) : ℝ)|)) ≤
          ∑' n : ℕ, (1 + (n : ℝ)) * Real.exp (-c_dec * (n : ℝ)) := by
        have heq1 : (∑' n : ℕ, (1 + |((-(n + 1 : ℕ) : ℤ) : ℝ)|) * Real.exp (-c_dec * |((-(n + 1 : ℕ) : ℤ) : ℝ)|)) =
            ∑' n : ℕ, (1 + ((n + 1 : ℕ) : ℝ)) * Real.exp (-c_dec * ((n + 1 : ℕ) : ℝ)) := by
          apply tsum_congr; intro n
          have habs : |((-(n + 1 : ℕ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
            push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
          rw [habs]
        rw [heq1]
        have h0 := hsum_nat.tsum_eq_zero_add
        have h0nn : (0 : ℝ) ≤ (1 + ((0 : ℕ) : ℝ)) * Real.exp (-c_dec * ((0 : ℕ) : ℝ)) := by positivity
        linarith
      linarith
    have hsum_lhs : Summable (fun k : ℤ => if k ∈ S then ‖zeroSliceSum χ z k‖ else 0) :=
      (hsum_int.mul_left A_c).of_nonneg_of_le (fun k => by split_ifs <;> positivity) hk_bd
    have hmain := hsum_lhs.tsum_le_tsum hk_bd (hsum_int.mul_left A_c)
    rw [tsum_mul_left] at hmain
    calc
      (∑' k : ℤ, if k ∈ S then ‖zeroSliceSum χ z k‖ else 0)
          ≤ A_c * (2 * ((1 + 4 / c_dec) ^ 2 * (1 + 2 / c_dec))) :=
            hmain.trans (mul_le_mul_of_nonneg_left htsum_int hA_nn)
      _ = _ := by dsimp [A_c]; ring
  refine b3_dyadic_cover_bound (N := N) (ξ := ξ) (C := C0) hN hξ0 hξhalf (by dsimp [C0]; positivity)
    (fun u => ‖ZChar χ (wLap N u)‖ ^ 2) (fun _ => sq_nonneg _) hZ_cont ?_ ?_
  · -- Central region |u| ≤ N⁻¹
    intro u hu
    have hang := b3_wLap_angle_central hN0 hu
    have hz_pos : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
    have hpow_le : ‖wLap N u‖ ^ (-(1 / 2) : ℝ) ≤ Real.sqrt N := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      have h1 : (N⁻¹) ^ (1 / 2 : ℝ) ≤ ‖wLap N u‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (inv_pos.mpr hN0).le hang.1 (by norm_num)
      refine (inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hN0) _) h1).trans_eq ?_
      rw [Real.inv_rpow hN0.le, inv_inv]
    have hZ_bd : ‖ZChar χ (wLap N u)‖ ≤ C_cent * Real.sqrt N * LVal N := by
      have h1 : ‖ZChar χ (wLap N u)‖ ≤ ∑' k : ℤ, ‖zeroSliceSum χ (wLap N u) k‖ :=
        norm_tsum_le_tsum_norm (ZChar_summable χ hz_pos)
      have h2 := honesided_exp_sum (1 / 7) (by norm_num) (wLap N u) hz_pos Set.univ (fun k _ ρ hρ => by
        have hreρ := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hρ.1 hρ.2.2.2.2
        have hgm := GoldbachDensity.gamma_half_mellin_decay hreρ hz_pos
        have hexp : Real.exp (-((wLap N u).re / ‖wLap N u‖) * |ρ.im|) ≤ Real.exp (-(1 / 7) * |ρ.im|) :=
          Real.exp_le_exp.mpr (by nlinarith [hang.2, abs_nonneg ρ.im])
        have hgm' : ‖GoldbachDensity.gammaKernel (wLap N u) ρ‖ ≤
            Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) *
              Real.exp (-((wLap N u).re / ‖wLap N u‖) * |ρ.im|) := by
          simpa only [GoldbachDensity.gammaKernel] using hgm
        exact hgm'.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
      simp only [Set.mem_univ, ite_true] at h2
      calc
        ‖ZChar χ (wLap N u)‖ ≤ ∑' k : ℤ, ‖zeroSliceSum χ (wLap N u) k‖ := h1
        _ ≤ 2 * Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (1 / 7) * Kz *
              3 * (1 + 4 / (1 / 7)) ^ 2 * (1 + 2 / (1 / 7)) * LVal N := h2
        _ ≤ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp (1 / 7) * Kz *
              3 * (1 + 4 / (1 / 7)) ^ 2 * (1 + 2 / (1 / 7)) * LVal N := by gcongr
        _ = C_cent * Real.sqrt N * LVal N := by dsimp [C_cent]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hZ_bd 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le] at hsq
    have hC0 : C_cent ^ 2 ≤ C0 := le_trans (le_max_left _ _) (by dsimp [C0]; linarith)
    have hNL : 0 ≤ N * (LVal N) ^ 2 := by positivity
    calc
      ‖ZChar χ (wLap N u)‖ ^ 2 ≤ C_cent ^ 2 * N * (LVal N) ^ 2 := by linarith
      _ ≤ C0 * N * (LVal N) ^ 2 := by nlinarith
  · -- Dyadic band U ∈ [N⁻¹, 1/2]
    intro U hU_lo hU_hi
    have hU0 : 0 < U := lt_of_lt_of_le (inv_pos.mpr hN0) hU_lo
    let T : ℝ := N * U
    have hTU : T = N * U := rfl
    have hT : 1 ≤ T := by
      have := mul_le_mul_of_nonneg_left hU_lo hN0.le
      rwa [mul_inv_cancel₀ hN0.ne'] at this
    have hTN : T ≤ N := by dsimp [T]; nlinarith
    have hT0 : 0 < T := by linarith
    let Zpos : ℂ → ℂ := fun z => ∑' k : ℤ, if (0 : ℤ) ≤ k then zeroSliceSum χ z k else 0
    let Zneg : ℂ → ℂ := fun z => ∑' k : ℤ, if k < (0 : ℤ) then zeroSliceSum χ z k else 0
    have hZ_split : ∀ z : ℂ, 0 < z.re → ZChar χ z = Zpos z + Zneg z := by
      intro z hz
      have hs1 : Summable (fun k : ℤ => if (0 : ℤ) ≤ k then zeroSliceSum χ z k else 0) :=
        ((ZChar_summable χ hz).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp)).of_norm
      have hs2 : Summable (fun k : ℤ => if k < (0 : ℤ) then zeroSliceSum χ z k else 0) :=
        ((ZChar_summable χ hz).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp)).of_norm
      dsimp only [ZChar, Zpos, Zneg]
      rw [← hs1.tsum_add hs2]
      apply tsum_congr; intro k
      by_cases hk : (0 : ℤ) ≤ k
      · simp [hk, not_lt.mpr hk]
      · have hk' : k < 0 := not_le.mp hk; simp [hk, hk']
    have hZpos_cont : Continuous (fun u : ℝ => Zpos (wLap N u)) := by
      rw [continuous_iff_continuousAt]; intro u0
      have hball : Set.Icc (u0 - 1) (u0 + 1) ∈ 𝓝 u0 := Icc_mem_nhds (by linarith) (by linarith)
      have hdom := b3_zeroSlice_local_dom χ hN0 (show (0 : ℝ) ≤ |u0| + 1 by positivity) (hSlice q χ)
      have hcont_k : ∀ k : ℤ, ContinuousOn (fun u : ℝ => if (0 : ℤ) ≤ k then zeroSliceSum χ (wLap N u) k else 0)
          (Set.Icc (u0 - 1) (u0 + 1)) := fun k => by
        by_cases hk : (0 : ℤ) ≤ k
        · simp only [hk, ite_true]; exact (b3_zeroSliceSum_continuous χ hN0 k (hSlice q χ k).1).continuousOn
        · simp only [hk, ite_false]; exact continuousOn_const
      refine (continuousOn_tsum hcont_k hdom.2 fun k u hu => ?_).continuousAt hball
      by_cases hk : (0 : ℤ) ≤ k
      · simp only [hk, ite_true]
        exact hdom.1 k u (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le u0], by linarith [hu.2, le_abs_self u0]⟩)
      · simp only [hk, ite_false, norm_zero]
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
        exact mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg hKz.le (Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])))) (Real.exp_pos _).le
    have hZneg_cont : Continuous (fun u : ℝ => Zneg (wLap N u)) := by
      rw [continuous_iff_continuousAt]; intro u0
      have hball : Set.Icc (u0 - 1) (u0 + 1) ∈ 𝓝 u0 := Icc_mem_nhds (by linarith) (by linarith)
      have hdom := b3_zeroSlice_local_dom χ hN0 (show (0 : ℝ) ≤ |u0| + 1 by positivity) (hSlice q χ)
      have hcont_k : ∀ k : ℤ, ContinuousOn (fun u : ℝ => if k < (0 : ℤ) then zeroSliceSum χ (wLap N u) k else 0)
          (Set.Icc (u0 - 1) (u0 + 1)) := fun k => by
        by_cases hk : k < (0 : ℤ)
        · simp only [hk, ite_true]; exact (b3_zeroSliceSum_continuous χ hN0 k (hSlice q χ k).1).continuousOn
        · simp only [hk, ite_false]; exact continuousOn_const
      refine (continuousOn_tsum hcont_k hdom.2 fun k u hu => ?_).continuousAt hball
      by_cases hk : k < (0 : ℤ)
      · simp only [hk, ite_true]
        exact hdom.1 k u (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le u0], by linarith [hu.2, le_abs_self u0]⟩)
      · simp only [hk, ite_false, norm_zero]
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
        exact mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg hKz.le (Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])))) (Real.exp_pos _).le
    have hrpow_half_sq : ((2 * Real.pi * U) ^ (-(1 / 2) : ℝ)) ^ 2 = (2 * Real.pi * U)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    -- Opposite-sign half on [U, 2U]: Zpos
    have h_opp_pos : (∫ u in U..(2 * U), ‖Zpos (wLap N u)‖ ^ 2) ≤ C_opp ^ 2 * T * (LVal N) ^ 2 := by
      have hpt : ∀ u ∈ Set.Icc U (2 * U), ‖Zpos (wLap N u)‖ ^ 2 ≤ C_opp ^ 2 * (2 * Real.pi * U)⁻¹ * (LVal N) ^ 2 := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hU0 hu.1
        have hz_pos : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
        have harg_neg : (wLap N u).arg < 0 := by
          rw [Complex.arg_neg_iff, b3_wLap_im]; nlinarith [Real.pi_pos]
        have hnorm_ge : 2 * Real.pi * U ≤ ‖wLap N u‖ := by
          have h1 : |-(2 * Real.pi * u)| ≤ ‖wLap N u‖ := by
            rw [← b3_wLap_im]; exact Complex.abs_im_le_norm (wLap N u)
          rw [abs_neg, abs_of_pos (by positivity)] at h1; nlinarith [hu.1, Real.pi_pos]
        have hpow_le : ‖wLap N u‖ ^ (-(1 / 2) : ℝ) ≤ (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hnorm_ge (by norm_num))
        have h1 : ‖Zpos (wLap N u)‖ ≤ ∑' k : ℤ, if (0 : ℤ) ≤ k then ‖zeroSliceSum χ (wLap N u) k‖ else 0 := by
          have hs : Summable (fun k : ℤ => ‖if (0 : ℤ) ≤ k then zeroSliceSum χ (wLap N u) k else 0‖) :=
            (ZChar_summable χ hz_pos).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp)
          refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
          apply tsum_congr; intro k; split_ifs <;> simp
        have h2 := honesided_exp_sum (Real.pi / 2) (by positivity) (wLap N u) hz_pos {k : ℤ | 0 ≤ k} (fun k hk ρ hρ => by
          have hreρ := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hρ.1 hρ.2.2.2.2
          have him_nn : 0 ≤ ρ.im := by
            have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith [hρ.2.2.1]
          have hρ_eq : ρ = (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I) := by
            apply Complex.ext <;> simp [hreρ]
          have hcp : ‖(wLap N u) ^ (-ρ)‖ ≤ ‖wLap N u‖ ^ (-(1 / 2) : ℝ) := by
            rw [hρ_eq]
            exact b3_cpow_norm_opp hz_pos (mul_nonpos_of_nonneg_of_nonpos him_nn harg_neg.le)
          have hgam := GoldbachDensity.gamma_half_decay hreρ
          rw [GoldbachDensity.gammaKernel, norm_mul]
          calc
            ‖Complex.Gamma ρ‖ * ‖(wLap N u) ^ (-ρ)‖
                ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |ρ.im| / 2)) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) :=
                  mul_le_mul hgam hcp (norm_nonneg _) (by positivity)
            _ = Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (-(Real.pi / 2) * |ρ.im|) := by
                  rw [show -Real.pi * |ρ.im| / 2 = -(Real.pi / 2) * |ρ.im| by ring]; ring)
        have h2' : (∑' k : ℤ, if (0 : ℤ) ≤ k then ‖zeroSliceSum χ (wLap N u) k‖ else 0) ≤
            2 * Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi / 2) * Kz *
              3 * (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2)) * LVal N := by
          refine le_of_eq_of_le ?_ h2
          apply tsum_congr; intro k; by_cases hk : (0 : ℤ) ≤ k <;> simp [hk]
        have h3 : ‖Zpos (wLap N u)‖ ≤ C_opp * (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) * LVal N := by
          calc
            ‖Zpos (wLap N u)‖ ≤ ∑' k : ℤ, if (0 : ℤ) ≤ k then ‖zeroSliceSum χ (wLap N u) k‖ else 0 := h1
            _ ≤ 2 * Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi / 2) * Kz *
                  3 * (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2)) * LVal N := h2'
            _ ≤ 2 * Real.sqrt (2 * Real.pi) * (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi / 2) * Kz *
                  3 * (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2)) * LVal N := by gcongr
            _ = C_opp * (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) * LVal N := by dsimp [C_opp]; ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
        rw [mul_pow, mul_pow, hrpow_half_sq] at hsq
        exact hsq
      have hZpos_sq_c : Continuous (fun u : ℝ => ‖Zpos (wLap N u)‖ ^ 2) := (hZpos_cont.norm).pow 2
      have hmono := intervalIntegral.integral_mono_on (by linarith : U ≤ 2 * U)
        (hZpos_sq_c.intervalIntegrable U (2 * U) (μ := volume)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (2 * U - U) * (C_opp ^ 2 * (2 * Real.pi * U)⁻¹ * (LVal N) ^ 2) =
          (2 * Real.pi)⁻¹ * C_opp ^ 2 * (LVal N) ^ 2 := by
        field_simp [hU0.ne', Real.pi_pos.ne']; ring
      rw [hcalc] at hmono
      have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have hnn : 0 ≤ C_opp ^ 2 * (LVal N) ^ 2 := by positivity
      nlinarith
    -- Opposite-sign half on [-2U, -U]: Zneg
    have h_opp_neg : (∫ u in (-(2 * U))..(-U), ‖Zneg (wLap N u)‖ ^ 2) ≤ C_opp ^ 2 * T * (LVal N) ^ 2 := by
      have hpt : ∀ u ∈ Set.Icc (-(2 * U)) (-U), ‖Zneg (wLap N u)‖ ^ 2 ≤ C_opp ^ 2 * (2 * Real.pi * U)⁻¹ * (LVal N) ^ 2 := by
        intro u hu
        have hu0 : u < 0 := lt_of_le_of_lt hu.2 (neg_lt_zero.mpr hU0)
        have hz_pos : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
        have harg_nn : 0 ≤ (wLap N u).arg := by
          rw [Complex.arg_nonneg_iff, b3_wLap_im]; nlinarith [Real.pi_pos]
        have hnorm_ge : 2 * Real.pi * U ≤ ‖wLap N u‖ := by
          have h1 : |-(2 * Real.pi * u)| ≤ ‖wLap N u‖ := by
            rw [← b3_wLap_im]; exact Complex.abs_im_le_norm (wLap N u)
          rw [abs_of_pos (by nlinarith [Real.pi_pos])] at h1; nlinarith [hu.2, Real.pi_pos]
        have hpow_le : ‖wLap N u‖ ^ (-(1 / 2) : ℝ) ≤ (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hnorm_ge (by norm_num))
        have h1 : ‖Zneg (wLap N u)‖ ≤ ∑' k : ℤ, if k < (0 : ℤ) then ‖zeroSliceSum χ (wLap N u) k‖ else 0 := by
          have hs : Summable (fun k : ℤ => ‖if k < (0 : ℤ) then zeroSliceSum χ (wLap N u) k else 0‖) :=
            (ZChar_summable χ hz_pos).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp)
          refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
          apply tsum_congr; intro k; split_ifs <;> simp
        have h2 := honesided_exp_sum (Real.pi / 2) (by positivity) (wLap N u) hz_pos {k : ℤ | k < 0} (fun k hk ρ hρ => by
          have hreρ := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hρ.1 hρ.2.2.2.2
          have hk_lt : k < 0 := hk
          have him_np : ρ.im ≤ 0 := by
            have hkR : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
            linarith [hρ.2.2.2.1]
          have hρ_eq : ρ = (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I) := by
            apply Complex.ext <;> simp [hreρ]
          have hcp : ‖(wLap N u) ^ (-ρ)‖ ≤ ‖wLap N u‖ ^ (-(1 / 2) : ℝ) := by
            rw [hρ_eq]
            exact b3_cpow_norm_opp hz_pos (mul_nonpos_of_nonpos_of_nonneg him_np harg_nn)
          have hgam := GoldbachDensity.gamma_half_decay hreρ
          rw [GoldbachDensity.gammaKernel, norm_mul]
          calc
            ‖Complex.Gamma ρ‖ * ‖(wLap N u) ^ (-ρ)‖
                ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |ρ.im| / 2)) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) :=
                  mul_le_mul hgam hcp (norm_nonneg _) (by positivity)
            _ = Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (-(Real.pi / 2) * |ρ.im|) := by
                  rw [show -Real.pi * |ρ.im| / 2 = -(Real.pi / 2) * |ρ.im| by ring]; ring)
        have h2' : (∑' k : ℤ, if k < (0 : ℤ) then ‖zeroSliceSum χ (wLap N u) k‖ else 0) ≤
            2 * Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi / 2) * Kz *
              3 * (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2)) * LVal N := by
          refine le_of_eq_of_le ?_ h2
          apply tsum_congr; intro k; by_cases hk : k < (0 : ℤ) <;> simp [hk]
        have h3 : ‖Zneg (wLap N u)‖ ≤ C_opp * (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) * LVal N := by
          calc
            ‖Zneg (wLap N u)‖ ≤ ∑' k : ℤ, if k < (0 : ℤ) then ‖zeroSliceSum χ (wLap N u) k‖ else 0 := h1
            _ ≤ 2 * Real.sqrt (2 * Real.pi) * ‖wLap N u‖ ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi / 2) * Kz *
                  3 * (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2)) * LVal N := h2'
            _ ≤ 2 * Real.sqrt (2 * Real.pi) * (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi / 2) * Kz *
                  3 * (1 + 4 / (Real.pi / 2)) ^ 2 * (1 + 2 / (Real.pi / 2)) * LVal N := by gcongr
            _ = C_opp * (2 * Real.pi * U) ^ (-(1 / 2) : ℝ) * LVal N := by dsimp [C_opp]; ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
        rw [mul_pow, mul_pow, hrpow_half_sq] at hsq
        exact hsq
      have hZneg_sq_c : Continuous (fun u : ℝ => ‖Zneg (wLap N u)‖ ^ 2) := (hZneg_cont.norm).pow 2
      have hmono := intervalIntegral.integral_mono_on (by linarith : -(2 * U) ≤ -U)
        (hZneg_sq_c.intervalIntegrable (-(2 * U)) (-U) (μ := volume)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (-U - -(2 * U)) * (C_opp ^ 2 * (2 * Real.pi * U)⁻¹ * (LVal N) ^ 2) =
          (2 * Real.pi)⁻¹ * C_opp ^ 2 * (LVal N) ^ 2 := by
        field_simp [hU0.ne', Real.pi_pos.ne']; ring
      rw [hcalc] at hmono
      have h2pi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have hnn : 0 ≤ C_opp ^ 2 * (LVal N) ^ 2 := by positivity
      nlinarith
    -- Shared bump/weight properties and mWt bound for both same-sign halves
    have hlo_le_hi : Real.log (53 / 100 : ℝ) ≤ Real.log (3 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    obtain ⟨hU_of_cont, hU_of_mem, hwt_nn, hwt_le, hwt_cont⟩ := b3_uOf_and_wt_props hN0 hU0 hTU hT
    let wt : ℝ → ℝ := fun t => kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t)
    let mWt : ℕ → ℝ := fun n => 6 * Kz * (1 + (n : ℝ) / T) * LVal N * Real.exp (-cK * (n : ℝ) / T)
    have hmWt_nn : ∀ n, 0 ≤ mWt n := fun n => by dsimp [mWt]; positivity
    have hmWt_sq_sum : ∀ M : ℕ,
        (∑ n ∈ Finset.range M, (mWt n) ^ 2) ≤
          (6 * Kz) ^ 2 * (1 + 2 / cK) ^ 2 * (1 + 1 / cK) * T * (LVal N) ^ 2 := by
      intro M
      have hgm := b3_geom_weighted_sum hcK hT
      have hterm_eq : ∀ n : ℕ, (mWt n) ^ 2 =
          ((6 * Kz * LVal N) ^ 2) * ((1 + (n : ℝ) / T) ^ 2 * Real.exp (-2 * cK * (n : ℝ) / T)) := by
        intro n; dsimp [mWt]
        have he : (Real.exp (-cK * (n : ℝ) / T)) ^ 2 = Real.exp (-2 * cK * (n : ℝ) / T) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc
          (6 * Kz * (1 + (n : ℝ) / T) * LVal N * Real.exp (-cK * (n : ℝ) / T)) ^ 2
              = (6 * Kz * LVal N) ^ 2 * ((1 + (n : ℝ) / T) ^ 2 * (Real.exp (-cK * (n : ℝ) / T)) ^ 2) := by ring
          _ = _ := by rw [he]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      have hsum_le := (hgm.1.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)).trans hgm.2
      have h1Tc : 1 + T / cK ≤ (1 + 1 / cK) * T := by
        have : (1 + 1 / cK) * T = T + T / cK := by ring
        linarith
      calc
        (6 * Kz * LVal N) ^ 2 * ∑ n ∈ Finset.range M, (1 + (n : ℝ) / T) ^ 2 * Real.exp (-2 * cK * (n : ℝ) / T)
            ≤ (6 * Kz * LVal N) ^ 2 * ((1 + 2 / cK) ^ 2 * (1 + T / cK)) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ ≤ (6 * Kz * LVal N) ^ 2 * ((1 + 2 / cK) ^ 2 * ((1 + 1 / cK) * T)) := by gcongr
        _ = _ := by ring
    -- Same-sign half on [U, 2U]: Zneg
    have h_same_pos : (∫ u in U..(2 * U), ‖Zneg (wLap N u)‖ ^ 2) ≤ C_same * T * (LVal N) ^ 2 := by
      refine (dyadic_u_to_t_bound hU0 hT (fun u => ‖Zneg (wLap N u)‖ ^ 2)
        (fun _ => sq_nonneg _) ((hZneg_cont.norm).pow 2).continuousOn).trans ?_
      let pref : ℕ → ℝ → ℂ := fun M t =>
        ∑ n ∈ Finset.range M, zeroSliceSum χ (wLap N (uOf U T t)) (-(n + 1 : ℕ) : ℤ)
      have hpref_bd : ∀ M : ℕ,
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            wt t * ‖pref M t‖ ^ 2) ≤ C_same * T * (LVal N) ^ 2 := by
        intro M
        have hreal_to_C :
            ((∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2 : ℝ) : ℂ) =
              ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t)) := by
          rw [← intervalIntegral.integral_ofReal]
          apply intervalIntegral.integral_congr
          intro t _
          dsimp only
          rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.mul_conj']
        have hcont_pair : ∀ (ρ1 ρ2 : ℂ),
            IntervalIntegrable (fun t : ℝ =>
              ((wt t : ℝ) : ℂ) *
                (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) * GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ1) *
                 starRingEnd ℂ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ) * GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ2)))
              volume (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)) := by
          intro ρ1 ρ2
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hlo_le_hi]
          have hgam_cont : ∀ ρ : ℂ, ContinuousOn (fun t : ℝ => GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ)
              (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := fun ρ => by
            unfold GoldbachDensity.gammaKernel
            exact continuousOn_const.mul ((b3_wLap_cpow_const_continuous hN0 (-ρ)).comp_continuousOn hU_of_cont)
          exact (Complex.continuous_ofReal.comp_continuousOn hwt_cont).mul
            ((continuousOn_const.mul (hgam_cont ρ1)).mul
              (Complex.continuous_conj.comp_continuousOn (continuousOn_const.mul (hgam_cont ρ2))))
        have hexpand :
            (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t))) =
            ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              ∑ ρ1 ∈ (hSlice q χ (-(n + 1 : ℕ) : ℤ)).1.toFinset,
              ∑ ρ2 ∈ (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.toFinset,
                ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                  starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2)) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) *
                    ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2))) := by
          have hfn : ∀ t : ℝ,
              ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t)) =
                ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
                  ∑ ρ1 ∈ (hSlice q χ (-(n + 1 : ℕ) : ℤ)).1.toFinset,
                  ∑ ρ2 ∈ (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.toFinset,
                    ((wt t : ℝ) : ℂ) *
                      (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) * GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ1) *
                       starRingEnd ℂ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ) * GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ2)) := by
            intro t
            dsimp only [pref]
            rw [map_sum, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            rw [b3_zeroSliceSum_eq_finset χ (wLap N (uOf U T t)) _ (hSlice q χ _).1,
              b3_zeroSliceSum_eq_finset χ (wLap N (uOf U T t)) _ (hSlice q χ _).1,
              map_sum, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ρ1 _
            rw [Finset.mul_sum, Finset.mul_sum]
          simp_rw [hfn]
          rw [b3_intervalIntegral_finset_sum]
          · apply Finset.sum_congr rfl; intro n _
            rw [b3_intervalIntegral_finset_sum]
            · apply Finset.sum_congr rfl; intro m _
              rw [b3_intervalIntegral_finset_sum]
              · apply Finset.sum_congr rfl; intro ρ1 _
                rw [b3_intervalIntegral_finset_sum]
                · apply Finset.sum_congr rfl; intro ρ2 _
                  have heq_in : (fun t : ℝ =>
                      ((wt t : ℝ) : ℂ) *
                        (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) * GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ1) *
                         starRingEnd ℂ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ) * GoldbachDensity.gammaKernel (wLap N (uOf U T t)) ρ2))) =
                      fun t =>
                        (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                          starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                          (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2))) *
                        (((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))) := by
                    funext t; simp only [GoldbachDensity.gammaKernel, map_mul]; ring
                  rw [heq_in, intervalIntegral.integral_const_mul]
                · intro ρ2 _; exact hcont_pair ρ1 ρ2
              · intro ρ1 _; exact b3_intervalIntegrable_sum _ _ fun ρ2 _ => hcont_pair ρ1 ρ2
            · intro m _; exact b3_intervalIntegrable_sum _ _ fun ρ1 _ => b3_intervalIntegrable_sum _ _ fun ρ2 _ => hcont_pair ρ1 ρ2
          · intro n _; exact b3_intervalIntegrable_sum _ _ fun m _ =>
              b3_intervalIntegrable_sum _ _ fun ρ1 _ => b3_intervalIntegrable_sum _ _ fun ρ2 _ => hcont_pair ρ1 ρ2
        have hLHS_nn : 0 ≤ ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2 :=
          intervalIntegral.integral_nonneg hlo_le_hi (fun t ht => mul_nonneg (hwt_nn t ht) (sq_nonneg _))
        have hnorm_eq : (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2) =
            ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t))‖ := by
          rw [← hreal_to_C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nn]
        rw [hnorm_eq, hexpand]
        refine (norm_sum_le _ _).trans ?_
        have hblock : ∀ n ∈ Finset.range M,
            ‖∑ m ∈ Finset.range M,
              ∑ ρ1 ∈ (hSlice q χ (-(n + 1 : ℕ) : ℤ)).1.toFinset,
              ∑ ρ2 ∈ (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.toFinset,
                ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                  starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2)) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) *
                    ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖ ≤
            ∑ m ∈ Finset.range M, 6 * Real.pi * CK * (mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) := by
          intro n _
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (norm_sum_le _ _).trans ?_
          have hpair_bd : ∀ ρ1 ∈ (hSlice q χ (-(n + 1 : ℕ) : ℤ)).1.toFinset,
              ‖∑ ρ2 ∈ (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.toFinset,
                ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                  starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2)) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) *
                    ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖ ≤
              (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                (∑ ρ2 ∈ (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.toFinset,
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) *
                (6 * Real.pi * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                  (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) := by
            intro ρ1 hρ1
            have hmem1 := (hSlice q χ (-(n + 1 : ℕ) : ℤ)).1.mem_toFinset.mp hρ1
            have hre1 := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem1.1 hmem1.2.2.2.2
            let a : ℝ := -ρ1.im
            have ha_lo : (n : ℝ) ≤ a := by
              dsimp [a]; have h := hmem1.2.2.2.1; push_cast at h; linarith
            have ha_hi : a ≤ (n : ℝ) + 1 := by
              dsimp [a]; have h := hmem1.2.2.1; push_cast at h; linarith
            have ha_nn : 0 ≤ a := le_trans (Nat.cast_nonneg n) ha_lo
            have hρ1_eq : ρ1 = (((1 / 2 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I) := by
              apply Complex.ext <;> simp [hre1, a]
            have hgam1 : ‖Complex.Gamma ρ1‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * a / 2) := by
              have h := GoldbachDensity.gamma_half_decay hre1
              have habs1 : |ρ1.im| = a := by dsimp [a]; rw [abs_of_nonpos (by linarith)]
              rwa [habs1] at h
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_le_sum; intro ρ2 hρ2
            have hmem2 := (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.mem_toFinset.mp hρ2
            have hre2 := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem2.1 hmem2.2.2.2.2
            let b : ℝ := -ρ2.im
            have hb_lo : (m : ℝ) ≤ b := by
              dsimp [b]; have h := hmem2.2.2.2.1; push_cast at h; linarith
            have hb_hi : b ≤ (m : ℝ) + 1 := by
              dsimp [b]; have h := hmem2.2.2.1; push_cast at h; linarith
            have hb_nn : 0 ≤ b := le_trans (Nat.cast_nonneg m) hb_lo
            have hρ2_eq : ρ2 = (((1 / 2 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I) := by
              apply Complex.ext <;> simp [hre2, b]
            have hgam2 : ‖Complex.Gamma ρ2‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * b / 2) := by
              have h := GoldbachDensity.gamma_half_decay hre2
              have habs2 : |ρ2.im| = b := by dsimp [b]; rw [abs_of_nonpos (by linarith)]
              rwa [habs2] at h
            have hint_eq := b3_same_sign_pair_pos (σ := 1 / 2) hN0 hU0 hTU hT ha_nn hb_nn
            rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, one_mul] at hint_eq
            have hI_norm : ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖ ≤
                Real.exp (Real.pi * (a + b) / 2) * (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2)) := by
              rw [hρ1_eq, hρ2_eq]
              change ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) * _‖ ≤ _
              rw [hint_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
              exact mul_le_mul_of_nonneg_left (hKer 0 T a b le_rfl (by norm_num) hT ha_nn hb_nn) (Real.exp_pos _).le
            have hdenom_cmp : 1 + ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 3 * (1 + (a - b) ^ 2) := by
              have hd : |(n : ℝ) - (m : ℝ) - (a - b)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hd2 : ((n : ℝ) - (m : ℝ) - (a - b)) ^ 2 ≤ 1 := by
                rw [← sq_abs]; nlinarith [abs_nonneg ((n : ℝ) - (m : ℝ) - (a - b))]
              nlinarith [sq_nonneg (((n : ℝ) - (m : ℝ)) - 2 * (a - b))]
            have hexp_cmp : Real.exp (-cK * (a + b) / T) ≤
                Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have : -cK * (a + b) / T = -(cK / T) * (a + b) := by ring
              have h2 : -cK * (n : ℝ) / T + -cK * (m : ℝ) / T = -(cK / T) * ((n : ℝ) + (m : ℝ)) := by ring
              rw [this, h2]; nlinarith [div_pos hcK hT0]
            have hker_cmp : CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2) ≤
                3 * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                  (1 + ((n : ℝ) - (m : ℝ)) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : CK * Real.exp (-cK * (a + b) / T) * (1 + ((n : ℝ) - (m : ℝ)) ^ 2) ≤
                  CK * (Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T)) *
                    (3 * (1 + (a - b) ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_cmp hCK.le) hdenom_cmp (by positivity) (by positivity)
              linarith
            have hgam_prod : ‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ * Real.exp (Real.pi * (a + b) / 2) ≤ 2 * Real.pi := by
              have h1 := mul_le_mul hgam1 hgam2 (norm_nonneg _) (by positivity)
              have h2 : (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * a / 2)) *
                  (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * b / 2)) * Real.exp (Real.pi * (a + b) / 2) =
                  2 * Real.pi := by
                have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
                  Real.mul_self_sqrt (by positivity)
                have he : Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) *
                    Real.exp (Real.pi * (a + b) / 2) = 1 := by
                  rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
                calc
                  (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * a / 2)) *
                      (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * b / 2)) * Real.exp (Real.pi * (a + b) / 2)
                      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                          (Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp (Real.pi * (a + b) / 2)) := by ring
                  _ = 2 * Real.pi * 1 := by rw [hs, he]
                  _ = 2 * Real.pi := mul_one _
              nlinarith [Real.exp_pos (Real.pi * (a + b) / 2)]
            simp only [norm_mul, Complex.norm_conj, Complex.norm_natCast]
            have hmain_p : ‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ *
                ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖ ≤
                6 * Real.pi * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                  (1 + ((n : ℝ) - (m : ℝ)) ^ 2) := by
              calc
                ‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ *
                    ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                      ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖
                    ≤ (‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ * Real.exp (Real.pi * (a + b) / 2)) *
                        (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2)) := by
                          have h := mul_le_mul_of_nonneg_left hI_norm
                            (mul_nonneg (norm_nonneg (Complex.Gamma ρ1)) (norm_nonneg (Complex.Gamma ρ2)))
                          exact h.trans_eq (by ring)
                _ ≤ (2 * Real.pi) * (3 * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                      (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) :=
                        mul_le_mul hgam_prod hker_cmp (by positivity) (by positivity)
                _ = _ := by ring
            have hnn12 : 0 ≤ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ) := by positivity
            calc
              (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ) *
                  (‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖) *
                  ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                    ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖
                  = ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                      (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) *
                    (‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ *
                      ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                        ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-ρ1) * starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-ρ2)))‖) := by ring
              _ ≤ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                    (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) *
                    (6 * Real.pi * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                      (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_left hmain_p hnn12
              _ = _ := by ring
          refine (Finset.sum_le_sum hpair_bd).trans ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hcnt_le : ∀ r : ℕ,
              (∑ ρ ∈ (hSlice q χ (-(r + 1 : ℕ) : ℤ)).1.toFinset,
                (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ≤
                6 * Kz * (1 + (r : ℝ) / T) * LVal N := by
            intro r
            rw [b3_zeroSliceCount_eq_finset χ _ (hSlice q χ _).1]
            refine (hSlice q χ (-(r + 1 : ℕ) : ℤ)).2.trans ?_
            have habs : |((-(r + 1 : ℕ) : ℤ) : ℝ)| = (r : ℝ) + 1 := by
              push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
            rw [habs]
            have hlog := b3_log_shift_bound hN hqN hT hTN (show 0 ≤ (r : ℝ) + 1 by positivity)
            have h1r : 1 + ((r : ℝ) + 1) / T ≤ 2 * (1 + (r : ℝ) / T) := by
              have hinv : 1 / T ≤ 1 := (div_le_one hT0).mpr hT
              have heq : 1 + ((r : ℝ) + 1) / T = 1 + (r : ℝ) / T + 1 / T := by ring
              linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) r) hT0.le]
            calc
              Kz * Real.log (2 * (q : ℝ) * (2 + ((r : ℝ) + 1)))
                  ≤ Kz * (3 * (1 + ((r : ℝ) + 1) / T) * LVal N) := mul_le_mul_of_nonneg_left hlog hKz.le
              _ ≤ Kz * (3 * (2 * (1 + (r : ℝ) / T)) * LVal N) := by gcongr
              _ = 6 * Kz * (1 + (r : ℝ) / T) * LVal N := by ring
          have hprod_cnt :
              (∑ ρ1 ∈ (hSlice q χ (-(n + 1 : ℕ) : ℤ)).1.toFinset,
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ)) *
                (∑ ρ2 ∈ (hSlice q χ (-(m + 1 : ℕ) : ℤ)).1.toFinset,
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) ≤
                (6 * Kz * (1 + (n : ℝ) / T) * LVal N) * (6 * Kz * (1 + (m : ℝ) / T) * LVal N) :=
            mul_le_mul (hcnt_le n) (hcnt_le m) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
          refine (mul_le_mul_of_nonneg_right hprod_cnt (by positivity)).trans_eq ?_
          dsimp [mWt]; ring
        refine (Finset.sum_le_sum hblock).trans ?_
        have hpull : (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
            6 * Real.pi * CK * (mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2))) =
            6 * Real.pi * CK * ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; rw [Finset.mul_sum]
        rw [hpull]
        have hconv := b3_finite_double_sum_cauchy_conv M hmWt_nn
        calc
          6 * Real.pi * CK * ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2)
              ≤ 6 * Real.pi * CK * (S_int * ∑ n ∈ Finset.range M, (mWt n) ^ 2) :=
                mul_le_mul_of_nonneg_left hconv (by positivity)
          _ ≤ 6 * Real.pi * CK * (S_int * ((6 * Kz) ^ 2 * (1 + 2 / cK) ^ 2 * (1 + 1 / cK) * T * (LVal N) ^ 2)) := by
                gcongr; exact hmWt_sq_sum M
          _ = C_same * T * (LVal N) ^ 2 := by dsimp [C_same]; ring
      have hdom_U := b3_zeroSlice_local_dom χ hN0 (by positivity : 0 ≤ 3 * U) (hSlice q χ)
      let B_unif : ℝ := ∑' k : ℤ,
        (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
          (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) *
          Real.exp (-(N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))) * |(k : ℝ)|)
      have hpref_norm : ∀ M : ℕ, ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          ‖pref M t‖ ≤ B_unif := by
        intro M t ht
        refine (norm_sum_le _ _).trans ?_
        let g_nat : ℕ → ℤ := fun n => -(n + 1 : ℕ)
        have hg_inj : Function.Injective g_nat := fun a b h => by dsimp [g_nat] at h; omega
        have h1 : (∑ n ∈ Finset.range M, ‖zeroSliceSum χ (wLap N (uOf U T t)) (g_nat n)‖) ≤
            ∑ n ∈ Finset.range M,
              (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
                (Kz * Real.log (2 * (q : ℝ) * (2 + |(g_nat n : ℝ)|))) *
                Real.exp (-(N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))) * |(g_nat n : ℝ)|) :=
          Finset.sum_le_sum fun n _ => hdom_U.1 (g_nat n) (uOf U T t) (hU_of_mem t ht)
        refine h1.trans ?_
        rw [← Finset.sum_image (f := fun k : ℤ =>
          (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
            (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) *
            Real.exp (-(N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))) * |(k : ℝ)|)) (fun a _ b _ h => hg_inj h)]
        exact hdom_U.2.sum_le_tsum _ fun k _ => by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
          exact mul_nonneg (mul_nonneg (by positivity)
            (mul_nonneg hKz.le (Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])))) (Real.exp_pos _).le
      have hpref_tendsto : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          Tendsto (fun M => wt t * ‖pref M t‖ ^ 2) atTop (𝓝 (wt t * ‖Zneg (wLap N (uOf U T t))‖ ^ 2)) := by
        intro t _
        have hz_pos : 0 < (wLap N (uOf U T t)).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
        have hsum_neg : Summable (fun k : ℤ => if k < (0 : ℤ) then zeroSliceSum χ (wLap N (uOf U T t)) k else 0) :=
          ((ZChar_summable χ hz_pos).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp)).of_norm
        have hZneg_eq : Zneg (wLap N (uOf U T t)) = ∑' n : ℕ, zeroSliceSum χ (wLap N (uOf U T t)) (-(n + 1 : ℕ) : ℤ) := by
          dsimp only [Zneg]
          rw [b3_tsum_int_split hsum_neg]
          have hpos0 : (∑' n : ℕ, if (n : ℤ) < 0 then zeroSliceSum χ (wLap N (uOf U T t)) (n : ℤ) else 0) = 0 := by
            have hfalse : ∀ n : ℕ, ¬ ((n : ℤ) < 0) := fun n => by omega
            simp_rw [hfalse, ite_false]
            exact tsum_zero
          rw [hpos0, zero_add]
          apply tsum_congr; intro n
          have hlt : (-(n + 1 : ℕ) : ℤ) < 0 := by omega
          simp only [hlt, ite_true]
        have hsum_nat : Summable (fun n : ℕ => zeroSliceSum χ (wLap N (uOf U T t)) (-(n + 1 : ℕ) : ℤ)) :=
          ((ZChar_summable χ hz_pos).comp_injective (fun a b h => by omega)).of_norm
        have ht1 : Tendsto (fun M => pref M t) atTop (𝓝 (Zneg (wLap N (uOf U T t)))) := by
          rw [hZneg_eq]; exact hsum_nat.hasSum.tendsto_sum_nat
        exact tendsto_const_nhds.mul ((ht1.norm).pow 2)
      have hlim : Tendsto (fun M => ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2)
          atTop (𝓝 (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            wt t * ‖Zneg (wLap N (uOf U T t))‖ ^ 2)) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 * Real.pi * U * B_unif ^ 2)
        · refine Eventually.of_forall fun M => ?_
          have hpc : ContinuousOn (fun t => wt t * ‖pref M t‖ ^ 2)
              (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
            refine hwt_cont.mul ((ContinuousOn.norm ?_).pow 2)
            exact b3_continuousOn_sum _ _ _ fun n _ =>
              (b3_zeroSliceSum_continuous χ hN0 _ (hSlice q χ _).1).comp_continuousOn hU_of_cont
          exact (hpc.mono (by rw [Set.uIoc_of_le hlo_le_hi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun M => Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          have ht' := Set.Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwt_nn t ht') (sq_nonneg _))]
          exact mul_le_mul (hwt_le t ht') (pow_le_pow_left₀ (norm_nonneg _) (hpref_norm M t ht') 2)
            (sq_nonneg _) (by positivity)
        · exact intervalIntegrable_const
        · refine Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          exact hpref_tendsto t (Set.Ioc_subset_Icc_self ht)
      have heq_goal :
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            kappaBump t * ‖Zneg (wLap N (uOf U T t))‖ ^ 2 * (2 * Real.pi * U * Real.exp t * hJac T t)) =
          ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖Zneg (wLap N (uOf U T t))‖ ^ 2 := by
        apply intervalIntegral.integral_congr; intro t _; dsimp [wt]; ring
      rw [heq_goal]
      exact le_of_tendsto hlim (Eventually.of_forall hpref_bd)
    -- Same-sign half on [-2U, -U]: Zpos
    have h_same_neg : (∫ u in (-(2 * U))..(-U), ‖Zpos (wLap N u)‖ ^ 2) ≤ C_same * T * (LVal N) ^ 2 := by
      have hflip : (∫ u in (-(2 * U))..(-U), ‖Zpos (wLap N u)‖ ^ 2) =
          ∫ u in U..(2 * U), ‖Zpos (wLap N (-u))‖ ^ 2 :=
        (intervalIntegral.integral_comp_neg (f := fun u : ℝ => ‖Zpos (wLap N u)‖ ^ 2) (a := U) (b := 2 * U)).symm
      rw [hflip]
      refine (dyadic_u_to_t_bound hU0 hT (fun u => ‖Zpos (wLap N (-u))‖ ^ 2)
        (fun _ => sq_nonneg _) (((hZpos_cont.comp continuous_neg).norm).pow 2).continuousOn).trans ?_
      let pref : ℕ → ℝ → ℂ := fun M t =>
        ∑ n ∈ Finset.range M, zeroSliceSum χ (wLap N (-(uOf U T t))) (n : ℤ)
      have hpref_bd : ∀ M : ℕ,
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            wt t * ‖pref M t‖ ^ 2) ≤ C_same * T * (LVal N) ^ 2 := by
        intro M
        have hreal_to_C :
            ((∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2 : ℝ) : ℂ) =
              ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t)) := by
          rw [← intervalIntegral.integral_ofReal]
          apply intervalIntegral.integral_congr
          intro t _
          dsimp only
          rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.mul_conj']
        have hcont_pair : ∀ (ρ1 ρ2 : ℂ),
            IntervalIntegrable (fun t : ℝ =>
              ((wt t : ℝ) : ℂ) *
                (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) * GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ1) *
                 starRingEnd ℂ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ) * GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ2)))
              volume (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)) := by
          intro ρ1 ρ2
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hlo_le_hi]
          have hgam_cont : ∀ ρ : ℂ, ContinuousOn (fun t : ℝ => GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ)
              (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := fun ρ => by
            unfold GoldbachDensity.gammaKernel
            exact continuousOn_const.mul ((b3_wLap_cpow_const_continuous hN0 (-ρ)).comp_continuousOn hU_of_cont.neg)
          exact (Complex.continuous_ofReal.comp_continuousOn hwt_cont).mul
            ((continuousOn_const.mul (hgam_cont ρ1)).mul
              (Complex.continuous_conj.comp_continuousOn (continuousOn_const.mul (hgam_cont ρ2))))
        have hexpand :
            (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t))) =
            ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              ∑ ρ1 ∈ (hSlice q χ (n : ℤ)).1.toFinset,
              ∑ ρ2 ∈ (hSlice q χ (m : ℤ)).1.toFinset,
                ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                  starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2)) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) *
                    ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2))) := by
          have hfn : ∀ t : ℝ,
              ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t)) =
                ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
                  ∑ ρ1 ∈ (hSlice q χ (n : ℤ)).1.toFinset,
                  ∑ ρ2 ∈ (hSlice q χ (m : ℤ)).1.toFinset,
                    ((wt t : ℝ) : ℂ) *
                      (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) * GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ1) *
                       starRingEnd ℂ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ) * GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ2)) := by
            intro t
            dsimp only [pref]
            rw [map_sum, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _
            rw [b3_zeroSliceSum_eq_finset χ (wLap N (-(uOf U T t))) _ (hSlice q χ _).1,
              b3_zeroSliceSum_eq_finset χ (wLap N (-(uOf U T t))) _ (hSlice q χ _).1,
              map_sum, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ρ1 _
            rw [Finset.mul_sum, Finset.mul_sum]
          simp_rw [hfn]
          rw [b3_intervalIntegral_finset_sum]
          · apply Finset.sum_congr rfl; intro n _
            rw [b3_intervalIntegral_finset_sum]
            · apply Finset.sum_congr rfl; intro m _
              rw [b3_intervalIntegral_finset_sum]
              · apply Finset.sum_congr rfl; intro ρ1 _
                rw [b3_intervalIntegral_finset_sum]
                · apply Finset.sum_congr rfl; intro ρ2 _
                  have heq_in : (fun t : ℝ =>
                      ((wt t : ℝ) : ℂ) *
                        (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) * GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ1) *
                         starRingEnd ℂ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ) * GoldbachDensity.gammaKernel (wLap N (-(uOf U T t))) ρ2))) =
                      fun t =>
                        (((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                          starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                          (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2))) *
                        (((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))) := by
                    funext t; simp only [GoldbachDensity.gammaKernel, map_mul]; ring
                  rw [heq_in, intervalIntegral.integral_const_mul]
                · intro ρ2 _; exact hcont_pair ρ1 ρ2
              · intro ρ1 _; exact b3_intervalIntegrable_sum _ _ fun ρ2 _ => hcont_pair ρ1 ρ2
            · intro m _; exact b3_intervalIntegrable_sum _ _ fun ρ1 _ => b3_intervalIntegrable_sum _ _ fun ρ2 _ => hcont_pair ρ1 ρ2
          · intro n _; exact b3_intervalIntegrable_sum _ _ fun m _ =>
              b3_intervalIntegrable_sum _ _ fun ρ1 _ => b3_intervalIntegrable_sum _ _ fun ρ2 _ => hcont_pair ρ1 ρ2
        have hLHS_nn : 0 ≤ ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2 :=
          intervalIntegral.integral_nonneg hlo_le_hi (fun t ht => mul_nonneg (hwt_nn t ht) (sq_nonneg _))
        have hnorm_eq : (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2) =
            ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((wt t : ℝ) : ℂ) * (pref M t * starRingEnd ℂ (pref M t))‖ := by
          rw [← hreal_to_C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nn]
        rw [hnorm_eq, hexpand]
        refine (norm_sum_le _ _).trans ?_
        have hblock : ∀ n ∈ Finset.range M,
            ‖∑ m ∈ Finset.range M,
              ∑ ρ1 ∈ (hSlice q χ (n : ℤ)).1.toFinset,
              ∑ ρ2 ∈ (hSlice q χ (m : ℤ)).1.toFinset,
                ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                  starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2)) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) *
                    ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖ ≤
            ∑ m ∈ Finset.range M, 6 * Real.pi * CK * (mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) := by
          intro n _
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (norm_sum_le _ _).trans ?_
          have hpair_bd : ∀ ρ1 ∈ (hSlice q χ (n : ℤ)).1.toFinset,
              ‖∑ ρ2 ∈ (hSlice q χ (m : ℤ)).1.toFinset,
                ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℂ) *
                  starRingEnd ℂ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℂ)) *
                (Complex.Gamma ρ1 * starRingEnd ℂ (Complex.Gamma ρ2)) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) *
                    ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖ ≤
              (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                (∑ ρ2 ∈ (hSlice q χ (m : ℤ)).1.toFinset,
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) *
                (6 * Real.pi * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                  (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) := by
            intro ρ1 hρ1
            have hmem1 := (hSlice q χ (n : ℤ)).1.mem_toFinset.mp hρ1
            have hre1 := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem1.1 hmem1.2.2.2.2
            let a : ℝ := ρ1.im
            have ha_lo : (n : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hmem1.2.2.1
            have ha_hi : a ≤ (n : ℝ) + 1 := by dsimp [a]; have h := hmem1.2.2.2.1; push_cast at h; linarith
            have ha_nn : 0 ≤ a := le_trans (Nat.cast_nonneg n) ha_lo
            have hρ1_eq : ρ1 = (((1 / 2 : ℝ) : ℂ) + (a : ℂ) * I) := by
              apply Complex.ext <;> simp [hre1, a]
            have hgam1 : ‖Complex.Gamma ρ1‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * a / 2) := by
              have h := GoldbachDensity.gamma_half_decay hre1
              have habs1 : |ρ1.im| = a := by dsimp [a]; exact abs_of_nonneg ha_nn
              rwa [habs1] at h
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_le_sum; intro ρ2 hρ2
            have hmem2 := (hSlice q χ (m : ℤ)).1.mem_toFinset.mp hρ2
            have hre2 := Goldbach.regularizedL_zero_line χ LFunction_eq_zero_re hmem2.1 hmem2.2.2.2.2
            let b : ℝ := ρ2.im
            have hb_lo : (m : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hmem2.2.2.1
            have hb_hi : b ≤ (m : ℝ) + 1 := by dsimp [b]; have h := hmem2.2.2.2.1; push_cast at h; linarith
            have hb_nn : 0 ≤ b := le_trans (Nat.cast_nonneg m) hb_lo
            have hρ2_eq : ρ2 = (((1 / 2 : ℝ) : ℂ) + (b : ℂ) * I) := by
              apply Complex.ext <;> simp [hre2, b]
            have hgam2 : ‖Complex.Gamma ρ2‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * b / 2) := by
              have h := GoldbachDensity.gamma_half_decay hre2
              have habs2 : |ρ2.im| = b := by dsimp [b]; exact abs_of_nonneg hb_nn
              rwa [habs2] at h
            have hint_eq := b3_same_sign_pair_neg (σ := 1 / 2) hN0 hU0 hTU hT ha_nn hb_nn
            rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, one_mul] at hint_eq
            have hI_norm : ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖ ≤
                Real.exp (Real.pi * (a + b) / 2) * (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2)) := by
              rw [hρ1_eq, hρ2_eq]
              change ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) * _‖ ≤ _
              rw [hint_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
              have hkb := hKer 0 T b a le_rfl (by norm_num) hT hb_nn ha_nn
              rw [show b + a = a + b by ring, show (b - a) ^ 2 = (a - b) ^ 2 by ring] at hkb
              exact mul_le_mul_of_nonneg_left hkb (Real.exp_pos _).le
            have hdenom_cmp : 1 + ((n : ℝ) - (m : ℝ)) ^ 2 ≤ 3 * (1 + (a - b) ^ 2) := by
              have hd : |(n : ℝ) - (m : ℝ) - (a - b)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hd2 : ((n : ℝ) - (m : ℝ) - (a - b)) ^ 2 ≤ 1 := by
                rw [← sq_abs]; nlinarith [abs_nonneg ((n : ℝ) - (m : ℝ) - (a - b))]
              nlinarith [sq_nonneg (((n : ℝ) - (m : ℝ)) - 2 * (a - b))]
            have hexp_cmp : Real.exp (-cK * (a + b) / T) ≤
                Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have : -cK * (a + b) / T = -(cK / T) * (a + b) := by ring
              have h2 : -cK * (n : ℝ) / T + -cK * (m : ℝ) / T = -(cK / T) * ((n : ℝ) + (m : ℝ)) := by ring
              rw [this, h2]; nlinarith [div_pos hcK hT0]
            have hker_cmp : CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2) ≤
                3 * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                  (1 + ((n : ℝ) - (m : ℝ)) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : CK * Real.exp (-cK * (a + b) / T) * (1 + ((n : ℝ) - (m : ℝ)) ^ 2) ≤
                  CK * (Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T)) *
                    (3 * (1 + (a - b) ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_cmp hCK.le) hdenom_cmp (by positivity) (by positivity)
              linarith
            have hgam_prod : ‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ * Real.exp (Real.pi * (a + b) / 2) ≤ 2 * Real.pi := by
              have h1 := mul_le_mul hgam1 hgam2 (norm_nonneg _) (by positivity)
              have h2 : (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * a / 2)) *
                  (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * b / 2)) * Real.exp (Real.pi * (a + b) / 2) =
                  2 * Real.pi := by
                have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
                  Real.mul_self_sqrt (by positivity)
                have he : Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) *
                    Real.exp (Real.pi * (a + b) / 2) = 1 := by
                  rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
                calc
                  (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * a / 2)) *
                      (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * b / 2)) * Real.exp (Real.pi * (a + b) / 2)
                      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                          (Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp (Real.pi * (a + b) / 2)) := by ring
                  _ = 2 * Real.pi * 1 := by rw [hs, he]
                  _ = 2 * Real.pi := mul_one _
              nlinarith [Real.exp_pos (Real.pi * (a + b) / 2)]
            simp only [norm_mul, Complex.norm_conj, Complex.norm_natCast]
            have hmain_p : ‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ *
                ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖ ≤
                6 * Real.pi * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                  (1 + ((n : ℝ) - (m : ℝ)) ^ 2) := by
              calc
                ‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ *
                    ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                      ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖
                    ≤ (‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ * Real.exp (Real.pi * (a + b) / 2)) *
                        (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2)) := by
                          have h := mul_le_mul_of_nonneg_left hI_norm
                            (mul_nonneg (norm_nonneg (Complex.Gamma ρ1)) (norm_nonneg (Complex.Gamma ρ2)))
                          exact h.trans_eq (by ring)
                _ ≤ (2 * Real.pi) * (3 * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                      (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) :=
                        mul_le_mul hgam_prod hker_cmp (by positivity) (by positivity)
                _ = _ := by ring
            have hnn12 : 0 ≤ (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ) := by positivity
            calc
              (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ) *
                  (‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖) *
                  ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                    ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖
                  = ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                      (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) *
                    (‖Complex.Gamma ρ1‖ * ‖Complex.Gamma ρ2‖ *
                      ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                        ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-ρ1) * starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-ρ2)))‖) := by ring
              _ ≤ ((analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ) *
                    (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) *
                    (6 * Real.pi * CK * Real.exp (-cK * (n : ℝ) / T) * Real.exp (-cK * (m : ℝ) / T) /
                      (1 + ((n : ℝ) - (m : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_left hmain_p hnn12
              _ = _ := by ring
          refine (Finset.sum_le_sum hpair_bd).trans ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hcnt_le : ∀ r : ℕ,
              (∑ ρ ∈ (hSlice q χ (r : ℤ)).1.toFinset,
                (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℝ)) ≤
                6 * Kz * (1 + (r : ℝ) / T) * LVal N := by
            intro r
            rw [b3_zeroSliceCount_eq_finset χ _ (hSlice q χ _).1]
            refine (hSlice q χ (r : ℤ)).2.trans ?_
            have habs : |((r : ℤ) : ℝ)| = (r : ℝ) := by
              push_cast; exact abs_of_nonneg (Nat.cast_nonneg r)
            rw [habs]
            have hlog := b3_log_shift_bound hN hqN hT hTN (Nat.cast_nonneg r)
            calc
              Kz * Real.log (2 * (q : ℝ) * (2 + (r : ℝ)))
                  ≤ Kz * (3 * (1 + (r : ℝ) / T) * LVal N) := mul_le_mul_of_nonneg_left hlog hKz.le
              _ ≤ 6 * Kz * (1 + (r : ℝ) / T) * LVal N := by
                    have : 0 ≤ Kz * (1 + (r : ℝ) / T) * LVal N := by positivity
                    linarith
          have hprod_cnt :
              (∑ ρ1 ∈ (hSlice q χ (n : ℤ)).1.toFinset,
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ1 : ℝ)) *
                (∑ ρ2 ∈ (hSlice q χ (m : ℤ)).1.toFinset,
                  (analyticOrderNatAt (Goldbach.regularizedL χ) ρ2 : ℝ)) ≤
                (6 * Kz * (1 + (n : ℝ) / T) * LVal N) * (6 * Kz * (1 + (m : ℝ) / T) * LVal N) :=
            mul_le_mul (hcnt_le n) (hcnt_le m) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
          refine (mul_le_mul_of_nonneg_right hprod_cnt (by positivity)).trans_eq ?_
          dsimp [mWt]; ring
        refine (Finset.sum_le_sum hblock).trans ?_
        have hpull : (∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
            6 * Real.pi * CK * (mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2))) =
            6 * Real.pi * CK * ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; rw [Finset.mul_sum]
        rw [hpull]
        have hconv := b3_finite_double_sum_cauchy_conv M hmWt_nn
        calc
          6 * Real.pi * CK * ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
              mWt n * mWt m / (1 + ((n : ℝ) - (m : ℝ)) ^ 2)
              ≤ 6 * Real.pi * CK * (S_int * ∑ n ∈ Finset.range M, (mWt n) ^ 2) :=
                mul_le_mul_of_nonneg_left hconv (by positivity)
          _ ≤ 6 * Real.pi * CK * (S_int * ((6 * Kz) ^ 2 * (1 + 2 / cK) ^ 2 * (1 + 1 / cK) * T * (LVal N) ^ 2)) := by
                gcongr; exact hmWt_sq_sum M
          _ = C_same * T * (LVal N) ^ 2 := by dsimp [C_same]; ring
      have hdom_U := b3_zeroSlice_local_dom χ hN0 (by positivity : 0 ≤ 3 * U) (hSlice q χ)
      let B_unif : ℝ := ∑' k : ℤ,
        (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
          (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) *
          Real.exp (-(N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))) * |(k : ℝ)|)
      have hpref_norm : ∀ M : ℕ, ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          ‖pref M t‖ ≤ B_unif := by
        intro M t ht
        refine (norm_sum_le _ _).trans ?_
        have h1 : (∑ n ∈ Finset.range M, ‖zeroSliceSum χ (wLap N (-(uOf U T t))) (n : ℤ)‖) ≤
            ∑ n ∈ Finset.range M,
              (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
                (Kz * Real.log (2 * (q : ℝ) * (2 + |((n : ℤ) : ℝ)|))) *
                Real.exp (-(N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))) * |((n : ℤ) : ℝ)|) :=
          Finset.sum_le_sum fun n _ => hdom_U.1 (n : ℤ) (-(uOf U T t)) (by rw [abs_neg]; exact hU_of_mem t ht)
        refine h1.trans ?_
        rw [← Finset.sum_image (f := fun k : ℤ =>
          (Real.sqrt (2 * Real.pi) * Real.sqrt N * Real.exp 1) *
            (Kz * Real.log (2 * (q : ℝ) * (2 + |(k : ℝ)|))) *
            Real.exp (-(N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))) * |(k : ℝ)|)) (fun a _ b _ h => by omega)]
        exact hdom_U.2.sum_le_tsum _ fun k _ => by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
          exact mul_nonneg (mul_nonneg (by positivity)
            (mul_nonneg hKz.le (Real.log_nonneg (by nlinarith [abs_nonneg (k : ℝ)])))) (Real.exp_pos _).le
      have hpref_tendsto : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          Tendsto (fun M => wt t * ‖pref M t‖ ^ 2) atTop (𝓝 (wt t * ‖Zpos (wLap N (-(uOf U T t)))‖ ^ 2)) := by
        intro t _
        have hz_pos : 0 < (wLap N (-(uOf U T t))).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
        have hsum_pos : Summable (fun k : ℤ => if (0 : ℤ) ≤ k then zeroSliceSum χ (wLap N (-(uOf U T t))) k else 0) :=
          ((ZChar_summable χ hz_pos).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp)).of_norm
        have hZpos_eq : Zpos (wLap N (-(uOf U T t))) = ∑' n : ℕ, zeroSliceSum χ (wLap N (-(uOf U T t))) (n : ℤ) := by
          dsimp only [Zpos]
          rw [b3_tsum_int_split hsum_pos]
          have hneg0 : (∑' n : ℕ, if (0 : ℤ) ≤ (-(n + 1 : ℕ) : ℤ) then zeroSliceSum χ (wLap N (-(uOf U T t))) (-(n + 1 : ℕ) : ℤ) else 0) = 0 := by
            have hfalse : ∀ n : ℕ, ¬ ((0 : ℤ) ≤ (-(n + 1 : ℕ) : ℤ)) := fun n => by omega
            simp_rw [hfalse, ite_false]
            exact tsum_zero
          rw [hneg0, add_zero]
          apply tsum_congr; intro n; simp
        have hsum_nat : Summable (fun n : ℕ => zeroSliceSum χ (wLap N (-(uOf U T t))) (n : ℤ)) :=
          ((ZChar_summable χ hz_pos).comp_injective (fun a b h => by omega)).of_norm
        have ht1 : Tendsto (fun M => pref M t) atTop (𝓝 (Zpos (wLap N (-(uOf U T t))))) := by
          rw [hZpos_eq]; exact hsum_nat.hasSum.tendsto_sum_nat
        exact tendsto_const_nhds.mul ((ht1.norm).pow 2)
      have hlim : Tendsto (fun M => ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖pref M t‖ ^ 2)
          atTop (𝓝 (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            wt t * ‖Zpos (wLap N (-(uOf U T t)))‖ ^ 2)) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 * Real.pi * U * B_unif ^ 2)
        · refine Eventually.of_forall fun M => ?_
          have hpc : ContinuousOn (fun t => wt t * ‖pref M t‖ ^ 2)
              (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
            refine hwt_cont.mul ((ContinuousOn.norm ?_).pow 2)
            exact b3_continuousOn_sum _ _ _ fun n _ =>
              (b3_zeroSliceSum_continuous χ hN0 _ (hSlice q χ _).1).comp_continuousOn hU_of_cont.neg
          exact (hpc.mono (by rw [Set.uIoc_of_le hlo_le_hi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun M => Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          have ht' := Set.Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwt_nn t ht') (sq_nonneg _))]
          exact mul_le_mul (hwt_le t ht') (pow_le_pow_left₀ (norm_nonneg _) (hpref_norm M t ht') 2)
            (sq_nonneg _) (by positivity)
        · exact intervalIntegrable_const
        · refine Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          exact hpref_tendsto t (Set.Ioc_subset_Icc_self ht)
      have heq_goal :
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            kappaBump t * ‖Zpos (wLap N (-(uOf U T t)))‖ ^ 2 * (2 * Real.pi * U * Real.exp t * hJac T t)) =
          ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖Zpos (wLap N (-(uOf U T t)))‖ ^ 2 := by
        apply intervalIntegral.integral_congr; intro t _; dsimp [wt]; ring
      rw [heq_goal]
      exact le_of_tendsto hlim (Eventually.of_forall hpref_bd)
    -- Combine positive and negative dyadic bands
    have hZp2 : Continuous (fun u : ℝ => 2 * ‖Zpos (wLap N u)‖ ^ 2) :=
      continuous_const.mul ((hZpos_cont.norm).pow 2)
    have hZn2 : Continuous (fun u : ℝ => 2 * ‖Zneg (wLap N u)‖ ^ 2) :=
      continuous_const.mul ((hZneg_cont.norm).pow 2)
    have hband_pos : (∫ u in U..(2 * U), ‖ZChar χ (wLap N u)‖ ^ 2) ≤
        2 * (C_opp ^ 2 + C_same) * T * (LVal N) ^ 2 := by
      have hle : (∫ u in U..(2 * U), ‖ZChar χ (wLap N u)‖ ^ 2) ≤
          ∫ u in U..(2 * U), (2 * ‖Zpos (wLap N u)‖ ^ 2 + 2 * ‖Zneg (wLap N u)‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith) (hZ_cont.intervalIntegrable U (2 * U) (μ := volume))
          ((hZp2.add hZn2).intervalIntegrable U (2 * U) (μ := volume))
        intro u _
        rw [hZ_split (wLap N u) (by rw [b3_wLap_re]; exact inv_pos.mpr hN0)]
        exact b3_two_sq_add _ _
      rw [intervalIntegral.integral_add (hZp2.intervalIntegrable U (2 * U) (μ := volume))
        (hZn2.intervalIntegrable U (2 * U) (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      linarith [h_opp_pos, h_same_pos]
    have hband_neg : (∫ u in (-(2 * U))..(-U), ‖ZChar χ (wLap N u)‖ ^ 2) ≤
        2 * (C_opp ^ 2 + C_same) * T * (LVal N) ^ 2 := by
      have hle : (∫ u in (-(2 * U))..(-U), ‖ZChar χ (wLap N u)‖ ^ 2) ≤
          ∫ u in (-(2 * U))..(-U), (2 * ‖Zpos (wLap N u)‖ ^ 2 + 2 * ‖Zneg (wLap N u)‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith) (hZ_cont.intervalIntegrable (-(2 * U)) (-U) (μ := volume))
          ((hZp2.add hZn2).intervalIntegrable (-(2 * U)) (-U) (μ := volume))
        intro u _
        rw [hZ_split (wLap N u) (by rw [b3_wLap_re]; exact inv_pos.mpr hN0)]
        exact b3_two_sq_add _ _
      rw [intervalIntegral.integral_add (hZp2.intervalIntegrable (-(2 * U)) (-U) (μ := volume))
        (hZn2.intervalIntegrable (-(2 * U)) (-U) (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      linarith [h_opp_neg, h_same_neg]
    have hC0 : 4 * C_opp ^ 2 + 4 * C_same ≤ C0 := le_trans (le_max_right _ _) (by dsimp [C0]; linarith)
    have hTL : 0 ≤ T * (LVal N) ^ 2 := by positivity
    have hC0_mul : (4 * C_opp ^ 2 + 4 * C_same) * (T * (LVal N) ^ 2) ≤ C0 * (T * (LVal N) ^ 2) :=
      mul_le_mul_of_nonneg_right hC0 hTL
    change (∫ u in U..(2 * U), ‖ZChar χ (wLap N u)‖ ^ 2) +
        (∫ u in (-(2 * U))..(-U), ‖ZChar χ (wLap N u)‖ ^ 2) ≤ C0 * T * (LVal N) ^ 2
    linarith [hband_pos, hband_neg, hC0_mul]

/-! ### Left-line integral L2 bound (`LChar`) -/


end KCDevAdd
