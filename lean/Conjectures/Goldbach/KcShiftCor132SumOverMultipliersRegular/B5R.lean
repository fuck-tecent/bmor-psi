import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.MainB5
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift Type I main-term block `B5R`: `V_a B_2(v; U, V) = S_a(N) + O(L^(-A))`

Proves `KcShiftReg.b5R : KcShiftReg.B5RStmt` for nonzero even shifts `N` satisfying
`(N.natAbs : ℝ) ≤ x^θ` (`0 < θ < 1/2`) and two-cutoff `Bp2` with `U = x^(deltaR θ)`,
`V = x^(VexpR θ)`.
-/

namespace KcShiftReg

open Finset Filter
open scoped BigOperators Classical
open KcShiftP71 KcShiftP71.TypeI KcShiftP71.TypeI.B5 KcSatheTarget KcSatheTarget.TIM

noncomputable section

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 1 - u > 0 := by linarith
  have h4 : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ h3]
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ = 1 := h2
  have h5 : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ h3]; nlinarith
  exact le_trans h4 h5

set_option maxHeartbeats 1500000 in
/-- Regular-shift Type I main-term block `B5RStmt`. -/
theorem b5R : B5RStmt := by
  intro θ ζ' hθ0 hθh hζ56 hζ1 A hA
  have hζ0 : 0 < ζ' := by linarith
  set δ : ℝ := deltaR θ with hδdef
  set Vexp : ℝ := VexpR θ with hVexpdef
  have hm0_pos : 0 < m0R θ := by unfold m0R; linarith
  have hm0_lt : m0R θ < 1 / 2 := by unfold m0R; linarith
  have hδ_pos : 0 < δ := by rw [hδdef]; unfold deltaR; linarith
  have hδ_lt : δ < 1 / 16 := by rw [hδdef]; unfold deltaR; linarith
  have hVexp_pos : 0 < Vexp := by rw [hVexpdef]; unfold VexpR; linarith
  have hδV_lt : δ + Vexp < 1 / 2 := by rw [hδdef, hVexpdef]; unfold deltaR VexpR m0R; linarith
  have hVexp_lt : Vexp < 1 / 2 := by linarith
  obtain ⟨Kc, hKc, hcore⟩ := core_bound
  obtain ⟨C1, hC1, hPiPb⟩ := PiP_Pz_bound
  obtain ⟨Lz, hLz1, hLz⟩ := ev_rpow_le_exp_rpow (A + 6) 1 ζ' one_pos hζ0
  obtain ⟨Ls, hLs1, hLs⟩ := ev_rpow_le_exp_rpow (A + 7) (δ / 12) (1 - ζ') (by positivity) (by linarith)
  obtain ⟨Lv, hLv1, hLv⟩ := ev_rpow_le_exp_rpow (A + 7) (δ / 120) 1 (by positivity) one_pos
  set Lmax : ℝ := max (max (max 200 (max (2 ^ (1 / ζ')) (24 / δ))) (max Lz Ls)) Lv
  set Ctot : ℝ := 64 * Kc * C1 + 100 + 26 * C1
  refine ⟨Ctot, by positivity, Real.exp Lmax, ?_, ?_⟩
  · have h1 : (200 : ℝ) ≤ Lmax :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have h2 := Real.add_one_le_exp Lmax
    linarith
  intro x hx N hN hNe hNle a ha1 hcop hapf n hn1 hnx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hLbig : Lmax ≤ L := by
    rw [hLdef, ← Real.log_exp Lmax]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL_grp1 : max (max 200 (max (2 ^ (1 / ζ')) (24 / δ))) (max Lz Ls) ≤ L :=
    le_trans (le_max_left _ _) hLbig
  have hL_200grp : max 200 (max (2 ^ (1 / ζ')) (24 / δ)) ≤ L :=
    le_trans (le_max_left _ _) hL_grp1
  have hL200 : 200 ≤ L := le_trans (le_max_left _ _) hL_200grp
  have hL_pow : 2 ^ (1 / ζ') ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_200grp)
  have hL_δ : 24 / δ ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_200grp)
  have hL_Lz : Lz ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_grp1)
  have hL_Ls : Ls ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_grp1)
  have hL_Lv : Lv ≤ L := le_trans (le_max_right _ _) hLbig
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx1 : 1 ≤ x := by
    have h := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at h
    linarith
  set z : ℝ := Real.exp (L ^ ζ') with hzdef
  have hLz2 : 2 ≤ L ^ ζ' := by
    calc (2 : ℝ) = (2 ^ (1 / ζ')) ^ ζ' := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hζ0.ne', Real.rpow_one]
      _ ≤ L ^ ζ' := Real.rpow_le_rpow (by positivity) hL_pow hζ0.le
  have hz_ge : L ^ (A + 6) ≤ z := by
    have := hLz L hL_Lz
    rwa [one_mul] at this
  have hLA6 : L ≤ L ^ (A + 6) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hz4 : 4 ≤ z := by linarith
  have hlogz : Real.log z = L ^ ζ' := by rw [hzdef, Real.log_exp]
  have h8L_le_z : 8 * L ≤ z := by
    have ha : L ^ (2 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hb : L ^ (2 : ℝ) = L * L := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [hb] at ha; nlinarith
  set P := P0 z 1 1 with hPdef
  -- Cutoffs `U = ⌊x^δ⌋`, `Vc = ⌊x^(Vexp)⌋`
  set U : ℕ := Nat.floor (x ^ δ) with hUdef
  set Vc : ℕ := Nat.floor (x ^ Vexp) with hVcdef
  have hU_le_x : (U : ℝ) ≤ x := by
    have h1 : x ^ δ ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact le_trans (Nat.floor_le (by positivity)) h1
  have hVc_le_x : (Vc : ℝ) ≤ x := by
    have h1 : x ^ Vexp ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact le_trans (Nat.floor_le (by positivity)) h1
  have hUV_le_x : ((U * Vc : ℕ) : ℝ) ≤ x := by
    have hUle : (U : ℝ) ≤ x ^ δ := Nat.floor_le (by positivity)
    have hVle : (Vc : ℝ) ≤ x ^ Vexp := Nat.floor_le (by positivity)
    push_cast
    calc (U : ℝ) * (Vc : ℝ) ≤ x ^ δ * x ^ Vexp :=
          mul_le_mul hUle hVle (by positivity) (by positivity)
      _ = x ^ (δ + Vexp) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one _
  have hlog_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → Real.log (d : ℝ) ≤ L := fun d hd hdx =>
    Real.log_le_log (by exact_mod_cast hd) hdx
  have hω_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (d.primeFactors.card : ℝ) ≤ z / 2 := by
    intro d hd hdx
    have h1 := card_primeFactors_le_log d (by omega)
    have h2 := hlog_le d hd hdx
    linarith
  have htot : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (∀ p ∈ d.primeFactors, z < (p : ℝ)) →
      |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤ (4 * L / z) / (d : ℝ) := by
    intro d hd hdx hr
    have h1 := inv_totient_sub_inv_le z (by linarith) d hd hr (hω_le d hd hdx)
    have h2 := card_primeFactors_le_log d (by omega)
    have h3 := hlog_le d hd hdx
    have h4 : 2 * (d.primeFactors.card : ℝ) / z ≤ 4 * L / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact le_trans h1 (div_le_div_of_nonneg_right h4 (by positivity))
  have hdxU : ∀ d ∈ Finset.Icc 1 U, (d : ℝ) ≤ x := fun d hd =>
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd).2) hU_le_x
  have hdxV : ∀ l ∈ Finset.Icc 1 Vc, (l : ℝ) ≤ x := fun l hl =>
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hl).2) hVc_le_x
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) hU_le_x
    linarith
  have hH_V : ∑ l ∈ Finset.Icc 1 Vc, (1 : ℝ) / (l : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le Vc
    have h2 : Real.log (Vc : ℝ) ≤ L := by
      by_cases hV0 : Vc = 0
      · rw [hV0]; simp; linarith
      · exact Real.log_le_log (by positivity) hVc_le_x
    linarith
  have hcoP : ∀ d, 1 ≤ d → (coP P d ↔ ∀ p ∈ d.primeFactors, z < (p : ℝ)) := by
    intro d hd
    rw [coP_P0_iff_pos (N := 1) (m := 1) (by linarith) hd (by norm_num)]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.coprime_one_right d⟩⟩
  have hnuz : ∀ d, 1 ≤ d → KcShiftP71.nuz z d = if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro d hd
    unfold KcShiftP71.nuz
    rw [Rz_eq_ite z (by linarith) d hd]
    split_ifs <;> simp
  -- Step 1
  have hS1_diff : |(∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ)) - TP P U| ≤ 8 * L ^ 2 / z := by
    unfold TP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |KcShiftP71.nuz z d / (d.totient : ℝ) - (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) / (d : ℝ)| ≤
          (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      rw [hnuz d hd1]
      by_cases hco : coP P d
      · rw [ite_eq_left hco]
        have hr := (hcoP d hd1).mp hco
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| * |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ 1 * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul hmu (htot d hd1 (hdxU d hd) hr) (abs_nonneg _) zero_le_one
          _ = (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [ite_eq_right hco, zero_div, zero_div, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 2 / z := by ring
  -- Step 2
  have hS2_diff : |(∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤
      8 * L ^ 3 / z := by
    unfold TlP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |KcShiftP71.nuz z d / (d.totient : ℝ) * Real.log (d : ℝ) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log (d : ℝ) / (d : ℝ)| ≤
          (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogdL := hlog_le d hd1 (hdxU d hd)
      rw [hnuz d hd1]
      by_cases hco : coP P d
      · rw [ite_eq_left hco]
        have hr := (hcoP d hd1).mp hco
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) * Real.log (d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hlogd0]
        calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
              |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ (1 * L) * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul (mul_le_mul hmu hlogdL hlogd0 zero_le_one)
                (htot d hd1 (hdxU d hd) hr) (abs_nonneg _) (by positivity)
          _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [ite_eq_right hco]; simp only [zero_div, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L ^ 2 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L ^ 2 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 3 / z := by ring
  -- Step 3 (directly for `l ∈ Icc 1 Vc`, using `U * Vc ≤ x`)
  set LamSum : ℝ := ∑ l ∈ Finset.Icc 1 Vc,
      (if coP P l then ArithmeticFunction.vonMangoldt l else 0) / (l : ℝ) with hLamSum
  have hLamSum_bounds : 0 ≤ LamSum ∧ LamSum ≤ 2 * L ^ 2 := by
    constructor
    · apply Finset.sum_nonneg; intro l _
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      · simp
    · calc LamSum ≤ ∑ l ∈ Finset.Icc 1 Vc, L * ((1 : ℝ) / (l : ℝ)) := by
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
            split_ifs
            · have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := l)
              have hlogl := hlog_le l hl1 (hdxV l hl)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_trans hΛ hlogl) (Nat.cast_nonneg _)
            · rw [zero_div]; positivity
        _ = L * ∑ l ∈ Finset.Icc 1 Vc, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hH_V hL0.le
        _ = 2 * L ^ 2 := by ring
  have hS3_diff : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
          ((d * l).totient : ℝ)) - LamSum * TP P U| ≤ 16 * L ^ 4 / z := by
    have hprod_eq : LamSum * TP P U = ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
        (if coP P (d * l) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
        else 0) := by
      unfold TP
      rw [hLamSum, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
      have hco_mul : coP P (d * l) ↔ coP P d ∧ coP P l := by
        unfold coP
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        simp only [Finset.mem_union]
        exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
          fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
      by_cases hdP : coP P d <;> by_cases hlP : coP P l
      · have hdl : coP P (d * l) := hco_mul.mpr ⟨hdP, hlP⟩
        rw [ite_eq_left hdP, ite_eq_left hlP, ite_eq_left hdl]
        push_cast; ring
      · have hdl : ¬ coP P (d * l) := fun h => hlP (hco_mul.mp h).2
        rw [ite_eq_right hlP, ite_eq_right hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [ite_eq_right hdP, ite_eq_right hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [ite_eq_right hdP, ite_eq_right hdl]; simp
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 Vc,
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ)) -
          (∑ l ∈ Finset.Icc 1 Vc,
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0))| ≤ (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hinner : ∀ l ∈ Finset.Icc 1 Vc,
          |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ) -
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0)| ≤ (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
        intro l hl
        obtain ⟨hl1, hlV⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlx : ((d * l : ℕ) : ℝ) ≤ x :=
          le_trans (by exact_mod_cast Nat.mul_le_mul hdU hlV) hUV_le_x
        rw [Rz_eq_ite z (by linarith) (d * l) hdl1]
        by_cases hco : coP P (d * l)
        · rw [ite_eq_left hco, ite_eq_left hco, mul_one]
          have hr := (hcoP (d * l) hdl1).mp hco
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log (hlog_le l hl1 (hdxV l hl))
          have heq : (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                (Nat.totient (d * l) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ) =
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                (1 / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg hΛ0]
          calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt l *
                |(1 : ℝ) / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)|
              ≤ (1 * L) * ((4 * L / z) / ((d * l : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul hmu hΛL hΛ0 zero_le_one)
                  (htot (d * l) hdl1 hdlx hr) (abs_nonneg _) (by positivity)
            _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
                push_cast; ring
        · rw [ite_eq_right hco, ite_eq_right hco]; simp only [mul_zero, zero_div, sub_zero, abs_zero]
          positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 Vc,
            ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / (l : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ∑ l ∈ Finset.Icc 1 Vc, (1 : ℝ) / (l : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH_V (by positivity)
        _ = (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 * L ^ 3 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (8 * L ^ 3 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 16 * L ^ 4 / z := by ring
  -- Step 4: the core estimate with general `δ = deltaR θ`
  set σ : ℝ := 1 / (4 * L ^ ζ') with hσdef
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt1 : σ < 1 := by
    rw [hσdef, div_lt_one (by positivity)]; linarith
  have hσz : σ * Real.log z ≤ 1 / 4 := by
    rw [hlogz, hσdef]; field_simp; norm_num
  set V : ℕ := Nat.floor (Real.sqrt (U : ℝ)) with hVdef
  have hVV : V * V ≤ U := by
    have h1 : ((V * V : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have hle : (V : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (V : ℝ) * (V : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hV_ge : x ^ (δ / 3) ≤ (V : ℝ) := by
    have hxδ6 : (4 : ℝ) ≤ x ^ (δ / 6) := by
      rw [Real.rpow_def_of_pos hxpos]
      have h1 : 4 ≤ L * (δ / 6) := by
        have h2 : 24 ≤ L * δ := (div_le_iff₀ hδ_pos).mp hL_δ
        linarith
      have h2 := Real.add_one_le_exp (L * (δ / 6))
      linarith
    have hU_ge : x ^ δ / 2 ≤ (U : ℝ) := by
      have h1 : x ^ δ - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ x ^ δ := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show δ / 6 ≤ δ by linarith)
        linarith
      linarith
    have hsqrt_ge : 2 * x ^ (δ / 3) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow : (2 * x ^ (δ / 3)) ^ 2 = 4 * x ^ (2 * δ / 3) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast (x ^ (δ / 3)), ← Real.rpow_mul hxpos.le]
        congr 2; push_cast; ring
      rw [hpow]
      have hstep : 4 * x ^ (2 * δ / 3) ≤ x ^ (δ / 6) * x ^ (2 * δ / 3) :=
        mul_le_mul_of_nonneg_right hxδ6 (by positivity)
      have hstep2 : x ^ (δ / 6) * x ^ (2 * δ / 3) = x ^ (5 * δ / 6) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hstep3 : 2 * x ^ (5 * δ / 6) ≤ x ^ δ := by
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ x ^ (δ / 6) by linarith)
          (show 0 ≤ x ^ (5 * δ / 6) by positivity)
        rw [← Real.rpow_add hxpos] at hmul
        convert hmul using 2; ring
      linarith
    have hVlt := Nat.sub_one_lt_floor (Real.sqrt (U : ℝ))
    have h1le : (1 : ℝ) ≤ x ^ (δ / 3) := Real.one_le_rpow hx1 (by positivity)
    linarith
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) := le_trans (Real.one_le_rpow hx1 (by positivity)) hV_ge
    exact_mod_cast h1
  obtain ⟨hTP, hTlP⟩ := hcore P σ hσ_pos hσ_lt1 U V hV1 hVV
  have hPiP_le : PiP P (1 - σ) ≤ C1 * L ^ 3 := by
    have h1 := hPiPb z σ hz4 hσ_pos hσz
    have h2 : Real.log z ^ 3 ≤ L ^ 3 := by
      rw [hlogz]
      apply pow_le_pow_left₀ (by positivity)
      conv_rhs => rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC1.le)
  have hV_decay : (V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ) ≤ 2 * L ^ (-(A + 7)) := by
    have h1 : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ (x ^ (δ / 3)) ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by norm_num)
      have hb : (x ^ (δ / 3)) ^ (-(1 : ℝ) / 40) = (Real.exp ((δ / 120) * L))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1; rw [← hLdef]; ring
      rw [hb] at ha
      have hc := hLv L hL_Lv
      rw [Real.rpow_one] at hc
      have hd : (Real.exp ((δ / 120) * L))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    have h2 : (V : ℝ) ^ (-σ) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-σ) ≤ (x ^ (δ / 3)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by linarith)
      have hb : (x ^ (δ / 3)) ^ (-σ) = (Real.exp ((δ / 12) * L ^ (1 - ζ')))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1
        rw [← hLdef, hσdef]
        have hLpow : L * (L ^ ζ')⁻¹ = L ^ (1 - ζ') := by
          rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
        calc L * (δ / 3 * -(1 / (4 * L ^ ζ'))) = -((δ / 12) * (L * (L ^ ζ')⁻¹)) := by ring
          _ = -((δ / 12) * L ^ (1 - ζ')) := by rw [hLpow]
      rw [hb] at ha
      have hc := hLs L hL_Ls
      have hd : (Real.exp ((δ / 12) * L ^ (1 - ζ')))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    linarith
  have hTP_le : |TP P U| ≤ 2 * Kc * C1 * L ^ (-(A + 4)) := by
    have h1 : Kc * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) * PiP P (1 - σ) ≤
        Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hV_decay (by linarith)
    have h2 : Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) = 2 * Kc * C1 * L ^ (-(A + 4)) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast]
      calc Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ (3 : ℝ))
          = 2 * Kc * C1 * (L ^ (-(A + 7)) * L ^ (3 : ℝ)) := by ring
        _ = 2 * Kc * C1 * L ^ (-(A + 4)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hTlP_le : |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-(A + 3)) := by
    have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
      have h2 : Real.log (U : ℝ) ≤ L := by
        by_cases hU0 : U = 0
        · rw [hU0]; simp; linarith
        · exact Real.log_le_log (by positivity) hU_le_x
      linarith
    have h1 : Kc * (1 + Real.log (U : ℝ)) * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) *
          PiP P (1 - σ) ≤
        Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      apply mul_le_mul _ hV_decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlogU (by linarith)
    have h2 : Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) =
        4 * Kc * C1 * L ^ (-(A + 3)) := by
      have hL4 : L * L ^ 3 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3)
          = 4 * Kc * C1 * (L ^ (-(A + 7)) * (L * L ^ 3)) := by ring
        _ = 4 * Kc * C1 * (L ^ (-(A + 7)) * L ^ (4 : ℝ)) := by rw [hL4]
        _ = 4 * Kc * C1 * L ^ (-(A + 3)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  -- Step 5: assemble `Bp2 - PiP P 1`
  set y : ℝ := Real.log (n : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.log_nonneg (by exact_mod_cast hn1)
  have hyL : y ≤ L := Real.log_le_log (by exact_mod_cast hn1) hnx
  have hBp_split : Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1 =
      y * ((∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ)) - TP P U) -
      ((∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U) -
      ((∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
          ((d * l).totient : ℝ)) - LamSum * TP P U) +
      (y - LamSum) * TP P U - (TlP P U + PiP P 1) := by
    unfold Bp2
    have hlin : (∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ))) =
        y * (∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ)) -
        (∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; rw [hydef]; ring
    rw [← hUdef, ← hVcdef, hlin]; ring
  have hL_pow_le : ∀ k : ℕ, (k : ℝ) ≤ 6 → L ^ k / z ≤ L ^ (-A) := by
    intro k hk
    have h1 : L ^ (A + (k : ℝ)) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 : L ^ k = L ^ (-A) * L ^ (A + (k : ℝ)) := by
      rw [← Real.rpow_add hL0, show -A + (A + (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
  have hBp_err : |Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1| ≤ (64 * Kc * C1 + 100) * L ^ (-A) := by
    rw [hBp_split]
    have ha1 : |y * ((∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ)) - TP P U)| ≤ 8 * L ^ (-A) := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |(∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ)) - TP P U|
          ≤ L * (8 * L ^ 2 / z) := mul_le_mul hyL hS1_diff (abs_nonneg _) hL0.le
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha2 : |(∑ d ∈ Finset.Icc 1 U, KcShiftP71.nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤
        8 * L ^ (-A) := by
      calc _ ≤ 8 * L ^ 3 / z := hS2_diff
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha3 : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 Vc,
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
            ((d * l).totient : ℝ)) - LamSum * TP P U| ≤ 16 * L ^ (-A) := by
      calc _ ≤ 16 * L ^ 4 / z := hS3_diff
        _ = 16 * (L ^ 4 / z) := by ring
        _ ≤ 16 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by norm_num)
    have ha4 : |(y - LamSum) * TP P U| ≤ 6 * Kc * C1 * L ^ (-A) := by
      rw [abs_mul]
      have hyLam : |y - LamSum| ≤ 3 * L ^ 2 := by
        rw [abs_le]
        have hLL : L ≤ L ^ 2 := by nlinarith
        constructor <;> linarith [hLamSum_bounds.1, hLamSum_bounds.2]
      calc |y - LamSum| * |TP P U|
          ≤ (3 * L ^ 2) * (2 * Kc * C1 * L ^ (-(A + 4))) :=
            mul_le_mul hyLam hTP_le (abs_nonneg _) (by positivity)
        _ = 6 * Kc * C1 * (L ^ 2 * L ^ (-(A + 4))) := by ring
        _ ≤ 6 * Kc * C1 * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have ha5 : |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-A) := by
      calc |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-(A + 3)) := hTlP_le
        _ ≤ 4 * Kc * C1 * L ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have htri : ∀ a b c d e : ℝ, |a - b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b - c + d - e| ≤ |a - b - c + d| + |e| := abs_sub _ _
        _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_add_le (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    have hLneg0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have hsum5 : 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1 * L ^ (-A) +
        4 * Kc * C1 * L ^ (-A) ≤ (64 * Kc * C1 + 100) * L ^ (-A) := by
      have hcoef : (32 + 10 * Kc * C1) ≤ (64 * Kc * C1 + 100) := by
        have : 0 ≤ Kc * C1 := by positivity
        linarith
      calc 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1 * L ^ (-A) +
            4 * Kc * C1 * L ^ (-A)
          = (32 + 10 * Kc * C1) * L ^ (-A) := by ring
        _ ≤ (64 * Kc * C1 + 100) * L ^ (-A) := mul_le_mul_of_nonneg_right hcoef hLneg0
    exact le_trans (htri _ _ _ _ _)
      (le_trans (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5) hsum5)
  -- Step 6: factor `N` into `N_z` (primes ≤ z) and `S_hi` (primes > z)
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  set S_lo : Finset ℕ := N.natAbs.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) with hS_lo
  set S_hi : Finset ℕ := N.natAbs.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z) with hS_hi
  set Nz : ℕ := ∏ p ∈ S_lo, p with hNzdef
  have hSlo_prime : ∀ p ∈ S_lo, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hNz_ne : Nz ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hSlo_prime p hp).ne_zero
  have hNz_pf : Nz.primeFactors = S_lo := Nat.primeFactors_prod hSlo_prime
  have h2_mem : 2 ∈ S_lo := by
    rw [hS_lo, Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨Nat.prime_two, ?_, hN0⟩, by norm_num; linarith⟩
    exact Int.natAbs_dvd_natAbs.mpr (even_iff_two_dvd.mp hNe)
  have hNz_even : Even (Nz : ℤ) := by
    rw [even_iff_two_dvd]
    exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ h2_mem)
  have hNz_dvd : Nz ∣ N.natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd N.natAbs)
  have hcop_z : Nat.Coprime a ((Nz : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hcop.coprime_dvd_right hNz_dvd
  have hVaZ_eq : VaZ z N a = VaZ z (Nz : ℤ) a := by
    unfold VaZ
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Int.natAbs_natCast]
    constructor
    · rintro ⟨⟨hp1, hpz⟩, hpp, hnd⟩
      refine ⟨⟨hp1, hpz⟩, hpp, fun hd => hnd ?_⟩
      exact hd.trans (Nat.mul_dvd_mul_left a hNz_dvd)
    · rintro ⟨⟨hp1, hpz⟩, hpp, hnd⟩
      refine ⟨⟨hp1, hpz⟩, hpp, fun hd => hnd ?_⟩
      rcases hpp.dvd_mul.mp hd with hpa | hpN
      · exact hpa.trans (Nat.dvd_mul_right a Nz)
      · have hpzR : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp hpz
        have hpS : p ∈ S_lo := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpN, hN0⟩, hpzR⟩
        exact (Finset.dvd_prod_of_mem _ hpS).trans (Nat.dvd_mul_left Nz a)
  have hNz_small : ∀ p ∈ Nz.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    rw [hNz_pf, hS_lo, Finset.mem_filter] at hp
    exact hp.2
  have hSa_z : VaZ z N a * EzM z Nz = Sa (Nz : ℤ) a := by
    rw [hVaZ_eq]
    have h := VaZ_mul_EzM z (by linarith) (Nz : ℤ) (by exact_mod_cast hNz_ne) hNz_even a
      (by omega) hcop_z (by
        intro p hp
        rw [Int.natAbs_natCast, Nat.primeFactors_mul (by omega) hNz_ne, Finset.mem_union] at hp
        rcases hp with hp | hp
        · exact hapf p hp
        · exact hNz_small p hp)
    simpa only [Int.natAbs_natCast] using h
  have hPiP1 : PiP P 1 ≤ C1 * L ^ 3 := le_trans (PiP_one_le P σ hσ_pos hσ_lt1) hPiP_le
  have hPiP1_nn : 0 ≤ PiP P 1 := PiP_nonneg P 1 one_pos
  have hEz_err : |PiP P 1 - EzM z Nz| ≤ 2 * C1 * L ^ (-A) := by
    rw [abs_sub_comm]
    refine le_trans (EzM_close z hz4 Nz hNz_ne hNz_small) ?_
    calc PiP P 1 * (2 / z) ≤ (C1 * L ^ 3) * (2 / z) :=
          mul_le_mul_of_nonneg_right hPiP1 (by positivity)
      _ = 2 * C1 * (L ^ 3 / z) := by ring
      _ ≤ 2 * C1 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by positivity)
  have hVa := VaZ_bounds z N a
  -- Compare `Sa N a` and `Sa (Nz : ℤ) a`
  set gfac : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 with hgfac
  have hSa_prod : Sa N a = Sa (Nz : ℤ) a * ∏ p ∈ S_hi, gfac p := by
    unfold Sa Ser
    simp only [Int.natAbs_natCast, hNz_pf]
    have hsplit : ∏ p ∈ N.natAbs.primeFactors, gfac p =
        (∏ p ∈ S_lo, gfac p) * (∏ p ∈ S_hi, gfac p) :=
      (Finset.prod_filter_mul_prod_filter_not N.natAbs.primeFactors (fun p : ℕ => (p : ℝ) ≤ z) gfac).symm
    change 2 * _ * (∏ p ∈ N.natAbs.primeFactors, gfac p) * _ =
      2 * _ * (∏ p ∈ S_lo, gfac p) * _ * (∏ p ∈ S_hi, gfac p)
    rw [hsplit]; ring
  have hprod_ge : 1 ≤ ∏ p ∈ S_hi, gfac p := by
    rw [show (1 : ℝ) = ∏ _p ∈ S_hi, (1 : ℝ) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
    have hgt : z < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp3 : 2 < p := by
      have : (2 : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast this
    simp only [hgfac, ite_eq_left hp3]
    rw [one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)]
    linarith
  have hprod_le : ∏ p ∈ S_hi, gfac p ≤ 1 + 8 * L / z := by
    have hterm : ∀ p ∈ S_hi, gfac p ≤ Real.exp (2 / z) := by
      intro p hp
      have hgt : z < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hp3 : 2 < p := by
        have : (2 : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
      simp only [hgfac, ite_eq_left hp3]
      have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
        field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
      have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / z := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith [Real.add_one_le_exp (2 / z)]
    have hnn : ∀ p ∈ S_hi, 0 ≤ gfac p := by
      intro p hp
      have hgt : z < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hp3 : 2 < p := by
        have : (2 : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
      simp only [hgfac, ite_eq_left hp3]
      exact div_nonneg (by linarith) (by linarith)
    have hcard : (S_hi.card : ℝ) ≤ 2 * L := by
      have hc1 : (S_hi.card : ℝ) ≤ (N.natAbs.primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hc2 := card_primeFactors_le_two_log hN1
      have hNx : (N.natAbs : ℝ) ≤ x := le_trans hNle (by
        conv_rhs => rw [← Real.rpow_one x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      have hc3 : Real.log (N.natAbs : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hN1) hNx
      linarith
    have hprod_exp : ∏ p ∈ S_hi, gfac p ≤ Real.exp (4 * L / z) := by
      calc ∏ p ∈ S_hi, gfac p ≤ ∏ _p ∈ S_hi, Real.exp (2 / z) :=
            Finset.prod_le_prod₀ hnn hterm
        _ = Real.exp ((S_hi.card : ℝ) * (2 / z)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp ((2 * L) * (2 / z)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ = Real.exp (4 * L / z) := by ring_nf
    have hu1 : 4 * L / z ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    calc ∏ p ∈ S_hi, gfac p ≤ Real.exp (4 * L / z) := hprod_exp
      _ ≤ 1 + 2 * (4 * L / z) := exp_le_one_add_two_mul (by positivity) hu1
      _ = 1 + 8 * L / z := by ring
  have hSaz_abs : |Sa (Nz : ℤ) a| ≤ 3 * C1 * L ^ 3 := by
    rw [← hSa_z, abs_mul, abs_of_nonneg hVa.1]
    have hEz_abs : |EzM z Nz| ≤ 3 * C1 * L ^ 3 := by
      have h1 : |EzM z Nz| ≤ |PiP P 1| + |PiP P 1 - EzM z Nz| := by
        have := abs_sub (PiP P 1) (PiP P 1 - EzM z Nz)
        simpa using this
      rw [abs_of_nonneg hPiP1_nn] at h1
      have hLA3 : L ^ (-A) ≤ L ^ 3 := by
        rw [← Real.rpow_natCast L 3]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h2C1 : 2 * C1 * L ^ (-A) ≤ 2 * C1 * L ^ 3 :=
        mul_le_mul_of_nonneg_left hLA3 (by linarith)
      linarith
    calc VaZ z N a * |EzM z Nz| ≤ 1 * (3 * C1 * L ^ 3) :=
          mul_le_mul hVa.2 hEz_abs (abs_nonneg _) zero_le_one
      _ = 3 * C1 * L ^ 3 := one_mul _
  have hSa_diff : |Sa (Nz : ℤ) a - Sa N a| ≤ 24 * C1 * L ^ (-A) := by
    rw [hSa_prod, show Sa (Nz : ℤ) a - Sa (Nz : ℤ) a * ∏ p ∈ S_hi, gfac p =
      -(Sa (Nz : ℤ) a * ((∏ p ∈ S_hi, gfac p) - 1)) by ring, abs_neg, abs_mul]
    have hdiff_le : |(∏ p ∈ S_hi, gfac p) - 1| ≤ 8 * L / z := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc |Sa (Nz : ℤ) a| * |(∏ p ∈ S_hi, gfac p) - 1|
        ≤ (3 * C1 * L ^ 3) * (8 * L / z) :=
          mul_le_mul hSaz_abs hdiff_le (abs_nonneg _) (by positivity)
      _ = 24 * C1 * (L ^ 4 / z) := by ring
      _ ≤ 24 * C1 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by positivity)
  -- Final assembly
  have hsplit_fin : VaZ z N a * Bp2 z (x ^ δ) (x ^ Vexp) n - Sa N a =
      VaZ z N a * ((Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1) + (PiP P 1 - EzM z Nz)) +
        (Sa (Nz : ℤ) a - Sa N a) := by
    rw [← hSa_z]; ring
  rw [hsplit_fin]
  have hpart1 : |VaZ z N a * ((Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1) + (PiP P 1 - EzM z Nz))| ≤
      (64 * Kc * C1 + 100 + 2 * C1) * L ^ (-A) := by
    rw [abs_mul, abs_of_nonneg hVa.1]
    calc VaZ z N a * |(Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1) + (PiP P 1 - EzM z Nz)|
        ≤ 1 * ((64 * Kc * C1 + 100) * L ^ (-A) + 2 * C1 * L ^ (-A)) :=
          mul_le_mul hVa.2 ((abs_add_le _ _).trans (add_le_add hBp_err hEz_err)) (abs_nonneg _)
            zero_le_one
      _ = (64 * Kc * C1 + 100 + 2 * C1) * L ^ (-A) := by ring
  calc |VaZ z N a * ((Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1) + (PiP P 1 - EzM z Nz)) +
          (Sa (Nz : ℤ) a - Sa N a)|
      ≤ |VaZ z N a * ((Bp2 z (x ^ δ) (x ^ Vexp) n - PiP P 1) + (PiP P 1 - EzM z Nz))| +
          |Sa (Nz : ℤ) a - Sa N a| := abs_add_le _ _
    _ ≤ (64 * Kc * C1 + 100 + 2 * C1) * L ^ (-A) + 24 * C1 * L ^ (-A) := add_le_add hpart1 hSa_diff
    _ = Ctot * L ^ (-A) := by ring

end

end KcShiftReg
