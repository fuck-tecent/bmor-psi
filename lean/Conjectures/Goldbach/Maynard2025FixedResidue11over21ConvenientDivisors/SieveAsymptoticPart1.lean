import Mathlib
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.GrhPrimeAp
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.GrhBridge
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Separation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SiegelWalfiszGrh
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BrunTypeI
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallTypeII
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TypeIIPrep



















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section






lemma h5SieveAsymptotic_brun_typeI_smooth_q1q2_le
    {a : ℤ} {A B₀ c₂ : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc2 : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ U L : ℝ) (U₁ U₂ L₁ L₂ : ℕ) (η : ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
        (1 : ℝ) / 2 ≤ U → 1 ≤ L → U * L ≤ c₂ * x →
        (Q₁ * Q₂) * U ≤ x ^ ((1 : ℝ) - 1 / 200) →
        1 ≤ U₁ → U₂ ≤ ⌊2 * U⌋₊ → 1 ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ Finset.Icc U₁ U₂, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
              η u * apWeightC a (q₁ * q₂) (u * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let B_f : ℝ := B₀ + 1
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity
  obtain ⟨C_br, hCbrPos, hBr⟩ := brun_typeI_smooth_apC a (ε := (1 : ℝ) / 400) (B₀ := B₀)
    (c_x := 2 * c₂) (A := A_up) (by norm_num) hB0 (by linarith) hAupPos
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 4 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      2 ≤ z0Param x ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 400) ∧ (2 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have h1 := z0Param_eventually_ge_log_rpow 1
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (2 : ℝ)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx3 hx16
    have hLog2 : 2 ≤ Real.log (2 * x) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (show (16 : ℝ) ≤ 2 * x by linarith)
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    rw [Real.rpow_one] at hx1
    exact ⟨hLog2.trans hx1, hx2, hx3⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  refine ⟨2 * (C_br + C_div), by positivity, max 16 x₁, le_max_left _ _, ?_⟩
  intro x Q₁ Q₂ U L U₁ U₂ L₁ L₂ η hx0 hQ1 hQ2 hQ11 hUhalf hL1 hUL hQU hU1 hU2 hL1_1 hL2 hDivη
  have hx16 : 16 ≤ x := (le_max_left 16 x₁).trans hx0
  obtain ⟨hz2, h4_400, h2_10⟩ := hx₁ x ((le_max_right 16 x₁).trans hx0)
  have hxPos : 0 < x := by linarith
  let I_U := Finset.Icc U₁ U₂
  let I_L := (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))
  let X : ℕ := ⌊4 * c₂ * x⌋₊
  let f_tot : ℕ → ℂ := restrictedConv I_U I_L η (fun _ => 1)
  have hXmem : ∀ u ∈ I_U, ∀ ℓ ∈ I_L, u * ℓ ∈ Finset.Icc 1 X := fun u hu ℓ hℓ => by
    have hu1 : 1 ≤ u := hU1.trans (Finset.mem_Icc.mp hu).1
    have hℓ1 : 1 ≤ ℓ := hL1_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have huLe : (u : ℝ) ≤ 2 * U := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hu).2.trans hU2)).trans (Nat.floor_le (by linarith))
    have hℓLe : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2.trans hL2)).trans (Nat.floor_le (by linarith))
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hℓ1, Nat.le_floor ?_⟩
    push_cast; linarith only [mul_le_mul huLe hℓLe (Nat.cast_nonneg _) (by linarith), hUL, show (2 * U) * (2 * L) = 4 * (U * L) by ring]
  have hSumEqTot : ∀ q : ℕ,
      (∑ u ∈ I_U, ∑ ℓ ∈ I_L, η u * apWeightC a q (u * ℓ)) = ∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n := fun q => by
    have h1 := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := fun _ => (1 : ℂ)) (w := apWeightC a q) hXmem
    simpa only [mul_one] using h1
  have hDivTot : DivisorBounded B_f f_tot := by
    have h := divisorBounded_restrictedConv (I₁ := I_U) (I₂ := I_L) (β := fun _ => (1 : ℂ)) hB0 le_rfl
      (fun u hu => hU1.trans (Finset.mem_Icc.mp hu).1)
      (fun ℓ hℓ => hL1_1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1)
      hDivη (fun _ _ => by simp only [norm_one, Real.rpow_zero, le_rfl])
    simpa only [add_zero, B_f] using h
  have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n‖) ≤
      C_br * x / (Real.log x) ^ A_up := by
    intro Q hQge hQle
    have hQleX : Q ≤ x := by
      calc Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x := by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (1 : ℝ) / 10 + 11 / 21 ≤ 1 by norm_num))
    have hKbrQ : (2 * U) * Q ≤ x ^ ((1 : ℝ) - 1 / 400) := by
      calc (2 * U) * Q ≤ (2 * U) * (2 * (Q₁ * Q₂)) := mul_le_mul_of_nonneg_left (by linarith only [hQle]) (by linarith)
        _ = 4 * ((Q₁ * Q₂) * U) := by ring
        _ ≤ x ^ ((1 : ℝ) / 400) * x ^ ((1 : ℝ) - 1 / 200) := mul_le_mul h4_400 hQU (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) - 1 / 400) := by rw [← Real.rpow_add hxPos]; congr 1; ring
    have hKbrLeX : 2 * U ≤ x := by
      have hQge1 : 1 ≤ Q := (one_le_mul_of_one_le_of_one_le hQ1 hQ2).trans hQge
      exact ((le_mul_of_one_le_right (by linarith only [hUhalf]) hQge1).trans hKbrQ).trans
        (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (show (1 : ℝ) - 1 / 400 ≤ 1 by norm_num)))
    have hEqBr : ∀ q : ℕ,
        (∑ n ∈ Finset.Icc 1 X, f_tot n * apWeightC a q n) =
        ∑ u ∈ Finset.Icc U₁ U₂, η u * ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          apWeightC a q (u * ℓ) := fun q => by
      rw [← hSumEqTot q]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
    simp_rw [hEqBr]
    exact hBr x (z0Param x) Q (2 * U) L U₁ U₂ L₁ L₂ η hx16 hz2 le_rfl
      (by nlinarith only [hQge, hQ1, hQ2]) hQleX (by linarith) hKbrLeX hL1
      (by linarith only [hUL, show (2 * U) * L = 2 * (U * L) by ring]) hKbrQ hU1
      (hU2.trans (Nat.floor_mono (by linarith))) hL1_1 hL2 hDivη
  have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
    (hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))) le_rfl hDivTot
  have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
    (by
      calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
        _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    le_rfl hDivTot
  dsimp only [I_U, I_L] at hSumEqTot
  simp_rw [hSumEqTot]
  exact sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
    (C_single := C_br) (C_div := C_div) hx16 hQ1 hQ2
    (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
    (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
    hDiv1 hDiv2






lemma h5SieveAsymptotic_lmm_typeI_smooth_q1q2_le
    (hSmooth : LemmaTripleSmoothHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 0 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ K N L : ℝ) (K₁ K₂ N₁ N₂ L₁ L₂ : ℕ) (η α : ℕ → ℂ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        1 ≤ K → (1 : ℝ) / 2 ≤ N → 1 ≤ L →
        c₁ * x ≤ K * N * L → K * N * L ≤ c₂ * x →
        x ^ ((1 : ℝ) / 7) ≤ K → K ≤ x ^ ((1 : ℝ) / 4 + 2 * internalEps ε) →
        N ≤ x ^ ((10 : ℝ) / 7 - 16 * internalEps ε) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) →
        ⌊K⌋₊ < K₁ → K₂ ≤ ⌊2 * K⌋₊ →
        ⌊N⌋₊ < N₁ → N₂ ≤ ⌊2 * N⌋₊ →
        ⌊L⌋₊ < L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        DivisorBounded B₀ η → DivisorBounded B₀ α →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ k ∈ Finset.Icc K₁ K₂, ∑ n ∈ Finset.Icc N₁ N₂,
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
                η k * α n * apWeightC a (q₁ * q₂) (k * n * ℓ)‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  let ε_s : ℝ := 5 * ε₁
  have hεsPos : 0 < ε_s := by dsimp [ε_s]; positivity
  have hεsLe : ε_s ≤ (1 : ℝ) / 1000 := by dsimp [ε_s]; linarith only [hε1Le]
  let B_f : ℝ := 2 * B₀ + 2
  let D_div : ℕ := 2 ^ (2 * ⌈B_f⌉₊) + 40
  let A_up : ℝ := 2 * A + (D_div : ℝ)
  have hAupPos : 0 < A_up := by dsimp [A_up]; positivity
  obtain ⟨C_sm, hCsmPos, hSm⟩ := lemmaTripleSmooth_gt_of_ge hSmooth ha hεsPos hεsLe hAupPos hB0 hc1 hc12
  obtain ⟨C_br, hCbrPos, x_br, hxBr16, hBr⟩ := h5SieveAsymptotic_brun_typeI_smooth_q1q2_le (a := a) (B₀ := 2 * B₀ + 1)
    (c₂ := 2 * c₂) hA (by linarith) (by linarith)
  obtain ⟨C_div, hCdivPos, hDiv⟩ := sum_tau_sq_apC_le_div_log a (B₀ := B_f) (c_x := 8 * c₂)
    (by dsimp [B_f]; linarith) (by linarith)
  have hEv : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 10) ∧
      (4 : ℝ) / c₁ < x ^ ((1 : ℝ) / 168) ∧
      (1 : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 8) ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 168)).eventually_gt_atTop (max (4 / c₁) (max (1 / c₁) 2))
    filter_upwards [h1, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have h4c : (4 : ℝ) / c₁ < x ^ ((1 : ℝ) / 168) := lt_of_le_of_lt (le_max_left _ _) hx
    have h1c : (1 : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 168) := ((le_max_left _ _).trans (le_max_right _ _)).trans hx.le
    have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 168) := ((le_max_right _ _).trans (le_max_right _ _)).trans hx.le
    refine ⟨h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)), h4c,
      h1c.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),
      h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))⟩
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let C_big : ℝ := max C_br (2 * (C_sm + C_div))
  refine ⟨C_big, lt_of_lt_of_le hCbrPos (le_max_left _ _), max x_br x₁, hxBr16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ K N L K₁ K₂ N₁ N₂ L₁ L₂ η α hx0 hReg hQlo hK1 hNhalf hL1 hKNLlo hKNLhi
    hK17 hKhi hNhi hK1_lt hK2le hN1_lt hN2le hL1_lt hL2le hDivη hDivα
  have hxBr : x_br ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := hxBr16.trans hxBr
  obtain ⟨h2_10, h4c168, h1c8, h2_100⟩ := hx₁ x ((le_max_right _ _).trans hx0)
  have hxPos : 0 < x := by linarith
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  by_cases hNsmall : N < x ^ ε_s
  ·
    let I_K := Finset.Icc K₁ K₂
    let I_N := Finset.Icc N₁ N₂
    let U_sc : ℝ := 2 * (K * N)
    let U_hi : ℕ := ⌊4 * (K * N)⌋₊
    let η' : ℕ → ℂ := restrictedConv I_K I_N η α
    have hMemU : ∀ k ∈ I_K, ∀ n ∈ I_N, k * n ∈ Finset.Icc 1 U_hi := fun k hk n hn => by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hkLe : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hk).2.trans hK2le)).trans (Nat.floor_le (by linarith))
      have hnLe : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hN2le)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hn1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul hkLe hnLe (Nat.cast_nonneg _) (by linarith), show (2 * K) * (2 * N) = 4 * (K * N) by ring]
    have hDivη' : DivisorBounded (2 * B₀ + 1) η' := by
      have h := divisorBounded_restrictedConv (I₁ := I_K) (I₂ := I_N) hB0 hB0
        (fun k hk => by have := (Finset.mem_Icc.mp hk).1; omega)
        (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega) hDivη hDivα
      simpa only [two_mul] using h
    have hSumEq : ∀ q : ℕ,
        (∑ k ∈ I_K, ∑ n ∈ I_N, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          η k * α n * apWeightC a q (k * n * ℓ)) =
        ∑ u ∈ Finset.Icc 1 U_hi, ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)),
          η' u * apWeightC a q (u * ℓ) := fun q => by
      have h1 := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := α)
        (w := fun u => ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), apWeightC a q (u * ℓ)) hMemU
      calc _ = ∑ k ∈ I_K, ∑ n ∈ I_N, η k * α n *
                ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), apWeightC a q ((k * n) * ℓ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
        _ = ∑ u ∈ Finset.Icc 1 U_hi, η' u *
              ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), apWeightC a q (u * ℓ) := h1
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
    have hQU : (Q₁ * Q₂) * U_sc ≤ x ^ ((1 : ℝ) - 1 / 200) := by
      dsimp [U_sc]
      calc (Q₁ * Q₂) * (2 * (K * N)) = 2 * (Q₁ * Q₂) * (K * N) := by ring
        _ ≤ x ^ ((1 : ℝ) / 100) * x ^ ((11 : ℝ) / 21) * (x ^ ((1 : ℝ) / 4 + 2 * ε₁) * x ^ (5 * ε₁)) :=
          mul_le_mul (mul_le_mul h2_100 hQ11 (by positivity) (by positivity))
            (mul_le_mul hKhi hNsmall.le (by linarith) (by positivity)) (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 100 + 11 / 21 + ((1 : ℝ) / 4 + 2 * ε₁ + 5 * ε₁)) := by
          rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
        _ ≤ x ^ ((1 : ℝ) - 1 / 200) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
    dsimp only [I_K, I_N] at hSumEq
    simp_rw [hSumEq]
    exact (hBr x Q₁ Q₂ U_sc L 1 U_hi L₁ L₂ η' hxBr hQ1 hQ2 hQ11 (by dsimp [U_sc]; nlinarith only [hK1, hNhalf])
      hL1 (by dsimp [U_sc]; linarith only [hKNLhi, show 2 * (K * N) * L = 2 * (K * N * L) by ring]) hQU
      le_rfl (by dsimp [U_hi, U_sc]; rw [show 2 * (2 * (K * N)) = 4 * (K * N) by ring])
      (by omega) hL2le hDivη').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hNeps : x ^ ε_s ≤ N := le_of_not_gt hNsmall
    let I_K := Finset.Icc K₁ K₂
    let I_N := Finset.Icc N₁ N₂
    let I_L := (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x))
    let J_KN := Finset.Icc 1 ⌊4 * (K * N)⌋₊
    let X : ℕ := ⌊8 * c₂ * x⌋₊
    let f_KN : ℕ → ℂ := restrictedConv I_K I_N η α
    let f_tot : ℕ → ℂ := restrictedConv J_KN I_L f_KN (fun _ => 1)
    have hJKN : ∀ k ∈ I_K, ∀ n ∈ I_N, k * n ∈ J_KN := fun k hk n hn => by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hkLe : (k : ℝ) ≤ 2 * K := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hk).2.trans hK2le)).trans (Nat.floor_le (by linarith))
      have hnLe : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hN2le)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hn1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul hkLe hnLe (Nat.cast_nonneg _) (by linarith), show (2 * K) * (2 * N) = 4 * (K * N) by ring]
    have hXmem : ∀ u ∈ J_KN, ∀ ℓ ∈ I_L, u * ℓ ∈ Finset.Icc 1 X := fun u hu ℓ hℓ => by
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hℓ1 : 1 ≤ ℓ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1; omega
      have huLe : (u : ℝ) ≤ 4 * (K * N) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      have hℓLe : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2.trans hL2le)).trans (Nat.floor_le (by linarith))
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hℓ1, Nat.le_floor ?_⟩
      push_cast; linarith only [mul_le_mul huLe hℓLe (Nat.cast_nonneg _) (by positivity), hKNLhi,
        show (4 * (K * N)) * (2 * L) = 8 * (K * N * L) by ring]
    have hSumEqTot : ∀ q : ℕ,
        (∑ k ∈ I_K, ∑ n ∈ I_N, ∑ ℓ ∈ I_L, η k * α n * apWeightC a q (k * n * ℓ)) =
        ∑ r ∈ Finset.Icc 1 X, f_tot r * apWeightC a q r := fun q => by
      have h1 : (∑ k ∈ I_K, ∑ n ∈ I_N, ∑ ℓ ∈ I_L, η k * α n * apWeightC a q (k * n * ℓ)) =
          ∑ u ∈ J_KN, f_KN u * (∑ ℓ ∈ I_L, apWeightC a q (u * ℓ)) := by
        calc _ = ∑ k ∈ I_K, ∑ n ∈ I_N, η k * α n * (∑ ℓ ∈ I_L, apWeightC a q ((k * n) * ℓ)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
          _ = _ := sum_mul_eq_sum_restrictedConv (f₁ := η) (f₂ := α)
              (w := fun u => ∑ ℓ ∈ I_L, apWeightC a q (u * ℓ)) hJKN
      rw [h1]
      have h2 := sum_mul_eq_sum_restrictedConv (f₁ := f_KN) (f₂ := fun _ => (1 : ℂ)) (w := apWeightC a q) hXmem
      calc _ = ∑ u ∈ J_KN, ∑ ℓ ∈ I_L, f_KN u * (1 : ℂ) * apWeightC a q (u * ℓ) :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := h2
    have hDivTot : DivisorBounded B_f f_tot := by
      have hKN := divisorBounded_restrictedConv (I₁ := I_K) (I₂ := I_N) hB0 hB0
        (fun k hk => by have := (Finset.mem_Icc.mp hk).1; omega)
        (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega) hDivη hDivα
      have h := divisorBounded_restrictedConv (I₁ := J_KN) (I₂ := I_L) (β := fun _ => (1 : ℂ)) (by linarith) le_rfl
        (fun u hu => (Finset.mem_Icc.mp hu).1)
        (fun ℓ hℓ => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1; omega) hKN
        (fun _ _ => by simp only [norm_one, Real.rpow_zero, le_rfl])
      simpa only [B_f, show B₀ + B₀ + 1 + 0 + 1 = 2 * B₀ + 2 by ring] using h
    have hQpos : 0 < Q₁ * Q₂ := by nlinarith only [hQ1, hQ2]
    have hKeps : x ^ ε_s ≤ K := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [ε_s]; linarith only [hε1Le])).trans hK17
    have hLeps : x ^ ε_s ≤ L := by
      have hQ15 : x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
        have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 15 / 8)
        rw [← Real.rpow_mul hxPos.le] at h
        convert h using 2; ring
      have hNle : N ≤ x ^ ((55 : ℝ) / 112 - 15 * ε₁) := by
        calc N ≤ x ^ ((10 : ℝ) / 7 - 16 * ε₁) / x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) :=
              hNhi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15)
          _ = x ^ ((55 : ℝ) / 112 - (241 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
          _ ≤ x ^ ((55 : ℝ) / 112 - 15 * ε₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hKNle : K * N ≤ x ^ ((83 : ℝ) / 112) := by
        calc K * N ≤ x ^ ((1 : ℝ) / 4 + 2 * ε₁) * x ^ ((55 : ℝ) / 112 - 15 * ε₁) :=
              mul_le_mul hKhi hNle (by linarith) (by positivity)
          _ = x ^ ((83 : ℝ) / 112 - 13 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
          _ ≤ x ^ ((83 : ℝ) / 112) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h1 : x ^ ε_s * (K * N) ≤ L * (K * N) := by
        have hc1ge : (1 : ℝ) ≤ c₁ * x ^ ((1 : ℝ) / 8) := by
          have := mul_le_mul_of_nonneg_left h1c8 hc1.le; rwa [mul_one_div_cancel hc1.ne'] at this
        calc x ^ ε_s * (K * N) ≤ x ^ ε_s * x ^ ((83 : ℝ) / 112) := mul_le_mul_of_nonneg_left hKNle (by positivity)
          _ = x ^ (5 * ε₁ + 83 / 112) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Le])
          _ = 1 * x ^ ((7 : ℝ) / 8) := (one_mul _).symm
          _ ≤ (c₁ * x ^ ((1 : ℝ) / 8)) * x ^ ((7 : ℝ) / 8) := mul_le_mul_of_nonneg_right hc1ge (by positivity)
          _ = c₁ * x := by rw [mul_assoc, ← Real.rpow_add hxPos]; norm_num
          _ ≤ K * N * L := hKNLlo
          _ = L * (K * N) := by ring
      exact le_of_mul_le_mul_right h1 (by nlinarith only [hK1, hNhalf])
    have hSingleQ : ∀ Q : ℝ, Q₁ * Q₂ ≤ Q → Q ≤ 2 * Q₁ * Q₂ →
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
          ‖∑ r ∈ Finset.Icc 1 X, f_tot r * apWeightC a q r‖) ≤
        C_sm * x / (Real.log x) ^ A_up := by
      intro Q hQge hQle
      have hQ34 : Q ≤ x ^ ((3 : ℝ) / 4) := by
        calc Q ≤ 2 * (Q₁ * Q₂) := by linarith only [hQle]
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hQN : Q * N ≤ 2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁) := by
        have hQ78 : x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
          have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 7 / 8)
          rw [← Real.rpow_mul hxPos.le] at h; convert h using 2; ring
        have hPowSplit : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
          calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) + (7 : ℝ) / 8) := by norm_num
            _ = (Q₁ * Q₂) ^ (1 : ℝ) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := Real.rpow_add hQpos _ _
            _ = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by rw [Real.rpow_one]
        calc Q * N ≤ (2 * (Q₁ * Q₂)) * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) :=
              mul_le_mul (by linarith only [hQle]) hNhi (by linarith) (by positivity)
          _ = 2 * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((7 : ℝ) / 8)) := by
              rw [hPowSplit]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hQpos _).ne']
          _ ≤ 2 * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ78) (by norm_num)
          _ = 2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 2; ring
      have h4cLt : 4 < c₁ * x ^ ((1 : ℝ) / 168) := by
        have := mul_lt_mul_of_pos_left h4c168 hc1; rwa [mul_div_cancel₀ _ hc1.ne'] at this
      have hQKL : Q * x ^ ε_s < K * L := by
        suffices h : (Q * x ^ ε_s) * N < (K * L) * N from lt_of_mul_lt_mul_right h (by linarith)
        calc (Q * x ^ ε_s) * N = (Q * N) * x ^ ε_s := by ring
          _ ≤ (2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁)) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_right hQN (by positivity)
          _ = 2 * x ^ ((111 : ℝ) / 112 - (169 : ℝ) / 16 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          _ ≤ 4 * x ^ ((167 : ℝ) / 168) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by linarith only [hε1Pos] : (111 : ℝ) / 112 - (169 : ℝ) / 16 * ε₁ ≤ 167 / 168)
            nlinarith only [h1, show (0 : ℝ) < x ^ ((167 : ℝ) / 168) by positivity]
          _ < (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ ((167 : ℝ) / 168) := mul_lt_mul_of_pos_right h4cLt (by positivity)
          _ = c₁ * x := by rw [mul_assoc, ← Real.rpow_add hxPos]; norm_num
          _ ≤ (K * L) * N := by linarith only [hKNLlo]
      have hK3Q : K ^ 3 * Q < L * x ^ (1 - ε_s) := by
        suffices h : (K ^ 3 * Q) * (K * N) < (L * x ^ (1 - ε_s)) * (K * N) from
          lt_of_mul_lt_mul_right h (by nlinarith only [hK1, hNhalf])
        have hK4 : K ^ 4 ≤ x ^ (1 + 8 * ε₁) := by
          have h := pow_le_pow_left₀ (by linarith) hKhi 4
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le] at h
          convert h using 2; push_cast; ring
        calc (K ^ 3 * Q) * (K * N) = K ^ 4 * (Q * N) := by ring
          _ ≤ x ^ (1 + 8 * ε₁) * (2 * x ^ ((111 : ℝ) / 112 - (249 : ℝ) / 16 * ε₁)) :=
            mul_le_mul hK4 hQN (mul_nonneg (by nlinarith only [hQge, hQ1, hQ2]) (by linarith only [hNhalf])) (by positivity)
          _ = 2 * x ^ (2 - (1 : ℝ) / 112 - (121 : ℝ) / 16 * ε₁) := by
            rw [mul_comm (x ^ _), mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          _ ≤ 4 * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
              (by linarith only [hε1Pos] : 2 - (1 : ℝ) / 112 - (121 : ℝ) / 16 * ε₁ ≤ 2 - 1 / 168 - 5 * ε₁)
            nlinarith only [h1, show (0 : ℝ) < x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) by positivity]
          _ < (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) := mul_lt_mul_of_pos_right h4cLt (by positivity)
          _ = (c₁ * x) * x ^ (1 - ε_s) := by
            calc (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁)
                = c₁ * x ^ ((1 : ℝ) / 168 + (2 - (1 : ℝ) / 168 - 5 * ε₁)) := by rw [mul_assoc, ← Real.rpow_add hxPos]
              _ = c₁ * x ^ ((1 : ℝ) + (1 - ε_s)) := by dsimp [ε_s]; congr 2; ring
              _ = c₁ * (x ^ (1 : ℝ) * x ^ (1 - ε_s)) := by rw [Real.rpow_add hxPos]
              _ = (c₁ * x) * x ^ (1 - ε_s) := by rw [Real.rpow_one]; ring
          _ ≤ (L * x ^ (1 - ε_s)) * (K * N) := by
            have hEq : (L * x ^ (1 - ε_s)) * (K * N) = (K * N * L) * x ^ (1 - ε_s) := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right hKNLlo (by positivity)
      have hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε_s) := by
        suffices h : (K * Q ^ 2) * (K * N) < (L * x ^ (1 - ε_s)) * (K * N) from
          lt_of_mul_lt_mul_right h (by nlinarith only [hK1, hNhalf])
        have hK2 : K ^ 2 ≤ x ^ ((1 : ℝ) / 2 + 4 * ε₁) := by
          have h := pow_le_pow_left₀ (by linarith) hKhi 2
          rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxPos.le] at h
          convert h using 2; push_cast; ring
        have hQ2N : Q ^ 2 * N ≤ 4 * x ^ ((251 : ℝ) / 168 - 16 * ε₁) := by
          have hQ18 : (Q₁ * Q₂) ^ ((1 : ℝ) / 8) ≤ x ^ ((11 : ℝ) / 168) := by
            have h := Real.rpow_le_rpow hQpos.le hQ11 (by norm_num : (0 : ℝ) ≤ 1 / 8)
            rw [← Real.rpow_mul hxPos.le] at h
            simpa only [show (11 : ℝ) / 21 * (1 / 8) = 11 / 168 by norm_num] using h
          have hPow : (Q₁ * Q₂) ^ (2 : ℕ) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_sub hQpos]; norm_num
          calc Q ^ 2 * N ≤ (2 * (Q₁ * Q₂)) ^ 2 * (x ^ ((10 : ℝ) / 7 - 16 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) :=
                mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith only [hQle]) 2) hNhi (by linarith) (by positivity)
            _ = 4 * ((Q₁ * Q₂) ^ (2 : ℕ) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)) * x ^ ((10 : ℝ) / 7 - 16 * ε₁) := by ring
            _ = 4 * (Q₁ * Q₂) ^ ((1 : ℝ) / 8) * x ^ ((10 : ℝ) / 7 - 16 * ε₁) := by rw [hPow]
            _ ≤ 4 * x ^ ((11 : ℝ) / 168) * x ^ ((10 : ℝ) / 7 - 16 * ε₁) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ18 (by norm_num)) (by positivity)
            _ = 4 * x ^ ((251 : ℝ) / 168 - 16 * ε₁) := by rw [mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
        calc (K * Q ^ 2) * (K * N) = K ^ 2 * (Q ^ 2 * N) := by ring
          _ ≤ x ^ ((1 : ℝ) / 2 + 4 * ε₁) * (4 * x ^ ((251 : ℝ) / 168 - 16 * ε₁)) :=
            mul_le_mul hK2 hQ2N (by positivity) (by positivity)
          _ = 4 * x ^ (2 - (1 : ℝ) / 168 - 12 * ε₁) := by
            rw [mul_comm (x ^ _), mul_assoc, ← Real.rpow_add hxPos]; congr 2; ring
          _ ≤ 4 * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hε1Pos])) (by norm_num)
          _ < (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁) := mul_lt_mul_of_pos_right h4cLt (by positivity)
          _ = (c₁ * x) * x ^ (1 - ε_s) := by
            calc (c₁ * x ^ ((1 : ℝ) / 168)) * x ^ (2 - (1 : ℝ) / 168 - 5 * ε₁)
                = c₁ * x ^ ((1 : ℝ) / 168 + (2 - (1 : ℝ) / 168 - 5 * ε₁)) := by rw [mul_assoc, ← Real.rpow_add hxPos]
              _ = c₁ * x ^ ((1 : ℝ) + (1 - ε_s)) := by dsimp [ε_s]; congr 2; ring
              _ = c₁ * (x ^ (1 : ℝ) * x ^ (1 - ε_s)) := by rw [Real.rpow_add hxPos]
              _ = (c₁ * x) * x ^ (1 - ε_s) := by rw [Real.rpow_one]; ring
          _ ≤ (L * x ^ (1 - ε_s)) * (K * N) := by
            have hEq : (L * x ^ (1 - ε_s)) * (K * N) = (K * N * L) * x ^ (1 - ε_s) := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right hKNLlo (by positivity)
      let η' : ℕ → ℂ := fun k => if k ∈ I_K then η k else 0
      let α' : ℕ → ℂ := fun n => if n ∈ I_N then α n else 0
      have hDivη' : DivisorBounded B₀ η' := fun u hu => by
        dsimp [η']; split_ifs
        · exact hDivη u hu
        · rw [norm_zero]; positivity
      have hDivα' : DivisorBounded B₀ α' := fun u hu => by
        dsimp [α']; split_ifs
        · exact hDivα u hu
        · rw [norm_zero]; positivity
      have hEqSm : ∀ q : ℕ,
          (∑ r ∈ Finset.Icc 1 X, f_tot r * apWeightC a q r) =
          ∑ k ∈ dyadicIoc K, ∑ n ∈ dyadicIoc N,
            ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGt (z0Param x)), η' k * α' n * apWeightC a q (k * n * ℓ) := fun q => by
        rw [← hSumEqTot q]
        have hSubK : I_K ⊆ dyadicIoc K := fun u hu =>
          Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hK1_lt (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hK2le⟩
        have hSubN : I_N ⊆ dyadicIoc N := fun u hu =>
          Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hN1_lt (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hN2le⟩
        rw [← Finset.sum_subset hSubK (fun k _ hkNot =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp only [η', hkNot, ↓reduceIte, zero_mul])]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_subset hSubN (fun n _ hnNot =>
          Finset.sum_eq_zero fun _ _ => by simp only [α', hnNot, ↓reduceIte, mul_zero, zero_mul])]
        exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun _ _ => by
          simp only [η', α', hk, hn, ↓reduceIte]
      simp_rw [hEqSm]
      exact hSm x Q K L N hx16 (by nlinarith only [hQge, hQ1, hQ2]) hQ34
        (by linarith only [hKNLlo, show K * L * N = K * N * L by ring])
        (by linarith only [hKNLhi, show K * L * N = K * N * L by ring])
        hKeps hLeps hNeps hQKL hK3Q hKQ2 η' α' hDivη' hDivα' L₁ L₂ hL1_lt hL2le
    have hDiv1 := hDiv x (Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (hQ11.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))) le_rfl hDivTot
    have hDiv2 := hDiv x (2 * Q₁ * Q₂) X f_tot hx16 (by nlinarith only [hQ1, hQ2])
      (by
        calc 2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
          _ ≤ x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) := mul_le_mul h2_10 hQ11 (by positivity) (by positivity)
          _ = x ^ ((1 : ℝ) / 10 + 11 / 21) := (Real.rpow_add hxPos _ _).symm
          _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num))
      le_rfl hDivTot
    dsimp only [I_K, I_N, I_L] at hSumEqTot
    simp_rw [hSumEqTot]
    exact (sum_q1q2_le_of_single_q_log_saving (B₀ := B_f) (A := A)
      (C_single := C_sm) (C_div := C_div) hx16 hQ1 hQ2
      (hSingleQ (Q₁ * Q₂) le_rfl (by nlinarith only [hQ1, hQ2]))
      (hSingleQ (2 * Q₁ * Q₂) (by nlinarith only [hQ1, hQ2]) le_rfl)
      hDiv1 hDiv2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity))




lemma z0Param_eventually_le_rpow_17 :
    ∀ᶠ x : ℝ in atTop, z0Param x ≤ x ^ ((1 : ℝ) / 7) := by
  have hLogBig : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 2)
  filter_upwards [hLogBig, eventually_ge_atTop (16 : ℝ)] with x hLog2 hx16
  have hLL2 : 2 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 2) hLog2
    rwa [Real.log_exp] at this
  have hCube : (8 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hLL2 3
    linarith only [h1, show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hExp : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 / 7 := by
    have h1 : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) hCube
    linarith only [h1]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) hExp



lemma y1Param_bounds_of_region {x ε Q₁ Q₂ : ℝ} (hε : 0 < ε) (hx16 : 16 ≤ x)
    (hReg : MaynardModuliRegion x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂) :
    x ^ ((1 : ℝ) / 100) ≤ y1Param x ε Q₁ Q₂ ∧
    y1Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * internalEps ε) ∧
    y1Param x ε Q₁ Q₂ ≤ z1Param x ε ∧
    (Q₁ * Q₂) * y1Param x ε Q₁ Q₂ ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * internalEps ε) := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  have hxPos : 0 < x := by linarith only [hx16]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQpos : 0 < Q₁ * Q₂ := by nlinarith only [hQ1, hQ2]
  have hQ11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  have hQ15hi : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ x ^ ((55 : ℝ) / 56) := by
    have h := Real.rpow_le_rpow hQpos.le hQ11 (by norm_num : (0 : ℝ) ≤ 15 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    simpa only [show (11 : ℝ) / 21 * (15 / 8) = 55 / 56 by norm_num] using h
  have hQ15lo : x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((15 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 15 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    convert h using 2; ring
  have hQ78lo : x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) ≤ (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow (by positivity) hQlo (by norm_num : (0 : ℝ) ≤ 7 / 8)
    rw [← Real.rpow_mul hxPos.le] at h
    convert h using 2; ring
  have hY1lo : x ^ ((1 : ℝ) / 100) ≤ y1Param x ε Q₁ Q₂ := by
    dsimp [y1Param]
    calc x ^ ((1 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 56 - 20 * ε₁) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Le])
      _ = x ^ (1 - 20 * ε₁) / x ^ ((55 : ℝ) / 56) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
      _ ≤ x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15hi
  have hY1hi : y1Param x ε Q₁ Q₂ ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := by
    dsimp [y1Param]
    calc x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8)
          ≤ x ^ (1 - 20 * ε₁) / x ^ ((15 : ℝ) / 16 - (15 : ℝ) / 16 * ε₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ15lo
      _ = x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
  have hY1z1 : y1Param x ε Q₁ Q₂ ≤ z1Param x ε :=
    hY1hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε1Pos]))
  have hQY1 : (Q₁ * Q₂) * y1Param x ε Q₁ Q₂ ≤ x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) := by
    dsimp [y1Param]
    have hPowSplit : (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
      calc (Q₁ * Q₂) ^ ((15 : ℝ) / 8) = (Q₁ * Q₂) ^ ((1 : ℝ) + (7 : ℝ) / 8) := by norm_num
        _ = (Q₁ * Q₂) ^ (1 : ℝ) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := Real.rpow_add hQpos _ _
        _ = (Q₁ * Q₂) * (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by rw [Real.rpow_one]
    calc (Q₁ * Q₂) * (x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8))
          = x ^ (1 - 20 * ε₁) / (Q₁ * Q₂) ^ ((7 : ℝ) / 8) := by
            rw [hPowSplit]; field_simp [hQpos.ne', (Real.rpow_pos_of_pos hQpos _).ne']
      _ ≤ x ^ (1 - 20 * ε₁) / x ^ ((7 : ℝ) / 16 - (7 : ℝ) / 16 * ε₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ78lo
      _ = x ^ ((9 : ℝ) / 16 - (313 : ℝ) / 16 * ε₁) := by rw [← Real.rpow_sub hxPos]; congr 1; ring
  exact ⟨hY1lo, hY1hi, hY1z1, hQY1⟩


lemma buchstab_tterm_sum_eq {z₀ z₁ y : ℝ} (hy : 1 ≤ y) {u L U : ℕ} (hu : 1 ≤ u) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
          if u * d * ℓ ∈ Finset.Icc L U then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * ℓ) else 0 := by
  have h1 :
      (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGt z₀ (m / d) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ x ∈ ((Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U)).sigma
          (fun m => (m.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y)).filter (fun d => IsRoughGt z₀ (m / d))),
        (buchstabAlpha z₀ z₁ x.2 : ℂ) * w (u * x.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]; symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 :
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (IsRoughGt z₀),
          if u * d * ℓ ∈ Finset.Icc L U then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * ℓ) else 0) =
      ∑ y' ∈ ((Finset.Icc 1 ⌊y⌋₊) ×ˢ (Finset.Icc 1 U).filter (IsRoughGt z₀)).filter
          (fun p => u * p.1 * p.2 ∈ Finset.Icc L U),
        (buchstabAlpha z₀ z₁ y'.1 : ℂ) * w (u * y'.1 * y'.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [h1, h2]
  refine Finset.sum_nbij (fun x => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hmd
    obtain ⟨hmF, hdF⟩ := Finset.mem_sigma.mp hmd
    obtain ⟨hmI, humI⟩ := Finset.mem_filter.mp hmF
    obtain ⟨hdF1, hRough⟩ := Finset.mem_filter.mp hdF
    obtain ⟨hdDiv, hdy⟩ := Finset.mem_filter.mp hdF1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hdDvd : d ∣ m := (Nat.mem_divisors.mp hdDiv).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdDvd hm1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdDvd
    have hℓ1 : 1 ≤ m / d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hℓU : m / d ≤ U := (Nat.div_le_self m d).trans (Finset.mem_Icc.mp hmI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdy⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, hℓU⟩, hRough⟩⟩, ?_⟩
    rwa [mul_assoc, hmul]
  · rintro ⟨m₁, d₁⟩ h1 ⟨m₂, d₂⟩ h2 heq
    dsimp only at heq
    obtain ⟨hdEq, hdivEq⟩ := Prod.mk.inj heq
    have hd1Dvd : d₁ ∣ m₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).1).1
    have hd2Dvd : d₂ ∣ m₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1).1).1
    have hmEq : m₁ = m₂ := by rw [← Nat.mul_div_cancel' hd1Dvd, ← Nat.mul_div_cancel' hd2Dvd, hdivEq, hdEq]
    subst hmEq; subst hdEq; rfl
  · rintro ⟨d, ℓ⟩ hp
    obtain ⟨hpP, hudℓ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hdI, hℓF⟩ := Finset.mem_product.mp hpP
    obtain ⟨hℓI, hRough⟩ := Finset.mem_filter.mp hℓF
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓI).1
    have hm1 : 1 ≤ d * ℓ := Nat.mul_pos hd1 hℓ1
    have hmU : d * ℓ ≤ U := (Nat.le_mul_of_pos_left (d * ℓ) hu).trans (by rw [← mul_assoc]; exact (Finset.mem_Icc.mp hudℓ).2)
    have hdy : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le (by linarith only [hy]))
    refine ⟨⟨d * ℓ, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmU⟩,
      by rwa [← mul_assoc]⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d ℓ, Nat.mul_ne_zero (by omega) (by omega)⟩, hdy⟩,
      by rwa [Nat.mul_div_cancel_left ℓ hd1]⟩⟩, ?_⟩
    simp only [Nat.mul_div_cancel_left ℓ hd1]
  · rintro ⟨m, d⟩ hmd
    have hdDvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hmd).2).1).1).1
    rw [mul_assoc, Nat.mul_div_cancel' hdDvd]


lemma buchstab_vterm_sum_eq {z₀ z₁ y : ℝ} (_hz : z₀ ≤ z₁) (hy : 1 ≤ y) {u L U : ℕ} (hu : 1 ≤ u) (w : ℕ → ℂ) :
    (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
            (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ u * d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * p * n) else 0 := by
  have h1 :
      (∑ m ∈ (Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U),
        (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          ∑ d ∈ (m / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
            (buchstabAlpha z₀ z₁ d : ℂ) * (if IsRoughGe (p : ℝ) (m / (d * p)) then (1 : ℂ) else 0)) * w (u * m)) =
      ∑ x ∈ (((Finset.Icc 1 U).filter (fun m => u * m ∈ Finset.Icc L U)).sigma
          (fun m => m.primeFactors.filter (fun p : ℕ => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁))).sigma
          (fun mp => ((mp.1 / mp.2).divisors.filter
            (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (mp.2 : ℝ) ∧ IsRoughGt (mp.2 : ℝ) d)).filter
            (fun d => IsRoughGe (mp.2 : ℝ) (mp.1 / (d * mp.2)))),
        (buchstabAlpha z₀ z₁ x.2 : ℂ) * w (u * x.1.1) := by
    rw [Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]; symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 :
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ u * d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha z₀ z₁ d : ℂ) * w (u * d * p * n) else 0) =
      ∑ t ∈ (((Finset.Icc 1 ⌊y⌋₊) ×ˢ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z₀ < (p : ℝ))) ×ˢ Finset.Icc 1 U).filter
          (fun t => y < (t.1.1 : ℝ) * (t.1.2 : ℝ) ∧ IsRoughGt (t.1.2 : ℝ) t.1.1 ∧
            IsRoughGe (t.1.2 : ℝ) t.2 ∧ u * t.1.1 * t.1.2 * t.2 ∈ Finset.Icc L U),
        (buchstabAlpha z₀ z₁ t.1.1 : ℂ) * w (u * t.1.1 * t.1.2 * t.2) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  rw [h1, h2]
  refine Finset.sum_nbij (fun x => ((x.2, x.1.2), x.1.1 / (x.2 * x.1.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, p⟩, d⟩ hx
    obtain ⟨hmp, hdF⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hmF, hpF⟩ := Finset.mem_sigma.mp hmp
    obtain ⟨hmI, humI⟩ := Finset.mem_filter.mp hmF
    obtain ⟨hpPf, hpGt, hpLe⟩ := Finset.mem_filter.mp hpF
    obtain ⟨hdF1, hRoughN⟩ := Finset.mem_filter.mp hdF
    obtain ⟨hdDiv, hdy, hdpy, hRoughD⟩ := Finset.mem_filter.mp hdF1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpPf
    have hpDvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpPf
    have hdDvdMp : d ∣ m / p := (Nat.mem_divisors.mp hdDiv).1
    have hdpDvd : d * p ∣ m := by
      obtain ⟨k, hk⟩ := hdDvdMp
      exact ⟨k, by have := Nat.mul_div_cancel' hpDvd; rw [hk] at this; linarith⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ((dvd_mul_right d p).trans hdpDvd) hm1
    have hmul : (d * p) * (m / (d * p)) = m := Nat.mul_div_cancel' hdpDvd
    have hn1 : 1 ≤ m / (d * p) := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
    have hnU : m / (d * p) ≤ U := (Nat.div_le_self m (d * p)).trans (Finset.mem_Icc.mp hmI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdy⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPr.pos, Nat.le_floor hpLe⟩, hpPr, hpGt⟩⟩,
      Finset.mem_Icc.mpr ⟨hn1, hnU⟩⟩, hdpy, hRoughD, hRoughN, ?_⟩
    have hEq : u * d * p * (m / (d * p)) = u * m := by
      calc u * d * p * (m / (d * p)) = u * ((d * p) * (m / (d * p))) := by ring
        _ = u * m := by rw [hmul]
    rwa [hEq]
  · rintro ⟨⟨m₁, p₁⟩, d₁⟩ h1 ⟨⟨m₂, p₂⟩, d₂⟩ h2 heq
    dsimp only at heq
    obtain ⟨hdpEq, hdivEq⟩ := Prod.mk.inj heq
    obtain ⟨hdEq, hpEq⟩ := Prod.mk.inj hdpEq
    have hDvd : ∀ (m p d : ℕ), p ∣ m → d ∣ m / p → d * p ∣ m := fun m p d hpm hdmp => by
      obtain ⟨k, hk⟩ := hdmp; exact ⟨k, by have := Nat.mul_div_cancel' hpm; rw [hk] at this; linarith⟩
    have h1Dvd : d₁ * p₁ ∣ m₁ := hDvd m₁ p₁ d₁
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h1).1).2).1)
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).1).1
    have h2Dvd : d₂ * p₂ ∣ m₂ := hDvd m₂ p₂ d₂
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h2).1).2).1)
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1).1).1
    have hmEq : m₁ = m₂ := by rw [← Nat.mul_div_cancel' h1Dvd, ← Nat.mul_div_cancel' h2Dvd, hdivEq, hdEq, hpEq]
    subst hmEq; subst hpEq; subst hdEq; rfl
  · rintro ⟨⟨d, p⟩, n⟩ ht
    obtain ⟨htP, hdpy, hRoughD, hRoughN, hudpn⟩ := Finset.mem_filter.mp ht
    obtain ⟨hdpP, hnI⟩ := Finset.mem_product.mp htP
    obtain ⟨hdI, hpF⟩ := Finset.mem_product.mp hdpP
    obtain ⟨hpI, hpPr, hpGt⟩ := Finset.mem_filter.mp hpF
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hm1 : 1 ≤ d * p * n := Nat.mul_pos (Nat.mul_pos hd1 hpPr.pos) hn1
    have hmU : d * p * n ≤ U :=
      (Nat.le_mul_of_pos_left (d * p * n) hu).trans (by
        have hEq : u * (d * p * n) = u * d * p * n := by ring
        rw [hEq]; exact (Finset.mem_Icc.mp hudpn).2)
    have hdy : (d : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le (by linarith only [hy]))
    have hpz1 : (p : ℝ) ≤ z₁ := by
      have hz1nn : 0 ≤ z₁ := by
        by_contra hlt
        have hfl0 : ⌊z₁⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith only [hlt])
        have := (Finset.mem_Icc.mp hpI).2; rw [hfl0] at this; have := hpPr.pos; omega
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hz1nn)
    have hDivP : (d * p * n) / p = d * n := by
      rw [show d * p * n = p * (d * n) by ring, Nat.mul_div_cancel_left _ hpPr.pos]
    have hDivDP : (d * p * n) / (d * p) = n := Nat.mul_div_cancel_left n (Nat.mul_pos hd1 hpPr.pos)
    refine ⟨⟨⟨d * p * n, p⟩, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmU⟩, by rwa [show u * (d * p * n) = u * d * p * n by ring]⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, show p ∣ d * p * n from ⟨d * n, by ring⟩, (Nat.pos_iff_ne_zero.mp hm1)⟩, hpGt, hpz1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [hDivP]; exact dvd_mul_right d n,
        by rw [hDivP]; exact Nat.mul_ne_zero (by omega) (by omega)⟩, hdy, hdpy, hRoughD⟩,
        by rwa [hDivDP]⟩⟩, ?_⟩
    simp only [hDivDP]
  · rintro ⟨⟨m, p⟩, d⟩ hx
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).1).2).1
    have hdmp : d ∣ m / p := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1).1
    have hdp : d * p ∣ m := by obtain ⟨k, hk⟩ := hdmp; exact ⟨k, by have := Nat.mul_div_cancel' hpm; rw [hk] at this; linarith⟩
    have hEq : u * d * p * (m / (d * p)) = u * m := by
      calc u * d * p * (m / (d * p)) = u * ((d * p) * (m / (d * p))) := by ring
        _ = u * m := by rw [Nat.mul_div_cancel' hdp]
    rw [hEq]



end
end Conjectures.Goldbach.Maynard11over21
