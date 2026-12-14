import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFIReduction
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFICompletion
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFIExp
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFI0
















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice

open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIMellin
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform

noncomputable section




theorem schwartzPhi_fourier_any_decay (j : ℕ) :
    ∃ C_j : ℝ, 0 < C_j ∧ ∀ t : ℝ, t ≠ 0 →
      ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) t‖ ≤ C_j / |t| ^ j := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 (DICutoff.schwartzPhi DICutoff.order)
  obtain ⟨C, hC⟩ := g.decay' j 0
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
  have h1 := hC t
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  change |t| ^ j * ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) t‖ ≤ C at h1
  exact (le_div_iff₀' (pow_pos (abs_pos.mpr ht) j)).mpr (h1.trans (le_max_left _ _))

private lemma summable_tail_nat_rpow' {j : ℕ} (hj2 : 2 ≤ j) (L_cut : ℝ) :
    Summable (fun n : ℕ => if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(j : ℝ))) := by
    have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hj1
  exact hbase.of_nonneg_of_le
    (fun n => by split_ifs; exact Real.rpow_nonneg (Nat.cast_nonneg _) _; exact le_rfl)
    (fun n => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tail_nat_rpow_le' {j : ℕ} (hj2 : 2 ≤ j) {L_cut : ℝ} (hL : 1 ≤ L_cut) :
    (∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) ≤
      2 * L_cut ^ (1 - (j : ℝ)) := by
  have hsum_nat := summable_tail_nat_rpow' hj2 L_cut
  have hL_pos : 0 < L_cut := lt_of_lt_of_le zero_lt_one hL
  set N₀ : ℕ := ⌊L_cut⌋₊
  have hN0_gt : L_cut < ((N₀ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one L_cut
  have hN01_pos : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := lt_trans hL_pos hN0_gt
  have hsplit' : (∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) =
      ∑' k : ℕ, ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)) := by
    rw [← hsum_nat.sum_add_tsum_nat_add (N₀ + 1)]
    have h0 : (∑ n ∈ Finset.range (N₀ + 1), if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro n hn
      have hle : (n : ℝ) ≤ L_cut :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans (Nat.floor_le hL_pos.le)
      simp [not_lt.mpr hle]
    rw [h0, zero_add]
    refine tsum_congr fun k => ?_
    have hgt : L_cut < ((k + (N₀ + 1) : ℕ) : ℝ) :=
      lt_of_lt_of_le hN0_gt (by exact_mod_cast Nat.le_add_left (N₀ + 1) k)
    simp only [hgt, ↓reduceIte]
  have hsum_k : Summable (fun k : ℕ => ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) := by
    have h1 := (summable_nat_add_iff (N₀ + 1)).mpr hsum_nat
    exact h1.congr fun k => by
      have hgt : L_cut < ((k + (N₀ + 1) : ℕ) : ℝ) :=
        lt_of_lt_of_le hN0_gt (by exact_mod_cast Nat.le_add_left (N₀ + 1) k)
      simp only [hgt, ↓reduceIte]
  rw [hsplit', hsum_k.tsum_eq_zero_add]
  have hfirst : (((0 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤ L_cut ^ (1 - (j : ℝ)) := by
    simp only [Nat.zero_add]
    have h1 : ((N₀ + 1 : ℕ) : ℝ) ^ (-(j : ℝ)) ≤ L_cut ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg hN01_pos.le, Real.rpow_neg hL_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_le_rpow hL_pos.le hN0_gt.le (by positivity))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have htele : ∀ k : ℕ, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤
      (1 / ((j : ℝ) - 1)) *
        ((((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) := by
    intro k
    have ha : (0 : ℝ) < ((k + (N₀ + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + (N₀ + 1) by omega)
    have hb : ((k + (N₀ + 1) : ℕ) : ℝ) ≤ ((k + 1 + (N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show k + (N₀ + 1) ≤ k + 1 + (N₀ + 1) by omega)
    have hint : (∫ t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ), t ^ (-(j : ℝ))) =
        (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ) + 1) - ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ) + 1)) / (-(j : ℝ) + 1) := by
      apply integral_rpow; right; refine ⟨by linarith, ?_⟩
      rw [Set.uIcc_of_le hb]; intro h0; linarith [h0.1]
    have hge : (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤
        ∫ t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ), t ^ (-(j : ℝ)) := by
      have h1 : (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) =
          ∫ _t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ),
            (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 + (N₀ + 1) : ℕ) : ℝ) - ((k + (N₀ + 1) : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [h1]
      apply intervalIntegral.integral_mono_on hb intervalIntegrable_const
      · exact ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id fun t ht => by
          left; rw [Set.uIcc_of_le hb] at ht; linarith [ht.1])
      · intro t ht
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        rw [Real.rpow_neg (by positivity), Real.rpow_neg htpos.le,
          inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos htpos _)]
        exact Real.rpow_le_rpow htpos.le ht.2 (by positivity)
    refine hge.trans ?_
    rw [hint, show -(j : ℝ) + 1 = 1 - (j : ℝ) by ring]
    have hne : (j : ℝ) - 1 ≠ 0 := by linarith
    have hrew : ((((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)) - ((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) / (1 - (j : ℝ))) =
        (1 / ((j : ℝ) - 1)) * (((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)) - ((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) := by
      field_simp [hne, show (1 : ℝ) - (j : ℝ) ≠ 0 by linarith]; ring
    rw [hrew]
  have hsum_shift : Summable (fun k : ℕ => (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)))) :=
    (summable_nat_add_iff 1).mpr hsum_k
  have hrest : (∑' k : ℕ, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)))) ≤ L_cut ^ (1 - (j : ℝ)) := by
    refine hsum_shift.tsum_le_of_sum_range_le fun M => ?_
    calc (∑ k ∈ Finset.range M, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))))
        ≤ ∑ k ∈ Finset.range M, (1 / ((j : ℝ) - 1)) *
            ((((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) :=
          Finset.sum_le_sum fun k _ => htele k
      _ = (1 / ((j : ℝ) - 1)) *
            ((((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((M + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) := by
          rw [← Finset.mul_sum]; congr 1
          simpa [Nat.zero_add] using Finset.sum_range_sub' (fun k : ℕ => (((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) M
      _ ≤ (1 / ((j : ℝ) - 1)) * (((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (div_nonneg zero_le_one (by linarith))
      _ ≤ 1 * (L_cut ^ (1 - (j : ℝ))) := by
          have hj_inv : 1 / ((j : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hrpow : ((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ)) ≤ L_cut ^ (1 - (j : ℝ)) := by
            rw [show (1 : ℝ) - (j : ℝ) = -((j : ℝ) - 1) by ring,
              Real.rpow_neg hN01_pos.le, Real.rpow_neg hL_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _)
              (Real.rpow_le_rpow hL_pos.le hN0_gt.le (by linarith))
          exact mul_le_mul hj_inv hrpow (Real.rpow_nonneg hN01_pos.le _) zero_le_one
      _ = L_cut ^ (1 - (j : ℝ)) := one_mul _
  linarith



theorem high_freq_tail_any_j (j : ℕ) (hj2 : 2 ≤ j) :
    ∃ C_j : ℝ, 0 < C_j ∧
      ∀ {c B : ℕ} [NeZero c], 0 < B → ∀ {C D L_cut : ℝ},
        0 < C → 0 < D → 1 ≤ L_cut → (c : ℝ) ≤ 5 * C → ∀ (θ : ℝ) (b : ZMod c),
        ‖∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then
            (Real.fourierChar ((ℓ : ℝ) * θ) •
              (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
              Kloosterman.sum c (ℓ : ZMod c) b
          else 0‖ ≤
          C_j * (c : ℝ) * ((5 * (B : ℝ) * C / D) ^ j) * L_cut ^ (1 - (j : ℝ)) := by
  obtain ⟨C0, hC0, hdec⟩ := schwartzPhi_fourier_any_decay j
  refine ⟨4 * C0, by positivity, ?_⟩
  intro c B _ hB C D L_cut hC hD hL hc_le θ b
  have hc : 0 < c := NeZero.pos c
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set M_const : ℝ := C0 * (c : ℝ) * (5 * (B : ℝ) * C / D) ^ j
  have hM_nn : 0 ≤ M_const := by dsimp only [M_const]; positivity
  have hpt : ∀ ℓ : ℤ, ‖if L_cut < (ℓ.natAbs : ℝ) then
        (Real.fourierChar ((ℓ : ℝ) * θ) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
          Kloosterman.sum c (ℓ : ZMod c) b
      else 0‖ ≤
      if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0 := by
    intro ℓ; split_ifs with hgt
    · have hℓpos : (0 : ℝ) < (ℓ.natAbs : ℝ) := lt_trans (lt_of_lt_of_le zero_lt_one hL) hgt
      have hℓne : (ℓ : ℝ) ≠ 0 := by
        intro h0; have : ℓ = 0 := Int.cast_eq_zero.mp h0; simp [this] at hℓpos
      have harg_ne : ((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ) ≠ 0 :=
        mul_ne_zero (div_pos (div_pos hD hBR) hcR).ne' hℓne
      have habs : D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ) ≤ |((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)| := by
        rw [abs_mul, abs_of_pos (div_pos (div_pos hD hBR) hcR)]
        have hℓabs : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [hℓabs]
        have hden : (D / (B : ℝ)) / (5 * C) ≤ (D / (B : ℝ)) / (c : ℝ) :=
          div_le_div_of_nonneg_left (div_pos hD hBR).le hcR hc_le
        calc D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ)
            = ((D / (B : ℝ)) / (5 * C)) * (ℓ.natAbs : ℝ) := by ring
          _ ≤ ((D / (B : ℝ)) / (c : ℝ)) * (ℓ.natAbs : ℝ) := mul_le_mul_of_nonneg_right hden hℓpos.le
      have hph : ‖Real.fourierChar ((ℓ : ℝ) * θ) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))‖ =
          ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))‖ := by
        rw [fourierChar_smul_eq_phase, norm_mul, Additive.norm_phase, one_mul]
      rw [norm_mul, hph]
      have hft := (hdec _ harg_ne).trans
        (div_le_div_of_nonneg_left hC0.le (pow_pos (mul_pos (div_pos hD (by positivity)) hℓpos) j)
          (pow_le_pow_left₀ (by positivity) habs j))
      have hkl := DIPoisson.kloosterman_norm_le_modulus (ℓ : ZMod c) b
      calc ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) _‖ * ‖Kloosterman.sum c (ℓ : ZMod c) b‖
          ≤ (C0 / (D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ)) ^ j) * (c : ℝ) :=
            mul_le_mul hft hkl (norm_nonneg _) (by positivity)
        _ = M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) := by
            dsimp only [M_const]
            rw [mul_pow, div_pow, div_pow, Real.rpow_neg hℓpos.le, Real.rpow_natCast]
            field_simp [hD.ne', hBR.ne', hC.ne', hℓpos.ne']
    · simp
  have hsum_nat := summable_tail_nat_rpow' hj2 L_cut
  have hsM : Summable (fun n : ℕ => if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) :=
    (hsum_nat.mul_left M_const).congr fun n => by split_ifs <;> ring
  have hsum_int : Summable (fun ℓ : ℤ => if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · exact hsM.congr fun n => by simp only [Int.natAbs_natCast]
    · exact hsM.congr fun n => by simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hsum_lhs : Summable (fun ℓ : ℤ => ‖if L_cut < (ℓ.natAbs : ℝ) then
      (Real.fourierChar ((ℓ : ℝ) * θ) •
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        Kloosterman.sum c (ℓ : ZMod c) b
    else 0‖) := hsum_int.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  have htsum_int_le : (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) ≤
      4 * M_const * L_cut ^ (1 - (j : ℝ)) := by
    have h1 : (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) =
        (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) +
        (∑' n : ℕ, if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) := by
      have hna : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      have hsplit := tsum_of_nat_of_neg_add_one
        (f := fun ℓ : ℤ => if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0)
        (hsM.congr fun n => by simp only [Int.natAbs_natCast])
        (((summable_nat_add_iff 1).mpr hsM).congr fun n => by simp only [hna])
      rw [hsplit]
      refine congrArg₂ (· + ·) (tsum_congr fun n => by simp only [Int.natAbs_natCast])
        (tsum_congr fun n => by simp only [hna])
    have h2 : (∑' n : ℕ, if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) =
        ∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0 := by
      rw [hsM.tsum_eq_zero_add]
      have h0 : ¬ (L_cut < ((0 : ℕ) : ℝ)) := by simp; linarith
      simp only [h0, ↓reduceIte, zero_add]
    have h3 : (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) =
        M_const * ∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun n => by split_ifs <;> ring
    rw [h1, h2, h3]
    linarith [mul_le_mul_of_nonneg_left (tail_nat_rpow_le' hj2 hL) hM_nn]
  calc ‖∑' ℓ : ℤ, _‖
      ≤ ∑' ℓ : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0 :=
        hsum_lhs.tsum_le_tsum hpt hsum_int
    _ ≤ 4 * M_const * L_cut ^ (1 - (j : ℝ)) := htsum_int_le
    _ = (4 * C0) * (c : ℝ) * ((5 * (B : ℝ) * C / D) ^ j) * L_cut ^ (1 - (j : ℝ)) := by
        dsimp only [M_const]; ring



def dyadicIco (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

lemma dyadicIco_pairwiseDisjoint (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint dyadicIco := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
  obtain ⟨a1, b1⟩ := Finset.mem_Ico.mp h1
  obtain ⟨a2, b2⟩ := Finset.mem_Ico.mp h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
    omega

lemma biUnion_dyadicIco (K : ℕ) :
    (Finset.range K).biUnion dyadicIco = Finset.Ico 1 (2 ^ K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, dyadicIco]
    ext n; simp only [Finset.mem_union, Finset.mem_Ico]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega



def lScale (k : ℕ) : ℝ := if k = 0 then 1 else ((2 ^ k : ℕ) : ℝ) + 1 / 4

lemma one_le_lScale (k : ℕ) : 1 ≤ lScale k := by
  unfold lScale; split_ifs
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    linarith

lemma lScale_le (k : ℕ) : lScale k ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
  unfold lScale; split_ifs with hk
  · subst hk; norm_num
  · have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    linarith

lemma frequencyWindow_lScale (k : ℕ) :
    DIMellin.frequencyWindow (lScale k) =
      if k = 0 then Finset.Icc 1 2 else Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by
  have h1 : 0 ≤ lScale k := (zero_le_one).trans (one_le_lScale k)
  ext n
  have hmem : n ∈ DIMellin.frequencyWindow (lScale k) ↔
      lScale k ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * lScale k := by
    constructor
    · exact fun hn => frequencyWindow_bounds h1 hn
    · rintro ⟨hlo, hhi⟩
      have hpos : 1 ≤ n := by
        have : (1 : ℝ) ≤ (n : ℝ) := (one_le_lScale k).trans hlo
        exact_mod_cast this
      change n ∈ (Finset.Icc 1 ⌊2 * lScale k⌋₊).filter (fun m : ℕ => lScale k ≤ (m : ℝ))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hhi⟩, hlo⟩
  rw [hmem]
  split_ifs with hk
  · subst hk; simp only [lScale, ↓reduceIte, Finset.mem_Icc]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast (show (n : ℝ) ≤ 2 by linarith)⟩
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by norm_num; exact_mod_cast b⟩
  · simp only [lScale, hk, ↓reduceIte, Finset.mem_Ioc]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have hpowN : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    constructor
    · rintro ⟨a, b⟩
      have hlt : ((2 ^ k : ℕ) : ℝ) < (n : ℝ) := by linarith
      have hle : (n : ℝ) < ((2 ^ (k + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hlt, Nat.lt_succ_iff.mp (by exact_mod_cast hle)⟩
    · rintro ⟨a, b⟩
      have ha : ((2 ^ k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        have : 2 ^ k + 1 ≤ n := by omega
        exact_mod_cast this
      have hb : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast b
      exact ⟨by linarith, by linarith⟩

lemma lScale_pairwiseDisjoint (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fun k => DIMellin.frequencyWindow (lScale k)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
  rw [frequencyWindow_lScale] at h1 h2
  split_ifs at h1 h2 with hk1 hk2 hk2
  · exact hne (hk1.trans hk2.symm)
  · have hb1 := (Finset.mem_Icc.mp h1).2
    have ha2 := (Finset.mem_Ioc.mp h2).1
    have h2 : 2 ≤ 2 ^ k₂ := by
      have : 1 ≤ k₂ := Nat.pos_of_ne_zero hk2
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) this
    omega
  · have hb2 := (Finset.mem_Icc.mp h2).2
    have ha1 := (Finset.mem_Ioc.mp h1).1
    have h2 : 2 ≤ 2 ^ k₁ := by
      have : 1 ≤ k₁ := Nat.pos_of_ne_zero hk1
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) this
    omega
  · obtain ⟨a1, b1⟩ := Finset.mem_Ioc.mp h1
    obtain ⟨a2, b2⟩ := Finset.mem_Ioc.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega

lemma biUnion_frequencyWindow_lScale (K : ℕ) :
    (Finset.range (K + 1)).biUnion (fun k => DIMellin.frequencyWindow (lScale k)) =
      Finset.Icc 1 (2 ^ (K + 1)) := by
  induction K with
  | zero =>
    simp [frequencyWindow_lScale]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, frequencyWindow_lScale]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
    omega



def mScale (j : ℕ) : ℝ := (3 / 4 : ℝ) * ((3 / 2 : ℝ) ^ j)

lemma mScale_pos (j : ℕ) : 0 < mScale j := by unfold mScale; positivity

lemma mScale_ge (j : ℕ) : 3 / 4 ≤ mScale j := by
  unfold mScale
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  linarith

lemma mScale_partition {n : ℕ} (hn : 1 ≤ n) {J : ℕ} (hJ : 2 * (n : ℝ) ≤ (3 / 2 : ℝ) ^ (J + 1)) :
    ∑ j ∈ Finset.range J, χ ((n : ℝ) / mScale j) = 1 := by
  have hw : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 ≤ 2 * n by omega)
  have hpart := χ_partition hw hJ
  rw [Finset.sum_range_succ'] at hpart
  have h0 : χ (2 * (n : ℝ) / (3 / 2 : ℝ) ^ 0) = 0 := by
    rw [pow_zero, div_one]; exact χ_zero_right hw
  rw [h0, add_zero] at hpart
  rw [← hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; unfold mScale; rw [pow_succ']; ring



abbrev OffLabel := ℕ × ℕ × ℕ × ℕ × ℕ



def validLabels (E L : ℝ) (R_cur : ℕ) : Finset OffLabel :=
  ((Finset.Ioc R_cur (2 * R_cur)) ×ˢ
    ((sqfreeDyadic E) ×ˢ ((sqfreeDyadic E) ×ˢ ((dyadicIoc L) ×ˢ (dyadicIoc L))))).filter
    (fun x =>
      let r := x.1; let e₁ := x.2.1; let e₂ := x.2.2.1; let ℓ₁ := x.2.2.2.1; let ℓ₂ := x.2.2.2.2
      ℓ₁.Coprime (r * e₁) ∧ ℓ₂.Coprime (r * e₂) ∧
      ((r * e0_crt e₁ e₂ : ℕ) : ℤ) ∣ (ℓ₁ : ℤ) - (ℓ₂ : ℤ))


lemma mem_validLabels_pos {E L : ℝ} {R_cur : ℕ} (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur)
    {x : OffLabel} (hx : x ∈ validLabels E L R_cur) :
    0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 2 ≤ x.2.2.2.1 ∧ 2 ≤ x.2.2.2.2 ∧
    x.2.2.2.1.Coprime (x.1 * x.2.1) ∧ x.2.2.2.2.Coprime (x.1 * x.2.2.1) ∧
    ((x.1 * e0_crt x.2.1 x.2.2.1 : ℕ) : ℤ) ∣ (x.2.2.2.1 : ℤ) - (x.2.2.2.2 : ℤ) := by
  obtain ⟨hmem, hcop1, hcop2, hdvd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hr, h2⟩ := Finset.mem_product.mp hmem
  obtain ⟨he1, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨he2, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1, hl2⟩ := Finset.mem_product.mp h4
  have hr_pos : 0 < x.1 := by have := (Finset.mem_Ioc.mp hr).1; omega
  have he1_pos : 0 < x.2.1 := by
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1).1).1
    have hfl : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by norm_cast)
    omega
  have he2_pos : 0 < x.2.2.1 := by
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2).1).1
    have hfl : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by norm_cast)
    omega
  have hl1_ge2 : 2 ≤ x.2.2.2.1 := by
    have h := (Finset.mem_Ioc.mp hl1).1
    have hfl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_cast)
    omega
  have hl2_ge2 : 2 ≤ x.2.2.2.2 := by
    have h := (Finset.mem_Ioc.mp hl2).1
    have hfl : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_cast)
    omega
  exact ⟨hr_pos, he1_pos, he2_pos, hl1_ge2, hl2_ge2, hcop1, hcop2, hdvd⟩


def stageAInnerSum (a : ℤ) (K L : ℝ) (x : OffLabel) (h₁ h₂ : ℤ) : ℂ :=
  let r := x.1; let e₁ := x.2.1; let e₂ := x.2.2.1; let ℓ₁ := x.2.2.2.1; let ℓ₂ := x.2.2.2.2
  let B := B_crt r e₁ e₂; let r₂ := r2_crt e₁ e₂ ℓ₁ ℓ₂; let μ := mu_crt r e₁ e₂ ℓ₁ ℓ₂
  let m := m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂
  ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
    (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
      ∑' ℓ : ℤ,
        (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((K / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        klSum c ℓ m r₂


theorem reducedOffDiag_eq_stageA (a : ℤ) {E K L : ℝ} {R_cur H_cur : ℕ}
    (hE : 1 ≤ E) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (ω : ℝ) (w_rel : ℕ → ℕ → ℕ → ℂ) :
    reducedOffDiag a E K L R_cur H_cur ω w_rel =
      ∑ x ∈ validLabels E L R_cur,
        w_rel x.1 x.2.1 x.2.2.2.1 * star (w_rel x.1 x.2.2.1 x.2.2.2.2) *
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (x.2.1 : ℤ) * (x.2.2.2.2 : ℤ) ≠ h₂ * (x.2.2.1 : ℤ) * (x.2.2.2.1 : ℤ)),
              DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                stageAInnerSum a K L x h₁ h₂ := by
  have hKpos : 0 < K := by linarith
  unfold reducedOffDiag

  set Big := (Finset.Ioc R_cur (2 * R_cur)) ×ˢ
    ((sqfreeDyadic E) ×ˢ ((sqfreeDyadic E) ×ˢ ((dyadicIoc L) ×ˢ (dyadicIoc L))))
  have hprod : (∑ r ∈ Finset.Ioc R_cur (2 * R_cur), ∑ e₁ ∈ sqfreeDyadic E, ∑ e₂ ∈ sqfreeDyadic E,
        ∑ ℓ₁ ∈ dyadicIoc L, ∑ ℓ₂ ∈ dyadicIoc L,
          w_rel r e₁ ℓ₁ * star (w_rel r e₂ ℓ₂) *
            ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
              ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                  h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
                DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                  star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                  ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
                      c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
                    (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                      ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                          c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
                          ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
                          c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
                          ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
                        (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                          (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))) =
      ∑ x ∈ Big,
        w_rel x.1 x.2.1 x.2.2.2.1 * star (w_rel x.1 x.2.2.1 x.2.2.2.2) *
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (x.2.1 : ℤ) * (x.2.2.2.2 : ℤ) ≠ h₂ * (x.2.2.1 : ℤ) * (x.2.2.2.1 : ℤ)),
              DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
                    c.Coprime (x.1 * x.2.1) ∧ c.Coprime (x.1 * x.2.2.1)),
                  (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                    ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                        c.Coprime (d * x.2.2.2.1) ∧ (d * x.2.2.2.1).Coprime (x.1 * x.2.1) ∧
                        ((x.1 * x.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.1 : ℕ) : ℤ)) ∧
                        c.Coprime (d * x.2.2.2.2) ∧ (d * x.2.2.2.2).Coprime (x.1 * x.2.2.1) ∧
                        ((x.1 * x.2.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.2 : ℕ) : ℤ))),
                      (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                        (recipPhase c a h₁ x.1 x.2.1 d x.2.2.2.1 * star (recipPhase c a h₂ x.1 x.2.2.1 d x.2.2.2.2)) := by
    dsimp only [Big]
    simp_rw [Finset.sum_product]
  rw [hprod]
  have hsub : (∑ x ∈ Big,
        w_rel x.1 x.2.1 x.2.2.2.1 * star (w_rel x.1 x.2.2.1 x.2.2.2.2) *
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (x.2.1 : ℤ) * (x.2.2.2.2 : ℤ) ≠ h₂ * (x.2.2.1 : ℤ) * (x.2.2.2.1 : ℤ)),
              DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
                    c.Coprime (x.1 * x.2.1) ∧ c.Coprime (x.1 * x.2.2.1)),
                  (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                    ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                        c.Coprime (d * x.2.2.2.1) ∧ (d * x.2.2.2.1).Coprime (x.1 * x.2.1) ∧
                        ((x.1 * x.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.1 : ℕ) : ℤ)) ∧
                        c.Coprime (d * x.2.2.2.2) ∧ (d * x.2.2.2.2).Coprime (x.1 * x.2.2.1) ∧
                        ((x.1 * x.2.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.2 : ℕ) : ℤ))),
                      (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                        (recipPhase c a h₁ x.1 x.2.1 d x.2.2.2.1 * star (recipPhase c a h₂ x.1 x.2.2.1 d x.2.2.2.2))) =
      ∑ x ∈ validLabels E L R_cur,
        w_rel x.1 x.2.1 x.2.2.2.1 * star (w_rel x.1 x.2.2.1 x.2.2.2.2) *
          ∑ h₁ ∈ DistributionSwitch.positiveFreq H_cur,
            ∑ h₂ ∈ (DistributionSwitch.positiveFreq H_cur).filter (fun h₂ =>
                h₁ * (x.2.1 : ℤ) * (x.2.2.2.2 : ℤ) ≠ h₂ * (x.2.2.1 : ℤ) * (x.2.2.2.1 : ℤ)),
              DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
                star (DistributionSwitch.positiveFreqWeight H_cur ω h₂) *
                ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
                    c.Coprime (x.1 * x.2.1) ∧ c.Coprime (x.1 * x.2.2.1)),
                  (cWeight ((c : ℝ) / (K * L)) : ℂ) *
                    ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                        c.Coprime (d * x.2.2.2.1) ∧ (d * x.2.2.2.1).Coprime (x.1 * x.2.1) ∧
                        ((x.1 * x.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.1 : ℕ) : ℤ)) ∧
                        c.Coprime (d * x.2.2.2.2) ∧ (d * x.2.2.2.2).Coprime (x.1 * x.2.2.1) ∧
                        ((x.1 * x.2.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.2 : ℕ) : ℤ))),
                      (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                        (recipPhase c a h₁ x.1 x.2.1 d x.2.2.2.1 * star (recipPhase c a h₂ x.1 x.2.2.1 d x.2.2.2.2)) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ Big) fun x hx hnot => ?_
    have hzero_c : ∀ (h₁ h₂ : ℤ) (c : ℕ),
        (∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
            c.Coprime (d * x.2.2.2.1) ∧ (d * x.2.2.2.1).Coprime (x.1 * x.2.1) ∧
            ((x.1 * x.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.1 : ℕ) : ℤ)) ∧
            c.Coprime (d * x.2.2.2.2) ∧ (d * x.2.2.2.2).Coprime (x.1 * x.2.2.1) ∧
            ((x.1 * x.2.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.2 : ℕ) : ℤ))),
          (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
            (recipPhase c a h₁ x.1 x.2.1 d x.2.2.2.1 * star (recipPhase c a h₂ x.1 x.2.2.1 d x.2.2.2.2))) = 0 := by
      intro h₁ h₂ c; apply Finset.sum_eq_zero; intro d hd
      obtain ⟨_, _, hdl1, hd1, _, hdl2, hd2⟩ := Finset.mem_filter.mp hd
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨hx, (Nat.coprime_mul_iff_left.mp hdl1).2,
        (Nat.coprime_mul_iff_left.mp hdl2).2,
        crt_div_ell_sub (Nat.coprime_mul_iff_left.mp hdl1).1 hd1 hd2⟩
    have hzero_all : ∀ h₁ h₂ : ℤ,
        (∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
            c.Coprime (x.1 * x.2.1) ∧ c.Coprime (x.1 * x.2.2.1)),
          (cWeight ((c : ℝ) / (K * L)) : ℂ) *
            ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
                c.Coprime (d * x.2.2.2.1) ∧ (d * x.2.2.2.1).Coprime (x.1 * x.2.1) ∧
                ((x.1 * x.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.1 : ℕ) : ℤ)) ∧
                c.Coprime (d * x.2.2.2.2) ∧ (d * x.2.2.2.2).Coprime (x.1 * x.2.2.1) ∧
                ((x.1 * x.2.2.1 : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * x.2.2.2.2 : ℕ) : ℤ))),
              (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
                (recipPhase c a h₁ x.1 x.2.1 d x.2.2.2.1 * star (recipPhase c a h₂ x.1 x.2.2.1 d x.2.2.2.2))) = 0 := by
      intro h₁ h₂; apply Finset.sum_eq_zero; intro c _; rw [hzero_c h₁ h₂ c, mul_zero]
    simp_rw [hzero_all, mul_zero, Finset.sum_const_zero, mul_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine congrArg (fun z => (w_rel x.1 x.2.1 x.2.2.2.1 * star (w_rel x.1 x.2.2.1 x.2.2.2.2)) * z)
    (Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_)
  refine congrArg (fun z => (DistributionSwitch.positiveFreqWeight H_cur ω h₁ *
    star (DistributionSwitch.positiveFreqWeight H_cur ω h₂)) * z) ?_
  obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, hcop1, hcop2, hdvd_ell⟩ := mem_validLabels_pos hE hL hR hx
  set r := x.1; set e₁ := x.2.1; set e₂ := x.2.2.1; set ℓ₁ := x.2.2.2.1; set ℓ₂ := x.2.2.2.2
  have hl1 : 0 < ℓ₁ := by omega
  have hl2 : 0 < ℓ₂ := by omega
  have hB : 0 < B_crt r e₁ e₂ := B_crt_pos hr he1 he2
  have hr2 : 0 < r2_crt e₁ e₂ ℓ₁ ℓ₂ := r2_crt_pos he1 he2 hl1 hl2

  unfold stageAInnerSum
  have hc_sub : (∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)),
        (cWeight ((c : ℝ) / (K * L)) : ℂ) *
          ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
              c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
              ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
              c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
              ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
            (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
              (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))) =
      ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
          c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime (r2_crt e₁ e₂ ℓ₁ ℓ₂)),
        (cWeight ((c : ℝ) / (K * L)) : ℂ) *
          ∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
              c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
              ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
              c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
              ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
            (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
              (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂)) := by
    have hsub_fin : (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c =>
          c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime (r2_crt e₁ e₂ ℓ₁ ℓ₂)) ⊆
        (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e₁) ∧ c.Coprime (r * e₂)) := by
      intro c hc
      obtain ⟨hIcc, hre0, hr2c⟩ := Finset.mem_filter.mp hc
      have hall := crt_c_coprime_iff.mpr ⟨hre0, hr2c⟩
      exact Finset.mem_filter.mpr ⟨hIcc, hall.1, hall.2.1⟩
    symm; refine Finset.sum_subset hsub_fin fun c hc hnot => ?_
    obtain ⟨hIcc, hcre1, hcre2⟩ := Finset.mem_filter.mp hc
    have hd0 : (∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
        c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
        ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
        c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
        ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
        (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
          (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      obtain ⟨_, hcdl1, _, _, hcdl2, _, _⟩ := Finset.mem_filter.mp hd
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨hIcc, crt_c_coprime_iff.mp
        ⟨hcre1, hcre2, (Nat.coprime_mul_iff_right.mp hcdl1).2, (Nat.coprime_mul_iff_right.mp hcdl2).2⟩⟩
    rw [hd0, mul_zero]
  rw [hc_sub]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hIcc, hre0, hr2c⟩ := Finset.mem_filter.mp hc
  have hc_pos : 0 < c := (Finset.mem_Icc.mp hIcc).1
  have : NeZero c := ⟨hc_pos.ne'⟩
  have hcop_cB : c.Coprime (B_crt r e₁ e₂) := crt_coprime_B_of_re0_r2 hre0 hr2c
  have hall := crt_c_coprime_iff.mpr ⟨hre0, hr2c⟩

  have hd_eq : (∑ d ∈ (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
        c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
        ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
        c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
        ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))),
        (DICutoff.phi DICutoff.order ((d : ℝ) / K) : ℂ) *
          (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))) =
      ∑ d ∈ (Finset.Icc 1 (⌊5 * K⌋₊ + 1)).filter (fun d : ℕ =>
          d.Coprime c ∧ ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)),
        (recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂)) *
          DICutoff.schwartzPhi DICutoff.order ((d : ℝ) / K) := by
    have hpred : ∀ d : ℕ, (c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
          ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
          c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
          ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))) ↔
        (d.Coprime c ∧ ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) := by
      intro d
      have hiff := crt_d_filter_iff hr he1 he2 hcop1 hcop2 hdvd_ell hcop_cB (d := d)
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨(Nat.coprime_mul_iff_right.mp h1).1.symm,
          hiff.mp ⟨(Nat.coprime_mul_iff_left.mp h2).1, (Nat.coprime_mul_iff_left.mp h5).1, h3, h6⟩⟩
      · rintro ⟨hdc, hB_dvd⟩
        obtain ⟨hdre1, hdre2, hd1, hd2⟩ := hiff.mpr hB_dvd
        exact ⟨hdc.symm.mul_right hall.2.2.1, hdre1.mul_left hcop1, hd1,
          hdc.symm.mul_right hall.2.2.2, hdre2.mul_left hcop2, hd2⟩
    have hfil_eq : (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d =>
          c.Coprime (d * ℓ₁) ∧ (d * ℓ₁).Coprime (r * e₁) ∧
          ((r * e₁ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₁ : ℕ) : ℤ)) ∧
          c.Coprime (d * ℓ₂) ∧ (d * ℓ₂).Coprime (r * e₂) ∧
          ((r * e₂ : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ₂ : ℕ) : ℤ))) =
        (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d : ℕ =>
          d.Coprime c ∧ ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) := by
      ext d; simp only [Finset.mem_filter, hpred]
    rw [hfil_eq]
    have hsub_d : (Finset.Icc 1 ⌊5 * K⌋₊).filter (fun d : ℕ =>
          d.Coprime c ∧ ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) ⊆
        (Finset.Icc 1 (⌊5 * K⌋₊ + 1)).filter (fun d : ℕ =>
          d.Coprime c ∧ ((B_crt r e₁ e₂ : ℕ) : ℤ) ∣ (d : ℤ) - (c : ℤ) * (mu_crt r e₁ e₂ ℓ₁ ℓ₂ : ℤ)) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_succ _))
    refine (Finset.sum_congr rfl fun d _ => ?_).trans (Finset.sum_subset hsub_d fun d hd hnot => ?_)
    · rw [DICutoff.schwartzPhi_apply, mul_comm]
    · have hd_eq_top : d = ⌊5 * K⌋₊ + 1 := by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1)
        have h2 : ¬ (d ≤ ⌊5 * K⌋₊) := fun hle => hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h1.1, hle⟩, (Finset.mem_filter.mp hd).2⟩)
        omega
      have h5 : 5 ≤ (d : ℝ) / K := by
        rw [le_div_iff₀ hKpos, hd_eq_top]
        simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (5 * K)).le
      rw [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_right h5, Complex.ofReal_zero, mul_zero]
  rw [hd_eq]
  have hNd : 5 * K ≤ ((⌊5 * K⌋₊ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (5 * K)).le
  have hcomp := stageA_completion (B := B_crt r e₁ e₂) (r₂ := r2_crt e₁ e₂ ℓ₁ ℓ₂) (c := c)
    (μ := mu_crt r e₁ e₂ ℓ₁ ℓ₂) hB hr2 hcop_cB.symm hKpos hNd (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂)
    (fun d => recipPhase c a h₁ r e₁ d ℓ₁ * star (recipPhase c a h₂ r e₂ d ℓ₂))
    (fun d hdc hdvd => recipPhase_mul_star_eq_stageA hB hcop_cB hr2c hdc hdvd a h₁ h₂)
  rw [hcomp]; ring



def stageAZero (a : ℤ) (K L : ℝ) (x : OffLabel) (h₁ h₂ : ℤ) : ℂ :=
  let r := x.1; let e₁ := x.2.1; let e₂ := x.2.2.1; let ℓ₁ := x.2.2.2.1; let ℓ₂ := x.2.2.2.2
  let B := B_crt r e₁ e₂; let r₂ := r2_crt e₁ e₂ ℓ₁ ℓ₂
  let m := m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂
  ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
    (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
      ((𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 * klSum c 0 m r₂)

def stageAHigh (a : ℤ) (K L : ℝ) (K_L : ℕ) (x : OffLabel) (h₁ h₂ : ℤ) : ℂ :=
  let r := x.1; let e₁ := x.2.1; let e₂ := x.2.2.1; let ℓ₁ := x.2.2.2.1; let ℓ₂ := x.2.2.2.2
  let B := B_crt r e₁ e₂; let r₂ := r2_crt e₁ e₂ ℓ₁ ℓ₂; let μ := mu_crt r e₁ e₂ ℓ₁ ℓ₂
  let m := m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂
  ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
    (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
      ∑' ℓ : ℤ, if ((2 ^ (K_L + 1) : ℕ) : ℝ) < (ℓ.natAbs : ℝ) then
        (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((K / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        klSum c ℓ m r₂
      else 0

def stageAMid (a : ℤ) (K L : ℝ) (K_L : ℕ) (x : OffLabel) (h₁ h₂ : ℤ) : ℂ :=
  let r := x.1; let e₁ := x.2.1; let e₂ := x.2.2.1; let ℓ₁ := x.2.2.2.1; let ℓ₂ := x.2.2.2.2
  let B := B_crt r e₁ e₂; let r₂ := r2_crt e₁ e₂ ℓ₁ ℓ₂; let μ := mu_crt r e₁ e₂ ℓ₁ ℓ₂
  let m := m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂
  ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
    (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
      ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
        let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
        (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((K / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        klSum c ℓ m r₂


theorem stageAInnerSum_eq_split (a : ℤ) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (K_L : ℕ) {x : OffLabel} (hB : 0 < B_crt x.1 x.2.1 x.2.2.1) (h₁ h₂ : ℤ) :
    stageAInnerSum a K L x h₁ h₂ =
      stageAZero a K L x h₁ h₂ + stageAMid a K L K_L x h₁ h₂ + stageAHigh a K L K_L x h₁ h₂ := by
  unfold stageAInnerSum stageAZero stageAMid stageAHigh
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc_pos : 0 < c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  have hc_le : (c : ℝ) ≤ 5 * (K * L) :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2).trans (Nat.floor_le (by positivity))
  have : NeZero c := ⟨hc_pos.ne'⟩
  set B := B_crt x.1 x.2.1 x.2.2.1
  set r₂ := r2_crt x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  set μ := mu_crt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  set m := m_crt a h₁ h₂ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  set N : ℕ := 2 ^ (K_L + 1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
  let G : ℤ → ℂ := fun ℓ =>
    (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((K / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
    klSum c ℓ m r₂
  have hsumm : Summable G := by
    obtain ⟨C2, hC2, hdec2⟩ := schwartzPhi_fourier_any_decay 2
    have hbase : Summable (fun ℓ : ℤ => if (N : ℝ) < (ℓ.natAbs : ℝ) then
        (C2 * (c : ℝ) * (5 * (B : ℝ) * (K * L) / K) ^ 2) * ((ℓ.natAbs : ℝ) ^ (-(2 : ℝ))) else 0) := by
      have hn := (summable_tail_nat_rpow' le_rfl (N : ℝ)).mul_left (C2 * (c : ℝ) * (5 * (B : ℝ) * (K * L) / K) ^ 2)
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · exact hn.congr fun n => by simp only [Int.natAbs_natCast]; split_ifs <;> ring
      · exact hn.congr fun n => by simp only [Int.natAbs_neg, Int.natAbs_natCast]; split_ifs <;> ring
    have htail : Summable (fun ℓ : ℤ => if (N : ℝ) < (ℓ.natAbs : ℝ) then G ℓ else 0) := by
      refine Summable.of_norm_bounded hbase fun ℓ => ?_
      split_ifs with hgt
      · have hℓpos : (0 : ℝ) < (ℓ.natAbs : ℝ) := lt_trans (lt_of_lt_of_le zero_lt_one hN1) hgt
        have hℓne : (ℓ : ℝ) ≠ 0 := by intro h0; have : ℓ = 0 := Int.cast_eq_zero.mp h0; simp [this] at hℓpos
        have hKL : 0 < K * L := mul_pos hK hL
        have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
        have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
        have harg_ne : ((K / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ) ≠ 0 :=
          mul_ne_zero (div_pos (div_pos hK hBR) hcR).ne' hℓne
        have habs : K / (5 * (B : ℝ) * (K * L)) * (ℓ.natAbs : ℝ) ≤ |((K / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)| := by
          rw [abs_mul, abs_of_pos (div_pos (div_pos hK hBR) hcR)]
          have hℓabs : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [hℓabs]
          have hden := div_le_div_of_nonneg_left (div_pos hK hBR).le hcR hc_le
          calc K / (5 * (B : ℝ) * (K * L)) * (ℓ.natAbs : ℝ)
              = ((K / (B : ℝ)) / (5 * (K * L))) * (ℓ.natAbs : ℝ) := by ring
            _ ≤ ((K / (B : ℝ)) / (c : ℝ)) * (ℓ.natAbs : ℝ) := mul_le_mul_of_nonneg_right hden hℓpos.le
        dsimp only [G]
        rw [norm_mul, fourierChar_smul_eq_phase, norm_mul, Additive.norm_phase, one_mul, klSum_eq]
        have hft := (hdec2 _ harg_ne).trans
          (div_le_div_of_nonneg_left hC2.le (pow_pos (mul_pos (div_pos hK (by positivity)) hℓpos) 2)
            (pow_le_pow_left₀ (by positivity) habs 2))
        have hkl := DIPoisson.kloosterman_norm_le_modulus (ℓ : ZMod c) ((m : ZMod c) * (r₂ : ZMod c)⁻¹)
        calc ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) _‖ * ‖Kloosterman.sum c _ _‖
            ≤ (C2 / (K / (5 * (B : ℝ) * (K * L)) * (ℓ.natAbs : ℝ)) ^ 2) * (c : ℝ) :=
              mul_le_mul hft hkl (norm_nonneg _) (by positivity)
          _ = (C2 * (c : ℝ) * (5 * (B : ℝ) * (K * L) / K) ^ 2) * ((ℓ.natAbs : ℝ) ^ (-(2 : ℝ))) := by
              rw [mul_pow, div_pow, div_pow, Real.rpow_neg hℓpos.le, Real.rpow_two]
              field_simp [hK.ne', hL.ne', hBR.ne', hℓpos.ne']
      · simp
    have hfin : Summable (fun ℓ : ℤ => if (N : ℝ) < (ℓ.natAbs : ℝ) then 0 else G ℓ) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun ℓ hℓ => ?_
      have hgt : (N : ℝ) < (ℓ.natAbs : ℝ) := by
        have hnot : ¬ (-(N : ℤ) ≤ ℓ ∧ ℓ ≤ (N : ℤ)) := fun h => hℓ (Finset.mem_Icc.mpr h)
        exact_mod_cast (show N < ℓ.natAbs by omega)
      simp only [hgt, ↓reduceIte]
    exact (htail.add hfin).congr fun ℓ => by split_ifs <;> simp
  have hsplit_tsum : (∑' ℓ : ℤ, G ℓ) =
      (∑ ℓ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G ℓ) +
      (∑' ℓ : ℤ, if (N : ℝ) < (ℓ.natAbs : ℝ) then G ℓ else 0) := by
    have h1 := (hsumm.sum_add_tsum_compl (s := Finset.Icc (-(N : ℤ)) (N : ℤ))).symm
    rw [h1]; congr 1
    rw [tsum_subtype (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ G]
    refine tsum_congr fun ℓ => ?_
    by_cases h : (N : ℝ) < (ℓ.natAbs : ℝ)
    · have hnot : ℓ ∉ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hNlt : N < ℓ.natAbs := by exact_mod_cast h
        omega
      rw [Set.indicator_of_mem hnot]; simp only [h, ↓reduceIte]
    · have hin : ℓ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hNle : ℓ.natAbs ≤ N := by exact_mod_cast (not_lt.mp h)
        omega
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hin)]; simp only [h, ↓reduceIte]
  have hG0 : G 0 = (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 * klSum c 0 m r₂ := by
    simp [G]
  have hmid : (∑ ℓ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G ℓ) =
      G 0 + ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
        G (if σ_pos then (p : ℤ) else -(p : ℤ)) := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N), Int.natCast_nonneg N⟩
    rw [← Finset.add_sum_erase _ _ h0mem]
    congr 1
    have hbi : ∀ σ_pos : Bool,
        (∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          G (if σ_pos then (p : ℤ) else -(p : ℤ))) =
        ∑ p ∈ Finset.Icc 1 N, G (if σ_pos then (p : ℤ) else -(p : ℤ)) := fun σ_pos => by
      rw [← Finset.sum_biUnion (lScale_pairwiseDisjoint _), biUnion_frequencyWindow_lScale]
    simp_rw [hbi, Fintype.sum_bool]
    have hunion : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
        Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1) := by
      ext ℓ; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega
    rw [hunion, Finset.sum_union hdisj]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_bij (fun (ℓ : ℤ) _ => ℓ.toNat) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; obtain ⟨a, b⟩ := Finset.mem_Icc.mp hℓ; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb heq; obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb; omega
      · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
        exact ⟨(p : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro ℓ hℓ; obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp hℓ
        simp only [↓reduceIte, Int.toNat_of_nonneg (by omega : 0 ≤ ℓ)]
    · refine Finset.sum_bij (fun (ℓ : ℤ) _ => (-ℓ).toNat) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; obtain ⟨a, b⟩ := Finset.mem_Icc.mp hℓ; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb heq; obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha; obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb; omega
      · intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
        exact ⟨-(p : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro ℓ hℓ; obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hℓ
        have h1 : -(((-ℓ).toNat : ℕ) : ℤ) = ℓ := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
  change _ * (∑' ℓ : ℤ, G ℓ) = _
  rw [hsplit_tsum, hmid, hG0]; ring




def offDiagGm (a : ℤ) (ρ_pos : Bool) (H_cur : ℕ) (ω P_m : ℝ) (u v : ℕ) : ℕ → ℂ :=
  if (0 < a) == ρ_pos then
    polarColumn a.natAbs (positiveFreq H_cur) (positiveFreq H_cur)
      u v (H_cur : ℝ) ((a.natAbs : ℝ) * P_m) ω (-ω) positiveBand positiveBand
  else
    polarColumn a.natAbs (positiveFreq H_cur) (positiveFreq H_cur)
      v u (H_cur : ℝ) ((a.natAbs : ℝ) * P_m) (-ω) ω positiveBand positiveBand

lemma m_crt_ne_zero_of_ne {a h₁ h₂ : ℤ} {e₁ e₂ ℓ₁ ℓ₂ : ℕ}
    (ha : a ≠ 0) (hne : h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)) :
    m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ ≠ 0 := by
  unfold m_crt
  intro h0
  rcases mul_eq_zero.mp h0 with rfl | hsub
  · exact ha rfl
  · apply hne
    have hsub' : h₁ * ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ℤ) =
        h₂ * ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ℤ) := sub_eq_zero.mp hsub
    have he1 := congrArg (fun n : ℕ => (n : ℤ)) (e0_mul_e1p e₁ e₂)
    have he2 := congrArg (fun n : ℕ => (n : ℤ)) (e0_mul_e2p e₁ e₂)
    have hl1 := congrArg (fun n : ℕ => (n : ℤ)) (n0_mul_l1p ℓ₁ ℓ₂)
    have hl2 := congrArg (fun n : ℕ => (n : ℤ)) (n0_mul_l2p ℓ₁ ℓ₂)
    push_cast at he1 he2 hl1 hl2 hsub'
    calc h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ)
        = (e0_crt e₁ e₂ : ℤ) * (n0_crt ℓ₁ ℓ₂ : ℤ) * (h₁ * ((e1p_crt e₁ e₂ : ℤ) * (l2p_crt ℓ₁ ℓ₂ : ℤ))) := by
          rw [← he1, ← hl2]; ring
      _ = (e0_crt e₁ e₂ : ℤ) * (n0_crt ℓ₁ ℓ₂ : ℤ) * (h₂ * ((e2p_crt e₁ e₂ : ℤ) * (l1p_crt ℓ₁ ℓ₂ : ℤ))) := by
          rw [hsub']
      _ = h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ) := by rw [← he2, ← hl1]; ring


theorem reindex_h_sum_to_offDiagGm {a : ℤ} (ha : a ≠ 0) {H_cur : ℕ} (_hH : 1 ≤ H_cur)
    (ω : ℝ) {e₁ e₂ ℓ₁ ℓ₂ : ℕ} (he1 : 0 < e₁) (_he2 : 0 < e₂) (hl1 : 0 < ℓ₁) (_hl2 : 0 < ℓ₂)
    {J_m : ℕ}
    (hJm : 8 * (H_cur : ℝ) * max ((e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂ : ℕ) : ℝ)
        ((e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (J_m + 1))
    (F : ℤ → ℂ) :
    (∑ h₁ ∈ positiveFreq H_cur,
      ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
          h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
        positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
          F (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂)) =
    ∑ ρ_pos : Bool, ∑ j_m ∈ Finset.range J_m,
      ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
        offDiagGm a ρ_pos H_cur ω (mScale j_m) (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂)
          (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
          F (if ρ_pos then (n : ℤ) else -(n : ℤ)) := by
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  set u := e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂
  set v := e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂
  have hdiff_ne : ∀ h₁ h₂ : ℤ,
      h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ) ↔ (u : ℤ) * h₁ - (v : ℤ) * h₂ ≠ 0 := by
    intro h₁ h₂
    have he1' := congrArg (fun n : ℕ => (n : ℤ)) (e0_mul_e1p e₁ e₂)
    have he2' := congrArg (fun n : ℕ => (n : ℤ)) (e0_mul_e2p e₁ e₂)
    have hl1' := congrArg (fun n : ℕ => (n : ℤ)) (n0_mul_l1p ℓ₁ ℓ₂)
    have hl2' := congrArg (fun n : ℕ => (n : ℤ)) (n0_mul_l2p ℓ₁ ℓ₂)
    have hprod_pos : (0 : ℤ) < (e0_crt e₁ e₂ : ℤ) * (n0_crt ℓ₁ ℓ₂ : ℤ) :=
      mul_pos (by exact_mod_cast e0_pos he1) (by exact_mod_cast n0_pos hl1)
    have hid : h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) - h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ) =
        ((e0_crt e₁ e₂ : ℤ) * (n0_crt ℓ₁ ℓ₂ : ℤ)) * ((u : ℤ) * h₁ - (v : ℤ) * h₂) := by
      dsimp only [u, v]; push_cast at he1' he2' hl1' hl2' ⊢
      rw [← he1', ← he2', ← hl1', ← hl2']; ring
    constructor
    · intro hne h0; apply hne; apply sub_eq_zero.mp; rw [hid, h0, mul_zero]
    · intro hne h0; apply hne
      have hmul0 : ((e0_crt e₁ e₂ : ℤ) * (n0_crt ℓ₁ ℓ₂ : ℤ)) * ((u : ℤ) * h₁ - (v : ℤ) * h₂) = 0 := by
        rw [← hid, h0, sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_left hprod_pos.ne'

  have hpacket_eq : ∀ (ρ_pos : Bool) (j_m : ℕ) (n : ℕ),
      offDiagGm a ρ_pos H_cur ω (mScale j_m) u v n =
      ∑ h₁ ∈ positiveFreq H_cur, ∑ h₂ ∈ positiveFreq H_cur,
        if m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then (n : ℤ) else -(n : ℤ)) then
          (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
            (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
        else 0 := by
    intro ρ_pos j_m n
    have haR : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast ha_pos
    by_cases hdvd : a.natAbs ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_div : a.natAbs * k / a.natAbs = k := Nat.mul_div_cancel_left k ha_pos
      unfold offDiagGm
      by_cases hsgn : ((0 < a) == ρ_pos) = true
      · simp only [hsgn, ↓reduceIte]
        rw [polarColumn_at_mul ha_pos]
        unfold packet
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ hh1 => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ hh2 => ?_
        rw [hk_div, mul_ite, mul_zero, ← positiveFreqWeight_eq ω hh1, ← conj_positiveFreqWeight_eq ω hh2]
        have hcond : step u v h₁ h₂ = (k : ℤ) ↔
            m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then ((a.natAbs * k : ℕ) : ℤ) else -((a.natAbs * k : ℕ) : ℤ)) := by
          have ha_nz : (a.natAbs : ℤ) ≠ 0 := by omega
          have hcast_ak : ((a.natAbs * k : ℕ) : ℤ) = (a.natAbs : ℤ) * (k : ℤ) := Nat.cast_mul _ _
          have hm_eq : m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = a * ((u : ℤ) * h₁ - (v : ℤ) * h₂) := by
            unfold m_crt; dsimp only [u, v]; push_cast; ring
          unfold step; rw [hm_eq, hcast_ak]
          rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
          · have hdec : decide (0 < a) = false := decide_eq_false (by omega)
            have ha_neg : a = -(a.natAbs : ℤ) := by omega
            have hmul_a : a * ((u : ℤ) * h₁ - (v : ℤ) * h₂) = (-(a.natAbs : ℤ)) * ((u : ℤ) * h₁ - (v : ℤ) * h₂) :=
              congrArg (· * _) ha_neg
            cases ρ_pos
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hmul_a, show -((a.natAbs : ℤ) * (k : ℤ)) = (-(a.natAbs : ℤ)) * (k : ℤ) by ring]
              exact (mul_right_inj' (neg_ne_zero.mpr ha_nz)).symm
            · rw [hdec] at hsgn; simp at hsgn
          · have hdec : decide (0 < a) = true := decide_eq_true ha_gt
            have ha_pos' : a = (a.natAbs : ℤ) := by omega
            have hmul_a : a * ((u : ℤ) * h₁ - (v : ℤ) * h₂) = (a.natAbs : ℤ) * ((u : ℤ) * h₁ - (v : ℤ) * h₂) :=
              congrArg (· * _) ha_pos'
            cases ρ_pos
            · rw [hdec] at hsgn; simp at hsgn
            · simp only [↓reduceIte]
              rw [hmul_a]
              exact (mul_right_inj' ha_nz).symm
        simp only [hcond, Complex.star_def]
      · simp only [hsgn, Bool.false_eq_true, ↓reduceIte]
        rw [polarColumn_at_mul ha_pos]
        unfold packet
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ hh1 => Finset.sum_congr rfl fun h₂ hh2 => ?_
        rw [hk_div, mul_ite, mul_zero, ← positiveFreqWeight_eq ω hh1, ← conj_positiveFreqWeight_eq ω hh2]
        have hcond : step v u h₂ h₁ = (k : ℤ) ↔
            m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then ((a.natAbs * k : ℕ) : ℤ) else -((a.natAbs * k : ℕ) : ℤ)) := by
          have ha_nz : (a.natAbs : ℤ) ≠ 0 := by omega
          have hcast_ak : ((a.natAbs * k : ℕ) : ℤ) = (a.natAbs : ℤ) * (k : ℤ) := Nat.cast_mul _ _
          have hm_eq : m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (-a) * ((v : ℤ) * h₂ - (u : ℤ) * h₁) := by
            unfold m_crt; dsimp only [u, v]; push_cast; ring
          unfold step; rw [hm_eq, hcast_ak]
          rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
          · have hdec : decide (0 < a) = false := decide_eq_false (by omega)
            have ha_neg : -a = (a.natAbs : ℤ) := by omega
            have hmul_a : (-a) * ((v : ℤ) * h₂ - (u : ℤ) * h₁) = (a.natAbs : ℤ) * ((v : ℤ) * h₂ - (u : ℤ) * h₁) :=
              congrArg (· * _) ha_neg
            cases ρ_pos
            · rw [hdec] at hsgn; simp at hsgn
            · simp only [↓reduceIte]
              rw [hmul_a]
              exact (mul_right_inj' ha_nz).symm
          · have hdec : decide (0 < a) = true := decide_eq_true ha_gt
            have ha_pos' : -a = -(a.natAbs : ℤ) := by omega
            have hmul_a : (-a) * ((v : ℤ) * h₂ - (u : ℤ) * h₁) = (-(a.natAbs : ℤ)) * ((v : ℤ) * h₂ - (u : ℤ) * h₁) :=
              congrArg (· * _) ha_pos'
            cases ρ_pos
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hmul_a, show -((a.natAbs : ℤ) * (k : ℤ)) = (-(a.natAbs : ℤ)) * (k : ℤ) by ring]
              exact (mul_right_inj' (neg_ne_zero.mpr ha_nz)).symm
            · rw [hdec] at hsgn; simp at hsgn
        rw [if_congr hcond rfl rfl]
        simp only [Complex.star_def]
        split_ifs <;> ring
    · unfold offDiagGm
      have hzero_rhs : (∑ h₁ ∈ positiveFreq H_cur, ∑ h₂ ∈ positiveFreq H_cur,
          if m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
        have hne : m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ ≠ (if ρ_pos then (n : ℤ) else -(n : ℤ)) := by
          intro heq; apply hdvd
          have hdvdZ : (a.natAbs : ℤ) ∣ m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ :=
            (Int.natAbs_dvd.mpr dvd_rfl).trans (dvd_mul_right a _)
          rw [heq] at hdvdZ
          cases ρ_pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdvdZ
          · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvdZ)
          · exact Int.natCast_dvd_natCast.mp hdvdZ
        exact ite_eq_right_iff.mpr fun hc => absurd hc hne
      rw [hzero_rhs]
      by_cases hsgn : ((0 < a) == ρ_pos) = true
      · simp only [hsgn, ↓reduceIte]; rw [polarColumn_of_not_dvd hdvd]
      · simp only [hsgn, Bool.false_eq_true, ↓reduceIte]; rw [polarColumn_of_not_dvd hdvd]

  symm
  simp_rw [hpacket_eq, Finset.sum_mul]

  have hswap : ∀ ρ_pos : Bool, ∀ j_m : ℕ,
      (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
        ∑ h₁ ∈ positiveFreq H_cur, ∑ h₂ ∈ positiveFreq H_cur,
          (if m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) * F (if ρ_pos then (n : ℤ) else -(n : ℤ))) =
      ∑ h₁ ∈ positiveFreq H_cur, ∑ h₂ ∈ positiveFreq H_cur,
        ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
          (if m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) * F (if ρ_pos then (n : ℤ) else -(n : ℤ)) := fun _ _ => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
  simp_rw [hswap]
  have hswap2 : ∀ ρ_pos : Bool,
      (∑ j_m ∈ Finset.range J_m, ∑ h₁ ∈ positiveFreq H_cur, ∑ h₂ ∈ positiveFreq H_cur,
        ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
          (if m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) * F (if ρ_pos then (n : ℤ) else -(n : ℤ))) =
      ∑ h₁ ∈ positiveFreq H_cur, ∑ h₂ ∈ positiveFreq H_cur, ∑ j_m ∈ Finset.range J_m,
        ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
          (if m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = (if ρ_pos then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) * F (if ρ_pos then (n : ℤ) else -(n : ℤ)) := fun _ => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
  simp_rw [hswap2]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ hh1 => ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h₂ hh2 => ?_
  split_ifs with hne
  · set m := m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂
    have hm_ne : m ≠ 0 := m_crt_ne_zero_of_ne ha hne
    set k : ℕ := ((u : ℤ) * h₁ - (v : ℤ) * h₂).natAbs
    have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr ((hdiff_ne h₁ h₂).mp hne)
    have hm_abs : m.natAbs = a.natAbs * k := by
      dsimp only [m, k, u, v, m_crt]; rw [Int.natAbs_mul]; congr 2; push_cast; ring
    have hk_le : 2 * (k : ℝ) ≤ (3 / 2 : ℝ) ^ (J_m + 1) := by
      have hh1_bd := Finset.mem_Icc.mp hh1
      have hh2_bd := Finset.mem_Icc.mp hh2
      have hk_R : (k : ℝ) ≤ 4 * (H_cur : ℝ) * max (u : ℝ) (v : ℝ) := by
        have h1 : (k : ℝ) = |(u : ℝ) * (h₁ : ℝ) - (v : ℝ) * (h₂ : ℝ)| := by
          dsimp only [k]
          rw [show (u : ℝ) * (h₁ : ℝ) - (v : ℝ) * (h₂ : ℝ) = (((u : ℤ) * h₁ - (v : ℤ) * h₂ : ℤ) : ℝ) by push_cast; ring,
            ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]
        have hle1 : |(h₁ : ℝ)| ≤ 2 * (H_cur : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ h₁ by omega))]; exact_mod_cast hh1_bd.2
        have hle2 : |(h₂ : ℝ)| ≤ 2 * (H_cur : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ h₂ by omega))]; exact_mod_cast hh2_bd.2
        calc |(u : ℝ) * (h₁ : ℝ) - (v : ℝ) * (h₂ : ℝ)|
            ≤ |(u : ℝ) * (h₁ : ℝ)| + |(v : ℝ) * (h₂ : ℝ)| := abs_sub _ _
          _ = (u : ℝ) * |(h₁ : ℝ)| + (v : ℝ) * |(h₂ : ℝ)| := by
              have hu0 : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
              have hv0 : |(v : ℝ)| = (v : ℝ) := abs_of_nonneg (Nat.cast_nonneg v)
              rw [abs_mul, abs_mul, hu0, hv0]
          _ ≤ max (u : ℝ) (v : ℝ) * (2 * (H_cur : ℝ)) + max (u : ℝ) (v : ℝ) * (2 * (H_cur : ℝ)) := add_le_add (mul_le_mul (le_max_left _ _) hle1 (abs_nonneg _) (le_trans (Nat.cast_nonneg _) (le_max_left _ _)))

                (mul_le_mul (le_max_right _ _) hle2 (abs_nonneg _) (le_trans (Nat.cast_nonneg _) (le_max_left _ _)))
          _ = 4 * (H_cur : ℝ) * max (u : ℝ) (v : ℝ) := by ring
      linarith
    have hm_cases : (0 < m ∧ (m.natAbs : ℤ) = m) ∨ (m < 0 ∧ -(m.natAbs : ℤ) = m) := by
      rcases lt_or_gt_of_ne hm_ne with h | h
      · right; exact ⟨h, by omega⟩
      · left; exact ⟨h, by omega⟩
    have hχ_one : ∀ j_m : ℕ,
        (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
          (if m = (if decide (0 < m) then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) * F (if decide (0 < m) then (n : ℤ) else -(n : ℤ))) =
        (χ ((k : ℝ) / mScale j_m) : ℂ) * (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) * F m) := by
      intro j_m
      have huniq : ∀ n : ℕ, m = (if decide (0 < m) then (n : ℤ) else -(n : ℤ)) ↔ n = m.natAbs := by
        intro n
        rcases hm_cases with ⟨hpos, habs⟩ | ⟨hneg, habs⟩
        · have hd : decide (0 < m) = true := decide_eq_true hpos
          rw [hd]; simp only [↓reduceIte]; omega
        · have hd : decide (0 < m) = false := decide_eq_false (not_lt.mpr hneg.le)
          rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      simp_rw [huniq]
      by_cases hmem : m.natAbs ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m)
      · rw [Finset.sum_eq_single m.natAbs]
        · have heq_m : (if decide (0 < m) then (m.natAbs : ℤ) else -(m.natAbs : ℤ)) = m := by
            rcases hm_cases with ⟨hpos, habs⟩ | ⟨hneg, habs⟩
            · rw [decide_eq_true hpos]; simp only [↓reduceIte]; exact habs
            · rw [decide_eq_false (not_lt.mpr hneg.le)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact habs
          rw [heq_m]; simp only [↓reduceIte, hm_abs, Nat.mul_div_cancel_left k ha_pos]; ring
        · intro n _ hne_n; simp [hne_n]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero fun n hn => by
            have : n ≠ m.natAbs := fun heq => hmem (heq ▸ hn)
            simp [this]]
        have hχ0 : χ ((k : ℝ) / mScale j_m) = 0 := by
          have hnot_bd : ¬ ((a.natAbs : ℝ) * mScale j_m ≤ (m.natAbs : ℝ) ∧
              (m.natAbs : ℝ) ≤ 2 * ((a.natAbs : ℝ) * mScale j_m)) := by
            intro ⟨hlo, hhi⟩; apply hmem
            change m.natAbs ∈ (Finset.Icc 1 ⌊2 * ((a.natAbs : ℝ) * mScale j_m)⌋₊).filter
              (fun n : ℕ => (a.natAbs : ℝ) * mScale j_m ≤ (n : ℝ))
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hm_ne, Nat.le_floor hhi⟩, hlo⟩
          have hmk : (m.natAbs : ℝ) = (a.natAbs : ℝ) * (k : ℝ) := by rw [hm_abs]; push_cast; rfl
          have haR : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast ha_pos
          have hmS : 0 < mScale j_m := mScale_pos j_m
          rw [hmk] at hnot_bd
          rcases le_or_gt ((k : ℝ) / mScale j_m) 1 with hle1 | hgt1
          · exact χ_zero_left hle1
          · rcases le_or_gt 2 ((k : ℝ) / mScale j_m) with hge2 | hlt2
            · exact χ_zero_right hge2
            · exfalso; apply hnot_bd
              refine ⟨?_, ?_⟩
              · have := (one_lt_div hmS).mp hgt1; nlinarith
              · have := (div_lt_iff₀ hmS).mp hlt2; nlinarith
        simp [hχ0]
    have hχ_other : ∀ j_m : ℕ,
        (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
          (if m = (if (!decide (0 < m)) then (n : ℤ) else -(n : ℤ)) then
            (χ (((n / a.natAbs : ℕ) : ℝ) / mScale j_m) : ℂ) *
              (positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂))
          else 0) * F (if (!decide (0 < m)) then (n : ℤ) else -(n : ℤ))) = 0 := by
      intro j_m; apply Finset.sum_eq_zero; intro n hn
      have hn_pos : 0 < n := frequencyWindow_pos hn
      have hne_s : m ≠ (if (!decide (0 < m)) then (n : ℤ) else -(n : ℤ)) := by
        rcases hm_cases with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · rw [decide_eq_true hpos]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
        · rw [decide_eq_false (not_lt.mpr hneg.le)]; simp only [Bool.not_false, ↓reduceIte]; omega
      simp only [hne_s, ↓reduceIte, zero_mul]
    have hbool : ∀ g : Bool → ℂ, (∑ ρ_pos : Bool, g ρ_pos) = g (decide (0 < m)) + g (!decide (0 < m)) := by
      intro g; cases decide (0 < m) <;> simp [add_comm]
    rw [hbool]
    simp_rw [hχ_one, hχ_other, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← Complex.ofReal_sum,
      mScale_partition hk_pos hk_le, Complex.ofReal_one, one_mul]
  · have hm0 : m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ = 0 := by
      have heq : (u : ℤ) * h₁ - (v : ℤ) * h₂ = 0 := by
        by_contra hnz; exact hne ((hdiff_ne h₁ h₂).mpr hnz)
      unfold m_crt; dsimp only [u, v] at heq; push_cast at heq ⊢
      have : h₁ * ((e1p_crt e₁ e₂ : ℤ) * (l2p_crt ℓ₁ ℓ₂ : ℤ)) -
          h₂ * ((e2p_crt e₁ e₂ : ℤ) * (l1p_crt ℓ₁ ℓ₂ : ℤ)) = 0 := by linarith
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun ρ_pos _ => Finset.sum_eq_zero fun j_m _ =>
      Finset.sum_eq_zero fun n hn => ?_
    have hn_pos : 0 < n := frequencyWindow_pos hn
    have hne0 : m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂ ≠ (if ρ_pos then (n : ℤ) else -(n : ℤ)) := by
      rw [hm0]; cases ρ_pos <;> simp <;> omega
    simp [hne0]


end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
