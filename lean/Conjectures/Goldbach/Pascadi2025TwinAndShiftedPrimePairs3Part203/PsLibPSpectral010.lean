import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSpectral008

section PsLibPSpectral009Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral009
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of SpectralMass, SpectralTail.
section SourceSpectralMass

/- Reduction of the completed physical source to the interval spectral mass.
   Adapted from the Apache-2.0 Erdos287 and DistributionSwitch mass algebra. -/

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.ClassicalDI.IntervalMean Erdos287.DIMellin DistributionSwitch
open Finset

namespace Pascal.Spectral

noncomputable section

def massConstant (A : ℝ) : ℝ := 16 * Real.exp 301000 + 32 * A

set_option maxHeartbeats 2600000 in
private theorem scaled_level_power {ρ L k : ℝ} (hρ₁ : ρ ≤ 1/5) (hL : 0 ≤ L) (hk : 1 ≤ k) :
    (k * L) ^ (1 + 5 * ρ) ≤ k ^ (2 : ℕ) * L ^ (1 + 5 * ρ) := by
  rw [Real.mul_rpow (by linarith : 0 ≤ k) hL]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL _)
  calc
    _ ≤ k ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
    _ = _ := Real.rpow_ofNat _ _

set_option maxHeartbeats 2600000 in
private theorem firstMassBudget_of_three_intervals {ρ A U V P F : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/5) (hA : 1 ≤ A)
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 0 < P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F)
    (hZ : 0 < (U * V) ^ 2 / P)
    (h₁ : intervalSup (U * V) ((U * V) ^ 2 / P) P hZ ≤
      A * (U * V) ^ (1 + 5 * ρ) * P)
    (h₂ : intervalSup (2 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      A * (2 * (U * V)) ^ (1 + 5 * ρ) * P)
    (h₃ : intervalSup (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      A * (4 * (U * V)) ^ (1 + 5 * ρ) * P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      massConstant A * F * (U * V) ^ (1 + 5 * ρ) * P := by
  have hc := (show 0 < A by linarith)
  have hLP : U * V ≤ (U * V) ^ (1 + 5 * ρ) := by
    calc
      _ = (U * V) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hreg : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤
      16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * ρ) * P := by
    have hr := (div_le_one (mul_pos hU hV)).mpr hPL
    calc
      _ ≤ 16 * Real.exp 301000 * (U * V) * P := by
        have hh := mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (1 : ℝ)) hr)
          (show 0 ≤ 8 * Real.exp 301000 * (U * V) * P by positivity)
        convert hh using 1 <;> ring
      _ ≤ 16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * ρ) * P := by
        have hh := mul_le_mul hF hLP (mul_pos hU hV).le (by linarith : 0 ≤ F)
        simp only [one_mul] at hh
        nlinarith [mul_nonneg (show 0 ≤ 16 * Real.exp 301000 by positivity) hP.le,
          mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * Real.exp 301000 * P by positivity)]
  have htwo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power hρ₁ (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 2))
      (show 0 < A by linarith).le) hP.le
  have hfour := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power hρ₁ (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 4))
      (show 0 < A by linarith).le) hP.le
  have hsum : intervalSup (U * V) ((U * V) ^ 2 / P) P hZ +
      intervalSup (2 * (U * V)) ((U * V) ^ 2 / P) P hZ +
      intervalSup (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
        32 * A * (U * V) ^ (1 + 5 * ρ) * P := by
    have hh := add_le_add (add_le_add h₁ (h₂.trans htwo)) (h₃.trans hfour)
    have hn : 0 ≤ A * (U * V) ^ (1 + 5 * ρ) * P := by positivity
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
      show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] at hh
    nlinarith
  have hh := add_le_add hreg (mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ F))
  convert hh using 1 <;> simp only [firstMassBudget, massConstant]; ring

set_option maxHeartbeats 2600000 in
private theorem averaged_firstMassBudget {ρ A U V P F : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/5) (hA : 1 ≤ A)
    (havg : ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (L ^ (2 : ℕ) / P) P
        (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        A * L ^ (1 + 5 * ρ) * P)
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      massConstant A * F * (U * V) ^ (1 + 5 * ρ) * P := by
  have hP0 := zero_lt_one.trans_le hP
  have hZ₂ : 0 < (2 * (U * V)) ^ 2 / P := by positivity
  have hZ₄ : 0 < (4 * (U * V)) ^ 2 / P := by positivity
  have hs₂ : (U * V) ^ 2 / P ≤ (2 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  have hs₄ : (U * V) ^ 2 / P ≤ (4 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  apply firstMassBudget_of_three_intervals hρ hρ₁ hA hU hV hL hP0 hPL hF hZ
  · exact havg hL hP hPL
  · exact (intervalSup_mono_height (2 * (U * V)) hZ hZ₂ hP0 hs₂).trans
      (havg (by linarith) hP (by linarith))
  · exact (intervalSup_mono_height (4 * (U * V)) hZ hZ₄ hP0 hs₄).trans
      (havg (by linarith) hP (by linarith))

private theorem skew_prefactor_sq_le {U V P C D Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) (hZ : 0 < Z) :
    (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
      classicalGain (U * V) V (Z / (2 * Real.pi))) ^ 2 ≤
      2 * skewNonzero U V C D Z := by
  have hmass := natural_mass (P₀ := 2 * V * C / D) (by positivity) hP
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hZle : Z / (2 * Real.pi) ≤ Z :=
    div_le_self hZ.le hpi
  have hgain : classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 2 ≤
      1 + Z * Real.sqrt V / (U * V) := by
    apply (classicalGain_sq_le (mul_pos hU hV) hV.le (by positivity)).trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hZle (Real.sqrt_nonneg V)) (mul_pos hU hV).le)
  calc
    _ = (D^2 * U^2 * V) * (P * naturalGain (2 * V * C / D) P ^ 2) *
        classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
      ring
    _ ≤ (D^2 * U^2 * V) * (2 * V * C / D) * (1 + Z * Real.sqrt V / (U * V)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmass (by positivity)) hgain
        (sq_nonneg _) (by positivity)
    _ = _ := by
      unfold skewNonzero
      field_simp

private theorem skew_square_from_mass {U V D C P Q Y F R E Z : ℝ}
    (hZ : 0 < Z)
    (hU : 0 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hmass : firstMassBudget U V P ((U * V) ^ 2 / P) F (by positivity) ≤
      R * (U * V) * P) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      fullSourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 * skewNonzero U V C D Z * E := by
  let G := sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity)
  let K := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P
  let A := sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
    classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E
  let S := 4 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant *
    R * (1 + Real.log (2 * Y)) ^ 2 * E
  have hG : G ^ 2 ≤ A := source_square_from_mass hU hV hP hQ
    hD.le hY hF hE hPL hQL hR (by positivity) hmass
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hS : 0 ≤ S := by
    dsimp only [S]
    positivity [sourceSquareConstant_pos]
  calc
    _ = K ^ 2 * G ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * A := mul_le_mul_of_nonneg_left hG (sq_nonneg K)
    _ = S * (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
        classicalGain (U * V) V (Z / (2 * Real.pi))) ^ 2 := by
      dsimp only [K, A, S]
      rw [fixedSourceCost_zero]
      simp only [mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
      ring
    _ ≤ S * (2 * skewNonzero U V C D Z) :=
      mul_le_mul_of_nonneg_left (skew_prefactor_sq_le hU hV hP hC hD hZ) hS
    _ = _ := by dsimp only [S, fullSourceSquareConstant]; ring

set_option maxHeartbeats 2600000 in
theorem skew_square_power {ρ A U V D C P Q Y F E Z : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/5) (hA : 1 ≤ A)
    (havg : ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (L ^ (2 : ℕ) / P) P
        (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        A * L ^ (1 + 5 * ρ) * P)
    (hZ : 0 < Z)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hF : 1 ≤ F) (hE : 0 ≤ E) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      (fullSourceSquareConstant * massConstant A) * F * (U * V) ^ (5 * ρ) *
        (1 + Real.log (2 * Y)) ^ 2 * skewNonzero U V C D Z * E := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL : 1 ≤ U * V := one_le_mul_of_one_le_of_one_le hU.le hV
  have hCM : 1 ≤ massConstant A := by
    have he : 1 ≤ Real.exp (301000 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    have hc := (show 0 < A by linarith)
    unfold massConstant
    linarith
  have hpower : 1 ≤ (U * V) ^ (5 * ρ) :=
    Real.one_le_rpow hL (by positivity)
  have hR := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCM hF) hpower
  have hPZ : 0 < (U * V)^2 / P := by positivity
  have hm : firstMassBudget U V P ((U * V)^2 / P) F hPZ ≤
      (massConstant A * F * (U * V)^(5 * ρ)) * (U * V) * P := by
    apply (averaged_firstMassBudget hρ hρ₁ hA havg hU0 hV0 hL hP hPL hF hPZ).trans_eq
    rw [Real.rpow_add (mul_pos hU0 hV0), Real.rpow_one]
    ring
  apply (skew_square_from_mass hZ hU0 hV0 hD hC hP0 hQ hY
    (zero_le_one.trans hF) hE hPL hQL hR hm).trans_eq
  ring

end

end Pascal.Spectral

end SourceSpectralMass

section SourceSpectralTail

/- The truncation argument is adapted from the Apache-2.0
   Erdos287.DITail.Block and Erdos287.ClassicalDI.CorrectedBound.Truncation
   in the Goldbach proof repository. A Schwartz seminorm now decouples
   the decay exponent from the fixed physical cutoff. -/

open Erdos287 Erdos287.ClassicalDI.CorrectedBound
open Finset Filter PairPrimeMoment
open scoped SchwartzMap FourierTransform Topology

namespace Pascal.Spectral

noncomputable section

def fourierSeminorm (r j : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ j 0 (𝓕 (DICutoff.schwartzPhi r))

theorem fourierSeminorm_nonneg (r j : ℕ) : 0 ≤ fourierSeminorm r j := by
  unfold fourierSeminorm
  exact apply_nonneg _ _

set_option maxHeartbeats 2600000 in
private theorem scaled_fourier_tail_bound (r j : ℕ) (hj : 2 ≤ j)
    {D q H Y t : ℝ} (hD : 0 < D) (hq : 0 < q) (hH : 0 < H) (hY : 0 ≤ Y)
    (hqD : q / D ≤ H * Y) (ht : H < |t|) :
    ‖(𝓕 (DICutoff.schwartzPhi r)) ((D / q) * t)‖ ≤
      fourierSeminorm r j * Y ^ j * H ^ 2 * (t ^ 2)⁻¹ := by
  let s := (D / q) * t
  have hta : 0 < |t| := hH.trans ht
  have hs : |s| = (D / q) * |t| := by dsimp [s]; rw [abs_mul, abs_of_pos (div_pos hD hq)]
  have hs0 : 0 < |s| := by rw [hs]; positivity
  have hf : |s| ^ j * ‖(𝓕 (DICutoff.schwartzPhi r)) s‖ ≤ fourierSeminorm r j := by
    simpa only [Real.norm_eq_abs, fourierSeminorm] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 (DICutoff.schwartzPhi r)) j s
  have hseminorm := fourierSeminorm_nonneg r j
  have hratio : (H / |t|) ^ j ≤ (H / |t|) ^ 2 :=
    pow_le_pow_of_le_one (div_nonneg hH.le hta.le) ((div_le_one hta).mpr ht.le) hj
  calc
    _ ≤ fourierSeminorm r j / |s| ^ j := by
      apply (le_div_iff₀ (pow_pos hs0 j)).mpr
      change ‖(𝓕 (DICutoff.schwartzPhi r)) s‖ * |s| ^ j ≤ fourierSeminorm r j
      rwa [mul_comm]
    _ = fourierSeminorm r j * ((q / D) / |t|) ^ j := by
      have he : |s|⁻¹ = (q / D) / |t| := by
        rw [hs]
        field_simp
      rw [div_eq_mul_inv, ← inv_pow, he]
    _ ≤ fourierSeminorm r j * ((H * Y) / |t|) ^ j := by gcongr
    _ = fourierSeminorm r j * Y ^ j * (H / |t|) ^ j := by
      rw [mul_comm H Y, mul_div_assoc, mul_pow, mul_assoc]
    _ ≤ fourierSeminorm r j * Y ^ j * (H / |t|) ^ 2 :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg (fourierSeminorm_nonneg _ _) (pow_nonneg hY _))
    _ = _ := by rw [div_pow, sq_abs]; ring

private theorem cellFrequency_tail_bound (r j : ℕ) (hj : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 0 < H) (hY : 0 ≤ Y) (C : ℝ)
    (u v c : ℕ+) (n h : ℤ)
    (hqD : (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) (hh : H < |(h : ℝ)|) :
    ‖DIPoisson.cellFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r) D C u v c n h‖ ≤
      D * fourierSeminorm r j * Y ^ j * H ^ 2 * ((h : ℝ) ^ 2)⁻¹ := by
  have hq : (0 : ℝ) < DIPoisson.cellModulus v c := by
    exact_mod_cast NeZero.pos (DIPoisson.cellModulus v c)
  calc
    _ ≤ D * ‖(𝓕 (DICutoff.schwartzPhi r)) ((D / (DIPoisson.cellModulus v c : ℝ)) * h)‖ :=
      DITail.cellFrequency_norm_le r hD.le C u v c n h
    _ ≤ D * (fourierSeminorm r j * Y ^ j * H ^ 2 * ((h : ℝ) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (scaled_fourier_tail_bound r j hj hD hq hH hY hqD hh) hD.le
    _ = _ := by ring

set_option maxHeartbeats 2600000 in
private theorem block_tail_bound (r j : ℕ) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 2 ≤ H) (hY : 0 ≤ Y) (C : ℝ)
    (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ)
    (hqD : ∀ v ∈ Vs, ∀ c ∈ Cs, (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs F Cs B - ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      4 * D * fourierSeminorm r j * Y ^ j * H * DITail.cellL1 Us Vs F Cs B := by
  let K := D * fourierSeminorm r j * Y ^ j * H ^ 2 * DITail.cellL1 Us Vs F Cs B
  have hL : 0 ≤ DITail.cellL1 Us Vs F Cs B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hseminorm := fourierSeminorm_nonneg r j
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt (by linarith)).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    unfold DIPoisson.blockFrequency
    calc
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1 * DIPoisson.cellFrequency
            (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
            D C a.1.1 a.1.2 a.2.2 a.2.1 h.val‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1‖ *
            (D * fourierSeminorm r j * Y ^ j * H ^ 2 * ((h.val : ℝ) ^ 2)⁻¹) := by
        apply sum_le_sum
        intro a ha
        have ha' := mem_product.mp ha
        have hav := (mem_product.mp ha'.1).2
        have hac := (mem_product.mp ha'.2).2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (cellFrequency_tail_bound r j hj2 hD (by linarith) hY C _ _ _ _ _
            (hqD _ hav _ hac) hh) (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; dsimp [K, DITail.cellL1]; ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
        ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h.val‖ :=
      DIPoisson.blockCount_truncation_norm_le _ _ hD C Us Vs F Cs B ⌊H⌋₊
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (DIPoisson.summable_norm_blockFrequency _ _ hD C Us Vs F Cs B |>.subtype _).tsum_le_tsum
        hpoint (hs.mul_left K)
    _ = K * (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (DITail.real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp [K]; field_simp

set_option maxHeartbeats 2600000 in
private theorem physical_tail_bound (r j : ℕ) (hj : 2 ≤ j) {ε X H D C U V W : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hUX : U ≤ X) (hVX : V ≤ X) (hWX : W ≤ X)
    (hHlo : completionHeight ε X V C D ≤ H)
    (hHhi : H ≤ 3 * completionHeight ε X V C D)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      1800 * fourierSeminorm r j * X ^ (6 - ε * j) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hH : 2 ≤ H := (completionHeight_ge_two hX hε).trans hHlo
  have hlen : D * H ≤ 30 * X ^ ε * X ^ 2 := by
    calc
      _ ≤ D * (3 * completionHeight ε X V C D) :=
        mul_le_mul_of_nonneg_left hHhi hD0.le
      _ = 3 * (D * completionHeight ε X V C D) := by ring
      _ ≤ 3 * (10 * X ^ ε * X ^ 2) :=
        mul_le_mul_of_nonneg_left
          (length_mul_completionHeight_le hX hD0 hDX hVX (by linarith) hCX)
          (by norm_num)
      _ = _ := by ring
  have hcard : (Cs.card : ℝ) ≤ 5 * X :=
    (DIZeroFrequency.card_pnat_le Cs (by linarith : 0 ≤ 5 * C) hCs).trans
      (by linarith)
  have hL1 := DITail.coefficientL1_le Us Vs F B hX
    (fun u hu ↦ (hUs u hu).trans (by linarith))
    (fun v hv ↦ (hVs v hv).trans (by linarith)) (hF.trans (by linarith))
  have hcoef0 : 0 ≤ DITail.coefficientL1 Us Vs F B :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hqD (v : ℕ+) (hv : v ∈ Vs) (c : ℕ+) (hc : c ∈ Cs) :
      (DIPoisson.cellModulus v c : ℝ) / D ≤ H * X ^ (-ε) :=
    (modulus_div_le_completionHeight hX hD0 v c (hVs v hv) (hCs c hc)).trans
      (mul_le_mul_of_nonneg_right hHlo (Real.rpow_nonneg hX0.le _))
  have hseminorm := fourierSeminorm_nonneg r j
  have hraw := block_tail_bound r j hj hD0 hH
    (Real.rpow_nonneg hX0.le _) C Us Vs F Cs B hqD
  have hpow : (X ^ (-ε)) ^ j * X ^ ε * X ^ (5 : ℕ) =
      X ^ (5 + ε - ε * j) := by
    rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_natCast X 5,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (4 * fourierSeminorm r j * (X ^ (-ε)) ^ j) *
        (D * H) * (Cs.card : ℝ) * DITail.coefficientL1 Us Vs F B := by
      convert hraw using 1
      rw [DITail.cellL1_eq]
      ring
    _ ≤ (4 * fourierSeminorm r j * (X ^ (-ε)) ^ j) *
        (30 * X ^ ε * X ^ 2) * (5 * X) *
          (3 * X ^ 2 * Real.sqrt (DITail.coefficientMass Us Vs F B)) := by
      gcongr
    _ = 1800 * fourierSeminorm r j * X ^ (5 + ε - ε * j) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
      rw [← hpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
        (mul_nonneg (by norm_num) (fourierSeminorm_nonneg _ _))

set_option maxHeartbeats 2600000 in
theorem rounded_physical_tail_bound (r j : ℕ) (hj : 2 ≤ j) {ε X D C U V W : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hUX : U ≤ X) (hVX : V ≤ X) (hWX : W ≤ X)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight ε X V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      1800 * fourierSeminorm r j * X ^ (6 - ε * j) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hh := secondHRoundHeight_bounds
    (show 1 ≤ completionHeight ε X V C D by
      linarith [completionHeight_ge_two (V := V) (C := C) (D := D) hX hε])
  simpa only [Nat.floor_natCast] using
    physical_tail_bound r j hj hε hε1 hX hD hDX hC hCX hUX hVX hWX
      hh.1 hh.2 Us Vs Cs F hUs hVs hCs hF B

theorem compact_tail_eventually {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {D C U V W : ℝ},
      1 ≤ D → D ≤ x ^ (3 : ℕ) → 1 ≤ C → C ≤ x ^ (3 : ℕ) →
      U ≤ x ^ (3 : ℕ) → V ≤ x ^ (3 : ℕ) → W ≤ x ^ (3 : ℕ) →
      ∀ (Us Vs : Finset ℕ+) (F : Finset ℤ),
        (∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U) →
        (∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V) →
        (F.card : ℝ) ≤ 2 * W →
        ∀ B : ℕ+ → ℕ+ → ℤ → ℂ,
          ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
              (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B -
            ∑ h ∈ DIPoisson.finiteFrequencies
              (secondHRoundHeight (completionHeight η x V C D)),
              DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
                (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
            x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (110 / η)
  have hj' := (div_lt_iff₀ hη).mp hj
  have hη₂ : (2 : ℝ) * η ≤ 110 := by linarith
  have hj₂ : 2 ≤ j := by
    have hj₀ : (2 : ℝ) ≤ j := by nlinarith only [hj', hη, hη₂]
    exact_mod_cast hj₀
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    constant_mul_rpow_eventually (1800 * fourierSeminorm DICutoff.order j)
      (show 18 - η * j < -90 by linarith)] with x hx hpay
  intro D C U V W hD hDX hC hCX hUX hVX hWX Us Vs F hUs hVs hF B
  have hx₀ := zero_lt_one.trans_le hx
  have hcubic : completionHeight (η / 3) (x ^ 3) V C D = completionHeight η x V C D := by
    unfold completionHeight
    rw [← Real.rpow_natCast_mul hx₀.le]
    congr 3
    push_cast
    ring
  have hpow : (x ^ (3 : ℕ)) ^ (6 - η / 3 * j) = x ^ (18 - η * j) := by
    rw [← Real.rpow_natCast_mul hx₀.le]
    congr 1
    push_cast
    ring
  have hC₀ := zero_lt_one.trans_le hC
  have hh := rounded_physical_tail_bound DICutoff.order j hj₂
    (show 0 ≤ η / 3 by positivity) (show η / 3 ≤ 1 by linarith)
    (one_le_pow₀ (n := 3) hx) hD hDX hC hCX hUX hVX hWX Us Vs
    (activeCompactModuli C) F hUs hVs (fun _ hc => (mem_filter.mp hc).2) hF B
  rw [hcubic, hpow, blockCount_active_moduli _ hC₀] at hh
  simp only [blockFrequency_active_moduli _ hC₀] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hpay (Real.sqrt_nonneg _))

end

end Pascal.Spectral

end SourceSpectralTail

end PsLibPSpectral009Scope

section PsLibPSpectral010Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral010
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of SpectralPhysical.
/- The physical skew argument is adapted from the Apache-2.0 DistributionSwitch
   declarations. The physical cutoffs and spectral gain are preserved. -/

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.ClassicalDI.IntervalMean
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial BesselTransform
open SpectralResolution SpectralProbe DIBilinear DIAverage DIMellin PairPrimeMoment
open DistributionSwitch Finset
open scoped Topology ComplexConjugate SchwartzMap FourierTransform

namespace Pascal.Spectral

noncomputable section

def TailBound (η x : ℝ) : Prop :=
    ∀ {D C U V W : ℝ},
      1 ≤ D → D ≤ x ^ (3 : ℕ) → 1 ≤ C → C ≤ x ^ (3 : ℕ) →
      U ≤ x ^ (3 : ℕ) → V ≤ x ^ (3 : ℕ) → W ≤ x ^ (3 : ℕ) →
      ∀ (Us Vs : Finset ℕ+) (F : Finset ℤ),
        (∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U) →
        (∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V) →
        (F.card : ℝ) ≤ 2 * W →
        ∀ B : ℕ+ → ℕ+ → ℤ → ℂ,
          ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
              (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B -
            ∑ h ∈ DIPoisson.finiteFrequencies
              (secondHRoundHeight (completionHeight η x V C D)),
              DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
                (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
            x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B)

theorem tailBound_eventually {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ x : ℝ in atTop, TailBound η x :=
  compact_tail_eventually hη hη₁

def blockFactor (K ρ x U V Q F Ycap : ℝ) (J : ℕ) : ℝ :=
  3 * (320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 +
    4 * (J + 1 : ℕ) ^ 2 * K * F *
      (U * V) ^ (5 * ρ) * (1 + Real.log (2 * Ycap)) ^ 2 + x ^ (-180 : ℝ))

set_option maxHeartbeats 2600000 in
private theorem skew_block_bound {η x U V D C Q F E R Z : ℝ}
    (hx : 1 ≤ x) (hTail : TailBound η x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ≤
      signedZeroBudget D U V Q E +
        skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight η x V C D)) +
        x ^ (-90 : ℝ) * Real.sqrt E := by
  let J := secondHRoundIndex (completionHeight η x V C D)
  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) :
      U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds (zero_lt_one.trans hU).le (mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) :
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds (zero_lt_one.trans_le hV).le (mem_subtype.mp hv)
  have ht := hTail hD hDX hC hCX hUX hVX hQX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negativeW (zero_le_one.trans hQ)) (fun u v w => B u v w)
  rw [← sharedShortPhysicalBlock_eq_blockCount] at ht
  have hz := signed_zero_norm_sq_le DICutoff.order (zero_le_one.trans hD)
    (zero_lt_one.trans_le hC) hU.le hV (show 1 ≤ 2 * Q by linarith)
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negativeW Q) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith)⟩)
    (sharedShortSignedWindow_ne_zero negativeW Q)
    (fun w hw => (sharedShortSignedWindow_bounds negativeW (zero_le_one.trans hQ) w hw).2)
    (fun u v w => B u v w)
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hx0 := zero_lt_one.trans_le hx
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity))
  have hz' := Real.le_sqrt_of_sq_le (hz.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
  have hs : ‖∑ negativeH : Bool, ∑ j ∈ range (J + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
      skewBudget U V D C Q F E Z (zero_lt_one.trans hU)
        (zero_lt_one.trans_le hV) J := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    apply sum_le_sum
    intro negativeH _
    apply sum_le_sum
    intro j hj
    exact physical_weighted_bound hU (zero_lt_one.trans_le hV)
      (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le hQ)
      (hY j hj) rfl negativeH negativeW B hF hR hZ hB hW hdiv
  rw [sharedShortPhysicalBlock_signed_rounded_decomposition D C Q U V negativeW J]
  exact norm_add₃_le.trans (add_le_add (add_le_add hz' hs) ht')

set_option maxHeartbeats 2600000 in
private theorem skew_block_square {η x U V D C Q F E R Z : ℝ}
    (hx : 1 ≤ x) (hTail : TailBound η x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      3 * (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * E +
        skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight η x V C D)) ^ 2 +
        x ^ (-180 : ℝ) * E) := by
  let S := skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
    (secondHRoundIndex (completionHeight η x V C D))
  let Z₀ := signedZeroBudget D U V Q E
  let T := x ^ (-90 : ℝ) * Real.sqrt E
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hB
  have hx0 := zero_lt_one.trans_le hx
  have hb := skew_block_bound hx hTail hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B hF hR hZ hB hW hdiv hY
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hthree : (Z₀ + S + T) ^ 2 ≤ 3 * (Z₀ ^ 2 + S ^ 2 + T ^ 2) := by
    nlinarith [sq_nonneg (Z₀ - S), sq_nonneg (Z₀ - T), sq_nonneg (S - T)]
  have hz : Z₀ ^ 2 = 160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3 * E := by
    have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
    have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    exact Real.sq_sqrt (by positivity)
  have ht : T ^ 2 = x ^ (-180 : ℝ) * E := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hE, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  exact hs.trans (hthree.trans_eq (by rw [hz, ht]))

set_option maxHeartbeats 2600000 in
private theorem physical_skew_KSq_power {η ρ A x U V D C Q F Ycap E R Z : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/5) (hA : 1 ≤ A)
    (havg : ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (L ^ (2 : ℕ) / P) P
        (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        A * L ^ (1 + 5 * ρ) * P)
    (hx : 1 ≤ x) (hTail : TailBound η x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F) (_hYcap : 1 ≤ Ycap)
    (hZ0 : 0 < Z) (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ Ycap) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      blockFactor (fullSourceSquareConstant * massConstant A) ρ x U V Q F Ycap
        (secondHRoundIndex (completionHeight η x V C D)) *
          skewKSq U V Q C D Z *
          E := by
  let J := secondHRoundIndex (completionHeight η x V C D)
  let B₀ := (fullSourceSquareConstant * massConstant A) * F * (U * V) ^ (5 * ρ) *
    (1 + Real.log (2 * Ycap)) ^ 2 * skewNonzero U V C D Z * E
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hD0 := zero_lt_one.trans_le hD
  have hC0 := zero_lt_one.trans_le hC
  have hK : 0 ≤ fullSourceSquareConstant * massConstant A := by
    unfold fullSourceSquareConstant massConstant
    positivity [sourceSquareConstant_pos]
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hB
  have hNZ : 0 ≤ skewNonzero U V C D Z := by unfold skewNonzero; positivity
  have hAB : 0 ≤ B₀ := by
    dsimp only [B₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hK (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _))
        (sq_nonneg _)) hNZ) hE
  have hper (j : ℕ) (hj : j ∈ range (J + 1)) :
      (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
        sourceGeometryBudget U V (secondHWindowScale j) Q (Z / (2 * Real.pi)) D
          (sourceWindowY U V C (secondHWindowScale j) Q) F E (by
            have hp := secondHWindowScale_one_le j; positivity)) ^ 2 ≤ B₀ := by
    have hY1 := typeISecondCSource_window_one (hYlo j hj)
    apply (skew_square_power hρ hρ₁ hA havg hZ0 hU hV hD0 hC0
      (secondHWindowScale_one_le j) (zero_lt_one.trans_le hQ) hY1
      (hPL j hj) hQL hF hE).trans
    have hlog := Real.log_le_log (show 0 < 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)
      (mul_le_mul_of_nonneg_left (hYhi j hj) (by norm_num : (0 : ℝ) ≤ 2))
    have hsq := pow_le_pow_left₀
      (show 0 ≤ 1 + Real.log (2 * sourceWindowY U V C (secondHWindowScale j) Q) by
        linarith [Real.log_nonneg (show 1 ≤ 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)])
      (add_le_add (le_refl (1 : ℝ)) hlog) 2
    have hh := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ (fullSourceSquareConstant * massConstant A) * F * (U * V) ^ (5 * ρ) *
        skewNonzero U V C D Z * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
          (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) hNZ) hE)
    dsimp only [B₀]
    convert hh using 1 <;> ring
  have hs : skewBudget U V D C Q F E Z hU0 hV0 J ^ 2 ≤ 4 * (J + 1 : ℕ) ^ 2 * B₀ := by
    apply (skewBudget_square U V D C Q F E Z hU0 hV0 J).trans
    have hh := sum_le_sum hper
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4 * (J + 1 : ℕ) by positivity)
    convert hh' using 1; ring
  have hNZle : skewNonzero U V C D Z ≤ skewKSq U V Q C D Z :=
    le_add_of_nonneg_right (by positivity)
  have hZle : D ^ 2 * Q * U ≤ skewKSq U V Q C D Z :=
    le_add_of_nonneg_left hNZ
  have hK1 : 1 ≤ skewKSq U V Q C D Z :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hD) hQ) hU.le).trans hZle
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hz := mul_le_mul_of_nonneg_left hZle
    (show 0 ≤ 320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 * E by positivity)
  have hspec := mul_le_mul_of_nonneg_left hNZle
    (show 0 ≤ 4 * (J + 1 : ℕ) ^ 2 * (fullSourceSquareConstant * massConstant A) * F *
      (U * V) ^ (5 * ρ) * (1 + Real.log (2 * Ycap)) ^ 2 * E by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        hK) (by linarith))
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hE)
  have htail := mul_le_mul_of_nonneg_left hK1
    (show 0 ≤ x ^ (-180 : ℝ) * E by
      exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _) hE)
  have hb := skew_block_square hx hTail hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B (by linarith) hR hZ hB hW hdiv hYlo
  apply hb.trans
  have hh := add_le_add (add_le_add hz (hs.trans (by
    dsimp only [B₀]
    convert hspec using 1; ring))) htail
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [blockFactor]
  convert hh' using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem skew_window_scale {η x B S : ℝ} (hη : 0 ≤ η) (hx : 1 ≤ x) (hB : 0 < B) (hS : 1 ≤ S)
    {j : ℕ} (hj : j ∈ range (secondHRoundIndex (completionHeight η x 1 (B * S) B) + 1)) :
    secondHWindowScale j ≤ 15 * x ^ η * S := by
  let Y := completionHeight η x 1 (B * S) B
  have hY : 1 ≤ Y :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (completionHeight_ge_two hx hη)
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hend : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j : ℝ) ≤ 3 * Y :=
    (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hY).2
  have he : Y = 10 * x ^ η * S := by
    dsimp only [Y, completionHeight]
    rw [one_mul, mul_comm B S, mul_div_cancel_right₀ S hB.ne', max_eq_right hS]
  rw [he] at h
  unfold secondHWindowScale
  linarith only [h]

set_option maxHeartbeats 2600000 in
theorem skew_window_geometry {η x U B S W : ℝ}
    (hη : 0 ≤ η) (hx : 1 ≤ x) (hU : 1 ≤ U) (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hW : 1 ≤ W) (hWU : W ≤ U)
    (hUx : U ≤ x) (hCx : B * S ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ η ≤ B)
    (hUlarge : 15 * x ^ η * S ≤ U)
    {j : ℕ} (hj : j ∈ range (secondHRoundIndex (completionHeight η x 1 (B * S) B) + 1)) :
    secondHWindowScale j ≤ U ∧
      100 * Real.exp 6 ≤ sourceWindowY U 1 (B * S) (secondHWindowScale j) W ∧
      sourceWindowY U 1 (B * S) (secondHWindowScale j) W ≤ x ^ (3 : ℕ) := by
  let P := secondHWindowScale j
  have hP : 1 ≤ P := secondHWindowScale_one_le j
  have hP' : P ≤ 15 * x ^ η * S := skew_window_scale hη hx (by linarith) hS hj
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hL : 1 ≤ x ^ η * S :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx hη) hS
  refine ⟨hP'.trans hUlarge, ?_, ?_⟩
  · have hs : Real.sqrt (P * W) ≤ 4 * (x ^ η * S) * Real.sqrt U := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h15 : 15 * (x ^ η * S) ≤ 16 * (x ^ η * S) ^ 2 := by
        nlinarith [sq_nonneg (x ^ η * S - 1)]
      calc
        P * W ≤ (15 * (x ^ η * S)) * U := by
          exact mul_le_mul (by simpa only [mul_assoc] using hP') hWU (by positivity) (by positivity)
        _ ≤ (16 * (x ^ η * S) ^ 2) * U := by gcongr
        _ = _ := by simp only [mul_pow, Real.sq_sqrt hU0]; ring
    unfold sourceWindowY
    rw [one_mul]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (P * W))).mpr
    calc
      _ ≤ 100 * Real.exp 6 * (2 * 4 * (4 * (x ^ η * S) * Real.sqrt U)) := by
        gcongr
        exact Real.pi_lt_four.le
      _ = (3200 * Real.exp 6 * x ^ η) * S * Real.sqrt U := by ring
      _ ≤ _ := by gcongr
  · have hs : Real.sqrt U ≤ x := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, hUx.trans (by nlinarith)⟩
    have hd : 1 ≤ 2 * Real.pi * Real.sqrt (P * W) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hP hW))
    unfold sourceWindowY
    rw [one_mul]
    calc
      _ ≤ B * S * Real.sqrt U := div_le_self (by positivity) hd
      _ ≤ x * x := mul_le_mul hCx hs (by positivity) (by linarith)
      _ ≤ x ^ (3 : ℕ) := by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

private theorem completionHeight_bound {η x V C D : ℝ}
    (hη : η ≤ 1) (hx : 10 ≤ x) (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    completionHeight η x V C D ≤ x ^ (10 : ℕ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpow : x ^ η ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hη
  have hratio : V * C / D ≤ x ^ (6 : ℕ) := by
    apply (div_le_self (by positivity : 0 ≤ V * C) hD).trans
    convert mul_le_mul hVX hCX (by linarith : 0 ≤ C) (pow_nonneg hx0.le 3) using 1; ring
  have hm : max 1 (V * C / D) ≤ x ^ (6 : ℕ) :=
    max_le (one_le_pow₀ hx1) hratio
  unfold completionHeight
  calc
    _ ≤ x * x * x ^ (6 : ℕ) := mul_le_mul
      (mul_le_mul hx hpow (Real.rpow_nonneg hx0.le _) hx0.le) hm (by positivity) (by positivity)
    _ = x ^ (8 : ℕ) := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)

private theorem logarithm_le_physical_power {ρ x k Z : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hx : 1 ≤ x) (hk : 1 ≤ k) (hk₄ : k ≤ 4)
    (hZ : 1 ≤ Z) (hZX : Z ≤ x ^ (3 : ℕ)) :
    1 + Real.log (k * Z) ≤ (4 / ρ) * x ^ (10 * ρ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hk₀ := zero_lt_one.trans_le hk
  have hkZ := one_le_mul_of_one_le_of_one_le hk hZ
  calc
    _ ≤ ρ⁻¹ * (k*Z)^ρ := one_add_log_le_power hρ hρ₁ hkZ
    _ ≤ ρ⁻¹ * (4 * x ^ (3 : ℕ)) ^ ρ := by gcongr
    _ = ρ⁻¹ * (4 : ℝ)^ρ * x ^ (3 * ρ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
        ← Real.rpow_natCast_mul (zero_le_one.trans hx)]
      norm_num
      ring
    _ ≤ _ := by
      have h4 : (4 : ℝ)^ρ ≤ 4 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hρ₁
      rw [div_eq_mul_inv, mul_comm 4]
      gcongr
      linarith

private theorem completionIndex_le_physical_power {η ρ x V C D : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hx : 10 ≤ x)
    (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    ((secondHRoundIndex (completionHeight η x V C D) + 1 : ℕ) : ℝ) ≤
      (4/ρ) * x^(10*ρ) := by
  let Y := completionHeight η x V C D
  have hx₁ : 1 ≤ x := by linarith
  have hY : 1 ≤ Y := (by norm_num : (1 : ℝ) ≤ 2).trans (completionHeight_ge_two hx₁ hη)
  have hY₀ := zero_lt_one.trans_le hY
  have hlog := one_add_log_le_power hρ hρ₁ hY
  have hpow : Y ^ ρ ≤ x ^ (10*ρ) := by
    apply (Real.rpow_le_rpow hY₀.le (completionHeight_bound hη₁ hx hV hC hD hVX hCX) hρ.le).trans_eq
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hx₁)]
    norm_num
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  calc
    _ ≤ 1 + 2 * Real.log Y := secondHRoundIndex_log_bound hY
    _ ≤ 2 * (ρ⁻¹ * Y ^ ρ) := by linarith
    _ ≤ 2 * (ρ⁻¹ * x ^ (10*ρ)) := by gcongr
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith only [show 0 ≤ ρ⁻¹ * x^(10*ρ) by positivity]

set_option maxHeartbeats 2600000 in
private theorem factor_bound {η ρ K x U V D C Q F Ycap : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hK : 0 ≤ K) (hx : 10 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ : 1 ≤ Q) (hY : 1 ≤ Ycap) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hF : 1 ≤ F) (hFX : F ≤ x^ρ) (hUX : U ≤ x ^ (3 : ℕ))
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ))
    (hQX : Q ≤ x ^ (3 : ℕ)) (hYX : Ycap ≤ x ^ (3 : ℕ)) :
    blockFactor K ρ x U V Q F Ycap (secondHRoundIndex (completionHeight η x V C D)) ≤
      (3 * (320000 * (4/ρ)^6 + 4 * K * (4/ρ)^4 + 1)) * x ^ (71*ρ) := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hp : 0 ≤ x ^ (10*ρ) := by positivity
  have hq := logarithm_le_physical_power hρ hρ₁ hx₁ (show (1:ℝ) ≤ 2 by norm_num)
    (by norm_num) hQ hQX
  have hv := logarithm_le_physical_power hρ hρ₁ hx₁ (show (1:ℝ) ≤ 4 by norm_num)
    (by norm_num) hV hVX
  have hy := logarithm_le_physical_power hρ hρ₁ hx₁ (show (1:ℝ) ≤ 2 by norm_num)
    (by norm_num) hY hYX
  have hJ := completionIndex_le_physical_power hη hη₁ hρ hρ₁ hx hV hC hD hVX hCX
  have hq₀ : 0 ≤ 1 + Real.log (2*Q) := by linarith [Real.log_nonneg (show 1 ≤ 2*Q by linarith)]
  have hv₀ : 0 ≤ 1 + Real.log (4*V) := by linarith [Real.log_nonneg (show 1 ≤ 4*V by linarith)]
  have hy₀ : 0 ≤ 1 + Real.log (2*Ycap) := by linarith [Real.log_nonneg (show 1 ≤ 2*Ycap by linarith)]
  have hUV : (U*V)^(5*ρ) ≤ x^(30*ρ) := by
    have hh : U*V ≤ x ^ (6 : ℕ) := by
      convert mul_le_mul hUX hVX (by linarith : 0 ≤ V) (pow_nonneg hx₀.le 3) using 1; ring
    apply (Real.rpow_le_rpow (by positivity) hh (by positivity)).trans_eq
    rw [← Real.rpow_natCast_mul hx₀.le]
    norm_num
    ring_nf
  have htail : x ^ (-180 : ℝ) ≤ x^(71*ρ) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  let Z := (4/ρ) * x^(10*ρ)
  have hregular : 320000 * (1 + Real.log (2*Q))^3 * (1 + Real.log (4*V))^3 ≤
      320000 * (4/ρ)^6 * x^(71*ρ) := by
    calc
      _ ≤ 320000 * Z^3 * Z^3 := by gcongr
      _ = 320000 * (4/ρ)^6 * x^(60*ρ) := by
        dsimp [Z]
        rw [mul_pow]
        have he : (x^(10*ρ))^3 * (x^(10*ρ))^3 = x^(60*ρ) := by
          rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
          congr 1
          push_cast
          ring
        rw [← he]
        ring
      _ ≤ _ := by gcongr; linarith
  have hspec : 4 * (secondHRoundIndex (completionHeight η x V C D) + 1 : ℕ)^2 * K * F *
      (U*V)^(5*ρ) * (1 + Real.log (2*Ycap))^2 ≤
        4 * K * (4/ρ)^4 * x^(71*ρ) := by
    calc
      _ ≤ 4 * Z^2 * K * x^ρ * x^(30*ρ) * Z^2 := by gcongr
      _ = _ := by
        dsimp [Z]
        have he : (x^(10*ρ))^2 * x^ρ * x^(30*ρ) * (x^(10*ρ))^2 = x^(71*ρ) := by
          rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
            ← Real.rpow_add hx₀]
          congr 1
          push_cast
          ring
        rw [← he]
        ring
  unfold blockFactor
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hregular hspec) htail)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

def PhysicalSpectralInput (η σ x : ℝ) : Prop :=
    ∀ {U B S W E R Y : ℝ},
      1 < U → 1 ≤ B → 1 ≤ S →
      1 ≤ W → W ≤ U → U ≤ x → B * S ≤ x →
      3200 * Real.exp 6 * x ^ η ≤ B → 15 * x ^ η * S ≤ U →
      0 < R → 0 < Y → Y * U ≤ W * R →
      ∀ (negative : Bool) (b : ℕ → ℕ → ℤ → ℂ),
        DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
          (sharedShortSignedWindow negative W) (fun u v w => b u v w) ≤ E →
        WeightedBlock U 1 W R E negative b →
        ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) B (B * S) (typeISecondWindowPNats U)
            (typeISecondWindowPNats 1) (sharedShortSignedWindow negative W)
            (typeISecondCompactPNats (B * S)) (fun u v w => b u v w)‖ ^ 2 ≤
          x ^ σ * skewKSq U 1 W (B * S) B (B * S / Real.sqrt Y) * E

set_option maxHeartbeats 3000000 in
theorem physical_skew_block_single_eventually {η σ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hσ : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, PhysicalSpectralInput η σ x := by
  let ρ := min (σ/100) (1/100 : ℝ)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ₁ : ρ ≤ 1/5 := (min_le_right _ _).trans (by norm_num)
  have hρσ : 71*ρ < σ := by
    have h := min_le_left (σ/100) (1/100 : ℝ)
    change ρ ≤ σ/100 at h
    linarith
  obtain ⟨A,hA,havg⟩ := interval_average_power hρ hρ₁
  let K := fullSourceSquareConstant * massConstant A
  have hK : 0 ≤ K := by
    dsimp [K, fullSourceSquareConstant, massConstant]
    positivity [sourceSquareConstant_pos]
  let A₀ := 3 * (320000 * (4/ρ)^6 + 4 * K * (4/ρ)^4 + 1)
  filter_upwards [eventually_ge_atTop (10 : ℝ), tailBound_eventually hη hη₁,
    divisor_dyadic_eventually hρ, constant_mul_rpow_eventually A₀ hρσ]
    with x hx htail hdiv hpay
  intro U B S W E R Y hU hB hS hW hWU hUx hCx hBlarge hUlarge hR hY hYheight negative b hMass hColumn
  have hx₁ : 1 ≤ x := by linarith
  have hx₃ : x ≤ x ^ (3 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx₁ (by decide : 1 ≤ 3)
  have hx₃₁ : 1 ≤ x ^ (3 : ℕ) := hx₁.trans hx₃
  have hC := one_le_mul_of_one_le_of_one_le hB hS
  have hBX : B ≤ x := (le_mul_of_one_le_right (by linarith) hS).trans hCx
  have hWX := hWU.trans hUx
  have hZ₀ : 0 < B*S / Real.sqrt Y := by positivity
  have hlevel : 4 * (U * 1) ≤ x ^ (3 : ℕ) := by
    rw [mul_one]
    have h4 : 4 ≤ x ^ (2 : ℕ) := by nlinarith
    calc
      4 * U ≤ 4 * x := by gcongr
      _ ≤ x ^ (2 : ℕ) * x := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hx₁)
      _ = _ := by ring
  have hdiv' (l : ℕ+) (_hlow : U * 1 ≤ (l : ℝ)) (hhigh : (l : ℝ) ≤ 4 * (U * 1)) :
      ((l : ℕ).divisors.card : ℝ) ≤ x^ρ := hdiv l l.pos (hhigh.trans hlevel)
  have hgeom {j : ℕ}
      (hj : j ∈ range (secondHRoundIndex (completionHeight η x 1 (B * S) B) + 1)) :=
    skew_window_geometry hη.le hx₁ hU.le hB hS hW hWU hUx hCx hBlarge hUlarge hj
  have hb := physical_skew_KSq_power hρ hρ₁ hA havg hx₁ htail hU le_rfl hW
    (by simpa only [mul_one] using hWU) hB (hBX.trans hx₃) hC (hCx.trans hx₃)
    (hUx.trans hx₃) hx₃₁ (hWX.trans hx₃) negative b
    (Real.one_le_rpow hx₁ hρ.le) hx₃₁ hZ₀ hR
    (skew_height_condition (zero_lt_one.trans hU) hY hYheight) hMass hColumn hdiv'
    (fun _ hj => by simpa only [mul_one] using (hgeom hj).1)
    (fun _ hj => (hgeom hj).2.1) (fun _ hj => (hgeom hj).2.2)
  have hF := Real.one_le_rpow hx₁ hρ.le
  have hfactor := (factor_bound hη.le hη₁ hρ (by linarith) hK hx hU.le le_rfl hW hx₃₁ hC hB
    hF le_rfl (hUx.trans hx₃) hx₃₁ (hCx.trans hx₃) (hWX.trans hx₃) le_rfl).trans hpay
  have hKSq := skewKSq_nonneg (by linarith : 0 ≤ U) (by norm_num : (0:ℝ) ≤ 1)
    (zero_le_one.trans hW) (zero_le_one.trans hC) (zero_le_one.trans hB) hZ₀.le
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hMass
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hKSq) hE)

end

end Pascal.Spectral

end PsLibPSpectral010Scope
