import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral008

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
  convert hh using 1 <;> simp only [firstMassBudget, massConstant] <;> ring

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
