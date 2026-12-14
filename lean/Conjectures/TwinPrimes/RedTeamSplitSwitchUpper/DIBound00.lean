import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIFamily00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DILimits00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Gain
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

set_option maxHeartbeats 2600000 in
def classicalGain (L V C : ℝ) : ℝ :=
  max 1 ((C ^ 2 * V / L ^ 2) ^ (1 / 4 : ℝ))

set_option maxHeartbeats 2600000 in
theorem classicalGain_nonneg (L V C : ℝ) : 0 ≤ classicalGain L V C :=
  zero_le_one.trans (le_max_left _ _)

set_option maxHeartbeats 2600000 in
theorem classical_gain_ratio {L l V C P T Y : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hT : 0 < T) (hl : L ≤ l)
    (hscale : Y ^ 2 * P * T = C ^ 2 * V * L) :
    Y ^ 2 / ((L ^ 2 / P) * max 1 (l / T)) ≤ C ^ 2 * V / L ^ 2 := by
  have hB : L / T ≤ max 1 (l / T) :=
    (div_le_div_of_nonneg_right hl hT.le).trans (le_max_right _ _)
  have hh := div_le_div_of_nonneg_left (sq_nonneg Y)
    (mul_pos (div_pos (sq_pos_of_pos hL) hP) (div_pos hL hT))
    (mul_le_mul_of_nonneg_left hB (div_pos (sq_pos_of_pos hL) hP).le)
  apply hh.trans_eq
  calc
    _ = (Y ^ 2 * P * T) / (L ^ 2 * L) := by field_simp
    _ = _ := by rw [hscale]; field_simp

set_option maxHeartbeats 2600000 in
theorem classical_gain_balance {L l V C P T Y : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hT : 0 < T) (hl : L ≤ l)
    (hscale : Y ^ 2 * P * T = C ^ 2 * V * L) :
    (max 1 (Y ^ 2 / ((L ^ 2 / P) * max 1 (l / T)))) ^ (1 / 4 : ℝ) ≤
      classicalGain L V C := by
  have hr := classical_gain_ratio hL hP hT hl hscale
  apply (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
    (max_le_max_left 1 hr) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
  by_cases h : C ^ 2 * V / L ^ 2 ≤ 1
  · rw [max_eq_left h, Real.one_rpow]
    exact le_max_left _ _
  · rw [max_eq_right (le_of_not_ge h)]
    exact le_max_right _ _

set_option maxHeartbeats 2600000 in
theorem exceptional_growth_balance {L l V C P T Y r : ℝ} (hL : 0 < L)
    (hP : 0 < P) (hT : 0 < T) (hY : 0 < Y) (hl : L ≤ l)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hscale : Y ^ 2 * P * T = C ^ 2 * V * L) :
    Y ^ (2 * r) ≤ classicalGain L V C *
      (L ^ 2 / P) ^ r * (max 1 (l / T)) ^ r := by
  apply (SpectralProbe.exceptional_growth_balance hY
    (div_pos (sq_pos_of_pos hL) hP)
    (zero_lt_one.trans_le (le_max_left _ _)) hr0 hr).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (classical_gain_balance hL hP hT hl hscale)
    (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

set_option maxHeartbeats 2600000 in
def correctedKSq (U V W C D : ℝ) : ℝ :=
  C * V * (U * V + W) * (C + D * U) +
    C ^ 2 * D * V * Real.sqrt ((U * V + W) * U) + D ^ 2 * W * U

set_option maxHeartbeats 2600000 in
def nonzeroKSq (U V C D : ℝ) : ℝ :=
  C * D * U ^ 2 * V ^ 2 + C ^ 2 * D * U * V * Real.sqrt V

set_option maxHeartbeats 2600000 in
theorem correctedKSq_nonneg {U V W C D : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ correctedKSq U V W C D := by
  unfold correctedKSq
  positivity

set_option maxHeartbeats 2600000 in
theorem nonzeroKSq_add_correction_le {U V W C D : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    nonzeroKSq U V C D + D ^ 2 * W * U ≤ correctedKSq U V W C D := by
  have hfirst : C * D * U ^ 2 * V ^ 2 ≤
      C * V * (U * V + W) * (C + D * U) := by
    calc
      _ = (C * V) * (U * V) * (D * U) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW)
          (mul_nonneg hC hV)) (le_add_of_nonneg_left hC)
        (mul_nonneg hD hU) (by positivity)
  have hsqrt : U * Real.sqrt V ≤ Real.sqrt ((U * V + W) * U) := by
    have hs : Real.sqrt (U ^ 2 * V) = U * Real.sqrt V := by
      rw [Real.sqrt_mul (sq_nonneg U), Real.sqrt_sq hU]
    rw [← hs]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsecond := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ C ^ 2 * D * V by positivity)
  unfold correctedKSq nonzeroKSq
  nlinarith

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Monomials
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

set_option maxHeartbeats 2600000 in
def naturalGain (P₀ P : ℝ) : ℝ := min 1 ((P₀ / P) ^ 2)

set_option maxHeartbeats 2600000 in
theorem naturalGain_nonneg (P₀ P : ℝ) : 0 ≤ naturalGain P₀ P := by
  unfold naturalGain
  positivity

set_option maxHeartbeats 2600000 in
theorem natural_mass {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    P * naturalGain P₀ P ^ 2 ≤ P₀ := by
  have hg0 := naturalGain_nonneg P₀ P
  by_cases hh : P ≤ P₀
  · have hg : naturalGain P₀ P ≤ 1 := min_le_left _ _
    have hs : naturalGain P₀ P ^ 2 ≤ 1 := by nlinarith only [hg0, hg]
    exact ((mul_le_mul_of_nonneg_left hs hP.le).trans_eq (mul_one P)).trans hh
  have hr : P₀ / P ≤ 1 := (div_le_one hP).mpr (le_of_not_ge hh)
  have hr0 : 0 ≤ P₀ / P := div_nonneg hP₀.le hP.le
  have hs : (P₀ / P) ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
  unfold naturalGain
  rw [min_eq_right hs]
  calc
    _ = P₀ * (P₀ / P) ^ 3 := by field_simp
    _ ≤ P₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr) hP₀.le
    _ = _ := mul_one _

set_option maxHeartbeats 2600000 in
theorem classicalGain_sq_le {L V C : ℝ} (hL : 0 < L)
    (hV : 0 ≤ V) (hC : 0 ≤ C) :
    classicalGain L V C ^ 2 ≤ 1 + C * Real.sqrt V / L := by
  have hz : 0 ≤ C ^ 2 * V / L ^ 2 := by positivity
  have he : ((C ^ 2 * V / L ^ 2) ^ (1 / 4 : ℝ)) ^ 2 =
      C * Real.sqrt V / L := by
    rw [← Real.rpow_mul_natCast hz]
    norm_num only [show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : 0 ≤ C ^ 2 * V),
      Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC, Real.sqrt_sq hL.le]
  unfold classicalGain
  by_cases hh : (C ^ 2 * V / L ^ 2) ^ (1 / 4 : ℝ) ≤ 1
  · rw [max_eq_left hh]
    norm_num only [one_pow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right (le_of_not_ge hh), he]
    linarith

set_option maxHeartbeats 2600000 in
theorem classicalGain_mono_C {L V C₁ C₂ : ℝ}
    (hV : 0 ≤ V) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    classicalGain L V C₁ ≤ classicalGain L V C₂ := by
  unfold classicalGain
  apply max_le_max_left
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₁ hC 2) hV) (sq_nonneg L)

set_option maxHeartbeats 2600000 in
theorem natural_prefactor_sq_le {U V P C D : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) :
    (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
      classicalGain (U * V) V C) ^ 2 ≤ 2 * nonzeroKSq U V C D := by
  have hmass := natural_mass (P₀ := 2 * V * C / D) (by positivity) hP
  have hgain := classicalGain_sq_le (mul_pos hU hV) hV.le hC.le
  have he :
      (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
        classicalGain (U * V) V C) ^ 2 =
      (D ^ 2 * U ^ 2 * V) *
        (P * naturalGain (2 * V * C / D) P ^ 2) *
          classicalGain (U * V) V C ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
    ring
  rw [he]
  calc
    _ ≤ (D ^ 2 * U ^ 2 * V) * (2 * V * C / D) *
        (1 + C * Real.sqrt V / (U * V)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hmass (by positivity)
      · exact hgain
      · positivity
      · positivity
    _ = _ := by
      unfold nonzeroKSq
      field_simp

set_option maxHeartbeats 2600000 in
theorem natural_physical_prefactor_sq_le {U V P C D : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) (hD : 0 < D) :
    (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
      classicalGain (U * V) V (C / (2 * Real.pi))) ^ 2 ≤
      2 * nonzeroKSq U V C D := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hCle : C / (2 * Real.pi) ≤ C :=
    (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      (le_mul_of_one_le_right hC.le hpi)
  have hpre : 0 ≤ D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P :=
    mul_nonneg (by positivity) (naturalGain_nonneg _ _)
  apply (pow_le_pow_left₀ (mul_nonneg hpre (classicalGain_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left
      (classicalGain_mono_C hV.le (by positivity) hCle) hpre) 2).trans
  exact natural_prefactor_sq_le hU hV hP hC hD

set_option maxHeartbeats 2600000 in
theorem two_windows_factor_le {U V P T : ℝ} (hU : 0 < U) (hV : 0 < V)
    (_hP : 0 ≤ P) (hT : 0 ≤ T) (hPL : P ≤ U * V) (hTL : T ≤ U * V) :
    (1 + P / (U * V)) * (1 + T / (U * V)) ≤ 4 := by
  have hp := (div_le_one (mul_pos hU hV)).mpr hPL
  have ht := (div_le_one (mul_pos hU hV)).mpr hTL
  nlinarith [div_nonneg _hP (mul_pos hU hV).le,
    div_nonneg hT (mul_pos hU hV).le]

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Truncation
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def completionHeight (ε X V C D : ℝ) : ℝ :=
  10 * X ^ ε * max 1 (V * C / D)

set_option maxHeartbeats 2600000 in
theorem completionHeight_ge_two {ε X V C D : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) :
    2 ≤ completionHeight ε X V C D := by
  have hp : 1 ≤ X ^ ε := Real.one_le_rpow hX hε
  have hm : (1 : ℝ) ≤ max 1 (V * C / D) := le_max_left _ _
  unfold completionHeight
  nlinarith [mul_le_mul hp hm (by norm_num : (0 : ℝ) ≤ 1) (by linarith)]

set_option maxHeartbeats 2600000 in
theorem modulus_div_le_completionHeight {ε X V C D : ℝ}
    (hX : 1 ≤ X) (hD : 0 < D) (v c : ℕ+)
    (hv : ((v : ℕ) : ℝ) ≤ 2 * V) (hc : ((c : ℕ) : ℝ) ≤ 5 * C) :
    (DIPoisson.cellModulus v c : ℝ) / D ≤
      completionHeight ε X V C D * X ^ (-ε) := by
  have hv0 : 0 < V := by
    have hh : (0 : ℝ) < (v : ℕ) := by exact_mod_cast v.pos
    linarith
  have hc0 : 0 < C := by
    have hh : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
    linarith
  have hq : (DIPoisson.cellModulus v c : ℝ) ≤ 10 * (V * C) := by
    simp only [DIPoisson.cellModulus, PNat.mul_coe, Nat.cast_mul]
    nlinarith [mul_le_mul hv hc (by positivity : (0 : ℝ) ≤ (c : ℕ))
      (by positivity : 0 ≤ 2 * V)]
  have hX0 : 0 < X := by linarith
  have hcancel : X ^ ε * X ^ (-ε) = 1 := by
    rw [← Real.rpow_add hX0]
    simp
  calc
    _ ≤ 10 * (V * C / D) := by
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hq hD.le
    _ ≤ 10 * max 1 (V * C / D) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    _ = _ := by
      unfold completionHeight
      linear_combination -(10 * max 1 (V * C / D)) * hcancel

set_option maxHeartbeats 2600000 in
theorem length_mul_completionHeight_le {ε X V C D : ℝ}
    (hX : 1 ≤ X) (hD : 0 < D) (hDX : D ≤ X)
    (hVX : V ≤ X) (hC : 0 ≤ C) (hCX : C ≤ X) :
    D * completionHeight ε X V C D ≤ 10 * X ^ ε * X ^ 2 := by
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hVC : V * C ≤ X ^ 2 := by
    nlinarith [mul_le_mul hVX hCX hC (by linarith : 0 ≤ X)]
  have he : D * max 1 (V * C / D) = max D (V * C) := by
    rw [mul_max_of_nonneg _ _ hD.le, mul_one, mul_div_cancel₀ _ hD.ne']
  have hmax : max D (V * C) ≤ X ^ 2 := max_le (hDX.trans hXX) hVC
  calc
    _ = (10 * X ^ ε) * (D * max 1 (V * C / D)) := by
      unfold completionHeight
      ring
    _ = (10 * X ^ ε) * max D (V * C) := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

set_option maxHeartbeats 2600000 in
theorem physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {ε X H D C U V W : ℝ}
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
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - ε * r) *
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
  have hraw := DITail.block_tail_bound r r (Nat.le_succ _) hr hD0 hH
    (Real.rpow_nonneg hX0.le _) C Us Vs F Cs B hqD
  have hpow : (X ^ (-ε)) ^ r * X ^ ε * X ^ (5 : ℕ) =
      X ^ (5 + ε - ε * r) := by
    rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_natCast X 5,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-ε)) ^ r) *
        (D * H) * (Cs.card : ℝ) * DITail.coefficientL1 Us Vs F B := by
      convert hraw using 1
      rw [DITail.cellL1_eq]
      ring
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-ε)) ^ r) *
        (30 * X ^ ε * X ^ 2) * (5 * X) *
          (3 * X ^ 2 * Real.sqrt (DITail.coefficientMass Us Vs F B)) := by
      gcongr
    _ = 9000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (5 + ε - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
      rw [← hpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul
        (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 16 * (r + 1 : ℝ)) r] :
          (9000 : ℝ) * (16 * (r + 1 : ℝ)) ^ r ≤
            100000 * (16 * (r + 1 : ℝ)) ^ r)
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
        (by positivity) (by positivity)

set_option maxHeartbeats 2600000 in
theorem rounded_physical_tail_bound (r : ℕ) (hr : 2 ≤ r) {ε X D C U V W : ℝ}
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
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - ε * r) *
        Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hh := secondHRoundHeight_bounds
    (show 1 ≤ completionHeight ε X V C D by
      linarith [completionHeight_ge_two (V := V) (C := C) (D := D) hX hε])
  simpa only [Nat.floor_natCast] using
    physical_tail_bound r hr hε hε1 hX hD hDX hC hCX hUX hVX hWX
      hh.1 hh.2 Us Vs Cs F hUs hVs hCs hF B

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.TailPayment
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem cubic_completionHeight {x : ℝ} (hx : 0 < x) (V C D : ℝ) :
    completionHeight (spectralLoss / 3) (x ^ 3) V C D =
      completionHeight spectralLoss x V C D := by
  have hp : (x ^ (3 : ℕ)) ^ (spectralLoss / 3) = x ^ spectralLoss := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
    congr 1
    ring
  unfold completionHeight
  rw [hp]

set_option maxHeartbeats 2600000 in
theorem cubic_tail_power {x : ℝ} (hx : 0 < x) (r : ℕ) :
    (x ^ (3 : ℕ)) ^ (6 - spectralLoss / 3 * r) =
      x ^ (18 - spectralLoss * r) := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem rounded_tail_M0 {x D C U V W : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hWX : W ≤ x ^ (3 : ℕ))
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight spectralLoss x V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F Cs B h‖ ≤
      x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by
    have hv := Threshold.one_le_log_of_quarter_le hx
    exact hv.trans (Real.log_le_self hx0.le)
  have hraw := rounded_physical_tail_bound DICutoff.order
    (by norm_num [DICutoff.order] : 2 ≤ DICutoff.order)
    (by norm_num [spectralLoss] : 0 ≤ spectralLoss / 3)
    (by norm_num [spectralLoss] : spectralLoss / 3 ≤ 1)
    (one_le_pow₀ hx1 : 1 ≤ x ^ (3 : ℕ))
    hD hDX hC hCX hUX hVX hWX Us Vs Cs F hUs hVs hCs hF B
  rw [cubic_completionHeight hx0, cubic_tail_power hx0] at hraw
  have hpay := Threshold.cutoff_cubic_tail_payment hx
    (j := DICutoff.order) (by norm_num [DICutoff.order]) (by norm_num [DICutoff.order])
  have hpay' :
      100000 * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order *
        x ^ (18 - spectralLoss * DICutoff.order) ≤ x ^ (-90 : ℝ) := by
    simpa only [show (10 : ℝ) ^ 5 = 100000 by norm_num] using hpay
  exact hraw.trans (mul_le_mul_of_nonneg_right hpay' (Real.sqrt_nonneg _))

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.ColumnMass
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 2600000 in
theorem exceptionalBand_subset_window {T : ℝ} (hT : 1 / 4 ≤ T) :
    IntervalMean.exceptionalBand ⊆ Icc (0 : ℝ) T := by
  intro r hr
  have hh := IntervalMean.exceptionalBand_subset hr
  exact ⟨hh.1, hh.2.trans hT⟩

set_option maxHeartbeats 2600000 in
theorem surfaceMass_at_band {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 1 / 4 ≤ T) (Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ r in IntervalMean.exceptionalBand, Y ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN T I (fun n => star (a n)) hn0)) =
      IntervalMean.surfaceMass hN Y I a hn0 := by
  unfold IntervalMean.surfaceMass
  rw [← bandCoefficientVector_surfaceMeasure_restrict hN hT I
    (fun n => star (a n)) hn0 IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand IntervalMean.exceptionalBand_subset]

set_option maxHeartbeats 2600000 in
theorem fixed_surface_mass_bound {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    IntervalMean.surfaceMass hN (max 1 ((N : ℝ) / P)) I a hn0 ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let μ := surfaceSpectralMeasure hN
    (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)
  let w : ℝ → ℝ :=
    fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
  have hw : Continuous w := by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hi : IntegrableOn w Selberg.exceptionalSpectralBand μ :=
    hw.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : IntervalMean.exceptionalBand ⊆ Selberg.exceptionalSpectralBand :=
    fun _ hr => ⟨hr.1, hr.2.le⟩
  have hmono := setIntegral_mono_set hi
    (Filter.Eventually.of_forall (fun r => Real.rpow_nonneg
      (zero_le_one.trans (le_max_left _ _)) _))
    (Filter.Eventually.of_forall hsub)
  change (∫ r in IntervalMean.exceptionalBand, w r ∂μ) ≤ _ at hmono ⊢
  exact hmono.trans (Selberg.fixed_exceptional_surface_large_sieve hN I a hP hn0 hnP)

set_option maxHeartbeats 2600000 in
theorem spectral_growth_mass_eq {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hT : 1 / 4 ≤ T) {Y : ℝ} (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ r, exceptionalGrowthProfile (bandLaplacian hN T) Y hY r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T IntervalMean.exceptionalBand
          IntervalMean.measurableSet_exceptionalBand I a hn0)) =
      IntervalMean.surfaceMass hN Y I a hn0 := by
  have hw : Continuous (fun r : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - r))) :=
    (Real.continuous_const_rpow hY.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  exact (integral_band_scalarMeasure_projection hN T (bandLaplacian_isSelfAdjoint hN T)
    IntervalMean.exceptionalBand IntervalMean.measurableSet_exceptionalBand
    (exceptionalBand_subset_window hT)
    (bandCoefficientVector hN T I (fun n => star (a n)) hn0) _
    hw.stronglyMeasurable).trans (surfaceMass_at_band hN hT Y I a hn0)

set_option maxHeartbeats 2600000 in
theorem fixed_spectral_mass_bound {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalWeightProfile (bandLaplacian hN T) N P r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T IntervalMean.exceptionalBand
          IntervalMean.measurableSet_exceptionalBand I a hn0)) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hm := spectral_growth_mass_eq hN T hT
    (zero_lt_one.trans_le (le_max_left 1 ((N : ℝ) / P))) I a hn0
  change (∫ r, exceptionalWeightProfile (bandLaplacian hN T) N P r
    ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (subbandCoefficientVector hN T IntervalMean.exceptionalBand
        IntervalMean.measurableSet_exceptionalBand I a hn0)) =
    IntervalMean.surfaceMass hN (max 1 ((N : ℝ) / P)) I a hn0 at hm
  rw [hm]
  exact fixed_surface_mass_bound hN I a hP hn0 hnP

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.ExceptionalPairing
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 1200000 in
def exceptionalColumn {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN T IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand I a hn0

set_option maxHeartbeats 1200000 in
theorem exceptionalColumn_band {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hT : 1 / 4 ≤ T) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (exceptionalColumn hN T I a hn0) = exceptionalColumn hN T I a hn0 :=
  surfaceSubband_fixed_band hN T IntervalMean.exceptionalBand
    IntervalMean.measurableSet_exceptionalBand (exceptionalBand_subset_window hT) _

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Product
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset DIAverage DIBilinear SpectralProbe

set_option maxHeartbeats 2600000 in
def positiveLevelWindowEmbedding (L : ℝ) : IntervalMean.levelWindow L ↪ ℕ+ where
  toFun n := ⟨n.val, IntervalMean.levelWindow_pos n.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (congrArg (fun n : ℕ+ => (n : ℕ)) h)

set_option maxHeartbeats 2600000 in
def positiveLevelWindow (L : ℝ) : Finset ℕ+ :=
  (IntervalMean.levelWindow L).attach.map (positiveLevelWindowEmbedding L)

set_option maxHeartbeats 2600000 in
theorem mem_positiveLevelWindow (L : ℝ) (l : ℕ+) :
    l ∈ positiveLevelWindow L ↔ (l : ℕ) ∈ IntervalMean.levelWindow L := by
  classical
  constructor
  · intro hl
    obtain ⟨v, hv, he⟩ := mem_map.mp hl
    have hh := congrArg (fun n : ℕ+ => (n : ℕ)) he
    change v.val = (l : ℕ) at hh
    exact hh ▸ v.property
  · intro hl
    apply mem_map.mpr
    exact ⟨⟨(l : ℕ), hl⟩, by simp, Subtype.ext rfl⟩

set_option maxHeartbeats 2600000 in
theorem mem_positiveLevelWindow_real (L : ℝ) (l : ℕ+) :
    l ∈ positiveLevelWindow L ↔ L ≤ (l : ℝ) ∧ (l : ℝ) < 2 * L := by
  rw [mem_positiveLevelWindow, IntervalMean.levelWindow, mem_filter, mem_Icc,
    Nat.le_floor_iff' l.pos.ne']
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨l.pos, h.2.le⟩, h⟩

set_option maxHeartbeats 2600000 in
theorem sum_positiveLevelWindow (L : ℝ) (f : ℕ+ → ℝ) :
    (∑ l ∈ positiveLevelWindow L, f l) =
      ∑ n : IntervalMean.levelWindow L,
        f ⟨n.val, IntervalMean.levelWindow_pos n.property⟩ := by
  classical
  rw [positiveLevelWindow, sum_map, Finset.univ_eq_attach]
  rfl

set_option maxHeartbeats 2600000 in
theorem positiveLevelWindow_double_disjoint {L : ℝ} :
    Disjoint (positiveLevelWindow L) (positiveLevelWindow (2 * L)) := by
  apply disjoint_left.mpr
  intro l hl hr
  have h₁ := (mem_positiveLevelWindow_real _ _).mp hl
  have h₂ := (mem_positiveLevelWindow_real _ _).mp hr
  linarith

set_option maxHeartbeats 2600000 in
theorem three_level_windows_sum (L : ℝ) (f : ℕ+ → ℝ) :
    (∑ l ∈ (positiveLevelWindow L ∪ positiveLevelWindow (2 * L)) ∪
      positiveLevelWindow (4 * L), f l) =
      (∑ l ∈ positiveLevelWindow L, f l) +
        (∑ l ∈ positiveLevelWindow (2 * L), f l) +
          ∑ l ∈ positiveLevelWindow (4 * L), f l := by
  have hdisj : Disjoint
      (positiveLevelWindow L ∪ positiveLevelWindow (2 * L))
      (positiveLevelWindow (4 * L)) := by
    apply disjoint_left.mpr
    intro l hl hr
    have hhi := (mem_positiveLevelWindow_real _ _).mp hr
    rcases mem_union.mp hl with hl | hl
    · have hlo := (mem_positiveLevelWindow_real _ _).mp hl
      have hL : 0 < L := by linarith [hlo.1, hlo.2]
      linarith
    · have hlo := (mem_positiveLevelWindow_real _ _).mp hl
      linarith
  rw [sum_union hdisj, sum_union positiveLevelWindow_double_disjoint]

set_option maxHeartbeats 2600000 in
theorem closedPair_three_windows_le {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (f : ℕ+ → ℝ) {F : ℝ} (hF : 0 ≤ F) (hf : ∀ l, 0 ≤ f l)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : dyadicPairWindow U V, f (closedPairLevel q)) ≤
      F * ((∑ l ∈ positiveLevelWindow (U * V), f l) +
        (∑ l ∈ positiveLevelWindow (2 * (U * V)), f l) +
          ∑ l ∈ positiveLevelWindow (4 * (U * V)), f l) := by
  classical
  let L := U * V
  let J := (positiveLevelWindow L ∪ positiveLevelWindow (2 * L)) ∪
    positiveLevelWindow (4 * L)
  have hL : 0 < L := mul_pos hU hV
  have hmap (q : dyadicPairWindow U V) : closedPairLevel q ∈ J := by
    have hb := closedPairLevel_bounds hU.le hV.le q
    by_cases hmid : (closedPairLevel q : ℝ) < 2 * L
    · exact mem_union_left _ (mem_union_left _
        ((mem_positiveLevelWindow_real _ _).mpr ⟨hb.1, hmid⟩))
    by_cases htop : (closedPairLevel q : ℝ) < 4 * L
    · exact mem_union_left _ (mem_union_right _
        ((mem_positiveLevelWindow_real _ _).mpr ⟨le_of_not_gt hmid, by linarith⟩))
    · exact mem_union_right _ ((mem_positiveLevelWindow_real _ _).mpr
        ⟨le_of_not_gt htop, by linarith [hb.2]⟩)
  let K := J ∩ closedProductLevelWindow L
  have hh := closedPair_sum_levels_le K f
    (fun q => mem_inter.mpr ⟨hmap q, closedPairLevel_mem_window hU.le hV.le q⟩)
    (fun l _ => hf l) (fun l hl => by
      have hb := closedProductLevelWindow_bounds hL.le l (mem_inter.mp hl).2
      exact hdiv l hb.1 hb.2)
  apply hh.trans
  have hsum : (∑ l ∈ K, f l) ≤ ∑ l ∈ J, f l :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun l _ _ => hf l)
  apply (mul_le_mul_of_nonneg_left hsum hF).trans_eq
  rw [show J = (positiveLevelWindow L ∪ positiveLevelWindow (2 * L)) ∪
    positiveLevelWindow (4 * L) from rfl, three_level_windows_sum]

set_option maxHeartbeats 2600000 in
theorem product_surfaceMass_le {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {Y : ℝ} (hY : 0 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) {F : ℝ} (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      IntervalMean.surfaceMass (closedPairLevel q.val).pos Y I a hn0) ≤
      F * (IntervalMean.mean (U * V) Y I a hn0 +
        IntervalMean.mean (2 * (U * V)) Y I a hn0 +
          IntervalMean.mean (4 * (U * V)) Y I a hn0) := by
  classical
  let f : ℕ+ → ℝ := fun l => IntervalMean.surfaceMass l.pos Y I a hn0
  have hnonneg : ∀ l, 0 ≤ f l := fun l => IntervalMean.surfaceMass_nonneg l.pos hY I a hn0
  have hsub : (∑ q : coprimeDyadicPairs U V, f (closedPairLevel q.val)) ≤
      ∑ q : dyadicPairWindow U V, f (closedPairLevel q) := by
    rw [sum_coe_sort (coprimeDyadicPairs U V)
      (fun q : dyadicPairWindow U V => f (closedPairLevel q))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun q _ _ => hnonneg (closedPairLevel q))
  apply (hsub.trans (closedPair_three_windows_le hU hV f hF hnonneg hdiv)).trans_eq
  simp_rw [sum_positiveLevelWindow]
  rfl

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SpectralWeights
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe DIBilinear

open scoped ComplexConjugate

set_option maxHeartbeats 1200000 in
def growthRootWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) : C(spectrum ℝ M, ℝ) :=
  ⟨fun r => Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val),
    ((Real.continuous_const_rpow hZ.ne').comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))).mul
      (Real.continuous_sqrt.comp (decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val))⟩

set_option maxHeartbeats 1200000 in
lemma growthRootWeight_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) (r : spectrum ℝ M) :
    0 < growthRootWeight M Z hZ r := by
  apply mul_pos (Real.rpow_pos_of_pos hZ _)
  apply Real.sqrt_pos.mpr
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  positivity

set_option maxHeartbeats 1200000 in
lemma growthRootWeight_regular_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) (r : spectrum ℝ M) (hr : 1 / 4 ≤ r.val) :
    growthRootWeight M Z hZ r ^ 2 = decayingRegularSurfaceWeight r.val := by
  change (Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val)) ^ 2 = _
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul,
    Real.sq_sqrt (decayingRegularSurfaceWeight_nonneg _)]

set_option maxHeartbeats 1200000 in
lemma growthRootWeight_exceptional_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) (r : spectrum ℝ M) (hr : r.val ≤ 1 / 4) :
    growthRootWeight M Z hZ r ^ 2 = exceptionalGrowthProfile M Z hZ r := by
  have he : decayingRegularSurfaceWeight r.val = 1 := by
    simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
      Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith), mul_zero,
      Real.cosh_zero, one_div_one, add_zero, one_pow, div_one]
  change (Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val)) ^ 2 =
    Z ^ (2 * Real.sqrt (1 / 4 - r.val))
  rw [he, Real.sqrt_one, mul_one, ← Real.rpow_mul_natCast hZ.le]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem growthRootWeight_column_mass {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Z : ℝ) (hZ : 0 < Z) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hsupport : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        r.val ∈ Icc (3 / 16) U) :
    (∫ r, growthRootWeight (bandLaplacian hN U) Z hZ r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (bandCoefficientVector hN U I a hn0)) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := bandCoefficientVector hN U I a hn0
  let W := growthRootWeight M Z hZ
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => W r ^ 2, by fun_prop⟩
  let R : Set (spectrum ℝ M) := Subtype.val ⁻¹' Icc (1 / 4) U
  let E : Set (spectrum ℝ M) := Subtype.val ⁻¹' IntervalMean.exceptionalBand
  have hR : MeasurableSet R := measurableSet_Icc.preimage measurable_subtype_coe
  have hE : MeasurableSet E := IntervalMean.measurableSet_exceptionalBand.preimage measurable_subtype_coe
  have hi : Integrable F (scalarMeasure M hM z) :=
    continuous_integrable_scalar_local M hM z F
  have hsum : (∫ r, F r ∂scalarMeasure M hM z) ≤
      (∫ r, R.indicator F r ∂scalarMeasure M hM z) +
        ∫ r, E.indicator F r ∂scalarMeasure M hM z := by
    refine le_trans ?_ (integral_add (hi.indicator hR) (hi.indicator hE)).le
    apply integral_mono_ae hi ((hi.indicator hR).add (hi.indicator hE))
    filter_upwards [hsupport] with r hr
    have hn : 0 ≤ F r := sq_nonneg _
    change F r ≤ R.indicator F r + E.indicator F r
    by_cases hreg : 1 / 4 ≤ r.val
    · have hmem : r ∈ R := ⟨hreg, hr.2⟩
      rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · have hmem : r ∈ E := ⟨hr.1, lt_of_not_ge hreg⟩
      rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hreg : (∫ r, R.indicator F r ∂scalarMeasure M hM z) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    refine (integral_indicator_column hN U I a hn0 (Icc (1 / 4) U) measurableSet_Icc F).le.trans ?_
    let f : C(spectrum ℝ M, ℂ) := ⟨fun r => (F r : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
    have hh := regular_profile_integral_bound hN U I (fun n => conj (a n)) hP hn0 hnP f
      (by norm_num : (0 : ℝ) ≤ 1) (fun r hr => by
        change ‖((W r ^ 2 : ℝ) : ℂ)‖ ≤ 1 * decayingRegularSurfaceWeight r.val
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), growthRootWeight_regular_sq M Z hZ r hr.1, one_mul])
    have he : ∀ r : spectrum ℝ M, ‖f r‖ = F r := fun r =>
      (Complex.norm_real (F r)).trans (Real.norm_of_nonneg (sq_nonneg (W r)))
    simp only [Complex.norm_conj, one_mul] at hh
    refine le_trans ?_ hh
    exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall (fun r => (he r).symm)))
  have hexc : (∫ r, E.indicator F r ∂scalarMeasure M hM z) =
      IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := by
    refine (integral_indicator_column hN U I a hn0 IntervalMean.exceptionalBand IntervalMean.measurableSet_exceptionalBand F).trans ?_
    have hmem := bandScalarMeasure_fixed_projection_ae hN U hM
      (exceptionalColumn hN U I (fun n => conj (a n)) hn0)
      (exceptionalColumn_band hN U hU I (fun n => conj (a n)) hn0)
      IntervalMean.exceptionalBand IntervalMean.measurableSet_exceptionalBand
      (surfaceSpectralProjection_idempotent hN _ _ _)
    have heq : (∫ r, F r ∂scalarMeasure M hM
        (exceptionalColumn hN U I (fun n => conj (a n)) hn0)) =
        ∫ r, exceptionalGrowthProfile M Z hZ r ∂scalarMeasure M hM
          (exceptionalColumn hN U I (fun n => conj (a n)) hn0) := by
      apply integral_congr_ae
      filter_upwards [hmem] with r hr
      exact growthRootWeight_exceptional_sq M Z hZ r hr.2.le
    refine heq.trans ?_
    have hw : Continuous (fun x : ℝ => Z ^ (2 * Real.sqrt (1 / 4 - x))) :=
      (Real.continuous_const_rpow hZ.ne').comp
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
    exact (integral_band_scalarMeasure_projection hN U hM IntervalMean.exceptionalBand
      IntervalMean.measurableSet_exceptionalBand (exceptionalBand_subset_window hU)
      (bandCoefficientVector hN U I (fun n => star (conj (a n))) hn0)
      (fun x => Z ^ (2 * Real.sqrt (1 / 4 - x))) hw.stronglyMeasurable).trans
      (surfaceMass_at_band hN hU Z I (fun n => conj (a n)) hn0)
  exact hsum.trans (add_le_add hreg hexc.le)

set_option maxHeartbeats 1200000 in
theorem fixedRootWeight_column_mass {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hsupport : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        r.val ∈ Icc (3 / 16) U) :
    (∫ r, fullRootWeight (bandLaplacian hN U) N P r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (bandCoefficientVector hN U I a hn0)) ≤
      (Real.exp 301000 + 100000000) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := bandCoefficientVector hN U I a hn0
  let W := fullRootWeight M N P
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => W r ^ 2, by fun_prop⟩
  let R : Set (spectrum ℝ M) := Subtype.val ⁻¹' Icc (1 / 4) U
  let E : Set (spectrum ℝ M) := Subtype.val ⁻¹' IntervalMean.exceptionalBand
  have hR : MeasurableSet R := measurableSet_Icc.preimage measurable_subtype_coe
  have hE : MeasurableSet E := IntervalMean.measurableSet_exceptionalBand.preimage measurable_subtype_coe
  have hi : Integrable F (scalarMeasure M hM z) :=
    continuous_integrable_scalar_local M hM z F
  have hsum : (∫ r, F r ∂scalarMeasure M hM z) ≤
      (∫ r, R.indicator F r ∂scalarMeasure M hM z) +
        ∫ r, E.indicator F r ∂scalarMeasure M hM z := by
    refine le_trans ?_ (integral_add (hi.indicator hR) (hi.indicator hE)).le
    apply integral_mono_ae hi ((hi.indicator hR).add (hi.indicator hE))
    filter_upwards [hsupport] with r hr
    have hn : 0 ≤ F r := sq_nonneg _
    change F r ≤ R.indicator F r + E.indicator F r
    by_cases hreg : 1 / 4 ≤ r.val
    · have hmem : r ∈ R := ⟨hreg, hr.2⟩
      rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · have hmem : r ∈ E := ⟨hr.1, lt_of_not_ge hreg⟩
      rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hreg : (∫ r, R.indicator F r ∂scalarMeasure M hM z) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    refine (integral_indicator_column hN U I a hn0 (Icc (1 / 4) U) measurableSet_Icc F).le.trans ?_
    let f : C(spectrum ℝ M, ℂ) := ⟨fun r => (F r : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
    have hh := regular_profile_integral_bound hN U I (fun n => conj (a n)) hP hn0 hnP f
      (by norm_num : (0 : ℝ) ≤ 1) (fun r hr => by
        change ‖((W r ^ 2 : ℝ) : ℂ)‖ ≤ 1 * decayingRegularSurfaceWeight r.val
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), fullRootWeight_regular_sq M N P r hr.1, one_mul])
    have he : ∀ r : spectrum ℝ M, ‖f r‖ = F r := fun r =>
      (Complex.norm_real (F r)).trans (Real.norm_of_nonneg (sq_nonneg (W r)))
    simp only [Complex.norm_conj, one_mul] at hh
    refine le_trans ?_ hh
    exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall (fun r => (he r).symm)))
  have hexc : (∫ r, E.indicator F r ∂scalarMeasure M hM z) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    refine (integral_indicator_column hN U I a hn0 IntervalMean.exceptionalBand IntervalMean.measurableSet_exceptionalBand F).le.trans ?_
    have hmem := bandScalarMeasure_fixed_projection_ae hN U hM
      (exceptionalColumn hN U I (fun n => conj (a n)) hn0)
      (exceptionalColumn_band hN U hU I (fun n => conj (a n)) hn0)
      IntervalMean.exceptionalBand IntervalMean.measurableSet_exceptionalBand
      (surfaceSpectralProjection_idempotent hN _ _ _)
    have heq : (∫ r, F r ∂scalarMeasure M hM
        (exceptionalColumn hN U I (fun n => conj (a n)) hn0)) =
        ∫ r, exceptionalWeightProfile M N P r ∂scalarMeasure M hM
          (exceptionalColumn hN U I (fun n => conj (a n)) hn0) := by
      apply integral_congr_ae
      filter_upwards [hmem] with r hr
      exact fullRootWeight_exceptional_sq M N P r hr.2.le
    refine heq.le.trans ?_
    simpa only [M, hM, exceptionalColumn, Complex.norm_conj] using!
      fixed_spectral_mass_bound hN U hU I (fun n => conj (a n)) hP hn0 hnP
  apply hsum.trans
  convert add_le_add hreg hexc using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SpectralBound
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe DIBilinear

open scoped ComplexConjugate

set_option maxHeartbeats 1200000 in
theorem multiplier_weight_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →L[ℂ] H) (N : ℕ)
    {P Q Y L V Cgeo C : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    (hL : 0 < L) (hlevel : L ≤ (N : ℝ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L) (hC : 0 ≤ C)
    (f : C(spectrum ℝ M, ℂ)) (r : spectrum ℝ M) (hr : (3 / 16 : ℝ) ≤ r.val)
    (hreg : 1 / 4 ≤ r.val → ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖f r‖ ≤ (C * classicalGain L V Cgeo) *
      growthRootWeight M (L ^ 2 / P) (div_pos (sq_pos_of_pos hL) hP) r *
        fullRootWeight M N Q r := by
  let hZ := div_pos (sq_pos_of_pos hL) hP
  by_cases hregular : 1 / 4 ≤ r.val
  · have hs : growthRootWeight M (L ^ 2 / P) hZ r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change (L ^ 2 / P) ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    have ht := fullRootWeight_regular M N Q r hregular
    change ‖f r‖ ≤ (C * classicalGain L V Cgeo) * growthRootWeight M (L ^ 2 / P) hZ r * fullRootWeight M N Q r
    rw [hs, ht, mul_assoc]
    rw [Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact (hreg hregular).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (show 1 ≤ classicalGain L V Cgeo from le_max_left _ _))
      (decayingRegularSurfaceWeight_nonneg _))
  · have hrE : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hregular⟩
    have hpar := IntervalMean.exceptionalBand_parameter hrE
    have hh := (hexc hrE).trans (mul_le_mul_of_nonneg_left
      (exceptional_growth_balance hL hP hQ hY hlevel hpar.1 hpar.2 hscale) hC)
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [hrE.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    change ‖f r‖ ≤ (C * classicalGain L V Cgeo) * growthRootWeight M (L ^ 2 / P) hZ r * fullRootWeight M N Q r
    simp only [growthRootWeight, fullRootWeight, ContinuousMap.mul_apply,
      ContinuousMap.coe_mk, exceptionalRootWeight, hd, Real.sqrt_one, mul_one]
    convert hh using 1
    ring

set_option maxHeartbeats 1200000 in
theorem classical_spectral_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {L V Cgeo : ℝ} (hL : 0 < L) (hlevel : L ≤ (N : ℝ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        r.val ∈ Icc (3 / 16) U)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0),
        r.val ∈ Icc (3 / 16) U)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1 / 4 ≤ r.val →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) f y)‖ ^ 2 ≤
      (C * classicalGain L V Cgeo) ^ 2 *
        (Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          IntervalMean.surfaceMass hN (L ^ 2 / P) I (fun n => conj (a n)) hn0) *
        ((Real.exp 301000 + 100000000) * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  change scalarMeasure M hM x =
    scalarMeasure M hM (bandCoefficientVector hN U I a hn0) at hmu
  change scalarMeasure M hM y =
    scalarMeasure M hM (bandCoefficientVector hN U J b hm0) at hnu
  let Z := L ^ 2 / P
  have hZ : 0 < Z := div_pos (sq_pos_of_pos hL) hP
  let s := growthRootWeight M Z hZ
  let t := fullRootWeight M N Q
  let G := classicalGain L V Cgeo
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc (3 / 16 : ℝ) U := by
    rw [hnu]
    exact hsupportJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    exact multiplier_weight_bound M N hP hQ hY hL hlevel hscale hC f r hr.1
      (hreg r) (hexc r)
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M Z hZ) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := by
    rw [hmu]
    exact growthRootWeight_column_mass hN U hU Z hZ I a hP hn0 hnP hsupportI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2 := by
    rw [hnu]
    exact fixedRootWeight_column_mass hN U hU J b hQ hm0 hmQ hsupportJ
  have hmass : 0 ≤ Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
      IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hZ.le I _ hn0)
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hmass
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Profile
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option maxHeartbeats 1200000 in
def completeSameSignProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  SpectralProbe.sameSignRegularProfile hN T g hY +
    sameSignExceptionalProfile hN T g hY -
      ContinuousMap.const _ (sameSignTransform g.physical 0)

set_option maxHeartbeats 1200000 in
theorem completeSameSignProfile_regular {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : 1 / 4 ≤ r.val) :
    completeSameSignProfile hN T g hY r =
      SpectralProbe.sameSignRegularProfile hN T g hY r := by
  have he : Real.sqrt (1 / 4 - r.val) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hp : sameSignExceptionalProfile hN T g hY r =
      sameSignTransform g.physical 0 := by
    change sameSignTransform g.physical
      (((min (1 / 4 : ℝ) (Real.sqrt (1 / 4 - r.val)) : ℝ) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * min (1 / 4) (Real.sqrt (1 / 4 - r.val))) : ℂ) = _
    rw [he]
    norm_num
  change SpectralProbe.sameSignRegularProfile hN T g hY r +
    sameSignExceptionalProfile hN T g hY r - sameSignTransform g.physical 0 = _
  rw [hp, add_sub_cancel_right]

set_option maxHeartbeats 1200000 in
theorem completeSameSignProfile_exceptional {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ≤ 1 / 4) :
    completeSameSignProfile hN T g hY r = sameSignExceptionalProfile hN T g hY r := by
  have he : Real.sqrt (r.val - 1 / 4) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hp : SpectralProbe.sameSignRegularProfile hN T g hY r =
      sameSignTransform g.physical 0 := by
    change sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) = _
    rw [he]
    simp
  change SpectralProbe.sameSignRegularProfile hN T g hY r +
    sameSignExceptionalProfile hN T g hY r - sameSignTransform g.physical 0 = _
  rw [hp]
  ring

set_option maxHeartbeats 1200000 in
theorem completeSameSignProfile_eq_bandProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ∈ Icc (3 / 16) T) :
    completeSameSignProfile hN T g hY r = sameSignPositiveMultiplier g r.val := by
  by_cases hreg : 1 / 4 ≤ r.val
  · rw [completeSameSignProfile_regular hN T g hY r hreg,
      sameSignPositiveMultiplier, ite_eq_left hreg]
    rfl
  · have he : r.val ∈ Selberg.exceptionalSpectralBand :=
      ⟨hr.1, (lt_of_not_ge hreg).le⟩
    rw [completeSameSignProfile_exceptional hN T g hY r he.2,
      sameSignExceptionalProfile_apply hN T g hY r he,
      sameSignPositiveMultiplier, ite_eq_right hreg]

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.MixedBand
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear

open scoped ComplexConjugate

set_option maxHeartbeats 1200000 in
def bandProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (same : Bool) :
    C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  if same then CorrectedBound.completeSameSignProfile hN T g hY
  else oppositeRegularProfile hN T g

set_option maxHeartbeats 1200000 in
def mixedBandPairing {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0) (same : Bool) : ℂ :=
  inner ℂ
    (CuspTransport.unitary w hu
      (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (bandProfile (Nat.mul_pos hu hv) T g hY same)
      (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))

set_option maxHeartbeats 1200000 in
theorem mixed_band_bound_of_support {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L)
    (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0),
          r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0),
          r.val ∈ Icc (3 / 16) T)
    (same : Bool) :
    ‖mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        classicalGain L V Cgeo) *
      Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) *
        (∑ n ∈ I, ‖a n‖ ^ 2) +
          IntervalMean.surfaceMass (Nat.mul_pos hu hv) (L ^ 2 / P) I a hn0) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) *
        ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := bandProfile hN T g hY same
  have hbase := diRegularBudget_nonneg g hY
  have hc : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
    mul_nonneg (by norm_num) hbase
  have hreg (r : spectrum ℝ (bandLaplacian hN T)) (hr : 1 / 4 ≤ r.val) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          decayingRegularSurfaceWeight r.val := by
    cases same
    · exact (oppositeRegularProfile_upper hN T g hY r hr).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
  have hexc (r : spectrum ℝ (bandLaplacian hN T))
      (hr : r.val ∈ IntervalMean.exceptionalBand) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
    have hr' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr.1, hr.2.le⟩
    cases same
    · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r hr'
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2.le]
      exact sameSignExceptionalProfile_upper hN T g hY r hr'
  have hh := classical_spectral_bilinear_bound hN T hT I J (fun n => conj (a n)) b
    hP hQ (zero_lt_one.trans_le hY) hL hlevel hscale hn0 hm0 hnP hmQ
    hsupportI hsupportJ
    (CuspTransport.unitary w hu
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (bandCoefficientVector hN T J b hm0)
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0)) rfl
    f hc hreg hexc
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  have hA : 0 ≤ Real.exp 301000 * (1 + P / (u * v : ℕ)) *
      (∑ n ∈ I, ‖a n‖ ^ 2) +
        IntervalMean.surfaceMass hN (L ^ 2 / P) I a hn0 := add_nonneg (by positivity)
      (IntervalMean.surfaceMass_nonneg hN (by positivity) I a hn0)
  have hK := mul_nonneg hc (classicalGain_nonneg L V Cgeo)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity)]
  simpa only [mixedBandPairing, f] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Family
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DIAverage

open scoped ComplexConjugate

set_option maxHeartbeats 1200000 in
def firstFamilyEnergy {U V : ℝ} (P Z : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (q : coprimeDyadicPairs U V) : ℝ :=
  Real.exp 301000 * (1 + P / (q.val.val.1 * q.val.val.2 : ℕ)) *
    (∑ n ∈ I, ‖a n‖ ^ 2) +
  IntervalMean.surfaceMass
    (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) Z I a hn0

set_option maxHeartbeats 1200000 in
def secondFamilyEnergy {U V : ℝ} (Q : ℝ) (J : Finset ℤ)
    (b : coprimeDyadicPairs U V → ℤ → ℂ) (q : coprimeDyadicPairs U V) : ℝ :=
  (Real.exp 301000 + 100000000) * (1 + Q / (q.val.val.1 * q.val.val.2 : ℕ)) *
    (∑ n ∈ J, ‖b q n‖ ^ 2)

set_option maxHeartbeats 1200000 in
def mixedFamily {U V Y : ℝ} (D : ℝ) (T : ℝ)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) (same : Bool) : ℂ :=
  ∑ q : coprimeDyadicPairs U V,
    ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY I J a (b q)
        hn0 hm0 same

set_option maxHeartbeats 1200000 in
theorem family_cauchy_of_support {U V P Q Cgeo D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hsupportI : ∀ q : coprimeDyadicPairs U V,
      ∀ᵐ r ∂scalarMeasure
        (bandLaplacian (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandLaplacian_isSelfAdjoint
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandCoefficientVector
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T
          I (fun n => conj (a n)) hn0), r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ q : coprimeDyadicPairs U V,
      ∀ᵐ r ∂scalarMeasure
        (bandLaplacian (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandLaplacian_isSelfAdjoint
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandCoefficientVector
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0),
          r.val ∈ Icc (3 / 16) T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        classicalGain (U * V) V Cgeo) *
      Real.sqrt (2 * D ^ 2 * U *
        ∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  let A := firstFamilyEnergy (U := U) (V := V) P ((U * V) ^ 2 / P) I a hn0
  let B := secondFamilyEnergy Q J b
  let weights := fun q : coprimeDyadicPairs U V => D * Real.sqrt (q.val.val.1 : ℝ)
  let K := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
    classicalGain (U * V) V Cgeo
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hA : ∀ q, 0 ≤ A q := by
    intro q
    exact add_nonneg (by positivity)
      (IntervalMean.surfaceMass_nonneg _ (by positivity) I a hn0)
  have hB : ∀ q, 0 ≤ B q := by
    intro q
    dsimp [B, secondFamilyEnergy]
    positivity
  have hK : 0 ≤ K := mul_nonneg (by positivity) (classicalGain_nonneg _ _ _)
  have hs : Y ^ 2 * P * Q = Cgeo ^ 2 * V * (U * V) := by
    rw [hscale, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le,
      Real.sq_sqrt (mul_pos hP hQ).le]
    field_simp
  have hpoint (q : coprimeDyadicPairs U V) :
      ‖CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
        I J a (b q) hn0 hm0 same‖ ≤ K * Real.sqrt (A q) * Real.sqrt (B q) := by
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hh := mixed_band_bound_of_support (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T hT I J a (b q)
      hP hQ (mul_pos hU hV) hlevel hs (g q) hY hn0 hm0 hnP hmQ
      (hsupportI q) (hsupportJ q) same
    apply hh.trans
    have hderiv := mul_le_mul_of_nonneg_left (hg q)
      (show 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y))) by positivity)
    have hderiv' : 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) *
        derivativeBudget (g q)) ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) := by
      convert hderiv using 1 <;> ring
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hderiv' (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := norm_weighted_sum_le weights A B
    (fun q => CorrectedBound.mixedBandPairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
      I J a (b q) hn0 hm0 same)
    hK (fun q => by dsimp [weights]; positivity) hA hB hpoint
  have hfirst : (∑ q : coprimeDyadicPairs U V, weights q ^ 2 * A q) ≤
      2 * D ^ 2 * U * ∑ q : coprimeDyadicPairs U V, A q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hu := (dyadicPairWindow_bounds hU.le hV.le q.val).1.2
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA q)
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    convert hp using 1 <;> ring
  have hsecond : (∑ q : coprimeDyadicPairs U V, B q) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hratio := div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) hlevel
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hh.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
    (mul_nonneg hK (Real.sqrt_nonneg _)))

end

end Erdos287.ClassicalDI.CorrectedBound
end
