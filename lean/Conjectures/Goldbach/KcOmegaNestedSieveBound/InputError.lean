import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputSieve
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SieveScale

namespace KcNestedSieve

open Finset Filter ArithmeticFunction
open scoped Topology BigOperators Classical

noncomputable section

def inputExponent : ℝ := (1 + 1 / 50000) / 2

theorem input_error_uniform (b : ℤ) (hb : b ≠ 0) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d q : ℕ, valid b d → 0 < q →
        (d : ℝ) ≤ (X : ℝ) ^ (1 / 50000 : ℝ) →
        (q : ℝ) ≤ M * sieveLevel (X : ℝ) →
        inputDivError b d X q ≤ C * (X : ℝ) ^ inputExponent * Real.log (X : ℝ) ^ 2 := by
  obtain ⟨A, hA, hAP⟩ := input_progression_bound b
  let S := ∑ n ∈ range (b.natAbs + 1), vonMangoldt n
  have hS : 0 ≤ S := sum_nonneg fun _ _ => vonMangoldt_nonneg
  let C := 72 * A + 24 + S
  refine ⟨C, by unfold C; linarith, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 * b.natAbs + 8),
    const_rpow_lt_rpow (a := theta) (c := 1) (by norm_num [theta]) M,
    hlog.eventually_ge_atTop 1] with X hX hqcut hL₁
  intro d q hv hq hd hqM
  let B := shiftedInput b d X
  let L := Real.log (X : ℝ)
  have hXR : 2 * (b.natAbs : ℝ) + 8 ≤ (X : ℝ) := by exact_mod_cast hX
  have hXp : (1 : ℝ) ≤ X := by linarith
  have hX₀ : 0 < (X : ℝ) := by linarith
  have hd₁ : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hv.1
  have hqR : (q : ℝ) ≤ (X : ℝ) := by
    rw [Real.rpow_one] at hqcut
    exact hqM.trans hqcut.le
  have hdR : (d : ℝ) ≤ (X : ℝ) := hd.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXp
      (by norm_num : (1 / 50000 : ℝ) ≤ 1))
  have hbR : -(b.natAbs : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ (b.natAbs : ℝ) := by
    have hi : -(b.natAbs : ℤ) ≤ b ∧ b ≤ (b.natAbs : ℤ) := by
      rcases Int.natAbs_eq b with h | h <;> omega
    exact ⟨by simpa only [Int.cast_neg, Int.cast_natCast] using
      (Int.cast_le.mpr hi.1 : ((-(b.natAbs : ℤ) : ℤ) : ℝ) ≤ (b : ℝ)),
      by simpa only [Int.cast_natCast] using
        (Int.cast_le.mpr hi.2 : (b : ℝ) ≤ ((b.natAbs : ℤ) : ℝ))⟩
  have hXd : (X : ℝ) ≤ (d : ℝ) * (X : ℝ) := le_mul_of_one_le_left hX₀.le hd₁
  have hshift : 0 ≤ b + (d : ℤ) * (X : ℤ) := by
    exact_mod_cast (show 0 ≤ (b : ℝ) + (d : ℝ) * (X : ℝ) by linarith [hbR.1])
  have hB : (B : ℝ) = (b : ℝ) + (d : ℝ) * (X : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hshift)
  have hB₀ : 4 ≤ B := by exact_mod_cast (show (4 : ℝ) ≤ (B : ℝ) by rw [hB]; linarith [hbR.1])
  have hBR : (B : ℝ) ≤ 2 * ((d : ℝ) * (X : ℝ)) := by rw [hB]; linarith [hbR.2]
  have hBupper : (B : ℝ) ≤ 2 * (X : ℝ) ^ (1 + 1 / 50000 : ℝ) := by
    refine hBR.trans ?_
    rw [Real.rpow_add hX₀, Real.rpow_one, mul_comm (X : ℝ)]
    gcongr
  have hXX : 0 ≤ (X : ℝ) ^ inputExponent := Real.rpow_nonneg hX₀.le _
  have hXX₁ : 1 ≤ (X : ℝ) ^ inputExponent := Real.one_le_rpow hXp (by norm_num [inputExponent])
  have hsqrt : Real.sqrt (B : ℝ) ≤ 2 * (X : ℝ) ^ inputExponent := by
    have he : ((X : ℝ) ^ inputExponent) ^ 2 = (X : ℝ) ^ (1 + 1 / 50000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀.le]
      norm_num [inputExponent]
    have h := (Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hXX,
      show (B : ℝ) ≤ (2 * (X : ℝ) ^ inputExponent) ^ 2 by
        rw [mul_pow, he]
        exact hBupper.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hX₀.le _))⟩)
    exact h
  have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hdq : (1 : ℝ) ≤ ((d * q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos hv.1 hq)
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
  have harg : (B : ℝ) ≤ 2 * ((d * q : ℕ) : ℝ) * (B : ℝ) := by
    exact le_mul_of_one_le_left hBpos.le (by linarith)
  have hlogArg : Real.log (2 * ((d * q : ℕ) : ℝ) * (B : ℝ)) ≤ 6 * L := by
    have hProd : 2 * ((d * q : ℕ) : ℝ) * (B : ℝ) ≤ 4 * (X : ℝ) ^ 4 := by
      push_cast
      calc
        _ ≤ 2 * ((X : ℝ) * (X : ℝ)) * (2 * ((X : ℝ) * (X : ℝ))) := by
          gcongr
          exact hBR.trans (by gcongr)
        _ = _ := by ring
    have h := Real.log_le_log (hBpos.trans_le harg) hProd
    rw [Real.log_mul (by norm_num) (pow_pos hX₀ _).ne', Real.log_pow,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    change _ ≤ 6 * Real.log (X : ℝ)
    linarith only [h, Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
  have hlogArg₀ : 0 ≤ Real.log (2 * ((d * q : ℕ) : ℝ) * (B : ℝ)) :=
    hlogB.trans (Real.log_le_log hBpos harg)
  have hBbound := (Real.log_le_log hBpos harg).trans hlogArg
  have hscale : 1 ≤ (X : ℝ) ^ inputExponent * L ^ 2 :=
    one_le_mul_of_one_le_of_one_le hXX₁ (one_le_pow₀ hL₁)
  by_cases hc : b.natAbs.Coprime (d * q)
  · unfold inputDivError
    rw [if_pos hc]
    refine (hAP X d q hv.1 hq hc hB₀).trans ?_
    calc
      _ ≤ A * (2 * (X : ℝ) ^ inputExponent) * (6 * L) ^ 2 := by
        gcongr
      _ = (72 * A) * (X : ℝ) ^ inputExponent * L ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        unfold C
        linarith
  · obtain ⟨p, hp, hpb, hpdq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpd : ¬ p ∣ d := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, hpb⟩) hv.2.1
    have hpq := (hp.dvd_mul.mp hpdq).resolve_left hpd
    unfold inputDivError
    rw [if_neg hc, sub_zero, abs_of_nonneg (sum_nonneg fun _ _ => inputWeight_nonneg _ _ _)]
    refine (input_progression_nonunit_bound b hv.1 hq hp hpb hpq hb hB₀).trans ?_
    change S + 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ _
    have hS' := mul_le_mul_of_nonneg_left hscale hS
    rw [mul_one] at hS'
    have hL₂ : L ≤ L ^ 2 := le_self_pow₀ hL₁ (by norm_num)
    calc
      _ ≤ S + 2 * (2 * (X : ℝ) ^ inputExponent) * (6 * L) := by gcongr
      _ = S + 24 * (X : ℝ) ^ inputExponent * L := by ring
      _ ≤ S * ((X : ℝ) ^ inputExponent * L ^ 2) +
          24 * (X : ℝ) ^ inputExponent * L ^ 2 := by
        exact add_le_add hS' (mul_le_mul_of_nonneg_left hL₂ (by positivity))
      _ = (24 + S) * (X : ℝ) ^ inputExponent * L ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        unfold C
        linarith

end
end KcNestedSieve
