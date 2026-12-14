import Conjectures.Goldbach.KcOmegaNestedSieveBound.BandMertens
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.RoughAsymptotic
import Conjectures.Goldbach.KcOmegaMertensSums.Helpers

namespace KcNestedSieve

open Finset Filter CaiChenMertens
open Conjectures.Goldbach.Maier1985.RoughAsymptotic Conjectures.Goldbach.Maier1985.Buchstab
open scoped BigOperators Topology Classical

noncomputable section

def wideLow : ℝ := lowPower - 1 / 100000
def wideHigh : ℝ := highPower + 1 / 100000
def wideBand (X : ℕ) : Finset ℕ := primeBin X wideLow wideHigh

lemma wideLow_pos : 0 < wideLow := by norm_num [wideLow, lowPower, theta]

lemma wide_band_reciprocal :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ wideBand X, 1 / (p : ℝ)) ≤ 17 / 100 := by
  have hlog : Real.log (wideHigh / wideLow) < 17 / 100 := by
    apply (Real.log_lt_iff_lt_exp (show 0 < wideHigh / wideLow by
      norm_num [wideHigh, wideLow, lowPower, highPower, theta])).mpr
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (17 / 100 : ℝ) by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    norm_num [wideHigh, wideLow, lowPower, highPower, theta]
    linarith
  have hL : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (hL.const_mul_atTop wideLow_pos).const_div_atTop (2 * (mertensC + 1))
  have hp := (tendsto_rpow_atTop wideLow_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hlog)), hp.eventually_ge_atTop 2,
    eventually_ge_atTop (2 : ℕ)] with X he hp hX
  have h := primeBin_recip_sub_log_bound (b := wideHigh) hX wideLow_pos
    (by norm_num [wideHigh, wideLow, lowPower, highPower, theta]) hp
  unfold wideBand
  linarith only [(abs_le.mp h).2, he]

lemma wideBand_eventually_contains :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ wideLow < zLower (X : ℝ) / 2 ∧
      2 * zUpper (X : ℝ) < (X : ℝ) ^ wideHigh := by
  filter_upwards [const_rpow_lt_rpow (a := wideLow) (c := lowPower) (by norm_num [wideLow]) 2,
    const_rpow_lt_rpow (a := highPower) (c := wideHigh) (by norm_num [wideHigh]) 2] with X hl hu
  rw [zLower_eq (Nat.cast_nonneg X), zUpper_eq (Nat.cast_nonneg X)]
  exact ⟨(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa only [lowPower, mul_comm] using hl), hu⟩

def roughMass_of_three (X : ℕ) (A : Finset ℕ) : ℝ :=
  (roughCount (((101 / 100 : ℝ) * (X : ℝ)) / (∏ p ∈ A, (p : ℝ))) ((X : ℝ) ^ wideLow) : ℝ)

theorem switch_rough_mass :
    ∀ᶠ X : ℕ in atTop,
      (∑ A ∈ (wideBand X).powersetCard 3, roughMass_of_three X A) ≤
        (13 / (3993 * theta)) * (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨C, hC, hrough⟩ := roughCount_asymp_of_RH KcOMS.riemannZeta_ne_zero_of_half_lt_re 7 (by omega)
  have hzT := (tendsto_rpow_atTop wideLow_pos).comp tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hzT
  have hsmall := (hL.const_div_atTop C).add (hzT.const_div_atTop C)
  filter_upwards [hzT.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ),
    wide_band_reciprocal,
    const_rpow_lt_rpow (a := 1) (c := 8 * wideLow)
      (by norm_num [wideLow, lowPower, theta]) (101 / 100),
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) + 0 < 1 / 100 by norm_num))]
    with X hz hX hRec hZ8 hsmall
  let Z := (X : ℝ) ^ wideLow
  let L := Real.log (X : ℝ)
  have hX₁ : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hXp : 0 < (X : ℝ) := by linarith
  have hL₀ : 0 < L := Real.log_pos hX₁
  have hZ : 1 < Z := (show (1 : ℝ) < 2 by norm_num).trans_le hz
  have hZp : 0 < Z := zero_lt_one.trans hZ
  have hlogZ := Real.log_pos hZ
  have hlog : Real.log Z = wideLow * L := by
    unfold Z L
    rw [Real.log_rpow hXp, mul_comm]
  have hpoint (A : Finset ℕ) (hA : A ∈ (wideBand X).powersetCard 3) :
      roughMass_of_three X A ≤
        ((101 / 100 : ℝ) ^ 2 / wideLow * (X : ℝ) / L) * ∏ p ∈ A, 1 / (p : ℝ) := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
    let B := ∏ p ∈ A, (p : ℝ)
    let Y := ((101 / 100 : ℝ) * (X : ℝ)) / B
    have hP (p : ℕ) (hp : p ∈ A) := (mem_primeBin_iff.mp (hsub hp))
    have hB : 1 ≤ B := one_le_prod₀ fun p hp => by exact_mod_cast (hP p hp).1.one_le
    have hBp := zero_lt_one.trans_le hB
    have hQ : B ≤ ((X : ℝ) ^ wideHigh) ^ 3 := by
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => (hP p hp).2.2.le)
    have hYZ : Z ^ 2 ≤ Y := by
      apply (le_div_iff₀ hBp).mpr
      calc
        _ ≤ Z ^ 2 * ((X : ℝ) ^ wideHigh) ^ 3 := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
        _ = (X : ℝ) ^ (wideLow * 2 + wideHigh * 3) := by
          unfold Z
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hXp.le,
            ← Real.rpow_mul hXp.le, ← Real.rpow_add hXp]
          norm_num
        _ ≤ (X : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁.le
            (by norm_num [wideLow, wideHigh, lowPower, highPower, theta] :
              wideLow * 2 + wideHigh * 3 ≤ 1)
        _ ≤ _ := by nlinarith
    have hZY : Z ≤ Y := (le_self_pow₀ hZ.le (by norm_num)).trans hYZ
    have hY₈ : Y ≤ Z ^ (7 + 1 : ℕ) := by
      calc
        Y ≤ (101 / 100 : ℝ) * (X : ℝ) := div_le_self (by positivity) hB
        _ ≤ _ := by
          rw [Real.rpow_one] at hZ8
          unfold Z
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le, mul_comm wideLow]
          norm_num
          exact hZ8.le
    have hmain := (abs_le.mp (hrough Z Y hz hZY hY₈)).2
    have hω := (buchstab_mem_Icc ((one_le_div hlogZ).mpr (Real.log_le_log hZp hZY))).2
    have hYpos := hZp.trans_le hZY
    have hM := mul_le_mul_of_nonneg_right hω (div_nonneg hYpos.le hlogZ.le)
    have hErr : C * (Y / Real.log Z ^ 2 + Z / Real.log Z) ≤ (1 / 100) * (Y / Real.log Z) := by
      have hrel : Z ≤ Y / Z := (le_div_iff₀ hZp).mpr (by rw [sq] at hYZ; exact hYZ)
      calc
        _ ≤ C * (Y / Real.log Z ^ 2 + (Y / Z) / Real.log Z) := by gcongr
        _ = (C / Real.log Z + C / Z) * (Y / Real.log Z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (by positivity)
    change (roughCount Y Z : ℝ) ≤ _
    calc
      _ ≤ (101 / 100 : ℝ) * (Y / Real.log Z) := by linarith only [hmain, hErr, hM]
      _ = _ := by
        unfold Y B
        rw [hlog, prod_div_distrib, prod_const_one]
        ring
  calc
    _ ≤ ∑ A ∈ (wideBand X).powersetCard 3,
        ((101 / 100 : ℝ) ^ 2 / wideLow * (X : ℝ) / L) * ∏ p ∈ A, 1 / (p : ℝ) :=
      sum_le_sum hpoint
    _ = ((101 / 100 : ℝ) ^ 2 / wideLow * (X : ℝ) / L) * KcOMS.elemSym 3 (wideBand X) := by
      unfold KcOMS.elemSym
      rw [mul_sum]
    _ ≤ ((101 / 100 : ℝ) ^ 2 / wideLow * (X : ℝ) / L) *
        ((17 / 100 : ℝ) ^ 3 / (Nat.factorial 3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _
        (div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) wideLow_pos.le) hXp.le) hL₀.le)
      exact (KcOMS.elemSym_le_pow _ _).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hRec _) (by norm_num))
    _ ≤ _ := by
      have hcert : ((101 / 100 : ℝ) ^ 2 / wideLow) * ((17 / 100 : ℝ) ^ 3 / (Nat.factorial 3 : ℝ)) ≤
          13 / (3993 * theta) := by norm_num [wideLow, lowPower, theta, Nat.factorial]
      calc
        _ = (((101 / 100 : ℝ) ^ 2 / wideLow) * ((17 / 100 : ℝ) ^ 3 / (Nat.factorial 3 : ℝ))) *
          ((X : ℝ) / L) := by ring
        _ ≤ (13 / (3993 * theta)) * ((X : ℝ) / L) :=
          mul_le_mul_of_nonneg_right hcert (div_nonneg hXp.le hL₀.le)
        _ = _ := by ring

end
end KcNestedSieve
