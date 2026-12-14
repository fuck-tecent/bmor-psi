import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputKernel
import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputBJS
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedMain

namespace KcNestedSieve

open Finset Filter CaiBuchstabSwitching
open scoped Topology BigOperators Classical

noncomputable section

lemma pan_V_fixed_exact {B z : ℕ} (hB : B ≠ 0) (hz : B < z) :
    pan_V B z = pan_V_full z * rho B := by
  let P := (Ico 3 z).filter Nat.Prime
  let Q := B.primeFactors.filter (2 < ·)
  let f (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
  have hP : P = pan_oddPrimes B z ∪ Q := by
    ext p
    simp only [P, Q, pan_oddPrimes, mem_union, mem_Ico, mem_Icc, mem_filter, Nat.mem_primeFactors]
    constructor
    · intro h
      by_cases hd : p ∣ B
      · exact Or.inr ⟨⟨h.2, hd, hB⟩, by omega⟩
      · exact Or.inl ⟨⟨h.1.1, by omega⟩, h.2, hd⟩
    · intro h
      rcases h with h | h
      · exact ⟨⟨h.1.1, by omega⟩, h.2.1⟩
      · have hp := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) h.1.2.1
        exact ⟨⟨by omega, hp.trans_lt hz⟩, h.1.1⟩
  have hdisj : Disjoint (pan_oddPrimes B z) Q := disjoint_left.mpr fun p hp hq =>
    (pan_mem_oddPrimes hp).2.2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
  have hsplit : pan_V_full z = pan_V B z * ∏ p ∈ Q, f p := by
    change ∏ p ∈ P, f p = _
    rw [hP, prod_union hdisj]
    rfl
  have hprod : (∏ p ∈ Q, f p) * rho B = 1 := by
    unfold rho
    change (∏ p ∈ Q, f p) * (∏ p ∈ Q, ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1
    rw [← prod_mul_distrib]
    have h (p : ℕ) (hp : p ∈ Q) : f p * (((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
      have hp₃ : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
      unfold f
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
      <;> ring
    exact (prod_congr rfl h).trans (prod_const_one)
  rw [hsplit, mul_assoc, hprod, mul_one]

lemma valid_nat_parity {b : ℤ} {d : ℕ} (hv : valid b d) : 2 ∣ b.natAbs * d := by
  have hd : (2 : ℤ) ∣ b * (d : ℤ) := even_iff_two_dvd.mp hv.2.2
  have h : (2 : ℕ) ∣ (b * (d : ℤ)).natAbs := by exact_mod_cast (Int.dvd_natAbs.mpr hd)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h

lemma inputMain_one {b : ℤ} {d X : ℕ} {z : ℝ} (hv : valid b d) (hdz : (d : ℝ) < z) :
    inputMain b d X 1 z = (X : ℝ) * pan_V b.natAbs ⌈z⌉₊ * rho d := by
  have h := inputEuler_normalize hv.1 hv.2.1 (valid_nat_parity hv) hdz
  have hd₀ : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv.1).ne'
  unfold inputMain
  rw [Nat.mul_one]
  calc
    _ = (X : ℝ) * (d : ℝ) * (eulerProd (inputDensity b.natAbs d) (inputPrimes z) /
        (d.totient : ℝ)) := by ring
    _ = _ := by rw [h]; field_simp

lemma inputMain_prime {b : ℤ} {d X p : ℕ} {z : ℝ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    inputMain b d X p z = inputMain b d X 1 z / ((p : ℝ) - 1) := by
  have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  unfold inputMain
  rw [Nat.mul_one, Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [div_mul_eq_mul_div, div_div]

lemma zLower_nat_tendsto : Tendsto (fun X : ℕ => zLower (X : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop lowPower_pos).comp tendsto_natCast_atTop_atTop
  simpa only [zLower_eq (Nat.cast_nonneg _), lowPower, Function.comp_def] using h

lemma log_ceil_zLower_ratio :
    Tendsto (fun X : ℕ => Real.log (⌈zLower (X : ℝ)⌉₊ : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 lowPower) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun X : ℕ => lowPower + Real.log 2 / Real.log (X : ℝ)) atTop (𝓝 lowPower) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog :
        Tendsto (fun X : ℕ => Real.log 2 / Real.log (X : ℝ)) atTop (𝓝 0))
  have hlogz (X : ℕ) (hX : 0 < (X : ℝ)) :
      Real.log (zLower (X : ℝ)) = lowPower * Real.log (X : ℝ) := by
    rw [zLower_eq hX.le, Real.log_rpow hX]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hXpos : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hL := Real.log_pos hXpos
    have hz : 0 < zLower (X : ℝ) := by unfold zLower sieveLevel; positivity
    have h := Real.log_le_log hz (Nat.le_ceil (zLower (X : ℝ)))
    rw [hlogz X (zero_lt_one.trans hXpos)] at h
    exact (le_div_iff₀ hL).mpr h
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      zLower_nat_tendsto.eventually_ge_atTop 1] with X hX hz
    have hXP : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hL := Real.log_pos hXP
    have hceil := (Nat.ceil_lt_add_one (zero_le_one.trans hz)).le
    have hcc : (⌈zLower (X : ℝ)⌉₊ : ℝ) ≤ 2 * zLower (X : ℝ) := by linarith
    have hz' : 0 < zLower (X : ℝ) := zero_lt_one.trans_le hz
    have h := Real.log_le_log (hz'.trans_le (Nat.le_ceil _)) hcc
    rw [Real.log_mul (by norm_num) hz'.ne', hlogz X (zero_lt_one.trans hXP)] at h
    rw [← mul_div_cancel_right₀ lowPower hL.ne', ← add_div]
    exact (div_le_div_iff_of_pos_right hL).mpr (by linarith only [h])

theorem pan_V_zLower_limit (b : ℤ) (hb : b ≠ 0) :
    Tendsto (fun X : ℕ => pan_V b.natAbs ⌈zLower (X : ℝ)⌉₊ * Real.log (X : ℝ))
      atTop (𝓝 (singular b * Real.exp (-Real.eulerMascheroniConstant) / lowPower)) := by
  have hB : b.natAbs ≠ 0 := by simpa using hb
  have hceil : Tendsto (fun X : ℕ => ⌈zLower (X : ℝ)⌉₊) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [zLower_nat_tendsto.eventually_ge_atTop (n : ℝ)] with X hx
    exact_mod_cast hx.trans (Nat.le_ceil _)
  have hFull := (pan_V_full_mul_log_tendsto.comp hceil).div log_ceil_zLower_ratio lowPower_pos.ne'
  have hR : (2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / lowPower * rho b.natAbs =
      singular b * Real.exp (-Real.eulerMascheroniConstant) / lowPower := by
    rw [singular, twinProduct_eq]
    ring
  have h := hFull.mul (tendsto_const_nhds (x := rho b.natAbs))
  rw [hR] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hceil.eventually_gt_atTop b.natAbs,
    hceil.eventually_ge_atTop (2 : ℕ)] with X hX hBX hZ
  have hZL : 0 < Real.log (⌈zLower (X : ℝ)⌉₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ⌈zLower (X : ℝ)⌉₊ by omega))
  have hXL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  simp only [Pi.div_apply, Function.comp_apply]
  rw [pan_V_fixed_exact hB hBX]
  field_simp [hZL.ne', hXL.ne']
  <;> ring

end
end KcNestedSieve
