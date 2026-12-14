import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Scales

open Filter
open scoped Classical

noncomputable section

namespace YuAlmostEqual

theorem eventually_cutoffs {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ primeCutoff k N ∧
      (1 / 4 : ℝ)^k * (N : ℝ)^windowExponent ≤ (halfWindow k N : ℝ) ∧
      (halfWindow k N : ℝ) ≤ (N : ℝ)^windowExponent ∧ primeCutoff k N ≤ N := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have ha : 0 < windowExponent := by norm_num [windowExponent]
  have he : 0 < windowExponent / (k : ℝ) := div_pos ha (by linarith)
  filter_upwards [eventually_nat_rpow_ge he 32, eventually_ge_atTop (1 : ℕ)] with N h32 hN
  let X : ℝ := (N : ℝ)^(windowExponent / (k : ℝ))
  let P := primeCutoff k N
  have hX32 : 32 ≤ X := h32
  have hX0 : 0 ≤ X := by linarith
  have hfloor := floor_comparison (x := X / 4) (by linarith)
  change X / 4 / 2 ≤ (P : ℝ) ∧ (P : ℝ) ≤ X / 4 at hfloor
  have hP4 : (4 : ℝ) ≤ P := by linarith [hfloor.1]
  have hXk : X ^ k = (N : ℝ)^windowExponent := by
    unfold X
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), div_mul_cancel₀ _ hk0]
  have hU : (halfWindow k N : ℝ) = (2 * (P : ℝ)) ^ k := by
    unfold halfWindow P
    push_cast <;> rfl
  have hlo : (1 / 4 : ℝ) * X ≤ 2 * (P : ℝ) := by linarith [hfloor.1]
  have hhi : 2 * (P : ℝ) ≤ X := by linarith [hfloor.2]
  have hpowLo := pow_le_pow_left₀ (mul_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ)) hX0) hlo k
  have hpowHi := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (P : ℝ)) hhi k
  rw [mul_pow, hXk, ← hU] at hpowLo
  rw [hXk, ← hU] at hpowHi
  refine ⟨by exact_mod_cast hP4, hpowLo, hpowHi, ?_⟩
  have hXe : windowExponent / (k : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < (k : ℝ))).mpr
    norm_num [windowExponent] <;> linarith
  have hXle : X ≤ (N : ℝ) := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N) hXe
    rwa [Real.rpow_one] at ht
  have hPle : (P : ℝ) ≤ N := by linarith [hfloor.2, hXle]
  exact_mod_cast hPle

private theorem eventually_large_halfWindow {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ)^(11/100 : ℝ) ≤ (halfWindow k N : ℝ) := by
  filter_upwards [eventually_cutoffs hk,
    eventually_const_le_pow_gap (a := 11/100) (b := windowExponent)
      (by norm_num [windowExponent]) (4 / (1 / 4 : ℝ)^k)] with N hb hg
  have hc : 0 < (1 / 4 : ℝ)^k := by positivity
  have hm := mul_le_mul_of_nonneg_left hg hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hm
  exact hm.trans hb.2.1

private theorem parameter_power_bounds {N : ℕ} (hN : 1 ≤ N) :
    (arcScale N)^3 ≤ (N : ℝ)^(11/100 : ℝ) ∧
    (arcScale N)^2 * (N : ℝ)^(1/10 : ℝ) ≤ (N : ℝ)^(11/100 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · unfold arcScale
    rw [← Real.rpow_mul_natCast hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [arcExponent]
  · unfold arcScale
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [arcExponent]

theorem eventually_arc_parameters {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop,
      let U := halfWindow k N
      let T := arcScale N
      let Q := denominators N
      let D := dirichletLimit N
      let Δ := radius k N
      4 * U ≤ N ∧ 4 ≤ U ∧ 2 * D ≤ N ∧ 1 ≤ Q ∧ Q ≤ D ∧
      2 ≤ Δ * (U : ℝ) ∧ 0 < Δ ∧ Δ ≤ 1 / 2 ∧
      2 * Δ * (Q : ℝ)^2 < 1 ∧ Δ * (Q : ℝ) * ((D : ℝ) + 1) ≤ 1 ∧
      (Q : ℝ) ≤ T ∧ T / 2 ≤ (Q : ℝ) := by
  have ha : 0 < arcExponent := by norm_num [arcExponent]
  filter_upwards [eventually_cutoffs hk, eventually_large_halfWindow hk,
    eventually_ge_atTop (1 : ℕ), eventually_nat_rpow_ge ha 2,
    eventually_const_le_pow_gap (a := windowExponent) (b := 1)
      (by norm_num [windowExponent]) 4,
    eventually_const_le_pow_gap (a := 1/10) (b := 1) (by norm_num) 2]
      with N hcut hUlarge hN hT hUN hDN
  dsimp only
  let U := halfWindow k N
  let T := arcScale N
  let Q := denominators N
  let D := dirichletLimit N
  let Δ := radius k N
  change 4 * U ≤ N ∧ 4 ≤ U ∧ 2 * D ≤ N ∧ 1 ≤ Q ∧ Q ≤ D ∧
      2 ≤ Δ * (U : ℝ) ∧ 0 < Δ ∧ Δ ≤ 1 / 2 ∧
      2 * Δ * (Q : ℝ)^2 < 1 ∧ Δ * (Q : ℝ) * ((D : ℝ) + 1) ≤ 1 ∧
      (Q : ℝ) ≤ T ∧ T / 2 ≤ (Q : ℝ)
  have hT2 : 2 ≤ T := hT
  have hTpos : 0 < T := by linarith
  have hfloor := floor_comparison hT2
  change T/2 ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ T at hfloor
  have hQr : (1 : ℝ) ≤ Q := by linarith [hfloor.1]
  have hQ1 : 1 ≤ Q := by exact_mod_cast hQr
  let R : ℝ := (N : ℝ)^(1/10 : ℝ)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hTR : T ≤ R := by
    unfold T arcScale R
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    norm_num [arcExponent]
  have hDR : (D : ℝ) ≤ R := Nat.floor_le hR0
  have hQD : Q ≤ D := Nat.floor_mono hTR
  have hU4 : 4 ≤ U := by
    have hP : 4 ≤ primeCutoff k N := hcut.1
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2 * primeCutoff k N)
      (show 1 ≤ k by omega)
    simp only [pow_one] at hp
    unfold U halfWindow
    omega
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hΔdef : Δ = T / (U : ℝ) := rfl
  have hΔpos : 0 < Δ := by rw [hΔdef]; exact div_pos hTpos hUpos
  have hΔU : Δ * (U : ℝ) = T := by rw [hΔdef, div_mul_cancel₀ _ hUpos.ne']
  have hUle : 4 * U ≤ N := by
    rw [Real.rpow_one] at hUN
    exact_mod_cast (le_trans
      (mul_le_mul_of_nonneg_left hcut.2.2.1 (by norm_num : (0 : ℝ) ≤ 4)) hUN)
  have hDle : 2 * D ≤ N := by
    rw [Real.rpow_one] at hDN
    exact_mod_cast (le_trans
      (mul_le_mul_of_nonneg_left hDR (by norm_num : (0 : ℝ) ≤ 2)) hDN)
  obtain ⟨hT3, hT2R⟩ := parameter_power_bounds hN
  change T^3 ≤ _ at hT3
  change T^2 * R ≤ _ at hT2R
  have hQsq : (Q : ℝ)^2 ≤ T^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Q) hfloor.2 2
  have hsmall : 2 * Δ * (Q : ℝ)^2 ≤ 1 / 2 := by
    have hU3 : 4 * T^3 ≤ (U : ℝ) := by linarith only [hT3, hUlarge]
    calc
      _ ≤ 2 * Δ * T^2 := mul_le_mul_of_nonneg_left hQsq (by positivity)
      _ = 2 * T^3 / (U : ℝ) := by rw [hΔdef]; ring
      _ ≤ _ := (div_le_iff₀ hUpos).mpr (by linarith)
  have hΔhalf : Δ ≤ 1 / 2 := by
    have hQsq1 : (1 : ℝ) ≤ (Q : ℝ)^2 := one_le_pow₀ hQr
    have hm := mul_le_mul_of_nonneg_left hQsq1 (by positivity : 0 ≤ 2 * Δ)
    linarith only [hsmall, hm]
  have hproduct : Δ * (Q : ℝ) * ((D : ℝ) + 1) ≤ 1 := by
    have hR1 : 1 ≤ R := (by linarith : 1 ≤ T).trans hTR
    have hD : (D : ℝ) + 1 ≤ 2 * R := by linarith
    have hU2 : 2 * (T^2 * R) ≤ (U : ℝ) := by
      have hh : 0 ≤ (N : ℝ)^(11/100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith only [hT2R, hUlarge, hh]
    calc
      _ ≤ (Δ * T) * (2 * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfloor.2 hΔpos.le) hD (by positivity) (by positivity)
      _ = 2 * (T^2 * R) / (U : ℝ) := by rw [hΔdef]; ring
      _ ≤ _ := (div_le_one hUpos).mpr hU2
  exact ⟨hUle, hU4, hDle, hQ1, hQD, by rw [hΔU]; exact hT2, hΔpos, hΔhalf,
    hsmall.trans_lt (by norm_num), hproduct, hfloor.2, hfloor.1⟩

end YuAlmostEqual
