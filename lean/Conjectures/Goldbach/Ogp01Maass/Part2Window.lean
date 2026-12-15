import Conjectures.Goldbach.Ogp01Maass.Part1Core

open Filter
namespace MaassReduction

private lemma window_logs {X : ℝ} (hx : 1 < X) (hl : 6 ≤ Real.log X) :
    1 + Real.log (2*X) ≤ Real.log X ^ 2 ∧
    1 + Real.log ⌊2*X⌋₊ ≤ Real.log X ^ 2 ∧
    (Nat.log 2 ⌊2*X⌋₊ : ℝ) ≤ Real.log X ^ 2 := by
  let M := ⌊2*X⌋₊
  have hm : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have ht : (M:ℝ) ≤ 2*X := Nat.floor_le (by linarith)
  have hp : 0 < X := by linarith
  have h₂ : (2:ℝ)^Nat.log 2 M ≤ (M:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hl₂ := Real.log_le_log (by positivity) (h₂.trans ht)
  rw [Real.log_pow,Real.log_mul (by norm_num) hp.ne'] at hl₂
  have h₂l : 1 + Real.log (2*X) ≤ Real.log X ^ 2 := by
    rw [Real.log_mul (by norm_num) hp.ne']
    nlinarith only [hl,Real.log_two_lt_d9]
  refine ⟨h₂l, (add_le_add_right (Real.log_le_log (by linarith : (0:ℝ) < M) ht) _).trans h₂l, ?_⟩
  change (Nat.log 2 M:ℝ) ≤ _
  have hn := Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)
  nlinarith only [hl₂,hl, Real.log_two_lt_d9,mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hn]

private lemma window_polynomial {C ε : ℝ} (B : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ Real.log X ^ B →
      (threshold q ⌊2*X⌋₊ C X (Real.log X ^ (-1+ε)) : ℝ) ≤ Real.log X ^ D ∧
      harmonic ⌊2*X⌋₊ C * q * C^2 ≤ Real.log X ^ D := by
  let k := (2 ^ (⌈C-1⌉₊ * 4) : ℕ)
  let j := (2 ^ (⌈C-1⌉₊ * 2) : ℕ)
  let n := 2*k + 2*j + ⌈B⌉₊ + 6
  refine ⟨n+1, ?_⟩
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 6,
    Real.tendsto_log_atTop.eventually_ge_atTop C] with X hx hl hcl q hq
  let M := ⌊2*X⌋₊
  let L := Real.log X
  have hL : 1 ≤ L := by unfold L; linarith
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hm : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hlog := Real.log_nonneg hm'
  have hlog' := Real.log_nonneg (show 1 ≤ 2*X by linarith)
  obtain ⟨h₂,hm₂,hn₂⟩ := window_logs hx hl
  have hr : 1 / L ≤ L ^ (-1+ε) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hq' : (q:ℝ) ≤ L ^ ⌈B⌉₊ := by
    rw [← Real.rpow_natCast]
    exact hq.trans (Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _))
  have hc : 0 ≤ C := by linarith
  have ht : (1 + Real.log M) ^ j * q * C^2 ≤ L^(2*j+⌈B⌉₊+2) := by
    rw [pow_add, pow_add, pow_mul]
    gcongr
  have hp := one_le_pow₀ hL (n := n)
  have hw : 2 * MaassMode.loss C X * L ^ 4 ≤ 2 * L^n := by
    unfold MaassMode.loss
    calc
      _ ≤ 2 * (L ^ 2)^k * L ^ 4 := by gcongr
      _ = 2 * L^(2*k+4) := by rw [pow_add,pow_mul,mul_assoc]
      _ ≤ _ := by gcongr; omega
  have hu : 2 * ((1 + Real.log M) ^ j * q * C^2) * Nat.log 2 M * L ^ 2 ≤ 2 * L^n := by
    calc
      _ ≤ 2 * L^(2*j+⌈B⌉₊+2) * L^2 * L^2 := by gcongr
      _ = 2 * L^(2*j+⌈B⌉₊+2+2+2) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := by gcongr; omega
  constructor
  · refine (threshold_upper (q := q) hm hC hx.le hr hx).trans ?_
    change 2 + (2 * MaassMode.loss C X * L ^ 4 +
      2 * ((1 + Real.log M) ^ j * q * C^2) * Nat.log 2 M * L ^ 2) ≤ L ^ (n+1)
    rw [pow_succ L n]
    nlinarith only [hw,hu,hp, show 6 ≤ L from by unfold L; linarith]
  · refine le_trans (b := (1 + Real.log M) ^ j * q * C^2) ?_ (ht.trans ?_)
    · have := harmonic_upper hm hC
      gcongr
    · exact pow_le_pow_right₀ hL (by omega)

private lemma window_growth (D : ℕ) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ D ≤ floorW X ∧
      Real.log X ^ (D+2) ≤ ceilingZ X := by
  have hy := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,
      hy.eventually_ge_atTop ((D:ℝ)+2),
      hy.eventually ((Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop 1)]
      with X hx hd hg
  let L := Real.log X
  let y := Real.log L
  change (D:ℝ)+2 ≤ y at hd
  change 1 ≤ Real.exp y / y^4 at hg
  have hL : 0 < L := by unfold L; linarith
  have hy' : 0 < y := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have h4 : y^4 ≤ L := by
    rw [le_div_iff₀ (by positivity), one_mul, Real.exp_log hL] at hg
    exact hg
  constructor
  · change L ^ D ≤ Real.exp (y^2)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL, Real.exp_le_exp]
    change y * D ≤ y^2
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hy'.le
  · change L ^ (D+2) ≤ Real.exp (L / y^2)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL, Real.exp_le_exp,
      le_div_iff₀ (by positivity)]
    push_cast
    change y * (D+2) * y^2 ≤ L
    calc
      _ ≤ y * y * y^2 := by gcongr
      _ = y^4 := by ring
      _ ≤ L := h4

theorem window_budget {B C ε : ℝ} (_hB : 0 ≤ B) (hC : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ q : ℕ, (q:ℝ) ≤ Real.log X ^ B →
      (threshold q ⌊2*X⌋₊ C X (Real.log X ^ (-1+ε)) : ℝ) ≤ floorW X ∧
      2 * (harmonic ⌊2*X⌋₊ C * q * C^2) ≤ (ceilingZ X)^2 * (Real.log X ^ (-1+ε))^2 := by
  obtain ⟨D,hD⟩ := window_polynomial B hC he
  filter_upwards [hD, window_growth D, Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with X h hG hx q hq
  obtain ⟨ht,hh⟩ := h q hq
  obtain ⟨hw,hz⟩ := hG
  refine ⟨ht.trans hw, ?_⟩
  let L := Real.log X
  have hL : 1 ≤ L := by unfold L; linarith
  have hpos := zero_lt_one.trans_le hL
  have hr : 1 / L ≤ L ^ (-1+ε) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hstep : 2 * L^D ≤ ceilingZ X * L ^ (-1+ε) := by
    calc
      _ ≤ L * L^D := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = L^(D+2) * (1/L) := by rw [pow_add]; field_simp
      _ ≤ _ := by exact mul_le_mul hz hr (by positivity) (Real.exp_pos _).le
  have hge : 1 ≤ 2 * L^D := by linarith only [one_le_pow₀ hL (n := D)]
  rw [← mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans (hstep.trans ?_)
  exact le_self_pow₀ (hge.trans hstep) (by decide)

end MaassReduction
