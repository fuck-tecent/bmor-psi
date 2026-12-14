import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.WaveFull
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.WaveDecay

/-! Truncation of the triangular weight on the two-prime modulus. -/

open Finset
noncomputable section
namespace Slope

theorem wave_h {D m : ℕ} (hD : 0 < D) (hm : 0 < m) (h : ℤ)
    (hsmall : 2 * |h| ≤ (m : ℤ)) : ‖wave D m h‖ * |(h : ℝ)| ≤ 1 := by
  by_cases hz : h = 0
  · simp [hz]
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast hz
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, sq_abs, one_pow, sq ‖wave D m h‖]
  have hb := mul_le_mul (wave_norm D m h hD hm) (wave_decay D m h hD hm hz hsmall)
    (norm_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (sq_nonneg (h : ℝ))).trans
  apply le_of_eq
  field_simp

private theorem tri_truncated (D m k H : ℕ) (hD : 0 < D) (hm : 0 < m) (hH : 0 < H)
    (hHm : 2*H < m) :
    ‖tri D (hit m k) - (D : ℂ) / m -
      ∑ h ∈ freq H, wave D m h * e ((h : ℝ)*k/m)‖ ≤ 2 * m / ((D : ℝ)*H) := by
  let S := Icc (-(H : ℤ)) (H : ℤ)
  let b := fun h : ℤ => wave D m h * e ((h : ℝ)*k/m)
  have hsub : S ⊆ fullFreq m := by
    intro h hh
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    rw [fullFreq, mem_Ico]
    omega
  have htail : ∀ h ∈ fullFreq m \ S, (H : ℤ) < |h| ∧ 2 * |h| ≤ (m : ℤ) := by
    intro h hh
    obtain ⟨hf, hn⟩ := mem_sdiff.mp hh
    rw [fullFreq, mem_Ico] at hf
    rw [show S = Icc (-(H : ℤ)) (H : ℤ) from rfl, mem_Icc] at hn
    rw [← Int.natCast_natAbs]
    omega
  have hz : (0 : ℤ) ∈ S := mem_Icc.mpr (by omega)
  have hb : b 0 = (D : ℂ) / m := by simp [b, wave_zero D m hD hm, e]
  have hsum : ∑ h ∈ S, b h = (∑ h ∈ freq H, b h) + (D : ℂ) / m := by
    rw [← hb]
    exact (sum_erase_add S b hz).symm
  rw [tri_fourier D m k hD hm]
  change ‖(∑ h ∈ fullFreq m, b h) - (D : ℂ) / m - ∑ h ∈ freq H, b h‖ ≤ _
  rw [sub_sub, add_comm ((D : ℂ) / m), ← hsum, ← sum_sdiff_eq_sub hsub]
  refine (norm_sum_le _ _).trans ?_
  have hnorm (h : ℤ) : ‖b h‖ = ‖wave D m h‖ := by simp [b, e, Complex.norm_exp]
  simp_rw [hnorm]
  exact wave_tail D m H _ hD hm hH htail

private theorem prod_bounds {X : ℝ} (hx : 0 < X) {s t : ℕ}
    (hs : X^10080 ≤ (s : ℝ)) (hs' : (s : ℝ) ≤ 2*X^10080)
    (ht : X^10080 ≤ (t : ℝ)) (ht' : (t : ℝ) ≤ 2*X^10080) :
    X^20160 ≤ ((s*t : ℕ) : ℝ) ∧ ((s*t : ℕ) : ℝ) ≤ 4*X^20160 := by
  rw [Nat.cast_mul, show 20160 = 10080 + 10080 from rfl, pow_add]
  refine ⟨mul_le_mul hs ht (by positivity) (by positivity), ?_⟩
  apply (mul_le_mul hs' ht' (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm, show (2 : ℝ)*2 = 4 by norm_num]

private theorem wave_unit_aux {X : ℝ} (hX : 1000000 ≤ X) {D : ℕ}
    (hd : X^20075 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ X^20080)
    {s t : ℕ} (hs : X^10080 ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ 2*X^10080)
    (ht : X^10080 ≤ (t:ℝ)) (ht' : (t:ℝ) ≤ 2*X^10080) (h : ℤ) :
    ‖wave D (s*t) h‖ ≤ 1/X^80 := by
  have hx : 0 < X := by linarith only [hX]
  have hp := (prod_bounds hx hs hs' ht ht').1
  have hm : 0 < ((s*t : ℕ) : ℝ) := (pow_pos hx _).trans_le hp
  apply (wave_norm D (s*t) h (Nat.cast_pos.mp ((pow_pos hx _).trans_le hd))
    (Nat.cast_pos.mp hm)).trans
  rw [div_le_div_iff₀ hm (pow_pos hx _), one_mul]
  apply (mul_le_mul_of_nonneg_right hD (pow_nonneg hx.le _)).trans
  rw [← pow_add]
  exact hp

private theorem cutoff_bounds {X : ℝ} (hX : 1000000 ≤ X) {m : ℕ}
    (hm : X^20160 ≤ (m : ℝ)) :
    0 < ⌊X^180⌋₊ ∧ 2 * ⌊X^180⌋₊ < m ∧ X^180 ≤ 2 * (⌊X^180⌋₊ : ℝ) := by
  have hx : 1 ≤ X := by linarith only [hX]
  have hH : 0 < ⌊X^180⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ hx)
  refine ⟨hH, ?_, ?_⟩
  · have h2 : 3 ≤ X^19980 := le_trans (by linarith only [hX] : (3 : ℝ) ≤ X) (le_self_pow₀ hx (by decide))
    have hb : 3 * (⌊X^180⌋₊ : ℝ) ≤ (m : ℝ) := by
      apply le_trans _ hm
      rw [show 20160 = 19980 + 180 from rfl, pow_add]
      exact mul_le_mul h2 (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    have hc : 3 * ⌊X^180⌋₊ ≤ m := by exact_mod_cast hb
    omega
  · have hc : (1 : ℝ) ≤ ⌊X^180⌋₊ := by exact_mod_cast hH
    linarith only [Nat.lt_floor_add_one (X^180), hc]

private theorem tail_price {X : ℝ} (hX : 1000000 ≤ X) {D m H : ℕ}
    (hd : X^20075 ≤ (D : ℝ)) (hm : (m : ℝ) ≤ 4*X^20160)
    (hH : 0 < H) (hH' : X^180 ≤ 2 * (H : ℝ)) :
    2 * m / ((D : ℝ)*H) ≤ 1/X^94 := by
  have hx : 0 < X := by linarith only [hX]
  have hd' : 0 < (D : ℝ) := (pow_pos hx _).trans_le hd
  rw [div_le_div_iff₀ (by positivity) (pow_pos hx _), one_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ 2 * (2 * (4 * X^20160) * X^94) := by gcongr
    _ = 16 * X^20254 := by
      rw [show 20254 = 20160 + 94 from rfl, pow_add]
      ring
    _ ≤ X * X^20254 := mul_le_mul_of_nonneg_right (by linarith only [hX] : (16 : ℝ) ≤ X) (by positivity)
    _ = X^20075 * X^180 := by rw [← pow_succ', ← pow_add]
    _ ≤ D * (2 * (H : ℝ)) := mul_le_mul hd hH' (by positivity) (by positivity)
    _ = 2 * (D * (H : ℝ)) := by ring

private theorem tri_approx_aux {X : ℝ} (hX : 1000000 ≤ X) {D : ℕ}
    (hDs : X^20075 ≤ (D:ℝ) ∧ (D:ℝ) ≤ X^20080)
    {s t : ℕ} (hs : X^10080 ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ 2*X^10080)
    (ht : X^10080 ≤ (t:ℝ)) (ht' : (t:ℝ) ≤ 2*X^10080) (k : ℕ) :
    ‖tri D (hit (s*t) k) - (D:ℂ) / ((s:ℂ)*t) -
      ∑ h ∈ freq ⌊X^180⌋₊, wave D (s*t) h * e ((h:ℝ)*k/((s:ℝ)*t))‖ ≤ 1 / X^94 := by
  have hx : 0 < X := by linarith only [hX]
  have hd := hDs.1
  obtain ⟨hm,hm'⟩ := prod_bounds hx hs hs' ht ht'
  obtain ⟨hH, hHm, hH'⟩ := cutoff_bounds hX hm
  have hD' : 0 < D := Nat.cast_pos.mp ((pow_pos hx _).trans_le hd)
  have hm0 : 0 < s*t := Nat.cast_pos.mp ((pow_pos hx _).trans_le hm)
  have ha := (tri_truncated D (s*t) k _ hD' hm0 hH hHm).trans (tail_price hX hd hm' hH hH')
  simpa only [Nat.cast_mul] using ha

private theorem from_strict {Y : ℝ} {s t : ℕ} {P : Prop}
    (h : Y ≤ (s:ℝ) → (s:ℝ) ≤ 2*Y → Y ≤ (t:ℝ) → (t:ℝ) ≤ 2*Y → P)
    (hs : Y < (s:ℝ)) (hs' : (s:ℝ) ≤ 2*Y) (ht : Y < (t:ℝ)) (ht' : (t:ℝ) ≤ 2*Y) : P :=
  h hs.le hs' ht.le ht'

theorem wave_unit {X : ℝ} (hX : 1000000 ≤ X) {D : ℕ}
    (hd : X^20075 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ X^20080)
    {s t : ℕ} : X^10080 < (s:ℝ) → (s:ℝ) ≤ 2*X^10080 →
    X^10080 < (t:ℝ) → (t:ℝ) ≤ 2*X^10080 → ∀ h : ℤ,
    ‖wave D (s*t) h‖ ≤ 1/X^80 :=
  from_strict (Y := X^10080) (s := s) (t := t) (wave_unit_aux hX hd hD)

theorem tri_approx {X : ℝ} (hX : 1000000 ≤ X) {D : ℕ}
    (hd : X^20075 ≤ (D:ℝ)) (hD : (D:ℝ) ≤ X^20080)
    {s t : ℕ} : X^10080 < (s:ℝ) → (s:ℝ) ≤ 2*X^10080 →
    X^10080 < (t:ℝ) → (t:ℝ) ≤ 2*X^10080 → ∀ k : ℕ,
    ‖tri D (hit (s*t) k) - (D:ℂ) / ((s:ℂ)*t) -
      ∑ h ∈ freq ⌊X^180⌋₊, wave D (s*t) h * e ((h:ℝ)*k/((s:ℝ)*t))‖ ≤ 1 / X^94 :=
  from_strict (Y := X^10080) (s := s) (t := t) (tri_approx_aux hX ⟨hd,hD⟩)

end Slope
end
