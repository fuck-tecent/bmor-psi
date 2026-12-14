import Conjectures.Goldbach.Anon03Single.AsIFunds

open Finset Filter ChowlaPoolTypeI
noncomputable section
namespace ASingle.TI

-- The spare powers in the cutoff absorb the constants and the loss from rounding.
private lemma cutoff_lower {A L x : ℝ} (hA : 0 < A) (hL : 2000 * 2 ^ 257 ≤ L)
    (hx : 0 ≤ x) (hx' : x ≤ 2 * L) :
    1000 * x ^ 257 * (L ^ A) ^ 2 ≤ (⌊L ^ epsD A⌋₊ : ℝ) := by
  have hL2 : 2 ≤ L := by
    have hpow : (1 : ℝ) ≤ 2 ^ 257 := one_le_pow₀ (by norm_num)
    exact (show (2 : ℝ) ≤ 2000 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num) hpow).trans hL)
  have hL1 : 1 ≤ L := by linarith only [hL2]
  have hpos := zero_lt_one.trans_le hL1
  have hbig : 2 ≤ L ^ epsD A := by
    calc
      2 ≤ L := hL2
      _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by unfold epsD; linarith only [hA])
  have hbound : 2 * (1000 * x ^ 257 * (L ^ A) ^ 2) ≤ L ^ epsD A := by
    calc
      _ ≤ 2 * (1000 * (2 * L) ^ 257 * (L ^ A) ^ 2) := by gcongr
      _ = (2000 * 2 ^ 257) * L ^ 257 * (L ^ A) ^ 2 := by
        rw [mul_pow]
        generalize (2 : ℝ) ^ 257 = u
        ring
      _ ≤ L * L ^ 257 * (L ^ A) ^ 2 := by gcongr
      _ = L ^ (2 * A + 258) := by
        rw [← pow_succ', sq, ← Real.rpow_add hpos, ← Real.rpow_natCast, ← Real.rpow_add hpos]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by unfold epsD; linarith)
  linarith only [hbound, hbig, Nat.lt_floor_add_one (L ^ epsD A)]

-- Pool endpoints as in Goldbach-Proofs, CuTypicalCore.lean (Apache-2.0).
lemma fund_pool {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      1 ≤ cutoff A H ∧ cutoff A H ≤ Zed ε H ∧ h ≤ Zed ε H ∧
      1000 * Lg X ^ 257 * ((Real.log H)^A)^2 ≤ (cutoff A H : ℝ) ∧
      ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Prime ∧ p.Coprime h ∧ cutoff A H < p ∧ p ≤ Zed ε H := by
  obtain ⟨L₁, h₁, hcut⟩ := exp_rpow_beats_poly
    (C := 1) (α := epsD A) (c := 1) (β := ε / 8) zero_le_one one_pos (by positivity)
  obtain ⟨L₂, _, hshift⟩ := exp_rpow_beats_poly
    (C := 1 + B) (α := B) (c := 1) (β := ε / 8) (by positivity) one_pos (by positivity)
  have ht : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, ht.eventually_ge_atTop L₁,
    ht.eventually_ge_atTop L₂, ht.eventually_ge_atTop (2000 * 2 ^ 257)] with H hH h₁' h₂' hlarge
  intro X h hv
  obtain ⟨_, hd, hh, hX, hXH⟩ := hv
  let L := Real.log (H : ℝ)
  have hL : 1 ≤ L := by change L₁ ≤ L at h₁'; linarith only [h₁, h₁']
  have hLpos := zero_lt_one.trans_le hL
  have hc : L ^ epsD A ≤ Real.exp (L ^ (ε / 8)) := by
    simpa only [one_mul] using hcut L h₁'
  have hz : Real.exp (L ^ (ε / 8)) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [he1]))
  refine ⟨?_, Nat.floor_mono (hc.trans hz), ?_, ?_, ?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hL (by unfold epsD; positivity)
  · apply Nat.le_floor
    calc
      (h : ℝ) ≤ L ^ B := hh
      _ ≤ (1 + B) * L ^ B :=
        le_mul_of_one_le_left (by positivity) (by linarith only [hB])
      _ ≤ Real.exp (1 * L ^ (ε / 8)) := hshift L h₂'
      _ ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by rw [one_mul]; exact hz
  · have hXpos : 0 < (X : ℝ) :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)) hX
    have hX1 : 1 ≤ (X : ℝ) := by exact_mod_cast (Nat.cast_pos.mp hXpos : 0 < X)
    have hx : 0 ≤ Lg X := by unfold Lg; linarith only [Real.log_nonneg hX1]
    have hx' : Lg X ≤ 2 * L := by
      have hlog : Real.log (X : ℝ) ≤ L := Real.log_le_log hXpos (by exact_mod_cast hXH)
      unfold Lg
      linarith only [hL, hlog]
    exact cutoff_lower hA hlarge hx hx'
  · intro j hj p hp
    obtain ⟨hprime, hcop, hlo, hhi⟩ := poolH_mem_bounds he he1 hH hj hp
    refine ⟨hprime, hcop.coprime_dvd_right hd, ?_, Nat.le_floor (hhi.trans ?_)⟩
    · exact (Nat.floor_lt (Real.rpow_nonneg hLpos.le _)).mpr (hc.trans_lt hlo)
    · exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [he]))

end ASingle.TI
end
