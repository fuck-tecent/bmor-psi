import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors and yiffyi, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough004
-- Revision 2c186563df257c6465cdc194c067fee8eccb94c5. Module relocated to this proof.
-- Fixed-residue adaptation of RoughCapacity.
open Finset Filter Real

namespace Pascal.Rough

theorem fit_capacities {Q R S T : ℝ} (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hT : 1 ≤ T) (h : Q ≤ R*S*T) :
    ∃ R' S' T' : ℝ, 1 ≤ R' ∧ 1 ≤ S' ∧ 1 ≤ T' ∧ R' ≤ R ∧ S' ≤ S ∧ T' ≤ T ∧ R'*S'*T' = Q := by
  by_cases hQR : Q ≤ R
  · exact ⟨Q,1,1,hQ,le_rfl,le_rfl,hQR,hS,hT,by ring⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hs : 1 ≤ Q/R := (le_div_iff₀ hR0).mpr (by simpa using (le_of_not_ge hQR))
  by_cases hQS : Q/R ≤ S
  · exact ⟨R,Q/R,1,hR,hs,le_rfl,le_rfl,hQS,hT,by field_simp⟩
  have hRS : 0 < R*S := mul_pos hR0 (zero_lt_one.trans_le hS)
  have hTlo : 1 ≤ Q/(R*S) := by
    apply (le_div_iff₀ hRS).mpr
    simpa only [one_mul,mul_comm R S] using (le_div_iff₀ hR0).mp (le_of_not_ge hQS)
  have hThi := (div_le_iff₀ hRS).mpr (h.trans_eq (mul_comm _ _))
  exact ⟨R,S,Q/(R*S),hR,hS,hTlo,le_rfl,le_rfl,hThi,by field_simp⟩

theorem short_exponent {H N : ℕ} (hH : 1 < H) (hN : 0 < N) :
    (H:ℝ)^(log N/log H) = N := by
  have hH0 : 0 < (H:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hH)
  have hL := Real.log_pos (Nat.one_lt_cast.mpr hH)
  rw [Real.rpow_def_of_pos hH0,mul_comm,div_mul_cancel₀ _ hL.ne',Real.exp_log (Nat.cast_pos.mpr hN)]

theorem analytic_capacities {H N : ℕ} (hH : 1 < H)
    (hN₁ : (H:ℝ)^(59/1000:ℝ) ≤ N) (hN₂ : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ))
    {Q η : ℝ} (hQ₁ : 1 ≤ Q) (hQ₂ : Q ≤ (H:ℝ)^(5/8-η))
    (hη : 0 < η) (hη' : η ≤ 1/10000) :
    let n := log (N:ℝ)/log (H:ℝ)
    ∃ R S T : ℝ,
      1 ≤ R ∧ 1 ≤ S ∧ 1 ≤ T ∧ R*S*T = Q ∧
      R ≤ (H:ℝ)^(n-η/3) ∧ S ≤ (H:ℝ)^(3/8-n) ∧ T ≤ (H:ℝ)^(1/4-η/2) := by
  dsimp only
  let n := log (N:ℝ)/log (H:ℝ)
  have hHx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  have hHx0 := zero_lt_one.trans hHx
  have hN : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hHx0 _).trans_le hN₁)
  have he : (H:ℝ)^n = N := short_exponent hH hN
  have ht₁ : 59/1000 ≤ n := (Real.rpow_le_rpow_left_iff hHx).mp (hN₁.trans_eq he.symm)
  have ht₂ : n ≤ 3/8 := (Real.rpow_le_rpow_left_iff hHx).mp (he.trans_le hN₂)
  have hprod : Q ≤ (H:ℝ)^(n-η/3)*(H:ℝ)^(3/8-n)*(H:ℝ)^(1/4-η/2) := by
    rw [← Real.rpow_add hHx0,← Real.rpow_add hHx0]
    exact hQ₂.trans (Real.rpow_le_rpow_of_exponent_le hHx.le (by linarith))
  obtain ⟨R,S,T,hR,hS,hT,hR',hS',hT',he'⟩ := fit_capacities hQ₁
    (Real.one_le_rpow hHx.le (by linarith : 0 ≤ n-η/3))
    (Real.one_le_rpow hHx.le (by linarith : 0 ≤ 3/8-n))
    (Real.one_le_rpow hHx.le (by linarith : 0 ≤ 1/4-η/2)) hprod
  exact ⟨R,S,T,hR,hS,hT,he',hR',hS',hT'⟩

end Pascal.Rough
