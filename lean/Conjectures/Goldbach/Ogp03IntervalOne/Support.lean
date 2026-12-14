import Conjectures.Goldbach.Ogp03IntervalOne.Twist
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsIPrefix and AsHybridSupp.
Deduce both the untwisted and the hybrid dyadic forms from one estimate.
-/

open Finset Filter ArithmeticFunction ChowlaPoolTypeI ASingle.TI
open scoped Classical ArithmeticFunction.Moebius
namespace Ogp

private lemma rough_norm (Y Z : ℕ) :
    |∑ d ∈ rough Z Y 1, (moebius d : ℝ)| =
      ‖∑ d ∈ Icc 1 Y, (1 : DirichletCharacter ℂ 1) (d : ZMod 1) *
        (if d.Coprime 1 then (1 : ℂ) else 0) * ((moebius d : ℤ) : ℂ) *
        GoldbachQuasiRh.q25 Z d * (d : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, rough, sum_filter, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hχ : (1 : DirichletCharacter ℂ 1) (d : ZMod 1) = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) (1 : ZMod 1), map_one]
  rw [hχ]
  simp [GoldbachQuasiRh.q25, ChowlaCore.isRough, (mem_Icc.mp hd).1]
  split <;> simp

lemma rough_prefix (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) {ε A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ, Real.exp (Real.log (H:ℝ) / 100) ≤ (Y:ℝ) → Y ≤ H →
      |∑ d ∈ rough (bigZ ε H) Y 1, (moebius d : ℝ)| ≤ (Y:ℝ)/(Real.log H)^A := by
  filter_upwards [twist (A:=1) (D:=A) hGRH he,log_up.eventually_ge_atTop 1,
    big_lower he he1, eventually_ge_atTop 1] with H ht hL ⟨hZ,hz,_⟩ hH Y hY _
  rw [rough_norm]
  have h := ht 1 1 Y (bigZ ε H) le_rfl hH (by simpa only [Nat.cast_one,Real.rpow_one])
    hY (hZ.trans hz) (Nat.floor_le (Real.exp_nonneg _)) 1 0 (by rw [abs_zero];positivity)
  have hL0 := zero_le_one.trans hL
  rw [div_eq_mul_inv,← Real.rpow_neg hL0]
  exact h.trans (div_le_self (by positivity) (by norm_num))

private lemma dyad (M : ℕ) (hM : 0 < (M:ℝ)) (f : ℕ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (a : ‖∑ m ∈ Icc 1 M, f m‖ ≤ M * R / 4)
    (b : ‖∑ m ∈ Icc 1 (2*M), f m‖ ≤ ((2*M:ℕ):ℝ) * R / 4) :
    ‖(M:ℂ)⁻¹ * ∑ m ∈ Ioc M (2*M), f m‖ ≤ R := by
  have hd : Ioc M (2*M) = Icc 1 (2*M) \ Icc 1 M := by
    apply Finset.ext; intro n; rw [mem_Ioc, Finset.mem_sdiff, mem_Icc, mem_Icc]; omega
  have hs : Icc 1 M ⊆ Icc 1 (2*M) := Icc_subset_Icc (by omega) (by omega)
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hM,hd,sum_sdiff_eq_sub hs]
  refine (norm_sub_le _ _).trans ?_
  push_cast at b
  linarith only [a,b,mul_nonneg hM.le hR]

theorem supp (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ)) {ε A0 D : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0) (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
      ∀ (h Q M Z : ℕ) [NeZero Q], 1 ≤ h → h ≤ H → (h:ℝ) ≤ L^A0 → (Q:ℝ) ≤ L^A0 →
        Real.exp (L/100) ≤ (M:ℝ) → 8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1 - ε/8)) →
        ∀ (χ : DirichletCharacter ℂ Q) (t : ℝ), |t| ≤ (H:ℝ)^2 →
          ‖GoldbachQuasiRh.q2w M h Z 0 Q χ t‖ ≤ L^(-D) := by
  filter_upwards [twist (A:=A0) (D:=D) hGRH hε,log_up.eventually_ge_atTop 1]
    with H ht hL L h Q M Z inst hh hh' _ hQ hM hZ hz χ τ hτ
  have hp := (Real.exp_pos _).trans_le hM
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hm : Real.exp (L/100) ≤ ((2*M:ℕ):ℝ) := hM.trans (Nat.cast_le.mpr (by omega))
  unfold GoldbachQuasiRh.q2w
  simp only [add_zero]
  exact dyad M hp _ _ (by positivity) (ht h Q M Z hh hh' hQ hM hZ hz χ τ hτ)
    (ht h Q (2*M) Z hh hh' hQ hm hZ hz χ τ hτ)

end Ogp
