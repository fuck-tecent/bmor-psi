import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/-! The pointwise bound for the normalized beta polynomial is adapted from
Goldbach-Proofs, MoebiusShiftedPrimesSubexpShift.lean, hq30_le.
The totient estimate follows ChowlaTypicalLiouvilleCancellation.lean,
hphi_inv, with a spare power of the logarithm. -/

open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace CU.MA

private theorem bad_norm_cpow {k : ℕ} (hk : 0 < k) (u : ℝ) :
    ‖(k : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
  simp

theorem q30_bound {N Q : ℕ} [NeZero Q] (hN : 1 ≤ N)
    {β : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ B)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    ‖GoldbachQuasiRh.q30 N β Q χ t‖ ≤ B := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold GoldbachQuasiRh.q30
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_iff₀ hN_pos]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ n ∈ Ioc N (2 * N), ‖β n * χ (n : ZMod Q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖
        ≤ ∑ _n ∈ Ioc N (2 * N), B := Finset.sum_le_sum fun n hn => by
          have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
          rw [norm_mul, norm_mul, bad_norm_cpow hn_pos t, mul_one]
          simpa only [mul_one] using
            mul_le_mul (hβ n hn) (χ.norm_le_one (n : ZMod Q)) (norm_nonneg _) hB
    _ = B * (N : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]
      simp
      omega

private theorem bad_totient {H Q : ℕ} [NeZero Q] {L A0 : ℝ}
    (hH : 1 ≤ H) (hL : L = Real.log (H : ℝ)) (h1 : 1 ≤ L)
    (hA : 1 ≤ A0) (hAL : A0 ≤ L) (hQ : (Q : ℝ) ≤ L^A0 * H) :
    (Q.totient : ℝ)⁻¹ * Q ≤ 6 * L^2 := by
  have hp : 0 < L := by linarith
  have hHp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQpos
  have hden : 0 < 2 * Real.log (Q : ℝ) + 2 := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ Q by exact_mod_cast hQpos)
    linarith
  have hlog : Real.log (Q : ℝ) ≤ L^2 + L := by
    calc
      _ ≤ Real.log (L^A0 * (H : ℝ)) := Real.log_le_log hQp hQ
      _ = A0 * Real.log L + L := by
        rw [Real.log_mul (by positivity) hHp.ne', Real.log_rpow hp, ← hL]
      _ ≤ L^2 + L := by
        have hlogL : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hp]
        nlinarith [mul_le_mul_of_nonneg_left hlogL (show 0 ≤ A0 by linarith),
          mul_le_mul_of_nonneg_right hAL hp.le]
  have hphi : (Q : ℝ) / (6 * L^2) ≤ (Q.totient : ℝ) :=
    (div_le_div_of_nonneg_left hQp.le hden (by nlinarith)).trans
      (GoldbachQuasiRh.ql2 hQpos)
  calc
    _ ≤ ((Q : ℝ) / (6 * L^2))⁻¹ * (Q : ℝ) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hphi) hQp.le
    _ = _ := by rw [inv_div, div_mul_cancel₀ _ hQp.ne']

private theorem bad_power {A0 C_beta D E L : ℝ} (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hE : 1 ≤ E) (hL : 768 ≤ L) :
    let D2 := D+A0+E+2*C_beta+20
    768 * L^2 * L^A0 * L^E * (L^(-D2) * L^C_beta)^2 ≤ L^(-D) := by
  intro D2
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  calc
    _ ≤ L^(1:ℝ) * L^(2:ℝ) * L^A0 * L^E * (L^(-D2) * L^C_beta)^2 := by
      rw [Real.rpow_one, Real.rpow_two]
      gcongr
    _ = L^(1+2+A0+E+((-D2)+C_beta+((-D2)+C_beta))) := by
      rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
        ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
    _ ≤ L^(-D) := Real.rpow_le_rpow_of_exponent_le h1 (by dsimp [D2]; linarith)

theorem bad_pay {A0 C_beta D E : ℝ} (hA : 1 ≤ A0) (hCb : 0 ≤ C_beta)
    (hD : 1 ≤ D) (hE : 1 ≤ E) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
      let D2 := D+A0+E+2*C_beta+20
      ∀ (Q q M N : ℕ) [NeZero Q], 1 ≤ M → 1 ≤ N → (q:ℝ) ≤ L^A0 →
        (Q:ℝ) ≤ L^A0 * H → ∀ R : ℝ, 1 ≤ R → (M:ℝ)*N ≤ 2 * R * (Q:ℝ) →
        (Q.totient:ℝ)⁻¹ * ((q:ℝ) * ((2*L^E) * (16 * (L^(-D2) * L^C_beta)^2))) ≤
          (L^(-D)*R/((M:ℝ)*N)) / 2 := by
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 768),
    ht.eventually (eventually_ge_atTop A0), eventually_ge_atTop 1] with H hL hAL hH
  intro L D2 Q q M N _ hM hN hq hQ R hR hMN
  have hl : 768 ≤ L := hL
  have hl1 : 1 ≤ L := by linarith
  have hlp : 0 < L := by linarith
  have hphi := bad_totient hH rfl hl1 hA hAL hQ
  have hpow := bad_power hA hCb hD hE hl
  have hMNp : 0 < (M:ℝ) * N := by positivity
  have hRp : 0 ≤ R := by linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ hMNp]
  calc
    _ ≤ (Q.totient:ℝ)⁻¹ * ((q:ℝ) * ((2*L^E) * (16 * (L^(-D2) * L^C_beta)^2))) *
        2 * (2 * R * (Q:ℝ)) := mul_le_mul_of_nonneg_left hMN (by positivity)
    _ = 128 * ((Q.totient:ℝ)⁻¹ * (Q:ℝ)) * (q:ℝ) * L^E *
        (L^(-D2) * L^C_beta)^2 * R := by ring
    _ ≤ 128 * (6 * L^2) * L^A0 * L^E * (L^(-D2) * L^C_beta)^2 * R := by
      gcongr
    _ = 768 * L^2 * L^A0 * L^E * (L^(-D2) * L^C_beta)^2 * R := by ring
    _ ≤ L^(-D) * R := mul_le_mul_of_nonneg_right hpow hRp

end CU.MA
end
