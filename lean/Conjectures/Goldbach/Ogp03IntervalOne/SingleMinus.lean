import Conjectures.Goldbach.Anon03Single.AsRamare
import Conjectures.Goldbach.Anon03Double.Defs
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsSingle.
Use an enlarged roughness threshold. Keep a general bounded real coefficient.
-/

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts/CuSingle.lean
at 3647c62ac3f93a95abdf1976c68fb7d0e451b339 and its source
ChowlaTypicalLiouvilleCancellation.lean, part 6B.
Use a multiplicative twist and bounds uniform over subpools.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section
open ASingle
namespace Ogp.Bwd

lemma typeII_single_dyadic_box_bound {ε A0 A_pos C_beta : ℝ} {H X h M N k : ℕ}
    (_hε0 : 0 < ε) (hH : 100 ≤ H) (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ X)
    (_hApos : 0 < A_pos) (_hCb : 0 ≤ C_beta)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ M)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (H : ℝ)⌋₊ + 1))
    (β F_J σ F_q : ℕ → ℂ)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < X)
    (hF : Extract P F_J σ F_q)
    (hMaj : ∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      let Z : ℕ := ⌊Real.exp (L ^ (1-ε/8))⌋₊
      (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖ChowlaMajor.majSum Q h M N Z j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin : ∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      let Z : ℕ := ⌊Real.exp (L ^ (1-ε/8))⌋₊
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m
      (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (H : ℝ)
    let Z : ℕ := ⌊Real.exp (L ^ (1-ε/8))⌋₊
    let α : ℕ → ℂ := fun m =>
      (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n - h)‖ ≤
      6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
      8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
      (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
  intro L Z α
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1 := fun m _ => by
    dsimp only [α]
    rw [norm_mul, norm_mul]
    have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    have h3 : ‖GoldbachQuasiRh.q25 Z m‖ ≤ 1 := by
      unfold GoldbachQuasiRh.q25; split_ifs <;> simp
    have h12 : ‖if m.Coprime h then (1 : ℂ) else 0‖ * ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ 1 * 1 := mul_le_mul h12 h3 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  by_cases hMN_big : (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ)
  · -- On large boxes, split the energy between the two arc bounds.
    set K_j : ℕ := ⌊2 * L⌋₊ + 1
    set E_bd : ℝ := 2 * (X : ℝ) * L ^ (-A_pos)
    have hEbd_nn : 0 ≤ E_bd := by dsimp [E_bd]; positivity
    have hmaj_eq : ∀ (Q : GoldbachQuasiRh.PrimePoolData k) (j : ℤ),
        ChowlaMinor.majSumGen Q h M N α β j A0 L = ChowlaMajor.majSum Q h M N Z j A0 L β := by
      intro Q j; rfl
    have henergy : ∀ Q, SubPool Q P → ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
        ‖ChowlaMinor.ramareEnergy Q h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j := by
      intro Q hQ j hj
      have hsplit : ChowlaMinor.ramareEnergy Q h M N α β j =
          ChowlaMajor.majSum Q h M N Z j A0 L β + ChowlaMinor.minorSum Q h M N α β j A0 L := by
        unfold ChowlaMinor.minorSum; rw [hmaj_eq Q j, add_comm, sub_add_cancel]
      rw [hsplit]
      have h1 := hMaj Q hQ hMN_big j hj
      have h2 := hMin Q hQ hMN_big j hj
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMN
      have h2' : ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMN_R (by positivity)) (by positivity))
      calc ‖ChowlaMajor.majSum Q h M N Z j A0 L β + ChowlaMinor.minorSum Q h M N α β j A0 L‖
          ≤ ‖ChowlaMajor.majSum Q h M N Z j A0 L β‖ + ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ :=
            norm_add_le _ _
        _ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) + (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) := by
            exact add_le_add h1 h2'
        _ = E_bd * (2 : ℝ) ^ j := by dsimp [E_bd]; ring
    have hram := ramare_cs_energy_bound P hX hh hhX hM hN hMN (Cβ := L ^ C_beta)
      (pMin := Real.exp (L ^ (ε / 8))) (E_bd := E_bd) (by positivity) hpMin4 hEbd_nn
      hV_eq hV
      (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1.le, (hpool_hi i p hp).2.2⟩)
      ha_lt α β F_J σ F_q hα_bd hβ_bd hmn_lt hF henergy
    have hsqrt_le : Real.sqrt ((X : ℝ) * E_bd) ≤ 2 * (X : ℝ) * L ^ (-A_pos / 2) := by
      have heq : (X : ℝ) * E_bd = 2 * ((X : ℝ) * L ^ (-A_pos / 2)) ^ 2 := by
        dsimp [E_bd]
        have hsq : (L ^ (-A_pos / 2)) ^ 2 = L ^ (-A_pos) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq]; ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt 2 * ((X : ℝ) * L ^ (-A_pos / 2))
          ≤ 2 * ((X : ℝ) * L ^ (-A_pos / 2)) := mul_le_mul_of_nonneg_right hs2 (by positivity)
        _ = 2 * (X : ℝ) * L ^ (-A_pos / 2) := by ring
    have hterm1 :
        3 * ((K_j + 2 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) ≤
        6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) := by
      have hKj : K_j + 2 = ⌊2 * L⌋₊ + 3 := rfl
      rw [hKj]
      have h1 : 3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) ≤
          3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (2 * (X : ℝ) * L ^ (-A_pos / 2)) := by
        gcongr
      exact h1.trans_eq (by ring)
    have hterm2 :
        8 * (k : ℝ) * L ^ C_beta * ((M * N : ℕ) : ℝ) / Real.exp (L ^ (ε / 8)) ≤
        8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) := by
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMN
      gcongr
    have hnn3 : 0 ≤ (X : ℝ) * L ^ (C_beta - A_pos - 5) := by positivity
    exact (hram.trans (add_le_add hterm1 hterm2)).trans (le_add_of_nonneg_right hnn3)
  · -- On small boxes, counting all pairs suffices.
    push Not at hMN_big
    have htri :
        ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n - h)‖ ≤
        ((M * N : ℕ) : ℝ) * L ^ C_beta := by
      calc ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n - h)‖
          ≤ ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ‖α m * β n * F_J (m * n - h)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _m ∈ Ioc M (2 * M), ∑ _n ∈ Ioc N (2 * N), L ^ C_beta := by
            refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_mul]
            have h1 := hα_bd m hm; have h2 := hβ_bd n hn; have h3 := hF.bd (m * n - h)
            have h12 : ‖α m‖ * ‖β n‖ ≤ L ^ C_beta := by
              calc ‖α m‖ * ‖β n‖ ≤ 1 * L ^ C_beta := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                _ = L ^ C_beta := one_mul _
            calc ‖α m‖ * ‖β n‖ * ‖F_J (m * n - h)‖ ≤ L ^ C_beta * 1 :=
                  mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
              _ = L ^ C_beta := mul_one _
        _ = ((M * N : ℕ) : ℝ) * L ^ C_beta := by
            simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_mul]
            have h1 : 2 * M - M = M := by omega
            have h2 : 2 * N - N = N := by omega
            rw [h1, h2]; ring
    have hsmall : ((M * N : ℕ) : ℝ) * L ^ C_beta ≤ (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
      have hrew : (X : ℝ) / L ^ (A_pos + 5) * L ^ C_beta = (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le, mul_assoc, ← Real.rpow_add hLpos]
        congr 2; ring
      calc ((M * N : ℕ) : ℝ) * L ^ C_beta
          ≤ ((X : ℝ) / L ^ (A_pos + 5)) * L ^ C_beta :=
            mul_le_mul_of_nonneg_right hMN_big.le (by positivity)
        _ = (X : ℝ) * L ^ (C_beta - A_pos - 5) := hrew
    have hnn1 : 0 ≤ 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) := by positivity
    have hnn2 : 0 ≤ 8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) := by positivity
    exact le_add_of_nonneg_of_le (add_nonneg hnn1 hnn2) (htri.trans hsmall)

end Ogp.Bwd
end
