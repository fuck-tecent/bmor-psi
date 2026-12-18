import Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Formalization of the endpoint alignment used by Wu and Yan.
https://doi.org/10.5802/crmath.282
-/

namespace EmberEdison.WuYan

open scoped BigOperators

theorem exists_aligned_prime_powers
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (c : ι → ℝ)
    (hp : ∀ i, 2 ≤ p i)
    (hc : ∀ i, 0 < c i)
    (hindep : LinearIndependent ℚ (fun j : Option ι =>
      match j with
      | none => (1 : ℝ)
      | some i => Real.log 2 / Real.log (p i))) :
    ∀ η : ℝ, 0 < η → ∀ N : ℕ,
      ∃ (q : ℕ) (e : ι → ℕ), N < q ∧
        ∀ i, 0 < e i ∧
          |(p i : ℝ) ^ (e i + 1) - c i * (2 : ℝ) ^ q| <
            η * (c i * (2 : ℝ) ^ q) := by
  intro η hη N
  let S : ℝ := ∑ i : ι, Real.log (p i)
  let C : ℝ := ∑ i : ι, |Real.log (c i)|
  let L : ℝ := S + 1
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i _ => Real.log_natCast_nonneg (p i)
  have hL : 0 < L := by
    dsimp [L]
    linarith
  have hlog_sum (i : ι) : Real.log (p i) ≤ S := by
    dsimp [S]
    exact Finset.single_le_sum (f := fun j => Real.log (p j))
      (fun j _ => Real.log_natCast_nonneg (p j)) (Finset.mem_univ i)
  have hlogc_abs_sum (i : ι) : |Real.log (c i)| ≤ C := by
    dsimp [C]
    exact Finset.single_le_sum (f := fun j => |Real.log (c j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp hcont η hη
  have hexp_small {x : ℝ} (hx : |x| < δ) : |Real.exp x - 1| < η := by
    have h := hδbound (show dist x 0 < δ from by simpa [Real.dist_eq] using hx)
    simpa [Real.dist_eq] using h
  let Qbound : ℝ := (2 * S + δ + C) / Real.log 2
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max (N : ℝ) Qbound)
  have hNreal : (N : ℝ) < (Q : ℝ) :=
    (le_max_left (N : ℝ) Qbound).trans_lt hQ
  have hNQ : N < Q := by
    exact_mod_cast hNreal
  have hQbound : Qbound < (Q : ℝ) := (le_max_right _ _).trans_lt hQ
  have hQmul : 2 * S + δ + C < (Q : ℝ) * Real.log 2 := by
    exact (div_lt_iff₀ hlog2).mp hQbound
  obtain ⟨q, z, hQq, hz⟩ :=
    Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation
      (fun i : ι => Real.log 2 / Real.log (p i))
      (fun i => -Real.log (c i) / Real.log (p i))
      hindep (δ / L) (div_pos hδ hL) Q
  refine ⟨q, fun i => (z i).toNat - 1, hNQ.trans hQq, ?_⟩
  intro i
  have hp2 : (2 : ℝ) ≤ (p i : ℝ) := by
    exact_mod_cast hp i
  have hppos : 0 < (p i : ℝ) := by
    linarith
  have hlogp : 0 < Real.log (p i) := Real.log_pos (by linarith)
  have hlogpL : Real.log (p i) < L := by
    dsimp [L]
    linarith [hlog_sum i]
  have hlogc_lower : -C ≤ Real.log (c i) := by
    have h := hlogc_abs_sum i
    linarith [neg_abs_le (Real.log (c i))]
  have hQqreal : (Q : ℝ) < (q : ℝ) := by
    exact_mod_cast hQq
  have hqmul : 2 * S + δ + C < (q : ℝ) * Real.log 2 :=
    hQmul.trans (mul_lt_mul_of_pos_right hQqreal hlog2)
  have hlarge : 2 * Real.log (p i) + δ <
      Real.log (c i) + (q : ℝ) * Real.log 2 := by
    linarith [hlog_sum i, hlogc_lower]
  have herr_div :
      |(Real.log (p i) * (z i : ℝ) - Real.log (c i) -
          (q : ℝ) * Real.log 2) / Real.log (p i)| < δ / L := by
    calc
      |(Real.log (p i) * (z i : ℝ) - Real.log (c i) -
          (q : ℝ) * Real.log 2) / Real.log (p i)| =
          |(q : ℝ) * (Real.log 2 / Real.log (p i)) - (z i : ℝ) -
            (-Real.log (c i) / Real.log (p i))| := by
        have heq : (Real.log (p i) * (z i : ℝ) - Real.log (c i) -
              (q : ℝ) * Real.log 2) / Real.log (p i) =
            -((q : ℝ) * (Real.log 2 / Real.log (p i)) - (z i : ℝ) -
              (-Real.log (c i) / Real.log (p i))) := by
          field_simp [hlogp.ne'] <;> ring
        rw [heq, abs_neg]
      _ < δ / L := hz i
  have herr_div' :
      |Real.log (p i) * (z i : ℝ) - Real.log (c i) -
          (q : ℝ) * Real.log 2| / Real.log (p i) < δ / L := by
    simpa only [abs_div, abs_of_pos hlogp] using herr_div
  have herr :
      |Real.log (p i) * (z i : ℝ) - Real.log (c i) -
          (q : ℝ) * Real.log 2| < δ := by
    have h := (div_lt_iff₀ hlogp).mp herr_div'
    have hprod : (δ / L) * Real.log (p i) < δ := by
      calc
        (δ / L) * Real.log (p i) < (δ / L) * L :=
          mul_lt_mul_of_pos_left hlogpL (div_pos hδ hL)
        _ = δ := div_mul_cancel₀ δ hL.ne'
    exact h.trans hprod
  have hzgt : (2 : ℝ) < (z i : ℝ) := by
    by_contra! hzle
    have hmul := mul_le_mul_of_nonneg_right hzle hlogp.le
    nlinarith only [hlarge, (abs_lt.mp herr).1, hmul]
  have hzint : (2 : ℤ) ≤ z i := by
    exact_mod_cast (show (2 : ℝ) ≤ (z i : ℝ) from hzgt.le)
  have hznonneg : 0 ≤ z i := by
    omega
  have hztoNat : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hznonneg
  have hznat : (2 : ℕ) ≤ (z i).toNat := by
    have hcast : (2 : ℤ) ≤ ((z i).toNat : ℤ) := by
      simpa only [hztoNat] using hzint
    exact_mod_cast hcast
  have hepos : 0 < (z i).toNat - 1 := Nat.sub_pos_of_lt (by omega)
  have hesucc : (z i).toNat - 1 + 1 = (z i).toNat :=
    Nat.sub_add_cancel (by omega)
  have hecast : (((z i).toNat - 1 + 1 : ℕ) : ℝ) = (z i : ℝ) := by
    rw [hesucc]
    exact_mod_cast hztoNat
  have hpow : (p i : ℝ) ^ ((z i).toNat - 1 + 1) =
      Real.exp ((z i : ℝ) * Real.log (p i)) := by
    calc
      (p i : ℝ) ^ ((z i).toNat - 1 + 1) =
          (p i : ℝ) ^ (((z i).toNat - 1 + 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast (p i : ℝ) ((z i).toNat - 1 + 1)).symm
      _ = Real.exp (Real.log (p i) * (((z i).toNat - 1 + 1 : ℕ) : ℝ)) :=
        Real.rpow_def_of_pos hppos _
      _ = Real.exp ((z i : ℝ) * Real.log (p i)) := by
        rw [hecast, mul_comm]
  have htwo : (2 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 2) := by
    calc
      (2 : ℝ) ^ q = (2 : ℝ) ^ (q : ℝ) :=
        (Real.rpow_natCast (2 : ℝ) q).symm
      _ = Real.exp (Real.log 2 * (q : ℝ)) :=
        Real.rpow_def_of_pos (by norm_num) _
      _ = Real.exp ((q : ℝ) * Real.log 2) := by rw [mul_comm]
  have htarget : c i * (2 : ℝ) ^ q =
      Real.exp (Real.log (c i) + (q : ℝ) * Real.log 2) := by
    calc
      c i * (2 : ℝ) ^ q =
          Real.exp (Real.log (c i)) * Real.exp ((q : ℝ) * Real.log 2) := by
        rw [Real.exp_log (hc i), htwo]
      _ = Real.exp (Real.log (c i) + (q : ℝ) * Real.log 2) :=
        (Real.exp_add _ _).symm
  have hrel :
      |Real.exp ((z i : ℝ) * Real.log (p i)) -
          Real.exp (Real.log (c i) + (q : ℝ) * Real.log 2)| <
        η * Real.exp (Real.log (c i) + (q : ℝ) * Real.log 2) := by
    let A : ℝ := Real.log (c i) + (q : ℝ) * Real.log 2
    let x : ℝ := (z i : ℝ) * Real.log (p i) - A
    have hx : |x| < δ := by
      calc
        |x| = |Real.log (p i) * (z i : ℝ) - Real.log (c i) -
            (q : ℝ) * Real.log 2| := by
          congr 1
          dsimp [x, A]
          ring
        _ < δ := herr
    have hxexp := hexp_small hx
    have hA : 0 < Real.exp A := Real.exp_pos A
    calc
      |Real.exp ((z i : ℝ) * Real.log (p i)) - Real.exp A| =
          |Real.exp (A + x) - Real.exp A| := by
        rw [show (z i : ℝ) * Real.log (p i) = A + x by dsimp [x]; ring]
      _ = |Real.exp A * (Real.exp x - 1)| := by
        rw [Real.exp_add]
        congr 1
        ring
      _ = Real.exp A * |Real.exp x - 1| := by
        rw [abs_mul, abs_of_pos hA]
      _ < Real.exp A * η := mul_lt_mul_of_pos_left hxexp hA
      _ = η * Real.exp A := mul_comm _ _
  refine ⟨hepos, ?_⟩
  rw [hpow, htarget]
  exact hrel

end EmberEdison.WuYan
