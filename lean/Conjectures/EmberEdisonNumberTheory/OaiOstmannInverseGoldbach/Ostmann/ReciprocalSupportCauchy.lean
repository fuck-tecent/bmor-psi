import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteKernelLinearMaps
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LocalSparsePolydisc
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteBlockMatrix.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def finiteBlockMatrix {p : ℕ} [NeZero p]
    (a : ℂ) (row col : ZMod p → ℂ) (L : (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ)) :
    Option (ZMod p) → Option (ZMod p) → ℂ
  | none, none => a
  | none, some y => conj (row y)
  | some x, none => col x
  | some x, some y => L (residuePointVector y) x

theorem finiteBlockMatrix_apply_none {p : ℕ} [NeZero p]
    (a : ℂ) (row col : ZMod p → ℂ) (L : (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ))
    (f : Option (ZMod p) → ℂ) :
    (∑ y, finiteBlockMatrix a row col L none y * f y) =
      a * f none + ∑ y, conj (row y) * f (some y) := by
  rw [Fintype.sum_option]
  rfl

theorem finiteBlockMatrix_apply_some {p : ℕ} [NeZero p]
    (a : ℂ) (row col : ZMod p → ℂ) (L : (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ))
    (f : Option (ZMod p) → ℂ) (x : ZMod p) :
    (∑ y, finiteBlockMatrix a row col L (some x) y * f y) =
      f none * col x + L (fun y => f (some y)) x := by
  rw [Fintype.sum_option, finiteLinearMap_point_expansion]
  simp only [finiteBlockMatrix]
  ring

theorem finiteBlockMatrix_energy {p : ℕ} [NeZero p]
    (a : ℂ) (row col : ZMod p → ℂ) (L : (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ))
    (f : Option (ZMod p) → ℂ) :
    (∑ x, ‖∑ y, finiteBlockMatrix a row col L x y * f y‖ ^ 2) =
      ‖a * f none + ∑ y, conj (row y) * f (some y)‖ ^ 2 +
        residueVectorNorm (fun x => f none * col x + L (fun y => f (some y)) x) ^ 2 := by
  rw [Fintype.sum_option, finiteBlockMatrix_apply_none, residueVectorNorm_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [finiteBlockMatrix_apply_some]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/AdditiveSieveProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def intervalSetExponentialSum {M : ℕ} (A : Finset (Fin M))
    (J : ℤ) (q h : ℕ) : ℂ :=
  ∑ n ∈ A, sieveAdditivePhase q h (J + (n.val : ℤ))

noncomputable def intervalSetReducedEnergy {M : ℕ} (A : Finset (Fin M))
    (J : ℤ) (q : ℕ) : ℝ :=
  ∑ h ∈ reducedNumerators q,
    ‖(A.card : ℂ)⁻¹ * intervalSetExponentialSum A J q h‖ ^ 2

theorem intervalSetReducedEnergy_nonneg {M : ℕ} (A : Finset (Fin M))
    (J : ℤ) (q : ℕ) : 0 ≤ intervalSetReducedEnergy A J q := by
  exact Finset.sum_nonneg (fun h _ => sq_nonneg _)

theorem additiveSieve_probability_bound (ls : PublishedAdditiveLargeSieve)
    {M Q : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q) (A : Finset (Fin M))
    (hA : A.Nonempty) (J : ℤ) :
    (∑ q ∈ Finset.Icc 1 Q, intervalSetReducedEnergy A J q) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  let c : Fin M → ℂ := fun n => if n ∈ A then 1 else 0
  have hc (q h : ℕ) : additiveSieveSum c J q h = intervalSetExponentialSum A J q h := by
    simp [additiveSieveSum, intervalSetExponentialSum, c]
  have hn : (∑ n, ‖c n‖ ^ 2) = (A.card : ℝ) := by
    have he (n : Fin M) : ‖c n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := by
      by_cases h : n ∈ A <;> simp [c, h]
    simp [he]
  have hh := ls M Q hM hQ J c
  simp only [hc, hn] at hh
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  calc
    _ = ((A.card : ℝ)⁻¹) ^ 2 *
        ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q,
          ‖intervalSetExponentialSum A J q h‖ ^ 2 := by
      simp only [intervalSetReducedEnergy, norm_mul, norm_inv, Complex.norm_natCast,
        mul_pow, Finset.mul_sum]
    _ ≤ ((A.card : ℝ)⁻¹) ^ 2 * (((M : ℝ) + (Q : ℝ) ^ 2) * A.card) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by field_simp

theorem sieveAdditivePhase_eq_stdAddChar (q : ℕ) [NeZero q] (h : ℕ) (n : ℤ) :
    sieveAdditivePhase q h n = ZMod.stdAddChar ((h : ZMod q) * (n : ZMod q)) := by
  have hh : (h : ZMod q) * (n : ZMod q) = (((h : ℤ) * n : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hh, ZMod.stdAddChar_coe]
  unfold sieveAdditivePhase
  congr 1
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftEulerLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem fixed_shift_euler_lower (P : Finset ℕ) (j : ℝ) (hj : 0 ≤ j)
    (hP : ∀ p ∈ P, j < (p : ℝ)) :
    Real.exp (j * ∑ p ∈ P, 1 / (p : ℝ)) ≤
      ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    exact (Real.exp_pos _).le
  · intro p hp
    have hp0 : (0 : ℝ) < p := lt_of_le_of_lt hj (hP p hp)
    have hdiff : 0 < (p : ℝ) - j := sub_pos.mpr (hP p hp)
    have hratio : 0 < (p : ℝ) / ((p : ℝ) - j) := div_pos hp0 hdiff
    have hlog := Real.one_sub_inv_le_log_of_pos hratio
    have hid : 1 - ((p : ℝ) / ((p : ℝ) - j))⁻¹ = j * (1 / (p : ℝ)) := by
      field_simp
      ring
    rw [hid] at hlog
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hratio)

 theorem fixed_shift_euler_log_lower (P : Finset ℕ) (j : ℕ) (R C : ℝ)
    (hR : 1 < R) (hP : ∀ p ∈ P, (j : ℝ) < p)
    (hH : Real.log (Real.log R) - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    Real.exp (-(j : ℝ) * C) * Real.log R ^ j ≤
      ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - j) := by
  have hp : Real.log R ^ j = Real.exp ((j : ℝ) * Real.log (Real.log R)) := by
    rw [Real.exp_nat_mul, Real.exp_log (Real.log_pos hR)]
  rw [hp, ← Real.exp_add]
  have hmul := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) j)
  have he : -(j : ℝ) * C + (j : ℝ) * Real.log (Real.log R) =
      (j : ℝ) * (Real.log (Real.log R) - C) := by ring
  rw [he]
  exact (Real.exp_le_exp.mpr hmul).trans
    (fixed_shift_euler_lower P j (Nat.cast_nonneg j) hP)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftRootCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem nthRoot_tendsto (k : ℕ) (hk : k ≠ 0) :
    Tendsto (Nat.nthRoot k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b ^ k)] with N hN
  exact (Nat.le_nthRoot_iff hk).mpr hN

 theorem nthRoot_log_comparison (k N : ℕ) (hk : k ≠ 0) (hN : 2 ≤ N)
    (hR : 2 ≤ Nat.nthRoot k N) :
    Real.log (N : ℝ) ≤ 2 * (k : ℝ) * Real.log (Nat.nthRoot k N : ℝ) := by
  let R := Nat.nthRoot k N
  have hRp : (0 : ℝ) < R := by dsimp [R]; exact_mod_cast (by omega : 0 < Nat.nthRoot k N)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hupper : (N : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one hk N).le
  have hl := Real.log_le_log hNp hupper
  rw [Real.log_pow] at hl
  have hrbound : ((R + 1 : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
    push_cast
    have hh : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hrlog := Real.log_le_log (by positivity : (0 : ℝ) < (R + 1 : ℕ)) hrbound
  rw [Real.log_mul (by norm_num) hRp.ne'] at hrlog
  have h2log := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ R by exact_mod_cast hR)
  change Real.log (N : ℝ) ≤ 2 * (k : ℝ) * Real.log (R : ℝ)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

 theorem fixedShiftRoot_square_cutoff (j N : ℕ) (hj : 1 ≤ j) :
    (Nat.nthRoot (20 * j) N ^ (10 * j)) ^ 2 ≤ N := by
  rw [← pow_mul]
  rw [show 10 * j * 2 = 20 * j by omega]
  exact Nat.pow_nthRoot_le (Or.inl (by omega : 20 * j ≠ 0))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FixedShiftInitialSegment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical BigOperators

 theorem summandPrefix_card_le_initial_add_tail (C : Set ℕ) (lo N : ℕ) :
    (summandPrefix C N).card ≤ lo + 1 + (summandTail C lo N).card := by
  have hsub : summandPrefix C N ⊆ Finset.range (lo + 1) ∪ summandTail C lo N := by
    intro a ha
    obtain ⟨haC, haN⟩ := mem_summandPrefix C N a |>.mp ha
    by_cases hlo : a ≤ lo
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (mem_summandTail C lo N a |>.mpr ⟨haC, by omega, haN⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_range] using hh

 theorem sqrt_log_power_initial_small (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, (Real.sqrt x + C + 1) * Real.log x ^ j ≤ x := by
  have hc : 0 < 1 / (C + 2) := by positivity
  have hbound := (isLittleO_log_rpow_rpow_atTop (j : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hr : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).mpr (by simpa using hx1)
  have hp : 0 ≤ Real.log x ^ j := pow_nonneg hl _
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_nonneg (Real.sqrt_nonneg x)] at hx
  have hlog : Real.log x ^ j ≤ Real.sqrt x / (C + 2) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hx
  have hm : (C + 2) * Real.log x ^ j ≤ Real.sqrt x := by
    have hh := (le_div_iff₀ (by positivity : 0 < C + 2)).mp hlog
    nlinarith
  have hs : Real.sqrt x + C + 1 ≤ (C + 2) * Real.sqrt x := by nlinarith
  calc
    _ ≤ ((C + 2) * Real.sqrt x) * Real.log x ^ j := mul_le_mul_of_nonneg_right hs hp
    _ = Real.sqrt x * ((C + 2) * Real.log x ^ j) := by ring
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg x)
    _ = x := by nlinarith [Real.sq_sqrt hx0]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/ReciprocalSupportCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem reciprocal_sum_cauchy {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (hv : ∀ p ∈ P, 0 < v p) :
    (P.card : ℝ) ^ 2 ≤ (∑ p ∈ P, v p) * ∑ p ∈ P, 1 / v p := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun p => Real.sqrt (v p)) (fun p => (Real.sqrt (v p))⁻¹)
  have hprod : (∑ p ∈ P, Real.sqrt (v p) * (Real.sqrt (v p))⁻¹) = (P.card : ℝ) := by
    calc
      _ = ∑ _p ∈ P, (1 : ℝ) := Finset.sum_congr rfl (fun p hp => mul_inv_cancel₀
        (Real.sqrt_pos.mpr (hv p hp)).ne')
      _ = _ := by simp
  have hs : (∑ p ∈ P, Real.sqrt (v p) ^ 2) = ∑ p ∈ P, v p :=
    Finset.sum_congr rfl (fun p hp => Real.sq_sqrt (hv p hp).le)
  have hi : (∑ p ∈ P, (Real.sqrt (v p))⁻¹ ^ 2) = ∑ p ∈ P, 1 / v p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [inv_pow, Real.sq_sqrt (hv p hp).le, one_div]
  rwa [hprod, hs, hi] at hc

 theorem occupied_support_cauchy (B : Set ℕ) (hB : B.Nonempty) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (Q K ell : ℝ) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hell : 0 ≤ ell) (hpQ : ∀ p ∈ P, (p : ℝ) ≤ Q)
    (hlog : ∀ p ∈ P, ell ≤ Real.log (p : ℝ))
    (hsieve : (∑ p ∈ P, ((occupiedResidues B p).card : ℝ) / p) ≤ K) :
    ell * (P.card : ℝ) ^ 2 ≤ Q * K *
      ∑ p ∈ P, Real.log (p : ℝ) / ((occupiedResidues B p).card : ℝ) := by
  let v : ℕ → ℝ := fun p => (occupiedResidues B p).card
  have hv : ∀ p ∈ P, 0 < v p := by
    intro p hp
    dsimp [v]
    exact_mod_cast (occupiedResidues_nonempty hB (hP p hp).pos).card_pos
  have hvc : (∑ p ∈ P, v p) ≤ Q * K := by
    calc
      _ ≤ ∑ p ∈ P, Q * (v p / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hp').mpr (by nlinarith [hv p hp, hpQ p hp])
      _ = Q * (∑ p ∈ P, v p / p) := (Finset.mul_sum _ _ _).symm
      _ ≤ Q * K := mul_le_mul_of_nonneg_left hsieve hQ
  have hinv : 0 ≤ ∑ p ∈ P, 1 / v p :=
    Finset.sum_nonneg (fun p hp => div_nonneg zero_le_one (hv p hp).le)
  have hweight : ell * (∑ p ∈ P, 1 / v p) ≤
      ∑ p ∈ P, Real.log (p : ℝ) / v p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hlog p hp) (hv p hp).le
  calc
    _ ≤ ell * ((∑ p ∈ P, v p) * ∑ p ∈ P, 1 / v p) :=
      mul_le_mul_of_nonneg_left (reciprocal_sum_cauchy P v hv) hell
    _ ≤ ell * ((Q * K) * ∑ p ∈ P, 1 / v p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvc hinv) hell
    _ = Q * K * (ell * ∑ p ∈ P, 1 / v p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight (mul_nonneg hQ hK)

end Ostmann

end OAI

end
