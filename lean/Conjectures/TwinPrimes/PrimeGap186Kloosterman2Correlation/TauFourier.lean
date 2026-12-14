import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.TauDefs

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauFourier.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
noncomputable section
open Finset

namespace Dwork.Tau

variable {q : ℕ} [NeZero q]

def phase (x : ZMod q) : ℂ := ZMod.stdAddChar x

def coef (I : Finset ℕ) (t : ZMod q) : ℂ :=
  ∑ x ∈ I, phase (-(x : ZMod q) * t)

lemma phase_add (x y : ZMod q) : phase (x + y) = phase x * phase y :=
  AddChar.map_add_eq_mul _ _ _

@[simp] lemma phase_zero : phase (0 : ZMod q) = 1 := by
  simp [phase]

@[simp] lemma norm_phase (x : ZMod q) : ‖phase x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

lemma phase_orthog (x : ZMod q) :
    ∑ t : ZMod q, phase (x * t) = if x = 0 then (q : ℂ) else 0 := by
  simp_rw [phase, mul_comm x]
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split <;> simp

lemma phase_orthog' (x : ZMod q) :
    ∑ t : ZMod q, phase (t * x) = if x = 0 then (q : ℂ) else 0 := by
  simpa only [mul_comm x] using phase_orthog x

@[simp] lemma coef_zero (I : Finset ℕ) : coef I (0 : ZMod q) = (I.card : ℂ) := by
  simp [coef]

lemma norm_coef_le_card (I : Finset ℕ) (t : ZMod q) : ‖coef I t‖ ≤ I.card := by
  unfold coef
  refine (norm_sum_le _ _).trans_eq ?_
  simp

lemma sum_coef_phase (I : Finset ℕ) (x : ZMod q) :
    ∑ t : ZMod q, coef I t * phase (x * t) =
      (q : ℂ) * ((I.filter (fun n : ℕ => (n : ZMod q) = x)).card : ℂ) := by
  simp only [coef, sum_mul, ← phase_add, ← add_mul]
  rw [sum_comm]
  simp_rw [phase_orthog, neg_add_eq_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma inversion (I : Finset ℕ) (x : ZMod q) :
    ((I.filter (fun n : ℕ => (n : ZMod q) = x)).card : ℂ) =
      (q : ℂ)⁻¹ * ∑ t : ZMod q, coef I t * phase (x * t) := by
  rw [sum_coef_phase, inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne q : (q : ℂ) ≠ 0)]

end Dwork.Tau
