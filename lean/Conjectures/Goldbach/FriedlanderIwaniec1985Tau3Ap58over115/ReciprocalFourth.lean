import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ReciprocalEnergy
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
Fourth moment over the full frequency group, including zero.
This is the orthogonality step in Heath-Brown, Acta Arith. 47 (1986), §6.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Dwork.Tau.Recip

variable {q : ℕ} [NeZero q]

def invK (u U : ℕ) (k : ZMod q) : ℂ :=
  ∑ x ∈ units q u U, phase (k * (x : ZMod q)⁻¹)

lemma invK_sq (u U : ℕ) (k : ZMod q) :
    invK u U k ^ 2 = ∑ z ∈ pairs q u U, phase (k * invSum q z) := by
  simp only [invK, sq, pairs, sum_product, sum_mul, mul_sum, invSum, mul_add, phase_add]
  rw [sum_comm]

private lemma conj_phase (x : ZMod q) : conj (phase x) = phase (-x) :=
  (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm

private lemma invK_four (u U : ℕ) (k : ZMod q) :
    (‖invK u U k‖ : ℂ) ^ 4 =
      ∑ z ∈ pairs q u U, ∑ z' ∈ pairs q u U, phase (k * (invSum q z' - invSum q z)) := by
  calc
    _ = conj (invK u U k ^ 2) * (invK u U k ^ 2) := by
      rw [mul_comm, Complex.mul_conj', norm_pow]
      push_cast
      ring
    _ = _ := by
      rw [invK_sq, map_sum, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [conj_phase, mul_sum]
      refine sum_congr rfl fun z' _ => ?_
      rw [← phase_add, mul_sub, sub_eq_neg_add]

theorem fourth_eq (u U : ℕ) :
    (∑ k : ZMod q, ‖invK u U k‖ ^ 4) = q * energy q u U := by
  apply Complex.ofReal_inj.mp
  push_cast
  simp_rw [invK_four]
  rw [sum_comm, energy, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  simp_rw [phase_orthog', sub_eq_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, Complex.ofReal_natCast, fiber]

theorem fourth_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X q u U : ℕ, ∀ [NeZero q], 2 ≤ X → q ≤ X → u < U → U ≤ q →
      (∑ k : ZMod q, ‖invK u U k‖ ^ 4) ≤ C * (X : ℝ) ^ ε * q * U ^ 2 * (1 + scale q U) := by
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε / 4) (by positivity)
  refine ⟨16 * M, by linarith, ?_⟩
  intro X q u U _ hX hq hu hU
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hD := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hx hε.le)
  have hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ X ^ 4 →
      (m.divisors.card : ℝ) ≤ M * (X : ℝ) ^ ε := by
    intro m hm hmx
    refine (hτ m hm).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have hm' : (m : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast hmx
    refine (Real.rpow_le_rpow (by positivity) hm' (by positivity : 0 ≤ ε / 4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1
    norm_num
    ring
  rw [fourth_eq]
  refine (mul_le_mul_of_nonneg_left (energy_bound u hX hq (Nat.zero_lt_of_lt hu)
    hU hD hdiv) (by positivity)).trans_eq ?_
  ring

end Dwork.Tau.Recip
