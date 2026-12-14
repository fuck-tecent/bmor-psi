import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.TauCubic
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PrimeCubic.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Local estimates at a prime. Convert the two-dimensional sum to the
rank-three hyper-Kloosterman sum, and its twisted correlation to the Birch
family. The character here is the standard additive character of ZMod. -/

noncomputable section
namespace Dwork.Tau
open Finset
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

theorem conj_phase_prime_aux (t : ZMod q) : conj (phase t) = phase (-t) := by
  rw [← Complex.inv_eq_conj (norm_phase t)]
  unfold phase
  rw [AddChar.map_neg_eq_inv]

theorem conj_K3 (t : ZMod q) : conj (K3 t) = K3 (-t) := by
  let e : (ZMod q)ˣ ≃ (ZMod q)ˣ :=
    ⟨fun x => -x, fun x => -x, fun _ => neg_neg _, fun _ => neg_neg _⟩
  unfold K3 K
  simp only [map_sum, conj_phase_prime_aux, one_mul]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change _ = phase (((-x : (ZMod q)ˣ) : ZMod q) + ((-y : (ZMod q)ˣ) : ZMod q) +
    -t * (((-x * -y)⁻¹ : (ZMod q)ˣ) : ZMod q))
  rw [neg_mul_neg]
  simp only [Units.val_neg, neg_mul, neg_add_rev]
  congr 1
  abel

variable {p : ℕ} [Fact p.Prime]

theorem K3_hyper (a : (ZMod p)ˣ) :
    K3 (a : ZMod p) = ZMod.stdAddChar.hyperKloostermanSum 3 a := by
  rw [AddChar.hyperKloostermanSum_succ ZMod.stdAddChar 2 a]
  simp_rw [AddChar.hyperKloostermanSum_succ ZMod.stdAddChar 1, AddChar.hyperKloostermanSum_one,
    sum_mul]
  unfold K3 K phase
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  simp only [one_mul, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
  congr 1
  ring

theorem point_prime (t : ZMod p) (ht : IsUnit t) : ‖K3 t‖ ≤ 3 * (p:ℝ) := by
  obtain ⟨a, rfl⟩ := ht
  rw [K3_hyper]
  have hψ : (ZMod.stdAddChar (N := p)) ≠ 1 := by
    intro h
    have heq : ZMod.stdAddChar (0 : ZMod p) = ZMod.stdAddChar (1 : ZMod p) := by rw [h]; rfl
    exact zero_ne_one (ZMod.injective_stdAddChar heq)
  have h := Dwork.deligne_hyperKloosterman_bound_proof (n := 3) hψ (by decide) a
  exact h.trans_eq (by norm_num [ZMod.card])

theorem corr_eq_B (k a b : (ZMod p)ˣ) :
    S (k : ZMod p) (a : ZMod p) (b : ZMod p) =
      Birch.B ZMod.stdAddChar (a * k⁻¹) (-(b * k⁻¹)) := by
  unfold S Birch.B
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun j => ?_
  have he : Equiv.mulLeft k j = k * j := rfl
  rw [he, ← K3_hyper, ← K3_hyper, neg_mul, mul_assoc a, mul_assoc b, inv_mul_cancel_left,
    conj_K3]
  rfl

theorem nonzero_prime
    (hB : ∀ a b : (ZMod p)ˣ, ‖Birch.B ZMod.stdAddChar a b‖ ≤
        (10^8:ℝ) * (p:ℝ)^(5/2:ℝ))
    (k t₁ t₂ : ZMod p) (hk : k ≠ 0) (h₁ : IsUnit t₁) (h₂ : IsUnit t₂) :
    ‖S k t₁ t₂‖ ≤ (10^8:ℝ) * (p:ℝ)^(5/2:ℝ) * (k.val.gcd p : ℝ) *
      ((t₁ - t₂).val.gcd p : ℝ) := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  have hg (n : ℕ) : 1 ≤ (n.gcd p : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right n (Fact.out : p.Prime).pos
  let x := Units.mk0 k hk
  change ‖S (x : ZMod p) (a : ZMod p) (b : ZMod p)‖ ≤ _
  rw [corr_eq_B]
  refine (hB _ _).trans ?_
  exact (le_mul_of_one_le_right (by positivity) (hg _)).trans
    (le_mul_of_one_le_right (by positivity) (hg _))

end Dwork.Tau
