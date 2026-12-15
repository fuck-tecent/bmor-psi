import Conjectures.Erdos.P398.FiberLocal
import Conjectures.Erdos.Oai14Beal.CyclicPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! The rational one-point specialization of openai/math's cyclic Global
inequality. Unlike Cyclic/FiberGlobal.lean, the choice of test slope and
whether to use an active flag depends on the prime. -/

namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real Finset
noncomputable section

lemma sum_award {n U V : ℕ} (du : U ∣ n.factorial) (dv : V ∣ n.factorial) :
    HasPrimeSum (fun p => award (U.factorization p.val) (V.factorization p.val))
      (total n U V) := by
  have vanish (p : ℕ) (hp : p.Prime) (hn : ¬ p ≤ n) :
      award (U.factorization p) (V.factorization p) = 0 := by
    have hu : ¬p ∣ U := fun h => hn (prime_le_of_dvd hp (h.trans du))
    have hv : ¬p ∣ V := fun h => hn (prime_le_of_dvd hp (h.trans dv))
    simp [award, Nat.factorization_eq_zero_of_not_dvd hu, Nat.factorization_eq_zero_of_not_dvd hv]
  constructor
  · have fin : {p : Nat.Primes | p.val ≤ n}.Finite :=
      (Set.finite_Iic n).preimage Subtype.val_injective.injOn
    apply fin.subset
    intro p hp
    by_contra bad
    exact hp (vanish p.val p.property bad)
  · let f := fun p : ℕ => award (U.factorization p) (V.factorization p) * log p
    refine (finsum_subtype_eq_finsum_cond (f := f) Nat.Prime).trans
      (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p ne
    rw [mem_filter, mem_range]
    refine ⟨fun hp => ⟨Nat.lt_succ_of_le ?_, hp⟩, And.right⟩
    by_contra bad
    exact ne (by simp only [f, vanish p hp bad, zero_mul])

lemma sum_loss :
    HasPrimeSum (fun p => six.loss p.val) six.totalLoss := by
  simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
    (HasPrimeSum.three.div_const 2).add HasPrimeSum.two


end
end Brocard.FiberCalc
