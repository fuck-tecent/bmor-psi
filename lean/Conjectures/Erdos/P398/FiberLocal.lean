import Conjectures.Erdos.P398.TestSlope
import Conjectures.Erdos.P398.PassiveJet
import Conjectures.Erdos.P398.Sharp
import Conjectures.Erdos.Oai14Beal.CyclicPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Variant of the local calculation in openai/math,
lean/OAI/NumberTheory/Beal/Cyclic/{FiberLocal,Rational}.lean (Apache-2.0).
Crucial change: choose a different admissible slope at each prime,
and use a passive square-root certificate at small nonzero valuations. -/

namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section

variable {p : Nat.Primes} {r : PadicAlgCl p.val}

lemma local_award {X : ℤ} {U V : ℕ} (hu : 0 < U) (hv : 0 < V)
    (ex : X.natAbs = U) (et : (X-1).natAbs = V)
    (hr : r^2 = (X : PadicAlgCl p.val)) :
    ∃ a b, six.s.Local p six.q r a ∧ six.s.Local p six.q (-r) b ∧
      2 * (award (U.factorization p.val) (V.factorization p.val) - six.loss p.val)
      ≤ a + b := by
  have hx := integer_jet (p := p) X hu ex
  by_cases ht : V.factorization p.val < 3
  · exact ⟨_, _, inactive_pair hx hr ht, inactive_pair hx (by rwa [neg_sq]) ht,
      (two_mul _).le⟩
  have he := integer_jet (p := p) (X-1) hv et
  rw [Int.cast_sub, Int.cast_one] at he
  have z : U.factorization p.val = 0 := by
    by_contra ne
    have pos : (0:ℝ) < U.factorization p.val :=
      by exact_mod_cast Nat.pos_of_ne_zero ne
    have e := hx.val.sub_of_ne VExact.one pos.ne'
    rw [min_eq_right pos.le] at e
    have h0 := he.val.unique e
    exact ht (by have : V.factorization p.val = 0 := by exact_mod_cast h0
                 omega)
  rw [z, Nat.cast_zero] at hx
  rw [z]
  obtain ⟨M,j,valid,lo,net⟩ := slope _ (le_of_not_gt ht)
  have inp : six.Input M j (X : PadicAlgCl p.val) 1
      (award 0 (V.factorization p.val)) := by
    refine .mk (tax := 0) ⟨le_rfl, hx, ?_⟩
      ⟨le_rfl, JExact.one.mono (by norm_num), ?_⟩
      (min_self _) he (.inr lo) le_rfl (by simpa using net)
    · simpa using (JBound.intCast X).exact hx.val
    · simpa using (JExact.one (p := p.val))
  exact inp.gain valid (r := r) (by simpa [k] using hr)

end
end Brocard.FiberCalc
