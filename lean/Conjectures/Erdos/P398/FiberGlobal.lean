import Conjectures.Erdos.P398.PrimeSums
import Conjectures.Erdos.P398.Orbit
import Conjectures.Erdos.P398.Contribution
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

/-- Exact signed-point consequence of the upstream global comparison. -/
theorem signed_of_global (global : Global Shape.Local) : SignedBound := by
  intro n U V X ex et hu hv du dv big
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := six.s.exists_root Qbar
  obtain ⟨R,rp,rm,hi,stable,avoid⟩ := orbit (ex.symm ▸ hu) hz w
  have lo := Finset.card_pos.mpr (show R.Nonempty from ⟨z,rp⟩)
  let a : Bool → Qbar := fun i => bif i then z else -z
  have a_sq (i : Bool) : a i ^ 2 = (X : Qbar) := by cases i <;> simp [a, hz]
  have a_in (i : Bool) : a i / 1 ∈ R := by
    cases i <;> simp [a, rp, rm]
  have net := (sum_award du dv).sub sum_loss
  let A : ℝ := 1/3 * log U + 1
  have cap : 9 + primeSum (fun _ => 0) ≤ A := by
    rw [HasPrimeSum.zero.eq]
    unfold A
    linarith
  have top (i : Bool) (σ : Qbar →+* ℂ) :
      log (‖σ (a i)‖ ^ ((2:ℝ)/six.s.n) + ‖σ (1:Qbar)‖ ^ ((2:ℝ)/six.s.n)) ≤ A := by
    have eq : σ (a i) ^ 2 = (X : ℂ) := by rw [← map_pow, a_sq, map_intCast]
    simpa [s, Shape.n, A] using at_infinity hu ex eq
  have cost := count_cost _ lo hi
  suffices total n U V - six.totalLoss ≤
      A + six.s.delta + max 0 (log ((six.s.n : ℝ) * R.card / 2) + budget six.q) by
    unfold A at this
    linarith only [this, cost]
  rw [← net.eq]
  refine global six.s w R a (fun _ => 1) six.q A _ _ hw stable avoid a_in
    six.one_lt_q net.fin HasPrimeSum.zero.fin top ?_ cap
  intro p σ
  have eq : σ z ^ 2 = (X : PadicAlgCl p.val) := by rw [← map_pow, hz, map_intCast]
  have ne : X ≠ 0 := by omega
  obtain ⟨u,v,pu,pv,b⟩ := local_award (p := p) (by omega : 0 < U) hv ex et eq
  refine ⟨fun i => bif i then u else v, ?_, ?_⟩
  · intro i
    rw [map_one, div_one]
    refine ⟨?_, le_of_eq (min_zero p (r := σ (a i)) ne
      (by rw [← map_pow, a_sq, map_intCast]))⟩
    cases i
    · simpa [a] using pv
    · simpa [a] using pu
  · have mn (i : Bool) : six.s.padMin (σ (a i)) (σ (1:Qbar)) = 0 := by
      rw [map_one]
      exact min_zero p ne (by rw [← map_pow, a_sq, map_intCast])
    simp only [mn, add_zero, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
    exact b

end
end Brocard.FiberCalc
