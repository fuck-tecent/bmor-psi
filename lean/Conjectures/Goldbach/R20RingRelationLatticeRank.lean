import Conjectures.Goldbach.R20RingRelationLatticeRank.Part126
import Main

theorem Conjectures.Goldbach.R20RingRelationLatticeRank : by
    classical
    exact ∀ (m : ℕ), 5 ≤ m →
      Module.rank ℤ
        (Submodule.span ℤ
          {v : ℕ → ℤ | ∃ p q p' q' : ℕ,
            p ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            q ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            p' ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            q' ∈ (Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r) ∧
            p + q = p' + q' ∧
            v = Pi.single p 1 + Pi.single q 1 - Pi.single p' 1 - Pi.single q' 1}) =
        (((Finset.Icc 3 m).filter (fun r => r.Prime ∧ Odd r)).card - 2 : ℕ) :=
  PrimeRelations.SignedBridge.Moment.Terminal.rank_everywhere LFunction_ne_zero_of_half_lt_re
