import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Quantitative
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.RankOne
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerBound
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchUpper
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Balanced
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APHigh
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis
import Main

/-!
Use the verified ERH and the four separate estimates from gfhdhytghd's
sieve in HeathBrownArtinFixedBaseLimsup under Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
The exceptional set is now bounded for one fixed base by working
in pure fields of prime degree and comparing with the rational field.
-/

theorem HBFixed.input_from_sieve : HBFixed.Input :=
  ⟨HBFixedSieve.lower_bound LFunction_eq_zero_re HBFixedSieve.high_estimate,
   HBFixedSieve.switch_upper LFunction_eq_zero_re, HBFixedSieve.balanced_small,
   fun {_} hp hd ε he => HBFixedSieve.rank_one hp hd ε he⟩

theorem HBFixed.base_two_count :
    ∀ᶠ X : ℕ in Filter.atTop, (1/350:ℝ) * (X:ℝ) / (Real.log X)^2 ≤
      ((HBFixed.baseTwo X).card:ℝ) :=
  HBFixed.two_of_estimates HBFixed.input_from_sieve
    Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis

theorem Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot : (letI := Classical.propDecidable;
∃ a : ℕ, (a = 2 ∨ a = 3 ∨ a = 5) ∧
  ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
    ((((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
      orderOf (a : ZMod p) = p - 1)).card : ℝ) ≥ c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp HBFixed.base_two_count
  refine ⟨2, Or.inl rfl, 1/350, by norm_num, max 3 N, le_max_left _ _, ?_⟩
  intro X hX
  refine (hN X ((le_max_right _ _).trans hX)).trans (Nat.cast_le.mpr
    (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hi,hp,_,hh⟩ := Finset.mem_filter.mp hp
  exact (@Finset.mem_filter ℕ (fun r => Nat.Prime r ∧ orderOf (2 : ZMod r) = r - 1)
    (fun _ => Classical.propDecidable _) (Finset.Icc 2 X) p).mpr ⟨hi,hp,hh⟩
