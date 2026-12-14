import Conjectures.Goldbach.F2tExp2CorrChar2Chowla.Part29c1GoodSetsAndPackingFq

-- The shifted counting theorem is due to CappuChira, MIT License, as
-- identified in the accepted Part29c1GoodSetsAndPackingFq module.

open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part29c1

private theorem asSubtypeCard {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    ((Finset.univ : Finset A).filter P).card = Nat.card {x : A // P x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem Conjectures.Goldbach.PortCharTwoShiftedPrimeDegreeBandDensity : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d a b : ℕ) (v : Polynomial K),
      v.natDegree < d → 1 ≤ a →
        let q : ℝ := (Fintype.card K : ℝ)
        let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
        let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
        (Nat.card {f : M // ∃ P ∈ support (f.1 + v), a ≤ P.natDegree ∧ P.natDegree ≤ b} : ℝ) /
          q ^ d ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ)) := by
  classical
  intro K _ _ _ d a b v hv ha q M support
  let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have h := card_monicDegK_exists_prime_band_le (b := b) hv ha
  rw [asSubtypeCard] at h
  exact h
