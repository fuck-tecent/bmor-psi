import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeDivisorIndices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NaturalPrimeSupportSieve

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/IndexedMultiplierWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem multiplierRatioProduct_indices {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (κ : ℕ → ℝ) (u : ℕ) :
    multiplierRatioProduct (Finset.univ.image p) κ u =
      ∏ i ∈ primeDivisorIndices p u, κ (p i) := by
  unfold multiplierRatioProduct primeDivisorIndices
  rw [Finset.prod_image]
  · rw [Finset.prod_filter]
  · exact fun _ _ _ _ h => coprime_prime_family_injective p hc h

theorem subsetSieveCoefficient_extension {n : ℕ} (p : Fin n → ℕ)
    (S : ∀ i, Finset (ZMod (p i))) (T I : Finset (Fin n)) (hTI : Disjoint T I) :
    subsetSieveCoefficient p S (T ∪ I) T =
      (∏ i ∈ T, (p i : ℝ)) * ∏ i ∈ I, ((p i : ℝ) / (S i).card - 1) := by
  have he : (T ∪ I) \ T = I := by
    ext i
    have hd : i ∈ T → i ∉ I := fun hi hiI => (Finset.disjoint_left.mp hTI) hi hiI
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  simp only [subsetSieveCoefficient, he]

theorem primeIndexExtension_product {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (T : Finset (Fin n)) {u : ℕ} (hu : Squarefree u)
    (hcover : ∀ q ∈ u.primeFactors, ∃ i, p i = q)
    (hcop : u.Coprime (∏ i ∈ T, p i)) :
    (∏ i ∈ T ∪ primeDivisorIndices p u, p i) = (∏ i ∈ T, p i) * u := by
  rw [Finset.prod_union (primeDivisorIndices_disjoint p T hcop (fun _ => Fact.out)),
    primeDivisorIndices_product p hc hu hcover]

theorem primeIndexExtension_injective {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (T : Finset (Fin n)) (D : Finset ℕ)
    (hsq : ∀ u ∈ D, Squarefree u)
    (hcover : ∀ u ∈ D, ∀ q ∈ u.primeFactors, ∃ i, p i = q)
    (hcop : ∀ u ∈ D, u.Coprime (∏ i ∈ T, p i)) :
    Set.InjOn (fun u => T ∪ primeDivisorIndices p u) D := by
  intro u hu v hv huv
  have he := congrArg (fun R : Finset (Fin n) => ∏ i ∈ R, p i) huv
  rw [primeIndexExtension_product p hc T (hsq u hu) (hcover u hu) (hcop u hu),
    primeIndexExtension_product p hc T (hsq v hv) (hcover v hv) (hcop v hv)] at he
  exact Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (fun i _ => (Fact.out : (p i).Prime).pos)) he

theorem primeIndexExtension_coefficient {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (κ : ℕ → ℝ)
    (hκ : ∀ i, κ (p i) = (p i : ℝ) / (S i).card - 1)
    (T : Finset (Fin n)) {u : ℕ} (hcop : u.Coprime (∏ i ∈ T, p i)) :
    subsetSieveCoefficient p S (T ∪ primeDivisorIndices p u) T =
      (∏ i ∈ T, (p i : ℝ)) * multiplierRatioProduct (Finset.univ.image p) κ u := by
  rw [subsetSieveCoefficient_extension p S T _
    (primeDivisorIndices_disjoint p T hcop (fun _ => Fact.out)),
    multiplierRatioProduct_indices p hc]
  simp only [hκ]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ConcreteExtensionWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def primeProductSubsets {n : ℕ} (p : Fin n → ℕ) (Q : ℕ) :
    Finset (Finset (Fin n)) := Finset.univ.filter (fun R => (∏ i ∈ R, p i) ≤ Q)

theorem concrete_extension_weight_lower {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (κ : ℕ → ℝ) (hκ : ∀ q ∈ Finset.univ.image p, 0 < κ q)
    (hκS : ∀ i, κ (p i) = (p i : ℝ) / (S i).card - 1)
    (Q : ℕ) (T : Finset (Fin n))
    (hcover : ∀ q, Nat.Prime q → q ≤ Q → ∃ i, p i = q)
    (B : ℝ) (hB : 0 < B)
    (hT : (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (hP : (∑ q ∈ Finset.univ.image p, |Real.log (κ q)| / q) ≤ B / 16) :
    ((∏ i ∈ T, p i : ℕ) : ℝ) * ((Q / (∏ i ∈ T, p i) : ℕ) : ℝ) / 8 * Real.exp (-B) ≤
      ∑ R ∈ primeProductSubsets p Q,
        if T ⊆ R then subsetSieveCoefficient p S R T else 0 := by
  let t := ∏ i ∈ T, p i
  let U := Q / t
  let P := Finset.univ.image p
  let D := (positiveMultipliers U).filter (fun u => Squarefree u ∧ u.Coprime t)
  have hTprod : (∏ q ∈ T.image p, q) = t := by
    rw [Finset.prod_image]
    exact fun _ _ _ _ h => coprime_prime_family_injective p hc h
  have hTprime : ∀ q ∈ T.image p, Nat.Prime q := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact Fact.out
  have hweighted := weighted_multiplier_supply U (T.image p) P κ hκ hTprime B hB hT hP
  rw [hTprod] at hweighted
  change (U : ℝ) / 8 * Real.exp (-B) ≤ ∑ u ∈ D, multiplierRatioProduct P κ u at hweighted
  have hsq (u) (hu : u ∈ D) : Squarefree u := (Finset.mem_filter.mp hu).2.1
  have hcop (u) (hu : u ∈ D) : u.Coprime t := (Finset.mem_filter.mp hu).2.2
  have hcov (u) (hu : u ∈ D) (q) (hq : q ∈ u.primeFactors) : ∃ i, p i = q := by
    apply hcover q (Nat.mem_primeFactors.mp hq).1
    have hqu : q ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq u hu).ne_zero)
      (Nat.mem_primeFactors.mp hq).2.1
    have huU : u ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
    exact hqu.trans (huU.trans (Nat.div_le_self Q t))
  have hinj := primeIndexExtension_injective p hc T D hsq hcov hcop
  have himage : D.image (fun u => T ∪ primeDivisorIndices p u) ⊆ primeProductSubsets p Q := by
    intro R hR
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hR
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [primeIndexExtension_product p hc T (hsq u hu) (hcov u hu) (hcop u hu)]
    have huU : u ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
    exact (Nat.mul_le_mul_left t huU).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self Q t)
  calc
    _ = (t : ℝ) * ((U : ℝ) / 8 * Real.exp (-B)) := by dsimp [t, U]; ring
    _ ≤ (t : ℝ) * ∑ u ∈ D, multiplierRatioProduct P κ u :=
      mul_le_mul_of_nonneg_left hweighted (Nat.cast_nonneg t)
    _ = ∑ R ∈ D.image (fun u => T ∪ primeDivisorIndices p u),
        if T ⊆ R then subsetSieveCoefficient p S R T else 0 := by
      rw [Finset.sum_image hinj]
      simp only [Finset.subset_union_left, ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [primeIndexExtension_coefficient p hc S κ hκS T (hcop u hu), Nat.cast_prod]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro R _ _
      split_ifs
      · exact subsetSieveCoefficient_nonneg p S R T (fun i _ => hS i)
      · exact le_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/ConcreteSubsetEnergyBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem floor_product_half_bound {Q t : ℕ} (ht : 0 < t) (htQ : t ≤ Q) :
    (Q : ℝ) / 2 ≤ (t : ℝ) * (Q / t : ℕ) := by
  have hU : 1 ≤ Q / t := (Nat.le_div_iff_mul_le ht).mpr (by simpa using htQ)
  have hmod := Nat.mod_lt Q ht
  have hid := Nat.mod_add_div Q t
  have htU := Nat.mul_le_mul_left t hU
  have hQ : Q ≤ 2 * (t * (Q / t)) := by nlinarith
  have hQr : (Q : ℝ) ≤ 2 * ((t : ℝ) * (Q / t : ℕ)) := by exact_mod_cast hQ
  linarith


theorem concrete_subset_energy_budget (ls : PublishedAdditiveLargeSieve)
    {n M Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (κ : ℕ → ℝ) (hκ : ∀ q ∈ Finset.univ.image p, 0 < κ q)
    (hκS : ∀ i, κ (p i) = (p i : ℝ) / (S i).card - 1)
    (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (hcover : ∀ q, Nat.Prime q → q ≤ Q → ∃ i, p i = q)
    (A : Finset (Fin M)) (hA : A.Nonempty) (J : ℤ)
    (ha : ∀ x ∈ A, ∀ i, ((J + (x.val : ℤ) : ℤ) : ZMod (p i)) ∈ S i)
    (F : Finset (Finset (Fin n)))
    (hprod : ∀ T ∈ F, (∏ i ∈ T, p i) ≤ Q)
    (hsmall : ∀ T ∈ F, (∑ q ∈ T.image p, (q : ℝ)⁻¹) ≤ 1 / 16)
    (B : ℝ) (hB : 0 < B)
    (hP : (∑ q ∈ Finset.univ.image p, |Real.log (κ q)| / q) ≤ B / 16) :
    ((Q : ℝ) / 16 * Real.exp (-B)) *
      (∑ T ∈ F, centeredSubsetEnergy p S T A
        (fun x i => ((J + (x.val : ℤ) : ℤ) : ZMod (p i)))) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  apply prime_subset_energy_budget ls p hc S hS F (primeProductSubsets p Q)
    hQ hM A hA J
  · intro R hR
    exact (Finset.mem_filter.mp hR).2
  · intro R _ x hx i _
    exact ha x hx i
  · intro T hT
    have ht : 0 < ∏ i ∈ T, p i :=
      Finset.prod_pos (fun i _ => (Fact.out : (p i).Prime).pos)
    have hhalf := floor_product_half_bound ht (hprod T hT)
    have hw := concrete_extension_weight_lower p hc S hS κ hκ hκS Q T hcover B hB
      (hsmall T hT) hP
    apply le_trans _ hw
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith

end Ostmann

end OAI

end
