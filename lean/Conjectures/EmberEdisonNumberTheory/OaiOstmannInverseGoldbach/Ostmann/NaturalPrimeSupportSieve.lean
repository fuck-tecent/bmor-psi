import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/SubsetReducedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem unitRamanujanKernel_subset {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (R : Finset (Fin n)) [NeZero (∏ i ∈ R, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (z : ℤ) :
    unitRamanujanKernel (∏ i ∈ R, p i) (z : ZMod (∏ i ∈ R, p i)) =
      ∏ i ∈ R, ∑ h ∈ Finset.univ.erase (0 : ZMod (p i)),
        ZMod.stdAddChar (h * (z : ZMod (p i))) := by
  let : NeZero (∏ i : R, p i) := ⟨by
    rw [Finset.prod_coe_sort]
    exact NeZero.ne _⟩
  have hcR : Pairwise (fun i j : R => (p i).Coprime (p j)) := by
    intro i j hij
    exact hc (fun he => hij (Subtype.ext he))
  have hh := unitRamanujanKernel_product (fun i : R => p i) hcR z
  simp_rw [unitRamanujanKernel_prime] at hh
  have hq := Finset.prod_coe_sort R p
  have hr := Finset.prod_coe_sort R (fun i =>
    ∑ h ∈ Finset.univ.erase (0 : ZMod (p i)), ZMod.stdAddChar (h * (z : ZMod (p i))))
  rw [unitRamanujanKernel_int_congr hq z, hr] at hh
  exact hh

noncomputable def subsetSieveCoefficient {n : ℕ} (p : Fin n → ℕ)
    (S : ∀ i, Finset (ZMod (p i))) (R T : Finset (Fin n)) : ℝ :=
  (∏ i ∈ T, (p i : ℝ)) * (∏ i ∈ R \ T, ((p i : ℝ) / (S i).card - 1))

theorem subsetSieveCoefficient_nonneg {n : ℕ} (p : Fin n → ℕ)
    [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (R T : Finset (Fin n))
    (hS : ∀ i ∈ R, (S i).Nonempty) :
    0 ≤ subsetSieveCoefficient p S R T := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
  · apply Finset.prod_nonneg
    intro i hi
    have hcard : (0 : ℝ) < (S i).card := by
      exact_mod_cast Finset.card_pos.mpr (hS i (Finset.mem_sdiff.mp hi).1)
    have hle : ((S i).card : ℝ) ≤ p i := by
      exact_mod_cast (Finset.card_le_univ (S i)).trans_eq (ZMod.card (p i))
    exact sub_nonneg.mpr ((le_div_iff₀ hcard).mpr (by simpa using hle))

theorem subset_reduced_energy_expansion {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (S : ∀ i, Finset (ZMod (p i)))
    (R : Finset (Fin n)) [NeZero (∏ i ∈ R, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) {ι : Type*}
    (A : Finset ι) (a : ι → ℤ)
    (ha : ∀ x ∈ A, ∀ i ∈ R, (a x : ZMod (p i)) ∈ S i) :
    unitFrequencyEnergy A (fun x => (a x : ZMod (∏ i ∈ R, p i))) =
      ∑ T ∈ R.powerset, subsetSieveCoefficient p S R T *
        centeredSubsetEnergy p S T A (fun x i => (a x : ZMod (p i))) := by
  apply Complex.ofReal_injective
  rw [unitFrequencyEnergy_kernel]
  have hk (x y : ι) :
      unitRamanujanKernel (∏ i ∈ R, p i)
          ((a x : ZMod (∏ i ∈ R, p i)) - (a y : ZMod (∏ i ∈ R, p i))) =
        ∏ i ∈ R, ∑ h ∈ Finset.univ.erase (0 : ZMod (p i)),
          ZMod.stdAddChar (h * ((a x : ZMod (p i)) - (a y : ZMod (p i)))) := by
    simpa only [Int.cast_sub] using unitRamanujanKernel_subset p R hc (a x - a y)
  simp_rw [hk]
  rw [tensorRamanujan_energy_expansion p S R A (fun x i => (a x : ZMod (p i))) ha]
  simp only [subsetSieveCoefficient, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one, mul_assoc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSubsetSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem prime_subset_product_dvd_iff {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (R : Finset (Fin n)) (i : Fin n) : (p i ∣ ∏ j ∈ R, p j) ↔ i ∈ R := by
  rw [(Fact.out : (p i).Prime).prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨j, hj, hd⟩
    by_cases hij : i = j
    · simpa only [hij] using hj
    · exact ((Fact.out : (p i).Prime).coprime_iff_not_dvd.mp (hc hij) hd).elim
  · intro hi
    exact ⟨i, hi, dvd_rfl⟩

theorem prime_subset_product_injective {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    Function.Injective (fun R : Finset (Fin n) => ∏ i ∈ R, p i) := by
  intro R T h
  ext i
  rw [← prime_subset_product_dvd_iff p hc R i,
    ← prime_subset_product_dvd_iff p hc T i]
  exact Iff.of_eq (congrArg (fun q => p i ∣ q) h)


theorem prime_subset_sieve_bound (ls : PublishedAdditiveLargeSieve)
    {n M Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (G : Finset (Finset (Fin n)))
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (A : Finset (Fin M)) (hA : A.Nonempty) (J : ℤ)
    (hprod : ∀ R ∈ G, (∏ i ∈ R, p i) ≤ Q)
    (ha : ∀ R ∈ G, ∀ x ∈ A, ∀ i ∈ R, ((J + (x.val : ℤ) : ℤ) : ZMod (p i)) ∈ S i) :
    (∑ R ∈ G, ∑ T ∈ R.powerset, subsetSieveCoefficient p S R T *
      centeredSubsetEnergy p S T A (fun x i => ((J + (x.val : ℤ) : ℤ) : ZMod (p i)))) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  have hpos (R : Finset (Fin n)) : 0 < ∏ i ∈ R, p i :=
    Finset.prod_pos (fun i _ => (Fact.out : (p i).Prime).pos)
  have he (R) (hR : R ∈ G) :
      (∑ T ∈ R.powerset, subsetSieveCoefficient p S R T *
        centeredSubsetEnergy p S T A (fun x i => ((J + (x.val : ℤ) : ℤ) : ZMod (p i)))) =
      intervalSetReducedEnergy A J (∏ i ∈ R, p i) := by
    let : NeZero (∏ i ∈ R, p i) := ⟨(hpos R).ne'⟩
    rw [intervalSetReducedEnergy_eq_unitFrequencyEnergy]
    exact (subset_reduced_energy_expansion p S R hc A
      (fun x => J + (x.val : ℤ)) (ha R hR)).symm
  calc
    _ = ∑ R ∈ G, intervalSetReducedEnergy A J (∏ i ∈ R, p i) :=
      Finset.sum_congr rfl he
    _ = ∑ q ∈ G.image (fun R => ∏ i ∈ R, p i), intervalSetReducedEnergy A J q := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => prime_subset_product_injective p hc h
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, intervalSetReducedEnergy A J q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_Icc.mpr ⟨hpos R, hprod R hR⟩
      · intro q _ _
        exact intervalSetReducedEnergy_nonneg A J q
    _ ≤ _ := additiveSieve_probability_bound ls hM hQ A hA J

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/SubsetEnergyAmplification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem subset_energy_amplification {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (F G : Finset (Finset (Fin n))) (E : Finset (Fin n) → ℝ)
    (hE : ∀ T, 0 ≤ E T) (α C : ℝ)
    (hweight : ∀ T ∈ F, α ≤ ∑ R ∈ G,
      if T ⊆ R then subsetSieveCoefficient p S R T else 0)
    (hsieve : (∑ R ∈ G, ∑ T ∈ R.powerset, subsetSieveCoefficient p S R T * E T) ≤ C) :
    α * (∑ T ∈ F, E T) ≤ C := by
  have hsmall (R : Finset (Fin n)) :
      (∑ T ∈ F, if T ⊆ R then subsetSieveCoefficient p S R T * E T else 0) ≤
        ∑ T ∈ R.powerset, subsetSieveCoefficient p S R T * E T := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hT).2
    · intro T _ _
      exact mul_nonneg (subsetSieveCoefficient_nonneg p S R T (fun i _ => hS i)) (hE T)
  calc
    _ = ∑ T ∈ F, α * E T := Finset.mul_sum ..
    _ ≤ ∑ T ∈ F, (∑ R ∈ G,
        if T ⊆ R then subsetSieveCoefficient p S R T else 0) * E T := by
      apply Finset.sum_le_sum
      intro T hT
      exact mul_le_mul_of_nonneg_right (hweight T hT) (hE T)
    _ = ∑ R ∈ G, ∑ T ∈ F,
        if T ⊆ R then subsetSieveCoefficient p S R T * E T else 0 := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      exact Finset.sum_comm
    _ ≤ ∑ R ∈ G, ∑ T ∈ R.powerset, subsetSieveCoefficient p S R T * E T :=
      Finset.sum_le_sum (fun R _ => hsmall R)
    _ ≤ C := hsieve


theorem prime_subset_energy_budget (ls : PublishedAdditiveLargeSieve)
    {n M Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (F G : Finset (Finset (Fin n)))
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (A : Finset (Fin M)) (hA : A.Nonempty) (J : ℤ)
    (hprod : ∀ R ∈ G, (∏ i ∈ R, p i) ≤ Q)
    (ha : ∀ R ∈ G, ∀ x ∈ A, ∀ i ∈ R, ((J + (x.val : ℤ) : ℤ) : ZMod (p i)) ∈ S i)
    (α : ℝ) (hweight : ∀ T ∈ F, α ≤ ∑ R ∈ G,
      if T ⊆ R then subsetSieveCoefficient p S R T else 0) :
    α * (∑ T ∈ F, centeredSubsetEnergy p S T A
      (fun x i => ((J + (x.val : ℤ) : ℤ) : ZMod (p i)))) ≤
        ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  exact subset_energy_amplification p S hS F G _
    (fun T => centeredSubsetEnergy_nonneg p S T A _) α _ hweight
      (prime_subset_sieve_bound ls p hc S G hQ hM A hA J hprod ha)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/CollisionPrimeCellBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def collisionExceptionalPrimes (P : Finset ℕ)
    (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ) : Finset ℕ :=
  P.filter (fun p => 1 / 4 < (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p))

theorem collisionExceptionalPrimes_log_mass (P : Finset ℕ)
    (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ) (E : ℝ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card ≤ p)
    (hbudget : (∑ p ∈ P, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ E) :
    (∑ p ∈ collisionExceptionalPrimes P S T μ ν, Real.log (p : ℝ) / p) ≤ 4 * E := by
  have h := weighted_cost_exception_bound P (fun p => Real.log (p : ℝ) / p)
    (fun p => (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p)) (1 / 4)
    (fun p hp => div_nonneg (Real.log_nonneg (by exact_mod_cast (hprime p hp).one_le))
      (Nat.cast_nonneg _))
    (fun p hp => mul_nonneg (Nat.cast_nonneg _)
      (collisionDefect_nonneg _ _ _ _ (hS p hp) (hT p hp) (hcard p hp)))
  have heq : (∑ p ∈ P, Real.log (p : ℝ) / p *
      ((p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p))) =
      ∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
    field_simp
  rw [heq] at h
  change (1 / 4 : ℝ) * (∑ p ∈ collisionExceptionalPrimes P S T μ ν,
    Real.log (p : ℝ) / p) ≤ _ at h
  linarith

theorem collision_bad_cell_count (P I : Finset ℕ)
    (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ) (E : ℝ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card ≤ p)
    (hbudget : (∑ p ∈ P, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ E) :
    ((badPrimeLogCells I (collisionExceptionalPrimes P S T μ ν)).card : ℝ) ≤ 64 * E := by
  have hm := collisionExceptionalPrimes_log_mass P S T μ ν E hprime hS hT hcard hbudget
  have hc := badPrimeLogCells_card I (collisionExceptionalPrimes P S T μ ν)
    (fun p hp => hprime p (Finset.mem_filter.mp hp).1)
  linarith

theorem collision_retained_prime_balanced (P : Finset ℕ)
    (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card = p)
    (p : ℕ) (hp : p ∈ P \ collisionExceptionalPrimes P S T μ ν) :
    (p : ℝ) / 3 ≤ (S p).card ∧ ((S p).card : ℝ) ≤ 2 * p / 3 := by
  obtain ⟨hpP, hpnot⟩ := Finset.mem_sdiff.mp hp
  have hsmall : (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) ≤ 1 / 4 := by
    by_contra! hh
    exact hpnot (Finset.mem_filter.mpr ⟨hpP, hh⟩)
  exact small_defect_balances_supports p (S p) (T p) (μ p) (ν p)
    (hS p hpP) (hT p hpP) (hcard p hpP) hsmall

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSubsetMainTerm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem prime_subset_main_term (ls : PublishedAdditiveLargeSieve)
    {n M Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (G : Finset (Finset (Fin n))) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (A : Finset (Fin M)) (hA : A.Nonempty) (J : ℤ)
    (hprod : ∀ R ∈ G, (∏ i ∈ R, p i) ≤ Q)
    (ha : ∀ R ∈ G, ∀ x ∈ A, ∀ i ∈ R, ((J + (x.val : ℤ) : ℤ) : ZMod (p i)) ∈ S i) :
    (∑ R ∈ G, ∏ i ∈ R, ((p i : ℝ) / (S i).card - 1)) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  apply le_trans _ (prime_subset_sieve_bound ls p hc S G hQ hM A hA J hprod ha)
  apply Finset.sum_le_sum
  intro R hR
  have hnonneg (T : Finset (Fin n)) (_hT : T ∈ R.powerset) :
      0 ≤ subsetSieveCoefficient p S R T *
        centeredSubsetEnergy p S T A (fun x i => ((J + (x.val : ℤ) : ℤ) : ZMod (p i))) :=
    mul_nonneg (subsetSieveCoefficient_nonneg p S R T (fun i _ => hS i))
      (centeredSubsetEnergy_nonneg p S T A _)
  have h := Finset.single_le_sum hnonneg (show ∅ ∈ R.powerset by simp)
  rw [centeredSubsetEnergy_empty p S A hA, mul_one] at h
  simpa only [subsetSieveCoefficient, Finset.prod_empty, one_mul, Finset.sdiff_empty] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSetSupportSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem prime_set_support_sieve {M Q : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (S : ∀ p : ℕ, Finset (ZMod p))
    (hS : ∀ p ∈ P, (S p).Nonempty) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (A : Finset (Fin M)) (hA : A.Nonempty) (J : ℤ)
    (ha : ∀ x ∈ A, ∀ p ∈ P, ((J + (x.val : ℤ) : ℤ) : ZMod p) ∈ S p) :
    (∑ U ∈ boundedSieveSubsets P Q, ∏ p ∈ U, ((p : ℝ) / (S p).card - 1)) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / A.card := by
  let e : Fin P.card ≃ P := by
    simpa only [Fintype.card_coe] using (Fintype.equivFin P).symm
  let p : Fin P.card → ℕ := fun i => (e i).val
  have hinj : Function.Injective p := fun i j hij => e.injective (Subtype.ext hij)
  have hmem (i : Fin P.card) : p i ∈ P := (e i).property
  have hcover : ∀ q ∈ P, ∃ i : Fin P.card, p i = q := by
    intro q hq
    refine ⟨e.symm ⟨q, hq⟩, ?_⟩
    simp only [p, Equiv.apply_symm_apply]
  let : ∀ i, Fact (p i).Prime := fun i => ⟨hP _ (hmem i)⟩
  have hc : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hP _ (hmem i)) (hP _ (hmem j))).mpr
      (fun he => hij (hinj he))
  let G := (Finset.univ : Finset (Fin P.card)).powerset.filter
    (fun R => (∏ i ∈ R, p i) ≤ Q)
  have hGprod : ∀ R ∈ G, (∏ i ∈ R, p i) ≤ Q := fun _ hR => (Finset.mem_filter.mp hR).2
  have hbound := prime_subset_main_term publishedAdditiveLargeSieve p hc (fun i => S (p i))
    (fun i => hS _ (hmem i)) G hQ hM A hA J hGprod
    (fun _ _ x hx i _ => ha x hx (p i) (hmem i))
  have hsum : (∑ R ∈ G, ∏ i ∈ R, ((p i : ℝ) / (S (p i)).card - 1)) =
      ∑ U ∈ boundedSieveSubsets P Q, ∏ q ∈ U, ((q : ℝ) / (S q).card - 1) := by
    apply Finset.sum_bij (fun R _ => R.image p)
    · intro R hR
      have hprod : (∏ q ∈ R.image p, q) = ∏ i ∈ R, p i := by
        rw [Finset.prod_image]; exact fun _ _ _ _ he => hinj he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact hmem i
      · rw [hprod]
        exact hGprod R hR
    · intro R _ T _ he
      exact Finset.image_injective hinj he
    · intro U hU
      have hUP := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      let R := (Finset.univ : Finset (Fin P.card)).filter fun i => p i ∈ U
      have himage : R.image p = U := by
        ext q
        constructor
        · intro hq
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
          exact (Finset.mem_filter.mp hi).2
        · intro hq
          obtain ⟨i, hi⟩ := hcover q (hUP hq)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa only [hi] using hq⟩, hi⟩
      refine ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, himage⟩
      have he : (∏ q ∈ U, q) = ∏ i ∈ R, p i := by
        rw [← himage, Finset.prod_image]; exact fun _ _ _ _ hij => hinj hij
      rw [← he]
      exact (Finset.mem_filter.mp hU).2
    · intro R _
      rw [Finset.prod_image]; exact fun _ _ _ _ he => hinj he
  rwa [hsum] at hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSupportEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem unitFrequencyEnergy_int_congr {q r : ℕ} [NeZero q] [NeZero r]
    (h : q = r) {ι : Type*} (A : Finset ι) (a : ι → ℤ) :
    unitFrequencyEnergy A (fun x => (a x : ZMod q)) =
      unitFrequencyEnergy A (fun x => (a x : ZMod r)) := by
  subst r
  rfl

 theorem prime_support_energy_lower {ι : Type*} (p : ℕ) [Fact p.Prime]
    (A : Finset ι) (hA : A.Nonempty) (a : ι → ℤ)
    (S : Finset (ZMod p)) (hS : S.Nonempty)
    (ha : ∀ x ∈ A, (a x : ZMod p) ∈ S) :
    (p : ℝ) / S.card - 1 ≤ unitFrequencyEnergy A (fun x => (a x : ZMod p)) := by
  let ps : Fin 1 → ℕ := fun _ => p
  let ss : ∀ i, Finset (ZMod (ps i)) := fun _ => S
  let R : Finset (Fin 1) := {0}
  have hc : Pairwise (fun i j => (ps i).Coprime (ps j)) := by
    intro i j hij
    have he : i = j := Subsingleton.elim i j
    exact (hij he).elim
  have hprod : ∏ i ∈ R, ps i = p := by simp [R, ps]
  let : NeZero (∏ i ∈ R, ps i) := ⟨by rw [hprod]; exact (Fact.out : p.Prime).ne_zero⟩
  have hpa : ∀ x ∈ A, ∀ i ∈ R, (a x : ZMod (ps i)) ∈ ss i := by
    intro x hx i _
    exact ha x hx
  have he := subset_reduced_energy_expansion ps ss R hc A a hpa
  have hnonneg (T : Finset (Fin 1)) (hT : T ∈ R.powerset) :
      0 ≤ subsetSieveCoefficient ps ss R T *
        centeredSubsetEnergy ps ss T A (fun x i => (a x : ZMod (ps i))) := by
    apply mul_nonneg
    · exact subsetSieveCoefficient_nonneg ps ss R T (fun _ _ => hS)
    · exact centeredSubsetEnergy_nonneg ps ss T A _
  have hle := Finset.single_le_sum hnonneg (show ∅ ∈ R.powerset by simp)
  rw [centeredSubsetEnergy_empty ps ss A hA, mul_one] at hle
  have hcoeff : subsetSieveCoefficient ps ss R ∅ = (p : ℝ) / S.card - 1 := by
    simp [subsetSieveCoefficient, R, ps, ss]
  rw [hcoeff, ← he] at hle
  rw [unitFrequencyEnergy_int_congr hprod A a] at hle
  exact hle

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSupportSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem full_support_prime_energy {M : ℕ} (B : Set ℕ) (U : Finset (Fin M))
    (hU : U.Nonempty) (p : ℕ) [Fact p.Prime]
    (havoid : ∀ a ∈ U, (a.val : ZMod p) ∉ negativeOccupiedResidues B p) :
    ((occupiedResidues B p).card : ℝ) / p ≤ intervalSetReducedEnergy U 0 p := by
  have hmem : ∀ a ∈ U, ((a.val : ℤ) : ZMod p) ∈ allowedSummandResidues B p := by
    intro a ha
    simpa only [allowedSummandResidues, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Int.cast_natCast] using havoid a ha
  have hS : (allowedSummandResidues B p).Nonempty := by
    obtain ⟨a, ha⟩ := hU
    exact ⟨_, hmem a ha⟩
  have hlower := prime_support_energy_lower p U hU (fun a => (a.val : ℤ))
    (allowedSummandResidues B p) hS hmem
  have h := (occupied_to_allowed_ratio B p hS).trans hlower
  simpa only [intervalSetReducedEnergy_eq_unitFrequencyEnergy, zero_add] using h

 theorem full_support_prime_sieve {M Q : ℕ} (B : Set ℕ) (U : Finset (Fin M))
    (hU : U.Nonempty) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : ∀ p ∈ P, p ≤ Q)
    (havoid : ∀ p ∈ P, ∀ a ∈ U, (a.val : ZMod p) ∉ negativeOccupiedResidues B p) :
    (∑ p ∈ P, ((occupiedResidues B p).card : ℝ) / p) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) / U.card := by
  calc
    _ ≤ ∑ p ∈ P, intervalSetReducedEnergy U 0 p := by
      apply Finset.sum_le_sum
      intro p hp
      let : Fact p.Prime := ⟨hP p hp⟩
      exact full_support_prime_energy B U hU p (havoid p hp)
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, intervalSetReducedEnergy U 0 q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_Icc.mpr ⟨(hP p hp).one_le, hPQ p hp⟩
      · intro q _ _
        exact intervalSetReducedEnergy_nonneg U 0 q
    _ ≤ _ := additiveSieve_probability_bound publishedAdditiveLargeSieve hM hQ U hU 0

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/NaturalPrimeSupportSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def naturalIntervalSet (S : Finset ℕ) (N : ℕ) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun a => a.val ∈ S

 theorem mem_naturalIntervalSet {S : Finset ℕ} {N : ℕ} {a : Fin (N + 1)} :
    a ∈ naturalIntervalSet S N ↔ a.val ∈ S := by simp [naturalIntervalSet]

 theorem naturalIntervalSet_card (S : Finset ℕ) (N : ℕ) (hS : ∀ a ∈ S, a ≤ N) :
    (naturalIntervalSet S N).card = S.card := by
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_naturalIntervalSet.mp ha
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro a ha
    exact ⟨⟨a, by have := hS a ha; omega⟩, mem_naturalIntervalSet.mpr ha, rfl⟩

 theorem natural_full_support_prime_sieve (B : Set ℕ) (S P : Finset ℕ)
    (N Q : ℕ) (hS : S.Nonempty) (hbound : ∀ a ∈ S, a ≤ N) (hQ : 1 ≤ Q)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : ∀ p ∈ P, p ≤ Q)
    (havoid : ∀ p ∈ P, ∀ a ∈ S, (a : ZMod p) ∉ negativeOccupiedResidues B p) :
    (∑ p ∈ P, ((occupiedResidues B p).card : ℝ) / p) ≤
      (((N + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / S.card := by
  have hcard := naturalIntervalSet_card S N hbound
  have hU : (naturalIntervalSet S N).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact hS.card_pos
  have h := full_support_prime_sieve B (naturalIntervalSet S N) hU (by omega) hQ P hP hPQ
    (fun p hp a ha => havoid p hp a.val (mem_naturalIntervalSet.mp ha))
  simpa only [hcard] using h

 theorem EventuallyPrimeSumset.tail_full_support_prime_sieve {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N₀ : ℕ, ∀ X Q : ℕ, ∀ P : Finset ℕ, 1 ≤ Q →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ Q) →
      (summandTail A (N₀ + Q) X).Nonempty →
      (∑ p ∈ P, ((occupiedResidues B p).card : ℝ) / p) ≤
        (((X + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / (summandTail A (N₀ + Q) X).card := by
  obtain ⟨N₀, hN⟩ := h.full_residue_avoidance
  refine ⟨N₀, ?_⟩
  intro X Q P hQ hP hPQ hU
  refine natural_full_support_prime_sieve B (summandTail A (N₀ + Q) X) P X Q hU ?_ hQ hP hPQ ?_
  · intro a ha
    exact (mem_summandTail A (N₀ + Q) X a).mp ha |>.2.2
  · intro p hp a ha
    obtain ⟨haA, hlarge, _⟩ := (mem_summandTail A (N₀ + Q) X a).mp ha
    exact hN p (hP p hp) a haA (by have := hPQ p hp; omega)

end Ostmann

end OAI

end
