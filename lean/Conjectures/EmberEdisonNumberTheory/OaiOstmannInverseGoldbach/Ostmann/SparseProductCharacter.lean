import Mathlib.Data.Nat.Squarefree
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BonamiMonomialFamily
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SquarefreeBonami.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def primeFactorSubset (P : Finset ℕ) (s : ℕ) : Finset P :=
  Finset.univ.filter (fun p => p.val ∈ s.primeFactors)

theorem mem_primeFactorSubset (P : Finset ℕ) (s : ℕ) (p : P) :
    p ∈ primeFactorSubset P s ↔ p.val ∈ s.primeFactors := by
  simp [primeFactorSubset]

theorem primeFactorSubset_map (P : Finset ℕ) (s : ℕ) (hs : s.primeFactors ⊆ P) :
    (primeFactorSubset P s).map (Function.Embedding.subtype (· ∈ P)) = s.primeFactors := by
  ext p
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_primeFactorSubset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hp
    exact ⟨⟨p, hs hp⟩, hp, rfl⟩

theorem primeFactorSubset_card (P : Finset ℕ) (s : ℕ) (hs : s.primeFactors ⊆ P) :
    (primeFactorSubset P s).card = s.primeFactors.card := by
  rw [← primeFactorSubset_map P s hs, Finset.card_map]

theorem primeFactorSubset_injective (P S : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hP : ∀ s ∈ S, s.primeFactors ⊆ P) :
    Function.Injective (fun s : S => primeFactorSubset P s.val) := by
  intro s t hst
  apply Subtype.ext
  have hp := congrArg (fun Q : Finset P => Q.map (Function.Embedding.subtype (· ∈ P))) hst
  rw [primeFactorSubset_map P s.val (hP s s.property),
    primeFactorSubset_map P t.val (hP t t.property)] at hp
  have hh := congrArg (fun Q : Finset ℕ => ∏ p ∈ Q, p) hp
  rwa [Nat.prod_primeFactors_of_squarefree (hS s s.property),
    Nat.prod_primeFactors_of_squarefree (hS t t.property)] at hh


theorem bonami_squarefree_family (hB : PublishedBonamiBound) (P S : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hP : ∀ s ∈ S, s.primeFactors ⊆ P)
    (a : S → ℝ) (l : ℕ) (hl : 0 < l) :
    (Fintype.card (P → Bool) : ℝ)⁻¹ *
      ∑ ε : P → Bool,
        |∑ s : S, a s * rademacherMonomial (primeFactorSubset P s.val) ε| ^ (2 * l) ≤
      (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * (a s) ^ 2) ^ l := by
  have h := bonami_monomial_family hB P (fun s : S => primeFactorSubset P s.val)
    (primeFactorSubset_injective P S hS hP) a l hl
  simpa only [primeFactorSubset_card P _ (hP _ (Subtype.property _))] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PrimitiveCharacterReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem primitiveCharacter_nontrivial {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro hh
  have he := χ.changeLevel_primitiveCharacter
  rw [hh, map_one] at he
  exact hχ he.symm

noncomputable def primitiveCharacterReduction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : Option PrimitiveComplexCharacter :=
  if hχ : χ = 1 then none else some
    { modulus := χ.conductor
      positive := Nat.pos_of_ne_zero χ.conductor_ne_zero
      character := χ.primitiveCharacter
      primitive := χ.primitiveCharacter_isPrimitive
      nontrivial := primitiveCharacter_nontrivial χ hχ }

noncomputable def liftPrimitiveCharacter (N : ℕ)
    (e : Option PrimitiveComplexCharacter) : DirichletCharacter ℂ N :=
  match e with
  | none => 1
  | some χ => if h : χ.modulus ∣ N then DirichletCharacter.changeLevel h χ.character else 1

theorem lift_primitiveCharacterReduction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    liftPrimitiveCharacter N (primitiveCharacterReduction χ) = χ := by
  unfold primitiveCharacterReduction
  split_ifs with hχ
  · simpa only [liftPrimitiveCharacter] using hχ.symm
  · simp only [liftPrimitiveCharacter, χ.conductor_dvd_level, dite_true]
    exact χ.changeLevel_primitiveCharacter

theorem primitiveCharacterReduction_injective (N : ℕ) [NeZero N] :
    Function.Injective (primitiveCharacterReduction (N := N)) := by
  intro χ ψ h
  have he := congrArg (liftPrimitiveCharacter N) h
  simpa only [lift_primitiveCharacterReduction] using he

theorem primitiveCharacterReduction_modulus {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (ρ : PrimitiveComplexCharacter)
    (hρ : primitiveCharacterReduction χ = some ρ) : ρ.modulus = χ.conductor := by
  unfold primitiveCharacterReduction at hρ
  split_ifs at hρ
  have he := Option.some.inj hρ
  exact (congrArg PrimitiveComplexCharacter.modulus he).symm

theorem primitiveCharacterReduction_modulus_le {N d : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hd : χ.FactorsThrough d)
    (ρ : PrimitiveComplexCharacter) (hρ : primitiveCharacterReduction χ = some ρ) :
    ρ.modulus ≤ d := by
  rw [primitiveCharacterReduction_modulus χ ρ hρ]
  apply Nat.le_of_dvd
  · have hd0 : d ≠ 0 := by
      intro h
      have hh := hd.dvd
      rw [h] at hh
      exact NeZero.ne N (Nat.eq_zero_of_zero_dvd hh)
    exact Nat.pos_of_ne_zero hd0
  · exact χ.conductor_dvd_of_mem_conductorSet hd

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseProductCharacter.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem character_prod_apply {I : Type*} {N : ℕ} (S : Finset I)
    (χ : I → DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    (∏ i ∈ S, χ i) u = ∏ i ∈ S, χ i u := by
  induction S using Finset.induction_on with
  | empty => simp [MulChar.one_apply_coe]
  | @insert i S hi ih => simp only [Finset.prod_insert hi, MulChar.mul_apply, ih]

noncomputable def sparseProductCharacter {I : Type*} [Fintype I]
    (p : I → ℕ) (χ : ∀ i, DirichletCharacter ℂ (p i)) :
    DirichletCharacter ℂ (∏ i, p i) :=
  ∏ i, DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (χ i)

theorem sparseProductCharacter_apply {I : Type*} [Fintype I]
    (p : I → ℕ) (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (χ : ∀ i, DirichletCharacter ℂ (p i)) (u : (ZMod (∏ i, p i))ˣ) :
    sparseProductCharacter p χ u = ∏ i, χ i (crtUnitEquiv p hc u i) := by
  rw [sparseProductCharacter, character_prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [crtUnitEquiv_apply]
  simp only [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom, ZMod.unitsMap_def]
  rfl

theorem sparseProductCharacter_injective {I : Type*} [Fintype I]
    (p : I → ℕ) (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    Function.Injective (sparseProductCharacter p) := by
  intro χ ψ he
  funext i
  apply MulChar.ext
  intro u
  let x : ∀ j, (ZMod (p j))ˣ := Pi.mulSingle i u
  have hh := congrArg (fun c : DirichletCharacter ℂ (∏ j, p j) =>
    c ((crtUnitEquiv p hc).symm x)) he
  simp only [sparseProductCharacter_apply p hc, MulEquiv.apply_symm_apply] at hh
  have hprod (θ : ∀ j, DirichletCharacter ℂ (p j)) : (∏ j, θ j (x j)) = θ i u := by
    calc
      _ = θ i (x i) := by
        apply Finset.prod_eq_single i
        · intro j _ hji
          simp [x, Pi.mulSingle, hji, MulChar.map_one]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      _ = _ := by simp [x, Pi.mulSingle]
  rw [hprod, hprod] at hh
  exact hh

theorem sparseProductCharacter_factorsThrough {I : Type*} [Fintype I]
    (p : I → ℕ) (χ : ∀ i, DirichletCharacter ℂ (p i)) (S : Finset I)
    (hχ : ∀ i, i ∉ S → χ i = 1) :
    (sparseProductCharacter p χ).FactorsThrough (∏ i ∈ S, p i) := by
  have hSN : (∏ i ∈ S, p i) ∣ ∏ i, p i :=
    Finset.prod_dvd_prod_of_subset S Finset.univ p S.subset_univ
  let ψ : DirichletCharacter ℂ (∏ i ∈ S, p i) :=
    ∏ i : S, DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem p i.property) (χ i)
  refine ⟨hSN, ψ, ?_⟩
  rw [show DirichletCharacter.changeLevel hSN ψ =
      ∏ i ∈ S, DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
        (χ i) by
    dsimp [ψ]
    rw [map_prod]
    calc
      _ = ∏ i : S, DirichletCharacter.changeLevel
          (Finset.dvd_prod_of_mem p (Finset.mem_univ i.val)) (χ i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (DirichletCharacter.changeLevel_trans (χ i) _ hSN).symm
      _ = _ := Finset.prod_coe_sort S (fun i : I => DirichletCharacter.changeLevel
        (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) (χ i))]
  symm
  change (∏ i ∈ S, _) = ∏ i, _
  apply Finset.prod_subset S.subset_univ
  intro i _ hi
  rw [hχ i hi, map_one]

end Ostmann

end OAI

end
