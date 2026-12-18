import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NaturalPrimeSupportSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAmplitudeEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAdaptiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CollisionCellChoice.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem PublishedProgressionInput.collision_cell_near (P0 : PublishedProgressionInput) :
    ∃ H : ℝ, ∀ (P : Finset ℕ) (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ)
      (E target : ℝ), 0 ≤ E → H ≤ target →
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, (S p).Nonempty) → (∀ p ∈ P, (T p).Nonempty) →
      (∀ p ∈ P, (S p).card + (T p).card = p) →
      (∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ E →
      (∀ h : ℕ, target ≤ h → (h : ℝ) ≤ target + 64 * E + 1 →
        primeLogCellSet 1 0 h ((h : ℝ) + 1) ⊆ P) →
      ∃ h : ℕ, target ≤ h ∧ (h : ℝ) ≤ target + 64 * E + 1 ∧
        1 / (4 * ((h : ℝ) + 1)) ≤
          ∑ p ∈ primeLogCellSet 1 0 h ((h : ℝ) + 1) \
            collisionExceptionalPrimes P S T μ ν, (p : ℝ)⁻¹ ∧
        (∀ p ∈ primeLogCellSet 1 0 h ((h : ℝ) + 1) \
            collisionExceptionalPrimes P S T μ ν,
          (p : ℝ) / 3 ≤ (S p).card ∧ ((S p).card : ℝ) ≤ 2 * p / 3) := by
  obtain ⟨H, hmass⟩ := P0.good_prime_log_cell_mass
  refine ⟨max H 1, ?_⟩
  intro P S T μ ν E target hE ht hprime hS hT hcard hbudget hcover
  let I := Finset.range ⌈target + 64 * E + 2⌉₊
  let bad := collisionExceptionalPrimes P S T μ ν
  let D := badPrimeLogCells I bad
  have hD : (D.card : ℝ) ≤ 64 * E :=
    collision_bad_cell_count P I S T μ ν E hprime hS hT (fun p hp => (hcard p hp).le) hbudget
  have ht0 : 0 ≤ target := by linarith [(le_max_right H 1).trans ht]
  obtain ⟨h, hgood, hlo, hhi⟩ := nat_cell_center_avoiding D target ht0
  have hupper : (h : ℝ) ≤ target + 64 * E + 1 := by linarith
  have hhI : h ∈ I := by
    apply Finset.mem_range.mpr
    have hceil := Nat.le_ceil (target + 64 * E + 2)
    have hh : (h : ℝ) < (⌈target + 64 * E + 2⌉₊ : ℕ) := by linarith
    exact_mod_cast hh
  refine ⟨h, hlo, hupper, hmass h ((le_max_left H 1).trans (ht.trans hlo)) I bad hhI hgood, ?_⟩
  intro p hp
  obtain ⟨hpQ, hpbad⟩ := Finset.mem_sdiff.mp hp
  exact collision_retained_prime_balanced P S T μ ν hS hT hcard p
    (Finset.mem_sdiff.mpr ⟨hcover h hlo hupper hpQ, hpbad⟩)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledLeafProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def scheduledNodeLeafValues {G : Type*} (n : ℕ) (j : Fin (2 ^ n - 1))
    (x : TreeLeafIndex n → G) : TreeLeafIndex (scheduledNodeLevel n j + 1) → G :=
  descendLeafValues (preorderNodePath n j).length (scheduledNodeLevel n j + 1)
    (scheduledReversePath n j)
    (fun v => x (Equiv.cast (congrArg TreeLeafIndex (scheduledNodeLevel_add_depth n j)) v))

theorem scheduledNodeLeafValues_products {G : Type*} [CommMonoid G]
    (n : ℕ) (j : Fin (2 ^ n - 1)) (x : TreeLeafIndex n → G) :
    (actualChildProducts n ((treeLeafTupleEquiv G n).symm x)).getD j.val (1, 1) =
      (∏ i : TreeLeafIndex (scheduledNodeLevel n j), scheduledNodeLeafValues n j x (.inl i),
       ∏ i : TreeLeafIndex (scheduledNodeLevel n j), scheduledNodeLeafValues n j x (.inr i)) := by
  have hcast : ∀ {a b : ℕ} (e : a = b) (x : TreeLeafIndex b → G) (path : List Bool),
      childProductsAtPath a ((treeLeafTupleEquiv G a).symm
        (fun v => x (Equiv.cast (congrArg TreeLeafIndex e) v))) path =
      childProductsAtPath b ((treeLeafTupleEquiv G b).symm x) path := by
    intro a b e x path
    subst b
    rfl
  rw [← nodePathIndex_preorderNodePath n j,
    actualChildProducts_get_path n _ _ (preorderNodePath_length n j)]
  rw [← hcast (scheduledNodeLevel_add_depth n j) x (preorderNodePath n j)]
  exact childProductsAtPath_descend _ _ _

theorem wordLeafScale_cast {I G : Type*} [Mul G]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word)
    {a b : ℕ} (e : a = b) (C : CopyScheduleAtoms role b → G) (x : TreeLeafIndex b → G) :
    (fun v => wordLeafScale role i hi b C x
      (Equiv.cast (congrArg (CopyScheduleAtoms role) e) v)) =
      wordLeafScale role i hi a
        (fun v => C (Equiv.cast (congrArg (CopyScheduleAtoms role) e) v))
        (fun v => x (Equiv.cast (congrArg TreeLeafIndex e) v)) := by
  subst b
  rfl

theorem scheduledNodeValues_wordLeafScale {I G : Type*} [Zero G] [Mul G]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word)
    (n : ℕ) (j : Fin (2 ^ n - 1)) (C : CopyScheduleAtoms role n → G)
    (x : TreeLeafIndex n → G) (p : Fin (2 ^ n - 1) → G) :
    scheduledNodeValues role n j (wordLeafScale role i hi n C x) p =
      wordLeafScale role i hi (scheduledNodeLevel n j + 1)
        (scheduledNodeValues role n j C p) (scheduledNodeLeafValues n j x) := by
  unfold scheduledNodeValues scheduledNodeRootEquiv
  rw [wordLeafScale_cast role i hi (scheduledNodeLevel_add_depth n j),
    descendAtomValues_wordLeafScale]
  rfl

theorem scheduledNodeValues_H_product {I G : Type*} [Fintype I] [Zero G] [CommMonoid G]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word)
    (n : ℕ) (j : Fin (2 ^ n - 1)) (b : Bool) (C : CopyScheduleAtoms role n → G)
    (x : TreeLeafIndex n → G) (p : Fin (2 ^ n - 1) → G) :
    (∏ a : CopyScheduleH role (scheduledNodeLevel n j),
      scheduledNodeValues role n j (wordLeafScale role i hi n C x) p
        ⟨.inl (b, a.val), a.property⟩) =
      (∏ a : CopyScheduleH role (scheduledNodeLevel n j),
        scheduledNodeValues role n j C p ⟨.inl (b, a.val), a.property⟩) *
        (if b then
          ((actualChildProducts n ((treeLeafTupleEquiv G n).symm x)).getD j.val (1, 1)).1
        else ((actualChildProducts n ((treeLeafTupleEquiv G n).symm x)).getD j.val (1, 1)).2) := by
  rw [scheduledNodeValues_wordLeafScale, wordLeafScale_H_product, scheduledNodeLeafValues_products]
  cases b <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledNodeEquations.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical

theorem scheduledActualSourceScheme_left_natCast {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (C : CopyScheduleAtoms role n → ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (p : Fin (2 ^ n - 1) → ℕ) (j : Fin (2 ^ n - 1)) :
    (scheduledActualSourceScheme role S n t (fun v => (C v : ℤ))).leftCoefficient
      (fun j => (p j : ℤ)) j =
        ((∏ a : CopyScheduleH role (scheduledNodeLevel n j),
          scheduledNodeValues role n j C p ⟨.inl (false, a.val), a.property⟩ : ℕ) : ℤ) := by
  unfold scheduledActualSourceScheme
  rw [scheduledSourceScheme_left role S n t _ _ _
    (fun j => scheduledNodeHSources_injective role n false j hu), Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro a _
  have he := scheduledNodeSources_eval role n j C p
    ⟨.inl (false, a.val), a.property⟩
  rw [← he]
  change Sum.elim (fun v => (C v : ℤ))
    (fun k => (p (ancestorNodeIndex n j k) : ℤ)) _ = _
  dsimp only [scheduledNodeHSources]
  cases scheduledNodeSources role n j ⟨.inl (false, a.val), a.property⟩ <;> rfl

theorem scheduledActualSourceScheme_right_natCast {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (C : CopyScheduleAtoms role n → ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (p : Fin (2 ^ n - 1) → ℕ) (j : Fin (2 ^ n - 1)) :
    (scheduledActualSourceScheme role S n t (fun v => (C v : ℤ))).rightCoefficient
      (fun j => (p j : ℤ)) j =
        ((∏ a : CopyScheduleH role (scheduledNodeLevel n j),
          scheduledNodeValues role n j C p ⟨.inl (true, a.val), a.property⟩ : ℕ) : ℤ) := by
  unfold scheduledActualSourceScheme
  rw [scheduledSourceScheme_right role S n t _ _ _
    (fun j => scheduledNodeHSources_injective role n true j hu), Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro a _
  have he := scheduledNodeSources_eval role n j C p
    ⟨.inl (true, a.val), a.property⟩
  rw [← he]
  change Sum.elim (fun v => (C v : ℤ))
    (fun k => (p (ancestorNodeIndex n j k) : ℤ)) _ = _
  dsimp only [scheduledNodeHSources]
  cases scheduledNodeSources role n j ⟨.inl (true, a.val), a.property⟩ <;> rfl


theorem scheduled_scaled_history_equations {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (i : I) (hi : role i = .word) (S : Finset ℤ) (n : ℕ)
    (C : CopyScheduleAtoms role n → ℕ) (x : TreeLeafIndex n → ℕ)
    (t : FrequencyTree S n)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (hv : ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, wordLeafScale role i hi n C x⟩ (frequencyTreeMap Subtype.val n t)) :
    let p := transferPivotArray (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, wordLeafScale role i hi n C x⟩ (frequencyTreeMap Subtype.val n t)
    (scheduledActualSourceScheme role S n t (fun v => (C v : ℤ))).equations
      (fun j => (((actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm x)).getD j.val (1, 1)).1 : ℤ))
      (fun j => (((actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm x)).getD j.val (1, 1)).2 : ℤ))
      (fun j => (p j : ℤ)) := by
  dsimp only
  intro j
  let p := transferPivotArray (scheduleAtomSystem role childBound pivotBound) n
    ⟨n, wordLeafScale role i hi n C x⟩ (frequencyTreeMap Subtype.val n t)
  have hvj := scheduledNodeValues_valid role childBound pivotBound S n
    (wordLeafScale role i hi n C x) t hv j
  have hr := hvj.relation
  change (singleTreeNodeFrequencies S n t j.val).left *
      ((∏ a : CopyScheduleH role (scheduledNodeLevel n j),
        scheduledNodeValues role n j (wordLeafScale role i hi n C x) p
          ⟨.inl (false, a.val), a.property⟩ : ℕ) : ℤ) -
    (singleTreeNodeFrequencies S n t j.val).right *
      ((∏ a : CopyScheduleH role (scheduledNodeLevel n j),
        scheduledNodeValues role n j (wordLeafScale role i hi n C x) p
          ⟨.inl (true, a.val), a.property⟩ : ℕ) : ℤ) =
      (singleTreeNodeFrequencies S n t j.val).root * (p j : ℤ) at hr
  rw [scheduledNodeValues_H_product, scheduledNodeValues_H_product] at hr
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.cast_mul] at hr
  change (singleTreeNodeFrequencies S n t j.val).left * _ * _ -
    (singleTreeNodeFrequencies S n t j.val).right * _ * _ =
      (singleTreeNodeFrequencies S n t j.val).root * (p j : ℤ)
  rw [scheduledActualSourceScheme_left_natCast role S n t C hu,
    scheduledActualSourceScheme_right_natCast role S n t C hu]
  simpa only [mul_assoc] using hr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedConstituentWord.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem wordLeafSlot_atom {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ)
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ) (t : TreeLeafIndex n) :
    (survivingConstituentEquiv role size n
      (wordLeafSlot (fun j : Σ a, Fin (size a) => role j.1) i hi n t)).1 =
      wordLeafSlot role i.1 hi n t := by
  apply Subtype.ext
  change (copyConstituentEquiv size n (copySchedulePath n (treeLeafCopyPath n t) i)).1 = _
  rw [copyConstituentEquiv_atom, copyScheduleMap_path]
  rfl

theorem wordLeafSlot_constituent_exists {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (i : Σ a, Fin (size a)) (hi : role i.1 = .word)
    (n : ℕ) (t : TreeLeafIndex n) :
    ∃ k : Fin (size (copyScheduleOrigin n (wordLeafSlot role i.1 hi n t).val)),
      (survivingConstituentEquiv role size n).symm ⟨wordLeafSlot role i.1 hi n t, k⟩ =
        wordLeafSlot (fun j : Σ a, Fin (size a) => role j.1) i hi n t := by
  obtain ⟨⟨a, k⟩, hk⟩ := (survivingConstituentEquiv role size n).symm.surjective
    (wordLeafSlot (fun j : Σ a, Fin (size a) => role j.1) i hi n t)
  have ha := wordLeafSlot_atom role size i hi n t
  rw [← hk, Equiv.apply_symm_apply] at ha
  dsimp only at ha
  subst a
  exact ⟨k, hk⟩

theorem constituent_outside_selected_word {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (a : WordLeafOutside role i.1 hi n)
    (k : Fin (size (copyScheduleOrigin n a.val.val))) :
    (survivingConstituentEquiv role size n).symm ⟨a.val, k⟩ ∉
      Set.range (wordLeafSlot (fun j : Σ b, Fin (size b) => role j.1) i hi n) := by
  rintro ⟨t, ht⟩
  apply a.property
  refine ⟨t, ?_⟩
  have ha := wordLeafSlot_atom role size i hi n t
  rw [ht, Equiv.apply_symm_apply] at ha
  exact ha.symm

theorem other_constituent_outside_selected_primes {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ) (t : TreeLeafIndex n)
    (k : Fin (size (copyScheduleOrigin n (wordLeafSlot role i.1 hi n t).val)))
    (hk : (survivingConstituentEquiv role size n).symm ⟨wordLeafSlot role i.1 hi n t, k⟩ =
      wordLeafSlot (fun j : Σ a, Fin (size a) => role j.1) i hi n t)
    (j : Fin (size (copyScheduleOrigin n (wordLeafSlot role i.1 hi n t).val))) (hjk : j ≠ k) :
    (survivingConstituentEquiv role size n).symm ⟨wordLeafSlot role i.1 hi n t, j⟩ ∉
      Set.range (wordLeafSlot (fun j : Σ a, Fin (size a) => role j.1) i hi n) := by
  rintro ⟨u, hu⟩
  have ha := wordLeafSlot_atom role size i hi n u
  rw [hu, Equiv.apply_symm_apply] at ha
  have hut : u = t := (wordLeafSlot role i.1 hi n).injective ha.symm
  subst u
  have he := (survivingConstituentEquiv role size n).symm.injective (hu.symm.trans hk.symm)
  exact hjk (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

section
variable {I : Type*} (role : I → CopyScheduleRole) (size : I → ℕ)
variable (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
variable (y : WordLeafOutside (fun j : Σ a, Fin (size a) => role j.1) i hi n → ℕ)
variable (x : TreeLeafIndex n → ℕ)

theorem grouped_wordLeaf_outside (a : WordLeafOutside role i.1 hi n) :
    ((scheduleConstituentWord role size n a.val).map
      (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y x)).prod =
    ((scheduleConstituentWord role size n a.val).map
      (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y (fun _ => 1))).prod := by
  rw [scheduleConstituentWord_prod, scheduleConstituentWord_prod]
  apply Finset.prod_congr rfl
  intro k _
  let z := (survivingConstituentEquiv role size n).symm ⟨a.val, k⟩
  let o : WordLeafOutside (fun j : Σ a, Fin (size a) => role j.1) i hi n :=
    ⟨z, constituent_outside_selected_word role size i hi n a k⟩
  exact (wordLeafAssignment_outside _ i hi n y x o).trans
    (wordLeafAssignment_outside _ i hi n y (fun _ => 1) o).symm

theorem grouped_wordLeaf_selected (t : TreeLeafIndex n) :
    ((scheduleConstituentWord role size n (wordLeafSlot role i.1 hi n t)).map
      (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y x)).prod =
    ((scheduleConstituentWord role size n (wordLeafSlot role i.1 hi n t)).map
      (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y (fun _ => 1))).prod * x t := by
  obtain ⟨k, hk⟩ := wordLeafSlot_constituent_exists role size i hi n t
  rw [scheduleConstituentWord_prod, scheduleConstituentWord_prod]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k, Fintype.prod_eq_mul_prod_subtype_ne _ k]
  rw [hk, wordLeafAssignment_leaf, wordLeafAssignment_leaf, one_mul]
  have he :
      (∏ j : {j : Fin (size (copyScheduleOrigin n (wordLeafSlot role i.1 hi n t).val)) // j ≠ k},
        wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y x
          ((survivingConstituentEquiv role size n).symm ⟨wordLeafSlot role i.1 hi n t, j.val⟩)) =
      ∏ j : {j : Fin (size (copyScheduleOrigin n (wordLeafSlot role i.1 hi n t).val)) // j ≠ k},
        wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y (fun _ => 1)
          ((survivingConstituentEquiv role size n).symm ⟨wordLeafSlot role i.1 hi n t, j.val⟩) := by
    apply Finset.prod_congr rfl
    intro j _
    let o : WordLeafOutside (fun j : Σ a, Fin (size a) => role j.1) i hi n :=
      ⟨_, other_constituent_outside_selected_primes role size i hi n t k hk j.val j.property⟩
    exact (wordLeafAssignment_outside _ i hi n y x o).trans
      (wordLeafAssignment_outside _ i hi n y (fun _ => 1) o).symm
  rw [he, mul_comm]


theorem grouped_wordLeaf_assignment :
    (fun a : CopyScheduleAtoms role n => ((scheduleConstituentWord role size n a).map
      (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y x)).prod) =
    wordLeafAssignment role i.1 hi n
      (fun a => ((scheduleConstituentWord role size n a.val).map
        (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y (fun _ => 1))).prod)
      (fun t => ((scheduleConstituentWord role size n (wordLeafSlot role i.1 hi n t)).map
        (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y (fun _ => 1))).prod * x t) := by
  funext a
  obtain ⟨z, rfl⟩ := (wordLeafPartition role i.1 hi n).surjective a
  cases z with
  | inl t =>
    rw [wordLeafPartition_leaf, wordLeafAssignment_leaf]
    exact grouped_wordLeaf_selected role size i hi n y x t
  | inr a =>
    rw [wordLeafPartition_outside, wordLeafAssignment_outside]
    exact grouped_wordLeaf_outside role size i hi n y x a

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentEnergyTransport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem wordLeafAssignment_map {I A B : Type*}
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (y : WordLeafOutside role i hi n → A) (x : TreeLeafIndex n → A) (f : A → B) :
    (fun v => f (wordLeafAssignment role i hi n y x v)) =
      wordLeafAssignment role i hi n (fun v => f (y v)) (fun t => f (x t)) := by
  funext v
  obtain ⟨v, rfl⟩ := (wordLeafPartition role i hi n).surjective v
  cases v with
  | inl t => simp only [wordLeafPartition_leaf, wordLeafAssignment_leaf]
  | inr v => simp only [wordLeafPartition_outside, wordLeafAssignment_outside]

noncomputable def constituentWordLeafBase {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (y : WordLeafOutside (fun j : Σ a, Fin (size a) => role j.1) i hi n → ℕ) :
    CopyScheduleAtoms role n → ℕ :=
  fun a => ((scheduleConstituentWord role size n a).map
    (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y (fun _ => 1))).prod

theorem constituent_wordLeaf_scale {I : Type*}
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (y : WordLeafOutside (fun j : Σ a, Fin (size a) => role j.1) i hi n → ℕ)
    (x : TreeLeafIndex n → ℕ) :
    (fun a => ((scheduleConstituentWord role size n a).map
      (wordLeafAssignment (fun j : Σ a, Fin (size a) => role j.1) i hi n y x)).prod) =
      wordLeafScale role i.1 hi n (constituentWordLeafBase role size i hi n y) x :=
  grouped_wordLeaf_assignment role size i hi n y x


theorem constituent_energy_transport {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (P : Finset ℕ) (cells : (Σ a, Fin (size a)) → Finset ℕ)
    (hsub : ∀ j, cells j ⊆ P) (hmass : ∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0)
    (F : D → (CopyScheduleAtoms role n → ℕ) → ℝ) (B : ℝ)
    (hsection : ∀ base : CopyScheduleAtoms role n → ℕ,
      (∑ d, ∑ x : TreeLeafIndex n → P, (∏ t, primeSubsetPrior P (cells i) (x t)) *
        F d (wordLeafScale role i.1 hi n base (fun t => (x t : ℕ)))) ≤ B) :
    (∑ d, ∑ q : SurvivingConstituent role size n → P,
      scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
        (fun j => primeSubsetPrior P (cells j)) q *
        F d (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)) ≤ B := by
  apply scheduled_wordLeaf_sum_le (fun j : Σ a, Fin (size a) => role j.1) i hi n
    (fun j => primeSubsetPrior P (cells j))
    (fun j => primeSubsetPrior_nonneg P (cells j))
    (fun j => primeSubsetPrior_mass P (cells j) (hsub j) (hmass j))
  intro y
  have hb := hsection (constituentWordLeafBase role size i hi n (fun v => (y v : ℕ)))
  convert hb using 1
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  have he := wordLeafAssignment_map (fun j : Σ a, Fin (size a) => role j.1) i hi n y x
    (fun q : P => (q : ℕ))
  simp_rw [congrFun he]
  exact constituent_wordLeaf_scale role size i hi n (fun v => (y v : ℕ)) (fun t => (x t : ℕ))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotEnergyTransport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def scheduledReplacePivot {I : Type*} (role : I → CopyScheduleRole)
    (n M : ℕ) (base : CopyScheduleAtoms role n → ℕ) : CopyScheduleAtoms role n → ℕ :=
  fun a => if (copyScheduleRole role n a.val).erasedAt n then M else base a

theorem scheduledReplacePivot_wordLeafScale {I : Type*}
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n M : ℕ)
    (base : CopyScheduleAtoms role n → ℕ) (x : TreeLeafIndex n → ℕ) :
    scheduledReplacePivot role n M (wordLeafScale role i hi n base x) =
      wordLeafScale role i hi n (scheduledReplacePivot role n M base) x := by
  funext v
  obtain ⟨v, rfl⟩ := (wordLeafPartition role i hi n).surjective v
  cases v with
  | inl t =>
    simp only [wordLeafPartition_leaf, scheduledReplacePivot, wordLeafSlot_role,
      CopyScheduleRole.erasedAt, Bool.false_eq_true, ↓reduceIte, wordLeafScale_leaf]
  | inr v =>
    simp only [wordLeafPartition_outside, scheduledReplacePivot, wordLeafScale_outside]

theorem scheduledReplacePivot_eq_inserted {I : Type*}
    (role : I → CopyScheduleRole) (n M : ℕ) (base : CopyScheduleAtoms role n → ℕ) :
    scheduledReplacePivot role n M base = scheduledInsertedAtoms role n M
      (fun h => base ⟨h.val, h.property.1⟩) (fun y => base ⟨y.val, y.property.1⟩) := by
  funext v
  obtain ⟨v, rfl⟩ := (scheduledPartitionEquiv role n).surjective v
  rcases v with p | h | y
  · rw [scheduledInsertedAtoms_pivot]
    simp [scheduledReplacePivot,
      copyScheduleRole_positive role p.val n p.property n, CopyScheduleRole.erasedAt]
  · change scheduledReplacePivot role n M base ⟨h.val, h.property.1⟩ = _
    rw [show scheduledInsertedAtoms role n M
        (fun h => base ⟨h.val, h.property.1⟩) (fun y => base ⟨y.val, y.property.1⟩)
        (scheduledPartitionEquiv role n (.inr (.inl h))) = base ⟨h.val, h.property.1⟩ by
      simp only [scheduledInsertedAtoms, Equiv.symm_apply_apply]]
    have he : (copyScheduleRole role n h.val).erasedAt n = false := by
      have hc := h.property.2
      cases hr : copyScheduleRole role n h.val <;>
        simp_all [CopyScheduleRole.copiedAt, CopyScheduleRole.erasedAt]
      omega
    simp only [scheduledReplacePivot, he, Bool.false_eq_true, ↓reduceIte]
  · change scheduledReplacePivot role n M base ⟨y.val, y.property.1⟩ = _
    rw [show scheduledInsertedAtoms role n M
        (fun h => base ⟨h.val, h.property.1⟩) (fun y => base ⟨y.val, y.property.1⟩)
        (scheduledPartitionEquiv role n (.inr (.inr y))) = base ⟨y.val, y.property.1⟩ by
      simp only [scheduledInsertedAtoms, Equiv.symm_apply_apply]]
    simp only [scheduledReplacePivot, y.property.2.2, Bool.false_eq_true, ↓reduceIte]


theorem constituent_fixedPivot_energy_transport {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n M : ℕ)
    (P : Finset ℕ) (cells : (Σ a, Fin (size a)) → Finset ℕ)
    (hsub : ∀ j, cells j ⊆ P) (hmass : ∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0)
    (F : D → (CopyScheduleAtoms role n → ℕ) → ℝ) (B : ℝ)
    (hsection : ∀ base : CopyScheduleAtoms role n → ℕ,
      (∑ d, ∑ x : TreeLeafIndex n → P, (∏ t, primeSubsetPrior P (cells i) (x t)) *
        F d (wordLeafScale role i.1 hi n base (fun t => (x t : ℕ)))) ≤ B) :
    (∑ d, ∑ q : SurvivingConstituent role size n → P,
      scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
        (fun j => primeSubsetPrior P (cells j)) q *
        F d (scheduledReplacePivot role n M
          (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))) ≤ B := by
  apply constituent_energy_transport role size i hi n P cells hsub hmass
    (fun d base => F d (scheduledReplacePivot role n M base)) B
  intro base
  simp_rw [scheduledReplacePivot_wordLeafScale]
  exact hsection (scheduledReplacePivot role n M base)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem scheduled_prior_fubini_real {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n r : ℕ) (e : Fin r ≃ CurrentPivotConstituent role n)
    (μ : CopyScheduleAtoms role n → A → ℝ) (F : (CopyScheduleAtoms role n → A) → ℝ) :
    (∑ q, (∏ i, μ i (q i)) * F q) =
      ∑ u : CopyScheduleY role n → A,
        (∏ y, μ (enumeratedPartitionEquiv role n r e (.inr (.inr y))) (u y)) *
        ∑ x : Fin r → A,
          (∏ i, μ (enumeratedPartitionEquiv role n r e (.inl i)) (x i)) *
          ∑ l : CopyScheduleH role n → A,
            (∏ h, μ (enumeratedPartitionEquiv role n r e (.inr (.inl h))) (l h)) *
              F (scheduledPartitionAssignment role n r e u x l) := by
  rw [← (scheduledPartitionAssignmentEquiv (A := A) role n r e).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (∏ i, μ i (scheduledPartitionAssignment role n r e u x l i)) *
    F (scheduledPartitionAssignment role n r e u x l) = _
  rw [scheduledPartitionAssignment_prior]
  ring

theorem constituent_fixedPivot_prior_fubini {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n M : ℕ) (p : I)
    (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (μ : SurvivingConstituent role size n → P → ℝ)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (F : D → (CopyScheduleAtoms role n → ℕ) → ℝ) :
    (∑ d, ∑ q : SurvivingConstituent role size n → P,
      (∏ i, μ i (q i)) * F d (scheduledReplacePivot role n M
        (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))) =
    let e := pivotConstituentEquiv role size n p hp hu
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    ∑ u : CopyScheduleY ρ n → P,
      (∏ y, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inr y))) (u y)) *
      ∑ l : CopyScheduleH ρ n → P,
        (∏ h, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inl h))) (l h)) *
        ∑ d, F d (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let e := pivotConstituentEquiv role size n p hp hu
  have hgroup (u : CopyScheduleY ρ n → P) (x : Fin (size p) → P)
      (l : CopyScheduleH ρ n → P) :
      scheduledReplacePivot role n M
        (fun a => ((scheduleConstituentWord role size n a).map
          (fun v => ((scheduledPartitionAssignment (A := P) ρ n (size p) e u x l v : P) : ℕ))).prod) =
        scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ)) := by
    have hmap := scheduledPartitionAssignment_map ρ n (size p) e (fun a : P => (a : ℕ)) u x l
    simp_rw [congrFun hmap]
    rw [constituent_partition_assignment role size n p hp hu]
    rw [scheduledReplacePivot_eq_inserted]
    simp_rw [scheduledInsertedAtoms_H, scheduledInsertedAtoms_Y]
    rfl
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hF := scheduled_prior_fubini_real ρ n (size p) e μ
    (fun q => ∑ d, F d (scheduledReplacePivot role n M
      (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod)))
  refine hF.trans ?_
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  have hm : (∑ x : Fin (size p) → P,
      ∏ k, μ (enumeratedPartitionEquiv ρ n (size p) e (.inl k)) (x k)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass, Finset.prod_const_one]
  simp_rw [hgroup]
  rw [← Finset.sum_mul, hm, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SampledPrimeProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem actualChildProducts_indexed_natCast (n : ℕ) (x : TreeLeafIndex n → ℕ) :
    actualChildProducts n ((treeLeafTupleEquiv ℤ n).symm (fun i => (x i : ℤ))) =
      (actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm x)).map
        (fun z => ((z.1 : ℤ), (z.2 : ℤ))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (TreeLeafIndex n ⊕ TreeLeafIndex n) → ℕ at x
    let a : TreeLeafIndex n → ℕ := fun i => x (.inl i)
    let b : TreeLeafIndex n → ℕ := fun i => x (.inr i)
    change
      (treeLeafProduct n ((treeLeafTupleEquiv ℤ n).symm (fun i => (a i : ℤ))),
       treeLeafProduct n ((treeLeafTupleEquiv ℤ n).symm (fun i => (b i : ℤ)))) ::
        (actualChildProducts n ((treeLeafTupleEquiv ℤ n).symm (fun i => (a i : ℤ))) ++
         actualChildProducts n ((treeLeafTupleEquiv ℤ n).symm (fun i => (b i : ℤ)))) =
      ((treeLeafProduct n ((treeLeafTupleEquiv ℕ n).symm a),
        treeLeafProduct n ((treeLeafTupleEquiv ℕ n).symm b)) ::
        (actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm a) ++
         actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm b))).map
           (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ)))
    rw [List.map_cons, List.map_append, ih, ih]
    simp only [treeLeafProduct_indexed, Nat.cast_prod]

theorem sampledPrimeHistory_bulk_indexed (P : Finset ℕ) (Q n : ℕ)
    (hunit : ∀ p : P, (p : ℕ).Coprime Q) (x : TreeLeafIndex n → P)
    (pivots : Fin (2 ^ n - 1) → ℤ) :
    (sampledPrimeHistory P Q n hunit x pivots).bulk =
      (treeLeafTupleEquiv ℤ n).symm (fun i => ((x i : ℕ) : ℤ)) := by
  apply (treeLeafTupleEquiv ℤ n).injective
  funext i
  simp only [sampledPrimeHistory, treeLeafTupleEquiv_map, Equiv.apply_symm_apply]

theorem sampledPrimeHistory_childProducts (P : Finset ℕ) (Q n : ℕ)
    (hunit : ∀ p : P, (p : ℕ).Coprime Q) (x : TreeLeafIndex n → P)
    (pivots : Fin (2 ^ n - 1) → ℤ) (j : Fin (2 ^ n - 1)) :
    ((sampledPrimeHistory P Q n hunit x pivots).leftProduct j,
     (sampledPrimeHistory P Q n hunit x pivots).rightProduct j) =
      ((((actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm (fun i => (x i : ℕ)))).getD j.val (1, 1)).1 : ℤ),
       (((actualChildProducts n ((treeLeafTupleEquiv ℕ n).symm (fun i => (x i : ℕ)))).getD j.val (1, 1)).2 : ℤ)) := by
  change (actualChildProducts n (sampledPrimeHistory P Q n hunit x pivots).bulk).getD j.val (1, 1) = _
  rw [sampledPrimeHistory_bulk_indexed, actualChildProducts_indexed_natCast]
  exact List.getD_map _ (1, 1) (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledSampledValidity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem scheduled_scaled_history_coefficient_units {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (i : I) (hi : role i = .word) (S : Finset ℤ) (n : ℕ)
    (C : CopyScheduleAtoms role n → ℕ) (x : TreeLeafIndex n → ℕ)
    (t : FrequencyTree S n)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (hunits : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n
      (wordLeafScale role i hi n C x) (frequencyTreeMap Subtype.val n t)) :
    let p := transferPivotArray (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, wordLeafScale role i hi n C x⟩ (frequencyTreeMap Subtype.val n t)
    ∀ j, IsCoprime
        ((scheduledActualSourceScheme role S n t (fun v => (C v : ℤ))).leftCoefficient
          (fun j => (p j : ℤ)) j) (singleTreeNodeFrequencies S n t j.val).root ∧
      IsCoprime
        ((scheduledActualSourceScheme role S n t (fun v => (C v : ℤ))).rightCoefficient
          (fun j => (p j : ℤ)) j) (singleTreeNodeFrequencies S n t j.val).root := by
  intro p j
  have hall := scheduledNodeValues_units role childBound pivotBound S n
    (wordLeafScale role i hi n C x) t hunits j
  have hc (b : Bool) :
      (∏ a : CopyScheduleH role (scheduledNodeLevel n j),
        scheduledNodeValues role n j C p ⟨.inl (b, a.val), a.property⟩).Coprime
          (singleTreeNodeFrequencies S n t j.val).root.natAbs := by
    have hprod := Nat.coprime_fintype_prod_left_iff.mpr
      (fun a : CopyScheduleH role (scheduledNodeLevel n j) => hall ⟨.inl (b, a.val), a.property⟩)
    rw [scheduledNodeValues_H_product] at hprod
    exact (Nat.coprime_mul_iff_left.mp hprod).1
  constructor
  · rw [scheduledActualSourceScheme_left_natCast role S n t C hu]
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    exact hc false
  · rw [scheduledActualSourceScheme_right_natCast role S n t C hu]
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    exact hc true


theorem fullAtomTransferWeight_sampled_valid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (i : I) (hi : role i = .word) (S : Finset ℤ) (n : ℕ)
    (C : CopyScheduleAtoms role n → ℕ) (P : Finset ℕ) (Q : ℕ)
    (hunit : ∀ p : P, (p : ℕ).Coprime Q) (x : TreeLeafIndex n → P)
    (t : FrequencyTree S n)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (hw : fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (wordLeafScale role i hi n C (fun j => (x j : ℕ))) (frequencyTreeMap Subtype.val n t) ≠ 0) :
    let p := transferPivotArray (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, wordLeafScale role i hi n C (fun j => (x j : ℕ))⟩ (frequencyTreeMap Subtype.val n t)
    (sampledPrimeHistory P Q n hunit x (fun j => (p j : ℤ))).valid
      (scheduledActualSourceScheme role S n t (fun v => (C v : ℤ))) := by
  intro p
  obtain ⟨hv, hunits⟩ := fullAtomTransferWeight_valid_units role childBound pivotBound ranges leaf n
    (wordLeafScale role i hi n C (fun j => (x j : ℕ))) _ hw
  constructor
  · intro j
    have heq := scheduled_scaled_history_equations role childBound pivotBound i hi S n C
      (fun j => (x j : ℕ)) t hu hv j
    have hp := sampledPrimeHistory_childProducts P Q n hunit x (fun j => (p j : ℤ)) j
    have hL := congrArg Prod.fst hp
    have hR := congrArg Prod.snd hp
    dsimp only at hL hR
    change _ * _ * _ - _ * _ * _ = _ * _
    rw [hL, hR]
    exact heq
  · exact scheduled_scaled_history_coefficient_units role childBound pivotBound i hi S n C
      (fun j => (x j : ℕ)) t hu hunits

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFourierEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

noncomputable def clippedFullAtomFourierWeight {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (S : Finset ℤ) (V n : ℕ)
    (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree S n) : ℂ :=
  if frequencyLeafWeight (singleFrequencyLeaf S V) n t = 1 then
    fullAtomTransferWeight role childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      n x (frequencyTreeMap Subtype.val n t) else 0

theorem clippedFullAtomFourierWeight_square_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi Δ C K : ℝ) (hX : 0 < X)
    (hlo : Real.exp (Δ - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (S : Finset ℤ) (V n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree S n) :
    ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo hi S V n x t‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) *
        frequencyLeafWeight (singleFrequencyLeaf S V) n t := by
  unfold clippedFullAtomFourierWeight
  split_ifs with hcut
  · rw [hcut, mul_one]
    exact fullAtomFourierWeight_square_exp_le role childBound pivotBound ranges
      ψ X lo hi Δ C K hX hlo hψ n x _
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Real.exp_pos _).le (frequencyLeafWeight_nonneg _
      (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) n t)


theorem scheduled_full_fourier_energy_le {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X) (hlo : 1 < X * lo)
    (V : ℕ → ℕ) (hV : Monotone V) (n : ℕ)
    (μ : A → ℝ) (hμ : ∀ q, 0 ≤ μ q) (values : A → CopyScheduleAtoms role n → ℕ) :
    (∑ a : ScheduledFrequencyIndex V n, ∑ q, μ q *
      ‖fullAtomTransferWeight role childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
        n (values q) (scheduledFrequencyHistory V n a)‖ ^ 2) ≤
      ∑ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n, ∑ q, μ q *
        ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo hi
          ((transferFrequencyRange (V n)).erase 0) (V 0) n (values q) t‖ ^ 2 := by
  have h := scheduled_history_sum_le V hV n
    (fun t => ∑ q, μ q * ‖fullAtomTransferWeight role childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) n (values q) t‖ ^ 2)
    (fun _ => Finset.sum_nonneg (fun q _ => mul_nonneg (hμ q) (sq_nonneg _)))
    (fun a ha => ?_)
  · apply h.trans_eq
    apply Finset.sum_congr rfl
    intro t _
    unfold clippedFullAtomFourierWeight
    split_ifs with hcut
    · rfl
    · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
  · apply Finset.sum_eq_zero
    intro q _
    have hz : fullAtomTransferWeight role childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) n (values q) (scheduledFrequencyHistory V n a) = 0 := by
      by_contra hw
      exact ha (fullAtomFourierWeight_all_frequencies_ne_zero role childBound pivotBound ranges
        ψ X lo hi hX hlo n (values q) _ hw)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledSampledEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform


theorem uniform_scheduled_clipped_square_rate (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
      ∀ {I : Type*} [Fintype I],
      ∀ (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
        (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
        (i : I) (hi : role i = .word)
        (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b),
      ∀ N V : ℕ, ∀ Δ X lo upper : ℝ,
      ∀ P : Finset ℕ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      0 < X → Real.exp (Δ - C₀) ≤ lo →
      ∀ T : Finset ℕ, ∀ h J : ℕ,
      (∀ t : FrequencyTree S n, historyFrequencyModulus S n n t ≤ 2 ^ h) →
      (∀ p ∈ T, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ T, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      ∀ base : CopyScheduleAtoms role n → ℕ,
      (∑ t : FrequencyTree S n, ∑ x : TreeLeafIndex n → P,
        (∏ j, primeSubsetPrior P T (x j)) *
          ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo upper S V n
            (wordLeafScale role i hi n base (fun j => (x j : ℕ))) t‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [sampled_history_square_rate n n ((2 ^ n : ℕ) * (C₀ + 2 * K)) C ε hC hε]
    with m hm
  intro I instI role childBound pivotBound ranges i hi hu N V Δ X lo upper P S hN hV hS hP hX hlo T h J hsmall hrange a C₁ L ha hL hmass hJ base
  let R := historyFrequencyProduct S n
  let D := fun t : FrequencyTree S n =>
    scheduledActualSourceScheme role S n t (fun v => (base v : ℤ))
  let hunit : ∀ t : FrequencyTree S n, ∀ p : P, (p : ℕ).Coprime (R t ^ (n + 2)) :=
    fun t p => prime_coprime_historyFrequencyModulus S N p (hP p p.property).1
      (hP p p.property).2 hS n n t
  have : ∀ t : FrequencyTree S n, NeZero (R t ^ (n + 2)) := fun t =>
    ⟨Nat.ne_of_gt (historyFrequencyModulus_pos S (fun s hs => (hS s hs).1) n n t)⟩
  let pivots := fun (t : FrequencyTree S n) (x : TreeLeafIndex n → P) (j : Fin (2 ^ n - 1)) =>
    ((transferPivotArray (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, wordLeafScale role i hi n base (fun j => (x j : ℕ))⟩
      (frequencyTreeMap Subtype.val n t) j : ℕ) : ℤ)
  let W := fun (t : FrequencyTree S n) (x : TreeLeafIndex n → P) =>
    clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo upper S V n
      (wordLeafScale role i hi n base (fun j => (x j : ℕ))) t
  apply hm N V Δ P S hN hV hS R D
    (fun t j => scheduledSourceScheme_depth role S n t _ _ _ j)
    (fun t j => scheduledSourceScheme_root_ne_zero role S n t _ _ _
      (fun s hs => (hS s hs).1) j)
    (fun t j => scheduledSourceScheme_frequency_dvd role S n t _ _ _ j)
    (fun _ _ => rfl) (fun _ => T) (fun _ => h) (fun _ => J) hunit
    (fun t _ => hsmall t) (fun _ p hp => hrange p hp)
    a C₁ L ha hL (fun _ => hmass) (fun _ => hJ) pivots W
  · intro t x
    exact clippedFullAtomFourierWeight_square_le role childBound pivotBound ranges ψ X lo upper
      Δ C₀ K hX hlo hψ S V n _ t
  · intro t x hx
    have hfull : fullAtomTransferWeight role childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo upper) n
        (wordLeafScale role i hi n base (fun j => (x j : ℕ)))
        (frequencyTreeMap Subtype.val n t) ≠ 0 := by
      unfold W clippedFullAtomFourierWeight at hx
      split_ifs at hx
      · exact hx
      · exact False.elim (hx rfl)
    exact fullAtomTransferWeight_sampled_valid role childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo upper) i hi S n base P (R t ^ (n + 2))
      (hunit t) x t hu hfull

theorem scheduled_clipped_square_rate {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : I) (hi : role i = .word) (n : ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop, ∀ N V : ℕ, ∀ Δ X lo upper : ℝ,
      ∀ P : Finset ℕ, ∀ S : Finset ℤ,
      (N : ℝ) ≤ Real.exp (C * m) →
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      0 < X → Real.exp (Δ - C₀) ≤ lo →
      ∀ T : Finset ℕ, ∀ h J : ℕ,
      (∀ t : FrequencyTree S n, historyFrequencyModulus S n n t ≤ 2 ^ h) →
      (∀ p ∈ T, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ T, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      ∀ base : CopyScheduleAtoms role n → ℕ,
      (∑ t : FrequencyTree S n, ∑ x : TreeLeafIndex n → P,
        (∏ j, primeSubsetPrior P T (x j)) *
          ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo upper S V n
            (wordLeafScale role i hi n base (fun j => (x j : ℕ))) t‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_scheduled_clipped_square_rate n ψ C₀ K C ε hC hε hψ] with m hm
  exact hm role childBound pivotBound ranges i hi hu

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotScheduledEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem uniform_constituent_fixedPivot_scheduled_square_rate (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
      ∀ {I : Type*} [Fintype I],
      ∀ (role : I → CopyScheduleRole) (size : I → ℕ)
        (childBound pivotBound : ℕ → ℕ)
        (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
        (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
        (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b),
      ∀ V : ℕ → ℕ, ∀ Δ X lo upper : ℝ, ∀ M : ℕ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      Monotone V → (V n : ℝ) ≤ Real.exp (C * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ p ∈ P, p.Prime ∧ V n < p) →
      0 < X → 1 < X * lo → Real.exp (Δ - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      (∀ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h) →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ d : ScheduledFrequencyIndex V n, ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (scheduledReplacePivot role n M
              (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))
            (scheduledFrequencyHistory V n d)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_scheduled_clipped_square_rate n ψ C₀ K C ε hC hε hψ] with m hm
  intro I instI role size childBound pivotBound ranges i hi hu V Δ X lo upper M P cells hV hN hV₀ hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  let S := (transferFrequencyRange (V n)).erase 0
  have hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V n := by
    intro s hs
    exact ⟨(Finset.mem_erase.mp hs).1,
      (mem_transferFrequencyRange _ _).mp (Finset.mem_erase.mp hs).2⟩
  have he := scheduled_full_fourier_energy_le role childBound pivotBound ranges ψ X lo upper
    hX hXlo V hV n
    (fun q : SurvivingConstituent role size n → P =>
      scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
        (fun j => primeSubsetPrior P (cells j)) q)
    (fun q => Finset.prod_nonneg fun _ _ => primeSubsetPrior_nonneg _ _ _)
    (fun q => scheduledReplacePivot role n M
      (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))
  apply he.trans
  apply constituent_fixedPivot_energy_transport role size i hi n M P cells hsub hmass
    (fun t base => ‖clippedFullAtomFourierWeight role childBound pivotBound ranges ψ X lo upper
      S (V 0) n base t‖ ^ 2)
  intro base
  exact hm role childBound pivotBound ranges i.1 hi hu (V n) (V 0) Δ X lo upper P S hN hV₀ hS hP hX hlo
    (cells i) h J hsmall hrange a C₁ L ha hL hcell hJ base

theorem constituent_fixedPivot_scheduled_square_rate {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop, ∀ V : ℕ → ℕ, ∀ Δ X lo upper : ℝ, ∀ M : ℕ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      Monotone V → (V n : ℝ) ≤ Real.exp (C * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ p ∈ P, p.Prime ∧ V n < p) →
      0 < X → 1 < X * lo → Real.exp (Δ - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      (∀ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h) →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (∑ d : ScheduledFrequencyIndex V n, ∑ q : SurvivingConstituent role size n → P,
        scheduledPrimePrior (fun j : Σ a, Fin (size a) => role j.1) n
          (fun j => primeSubsetPrior P (cells j)) q *
          ‖fullAtomTransferWeight role childBound pivotBound ranges
            (scheduleFourierLeaf role ψ X lo upper) n
            (scheduledReplacePivot role n M
              (fun a => ((scheduleConstituentWord role size n a).map (fun v => (q v : ℕ))).prod))
            (scheduledFrequencyHistory V n d)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_constituent_fixedPivot_scheduled_square_rate n ψ C₀ K C ε hC hε hψ]
    with m hm
  exact hm role size childBound pivotBound ranges i hi hu

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotHYEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem constituent_fixedPivot_HY_square_rate {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (i : Σ a, Fin (size a)) (hi : role i.1 = .word) (n : ℕ)
    (hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
    (p : I) (hp : role p = .pivot n) (hunique : ∀ j, role j = .pivot n → j = p)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop, ∀ V : ℕ → ℕ, ∀ Δ X lo upper : ℝ, ∀ M : ℕ,
      ∀ P : Finset ℕ, ∀ cells : (Σ a, Fin (size a)) → Finset ℕ,
      Monotone V → (V n : ℝ) ≤ Real.exp (C * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ p ∈ P, p.Prime ∧ V n < p) →
      0 < X → 1 < X * lo → Real.exp (Δ - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      (∀ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h) →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      (let e := pivotConstituentEquiv role size n p hp hunique
       let ρ := fun j : Σ a, Fin (size a) => role j.1
       let μ := fun j : SurvivingConstituent role size n =>
         primeSubsetPrior P (cells (copyScheduleOrigin n j.val))
       ∑ u : CopyScheduleY ρ n → P,
         (∏ y, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inr y))) (u y)) *
         ∑ l : CopyScheduleH ρ n → P,
           (∏ h, μ (enumeratedPartitionEquiv ρ n (size p) e (.inr (.inl h))) (l h)) *
           ∑ d : ScheduledFrequencyIndex V n,
             ‖fullAtomTransferWeight role childBound pivotBound ranges
               (scheduleFourierLeaf role ψ X lo upper) n
               (scheduledInsertedAtoms role n M
                 (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
                 (fun y => ∏ k, (u (constituentY role size n y k) : ℕ)))
               (scheduledFrequencyHistory V n d)‖ ^ 2) ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [constituent_fixedPivot_scheduled_square_rate role size childBound pivotBound
    ranges i hi n hu ψ C₀ K C ε hC hε hψ] with m hm
  intro V Δ X lo upper M P cells hV hN hV₀ hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  have he := hm V Δ X lo upper M P cells hV hN hV₀ hP hX hXlo hlo hsub hmass
    h J hsmall hrange a C₁ L ha hL hcell hJ
  have hf := constituent_fixedPivot_prior_fubini role size n M p hp hunique P
    (fun j => primeSubsetPrior P (cells (copyScheduleOrigin n j.val)))
    (fun j => primeSubsetPrior_mass P _ (hsub _) (hmass _))
    (fun d v => ‖fullAtomTransferWeight role childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo upper) n v (scheduledFrequencyHistory V n d)‖ ^ 2)
  exact le_trans (le_of_eq hf.symm) he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledTreeBulkCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def treeLeafPathEquiv (n : ℕ) : TreeLeafIndex n ≃ (Fin n → Bool) :=
  Equiv.ofBijective (treeLeafCopyPath n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨treeLeafCopyPath_injective n, by simp [card_treeLeafIndex]⟩)

noncomputable def treeLeafEnumeration (n : ℕ) : TreeLeafIndex n ≃ Fin (2 ^ n) :=
  (treeLeafPathEquiv n).trans (scheduledPathEnumeration n).symm

@[simp] theorem scheduledPathEnumeration_treeLeafEnumeration (n : ℕ) (t : TreeLeafIndex n) :
    scheduledPathEnumeration n (treeLeafEnumeration n t) = treeLeafCopyPath n t := by
  simp only [treeLeafEnumeration, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

noncomputable def scheduledTreeBulkCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) :
    (TreeLeafIndex n × Fin m) ≃
      {h : CopyScheduleH role n // copyScheduleRole role n h.val = .word} :=
  ((treeLeafEnumeration n).prodCongr (Equiv.refl _)).trans
    (scheduledBulkCoordinates role n m word)

@[simp] theorem scheduledTreeBulkCoordinates_leaf {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) (t : TreeLeafIndex n) (i : Fin m) :
    (scheduledTreeBulkCoordinates role n m word (t, i)).val =
      wordLeafHSlot role (word i).val (word i).property n t := by
  apply Subtype.ext
  change copySchedulePath n (scheduledPathEnumeration n (treeLeafEnumeration n t)) (word i).val = _
  rw [scheduledPathEnumeration_treeLeafEnumeration]
  rfl

noncomputable def scheduledTreeBulkMatching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n)) :
    Equiv.Perm (TreeLeafIndex n × Fin m) :=
  reindexArrangement (treeLeafEnumeration n).symm
    (separatedMatchingLeft (scheduledSeparatedMatching role n m word e))

theorem separatedMatchingLeft_apply {A B : Type*}
    (e : PartitionMatching (@sumSide A B) (@sumSide A B)) (a : A) :
    e.val (.inl a) = .inl (separatedMatchingLeft e a) := by
  have h := congrArg Subtype.val ((sumSideLeftEquiv A B).apply_symm_apply
    ((e.restrict true) (sumSideLeftEquiv A B a)))
  change Sum.inl (separatedMatchingLeft e a) = e.val (.inl a) at h
  exact h.symm

@[simp] theorem scheduledSplitHCoordinates_inl {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word}) (x : Fin (2 ^ n) × Fin m) :
    scheduledSplitHCoordinates role n m word (.inl x) =
      (scheduledBulkCoordinates role n m word x).val := rfl

theorem scheduledBulkMatching_slot {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n))
    (x : Fin (2 ^ n) × Fin m) :
    e.val (scheduledBulkCoordinates role n m word x).val =
      (scheduledBulkCoordinates role n m word
        (separatedMatchingLeft (scheduledSeparatedMatching role n m word e) x)).val := by
  have h := congrArg (scheduledSplitHCoordinates role n m word)
    (separatedMatchingLeft_apply (scheduledSeparatedMatching role n m word e) x)
  simpa only [scheduledSeparatedMatching, Equiv.trans_apply, Equiv.apply_symm_apply,
    scheduledSplitHCoordinates_inl] using h

theorem scheduledTreeBulkMatching_slot {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n))
    (x : TreeLeafIndex n × Fin m) :
    e.val (scheduledTreeBulkCoordinates role n m word x).val =
      (scheduledTreeBulkCoordinates role n m word
        (scheduledTreeBulkMatching role n m word e x)).val := by
  have h := scheduledBulkMatching_slot role n m word e
    ((treeLeafEnumeration n).prodCongr (Equiv.refl _) x)
  simpa only [scheduledTreeBulkMatching, scheduledTreeBulkCoordinates,
    reindexArrangement, Equiv.trans_apply, Equiv.symm_symm, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map, Equiv.apply_symm_apply, Prod.mk.eta] using h

theorem scheduledTreeBulkMatching_symm_slot {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n))
    (x : TreeLeafIndex n × Fin m) :
    e.val.symm (scheduledTreeBulkCoordinates role n m word x).val =
      (scheduledTreeBulkCoordinates role n m word
        ((scheduledTreeBulkMatching role n m word e).symm x)).val := by
  apply e.val.injective
  rw [e.val.apply_symm_apply, scheduledTreeBulkMatching_slot, Equiv.apply_symm_apply]

theorem scheduledTreeBulkMatching_good {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n))
    (he : ¬ BadScheduledMatching role n m word e) :
    4 * Fintype.card (arrangementGraph m (scheduledTreeBulkMatching role n m word e)).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex n) := by
  rw [scheduledTreeBulkMatching, arrangement_component_count_reindex, card_treeLeafIndex]
  exact Nat.le_of_not_gt he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedBulkCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def selectedBulkH {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    (Fin (2 ^ n) × Fin m) ↪ CopyScheduleH role n where
  toFun x := scheduledWordH role n (scheduledPathEnumeration n x.1) ⟨bulk x.2, hbulk x.2⟩
  inj' := by
    intro x y h
    have he := @copySchedulePath_injective I n
      (scheduledPathEnumeration n x.1, bulk x.2) (scheduledPathEnumeration n y.1, bulk y.2)
      (congrArg Subtype.val h)
    exact Prod.ext ((scheduledPathEnumeration n).injective (congrArg Prod.fst he))
      (bulk.injective (congrArg Prod.snd he))

abbrev SelectedNonbulkH {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :=
  {h : CopyScheduleH role n // h ∉ Set.range (selectedBulkH role n m bulk hbulk)}

noncomputable def selectedBulkCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    (Fin (2 ^ n) × Fin m) ≃
      {h : CopyScheduleH role n // h ∈ Set.range (selectedBulkH role n m bulk hbulk)} :=
  Equiv.ofInjective _ (selectedBulkH role n m bulk hbulk).injective

noncomputable def selectedSplitHCoordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    (Fin (2 ^ n) × Fin m) ⊕ SelectedNonbulkH role n m bulk hbulk ≃ CopyScheduleH role n :=
  ((selectedBulkCoordinates role n m bulk hbulk).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (selectedBulkH role n m bulk hbulk)))

noncomputable def selectedBulkLabel {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (h : CopyScheduleH role n) : Bool :=
  decide (h ∈ Set.range (selectedBulkH role n m bulk hbulk))

theorem selectedBulkLabel_coordinates {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (x : (Fin (2 ^ n) × Fin m) ⊕ SelectedNonbulkH role n m bulk hbulk) :
    selectedBulkLabel role n m bulk hbulk (selectedSplitHCoordinates role n m bulk hbulk x) =
      sumSide x := by
  cases x with
  | inl b =>
    change decide ((selectedBulkCoordinates role n m bulk hbulk b).val ∈
      Set.range (selectedBulkH role n m bulk hbulk)) = true
    exact decide_eq_true (selectedBulkCoordinates role n m bulk hbulk b).property
  | inr h =>
    change decide (h.val ∈ Set.range (selectedBulkH role n m bulk hbulk)) = false
    exact decide_eq_false h.property

noncomputable def selectedSeparatedMatching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : PartitionMatching (selectedBulkLabel role n m bulk hbulk)
      (selectedBulkLabel role n m bulk hbulk)) :
    PartitionMatching (@sumSide (Fin (2 ^ n) × Fin m) (SelectedNonbulkH role n m bulk hbulk))
      (@sumSide (Fin (2 ^ n) × Fin m) (SelectedNonbulkH role n m bulk hbulk)) :=
  ⟨((selectedSplitHCoordinates role n m bulk hbulk).trans e.val).trans
      (selectedSplitHCoordinates role n m bulk hbulk).symm, by
    intro x
    have h := e.property (selectedSplitHCoordinates role n m bulk hbulk x)
    change sumSide ((selectedSplitHCoordinates role n m bulk hbulk).symm
      (e.val (selectedSplitHCoordinates role n m bulk hbulk x))) = sumSide x
    rw [← selectedBulkLabel_coordinates role n m bulk hbulk
      ((selectedSplitHCoordinates role n m bulk hbulk).symm
        (e.val (selectedSplitHCoordinates role n m bulk hbulk x))),
      Equiv.apply_symm_apply, h, selectedBulkLabel_coordinates]⟩

theorem selectedSeparatedMatching_injective {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    Function.Injective (selectedSeparatedMatching role n m bulk hbulk) := by
  intro e f h
  apply Subtype.ext
  apply Equiv.ext
  intro a
  obtain ⟨x, rfl⟩ := (selectedSplitHCoordinates role n m bulk hbulk).surjective a
  have he := congrArg (fun e => selectedSplitHCoordinates role n m bulk hbulk (e.val x)) h
  simpa only [selectedSeparatedMatching, Equiv.trans_apply, Equiv.apply_symm_apply] using he

@[simp] theorem selectedSplitHCoordinates_inl {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (x : Fin (2 ^ n) × Fin m) :
    selectedSplitHCoordinates role n m bulk hbulk (.inl x) = selectedBulkH role n m bulk hbulk x := rfl

theorem selectedBulkMatching_slot {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : PartitionMatching (selectedBulkLabel role n m bulk hbulk)
      (selectedBulkLabel role n m bulk hbulk)) (x : Fin (2 ^ n) × Fin m) :
    e.val (selectedBulkH role n m bulk hbulk x) =
      selectedBulkH role n m bulk hbulk
        (separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk e) x) := by
  have h := congrArg (selectedSplitHCoordinates role n m bulk hbulk)
    (separatedMatchingLeft_apply (selectedSeparatedMatching role n m bulk hbulk e) x)
  simpa only [selectedSeparatedMatching, Equiv.trans_apply, Equiv.apply_symm_apply,
    selectedSplitHCoordinates_inl] using h

theorem mem_selectedBulkH_of_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (h : CopyScheduleH role n) (i : Fin m) (hi : copyScheduleOrigin n h.val = bulk i) :
    h ∈ Set.range (selectedBulkH role n m bulk hbulk) := by
  have hw : copyScheduleRole role n h.val = .word :=
    copyScheduleRole_origin_word role n h.val (hi ▸ hbulk i)
  obtain ⟨t, j, hj, he⟩ := surviving_word_is_path role n h.val h.property.1 hw
  have hji : j = bulk i := by
    have hh := congrArg (copyScheduleOrigin n) he
    simpa only [copyScheduleOrigin_path, hi] using hh.symm
  subst j
  refine ⟨((scheduledPathEnumeration n).symm t, i), ?_⟩
  apply Subtype.ext
  change copySchedulePath n (scheduledPathEnumeration n ((scheduledPathEnumeration n).symm t))
    (bulk i) = h.val
  simpa only [Equiv.apply_symm_apply] using he.symm

theorem selectedNonbulkH_card_active {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ) (bulk : Fin m ↪ I)
    (hbulk : ∀ i, role (bulk i) = .word) :
    Fintype.card (SelectedNonbulkH role n m bulk hbulk) ≤
      2 ^ n * Fintype.card {i : I // i ∉ Set.range bulk ∧ role i ≠ .outside} := by
  let code : SelectedNonbulkH role n m bulk hbulk →
      (Fin n → Bool) × {i : I // i ∉ Set.range bulk ∧ role i ≠ .outside} :=
    fun h => (survivorTrace n h.val.val, ⟨copyScheduleOrigin n h.val.val, by
      constructor
      · rintro ⟨i, hi⟩
        exact h.property (mem_selectedBulkH_of_origin role n m bulk hbulk h.val i hi.symm)
      · exact copyScheduleH_origin_not_outside role n h.val⟩)
  have hc : Function.Injective code := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    exact survivorTrace_origin_injective role n i.val.val j.val.val i.val.property.1
      j.val.property.1 (congrArg Prod.fst h) (congrArg (fun z => z.2.val) h)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    using Fintype.card_le_of_injective code hc

end Ostmann

end OAI

end
