import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedRationalReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetProductCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCycleCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeReciprocalBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/HeldCycleAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem uniform_product_average {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (f : I → H → ℝ) :
    ((Fintype.card H : ℝ) ^ Fintype.card I)⁻¹ * (∑ h : I → H, ∏ i : I, f i (h i)) =
      ∏ i : I, (Fintype.card H : ℝ)⁻¹ * ∑ h : H, f i h := by
  rw [← Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]

open scoped OAI.Ostmann.CharacterInstances


theorem held_cycle_product_energy {p : ℕ} [Fact p.Prime]
    {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (f : I → H → (ZMod p)ˣ → ℂ) (sign : I → ℤ) :
    ((Fintype.card H : ℝ) ^ Fintype.card I)⁻¹ * (∑ h : I → H,
      ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
        ∑ m : I → (ZMod p)ˣ,
          ‖cycleAverage sign (fun m => ∏ i : I, f i (h i) (m i)) m‖ ^ 2) =
    ∑ ρ : I → MulChar (ZMod p) ℂ,
      if (∏ i : I, (ρ i) ^ sign i) = 1 then
        ∏ i : I, (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ‖mellinCoefficient (f i h) (ρ i)‖ ^ 2
      else 0 := by
  classical
  simp_rw [cycleAverage_product_energy]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hr : (∏ i : I, (ρ i) ^ sign i) = 1
  · simp only [hr, ite_true]
    rw [← Finset.mul_sum]
    simpa only [Finset.mul_sum] using
      uniform_product_average (fun i h => ‖mellinCoefficient (f i h) (ρ i)‖ ^ 2)
  · simp only [hr, ite_false, mul_zero, Finset.sum_const_zero]

theorem held_cycle_product_energy_le {p : ℕ} [Fact p.Prime]
    {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (f : I → H → (ZMod p)ˣ → ℂ) (sign : I → ℤ)
    (B : I → MulChar (ZMod p) ℂ → ℝ)
    (hcoeff : ∀ i χ, (Fintype.card H : ℝ)⁻¹ *
      (∑ h : H, ‖mellinCoefficient (f i h) χ‖ ^ 2) ≤ B i χ) :
    ((Fintype.card H : ℝ) ^ Fintype.card I)⁻¹ * (∑ h : I → H,
      ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
        ∑ m : I → (ZMod p)ˣ,
          ‖cycleAverage sign (fun m => ∏ i : I, f i (h i) (m i)) m‖ ^ 2) ≤
    ∑ ρ : I → MulChar (ZMod p) ℂ,
      if (∏ i : I, (ρ i) ^ sign i) = 1 then ∏ i : I, B i (ρ i) else 0 := by
  classical
  rw [held_cycle_product_energy]
  apply Finset.sum_le_sum
  intro ρ _
  split_ifs
  · exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hcoeff i (ρ i))
  · exact le_rfl


theorem cycle_majorant_average {I G Y : Type*} [Fintype I] [DecidableEq I] [Fintype G] [Fintype Y]
    [CommGroup G] [DecidableEq G] (B : I → G → Y → ℝ) (sign : I → ℤ) :
    ((Fintype.card Y : ℝ) ^ Fintype.card I)⁻¹ * (∑ y : I → Y,
      ∑ ρ : I → G, if (∏ i : I, (ρ i) ^ sign i) = 1 then ∏ i : I, B i (ρ i) (y i) else 0) =
    ∑ ρ : I → G, if (∏ i : I, (ρ i) ^ sign i) = 1 then
      ∏ i : I, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, B i (ρ i) y else 0 := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hr : (∏ i : I, (ρ i) ^ sign i) = 1
  · simp only [hr, ite_true]
    rw [← Finset.mul_sum]
    simpa only [Finset.mul_sum] using uniform_product_average (fun i y => B i (ρ i) y)
  · simp only [hr, ite_false, mul_zero, Finset.sum_const_zero]

theorem cycle_majorant_average_le {I G Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype G] [Fintype Y] [CommGroup G] [DecidableEq G]
    (B : I → G → Y → ℝ) (sign : I → ℤ) (i : I) (hi : sign i = 1 ∨ sign i = -1)
    (M : ℝ) (H : I → ℝ) (hM : 0 ≤ M)
    (hB : ∀ j χ y, 0 ≤ B j χ y)
    (hsmall : ∀ χ, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, B i χ y ≤ M)
    (hmass : ∀ j, (∑ χ : G, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, B j χ y) ≤ H j) :
    ((Fintype.card Y : ℝ) ^ Fintype.card I)⁻¹ * (∑ y : I → Y,
      ∑ ρ : I → G, if (∏ j : I, (ρ j) ^ sign j) = 1 then ∏ j : I, B j (ρ j) (y j) else 0) ≤
      M * ∏ j : {j : I // j ≠ i}, H j.1 := by
  classical
  rw [cycle_majorant_average]
  apply (signedCycleCoefficient_sum_le
    (fun j χ => (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, B j χ y) sign i hi M
    (fun j χ => mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hB j χ y)) hsmall).trans
  apply mul_le_mul_of_nonneg_left _ hM
  exact Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun χ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hB j.1 χ y)) (fun j _ => hmass j.1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetProductProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def quartetStateProduct {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] (g : ZMod p → ℂ) (D : (ZMod p)ˣ)
    (S : I → RationalQuartetState p) (P : I → (ZMod p)ˣ) (choice : I → QuartetMovingCase)
    (h : I → (ZMod p)ˣ × (ZMod p)ˣ) (r : I → (ZMod p)ˣ) : ℂ :=
  ∏ i : I, rationalQuartetStateAmplitude g D (S i)
    (quartetMovingLeaves (choice i) (P i) (h i).1 (h i).2 (r i))

theorem quartetStateProduct_projection_le {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ)
    (S : I → RationalQuartetState p) (P : I → (ZMod p)ˣ)
    (cL cR : I → Bool)
    (hc : ∀ i, (S i).conjugations = ((cL i, !(cL i)), (cR i, !(cR i))))
    (choice : I → QuartetMovingCase) (sign : I → ℤ) :
    ((Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℝ) ^ Fintype.card I)⁻¹ *
      (∑ h : I → (ZMod p)ˣ × (ZMod p)ˣ,
        ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
          ∑ r : I → (ZMod p)ˣ,
            ‖cycleAverage sign (quartetStateProduct g D S P choice h) r‖ ^ 2) ≤
      ∑ ρ : I → MulChar (ZMod p) ℂ,
        if (∏ i : I, (ρ i) ^ sign i) = 1 then
          ∏ i : I, quartetMovingMajorant g (cL i) (cR i) (choice i) (ρ i)
            (rationalQuartetStateArgument D (S i) (P i)) else 0 := by
  classical
  unfold quartetStateProduct
  apply held_cycle_product_energy_le
    (fun i (h : (ZMod p)ˣ × (ZMod p)ˣ) r => rationalQuartetStateAmplitude g D (S i)
      (quartetMovingLeaves (choice i) (P i) h.1 h.2 r)) sign
      (fun i ρ => quartetMovingMajorant g (cL i) (cR i) (choice i) ρ
        (rationalQuartetStateArgument D (S i) (P i)))
  intro i ρ
  have h := rationalTree_quartet_coefficient_le g D (S i).tree
    (S i).XL (S i).XR (P i) (cL i) (cR i) (choice i) ρ
  unfold rationalQuartetStateAmplitude rationalQuartetStateArgument
  rw [hc i]
  simpa only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    mul_inv_rev, Finset.mul_sum, mul_assoc] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetFullCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def fullQuartetFiberCoordinates {U : Type*} [CommGroup U] (n : ℕ)
    (choice : TreeLeafIndex n → QuartetMovingCase) (P : TreeLeafIndex n → U) :
    QuartetProductFiber U n P ≃ (TreeLeafIndex n → U × U) × (TreeLeafIndex n → U) :=
  (quartetProductFiberEquiv n P).trans (quartetProductCoordinates choice P)

theorem fullQuartetFiberCoordinates_block {U : Type*} [CommGroup U] (n : ℕ)
    (choice : TreeLeafIndex n → QuartetMovingCase) (P : TreeLeafIndex n → U)
    (h : TreeLeafIndex n → U × U) (r : TreeLeafIndex n → U) (i : TreeLeafIndex n) :
    quartetBlockEquiv U n ((fullQuartetFiberCoordinates n choice P).symm (h, r)).1 i =
      quartetMovingLeaves (choice i) (P i) (h i).1 (h i).2 (r i) := by
  exact (quartetProductFiberEquiv_symm n P _ i).trans
    (quartetProductCoordinates_symm choice P h r i)

theorem mean_fullQuartetFiberCoordinates {U : Type*} [CommGroup U] [Fintype U]
    (n : ℕ) (choice : TreeLeafIndex n → QuartetMovingCase) (P : TreeLeafIndex n → U)
    (f : QuartetProductFiber U n P → ℝ) :
    (Fintype.card (QuartetProductFiber U n P) : ℝ)⁻¹ * (∑ m, f m) =
      ((Fintype.card (U × U) : ℝ) ^ Fintype.card (TreeLeafIndex n))⁻¹ *
        (∑ h : TreeLeafIndex n → U × U,
          ((Fintype.card U : ℝ) ^ Fintype.card (TreeLeafIndex n))⁻¹ *
            ∑ r : TreeLeafIndex n → U, f ((fullQuartetFiberCoordinates n choice P).symm (h, r))) := by
  have hs := (fullQuartetFiberCoordinates n choice P).symm.bijective.sum_comp f
  rw [← hs, Fintype.sum_prod_type,
    Fintype.card_congr (fullQuartetFiberCoordinates n choice P), Fintype.card_prod]
  simp only [Fintype.card_fun, Nat.cast_mul, Nat.cast_pow, mul_inv_rev, Finset.mul_sum]
  congr 1
  ext h
  congr 1
  ext r
  ring

theorem fullQuartetFiberCoordinates_action {U : Type*} [CommGroup U] (n : ℕ)
    (choice : TreeLeafIndex n → QuartetMovingCase) (P : TreeLeafIndex n → U)
    (sign : TreeLeafIndex (n + 2) → ℤ) (δ : TreeLeafIndex n → ℤ)
    (hs : ∀ q j, sign (quartetLeafIndex n q j) =
      treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j)
    (h : TreeLeafIndex n → U × U) (r : TreeLeafIndex n → U) (z : U) :
    cycleMultiply sign z (treeLeafTupleEquiv U (n + 2)
      ((fullQuartetFiberCoordinates n choice P).symm (h, r)).1) =
      treeLeafTupleEquiv U (n + 2)
        ((fullQuartetFiberCoordinates n choice P).symm (h, cycleMultiply δ z r)).1 := by
  funext k
  obtain ⟨q, j, hk⟩ : ∃ q j, quartetLeafIndex n q j = k :=
    ⟨_, _, quartetLeafIndex_coordinates n k⟩
  subst k
  change z ^ sign (quartetLeafIndex n q j) *
      treeLeafTupleEquiv U (n + 2) _ (quartetLeafIndex n q j) = _
  rw [← quartetBlockEquiv_read, ← quartetBlockEquiv_read,
    fullQuartetFiberCoordinates_block, fullQuartetFiberCoordinates_block, hs]
  have he := congrArg (fun m => treeLeafTupleEquiv U 2 m j)
    (quartetMovingLeaves_scaled_sign (choice q) (δ q) (P q) (h q).1 (h q).2 (r q) z)
  rw [treeLeafTupleEquiv_scale] at he
  exact he

theorem rationalTreeAmplitude_fullCoordinates {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = some S)
    (choice : TreeLeafIndex n → QuartetMovingCase)
    (h : TreeLeafIndex n → (ZMod p)ˣ × (ZMod p)ˣ) (r : TreeLeafIndex n → (ZMod p)ˣ) :
    rationalTreeAmplitude g D T XL XR c
      ((fullQuartetFiberCoordinates n choice P).symm (h, r)).1 =
      quartetStateProduct g D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S) P choice h r := by
  rw [rationalTreeAmplitude_product_of_cut g D n T XL XR c P S hS]
  unfold quartetStateProduct
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (rationalQuartetStateAmplitude g D
    ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S i))
    (fullQuartetFiberCoordinates_block n choice P h r i)

theorem cycleAverage_fullCoordinates {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = some S)
    (choice : TreeLeafIndex n → QuartetMovingCase)
    (sign : TreeLeafIndex (n + 2) → ℤ) (δ : TreeLeafIndex n → ℤ)
    (hs : ∀ q j, sign (quartetLeafIndex n q j) =
      treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j)
    (h : TreeLeafIndex n → (ZMod p)ˣ × (ZMod p)ˣ) (r : TreeLeafIndex n → (ZMod p)ˣ) :
    cycleAverage sign (indexedRationalAmplitude g D T XL XR c)
      (treeLeafTupleEquiv (ZMod p)ˣ (n + 2) ((fullQuartetFiberCoordinates n choice P).symm (h, r)).1) =
      cycleAverage δ (quartetStateProduct g D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S) P choice h) r := by
  unfold cycleAverage
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [fullQuartetFiberCoordinates_action n choice P sign δ hs]
  simp only [indexedRationalAmplitude, Equiv.symm_apply_apply]
  exact rationalTreeAmplitude_fullCoordinates g D n T XL XR c P S hS choice h _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetProjectedCut.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem projectedTree_valid_cut_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = some S)
    (cL cR : TreeLeafIndex n → Bool)
    (hc : ∀ q, quartetBlockEquiv Bool n c q = ((cL q, !(cL q)), (cR q, !(cR q))))
    (choice : TreeLeafIndex n → QuartetMovingCase)
    (sign : TreeLeafIndex (n + 2) → ℤ) (δ : TreeLeafIndex n → ℤ)
    (hs : ∀ q j, sign (quartetLeafIndex n q j) =
      treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j) :
    (Fintype.card (QuartetProductFiber (ZMod p)ˣ n P) : ℝ)⁻¹ *
      (∑ m : QuartetProductFiber (ZMod p)ˣ n P,
        ‖cycleAverage sign (indexedRationalAmplitude g D T XL XR c)
          (treeLeafTupleEquiv (ZMod p)ˣ (n + 2) m.1)‖ ^ 2) ≤
      ∑ ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ,
        if (∏ q : TreeLeafIndex n, (ρ q) ^ δ q) = 1 then
          ∏ q : TreeLeafIndex n, quartetMovingMajorant g (cL q) (cR q) (choice q) (ρ q)
            (rationalQuartetStateArgument D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S q) (P q)) else 0 := by
  rw [mean_fullQuartetFiberCoordinates n choice P]
  simp_rw [cycleAverage_fullCoordinates g D n T XL XR c P S hS choice sign δ hs]
  apply quartetStateProduct_projection_le g D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S) P cL cR
  intro q
  exact (rationalQuartetStates_conjugations_at n T XL XR c
    ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) S hS q).trans (hc q)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SquarefreeCoefficientBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

theorem prime_reciprocal_exponential_cutoff (C T : ℝ)
    (hT : 1 ≤ T) (N : ℕ) (hN : (N : ℝ) ≤ Real.exp (C * T)) :
    (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ≤
      4 * (1 + Real.log (max 1 (C / Real.log 2)) + Real.log T) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := max 1 (C / Real.log 2)
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  apply (prime_reciprocal_sum_le_log N).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  by_cases hj : Nat.log 2 N = 0
  · simp only [hj, Nat.cast_zero, Real.log_zero]
    linarith
  · have hNp : 0 < N := by
      by_contra hh
      have : N = 0 := Nat.eq_zero_of_not_pos hh
      simp [this] at hj
    have hjp : (0 : ℝ) < Nat.log 2 N := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 hNp.ne'
    have hl : (Nat.log 2 N : ℝ) * Real.log 2 ≤ C * T := by
      calc
        _ = Real.log ((2 : ℝ) ^ (Nat.log 2 N)) := (Real.log_pow _ _).symm
        _ ≤ Real.log N := Real.log_le_log (by positivity) hpow
        _ ≤ C * T := (Real.log_le_iff_le_exp (by exact_mod_cast hNp)).mpr hN
    have hjbound : (Nat.log 2 N : ℝ) ≤ D * T := by
      have hh : C ≤ D * Real.log 2 := (div_le_iff₀ hl2).mp (le_max_right _ _)
      nlinarith
    have hlog : Real.log (Nat.log 2 N) ≤ Real.log D + Real.log T := by
      calc
        _ ≤ Real.log (D * T) := Real.log_le_log hjp hjbound
        _ = _ := Real.log_mul hD0.ne' (by linarith)
    linarith


theorem squarefree_coefficient_budget (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (N : ℕ) (S : Finset ℕ) (u : ℝ),
      (N : ℝ) ≤ Real.exp (C * T) →
      (∀ s ∈ S, Squarefree s ∧ s ≤ N) →
      0 ≤ u → u ≤ 4 * T ^ (1 / 1000000 : ℝ) →
      (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤
        Real.exp (ε * T ^ (9999999 / 10000000 : ℝ)) := by
  let μ : ℝ := 1 / 1000000
  let κ : ℝ := 9999999 / 10000000
  let D := max 1 (C / Real.log 2)
  let A := 1 + Real.log D
  have hD : 1 ≤ D := le_max_left _ _
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.log_nonneg hD]
  have hδ : 0 < κ - μ := by norm_num [κ, μ]
  have hlog := (isLittleO_log_rpow_atTop hδ).bound (show 0 < ε / 32 by positivity)
  have hconst := (tendsto_rpow_atTop hδ).eventually_ge_atTop (32 * A / ε)
  filter_upwards [hlog, hconst, eventually_ge_atTop (1 : ℝ)] with T hl hc hT N S u hN hS hu huU
  have hT0 : 0 < T := by linarith
  have hp := prime_reciprocal_exponential_cutoff C T hT N hN
  have hl' : Real.log T ≤ ε / 32 * T ^ (κ - μ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT),
      abs_of_nonneg (Real.rpow_nonneg hT0.le _)] using hl
  have hc' : A ≤ ε / 32 * T ^ (κ - μ) := by
    have hh := (div_le_iff₀ hε).mp hc
    calc
      A = (32 * A) / 32 := by ring
      _ ≤ (T ^ (κ - μ) * ε) / 32 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = ε / 32 * T ^ (κ - μ) := by ring
  have hsum : (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤
      Real.exp (u * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) := by
    apply squarefree_weighted_reciprocal_le_exp S (Nat.primesLE N) (fun s hs => (hS s hs).1) _ u hu
    intro s hs p hp
    obtain ⟨hpp, hdiv, hs0⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hdiv).trans (hS s hs).2, hpp⟩
  apply hsum.trans
  apply Real.exp_le_exp.mpr
  have hbase : (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ≤ 4 * (A + Real.log T) := by
    simpa [A, D, add_assoc] using hp
  have hsmall : A + Real.log T ≤ ε / 16 * T ^ (κ - μ) := by linarith
  calc
    _ ≤ (4 * T ^ μ) * (4 * (A + Real.log T)) :=
      mul_le_mul huU hbase (by positivity) (by positivity)
    _ ≤ (4 * T ^ μ) * (4 * (ε / 16 * T ^ (κ - μ))) := by gcongr
    _ = ε * (T ^ μ * T ^ (κ - μ)) := by ring
    _ = ε * T ^ κ := by
      rw [← Real.rpow_add hT0]
      congr 2
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetHorizontalMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def rationalCutCharacterSum {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2))
    (B : TreeLeafIndex n → MulChar (ZMod p) ℂ → ZMod p → ℝ)
    (sign : TreeLeafIndex n → ℤ) (P : TreeLeafTuple (ZMod p)ˣ n) : ℝ := by
  classical
  exact ∑ ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ,
    if (∏ i : TreeLeafIndex n, (ρ i) ^ sign i) = 1 then
      quartetCutValue (fun S (wp : (ZMod p → ℝ) × (ZMod p)ˣ) =>
        wp.1 (rationalQuartetStateArgument D S wp.2)) n
        (rationalQuartetStates n T XL XR c P)
        (treeLeafZip n ((treeLeafTupleEquiv (ZMod p → ℝ) n).symm.toFun (fun i => B i (ρ i))) P)
    else 0


theorem rationalCutCharacterSum_mean_le {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2))
    (B : TreeLeafIndex n → MulChar (ZMod p) ℂ → ZMod p → ℝ)
    (sign : TreeLeafIndex n → ℤ) (i : TreeLeafIndex n)
    (hi : sign i = 1 ∨ sign i = -1) (M H : ℝ) (hM : 0 ≤ M)
    (hB : ∀ j χ y, 0 ≤ B j χ y)
    (hsmall : ∀ χ, (∑ y : (ZMod p)ˣ, B i χ y) / (Fintype.card (ZMod p)ˣ : ℝ) ≤ M)
    (hmass : ∀ j, (∑ χ : MulChar (ZMod p) ℂ,
      (∑ y : (ZMod p)ˣ, B j χ y) / (Fintype.card (ZMod p)ˣ : ℝ)) ≤ H) :
    (∑ P : TreeLeafTuple (ZMod p)ˣ n, rationalCutCharacterSum D n T XL XR c B sign P) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) ≤
      (2 : ℝ) ^ (2 ^ n - 1) * (M * H ^ (2 ^ n - 1)) := by
  classical
  let w (ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ) : TreeLeafTuple (ZMod p → ℝ) n :=
    (treeLeafTupleEquiv (ZMod p → ℝ) n).symm.toFun (fun i => B i (ρ i))
  let F (ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ) (P : TreeLeafTuple (ZMod p)ˣ n) :=
    quartetCutValue (fun S (wp : (ZMod p → ℝ) × (ZMod p)ˣ) =>
      wp.1 (rationalQuartetStateArgument D S wp.2)) n
      (rationalQuartetStates n T XL XR c P) (treeLeafZip n (w ρ) P)
  have hp (ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ) :
      (∑ P : TreeLeafTuple (ZMod p)ˣ n, F ρ P) /
        (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ n - 1) * ∏ j : TreeLeafIndex n,
          (∑ y : (ZMod p)ˣ, B j (ρ j) y) / (Fintype.card (ZMod p)ˣ : ℝ) := by
    have hw : treeWeightsNonneg n (w ρ) := by
      rw [treeWeightsNonneg_iff]
      intro j y
      simpa only [w, Equiv.toFun_as_coe, Equiv.apply_symm_apply] using hB j (ρ j) y
    have h := rationalQuartetStates_profile_mean_le D n T XL XR c (w ρ) hw
    rw [treeProfileMean_eq_prod] at h
    simpa only [F, w, Equiv.toFun_as_coe, Equiv.apply_symm_apply] using h
  have hc := cycle_majorant_average_le (fun j χ (y : (ZMod p)ˣ) => B j χ y)
    sign i hi M (fun _ => H) hM (fun j χ y => hB j χ y)
    (fun χ => by simpa only [div_eq_mul_inv, mul_comm] using hsmall χ)
    (fun j => by simpa only [div_eq_mul_inv, mul_comm] using hmass j)
  rw [cycle_majorant_average (fun j χ (y : (ZMod p)ˣ) => B j χ y) sign] at hc
  have hcard : Fintype.card {j : TreeLeafIndex n // j ≠ i} = 2 ^ n - 1 := by
    simpa only [Fintype.card_subtype_eq, card_treeLeafIndex] using
      Fintype.card_subtype_compl (fun j : TreeLeafIndex n => j = i)
  have hchars : (∑ ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ,
      if (∏ j : TreeLeafIndex n, (ρ j) ^ sign j) = 1 then
        ∏ j : TreeLeafIndex n,
          (∑ y : (ZMod p)ˣ, B j (ρ j) y) / (Fintype.card (ZMod p)ˣ : ℝ) else 0) ≤
      M * H ^ (2 ^ n - 1) := by
    simpa only [Finset.prod_const, Finset.card_univ, hcard, div_eq_mul_inv, mul_comm] using hc
  calc
    _ = ∑ ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ,
        if (∏ j : TreeLeafIndex n, (ρ j) ^ sign j) = 1 then
          (∑ P : TreeLeafTuple (ZMod p)ˣ n, F ρ P) /
            (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) else 0 := by
      unfold rationalCutCharacterSum
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ρ _
      split_ifs
      · rfl
      · simp
    _ ≤ (2 : ℝ) ^ (2 ^ n - 1) *
        ∑ ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ,
          if (∏ j : TreeLeafIndex n, (ρ j) ^ sign j) = 1 then
            ∏ j : TreeLeafIndex n,
              (∑ y : (ZMod p)ˣ, B j (ρ j) y) / (Fintype.card (ZMod p)ˣ : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ρ _
      split_ifs
      · exact hp ρ
      · simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hchars (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetCutAverages.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem treeLeafTupleEquiv_zip {A B : Type*} (n : ℕ)
    (a : TreeLeafTuple A n) (b : TreeLeafTuple B n) (i : TreeLeafIndex n) :
    treeLeafTupleEquiv (A × B) n (treeLeafZip n a b) i =
      (treeLeafTupleEquiv A n a i, treeLeafTupleEquiv B n b i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases i with
    | inl i => exact ih a.1 b.1 i
    | inr i => exact ih a.2 b.2 i

theorem rationalCutCharacterSum_of_valid {p : ℕ} [Fact p.Prime]
    (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (S : TreeLeafTuple (RationalQuartetState p) n)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = some S)
    (B : TreeLeafIndex n → MulChar (ZMod p) ℂ → ZMod p → ℝ) (δ : TreeLeafIndex n → ℤ) :
    rationalCutCharacterSum D n T XL XR c B δ ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) =
      ∑ ρ : TreeLeafIndex n → MulChar (ZMod p) ℂ,
        if (∏ q : TreeLeafIndex n, (ρ q) ^ δ q) = 1 then
          ∏ q : TreeLeafIndex n, B q (ρ q)
            (rationalQuartetStateArgument D ((treeLeafTupleEquiv (RationalQuartetState p) n).toFun S q) (P q)) else 0 := by
  classical
  unfold rationalCutCharacterSum
  rw [hS]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hρ : (∏ q : TreeLeafIndex n, (ρ q) ^ δ q) = 1
  · simp only [hρ, if_pos, quartetCutValue, treeLeafZipProduct_eq_prod,
      treeLeafTupleEquiv_zip, Equiv.toFun_as_coe, Equiv.apply_symm_apply]
  · simp [hρ]

theorem rationalTreeAmplitude_zero_of_cut {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) = none)
    (m : QuartetProductFiber (ZMod p)ˣ n P) :
    rationalTreeAmplitude g D T XL XR c m.1 = 0 := by
  have hP : treeLeafMap (treeLeafProduct 2) n (quartetBlockTupleEquiv (ZMod p)ˣ n m.1) =
      (treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P := by
    let e := treeLeafTupleEquiv (ZMod p)ˣ n
    apply e.injective
    change e (treeLeafMap (treeLeafProduct 2) n (quartetBlockTupleEquiv (ZMod p)ˣ n m.1)) =
      e (e.symm P)
    rw [e.apply_symm_apply, ← quartetProducts_eq_map]
    exact m.property
  rw [rationalTreeAmplitude_cut, hP, hS]
  rfl

theorem projectedTree_cut_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (P : TreeLeafIndex n → (ZMod p)ˣ)
    (cL cR : TreeLeafIndex n → Bool)
    (hc : ∀ q, quartetBlockEquiv Bool n c q = ((cL q, !(cL q)), (cR q, !(cR q))))
    (choice : TreeLeafIndex n → QuartetMovingCase)
    (sign : TreeLeafIndex (n + 2) → ℤ) (δ : TreeLeafIndex n → ℤ)
    (hs : ∀ q j, sign (quartetLeafIndex n q j) =
      treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j) :
    (Fintype.card (QuartetProductFiber (ZMod p)ˣ n P) : ℝ)⁻¹ *
      (∑ m : QuartetProductFiber (ZMod p)ˣ n P,
        ‖cycleAverage sign (indexedRationalAmplitude g D T XL XR c)
          (treeLeafTupleEquiv (ZMod p)ˣ (n + 2) m.1)‖ ^ 2) ≤
      rationalCutCharacterSum D n T XL XR c
        (fun q => quartetMovingMajorant g (cL q) (cR q) (choice q)) δ
        ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) := by
  cases hS : rationalQuartetStates n T XL XR c ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P) with
  | some S =>
    rw [rationalCutCharacterSum_of_valid D n T XL XR c P S hS]
    exact projectedTree_valid_cut_le g D n T XL XR c P S hS cL cR hc choice sign δ hs
  | none =>
    have hz (h : TreeLeafIndex n → (ZMod p)ˣ × (ZMod p)ˣ) (r : TreeLeafIndex n → (ZMod p)ˣ) :
        cycleAverage sign (indexedRationalAmplitude g D T XL XR c)
          (treeLeafTupleEquiv (ZMod p)ˣ (n + 2) ((fullQuartetFiberCoordinates n choice P).symm (h, r)).1) = 0 := by
      unfold cycleAverage
      have hterm (z : (ZMod p)ˣ) :
          indexedRationalAmplitude g D T XL XR c
            (cycleMultiply sign z (treeLeafTupleEquiv (ZMod p)ˣ (n + 2)
              ((fullQuartetFiberCoordinates n choice P).symm (h, r)).1)) = 0 := by
        rw [fullQuartetFiberCoordinates_action n choice P sign δ hs]
        simp only [indexedRationalAmplitude, Equiv.symm_apply_apply]
        exact rationalTreeAmplitude_zero_of_cut g D n T XL XR c P hS _
      simp only [hterm, Finset.sum_const_zero, mul_zero]
    rw [mean_fullQuartetFiberCoordinates n choice P]
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    unfold rationalCutCharacterSum
    simp only [hS, quartetCutValue, ite_self, Finset.sum_const_zero, le_refl]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetCycleMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem quartetLocalMeanError_nonneg (p : ℕ) [Fact p.Prime] (ε : ℝ) :
    0 ≤ quartetLocalMeanError p ε := by
  apply add_nonneg (by positivity)
  exact mul_nonneg (by positivity)
    (add_nonneg (friendlyQuartetError_nonneg p ε) (twoBadQuartetError_nonneg p ε))

theorem quartet_cycle_majorant_mean_le {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : MixedFourierBound g ε)
    (cL cR : I → Bool) (choice : I → QuartetMovingCase)
    (sign : I → ℤ) (i : I) (hi : sign i = 1 ∨ sign i = -1) :
    ((Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card I)⁻¹ *
      (∑ y : I → (ZMod p)ˣ, ∑ ρ : I → MulChar (ZMod p) ℂ,
        if (∏ j : I, (ρ j) ^ sign j) = 1 then
          ∏ j : I, quartetMovingMajorant g (cL j) (cR j) (choice j) (ρ j) (y j) else 0) ≤
      quartetLocalMeanError p ε *
        (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4) ^ (Fintype.card I - 1) := by
  have h := cycle_majorant_average_le
    (fun j ρ (y : (ZMod p)ˣ) => quartetMovingMajorant g (cL j) (cR j) (choice j) ρ y)
    sign i hi (quartetLocalMeanError p ε)
    (fun _ => 8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4)
    (quartetLocalMeanError_nonneg p ε)
    (fun j ρ y => quartetMovingMajorant_nonneg g (cL j) (cR j) (choice j) ρ y)
    (fun ρ => by
      simpa only [div_eq_mul_inv, mul_comm] using
        quartetMovingMajorant_mean_le g hg henergy ε hε hflat (cL i) (cR i) (choice i) ρ)
    (fun j => by
      simpa only [div_eq_mul_inv, mul_comm] using
        quartetMovingMajorant_total_mean_le g hg henergy (cL j) (cR j) (choice j))
  have hc : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j : I => j = i)
  simpa only [Finset.prod_const, Finset.card_univ, hc] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/QuartetOuterAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem card_treeLeafTuple_quartet {U : Type*} [CommGroup U] [Fintype U]
    (n : ℕ) (P : TreeLeafIndex n → U) :
    Fintype.card (TreeLeafTuple U (n + 2)) =
      Fintype.card (TreeLeafIndex n → U) * Fintype.card (QuartetProductFiber U n P) := by
  rw [card_treeLeafTuple, Fintype.card_fun, card_treeLeafIndex, card_quartetProductFiber,
    ← mul_pow, ← pow_succ', ← pow_mul]
  congr 1
  rw [pow_add]
  norm_num
  omega

theorem mean_treeLeafTuple_by_quartetProducts {U : Type*} [CommGroup U] [Fintype U]
    (n : ℕ) (f : TreeLeafTuple U (n + 2) → ℝ) :
    (∑ m : TreeLeafTuple U (n + 2), f m) /
      (Fintype.card (TreeLeafTuple U (n + 2)) : ℝ) =
      (∑ P : TreeLeafIndex n → U, (Fintype.card (QuartetProductFiber U n P) : ℝ)⁻¹ *
        ∑ m : QuartetProductFiber U n P, f m.1) / (Fintype.card (TreeLeafIndex n → U) : ℝ) := by
  rw [sum_treeLeafTuple_by_quartetProducts]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro P _
  rw [card_treeLeafTuple_quartet n P, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem projectedTree_mean_le {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : MixedFourierBound g ε)
    (D : (ZMod p)ˣ) (n : ℕ) {C : (ZMod p)ˣ}
    (T : RationalTreeData (ZMod p)ˣ (n + 2) C) (XL XR : (ZMod p)ˣ)
    (c : TreeLeafTuple Bool (n + 2)) (cL cR : TreeLeafIndex n → Bool)
    (hc : ∀ q, quartetBlockEquiv Bool n c q = ((cL q, !(cL q)), (cR q, !(cR q))))
    (choice : TreeLeafIndex n → QuartetMovingCase)
    (sign : TreeLeafIndex (n + 2) → ℤ) (δ : TreeLeafIndex n → ℤ)
    (hs : ∀ q j, sign (quartetLeafIndex n q j) =
      treeLeafTupleEquiv ℤ 2 (treeLeafMap (fun s : ℤ => δ q * s) 2 (quartetMovingSign (choice q))) j)
    (i : TreeLeafIndex n) (hi : δ i = 1 ∨ δ i = -1) :
    (∑ m : TreeLeafTuple (ZMod p)ˣ (n + 2),
      ‖cycleAverage sign (indexedRationalAmplitude g D T XL XR c)
        (treeLeafTupleEquiv (ZMod p)ˣ (n + 2) m)‖ ^ 2) /
      (Fintype.card (TreeLeafTuple (ZMod p)ˣ (n + 2)) : ℝ) ≤
      (2 : ℝ) ^ (2 ^ n - 1) * (quartetLocalMeanError p ε *
        (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4) ^ (2 ^ n - 1)) := by
  rw [mean_treeLeafTuple_by_quartetProducts]
  let B := fun q => quartetMovingMajorant g (cL q) (cR q) (choice q)
  calc
    _ ≤ (∑ P : TreeLeafIndex n → (ZMod p)ˣ,
        rationalCutCharacterSum D n T XL XR c B δ ((treeLeafTupleEquiv (ZMod p)ˣ n).symm.toFun P)) /
        (Fintype.card (TreeLeafIndex n → (ZMod p)ˣ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun P _ => projectedTree_cut_le g D n T XL XR c P cL cR hc choice sign δ hs
    _ = (∑ P : TreeLeafTuple (ZMod p)ˣ n, rationalCutCharacterSum D n T XL XR c B δ P) /
        (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ) := by
      let e := treeLeafTupleEquiv (ZMod p)ˣ n
      have hsum := e.symm.sum_comp (rationalCutCharacterSum D n T XL XR c B δ)
      have hcard := Fintype.card_congr e
      change (∑ P, rationalCutCharacterSum D n T XL XR c B δ (e.symm P)) /
        (Fintype.card (TreeLeafIndex n → (ZMod p)ˣ) : ℝ) =
        (∑ P, rationalCutCharacterSum D n T XL XR c B δ P) /
        (Fintype.card (TreeLeafTuple (ZMod p)ˣ n) : ℝ)
      rw [hsum, ← hcard]
    _ ≤ _ := rationalCutCharacterSum_mean_le D n T XL XR c B δ i hi
      (quartetLocalMeanError p ε) _ (quartetLocalMeanError_nonneg p ε)
      (fun q ρ y => quartetMovingMajorant_nonneg g (cL q) (cR q) (choice q) ρ y)
      (fun ρ => quartetMovingMajorant_mean_le g hg henergy ε hε hflat (cL i) (cR i) (choice i) ρ)
      (fun q => quartetMovingMajorant_total_mean_le g hg henergy (cL q) (cR q) (choice q))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/TreeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem pairedRationalTree_comparison {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hflat : MixedFourierBound g ε)
    (n : ℕ) {C : Type*} [Fintype C] [DecidableEq C]
    (component₁ component₂ : TreeLeafIndex (n + 2) → C)
    (pivot₁ : ∀ c, {i : TreeLeafIndex (n + 2) // component₁ i = c})
    (pivot₂ : ∀ c, {i : TreeLeafIndex (n + 2) // component₂ i = c})
    (hc : Fintype.card C ≤ 3 * 2 ^ n)
    (D₁ D₂ : (ZMod p)ˣ) {K₁ K₂ : (ZMod p)ˣ}
    (T₁ : RationalTreeData (ZMod p)ˣ (n + 2) K₁)
    (T₂ : RationalTreeData (ZMod p)ˣ (n + 2) K₂)
    (XL₁ XR₁ XL₂ XR₂ : (ZMod p)ˣ) (c₁ c₂ : TreeLeafTuple Bool (n + 2))
    (cL cR : TreeLeafIndex n → Bool)
    (hconj : ∀ q, quartetBlockEquiv Bool n c₁ q = ((cL q, !(cL q)), (cR q, !(cR q)))) :
    ‖pairedPartitionCorrelation component₁ component₂
      (indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁)
      (indexedRationalAmplitude g D₂ T₂ XL₂ XR₂ c₂)‖ ^ 2 ≤
      (3 : ℝ) ^ (2 ^ (n + 2)) * ((2 : ℝ) ^ (2 ^ n - 1) * (quartetLocalMeanError p ε *
        (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4) ^ (2 ^ n - 1))) := by
  obtain ⟨cycle, hcycle⟩ := pairedRationalTree_projection hp g hg henergy n
    component₁ component₂ pivot₁ pivot₂ hc D₁ D₂ T₁ T₂ XL₁ XR₁ XL₂ XR₂ c₁ c₂
  obtain ⟨choice, δ, _, hsign, i, hi⟩ := cycle.quartet_coordinates n
  have hmean := projectedTree_mean_le g hg henergy ε hε hflat D₁ n T₁ XL₁ XR₁ c₁
    cL cR hconj choice cycle.sign δ hsign i hi
  have hindexed :
      (∑ m : TreeLeafIndex (n + 2) → (ZMod p)ˣ,
        ‖cycleAverage cycle.sign (indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁) m‖ ^ 2) /
        (Fintype.card (TreeLeafIndex (n + 2) → (ZMod p)ˣ) : ℝ) ≤
      (2 : ℝ) ^ (2 ^ n - 1) * (quartetLocalMeanError p ε *
        (8 * ((p : ℝ) / (Fintype.card (ZMod p)ˣ : ℝ)) ^ 4) ^ (2 ^ n - 1)) := by
    rw [← (treeLeafTupleEquiv (ZMod p)ˣ (n + 2)).sum_comp
      (fun m => ‖cycleAverage cycle.sign (indexedRationalAmplitude g D₁ T₁ XL₁ XR₁ c₁) m‖ ^ 2),
      ← Fintype.card_congr (treeLeafTupleEquiv (ZMod p)ˣ (n + 2))]
    exact hmean
  exact hcycle.trans (mul_le_mul_of_nonneg_left hindexed (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseResidueProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem sparse_residue_projection {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hL1 : (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform S b‖ ≤ ε ^ 2) :
    let E := largeTransformSpectrum (normalizedResidueTransform S)
    0 ∉ E ∧ (∀ b, -b ∈ E ↔ b ∈ E) ∧ (E.card : ℝ) ≤ ε * p ∧
      (∀ c x, finiteSpectralProjection E (fun _ => c) x = 0) ∧
      (1 - ε ^ 2) * p ≤ ∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2 ∧
      (∑ x, ‖normalizedResidueIndicator S x -
        finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2) ≤ ε ^ 2 * p := by
  intro E
  obtain ⟨hz, hn, hc, he⟩ := normalizedResidueTransform_sparse S hS hSp ε (ε ^ 2)
    (by nlinarith) le_rfl hL1
  refine ⟨hz, hn, hc, fun c x => finiteSpectralProjection_constant E hz c x, ?_, ?_⟩
  · simpa only [finiteSpectralProjection_energy, E, normalizedResidueTransform] using he
  · rw [finiteSpectralProjection_residual_energy,
      Finset.sum_sdiff_eq_sub (Finset.subset_univ E)]
    change (∑ b, ‖normalizedResidueTransform S b‖ ^ 2) -
      (∑ b ∈ E, ‖normalizedResidueTransform S b‖ ^ 2) ≤ _
    rw [normalizedResidueTransform_energy S hS hSp]
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseAdditiveKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def sparseAdditiveKernel {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (x : ZMod p) : ℂ :=
  (t : ℂ) * additiveFourier (fun b => if b ∈ E then 1 else 0) (-x)

theorem sparseAdditiveKernel_formula {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (x : ZMod p) :
    sparseAdditiveKernel E t x = (t : ℂ) / p * ∑ b ∈ E, ZMod.stdAddChar (b * x) := by
  simp only [sparseAdditiveKernel, additiveFourier_apply, mul_neg, neg_neg,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, div_eq_mul_inv,
    mul_assoc]

theorem sparseAdditiveKernel_fourier {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (a : ZMod p) :
    additiveFourier (sparseAdditiveKernel E t) a =
      (t : ℂ) * (p : ℂ)⁻¹ * (if a ∈ E then 1 else 0) := by
  change additiveFourier (fun x => (t : ℂ) *
    additiveFourier (fun b => if b ∈ E then 1 else 0) (-x)) a = _
  rw [additiveFourier_const_mul, additiveFourier_reflect,
    additiveFourier_twice, neg_neg, ← mul_assoc]

theorem sparseAdditiveKernel_real {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : ∀ b, -b ∈ E ↔ b ∈ E) (t : ℝ) (x : ZMod p) :
    (sparseAdditiveKernel E t x).im = 0 := by
  have hr : (densityFourierInverse (fun b => if b ∈ E then (1 : ℂ) else 0) x).im = 0 := by
    apply densityFourierInverse_real
    intro b
    by_cases hb : b ∈ E <;> simp [hb, hE b]
  have hp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p))).ne'
  change ((Real.sqrt (p : ℝ) : ℂ) *
    additiveFourier (fun b => if b ∈ E then 1 else 0) (-x)).im = 0 at hr
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hr
  have hz := (mul_eq_zero.mp hr).resolve_left hp
  simp only [sparseAdditiveKernel, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, hz, mul_zero]

theorem sparseAdditiveKernel_norm_le {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (ht : 0 ≤ t) (x : ZMod p) :
    ‖sparseAdditiveKernel E t x‖ ≤ t / p * E.card := by
  rw [sparseAdditiveKernel_formula, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ b ∈ E, ‖ZMod.stdAddChar (b * x)‖ := norm_sum_le _ _
    _ = _ := by simp [ZMod.stdAddChar_apply]


theorem sparseAdditiveKernel_action {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (f : ZMod p → ℂ) (x : ZMod p) :
    (∑ y, f y * sparseAdditiveKernel E t (x - y)) =
      (t : ℂ) * finiteSpectralProjection E f x := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hraw : (fun x => ∑ y, f y * sparseAdditiveKernel E t (x - y)) =
      fun x => (p : ℂ) * additiveConvolution f (sparseAdditiveKernel E t) x := by
    funext x
    simp only [additiveConvolution, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  have hf : ∀ a, densityFourier (fun x => ∑ y, f y * sparseAdditiveKernel E t (x - y)) a =
      densityFourier (fun x => (t : ℂ) * finiteSpectralProjection E f x) a := by
    intro a
    rw [hraw, densityFourier, additiveFourier_const_mul, additiveFourier_convolution,
      sparseAdditiveKernel_fourier, densityFourier_const_mul, finiteSpectralProjection_fourier]
    by_cases ha : a ∈ E
    · simp only [ite_eq_left ha, mul_one, densityFourier]
      field_simp
    · simp only [ite_eq_right ha, mul_zero]
  have hfun := congrArg (fun g : ZMod p → ℂ => densityFourierInverse g x) (funext hf)
  simpa only [densityFourierInverse_fourier] using hfun

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def rawAdditiveKernelAction {p : ℕ} [NeZero p]
    (k f : ZMod p → ℂ) (x : ZMod p) : ℂ := ∑ y, f y * k (x - y)

theorem rawAdditiveKernelAction_fourier {p : ℕ} [NeZero p]
    (k f : ZMod p → ℂ) (a : ZMod p) :
    densityFourier (rawAdditiveKernelAction k f) a =
      ((p : ℂ) * additiveFourier k a) * densityFourier f a := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he : rawAdditiveKernelAction k f = fun x => (p : ℂ) * additiveConvolution f k x := by
    funext x
    simp only [rawAdditiveKernelAction, additiveConvolution, ← mul_assoc,
      mul_inv_cancel₀ hp, one_mul]
  rw [he, densityFourier, additiveFourier_const_mul, additiveFourier_convolution]
  unfold densityFourier
  ring

theorem rawAdditiveKernelAction_energy_le {p : ℕ} [NeZero p]
    (k f : ZMod p → ℂ) (B : ℝ)
    (hk : ∀ a, ‖(p : ℂ) * additiveFourier k a‖ ≤ B) :
    (∑ x, ‖rawAdditiveKernelAction k f x‖ ^ 2) ≤ B ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  rw [← densityFourier_energy, ← densityFourier_energy f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [rawAdditiveKernelAction_fourier, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hk a) 2) (sq_nonneg _)

theorem sparseAdditiveKernel_square_fourier {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) (a : ZMod p) :
    additiveFourier (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) a =
      (t : ℂ) ^ 2 * ((p : ℂ)⁻¹) ^ 2 * ((E.filter fun b => a - b ∈ E).card : ℂ) := by
  rw [additiveFourier_pointwise_mul]
  simp_rw [sparseAdditiveKernel_fourier]
  have he (b : ZMod p) :
      ((t : ℂ) * (p : ℂ)⁻¹ * (if b ∈ E then 1 else 0)) *
        ((t : ℂ) * (p : ℂ)⁻¹ * (if a - b ∈ E then 1 else 0)) =
      ((t : ℂ) ^ 2 * ((p : ℂ)⁻¹) ^ 2) *
        (if b ∈ E ∧ a - b ∈ E then 1 else 0) := by
    split_ifs <;> simp_all
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  congr 1
  simp [← Finset.filter_filter]


theorem sparseAdditiveKernel_square_multiplier_le {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t ε : ℝ) (hE : (E.card : ℝ) ≤ ε * p) (a : ZMod p) :
    ‖(p : ℂ) * additiveFourier
      (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) a‖ ≤ t ^ 2 * ε := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hc : ((E.filter fun b => a - b ∈ E).card : ℝ) ≤ ε * p := by
    have hc' : ((E.filter fun b => a - b ∈ E).card : ℝ) ≤ E.card := by
      exact_mod_cast Finset.card_filter_le E (fun b => a - b ∈ E)
    exact hc'.trans hE
  rw [sparseAdditiveKernel_square_fourier]
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have he : (p : ℝ) * (t ^ 2 * ((p : ℝ)⁻¹) ^ 2 *
      ((E.filter fun b => a - b ∈ E).card : ℝ)) =
      t ^ 2 * (((E.filter fun b => a - b ∈ E).card : ℝ) / p) := by
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr hc) (sq_nonneg _)

theorem sparseAdditiveKernel_square_energy_le {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t ε : ℝ) (hE : (E.card : ℝ) ≤ ε * p)
    (f : ZMod p → ℂ) :
    (∑ x, ‖rawAdditiveKernelAction
      (fun x => sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) f x‖ ^ 2) ≤
      (t ^ 2 * ε) ^ 2 * ∑ x, ‖f x‖ ^ 2 :=
  rawAdditiveKernelAction_energy_le _ _ _
    (sparseAdditiveKernel_square_multiplier_le E t ε hE)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelScalar.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def residueKernelScalar {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (k : ZMod p → ℂ) : ℂ :=
  ∑ x, conj (uniformResidueVector S x) *
    rawAdditiveKernelAction k (uniformResidueVector (Finset.univ \ S)) x

theorem residueKernelScalar_sparse {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (t : ℝ) :
    residueKernelScalar S (sparseAdditiveKernel E t) =
      -(t : ℂ) / (p : ℂ) ^ 2 *
        ((∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2 : ℝ) : ℂ) := by
  unfold residueKernelScalar rawAdditiveKernelAction
  simp_rw [sparseAdditiveKernel_action]
  calc
    _ = (t : ℂ) * (∑ x, conj (uniformResidueVector S x) *
        finiteSpectralProjection E (uniformResidueVector (Finset.univ \ S)) x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [residueProjection_scalar S E hS hSp hE]; ring

theorem residueKernelScalar_sparse_re_le {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (t ε : ℝ) (ht : 0 ≤ t)
    (henergy : (1 - ε ^ 2) * p ≤
      ∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2) :
    (residueKernelScalar S (sparseAdditiveKernel E t)).re ≤ -(t * (1 - ε ^ 2)) / p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [residueKernelScalar_sparse S E hS hSp hE]
  have hre : (-(t : ℂ) / (p : ℂ) ^ 2 *
      ((∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2 : ℝ) : ℂ)).re =
      -t / (p : ℝ) ^ 2 * ∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  calc
    _ ≤ -t / (p : ℝ) ^ 2 * ((1 - ε ^ 2) * p) :=
      mul_le_mul_of_nonpos_left henergy (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    _ = _ := by field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelScalarRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem residueKernelScalar_sparse_real {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (t : ℝ) :
    (residueKernelScalar S (sparseAdditiveKernel E t)).im = 0 := by
  rw [residueKernelScalar_sparse S E hS hSp hE]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem residueKernelScalar_sparse_lower {p : ℕ} [NeZero p]
    (S E : Finset (ZMod p)) (hS : S.Nonempty) (hSp : S.card < p) (hE : 0 ∉ E)
    (t : ℝ) (ht : 0 ≤ t) :
    -t / p ≤ (residueKernelScalar S (sparseAdditiveKernel E t)).re := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hen : (∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2) ≤ p := by
    simpa only [normalizedResidueIndicator_energy S hS hSp] using
      finiteSpectralProjection_energy_le E (normalizedResidueIndicator S)
  have he : residueKernelScalar S (sparseAdditiveKernel E t) =
      ((-t / (p : ℝ) ^ 2 *
        ∑ x, ‖finiteSpectralProjection E (normalizedResidueIndicator S) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [residueKernelScalar_sparse S E hS hSp hE]
    push_cast
    rfl
  rw [he, Complex.ofReal_re]
  calc
    _ = -t / (p : ℝ) ^ 2 * p := by field_simp
    _ ≤ _ := mul_le_mul_of_nonpos_left hen (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseKernelMeans.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem sum_eq_mul_additiveFourier_zero {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ x, f x) = (p : ℂ) * additiveFourier f 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [additiveFourier_apply, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem sparseAdditiveKernel_zero {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (t : ℝ) :
    sparseAdditiveKernel E t 0 = (t : ℂ) * E.card / p := by
  rw [sparseAdditiveKernel_formula]
  simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

theorem sparseAdditiveKernel_sum {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (t : ℝ) :
    (∑ x, sparseAdditiveKernel E t x) = 0 := by
  rw [sum_eq_mul_additiveFourier_zero, sparseAdditiveKernel_fourier,
    ite_eq_right hE, mul_zero, mul_zero]

theorem sparseAdditiveKernel_sum_nonzero {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (t : ℝ) :
    (∑ x ∈ Finset.univ.erase 0, sparseAdditiveKernel E t x) = -(t : ℂ) * E.card / p := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sparseAdditiveKernel_sum E hE,
    sparseAdditiveKernel_zero]
  ring

theorem sparseAdditiveKernel_square_sum {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : ∀ b, -b ∈ E ↔ b ∈ E) (t : ℝ) :
    (∑ x, sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) =
      (t : ℂ) ^ 2 * E.card / p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he : E.filter (fun b => (0 : ZMod p) - b ∈ E) = E := by
    ext b
    simp only [Finset.mem_filter, zero_sub, hE b, and_self]
  rw [sum_eq_mul_additiveFourier_zero, sparseAdditiveKernel_square_fourier, he]
  field_simp

theorem sparseAdditiveKernel_square_sum_nonzero {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (hE : ∀ b, -b ∈ E ↔ b ∈ E) (t : ℝ) :
    (∑ x ∈ Finset.univ.erase 0, sparseAdditiveKernel E t x * sparseAdditiveKernel E t x) =
      (t : ℂ) ^ 2 * ((E.card : ℂ) / p - ((E.card : ℂ) / p) ^ 2) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sparseAdditiveKernel_square_sum E hE,
    sparseAdditiveKernel_zero]
  ring

end Ostmann

end OAI

end
