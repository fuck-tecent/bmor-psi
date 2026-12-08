import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.BitVec
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

noncomputable section M376
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open AlgebraicNormalForm BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem exists_translate_hasLeading_of_run (e : I ≃ Fin 16)
    (hflip : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      ∃ k : F.blockKernel, ∀ j, F.displacement k (e.symm j) = monomialFunction (digitSet b) j)
    (v : X → ZMod 2) :
    ∀ (word : List TwoLayerMove) (A B : TwoLayerMonomial),
      TwoLayerMove.runWord commonShearFamily word A = some B →
      ∀ w ∈ translateSpan U v, IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w (TwoLayerMonomial.positionEquiv A) →
        ∃ w' ∈ translateSpan U v,
          IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w' (TwoLayerMonomial.positionEquiv B) := by
  intro word
  induction word with
  | nil =>
    intro A B hrun w hw hlead
    cases Option.some.inj hrun
    exact ⟨w, hw, hlead⟩
  | cons op rest ih =>
    rintro ⟨layer, a⟩ B hrun w hw hlead
    obtain ⟨A', hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    suffices hnext : ∃ w₁ ∈ translateSpan U v,
        IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w₁ (TwoLayerMonomial.positionEquiv A') by
      obtain ⟨w₁, hw₁, hlead₁⟩ := hnext
      exact ih A' B hrest w₁ hw₁ hlead₁
    cases op with
    | deletion i =>
      rw [TwoLayerMove.result_deletion] at hstep
      split_ifs at hstep with hi
      cases Option.some.inj hstep
      obtain ⟨u, hu⟩ := hflip i
      exact ⟨shift u w - w, shift_sub_mem_translateSpan U v u hw,
        F.isLeadingCoordinate_shift_sub e hu hi hlead⟩
    | shear b =>
      rw [TwoLayerMove.result_shear] at hstep
      split_ifs at hstep with hcond
      cases Option.some.inj hstep
      obtain ⟨hupper, hallowed, hdisj⟩ := hcond
      obtain ⟨k, hbits⟩ := hshear b hallowed
      refine ⟨shift k.val⁻¹ w - w, shift_sub_mem_translateSpan U v _ hw, ?_⟩
      subst hupper
      have hrow : IsLeadingPosition
          (Fin.append (F.pairPolynomialCoordinates e w).1 (F.pairPolynomialCoordinates e w).2)
          (TwoLayerMonomial.position (.upper, a)) := hlead
      show IsLeadingPosition
        (stackingEquiv (F.pairPolynomialCoordinates e (shift k.val⁻¹ w - w))) _
      rw [F.pairPolynomialCoordinates_shift_sub_kernel_monomial e k b hbits, stackingEquiv_apply]
      exact isLeadingPosition_append_monomialMul_of_upper hdisj hrow

theorem generated_six_of_translations_and_shears (e : I ≃ Fin 16)
    (hflip : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      ∃ k : F.blockKernel, ∀ j, F.displacement k (e.symm j) = monomialFunction (digitSet b) j)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  refine generated_of_leading_chains U M hM (F.twoLayerCoordinateVector e).toLinearMap
    (F.twoLayerCoordinateVector e).injective
    (fun a => AlgebraicNormalForm.commonChain (TwoLayerMonomial.positionEquiv.symm a)) ?_
  intro v _ a b hba hchain hlead
  rcases raisingRelation_or_raisingRelation_of_commonChain_eq hchain with hab | hba'
  · have hrun := RaisingRelation.runWord_raisingWord hab
    rw [← TwoLayerMonomial.positionEquiv.apply_symm_apply a] at hlead
    have h := F.exists_translate_hasLeading_of_run e hflip hshear v _ _ _ hrun v
      (mem_translateSpan_self U v) hlead
    rwa [TwoLayerMonomial.positionEquiv.apply_symm_apply] at h
  · have hle : a ≤ b := by
      have h := hba'.position_le
      rwa [← TwoLayerMonomial.coe_positionEquiv, TwoLayerMonomial.positionEquiv.apply_symm_apply,
        TwoLayerMonomial.positionEquiv.apply_symm_apply] at h
    exact ⟨v, mem_translateSpan_self U v, le_antisymm hba hle ▸ hlead⟩

end Erdos1162.CyclicBlockCoordinates
end M376

section M382
open Equiv

namespace Erdos1162.ExtraspecialPairConfiguration

def affineMap (β γ : ZMod 2) (w : Fin 3 → ZMod 2) : Perm (Fin 3 → ZMod 2) where
  toFun y := y + (β * y 1 + γ * y 2) • Pi.single 0 1 + w
  invFun y := y - w - (β * (y 1 - w 1) + γ * (y 2 - w 2)) • Pi.single 0 1
  left_inv y := by
    funext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
      ring
  right_inv y := by
    funext i
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
      ring

theorem affineMap_apply (β γ : ZMod 2) (w y : Fin 3 → ZMod 2) :
    affineMap β γ w y = y + (β * y 1 + γ * y 2) • Pi.single 0 1 + w :=
  rfl

theorem affineMap_zero_zero (w : Fin 3 → ZMod 2) : affineMap 0 0 w = Equiv.addRight w := by
  ext y : 1
  simp [affineMap_apply]

theorem affineMap_mul (β γ β' γ' : ZMod 2) (w w' : Fin 3 → ZMod 2) :
    affineMap β γ w * affineMap β' γ' w' =
      affineMap (β + β') (γ + γ') (w + w' + (β * w' 1 + γ * w' 2) • Pi.single 0 1) := by
  ext y i : 2
  fin_cases i <;>
    simp only [Perm.mul_apply, affineMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
    ring

theorem affineMap_inv (β γ : ZMod 2) (w : Fin 3 → ZMod 2) :
    (affineMap β γ w)⁻¹ = affineMap (-β) (-γ) (-w + (β * w 1 + γ * w 2) • Pi.single 0 1) := by
  rw [Equiv.Perm.inv_def]
  ext y i : 2
  fin_cases i <;>
    simp only [affineMap, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] <;>
    ring

def pairGroup : Subgroup (Perm (Fin 8)) where
  carrier := {σ | ∃ β γ : ZMod 2, ∃ w, pairPerm (affineMap β γ w) = σ}
  mul_mem' := by
    rintro _ _ ⟨β, γ, w, rfl⟩ ⟨β', γ', w', rfl⟩
    exact ⟨_, _, _, by rw [← affineMap_mul, map_mul]⟩
  one_mem' := ⟨0, 0, 0, by rw [affineMap_zero_zero]; exact pairTranslation_zero⟩
  inv_mem' := by
    rintro _ ⟨β, γ, w, rfl⟩
    exact ⟨_, _, _, by rw [← affineMap_inv, map_inv]⟩

theorem mem_pairGroup {σ : Perm (Fin 8)} :
    σ ∈ pairGroup ↔ ∃ β γ : ZMod 2, ∃ w, pairPerm (affineMap β γ w) = σ :=
  Iff.rfl

theorem pairTranslation_mem_pairGroup (w : Fin 3 → ZMod 2) : pairTranslation w ∈ pairGroup :=
  ⟨0, 0, w, by rw [affineMap_zero_zero, pairTranslation]⟩

def displacementSpace : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {a | ∃ c₀ c₂ c₃ : ZMod 2, ∀ j, a j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2}
  toAddSubmonoid.add_mem' := by
    rintro a a' ⟨c₀, c₂, c₃, ha⟩ ⟨c₀', c₂', c₃', ha'⟩
    refine ⟨c₀ + c₀', c₂ + c₂', c₃ + c₃', fun j => ?_⟩
    rw [Pi.add_apply, ha, ha']
    ring
  zero_mem' := ⟨0, 0, 0, fun j => by simp⟩
  smul_mem' := by
    rintro c a ⟨c₀, c₂, c₃, ha⟩
    refine ⟨c * c₀, c * c₂, c * c₃, fun j => ?_⟩
    rw [Pi.smul_apply, ha, smul_eq_mul]
    ring

theorem mem_displacementSpace {a : Fin 8 → ZMod 2} :
    a ∈ displacementSpace ↔
      ∃ c₀ c₂ c₃ : ZMod 2, ∀ j, a j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 :=
  Iff.rfl

theorem comp_mem_displacementSpace {σ : Perm (Fin 8)} (hσ : σ ∈ pairGroup)
    {a : Fin 8 → ZMod 2} (ha : a ∈ displacementSpace) : a ∘ σ ∈ displacementSpace := by
  obtain ⟨β, γ, w, rfl⟩ := hσ
  obtain ⟨c₀, c₂, c₃, ha⟩ := ha
  refine ⟨c₀ + c₂ * w 1 + c₃ * w 2, c₂, c₃, fun j => ?_⟩
  rw [Function.comp_apply, ha, pairLabel_pairPerm, affineMap_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), mul_zero, add_zero]
  ring

def pairSumBasis : Fin 3 → Fin 8 → ZMod 2 :=
  ![fun _ => 1, labelCoordinate 1, labelCoordinate 2]

theorem linearIndependent_pairSumBasis : LinearIndependent (ZMod 2) pairSumBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, ![a, b, c] = g :=
    ⟨g 0, g 1, g 2, by ext i; fin_cases i <;> rfl⟩
  revert a b c
  decide +kernel

theorem span_range_pairSumBasis :
    Submodule.span (ZMod 2) (Set.range pairSumBasis) = displacementSpace := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    have h : ∀ i : Fin 3, ∃ c₀ c₂ c₃ : ZMod 2,
        ∀ j, pairSumBasis i j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
      decide +kernel
    exact h i
  · rintro a ⟨c₀, c₂, c₃, ha⟩
    have h : a = c₀ • pairSumBasis 0 + c₂ • pairSumBasis 1 + c₃ • pairSumBasis 2 := by
      funext j
      rw [ha]
      simp [pairSumBasis, labelCoordinate]
    rw [h]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

def generatorPerm : Fin 7 → Perm (Fin 8) :=
  ![1, 1, 1, pairTranslation (Pi.single 1 1), pairTranslation (Pi.single 2 1),
    pairPerm (affineMap 1 0 0), pairPerm (affineMap 0 1 0)]

def generatorDisplacement : Fin 7 → Fin 8 → ZMod 2 :=
  ![fun _ => 1, labelCoordinate 1, labelCoordinate 2, 0, 0, 0, 0]

def generatorOperator (k : Fin 7) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  binaryPairAffineRow (generatorPerm k) (generatorDisplacement k)

theorem generatorPerm_mem_pairGroup (k : Fin 7) : generatorPerm k ∈ pairGroup := by
  fin_cases k
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact pairTranslation_mem_pairGroup _
  · exact pairTranslation_mem_pairGroup _
  · exact ⟨1, 0, 0, rfl⟩
  · exact ⟨0, 1, 0, rfl⟩

theorem generatorDisplacement_mem_displacementSpace (k : Fin 7) :
    generatorDisplacement k ∈ displacementSpace := by
  have h : ∀ k : Fin 7, ∃ c₀ c₂ c₃ : ZMod 2,
      ∀ j, generatorDisplacement k j = c₀ + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
    decide +kernel
  exact h k

def columnCode : Fin 8 → Fin 10 → ℕ :=
  ![![65280, 26112, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26112, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65280, 26113, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26113, 30720, 129, 65, 33, 17, 9, 5, 3],
    ![65280, 26112, 30721, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26112, 30721, 129, 65, 33, 17, 9, 5, 3],
    ![65280, 26113, 30721, 129, 65, 33, 17, 9, 5, 3],
    ![65281, 26113, 30721, 129, 65, 33, 17, 9, 5, 3]]

theorem digitVector_columnCode : ∀ (p : Fin 8) (b : Fin 10),
    digitVector 16 (columnCode p b) = parityGraphColumn pairSumBasis (digitVector 3 p) b := by
  decide +kernel

def columnInclusion (p : Fin 8) : (Fin 10 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (columnCode p)

theorem columnInclusion_single (p : Fin 8) (b : Fin 10) :
    columnInclusion p (Pi.single b 1) = parityGraphColumn pairSumBasis (digitVector 3 p) b := by
  rw [columnInclusion, linearMapOfCodes_single, digitVector_columnCode]

theorem range_columnInclusion (p : Fin 8) :
    LinearMap.range (columnInclusion p) = parityGraph pairSumBasis (digitVector 3 p) := by
  rw [columnInclusion, range_linearMapOfCodes, ← span_range_parityGraphColumn]
  exact congrArg _ (congrArg Set.range (funext (digitVector_columnCode p)))

theorem columnInclusion_injective (p : Fin 8) : Function.Injective (columnInclusion p) := by
  rw [columnInclusion, linearMapOfCodes_injective_iff, funext (digitVector_columnCode p)]
  exact linearIndependent_parityGraphColumn linearIndependent_pairSumBasis _

def certificateGenerator : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 4],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3],
    ![0, 0, 0, 1, 3, 3, 3]]

def certificateColumn : Fin 7 → Fin 7 → Fin 10 :=
  ![![0, 1, 2, 2, 0, 1, 4],
    ![0, 1, 2, 2, 1, 4, 1],
    ![0, 1, 2, 2, 0, 1, 4],
    ![0, 1, 2, 2, 1, 2, 4],
    ![0, 1, 2, 2, 0, 1, 4],
    ![0, 1, 2, 2, 1, 2, 4],
    ![0, 1, 2, 2, 0, 1, 4]]

def certificateCode : Fin 7 → Fin 7 → ℕ :=
  ![![255, 102, 120, 96, 5, 65280, 85],
    ![255, 102, 120, 96, 65285, 85, 17],
    ![255, 102, 120, 96, 5, 65285, 85],
    ![255, 102, 120, 96, 65280, 5, 85],
    ![255, 102, 120, 96, 5, 65280, 85],
    ![255, 102, 120, 96, 65285, 5, 85],
    ![255, 102, 120, 96, 5, 65285, 85]]

def certificateMap (q : Fin 7) : (Fin 7 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (certificateCode q)

private def p382_certificateLeftInverseCode : Fin 7 → Fin 16 → ℕ :=
  ![![15, 21, 31, 92, 80, 8, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 67, 79, 119, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 92, 80, 8, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0],
    ![15, 37, 47, 108, 96, 8, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 92, 80, 8, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0],
    ![15, 37, 47, 108, 96, 8, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0],
    ![15, 21, 31, 92, 80, 8, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0]]

private theorem p382_certificateLeftInverse_apply : ∀ (q : Fin 7) (j : Fin 7),
    linearMapOfCodes 7 (p382_certificateLeftInverseCode q) (digitVector 16 (certificateCode q j)) =
      Pi.single j 1 := by
  decide +kernel

theorem certificateMap_injective (q : Fin 7) : Function.Injective (certificateMap q) :=
  linearMapOfCodes_injective_of_apply_digitVector 16 _ _ (p382_certificateLeftInverse_apply q)

theorem generatorOperator_columnInclusion_sub : ∀ (q : Fin 7) (j : Fin 7),
    generatorOperator (certificateGenerator q j)
        (columnInclusion q.succ (Pi.single (certificateColumn q j) 1)) -
      columnInclusion q.succ (Pi.single (certificateColumn q j) 1) =
      certificateMap q (Pi.single j 1) := by
  decide +kernel

theorem exists_displacementCertificate (q : Fin 7) :
    ∃ D : (Fin 7 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2, Function.Injective D ∧
      ∃ (k : Fin 7 → Fin 7) (b : Fin 7 → Fin 10), ∀ j,
        generatorOperator (k j) (columnInclusion q.succ (Pi.single (b j) 1)) -
          columnInclusion q.succ (Pi.single (b j) 1) = D (Pi.single j 1) :=
  ⟨certificateMap q, certificateMap_injective q, certificateGenerator q, certificateColumn q,
    generatorOperator_columnInclusion_sub q⟩

theorem exists_linearIndependent_generatorOperator_sub {φ : Fin 3 → ZMod 2} (hφ : φ ≠ 0) :
    ∃ (k : Fin 7 → Fin 7) (b : Fin 7 → Fin 10), LinearIndependent (ZMod 2) fun j =>
      generatorOperator (k j) (parityGraphColumn pairSumBasis φ (b j)) -
        parityGraphColumn pairSumBasis φ (b j) := by
  obtain ⟨p, rfl⟩ := (digitVector_bijective 3).2 φ
  obtain ⟨q, rfl⟩ : ∃ q : Fin 7, q.succ = p := by
    refine ⟨p.pred fun h => hφ ?_, Fin.succ_pred _ _⟩
    subst h
    decide +kernel
  refine ⟨certificateGenerator q, certificateColumn q, ?_⟩
  have h := (Pi.basisFun (ZMod 2) (Fin 7)).linearIndependent.map' (certificateMap q)
    (LinearMap.ker_eq_bot.mpr (certificateMap_injective q))
  simpa only [← columnInclusion_single, generatorOperator_columnInclusion_sub, Function.comp_def,
    Pi.basisFun_apply] using h

end Erdos1162.ExtraspecialPairConfiguration
end M382

section M383
open Equiv

namespace Erdos1162.RegularPairConfiguration

def pairGroup : Subgroup (Perm (Fin 8)) where
  carrier := Set.range pairTranslation
  mul_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w + w', pairTranslation_add w w'⟩
  one_mem' := ⟨0, pairTranslation_zero⟩
  inv_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨-w, pairTranslation_neg w⟩

theorem mem_pairGroup {σ : Perm (Fin 8)} : σ ∈ pairGroup ↔ ∃ w, pairTranslation w = σ :=
  Iff.rfl

def displacementSpace : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {a | ∃ c₀ c₁ c₂ c₃ : ZMod 2,
    ∀ j, a j = c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2}
  toAddSubmonoid.add_mem' := by
    rintro a a' ⟨c₀, c₁, c₂, c₃, ha⟩ ⟨c₀', c₁', c₂', c₃', ha'⟩
    refine ⟨c₀ + c₀', c₁ + c₁', c₂ + c₂', c₃ + c₃', fun j => ?_⟩
    rw [Pi.add_apply, ha, ha']
    ring
  zero_mem' := ⟨0, 0, 0, 0, fun j => by simp⟩
  smul_mem' := by
    rintro c a ⟨c₀, c₁, c₂, c₃, ha⟩
    refine ⟨c * c₀, c * c₁, c * c₂, c * c₃, fun j => ?_⟩
    rw [Pi.smul_apply, ha, smul_eq_mul]
    ring

theorem mem_displacementSpace {a : Fin 8 → ZMod 2} :
    a ∈ displacementSpace ↔ ∃ c₀ c₁ c₂ c₃ : ZMod 2,
      ∀ j, a j = c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 :=
  Iff.rfl

theorem comp_mem_displacementSpace {σ : Perm (Fin 8)} (hσ : σ ∈ pairGroup)
    {a : Fin 8 → ZMod 2} (ha : a ∈ displacementSpace) : a ∘ σ ∈ displacementSpace := by
  obtain ⟨w, rfl⟩ := hσ
  obtain ⟨c₀, c₁, c₂, c₃, ha⟩ := ha
  refine ⟨c₀ + c₁ * w 0 + c₂ * w 1 + c₃ * w 2, c₁, c₂, c₃, fun j => ?_⟩
  rw [Function.comp_apply, ha, pairLabel_pairTranslation]
  simp only [Pi.add_apply]
  ring

def pairSumBasis : Fin 1 → Fin 8 → ZMod 2 :=
  ![fun _ => 1]

theorem linearIndependent_pairSumBasis : LinearIndependent (ZMod 2) pairSumBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg 0
  fin_cases i
  simpa [pairSumBasis] using h

def generatorPerm : Fin 7 → Perm (Fin 8) :=
  ![1, 1, 1, 1, pairTranslation (Pi.single 0 1), pairTranslation (Pi.single 1 1),
    pairTranslation (Pi.single 2 1)]

def generatorDisplacement : Fin 7 → Fin 8 → ZMod 2 :=
  ![fun _ => 1, labelCoordinate 0, labelCoordinate 1, labelCoordinate 2, 0, 0, 0]

def generatorOperator (k : Fin 7) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  binaryPairAffineRow (generatorPerm k) (generatorDisplacement k)

theorem generatorPerm_mem_pairGroup (k : Fin 7) : generatorPerm k ∈ pairGroup := by
  fin_cases k
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact pairGroup.one_mem
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem generatorDisplacement_mem_displacementSpace (k : Fin 7) :
    generatorDisplacement k ∈ displacementSpace := by
  have h : ∀ k : Fin 7, ∃ c₀ c₁ c₂ c₃ : ZMod 2, ∀ j, generatorDisplacement k j =
      c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
    decide +kernel
  exact h k

def columnCode : Fin 2 → Fin 8 → ℕ :=
  ![![65280, 129, 65, 33, 17, 9, 5, 3], ![65281, 129, 65, 33, 17, 9, 5, 3]]

theorem digitVector_columnCode : ∀ (p : Fin 2) (b : Fin 8),
    digitVector 16 (columnCode p b) = parityGraphColumn pairSumBasis (digitVector 1 p) b := by
  decide +kernel

def columnInclusion (p : Fin 2) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (columnCode p)

theorem columnInclusion_single (p : Fin 2) (b : Fin 8) :
    columnInclusion p (Pi.single b 1) = parityGraphColumn pairSumBasis (digitVector 1 p) b := by
  rw [columnInclusion, linearMapOfCodes_single, digitVector_columnCode]

theorem range_columnInclusion (p : Fin 2) :
    LinearMap.range (columnInclusion p) = parityGraph pairSumBasis (digitVector 1 p) := by
  rw [columnInclusion, range_linearMapOfCodes, ← span_range_parityGraphColumn]
  exact congrArg _ (congrArg Set.range (funext (digitVector_columnCode p)))

theorem columnInclusion_injective (p : Fin 2) : Function.Injective (columnInclusion p) := by
  rw [columnInclusion, linearMapOfCodes_injective_iff, funext (digitVector_columnCode p)]
  exact linearIndependent_parityGraphColumn linearIndependent_pairSumBasis _

def certificateGenerator : Fin 1 → Fin 5 → Fin 7 :=
  ![![0, 1, 2, 3, 4]]

def certificateColumn : Fin 1 → Fin 5 → Fin 8 :=
  ![![0, 0, 0, 0, 0]]

def certificateCode : Fin 1 → Fin 5 → ℕ :=
  ![![255, 170, 102, 120, 129]]

def certificateMap (q : Fin 1) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  linearMapOfCodes 16 (certificateCode q)

private def p383_certificateLeftInverseCode : Fin 1 → Fin 16 → ℕ :=
  ![![16, 10, 19, 21, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private theorem p383_certificateLeftInverse_apply : ∀ (q : Fin 1) (j : Fin 5),
    linearMapOfCodes 5 (p383_certificateLeftInverseCode q) (digitVector 16 (certificateCode q j)) =
      Pi.single j 1 := by
  decide +kernel

theorem certificateMap_injective (q : Fin 1) : Function.Injective (certificateMap q) :=
  linearMapOfCodes_injective_of_apply_digitVector 16 _ _ (p383_certificateLeftInverse_apply q)

theorem generatorOperator_columnInclusion_sub : ∀ (q : Fin 1) (j : Fin 5),
    generatorOperator (certificateGenerator q j)
        (columnInclusion q.succ (Pi.single (certificateColumn q j) 1)) -
      columnInclusion q.succ (Pi.single (certificateColumn q j) 1) =
      certificateMap q (Pi.single j 1) := by
  decide +kernel

theorem exists_displacementCertificate (q : Fin 1) :
    ∃ D : (Fin 5 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2, Function.Injective D ∧
      ∃ (k : Fin 5 → Fin 7) (b : Fin 5 → Fin 8), ∀ j,
        generatorOperator (k j) (columnInclusion q.succ (Pi.single (b j) 1)) -
          columnInclusion q.succ (Pi.single (b j) 1) = D (Pi.single j 1) :=
  ⟨certificateMap q, certificateMap_injective q, certificateGenerator q, certificateColumn q,
    generatorOperator_columnInclusion_sub q⟩

theorem exists_linearIndependent_generatorOperator_sub {φ : Fin 1 → ZMod 2} (hφ : φ ≠ 0) :
    ∃ (k : Fin 5 → Fin 7) (b : Fin 5 → Fin 8), LinearIndependent (ZMod 2) fun j =>
      generatorOperator (k j) (parityGraphColumn pairSumBasis φ (b j)) -
        parityGraphColumn pairSumBasis φ (b j) := by
  obtain ⟨p, rfl⟩ := (digitVector_bijective 1).2 φ
  obtain ⟨q, rfl⟩ : ∃ q : Fin 1, q.succ = p := by
    refine ⟨p.pred fun h => hφ ?_, Fin.succ_pred _ _⟩
    subst h
    decide +kernel
  refine ⟨certificateGenerator q, certificateColumn q, ?_⟩
  have h := (Pi.basisFun (ZMod 2) (Fin 5)).linearIndependent.map' (certificateMap q)
    (LinearMap.ker_eq_bot.mpr (certificateMap_injective q))
  simpa only [← columnInclusion_single, generatorOperator_columnInclusion_sub, Function.comp_def,
    Pi.basisFun_apply] using h

end Erdos1162.RegularPairConfiguration
end M383

section M385
namespace Erdos1162.BinaryRegularParityZeroOrbitWitness

open Equiv
open scoped BigOperators

set_option maxRecDepth 16000 in
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def decode {n : ℕ} (w : BitVec n) (i : Fin n) : ZMod 2 :=
  (w.getLsbD i.val).toNat

set_option maxRecDepth 16000 in
def projectionOf {q : ℕ} (m : Fin q → Finset (Fin 16)) :
    BinaryPairRows →ₗ[ZMod 2] (Fin q → ZMod 2) where
  toFun v i := ∑ j ∈ m i, v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

set_option maxRecDepth 16000 in
def projection : BinaryPairRows →ₗ[ZMod 2] BinaryEightRows :=
  projectionOf ![{0,1,2,3,4,5,6,7},{8,15},{9,15},{10,15},{11,15},{12,15},{13,15},{14,15}]

set_option maxRecDepth 16000 in
def radicalProjection : BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  projectionOf ![{0,5,6,7},{1,4,6,7},{2,4,5,7},{3,4,5,6},
    {8},{9},{10},{11},{12},{13},{14},{15}]

set_option maxRecDepth 16000 in
def state : Submodule (ZMod 2) BinaryPairRows := projection.ker

set_option maxRecDepth 16000 in
def radical : Submodule (ZMod 2) BinaryPairRows := radicalProjection.ker

def sectionMap : BinaryEightRows →ₗ[ZMod 2] BinaryPairRows where
  toFun v := Fin.append (fun j : Fin 8 => if j = 0 then v 0 else 0)
    (fun j : Fin 8 => if h : j.val < 7 then v ⟨j.val + 1, by omega⟩ else 0)
  map_add' v w := by
    funext b
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.add_apply]
      split <;> simp
    · simp only [Fin.append_right, Pi.add_apply]
      split <;> simp
  map_smul' c v := by
    funext b
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
      split <;> simp
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]
      split <;> simp

set_option maxRecDepth 16000 in
def pairPermTable : Fin 7 → Fin 8 → Fin 8 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 5, 6, 7],
  ![7, 2, 1, 4, 3, 6, 5, 0], ![6, 3, 4, 1, 2, 7, 0, 5]]

set_option maxRecDepth 16000 in
def offsetCodes : Fin 7 → BitVec 8 := ![0, 255, 225, 210, 180, 0, 0]

theorem pairPermTable_involution : ∀ i j, pairPermTable i (pairPermTable i j) = j := by
  decide +kernel

set_option maxRecDepth 16000 in
def top (i : Fin 7) : Perm (Fin 8) where
  toFun := pairPermTable i
  invFun := pairPermTable i
  left_inv := pairPermTable_involution i
  right_inv := pairPermTable_involution i

set_option maxRecDepth 16000 in
def offset (i : Fin 7) : BinaryEightRows := decode (offsetCodes i)

def act (i : Fin 7) : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  binaryPairAffineRow (top i) (offset i)

set_option maxRecDepth 16000 in
private theorem projection_section_basis : ∀ j : Fin 8,
    projection (sectionMap (Pi.single j 1)) = Pi.single j 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem ext_one_basis {n k : ℕ}
    (f g : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) : f = g := by
  apply LinearMap.pi_ext
  intro j b
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · simp
  · exact h j

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem projection_section (c : BinaryEightRows) : projection (sectionMap c) = c := by
  have h := ext_one_basis (projection.comp sectionMap) LinearMap.id projection_section_basis
  exact congrArg (fun f : BinaryEightRows →ₗ[ZMod 2] BinaryEightRows => f c) h

set_option maxRecDepth 16000 in
private def remainder : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  LinearMap.id - sectionMap.comp projection

set_option maxRecDepth 16000 in
theorem remainder_mem_state (v : BinaryPairRows) : v - sectionMap (projection v) ∈ state := by
  change projection (v - sectionMap (projection v)) = 0
  rw [map_sub, projection_section, sub_self]

set_option maxRecDepth 16000 in
private def p385_displacement (i : Fin 7) : BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  radicalProjection.comp (((act i) - LinearMap.id).comp remainder)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem displacement_basis : ∀ i : Fin 7, ∀ j : Fin 16,
    p385_displacement i (Pi.single j 1) = 0 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
theorem displacement_mem_radical (i : Fin 7) {v : BinaryPairRows} (hv : v ∈ state) :
    act i v - v ∈ radical := by
  change projection v = 0 at hv
  have he := ext_one_basis (p385_displacement i) 0 (displacement_basis i)
  have hz := congrArg (fun f : BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) => f v) he
  change radicalProjection (act i (v - sectionMap (projection v)) -
    (v - sectionMap (projection v))) = 0 at hz
  rw [hv, map_zero, sub_zero] at hz
  exact hz

set_option maxRecDepth 16000 in
def selectedPairs : Fin 128 → Fin 7 × Fin 7 := ![
  (5, 6), (1, 5), (1, 5), (1, 2), (1, 5), (1, 2), (1, 3), (1, 2),
  (1, 5), (1, 2), (1, 3), (1, 2), (1, 4), (1, 2), (1, 3), (1, 2),
  (1, 5), (1, 2), (1, 4), (1, 2), (1, 3), (1, 2), (1, 3), (1, 2),
  (1, 3), (1, 2), (1, 3), (1, 2), (1, 3), (1, 2), (3, 4), (1, 3),
  (1, 5), (1, 4), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 4), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (2, 4), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 4),
  (1, 5), (1, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (2, 3), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 3),
  (1, 3), (1, 3), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (2, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 5)
]

set_option maxRecDepth 16000 in
def selectedRows (c : BitVec 8) : Fin 3 → Fin 7 :=
  let p := selectedPairs ⟨c.toNat / 2, by have := c.isLt; omega⟩
  ![0,p.1,p.2]

set_option maxRecDepth 16000 in
def separated (c : BitVec 8) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    radicalProjection (act (selectedRows c i) (sectionMap (decode c)) -
      act (selectedRows c j) (sectionMap (decode c))) ≠ 0

set_option maxRecDepth 16000 in
instance (c : BitVec 8) : Decidable (separated c) := by unfold separated; infer_instance

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 16000 in
private theorem selectedRows_checked : ∀ c : Fin 256, c ≠ 0 → separated (BitVec.ofFin c) := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem quotient_decode (c : BinaryEightRows) :
    ∃ w : Fin 256, decode (BitVec.ofFin w) = c := by
  let a : Fin 8 → Bool := fun i => decide (c i = 1)
  let w : BitVec 8 := (BitVec.ofBoolListLE (List.ofFn a)).cast (by simp)
  refine ⟨w.toFin, funext fun i => ?_⟩
  change (w.getLsbD i.val).toNat = c i
  simp only [w, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some, a]
  exact (show ∀ x : ZMod 2, (decide (x = 1)).toNat = x by decide +kernel) (c i)

set_option maxRecDepth 16000 in
theorem exists_three_rows (v : BinaryPairRows) (hv : v ∉ state) :
    ∃ r : Fin 3 → Fin 7, ∀ i j : Fin 3, i ≠ j → act (r i) v + act (r j) v ∉ radical := by
  obtain ⟨c,hc⟩ := quotient_decode (projection v)
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    apply hv
    change projection v = 0
    rw [← hc]
    decide +kernel
  let w := sectionMap (projection v)
  let z := v - w
  have hz : z ∈ state := remainder_mem_state v
  have hdecomp : v = z + w := (sub_add_cancel v w).symm
  have hs := selectedRows_checked c hc0
  refine ⟨selectedRows (BitVec.ofFin c), ?_⟩
  intro i j hij
  have hsep := hs i j hij
  rw [hc] at hsep
  let r := selectedRows (BitVec.ofFin c)
  have hi := displacement_mem_radical (r i) hz
  have hj := displacement_mem_radical (r j) hz
  have hdiff : act (r i) z - act (r j) z ∈ radical := by
    convert radical.sub_mem hi hj using 1
    abel
  have hchar (a b : BinaryPairRows) : a + b = a - b := by
    funext k
    exact (CharTwo.sub_eq_add (a k) (b k)).symm
  intro hm
  rw [hchar, hdecomp, map_add, map_add] at hm
  have hmove : act (r i) w - act (r j) w ∈ radical := by
    convert radical.sub_mem hm hdiff using 1
    abel
  exact hsep hmove

end Erdos1162.BinaryRegularParityZeroOrbitWitness
end M385

section M397
open scoped BigOperators

namespace Erdos1162.BinaryParityGraph

def parity : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun q := ∑ i, q i
  map_add' q r := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c q := by simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

private theorem parity_single (i : Fin 8) (c : ZMod 2) :
    parity (Pi.single i c) = c := by
  change (∑ j, Pi.single i c j) = c
  simp

def parityColumn (j : Fin 7) : Fin 8 → ZMod 2 :=
  Pi.single 0 1 + Pi.single j.rev.succ 1

private theorem parityColumn_mem (j : Fin 7) : parityColumn j ∈ parity.ker := by
  apply LinearMap.mem_ker.mpr
  rw [parityColumn, map_add, parity_single, parity_single]
  decide

private theorem span_parityColumns :
    Submodule.span (ZMod 2) (Set.range parityColumn) = parity.ker := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact parityColumn_mem j
  · intro q hq
    have hz := LinearMap.mem_ker.mp hq
    change (∑ i, q i) = 0 at hz
    rw [Fin.sum_univ_succ] at hz
    have hfirst : (∑ j : Fin 7, q j.succ) = q 0 :=
      (show ∀ a b : ZMod 2, a + b = 0 → b = a by decide) _ _ hz
    have hdecomp : (∑ j : Fin 7, q j.succ • parityColumn j.rev) = q := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [parityColumn, Finset.sum_apply, Pi.single_apply] using hfirst
      · rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [parityColumn]
        · intro k _ hk
          have hne : j.succ ≠ k.succ := fun he => hk (Fin.succ_inj.mp he).symm
          simp [parityColumn, hne]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
    rw [← hdecomp]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.rev, rfl⟩)

def columns {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2) (phi : Fin d → ZMod 2) :
    Fin (d+7) → Fin 16 → ZMod 2 :=
  Fin.addCases (fun j => Fin.append (Pi.single 0 (phi j)) (sumBasis j))
    (fun j => Fin.append (parityColumn j) (0 : Fin 8 → ZMod 2))

def matrix {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2) (phi : Fin d → ZMod 2) :
    (Fin (d+7) → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (columns sumBasis phi)

theorem matrix_eq_of_columns {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (phi : Fin d → ZMod 2)
    (D : (Fin (d+7) → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2))
    (h : ∀ j, D (Pi.single j 1) = columns sumBasis phi j) : matrix sumBasis phi = D := by
  apply (Pi.basisFun (ZMod 2) (Fin (d+7))).ext
  intro j
  simpa only [Pi.basisFun_apply, matrix, Fintype.linearCombination_apply_single, one_smul]
    using (h j).symm

private def lower : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castAdd 8)

private def upper : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.natAdd 8)

private def includeLower : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun q := Fin.append q (0 : Fin 8 → ZMod 2)
  map_add' q r := by
    let L : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
      LinearMap.pi (Fin.append (LinearMap.proj (R := ZMod 2)) (fun _ : Fin 8 => 0))
    have hL (s : Fin 8 → ZMod 2) : L s = Fin.append s (0 : Fin 8 → ZMod 2) := by
      funext i
      refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
      · simp only [L, LinearMap.pi_apply, Fin.append_left, LinearMap.proj_apply]
      · simp only [L, LinearMap.pi_apply, Fin.append_right, LinearMap.zero_apply, Pi.zero_apply]
    simpa only [hL] using L.map_add q r
  map_smul' c q := by
    let L : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
      LinearMap.pi (Fin.append (LinearMap.proj (R := ZMod 2)) (fun _ : Fin 8 => 0))
    have hL (s : Fin 8 → ZMod 2) : L s = Fin.append s (0 : Fin 8 → ZMod 2) := by
      funext i
      refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
      · simp only [L, LinearMap.pi_apply, Fin.append_left, LinearMap.proj_apply]
      · simp only [L, LinearMap.pi_apply, Fin.append_right, LinearMap.zero_apply, Pi.zero_apply]
    simpa only [hL, RingHom.id_apply] using L.map_smul c q

private theorem eq_append_of_layers {v : Fin 16 → ZMod 2} {q s : Fin 8 → ZMod 2}
    (hq : lower v = q) (hs : upper v = s) : v = Fin.append q s := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact congrFun hq j
  · rw [Fin.append_right]
    exact congrFun hs j

private theorem lower_includeLower (q : Fin 8 → ZMod 2) : lower (includeLower q) = q := by
  funext i
  exact Fin.append_left _ _ _

private theorem upper_includeLower (q : Fin 8 → ZMod 2) : upper (includeLower q) = 0 := by
  funext i
  exact Fin.append_right _ _ _

private theorem includeLower_mem_matrix {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (phi : Fin d → ZMod 2) {q : Fin 8 → ZMod 2} (hq : q ∈ parity.ker) :
    includeLower q ∈ (matrix sumBasis phi).range := by
  have hmap : parity.ker.map includeLower ≤ (matrix sumBasis phi).range := by
    rw [← span_parityColumns, Submodule.map_span, matrix, Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨Fin.natAdd d j, ?_⟩
    simp only [columns, Fin.addCases_right]
    rfl
  exact hmap (Submodule.mem_map.mpr ⟨q, hq, rfl⟩)

private theorem sum_range_le_map_upper {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (phi : Fin d → ZMod 2) :
    (Fintype.linearCombination (ZMod 2) sumBasis).range ≤ (matrix sumBasis phi).range.map upper := by
  rw [Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine Submodule.mem_map.mpr ⟨columns sumBasis phi (j.castAdd 7), ?_, ?_⟩
  · rw [matrix, Fintype.range_linearCombination]
    exact Submodule.subset_span ⟨j.castAdd 7, rfl⟩
  · funext i
    change columns sumBasis phi (j.castAdd 7) (i.natAdd 8) = _
    simp only [columns, Fin.addCases_left, Fin.append_right]

private theorem exists_eq_matrix_range {d : ℕ} (R : Submodule (ZMod 2) (Fin 16 → ZMod 2))
    (sumBasis : Fin d → Fin 8 → ZMod 2)
    (hS : R.map upper = (Fintype.linearCombination (ZMod 2) sumBasis).range)
    (hL : R.comap includeLower = parity.ker) :
    ∃ phi : Fin d → ZMod 2, R = (matrix sumBasis phi).range := by
  classical
  have hlift (j : Fin d) : ∃ x ∈ R, upper x = sumBasis j := by
    have hj : sumBasis j ∈ R.map upper := by
      rw [hS, Fintype.range_linearCombination]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact Submodule.mem_map.mp hj
  choose lift hLift hUpper using hlift
  let phi (j : Fin d) := parity (lower (lift j))
  have hcol (j : Fin (d+7)) : columns sumBasis phi j ∈ R := by
    refine Fin.addCases (m := d) (n := 7) (fun i => ?_) (fun i => ?_) j
    · let q := lower (lift i) - Pi.single 0 (phi i)
      have hq : q ∈ parity.ker := LinearMap.mem_ker.mpr (by
        change parity (lower (lift i) - Pi.single 0 (phi i)) = 0
        rw [map_sub, parity_single]
        exact sub_self _)
      have hqR : includeLower q ∈ R := by
        change q ∈ R.comap includeLower
        rw [hL]
        exact hq
      have hEq : lift i - includeLower q = columns sumBasis phi (i.castAdd 7) := by
        simp only [columns, Fin.addCases_left]
        apply eq_append_of_layers
        · rw [map_sub, lower_includeLower]
          exact sub_sub_cancel _ _
        · rw [map_sub, upper_includeLower, sub_zero, hUpper]
      exact hEq ▸ R.sub_mem (hLift i) hqR
    · rw [columns, Fin.addCases_right]
      change parityColumn i ∈ R.comap includeLower
      rw [hL]
      exact parityColumn_mem i
  have hle : (matrix sumBasis phi).range ≤ R := by
    rw [matrix, Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hcol j
  refine ⟨phi, le_antisymm ?_ hle⟩
  intro x hx
  have hxu : upper x ∈ (Fintype.linearCombination (ZMod 2) sumBasis).range := by
    rw [← hS]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp (sum_range_le_map_upper sumBasis phi hxu)
  have hz : upper (x-v) = 0 := by rw [map_sub, he, sub_self]
  have hEq : x-v = includeLower (lower (x-v)) := eq_append_of_layers rfl hz
  have hq : lower (x-v) ∈ parity.ker := by
    rw [← hL]
    change includeLower (lower (x-v)) ∈ R
    rw [← hEq]
    exact R.sub_mem hx (hle hv)
  have hm := includeLower_mem_matrix sumBasis phi hq
  rw [← hEq] at hm
  simpa only [sub_add_cancel] using (matrix sumBasis phi).range.add_mem hm hv

private theorem mem_matrix_zero {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (v : Fin 16 → ZMod 2) (hpar : parity (lower v) = 0)
    (hS : upper v ∈ (Fintype.linearCombination (ZMod 2) sumBasis).range) :
    v ∈ (matrix sumBasis 0).range := by
  let R := (matrix sumBasis 0).range
  obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp (sum_range_le_map_upper sumBasis 0 hS)
  have hRy : parity (lower y) = 0 := by
    have hle : R ≤ (parity.comp lower).ker := by
      change (matrix sumBasis 0).range ≤ _
      rw [matrix, Fintype.range_linearCombination]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine Fin.addCases (m := d) (n := 7) (fun i => ?_) (fun i => ?_) j
      · apply LinearMap.mem_ker.mpr
        change parity (lower (columns sumBasis 0 (i.castAdd 7))) = 0
        have hl : lower (columns sumBasis 0 (i.castAdd 7)) = Pi.single 0 (0 : ZMod 2) := by
          funext k
          change columns sumBasis 0 (i.castAdd 7) (k.castAdd 8) = _
          simp only [columns, Fin.addCases_left, Fin.append_left, Pi.zero_apply]
        rw [hl, parity_single]
      · rw [columns, Fin.addCases_right]
        apply LinearMap.mem_ker.mpr
        change parity (lower (includeLower (parityColumn i))) = 0
        rw [lower_includeLower]
        exact LinearMap.mem_ker.mp (parityColumn_mem i)
    exact LinearMap.mem_ker.mp (hle hy)
  have hz : upper (v-y) = 0 := by rw [map_sub, hye, sub_self]
  have hEq : v-y = includeLower (lower (v-y)) := eq_append_of_layers rfl hz
  have hq : lower (v-y) ∈ parity.ker := LinearMap.mem_ker.mpr (by
    rw [map_sub, map_sub, hpar, hRy, sub_zero])
  have hm := includeLower_mem_matrix sumBasis 0 hq
  rw [← hEq] at hm
  simpa only [sub_add_cancel] using R.add_mem hm hy

end Erdos1162.BinaryParityGraph

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryParityGraph

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

private theorem upper_pairCoordinates (x : I → ZMod 2) :
    upper (E.pairCoordinates x) = E.pairSum x := by
  funext j
  exact E.pairCoordinates_right x j

private theorem lower_pairCoordinates (x : I → ZMod 2) :
    lower (E.pairCoordinates x) = fun i => x (E.coordinateEquiv (i, 0)) := by
  funext j
  exact E.pairCoordinates_left x j

private theorem pairCoordinates_pairConstant (q : Fin 8 → ZMod 2) :
    E.pairCoordinates (E.pairConstant q) = includeLower q := by
  apply eq_append_of_layers
  · rw [E.lower_pairCoordinates]
    funext j
    change q (E.coordinateEquiv.symm (E.coordinateEquiv (j, 0))).1 = q j
    rw [E.coordinateEquiv.symm_apply_apply]
  · rw [E.upper_pairCoordinates]
    apply LinearMap.mem_ker.mp
    rw [E.pairSum_ker_eq_range_pairConstant]
    exact ⟨q, rfl⟩

theorem exists_pairCoordinates_eq_parityGraph {d : ℕ}
    (W : Submodule (ZMod 2) (I → ZMod 2)) (sumBasis : Fin d → Fin 8 → ZMod 2)
    (hS : E.pairSumLayer W = (Fintype.linearCombination (ZMod 2) sumBasis).range)
    (hL : E.pairConstantLayer W = parity.ker) :
    ∃ phi : Fin d → ZMod 2, W.map E.pairCoordinates = (matrix sumBasis phi).range := by
  apply exists_eq_matrix_range _ sumBasis
  · rw [← Submodule.map_comp]
    have he : upper.comp E.pairCoordinates = E.pairSum := LinearMap.ext E.upper_pairCoordinates
    rw [he]
    exact hS
  · rw [← hL]
    ext q
    change (includeLower q ∈ W.map E.pairCoordinates ↔ E.pairConstant q ∈ W)
    rw [← E.pairCoordinates_pairConstant]
    constructor
    · intro h
      obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp h
      exact E.pairCoordinates_injective he ▸ hv
    · exact fun h => Submodule.mem_map.mpr ⟨E.pairConstant q, h, rfl⟩

theorem mem_of_zero_parityGraph {d : ℕ}
    {W : Submodule (ZMod 2) (I → ZMod 2)} {sumBasis : Fin d → Fin 8 → ZMod 2}
    (hzero : W.map E.pairCoordinates = (matrix sumBasis 0).range)
    (v : I → ZMod 2) (hpar : parity (fun i => v (E.coordinateEquiv (i, 0))) = 0)
    (hS : E.pairSum v ∈ (Fintype.linearCombination (ZMod 2) sumBasis).range) : v ∈ W := by
  have hmem := mem_matrix_zero sumBasis (E.pairCoordinates v)
    (by simpa only [E.lower_pairCoordinates] using hpar)
    (by simpa only [E.upper_pairCoordinates] using hS)
  rw [← hzero] at hmem
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hmem
  exact E.pairCoordinates_injective he ▸ hw

end Erdos1162.CyclicBlockCoordinates
end M397

section M467
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.BoundedOrbitWords

abbrev OrbitMaps (b : ℕ) := Σ t : Fin (b+1), Fin b → Fin t.val

abbrev Fiber {b : ℕ} (f : OrbitMaps b) (i : Fin f.1.val) :=
  {x : Fin b // f.2 x = i}

abbrev Shape (C b : ℕ) :=
  {f : OrbitMaps b // ∀ i, Nonempty (Fiber f i) ∧ Nat.card (Fiber f i) < C}

abbrev Letters (P : (Y : Type) → Subgroup (Perm Y) → Prop) {C b : ℕ} (f : Shape C b) :=
  {U : ∀ i, Subgroup (Perm (Fiber f.val i)) //
    ∀ i, IsPretransitive (U i) (Fiber f.val i) ∧ P (Fiber f.val i) (U i)}

abbrev Word (P : (Y : Type) → Subgroup (Perm Y) → Prop) (C b : ℕ) :=
  Σ f : Shape C b, Letters P f

noncomputable def orbitNumber {b : ℕ} (H : Subgroup (Perm (Fin b))) :=
  Finite.equivFin (orbitRel.Quotient H (Fin b))

noncomputable def orbitLabel {b : ℕ} (H : Subgroup (Perm (Fin b))) (x : Fin b) :
    Fin (Nat.card (orbitRel.Quotient H (Fin b))) :=
  orbitNumber H (Quotient.mk'' x)

theorem orbitLabel_eq {b : ℕ} (H : Subgroup (Perm (Fin b))) (x y : Fin b) :
    orbitLabel H x = orbitLabel H y ↔ ∃ g : H, g.val y = x := by
  change orbitNumber H (Quotient.mk'' x) = orbitNumber H (Quotient.mk'' y) ↔ _
  exact (orbitNumber H).injective.eq_iff.trans Quotient.eq''

noncomputable def actualMap {b : ℕ} (H : Subgroup (Perm (Fin b))) : OrbitMaps b :=
  ⟨⟨_,Nat.lt_succ_of_le (card_orbitRel_quotient_le (G := H))⟩,orbitLabel H⟩

noncomputable def actualShape {C b : ℕ} (H : Subgroup (Perm (Fin b)))
    (hcut : HasOrbitCutoff C H) : Shape C b := by
  refine ⟨actualMap H,fun i => ?_⟩
  have hs : Function.Surjective (orbitLabel H) :=
    (orbitNumber H).surjective.comp Quotient.mk''_surjective
  obtain ⟨x,hx⟩ := hs i
  refine ⟨⟨⟨x,hx⟩⟩,?_⟩
  let e : Fiber (actualMap H) i ≃ orbit H x :=
    Equiv.subtypeEquivRight fun y => by
      change (orbitLabel H y = i) ↔ y ∈ orbit H x
      rw [← hx,orbitLabel_eq]
      exact MulAction.mem_orbit_iff.symm
  exact (Nat.card_congr e).trans_lt (hcut x)

noncomputable def restrict {b : ℕ} (H : Subgroup (Perm (Fin b)))
    (i : Fin (Nat.card (orbitRel.Quotient H (Fin b)))) : H →* Perm (Fiber (actualMap H) i) where
  toFun g := g.val.subtypePerm (fun x => by
    change (orbitLabel H (g.val x) = i) ↔ orbitLabel H x = i
    rw [(orbitLabel_eq H (g.val x) x).mpr ⟨g,rfl⟩])
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def actualWord {P : (Y : Type) → Subgroup (Perm Y) → Prop} {C b : ℕ}
    (G : Subgroup (Perm (Fin b))) (hcut : HasOrbitCutoff C G)
    (hP : ∀ i, P (Fiber (actualMap G) i) (restrict G i).range) : Word P C b := by
  refine ⟨actualShape G hcut,⟨fun i => (restrict G i).range,fun i => ⟨?_,hP i⟩⟩⟩
  let p := restrict G i
  change IsPretransitive p.range (Fiber (actualMap G) i)
  constructor
  intro x y
  obtain ⟨g,hg⟩ := (orbitLabel_eq G y.val x.val).mp (y.property.trans x.property.symm)
  exact ⟨p.rangeRestrict g,Subtype.ext hg⟩

noncomputable def actualProduct {b : ℕ} (G : Subgroup (Perm (Fin b))) :
    G →* ∀ i, (restrict G i).range :=
  MonoidHom.pi fun i => (restrict G i).rangeRestrict

theorem actualProduct_injective {b : ℕ} (G : Subgroup (Perm (Fin b))) :
    Function.Injective (actualProduct G) := by
  intro g h he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let i := orbitLabel G x
  let y : Fiber (actualMap G) i := ⟨x,rfl⟩
  change (fun i => (restrict G i).rangeRestrict g) =
    (fun i => (restrict G i).rangeRestrict h) at he
  exact congrArg (fun p : (restrict G i).range => (p.val y).val) (congrFun he i)

theorem actualProduct_range_subdirect {b : ℕ} (G : Subgroup (Perm (Fin b)))
    (i : Fin (Nat.card (orbitRel.Quotient G (Fin b)))) :
    Function.Surjective (fun s : (actualProduct G).range => s.val i) := by
  intro y
  obtain ⟨g,hg⟩ := (restrict G i).rangeRestrict_surjective y
  exact ⟨(actualProduct G).rangeRestrict g,hg⟩

noncomputable def realize {P : (Y : Type) → Subgroup (Perm Y) → Prop} {C b : ℕ}
    (q : Word P C b) : (∀ i, q.2.val i) →* Perm (Fin b) :=
  (Equiv.sigmaFiberEquiv q.1.val.2).permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sigmaCongrRightHom (Fiber q.1.val)).comp
      { toFun := fun g i => (g i).val
        map_one' := rfl
        map_mul' := fun _ _ => rfl })

theorem recover_actual {P : (Y : Type) → Subgroup (Perm Y) → Prop} {C b : ℕ}
    (G : Subgroup (Perm (Fin b))) (hcut : HasOrbitCutoff C G)
    (hP : ∀ i, P (Fiber (actualMap G) i) (restrict G i).range) :
    (actualProduct G).range.map (realize (actualWord G hcut hP)) = G := by
  have he : (realize (actualWord G hcut hP)).comp (actualProduct G) = G.subtype := by
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro x
    rfl
  exact (MonoidHom.range_comp _ _).symm.trans (he ▸ Subgroup.range_subtype G)

theorem sum_card_fibre {C b : ℕ} (f : Shape C b) :
    (∑ i : Fin f.val.1.val, Nat.card (Fiber f.val i)) = b :=
  Nat.card_sigma.symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv f.val.2)).trans (Nat.card_fin b))

private theorem shape_card_le (C b : ℕ) : Nat.card (Shape C b) ≤ (b+1)^(2*b) := by
  apply (Finite.card_subtype_le _).trans
  rw [Nat.card_sigma]
  have h (t : Fin (b+1)) : Nat.card (Fin b → Fin t.val) ≤ (b+1)^b := by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
    exact Nat.pow_le_pow_left t.isLt.le _
  calc
    _ ≤ ∑ _t : Fin (b+1), (b+1)^b := Finset.sum_le_sum (fun t _ => h t)
    _ = (b+1)*(b+1)^b := by simp
    _ = (b+1)^(b+1) := (pow_succ' (b+1) b).symm
    _ ≤ (b+1)^(2*b) := by
      by_cases hb : b = 0
      · simp [hb]
      · exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem subgroup_card_le {Y : Type} [Finite Y] (C : ℕ) (hC : Nat.card Y ≤ C) :
    Nat.card (Subgroup (Perm Y)) ≤ 2^C.factorial := by
  classical
  let := Fintype.ofFinite Y
  let code (U : Subgroup (Perm Y)) := (U : Set (Perm Y))
  have hi : Function.Injective code := SetLike.coe_injective
  apply (Nat.card_le_card_of_injective code hi).trans
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (Nat.factorial_le hC)

private theorem letters_card_le (P : (Y : Type) → Subgroup (Perm Y) → Prop)
    {C b : ℕ} (f : Shape C b) : Nat.card (Letters P f) ≤ (2^C.factorial)^b := by
  apply (Finite.card_subtype_le _).trans
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _i : Fin f.val.1.val, 2^C.factorial :=
      Finset.prod_le_prod (fun i _ => subgroup_card_le C (f.property i).2.le)
    _ = (2^C.factorial)^f.val.1.val := by simp
    _ ≤ (2^C.factorial)^b := Nat.pow_le_pow_right (by positivity) (by have := f.val.1.isLt; omega)

theorem word_card_le (P : (Y : Type) → Subgroup (Perm Y) → Prop) (C b : ℕ) :
    Nat.card (Word P C b) ≤ (b+1)^(2*b)*(2^C.factorial)^b := by
  classical
  let : Fintype (Shape C b) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _f : Shape C b, (2^C.factorial)^b := Finset.sum_le_sum (fun f _ => letters_card_le P f)
    _ = Nat.card (Shape C b)*(2^C.factorial)^b := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (shape_card_le C b)

end Erdos1162.BoundedOrbitWords
end M467

section M488
open Equiv MulAction

namespace Erdos1162

universe u v

private def levelBound (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * p ^ k

private theorem levelBound_succ_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : levelBound p (k + 1) ≤ p ^ k := by
  rcases k with _ | k
  · simp [levelBound]
  · calc levelBound p (k + 2) = 2 * p ^ k := rfl
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
      _ = p ^ (k + 1) := by ring

private theorem eq_bot_of_subsingleton {X : Type*} [Subsingleton X] {U : Subgroup (Perm X)}
    (N : Subgroup U) : N = ⊥ :=
  (Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subsingleton.elim x 1

private theorem normalGenerationNumber_le_levelBound {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ∀ {X : Type} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X], IsPGroup p U →
      Nat.card X = p ^ k → ∀ (N : Subgroup U) [N.Normal],
        normalGenerationNumber N ≤ levelBound p k := by
  induction k with
  | zero =>
    intro X _ U _ _ hX N _
    have : Subsingleton X := (Nat.card_eq_one_iff_unique.mp (by rw [hX, pow_zero])).1
    rw [eq_bot_of_subsingleton N, normalGenerationNumber_bot]
    exact le_rfl
  | succ k ih =>
    intro X _ U hU hUp hX N _
    have hp2 : 2 ≤ p := hp.out.two_le
    have hX1 : 1 < Nat.card X := hX ▸ Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt

    have hJk : Nat.card (Fin (p ^ k)) = p ^ k := Nat.card_fin _
    have hJ : Nat.card (Fin (p ^ k)) = Nat.card X / p := by
      rw [hJk, hX, pow_succ, Nat.mul_div_cancel _ hp.out.pos]
    obtain ⟨C, hCt, hCp⟩ := exists_cyclicBlockCoordinates_of_isPGroup hX1 hU hUp (Fin (p ^ k)) hJ
    have := hCt
    let π := C.blockPerm.rangeRestrict
    have hπ : Function.Surjective π := C.blockPerm.rangeRestrict_surjective
    have hNK : N ⊓ π.ker ≤ C.blockKernel := by
      rw [MonoidHom.ker_rangeRestrict]
      exact inf_le_right

    have : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have himg : normalGenerationNumber (N.map π) ≤ levelBound p k :=
      ih C.blockPerm.range hCp hJk (N.map π)
    rcases k with _ | k
    · 
      have hker : normalGenerationNumber (N ⊓ π.ker) ≤ 1 :=
        (C.normalGen_le_card (N ⊓ π.ker) hNK).trans_eq (by rw [Nat.card_fin, pow_zero])
      exact normalGenerationNumber_le_add_of_le π hπ N hker himg
    · 
      have hJ1 : 1 < Nat.card (Fin (p ^ (k + 1))) := by
        rw [Nat.card_fin]
        exact Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt
      obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup hJ1 hCt hCp
      have hz1 : z ≠ 1 := by
        rintro rfl
        rw [orderOf_one] at hzp
        exact hp.out.one_lt.ne hzp
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp z.2
      have hord : orderOf (C.blockPerm g) = p := by rw [hg, Subgroup.orderOf_coe, hzp]
      have hfree : ∀ j, C.blockPerm g j ≠ j := by
        rw [hg]
        exact apply_ne_of_mem_center hCt hz hz1
      have hker : normalGenerationNumber (N ⊓ π.ker) ≤ p ^ k :=
        (C.normalGen_le_div_of_free_top (N ⊓ π.ker) hNK g hord hfree).trans_eq
          (by rw [Nat.card_fin, pow_succ, Nat.mul_div_cancel _ hp.out.pos])
      calc normalGenerationNumber N ≤ p ^ k + levelBound p (k + 1) :=
            normalGenerationNumber_le_add_of_le π hπ N hker himg
        _ ≤ p ^ k + p ^ k := Nat.add_le_add_left (levelBound_succ_le hp2 k) _
        _ = levelBound p (k + 2) := by simp only [levelBound]; ring

private theorem normalGenerationNumber_mul_le_card {p : ℕ} [hp : Fact p.Prime] {X : Type}
    [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N * p ≤ Nat.card X := by

  rcases subsingleton_or_nontrivial X with hX | hX
  · rw [eq_bot_of_subsingleton N, normalGenerationNumber_bot, zero_mul]
    exact Nat.zero_le _

  obtain ⟨x⟩ := hX.to_nonempty
  obtain ⟨_ | k, hk⟩ := hU.card_orbit x
  · rw [orbit_eq_univ, Nat.card_univ, pow_zero] at hk
    exact absurd hk Finite.one_lt_card.ne'
  rw [orbit_eq_univ, Nat.card_univ] at hk
  calc normalGenerationNumber N * p ≤ p ^ k * p := Nat.mul_le_mul_right _
        ((normalGenerationNumber_le_levelBound (k + 1) U hU hk N).trans
          (levelBound_succ_le hp.out.two_le k))
    _ = Nat.card X := by rw [hk, pow_succ]

private theorem normalGenerationNumber_le_two_mul_card_div_sq_aux {p : ℕ} [hp : Fact p.Prime]
    {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (hX : Nat.card X ≠ p) (N : Subgroup U) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card X / p ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rcases isEmpty_or_nonempty X with hX' | hX'
  · rw [eq_bot_of_subsingleton N, normalGenerationNumber_bot, Nat.cast_zero]
    positivity

  obtain ⟨x⟩ := hX'
  obtain ⟨k, hk⟩ := hU.card_orbit x
  rw [orbit_eq_univ, Nat.card_univ] at hk
  have hd := normalGenerationNumber_le_levelBound k U hU hk N
  rcases k with _ | _ | k
  · rw [Nat.le_zero.mp hd, Nat.cast_zero]
    positivity
  · exact absurd (hk.trans (pow_one p)) hX
  · calc (normalGenerationNumber N : ℝ) ≤ (2 * p ^ k : ℕ) := by exact_mod_cast hd
      _ = 2 * Nat.card X / p ^ 2 := by
        rw [hk]
        push_cast
        field_simp
        ring

private theorem exists_numberedGroup_normalGenerationNumber_eq {p : ℕ} {P : Type u} {Z : Type v}
    [Group P] [MulAction P Z] [Finite Z] [FaithfulSMul P Z] [IsPretransitive P Z]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] :
    ∃ U : Subgroup (Perm (Fin (Nat.card Z))), IsPretransitive U (Fin (Nat.card Z)) ∧
      IsPGroup p U ∧
        ∃ M : Subgroup U, M.Normal ∧ normalGenerationNumber M = normalGenerationNumber N := by
  let e := Finite.equivFin Z
  let φ := numberedGroupEquiv P e
  exact ⟨numberedGroup P e, inferInstance, hP.of_equiv φ, N.map (φ : P →* numberedGroup P e),
    Subgroup.Normal.map inferInstance _ φ.surjective, normalGenerationNumber_map_equiv φ N⟩

theorem normalGenerationNumber_le_card_div_of_faithfulSMul {p : ℕ} [hp : Fact p.Prime] {P : Type*}
    {Z : Type*} [Group P] [MulAction P Z] [Finite Z] [FaithfulSMul P Z] [IsPretransitive P Z]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card Z / p := by
  obtain ⟨U, hU, hUp, M, hM, hMN⟩ := exists_numberedGroup_normalGenerationNumber_eq (Z := Z) hP N
  have := hU
  rw [← hMN, Nat.le_div_iff_mul_le hp.out.pos]
  simpa only [Nat.card_fin] using normalGenerationNumber_mul_le_card hUp M

theorem normalGenerationNumber_le_two_mul_card_div_sq_of_faithfulSMul {p : ℕ} [Fact p.Prime]
    {P : Type*} {Z : Type*} [Group P] [MulAction P Z] [Finite Z] [FaithfulSMul P Z]
    [IsPretransitive P Z] (hP : IsPGroup p P) (hZ : Nat.card Z ≠ p) (N : Subgroup P) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card Z / p ^ 2 := by
  obtain ⟨U, hU, hUp, M, hM, hMN⟩ := exists_numberedGroup_normalGenerationNumber_eq (Z := Z) hP N
  have := hU
  rw [← hMN]
  simpa only [Nat.card_fin] using
    normalGenerationNumber_le_two_mul_card_div_sq_aux hUp (by rwa [Nat.card_fin]) M

theorem normalGenerationNumber_le_card_div_of_isPGroup {p : ℕ} [Fact p.Prime] {X : Type*}
    [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ Nat.card X / p :=
  normalGenerationNumber_le_card_div_of_faithfulSMul hU N

theorem normalGenerationNumber_le_two_mul_card_div_sq_of_isPGroup {p : ℕ} [Fact p.Prime]
    {X : Type*} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (hX : Nat.card X ≠ p) (N : Subgroup U) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card X / p ^ 2 :=
  normalGenerationNumber_le_two_mul_card_div_sq_of_faithfulSMul hU hX N

theorem normalGenerationNumber_le_div_of_isPGroup {p : ℕ} [Fact p.Prime] {n : ℕ}
    {U : Subgroup (Perm (Fin n))} [IsPretransitive U (Fin n)] (hU : IsPGroup p U)
    (N : Subgroup U) [N.Normal] : (normalGenerationNumber N : ℝ) ≤ n / p := by
  have h := normalGenerationNumber_le_card_div_of_isPGroup hU N
  rw [Nat.card_fin] at h
  exact (Nat.cast_le.mpr h).trans Nat.cast_div_le

theorem primePowerHypothesis : PrimePowerHypothesis.{u, v} := by
  intro p hp _ P _ _ hP Z _ _ _ _ _ N _
  have : Fact p.Prime := ⟨hp⟩
  exact (Nat.cast_le.mpr (normalGenerationNumber_le_card_div_of_faithfulSMul hP N)).trans
    Nat.cast_div_le

theorem ternaryHypothesis : TernaryHypothesis.{u, v} := by
  intro P _ _ hP Z _ _ _ _ _ hZ N _
  have h := normalGenerationNumber_le_two_mul_card_div_sq_of_faithfulSMul hP hZ N
  norm_num at h
  exact h

open scoped Classical in

theorem normalGenerationNumber_le_two_mul_card_div_nine_add_of_odd {G : Type u} {Y : Type*}
    [Group G] [Finite G] [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y]
    [IsPretransitive G Y] (hG : Odd (Nat.card G)) (N : Subgroup G) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤
      2 * Nat.card Y / 9 + if Nat.card Y = 3 ∧ N ≠ ⊥ then (Nat.card Y : ℝ) / 9 else 0 :=
  normalGenerationNumber_le_two_mul_card_div_nine_add primePowerHypothesis ternaryHypothesis hG N

end Erdos1162
end M488

section M537
namespace Erdos1162.BinaryFourAntichainShearWidths

open AlgebraicNormalForm BinaryFourQuadraticAntichain

def quadraticShearFamilyExcluding (m n : Fin 16) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun T => T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ digitSet m ∧ T ≠ digitSet n

theorem mem_quadraticShearFamilyExcluding {m n : Fin 16} {T : Finset (Fin 4)} :
    T ∈ quadraticShearFamilyExcluding m n ↔
      T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ digitSet m ∧ T ≠ digitSet n := by
  simp [quadraticShearFamilyExcluding]

theorem quadraticShearFamilyExcluding_eq_quadraticShearFamilyOfLabels (m n : Fin 16) :
    quadraticShearFamilyExcluding m n = quadraticShearFamilyOfLabels (quadraticMasks \ {m, n}) := by
  ext T
  rw [mem_quadraticShearFamilyExcluding,mem_quadraticShearFamilyOfLabels]
  refine or_congr_right ⟨fun ⟨hT,hm,hn⟩ => ?_,fun ⟨q,hq,hqT⟩ => ?_⟩
  · refine ⟨ofDigitSet T,Finset.mem_sdiff.mpr ⟨?_,?_⟩,digitSet_ofDigitSet T⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [digitSet_ofDigitSet]; exact hT⟩
    · rw [Finset.mem_insert,Finset.mem_singleton]
      rintro (h | h)
      · exact hm (by rw [← h,digitSet_ofDigitSet])
      · exact hn (by rw [← h,digitSet_ofDigitSet])
  · obtain ⟨hq,hqmn⟩ := Finset.mem_sdiff.mp hq
    rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hqmn
    rw [← hqT]
    exact ⟨(Finset.mem_filter.mp hq).2,fun h => hqmn.1 (digitSet_inj.mp h),
      fun h => hqmn.2 (digitSet_inj.mp h)⟩

def sharedVariableChainColouring : Fin 32 → Fin 7 :=
  ![5, 2, 4, 0, 3, 1, 4, 0, 5, 2, 5, 5, 3, 1, 3, 1,
    2, 0, 4, 5, 3, 0, 1, 5, 2, 2, 4, 4, 3, 2, 1, 0]

def disjointPairChainColouring : Fin 32 → Fin 7 :=
  ![3, 0, 1, 5, 4, 2, 1, 5, 3, 0, 3, 0, 4, 4, 3, 0,
    1, 2, 1, 5, 3, 2, 0, 5, 4, 4, 1, 4, 3, 2, 1, 0]

private theorem orderedChains_of_comparable (A : Finset (Finset (Fin 4))) {k : ℕ}
    (c : TwoLayerMonomial → Fin k) (hc : ∀ a b : TwoLayerMonomial, c a = c b → RaisingRelation A a b ∨ RaisingRelation A b a) :
    ∃ chain : Fin 32 → Fin k, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) → RaisingRelation A a b := by
  refine ⟨fun a => c (TwoLayerMonomial.positionEquiv.symm a),?_⟩
  intro a b hba he
  have heq : c a = c b := by simpa only [Equiv.symm_apply_apply] using he
  exact raisingRelation_of_position_le (hc a b heq) hba

private theorem raises_mono {A B : Finset (Finset (Fin 4))}
    (h : A ⊆ B) (a b : TwoLayerMonomial) (hab : RaisingRelation A a b) : RaisingRelation B a b := by
  rcases a with ⟨l,a⟩
  rcases b with ⟨r,b⟩
  cases l <;> cases r
  · exact hab
  · exact hab
  · exact h hab
  · exact hab

private def p537_relabel (p : Equiv.Perm (Fin 4)) (a : TwoLayerMonomial) : TwoLayerMonomial :=
  (a.1,ofDigitSet ((digitSet a.2).map p.toEmbedding))

private theorem support_relabel (p : Equiv.Perm (Fin 4)) (a : TwoLayerMonomial) :
    digitSet (p537_relabel p a).2 = (digitSet a.2).map p.toEmbedding := digitSet_ofDigitSet _

private theorem raisingRelation_relabel_iff (p : Equiv.Perm (Fin 4)) {A B : Finset (Finset (Fin 4))}
    (h : ∀ T : Finset (Fin 4), T.map p.toEmbedding ∈ B ↔ T ∈ A) (a b : TwoLayerMonomial) :
    RaisingRelation B (p537_relabel p a) (p537_relabel p b) ↔ RaisingRelation A a b := by
  rcases a with ⟨l,a⟩
  rcases b with ⟨r,b⟩
  cases l <;> cases r
  · show digitSet (p537_relabel p (.lower, b)).2 ⊆ digitSet (p537_relabel p (.lower, a)).2 ↔ _
    rw [support_relabel,support_relabel]
    exact Finset.map_subset_map
  · exact Iff.rfl
  · show digitSet (p537_relabel p (.lower, b)).2 \ digitSet (p537_relabel p (.upper, a)).2 ∈ B ↔ _
    rw [support_relabel,support_relabel,← Finset.map_sdiff]
    exact h _
  · show digitSet (p537_relabel p (.upper, b)).2 ⊆ digitSet (p537_relabel p (.upper, a)).2 ↔ _
    rw [support_relabel,support_relabel]
    exact Finset.map_subset_map

private theorem map_mem_triangleShearFamily_iff (p : Equiv.Perm (Fin 4)) (k : Fin 4)
    (T : Finset (Fin 4)) :
    T.map p.toEmbedding ∈ triangleShearFamily (p k) ↔ T ∈ triangleShearFamily k := by
  have hsingle : T.map p.toEmbedding = {p k} ↔ T = {k} := by
    rw [← Finset.map_inj (f := p.toEmbedding) (s₂ := {k}),Finset.map_singleton]
    rfl
  rw [mem_triangleShearFamily,mem_triangleShearFamily,hsingle,Finset.card_map,
    Finset.mem_map_equiv,Equiv.symm_apply_apply]

private theorem sharedVariableChainColouring_comparable : ∀ a b : TwoLayerMonomial,
    sharedVariableChainColouring (TwoLayerMonomial.positionEquiv a) = sharedVariableChainColouring (TwoLayerMonomial.positionEquiv b) →
      RaisingRelation (quadraticShearFamilyExcluding 3 5) a b ∨ RaisingRelation (quadraticShearFamilyExcluding 3 5) b a := by
  decide +kernel

private theorem disjointPairChainColouring_comparable : ∀ a b : TwoLayerMonomial,
    disjointPairChainColouring (TwoLayerMonomial.positionEquiv a) = disjointPairChainColouring (TwoLayerMonomial.positionEquiv b) →
      RaisingRelation (quadraticShearFamilyExcluding 3 12) a b ∨ RaisingRelation (quadraticShearFamilyExcluding 3 12) b a := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem missing_pair_relabel : ∀ m n : Fin 16,
    m ∈ quadraticMasks → n ∈ quadraticMasks → m ≠ n →
    ∃ f : Fin 4 → Fin 4, (∀ i j, f i = f j → i = j) ∧
      (digitSet m).image f = digitSet 3 ∧
      ((digitSet n).image f = digitSet 5 ∨ (digitSet n).image f = digitSet 12) := by decide +kernel

private theorem quadraticShearFamilyExcluding_relabel_iff (p : Equiv.Perm (Fin 4)) (m n m' n' : Fin 16)
    (hm : (digitSet m).map p.toEmbedding = digitSet m')
    (hn : (digitSet n).map p.toEmbedding = digitSet n') (s : Finset (Fin 4)) :
    s.map p.toEmbedding ∈ quadraticShearFamilyExcluding m' n' ↔
      s ∈ quadraticShearFamilyExcluding m n := by
  simp only [mem_quadraticShearFamilyExcluding,Finset.card_map,←hm,←hn,
    (Finset.map_injective p.toEmbedding).ne_iff]

private theorem exists_chain_quadraticShearFamilyExcluding (m n : Fin 16)
    (hm : m ∈ quadraticMasks) (hn : n ∈ quadraticMasks) (hne : m ≠ n) :
    ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (quadraticShearFamilyExcluding m n) a b := by
  obtain ⟨f,hf,hfm,hfn⟩ := missing_pair_relabel m n hm hn hne
  let p := Equiv.ofBijective f (Function.Injective.bijective_of_finite (show Function.Injective f from hf))
  have hp : (digitSet m).map p.toEmbedding = digitSet 3 := by
    rw [Finset.map_eq_image]
    exact hfm
  have hcase (k : Fin 16) (hk : (digitSet n).map p.toEmbedding = digitSet k)
      (c : Fin 32 → Fin 7) (hc : ∀ a b : TwoLayerMonomial, c (TwoLayerMonomial.positionEquiv a) = c (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (quadraticShearFamilyExcluding 3 k) a b ∨ RaisingRelation (quadraticShearFamilyExcluding 3 k) b a) :
      ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
        TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
          RaisingRelation (quadraticShearFamilyExcluding m n) a b := by
    apply orderedChains_of_comparable (quadraticShearFamilyExcluding m n) (fun a => c (TwoLayerMonomial.positionEquiv (p537_relabel p a)))
    intro a b hab
    have ht := raisingRelation_relabel_iff p
      (quadraticShearFamilyExcluding_relabel_iff p m n 3 k hp hk)
    rcases hc _ _ hab with ha | hb
    · exact Or.inl ((ht a b).mp ha)
    · exact Or.inr ((ht b a).mp hb)
  rcases hfn with h | h
  · exact hcase 5 (by rw [Finset.map_eq_image]; exact h) sharedVariableChainColouring
      sharedVariableChainColouring_comparable
  · exact hcase 12 (by rw [Finset.map_eq_image]; exact h) disjointPairChainColouring
      disjointPairChainColouring_comparable

theorem exists_ordered_quadratic_chains (Q : Finset (Fin 16))
    (hQ : Q ⊆ quadraticMasks) (hcard : 4 ≤ Q.card) :
    ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (quadraticShearFamilyOfLabels Q) a b := by
  classical
  obtain ⟨T,hTQ,hTc⟩ := Finset.exists_subset_card_eq hcard
  let D := quadraticMasks \ T
  have hDc : D.card = 2 := by
    rw [show D = quadraticMasks \ T from rfl,Finset.card_sdiff_of_subset (hTQ.trans hQ),
      hTc,quadraticMasks_card]
  obtain ⟨m,n,hmn,he⟩ := Finset.card_eq_two.mp hDc
  have hmD : m ∈ D := by rw [he]; simp
  have hnD : n ∈ D := by rw [he]; simp
  have hm := (Finset.mem_sdiff.mp hmD).1
  have hn := (Finset.mem_sdiff.mp hnD).1
  have hcover : quadraticMasks \ {m, n} ⊆ Q := by
    rw [←he,show D = quadraticMasks \ T from rfl,Finset.sdiff_sdiff_eq_self (hTQ.trans hQ)]
    exact hTQ
  have hallowed : quadraticShearFamilyExcluding m n ⊆ quadraticShearFamilyOfLabels Q := by
    intro s hs
    rw [quadraticShearFamilyExcluding_eq_quadraticShearFamilyOfLabels,
      mem_quadraticShearFamilyOfLabels] at hs
    rw [mem_quadraticShearFamilyOfLabels]
    rcases hs with h | ⟨a,ha,has⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,hcover ha,has⟩
  obtain ⟨c,hc⟩ := exists_chain_quadraticShearFamilyExcluding m n hm hn hmn
  exact ⟨c,fun a b hba heq => raises_mono hallowed a b (hc a b hba heq)⟩

theorem exists_ordered_triangle_chains (i : Fin 4) :
    ∃ chain : Fin 32 → Fin 6, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (triangleShearFamily i) a b := by
  let p := Equiv.swap i (0 : Fin 4)
  have hi : p i = 0 := Equiv.swap_apply_left _ _
  apply orderedChains_of_comparable (triangleShearFamily i)
    (fun a => AlgebraicNormalForm.commonChain (p537_relabel p a))
  intro a b he
  have hr := raisingRelation_relabel_iff p (A := triangleShearFamily i) (B := commonShearFamily)
    (fun T => by
      rw [← triangleShearFamily_zero,← hi]
      exact map_mem_triangleShearFamily_iff p i T)
  rcases raisingRelation_or_raisingRelation_of_commonChain_eq he with hab | hba
  · exact Or.inl ((hr a b).mp hab)
  · exact Or.inr ((hr b a).mp hba)

theorem exists_ordered_shear_chains_of_four_le_card
    (Actual : Fin 16 → Prop)
    (hdown : ∀ a b : Fin 16, digitSet b ⊆ digitSet a → Actual a → Actual b)
    (L : Finset (Fin 16))
    (hanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (L : Set (Fin 16)))
    (hcard : 4 ≤ L.card) (hActual : ∀ a ∈ L, Actual a) :
    (∀ a ∈ L, (digitSet a).card = 1) ∨
      (∃ A : Finset (Finset (Fin 4)), (∀ b : Fin 16, digitSet b ∈ A → Actual b) ∧
        ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
          TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
            RaisingRelation A a b) := by
  rcases shearFamily_cases_of_isAntichain (G := {a | Actual a}) (Y := L)
      (fun a ha b hb => hdown a b hb ha) (fun a ha => hActual a ha) hcard hanti with h | h | h
  · exact Or.inl h
  · obtain ⟨P,hP4,hP2,hActualP⟩ := h
    exact Or.inr ⟨quadraticShearFamilyOfLabels P,hActualP,exists_ordered_quadratic_chains P
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP2 q hq⟩) hP4⟩
  · obtain ⟨i,hActuali⟩ := h
    obtain ⟨chain,hchain⟩ := exists_ordered_triangle_chains i
    refine Or.inr ⟨triangleShearFamily i,hActuali,fun a => Fin.castLE (by decide) (chain a),?_⟩
    intro a b hba he
    exact hchain a b hba (Fin.ext (congrArg (fun x : Fin 7 => x.val) he))

end Erdos1162.BinaryFourAntichainShearWidths
end M537

noncomputable section M538
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm
open AlgebraicNormalForm (TwoLayerMove)
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem hasLeading_stackedPairCoordinates_shift_sub_of_ker (e : I ≃ Fin 16)
    (κ : F.blockKernel) (w : X → ZMod 2) (d a : Fin 16)
    (hκ : IsLeadingPosition (moebiusTransform fun j => F.displacement κ (e.symm j)) d)
    (hda : Disjoint (digitSet d) (digitSet a))
    (hlead : IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w (Fin.natAdd 16 a)) :
    IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap (shift (κ.val⁻¹) w - w)
      (Fin.castAdd 16 (digitUnion d a)) := by
  set z := (F.pairPolynomialCoordinates e w).1
  set s := (F.pairPolynomialCoordinates e w).2
  have hs : IsLeadingPosition s a :=
    isLeadingPosition_append_natAdd_iff.mp hlead
  have hprod := isLeadingPosition_coeffMul hκ hs hda
  show IsLeadingPosition
    (stackingEquiv (F.pairPolynomialCoordinates e (shift κ.val⁻¹ w - w))) _
  rw [F.pairPolynomialCoordinates_shift_sub_kernel_function e κ w, stackingEquiv_apply]
  refine isLeadingPosition_append_castAdd_iff.mpr ⟨?_, rfl⟩
  rwa [coeffMul_apply, moebiusTransform_involutive, digitUnion_comm] at hprod

theorem generated_six_of_leading_shears_except (e : I ≃ Fin 16) (Q : Finset (Fin 4))
    (hQ : Q.card = 2)
    (hflip : ∀ i : Fin 4, ∃ u : U, ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i))
    (hshear : ∀ b : Fin 16, digitSet b ∈ quadraticShearFamily Q →
      ∃ κ : F.blockKernel,
        IsLeadingPosition (moebiusTransform fun j => F.displacement κ (e.symm j)) b)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  let C := (F.twoLayerCoordinateVector e).toLinearMap
  have hwalk : ∀ (v : X → ZMod 2) (word : List TwoLayerMove) (A B : TwoLayerMonomial),
      TwoLayerMove.runWord (quadraticShearFamily Q) word A = some B →
      ∀ w ∈ translateSpan U v, IsLeadingCoordinate C w (TwoLayerMonomial.positionEquiv A) →
        ∃ w' ∈ translateSpan U v, IsLeadingCoordinate C w' (TwoLayerMonomial.positionEquiv B) := by
    intro v word
    induction word with
    | nil =>
      intro A B hrun w hw hlead
      cases Option.some.inj hrun
      exact ⟨w, hw, hlead⟩
    | cons op rest ih =>
      rintro ⟨layer, a⟩ B hrun w hw hlead
      obtain ⟨A', hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      suffices hnext : ∃ w₁ ∈ translateSpan U v, IsLeadingCoordinate C w₁ (TwoLayerMonomial.positionEquiv A') by
        obtain ⟨w₁, hw₁, hlead₁⟩ := hnext
        exact ih A' B hrest w₁ hw₁ hlead₁
      cases op with
      | deletion i =>
        rw [TwoLayerMove.result_deletion] at hstep
        split_ifs at hstep with hi
        cases Option.some.inj hstep
        obtain ⟨u, hu⟩ := hflip i
        exact ⟨shift u w - w, shift_sub_mem_translateSpan U v u hw,
          F.isLeadingCoordinate_shift_sub e hu hi hlead⟩
      | shear b =>
        rw [TwoLayerMove.result_shear] at hstep
        split_ifs at hstep with hcond
        cases Option.some.inj hstep
        obtain ⟨hupper, hallowed, hdisj⟩ := hcond
        obtain ⟨κ, hκ⟩ := hshear b hallowed
        subst hupper
        rw [digitUnion_comm]
        exact ⟨shift κ.val⁻¹ w - w, shift_sub_mem_translateSpan U v _ hw,
          F.hasLeading_stackedPairCoordinates_shift_sub_of_ker e κ w b a hκ hdisj hlead⟩
  refine generated_of_leading_chains U M hM C (F.twoLayerCoordinateVector e).injective
    (fun p => quadraticChain Q (TwoLayerMonomial.positionEquiv.symm p)) ?_
  intro v _ a b hba hchain hlead
  have hle : TwoLayerMonomial.positionEquiv (TwoLayerMonomial.positionEquiv.symm b) ≤ TwoLayerMonomial.positionEquiv (TwoLayerMonomial.positionEquiv.symm a) := by
    rwa [TwoLayerMonomial.positionEquiv.apply_symm_apply, TwoLayerMonomial.positionEquiv.apply_symm_apply]
  have hraise := raisingRelation_of_quadraticChain_eq hQ hchain hle
  rw [← TwoLayerMonomial.positionEquiv.apply_symm_apply a] at hlead
  have h := hwalk v _ _ _ (RaisingRelation.runWord_raisingWord hraise) v
    (mem_translateSpan_self U v) hlead
  rwa [TwoLayerMonomial.positionEquiv.apply_symm_apply] at h

end Erdos1162.CyclicBlockCoordinates
end M538

noncomputable section M539
namespace Erdos1162.BinaryQuadraticRigidity

open AlgebraicNormalForm (translate)
open BinaryPermutationGeneration

def attainableLabels {I : Type*}
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2))
    (M : Submodule (ZMod 2) (I → ZMod 2)) : Finset (Fin 16) := by
  classical
  exact Finset.univ.filter fun a => ∃ v : M, IsLeadingCoordinate C v.val a

theorem mem_attainableLabels {I : Type*}
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2))
    (M : Submodule (ZMod 2) (I → ZMod 2)) (a : Fin 16) :
    a ∈ attainableLabels C M ↔ ∃ v : M, IsLeadingCoordinate C v.val a := by
  classical
  simp only [attainableLabels, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem generated_of_maximal_attainableLabels_aux {G I : Type*}
    [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (below : Fin 16 → Fin 16 → Prop) (maxima : Finset (Fin 16))
    (hsub : maxima ⊆ attainableLabels C M)
    (habove : ∀ a ∈ attainableLabels C M, ∃ b ∈ maxima, below a b)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, below b a → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M maxima.card := by
  classical
  let e : Fin maxima.card ≃ ↥maxima := maxima.equivFin.symm
  have hex (j : Fin maxima.card) : ∃ v : M, IsLeadingCoordinate C v.val (e j).val :=
    (mem_attainableLabels C M (e j).val).mp (hsub (e j).property)
  let seed (j : Fin maxima.card) := (hex j).choose
  apply generated_of_leading_seeds G M hM C hC seed
  intro v hv a ha
  obtain ⟨b, hb, hab⟩ := habove a ((mem_attainableLabels C M a).mpr ⟨⟨v, hv⟩, ha⟩)
  obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
  have hseed : IsLeadingCoordinate C (seed j).val (e j).val := (hex j).choose_spec
  rw [hj] at hseed
  exact ⟨j, hstep (seed j).val (seed j).property b a hab hseed⟩

theorem generated_of_maximal_attainableLabels {G I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2)) (hC : Function.Injective C)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, Below b a → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M (maximalLabels (attainableLabels C M)).card :=
  generated_of_maximal_attainableLabels_aux M hM C hC Below _
    (fun _ ha => (Finset.mem_filter.mp ha).1) (fun _ ha => exists_maximal_above _ ha) hstep

theorem generated_of_maximal_boolean_labels {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : G, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (translate j i))
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (maximalLabels (attainableLabels (gradedCoordinates e) M)).card :=
  generated_of_maximal_attainableLabels M hM (gradedCoordinates e)
    (gradedCoordinates_injective e) fun v _ a b hab hv =>
      exists_leading_translate_of_below e htranslations v a b hab hv

end Erdos1162.BinaryQuadraticRigidity

namespace Erdos1162.BinaryMaximalLeadingWidth

open AlgebraicNormalForm (digitSet)
open BinaryPermutationGeneration
open BinaryQuadraticRigidity (attainableLabels labelledRow)

def Below (a b : Fin 16) : Prop := digitSet a ⊆ digitSet b

instance : DecidableRel Below := fun a b => by
  unfold Below
  infer_instance

theorem le_of_below : ∀ a b : Fin 16, Below a b → a ≤ b := by decide +kernel

def maximalMasks (s : Finset (Fin 16)) : Finset (Fin 16) :=
  s.filter fun a => ∀ b ∈ s, Below a b → b = a

theorem exists_maximal_mask_above (s : Finset (Fin 16)) {a : Fin 16} (ha : a ∈ s) :
    ∃ b ∈ maximalMasks s, Below a b := by
  let t := s.filter (Below a)
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, Finset.Subset.rfl⟩⟩
  let b := t.max' ht
  have hb : b ∈ s ∧ Below a b := Finset.mem_filter.mp (Finset.max'_mem t ht)
  refine ⟨b, Finset.mem_filter.mpr ⟨hb.1, ?_⟩, hb.2⟩
  intro c hc hbc
  have hct : c ∈ t := Finset.mem_filter.mpr ⟨hc, hb.2.trans hbc⟩
  exact le_antisymm (t.le_max' c hct) (le_of_below b c hbc)

theorem exists_removal_between : ∀ a b : Fin 16, Below b a → b ≠ a →
    ∃ i : Fin 4, i ∈ digitSet a ∧ AlgebraicNormalForm.digitErase a i < a ∧ Below b (AlgebraicNormalForm.digitErase a i) := by
  decide +kernel

def ungradedCoordinates {I : Type*} (e : I ≃ Fin 16) : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  AlgebraicNormalForm.moebiusTransform.comp (labelledRow e)

theorem ungradedCoordinates_injective {I : Type*} (e : I ≃ Fin 16) :
    Function.Injective (ungradedCoordinates e) := by
  intro u v huv
  have hrow := AlgebraicNormalForm.moebiusTransform_involutive.injective huv
  funext x
  have hx := congrFun hrow (e x)
  change u (e.symm (e x)) = v (e.symm (e x)) at hx
  simpa only [Equiv.symm_apply_apply] using hx

theorem ungradedCoordinates_shift_sub {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16) (i : Fin 4) (g : G)
    (hg : ∀ j : Fin 16, g⁻¹ • e.symm j = e.symm (AlgebraicNormalForm.translate j i)) (v : I → ZMod 2) :
    ungradedCoordinates e (shift g v - v) = AlgebraicNormalForm.derivative i (ungradedCoordinates e v) := by
  have hrow : labelledRow e (shift g v - v) = AlgebraicNormalForm.translation i (labelledRow e v) - labelledRow e v := by
    funext j
    change v (g⁻¹ • e.symm j) - v (e.symm j) = v (e.symm (AlgebraicNormalForm.translate j i)) - v (e.symm j)
    rw [hg]
  have hEE : AlgebraicNormalForm.moebiusTransform (AlgebraicNormalForm.moebiusTransform (labelledRow e v)) = labelledRow e v := AlgebraicNormalForm.moebiusTransform_involutive _
  simp only [ungradedCoordinates, AlgebraicNormalForm.derivative, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, hEE, hrow]

theorem exists_leading_translate_of_single_deletions {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16)
    (hstep : ∀ (i : Fin 4) (w : I → ZMod 2) (a : Fin 16),
      IsLeadingCoordinate (ungradedCoordinates e) w a → i ∈ digitSet a →
      ∃ g : G, IsLeadingCoordinate (ungradedCoordinates e) (shift g w - w) (AlgebraicNormalForm.digitErase a i))
    (v : I → ZMod 2) (a b : Fin 16) (hab : Below b a)
    (ha : IsLeadingCoordinate (ungradedCoordinates e) v a) :
    ∃ w ∈ translateSpan G v, IsLeadingCoordinate (ungradedCoordinates e) w b := by
  suffices h : ∀ n : ℕ, ∀ c : Fin 16, c.val = n → ∀ w ∈ translateSpan G v,
      IsLeadingCoordinate (ungradedCoordinates e) w c → Below b c →
      ∃ w' ∈ translateSpan G v, IsLeadingCoordinate (ungradedCoordinates e) w' b from
    h a.val a rfl v (mem_translateSpan_self G v) ha hab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc w hw hcLead hbc
    by_cases hEq : b = c
    · exact ⟨w, hw, by simpa only [hEq] using hcLead⟩
    · obtain ⟨i, hi, hlt, hbelow⟩ := exists_removal_between c b hbc hEq
      obtain ⟨g, hg⟩ := hstep i w c hcLead hi
      exact ih (AlgebraicNormalForm.digitErase c i).val (by omega) (AlgebraicNormalForm.digitErase c i) rfl
        (shift g w - w) (shift_sub_mem_translateSpan G v g hw) hg hbelow

theorem exists_leading_translate_of_below {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : G, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (AlgebraicNormalForm.translate j i))
    (v : I → ZMod 2) (a b : Fin 16) (hab : Below b a)
    (ha : IsLeadingCoordinate (ungradedCoordinates e) v a) :
    ∃ w ∈ translateSpan G v, IsLeadingCoordinate (ungradedCoordinates e) w b := by
  apply exists_leading_translate_of_single_deletions e _ v a b hab ha
  intro i w c hc hi
  obtain ⟨g, hg⟩ := htranslations i
  have hd := AlgebraicNormalForm.isLeadingPosition_derivative hc hi
  exact ⟨g, by simpa only [IsLeadingCoordinate, ungradedCoordinates_shift_sub e i g hg w] using hd⟩

theorem generated_of_maximal_boolean_masks_of_lowering {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16) (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (hstep : ∀ v ∈ M, ∀ a b : Fin 16, Below b a → IsLeadingCoordinate (ungradedCoordinates e) v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate (ungradedCoordinates e) w b) :
    Generated G M (maximalMasks (attainableLabels (ungradedCoordinates e) M)).card :=
  BinaryQuadraticRigidity.generated_of_maximal_attainableLabels_aux M hM (ungradedCoordinates e)
    (ungradedCoordinates_injective e) Below _ (fun _ ha => (Finset.mem_filter.mp ha).1)
    (fun _ ha => exists_maximal_mask_above _ ha) hstep

theorem generated_of_maximal_boolean_masks {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : G, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (AlgebraicNormalForm.translate j i))
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (maximalMasks (attainableLabels (ungradedCoordinates e) M)).card :=
  generated_of_maximal_boolean_masks_of_lowering e M hM fun v _ a b hab hv =>
    exists_leading_translate_of_below e htranslations v a b hab hv

end Erdos1162.BinaryMaximalLeadingWidth

namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm (translate)
open BinaryQuadraticRigidity

theorem normalGen_le_card_maximal_boolean_labels {X I : Type} [Fact (Nat.Prime 2)]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j : Fin 16,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) :
    normalGenerationNumber F.blockKernel ≤
      (maximalLabels (attainableLabels (gradedCoordinates e) (F.normalSpace F.blockKernel le_rfl))).card := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  apply F.normalGen_le_of_binary_generated F.blockKernel le_rfl
  exact generated_of_maximal_boolean_labels e htranslations _ (F.binary_normalSpace_stable F.blockKernel le_rfl)

open BinaryMaximalLeadingWidth (ungradedCoordinates maximalMasks generated_of_maximal_boolean_masks)

def binaryKernelLeadingMasks {X I : Type} [Fact (Nat.Prime 2)] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16) : Finset (Fin 16) :=
  attainableLabels (ungradedCoordinates e) (F.normalSpace F.blockKernel le_rfl)

theorem mem_binary_kernel_attainable_masks {X I : Type} [Fact (Nat.Prime 2)]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16)
    (a : Fin 16) :
    a ∈ F.binaryKernelLeadingMasks e ↔
      ∃ k : F.blockKernel, IsLeadingPosition (ungradedCoordinates e (F.displacement k)) a := by
  rw [binaryKernelLeadingMasks, mem_attainableLabels]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨k, hk⟩ := (show ∃ k : F.blockKernel, F.displacement k = v.val from v.property)
    exact ⟨k, hk.symm ▸ hv⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨F.displacement k, ⟨k, rfl⟩⟩, hk⟩

theorem binaryKernelLeadingMasks_downward {X I : Type} [Fact (Nat.Prime 2)]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j : Fin 16,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) :
    ∀ a ∈ F.binaryKernelLeadingMasks e, ∀ b, BinaryMaximalLeadingWidth.Below b a →
      b ∈ F.binaryKernelLeadingMasks e := by
  intro a ha b hab
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let M := F.normalSpace F.blockKernel le_rfl
  obtain ⟨v, hv⟩ := (mem_attainableLabels (ungradedCoordinates e) M a).mp ha
  obtain ⟨w, hw, hwlead⟩ := BinaryMaximalLeadingWidth.exists_leading_translate_of_below
    e htranslations v.val a b hab hv
  have hspan : BinaryPermutationGeneration.translateSpan U v.val ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact F.binary_normalSpace_stable F.blockKernel le_rfl u _ v.property
  exact (mem_attainableLabels (ungradedCoordinates e) M b).mpr ⟨⟨w, hspan hw⟩, hwlead⟩

theorem normalGen_le_card_maximal_boolean_masks {X I : Type} [Fact (Nat.Prime 2)]
    {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I) (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : U, ∀ j : Fin 16,
      F.blockPerm u⁻¹ (e.symm j) = e.symm (translate j i)) :
    normalGenerationNumber F.blockKernel ≤ (maximalMasks (F.binaryKernelLeadingMasks e)).card := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  apply F.normalGen_le_of_binary_generated F.blockKernel le_rfl
  exact generated_of_maximal_boolean_masks e htranslations _ (F.binary_normalSpace_stable F.blockKernel le_rfl)

end Erdos1162.CyclicBlockCoordinates
end M539

section M546
namespace Erdos1162.BinaryRankNineQuadraticCoverage

open AlgebraicNormalForm (digitSet quadraticShearFamily mem_quadraticShearFamily)
open BinaryFourQuadraticAntichain (quadraticMasks quadraticMasks_of_five_le_card)

private theorem exists_nonexcluded_quadratic_above : ∀ Q : Finset (Fin 4), Q.card = 2 →
    ∀ b : Fin 16, (digitSet b).card ≤ 1 → ∃ a : Fin 16, (digitSet a).card = 2 ∧
      digitSet a ≠ Q ∧ digitSet b ⊆ digitSet a := by decide +kernel

theorem exists_allowed_below_of_five_le_card (s : Finset (Fin 16))
    (hs : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (s : Set (Fin 16)))
    (hcard : 5 ≤ s.card) :
    ∃ Q : Finset (Fin 4), Q.card = 2 ∧ ∀ b : Fin 16, digitSet b ∈ quadraticShearFamily Q →
      ∃ a ∈ s, digitSet b ⊆ digitSet a := by
  have hmiss := (quadraticMasks_of_five_le_card s hs hcard).2
  let d := quadraticMasks \ s
  have hex : ∃ Q : Finset (Fin 4), Q.card = 2 ∧ ∀ a ∈ d, digitSet a = Q := by
    by_cases h : d.Nonempty
    · obtain ⟨a, ha⟩ := h
      refine ⟨digitSet a, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2, fun b hb => ?_⟩
      have hba : b = a := Finset.card_le_one.mp hmiss b hb a ha
      rw [hba]
    · exact ⟨{0, 1}, by decide, fun a ha => False.elim (h ⟨a, ha⟩)⟩
  obtain ⟨Q, hQ, hj⟩ := hex
  have hquad (a : Fin 16) (ha : (digitSet a).card = 2) (hne : digitSet a ≠ Q) : a ∈ s := by
    by_contra hn
    exact hne (hj a (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hn⟩))
  refine ⟨Q, hQ, fun b hb => ?_⟩
  rcases mem_quadraticShearFamily.mp hb with hsmall | ⟨hq, hn⟩
  · obtain ⟨a, hqa, hna, hba⟩ := exists_nonexcluded_quadratic_above Q hQ b hsmall
    exact ⟨a, hquad a hqa hna, hba⟩
  · exact ⟨b, hquad b hq hn, fun _ h => h⟩

end Erdos1162.BinaryRankNineQuadraticCoverage
end M546

section M553
namespace Erdos1162.AlgebraicNormalForm

open BinaryHeadThreeTopPaths

def rankedChainTable : Fin 36 → List (List (Fin (16 + 16) × List HeadMove)) :=
  ![
      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (13, [.deletion 2]), (9, [.deletion 0]), (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (1, [])],
       [(23, [.target]), (30, [.deletion 2]), (26, [.shear 0]), (11, [.deletion 3]), (3, [])],
       [(22, [.deletion 1]), (20, [.shear 0]), (5, [.target]), (12, [.deletion 3]), (4, [])],
       [(19, [.deletion 0]), (18, [.shear 2]), (6, [])],
       [(15, [.deletion 3]), (7, [.target]), (14, [.deletion 2]), (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 2]), (26, [.shear 0]), (11, [.deletion 3]), (3, [])],
       [(22, [.deletion 2]), (18, [.deletion 1]), (16, [.shear 2]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(19, [.shear 2]), (15, [.deletion 1]), (13, [.deletion 3]), (5, [])],
       [(7, [.target]), (14, [.deletion 2]), (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 0]), (20, [.deletion 2]),
        (16, [.shear 2]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.shear 0]), (13, [.deletion 3]), (5, [])],
       [(22, [.deletion 2]), (18, [.shear 1]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (11, [.deletion 3]), (3, [])],
       [(15, [.deletion 3]), (7, [.target]), (14, [.deletion 1]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.target]),
        (24, [.shear 0]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.shear 1]), (15, [.deletion 1]), (13, [.deletion 3]), (5, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 3]), (20, [.shear 2]),
        (14, [.deletion 1]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(22, [.deletion 2]), (18, [.deletion 1]), (16, [.shear 1]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (11, [.deletion 0]), (10, [.deletion 3]), (2, [])],
       [(7, [.deletion 2]), (3, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.shear 2]),
        (13, [.deletion 0]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.shear 1]), (15, [.deletion 2]), (11, [.deletion 1]),
        (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 3]), (20, [.shear 0]), (5, [])],
       [(22, [.deletion 2]), (18, [.shear 2]), (14, [.deletion 2]), (10, [.deletion 3]), (2, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3]), (16, [.shear 1]),
        (6, [.deletion 1]), (4, [])],
       [(7, [.deletion 2]), (3, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.shear 1]),
        (11, [.deletion 0]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3, .shear 2]), (13, [.deletion 2]), (9, [.deletion 3]),
        (1, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 3]), (20, [.shear 1]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(22, [.deletion 2]), (18, [.shear 0]), (3, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3]), (16, [.shear 2]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(15, [.deletion 3]), (7, [.deletion 1]), (5, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (6, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 2]), (26, [.deletion 1]), (24, [.deletion 3]),
        (16, [.shear 2]), (8, [.deletion 3]), (0, [])],
       [(22, [.deletion 2]), (18, [.shear 2]), (10, [.deletion 3]), (2, [])],
       [(19, [.shear 2]), (11, [.deletion 3]), (3, [])],
       [(15, [.deletion 1]), (13, [.deletion 3]), (5, [])],
       [(7, [.target]), (14, [.deletion 1]), (12, [.deletion 3]), (4, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 2]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 2]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 1]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 1]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 1]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 1]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (15, [.deletion 3]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 2]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 1]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 1]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 1]), (15, [.deletion 1]), (13, [.deletion 2]),
        (9, [.deletion 3]), (1, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 1]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 2]), (15, [.deletion 2]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (7, [.target]), (14, [.deletion 3]),
        (6, [.deletion 1]), (4, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.shear 0]), (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (15, [.deletion 1]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.deletion 2]),
        (16, [.shear 2]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (7, [.deletion 1]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (15, [.deletion 3]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 2]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.shear 0]),
        (15, [.deletion 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (11, [.deletion 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.deletion 1]), (16, [.shear 0]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 2]),
        (15, [.deletion 0]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3, .shear 2, .deletion 3]), (7, [.deletion 1]),
        (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 1]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 1]),
        (9, [.deletion 3]), (1, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (7, [.deletion 1]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 2]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 1]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2, .shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (15, [.deletion 2]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 1, .deletion 3]),
        (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3]), (16, [.shear 1, .deletion 2]),
        (9, [.deletion 3]), (1, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 0]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.deletion 3]), (16, [.shear 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target, .shear 1]), (14, [.deletion 3]),
        (6, [.deletion 1]), (4, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 2]),
        (15, [.deletion 1]), (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 0]), (7, [.deletion 1]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.shear 0]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]),
        (7, [.deletion 1]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (15, [.deletion 1, .deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 0]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 1, .shear 0]), (13, [.deletion 3]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 1]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 1]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 1]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.deletion 2]), (17, [.shear 2]),
        (13, [.deletion 2]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.shear 0]), (15, [.deletion 2]), (11, [.deletion 3]), (3, [])],
       [(23, [.target]), (30, [.deletion 1]), (28, [.deletion 2]), (24, [.deletion 3]),
        (16, [.shear 0]), (6, [.deletion 1]), (4, [])],
       [(22, [.deletion 1]), (20, [.shear 1]), (14, [.deletion 1]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.deletion 1, .shear 1]), (10, [.deletion 3]),
        (2, [])],
       [(7, [.deletion 1]), (5, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2]), (16, [.shear 2]), (13, [.deletion 3]), (5, [.target]),
        (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]),
        (24, [.deletion 3, .shear 2, .deletion 2]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.shear 2, .deletion 3]),
        (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3, .shear 2]), (15, [.deletion 2]), (11, [.deletion 3]),
        (3, [.target]), (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.deletion 3]), (16, [.shear 1]), (11, [.deletion 1]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.shear 2]), (13, [.deletion 3]),
        (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 1]),
        (15, [.deletion 3]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.deletion 1, .shear 1, .deletion 3]),
        (3, [.target]), (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2]),
        (24, [.deletion 3]), (16, [.shear 1]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.deletion 0, .shear 2]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]),
        (20, [.deletion 2, .shear 1, .deletion 1]), (9, [.deletion 3]), (1, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 2]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.deletion 2, .shear 1, .deletion 1]), (9, [.deletion 3]), (1, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target, .shear 0]), (15, [.deletion 2]),
        (11, [.deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 2]), (18, [.deletion 1]),
        (16, [.shear 0]), (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 1]), (24, [.deletion 3, .shear 2]), (13, [.deletion 3]),
        (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 3]),
        (20, [.shear 0]), (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]),
        (8, [.deletion 3]), (0, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3]),
        (16, [.shear 0]), (9, [.deletion 3]), (1, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.shear 0]), (15, [.deletion 3]), (7, [.target]),
        (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 0]), (11, [.deletion 3]), (3, [.target]),
        (10, [.deletion 3]), (2, [])]],

      [[(31, [.deletion 1]), (29, [.deletion 3]), (21, [.target]), (28, [.deletion 2, .deletion 3]),
        (16, [.shear 0, .deletion 3]), (3, [.target]), (10, [.deletion 3]), (2, [])],
       [(27, [.deletion 1]), (25, [.deletion 3]), (17, [.target]), (24, [.deletion 3, .shear 1]),
        (13, [.deletion 3]), (5, [.target]), (12, [.deletion 2]), (8, [.deletion 3]), (0, [])],
       [(23, [.target]), (30, [.deletion 3]), (22, [.deletion 1]), (20, [.shear 0, .deletion 3]),
        (7, [.target]), (14, [.deletion 3]), (6, [.deletion 1]), (4, [])],
       [(19, [.target]), (26, [.deletion 3]), (18, [.shear 1]), (15, [.deletion 2]),
        (11, [.deletion 1]), (9, [.deletion 3]), (1, [])]]]

private theorem isChain_rankedChainTable :
    ∀ (c : Fin 36) (k : Fin 7), ((rankedChainTable c).getD k []).IsChain fun p q =>
      runMoves (labelPositionStep (unrelatedTriple c)) p.2 p.1 = some q.1 := by
  decide +kernel

theorem exists_mem_rankedChainTable (c : Fin 36) (x : Fin (16 + 16)) :
    ∃ k : Fin 7, x ∈ ((rankedChainTable c).getD k []).map Prod.fst := by
  revert c x
  decide +kernel

noncomputable def chainColour (c : Fin 36) (x : Fin (16 + 16)) : Fin 7 :=
  Classical.choose (exists_mem_rankedChainTable c x)

noncomputable def chainRank (c : Fin 36) (x : Fin (16 + 16)) : ℕ :=
  (((rankedChainTable c).getD (chainColour c x) []).map Prod.fst).idxOf x

private def Reaches (c : Fin 36) (x y : Fin (16 + 16)) : Prop :=
  ∃ w : List HeadMove, runMoves (labelPositionStep (unrelatedTriple c)) w x = some y

theorem exists_runMoves_eq_of_chainColour_eq {c : Fin 36} {x y : Fin (16 + 16)}
    (hcol : chainColour c x = chainColour c y) (hrank : chainRank c x ≤ chainRank c y) :
    ∃ w : List HeadMove, runMoves (labelPositionStep (unrelatedTriple c)) w x = some y := by

  have : Trans (Reaches c) (Reaches c) (Reaches c) :=
    ⟨fun ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w ++ w', by rw [run_append, hw, Option.bind_some, hw']⟩⟩

  have hx : x ∈ ((rankedChainTable c).getD (chainColour c x) []).map Prod.fst :=
    Classical.choose_spec (exists_mem_rankedChainTable c x)
  have hy : y ∈ ((rankedChainTable c).getD (chainColour c x) []).map Prod.fst := by
    rw [hcol]
    exact Classical.choose_spec (exists_mem_rankedChainTable c y)
  have hrank' : (((rankedChainTable c).getD (chainColour c x) []).map Prod.fst).idxOf x ≤
      (((rankedChainTable c).getD (chainColour c x) []).map Prod.fst).idxOf y := by
    refine le_of_le_of_eq hrank ?_
    rw [chainRank, hcol]
  have hchain := isChain_rankedChainTable c (chainColour c x)
  generalize (rankedChainTable c).getD (chainColour c x) [] = L at hx hy hrank' hchain

  have hpair : (L.map Prod.fst).Pairwise (Reaches c) :=
    ((List.isChain_map Prod.fst).mpr (hchain.imp fun ⦃p _⦄ h => ⟨p.2, h⟩)).pairwise
  rcases hrank'.lt_or_eq with hlt | heq
  · have h := List.pairwise_iff_getElem.mp hpair _ _ (List.idxOf_lt_length_of_mem hx)
      (List.idxOf_lt_length_of_mem hy) hlt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at h
  · rw [(List.idxOf_inj hx).mp heq]
    exact ⟨[], rfl⟩

end Erdos1162.AlgebraicNormalForm
end M553
