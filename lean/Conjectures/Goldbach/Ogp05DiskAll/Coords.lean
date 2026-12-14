import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.RankProb
import Conjectures.Goldbach.Ogp00ElliottAll.Trace18

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksDisjointCoordinates

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

noncomputable def outsideCoordinates (control pivot : ρ → α) : Finset α :=
  (controlCoordinates control ∪ controlCoordinates pivot)ᶜ

noncomputable def splitAssignment (control pivot : ρ → α) (base : α → G)
    (c y : ρ → G) : α → G :=
  Function.extend control c (Function.extend pivot y base)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma splitAssignment_control (control pivot : ρ → α) (base : α → G)
    (hc : Function.Injective control) (c y : ρ → G) (i : ρ) :
    splitAssignment control pivot base c y (control i) = c i := by
  exact hc.extend_apply _ _ _

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma splitAssignment_pivot (control pivot : ρ → α) (base : α → G)
    (hp : Function.Injective pivot) (hdisjoint : ∀ i j, pivot i ≠ control j)
    (c y : ρ → G) (i : ρ) :
    splitAssignment control pivot base c y (pivot i) = y i := by
  unfold splitAssignment
  rw [Function.extend_apply' _ _ _ (by simpa only [not_exists] using fun j => (hdisjoint i j).symm)]
  exact hp.extend_apply _ _ _

omit [DecidableEq ρ] in
lemma splitAssignment_outside (control pivot : ρ → α) (base : α → G)
    (c y : ρ → G) {z : α} (hz : z ∈ outsideCoordinates control pivot) :
    splitAssignment control pivot base c y z = base z := by
  classical
  have hz' : z ∉ controlCoordinates control ∧ z ∉ controlCoordinates pivot := by
    simpa only [outsideCoordinates, mem_compl, mem_union, not_or] using hz
  have hc : ¬ ∃ i, control i = z := by simpa [controlCoordinates] using hz'.1
  have hp : ¬ ∃ i, pivot i = z := by simpa [controlCoordinates] using hz'.2
  simp only [splitAssignment, Function.extend_apply' _ _ _ hc,
    Function.extend_apply' _ _ _ hp]

omit [DecidableEq ρ] in
lemma sum_disjoint_coordinates (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (f : α → G) :
    (∑ z, f z) = (∑ j, f (pivot j)) + (∑ j, f (control j)) +
      ∑ z ∈ outsideCoordinates control pivot, f z := by
  classical
  have hd : Disjoint (controlCoordinates control) (controlCoordinates pivot) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, heq⟩ := mem_image.mp hz'
    exact hdisjoint j i heq
  have hs := sum_add_sum_compl (controlCoordinates control ∪ controlCoordinates pivot) f
  rw [sum_union hd] at hs
  have hcontrol : (∑ z ∈ controlCoordinates control, f z) = ∑ j, f (control j) :=
    sum_image (fun _ _ _ _ hij => hc hij)
  have hpivot : (∑ z ∈ controlCoordinates pivot, f z) = ∑ j, f (pivot j) :=
    sum_image (fun _ _ _ _ hij => hp hij)
  rw [hcontrol, hpivot] at hs
  dsimp only [outsideCoordinates]
  rw [← hs]
  abel

omit [DecidableEq ρ] in

theorem row_splitAssignment (w : ρ → α → G) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (base : α → G) (c y : ρ → G) (i : ρ) :
    (∑ z, w i z * splitAssignment control pivot base c y z) =
      ((fun i j => w i (pivot j)) *ᵥ y +
        (fun i j => w i (control j)) *ᵥ c +
        (fun i => ∑ z ∈ outsideCoordinates control pivot, w i z * base z)) i := by
  rw [sum_disjoint_coordinates control pivot hc hp hdisjoint]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
    splitAssignment_pivot control pivot base hp hdisjoint,
    splitAssignment_control control pivot base hc]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [splitAssignment_outside control pivot base c y hz]

theorem split_coordinate_prime_rank_bound
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (w : ρ → α → G) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (base : α → G) (M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      gnorm (primeDifference P (fun i j => w i (pivot j)) y z i) ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ρ => μ)
    ν.average (fun c => ν.probability (fun y => ∀ i, ((c i).val : G) ∣
      ∑ z, w i z * splitAssignment control pivot base
        (fun j => ((c j).val : G)) (fun j => ((y j).val : G)) z)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  let f (c : ρ → P) : ρ → G :=
    (fun i j => w i (control j)) *ᵥ (fun j => ((c j).val : G)) +
      (fun i => ∑ z ∈ outsideCoordinates control pivot, w i z * base z)
  have h := random_prime_rank_bound P hP μ (fun i j => w i (pivot j)) hdet
    f M a ha hatom hsize
  dsimp only at h ⊢
  convert h using 1
  congr 1
  funext c
  congr 1
  funext y
  apply propext
  simp only [row_splitAssignment w control pivot hc hp hdisjoint, f, Pi.add_apply, add_assoc]

end MWalksDisjointCoordinates

section MBoundsCoordinateSampling

open Finset Matrix

namespace FiniteLaw
open DyadicChowlaOai007.TwoPointCorrelations.FiniteLaw

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A]

lemma independent_average_equiv (e : ι ≃ κ) (μ : FiniteLaw A)
    (f : (κ → A) → ℝ) :
    (independent (fun _ : κ => μ)).average f =
      (independent (fun _ : ι => μ)).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (independent (fun _ : κ => μ)).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (independent (fun _ : κ => μ)).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, μ.weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, μ.weight (x i)) * f (fun k => x (e.symm k))
      exact congrArg (fun r => r * f (fun k => x (e.symm k)))
        (e.symm.prod_comp (fun i => μ.weight (x i)))

lemma independent_average_sum (μ : FiniteLaw A) (f : (ι ⊕ κ → A) → ℝ) :
    (independent (fun _ : ι ⊕ κ => μ)).average f =
      (independent (fun _ : ι => μ)).average (fun x =>
        (independent (fun _ : κ => μ)).average (fun y => f (Sum.elim x y))) := by
  let E := Equiv.sumArrowEquivProdArrow ι κ A
  calc
    _ = ∑ xy : (ι → A) × (κ → A),
        (independent (fun _ : ι ⊕ κ => μ)).weight (Sum.elim xy.1 xy.2) *
          f (Sum.elim xy.1 xy.2) :=
      (E.symm.sum_comp (fun x => (independent (fun _ : ι ⊕ κ => μ)).weight x * f x)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, independent, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr, average, mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

end FiniteLaw

variable {α ρ A : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

abbrev OutsideIndex (control pivot : ρ → α) := {z : α // z ∈ outsideCoordinates control pivot}

def coordinateIndex (control pivot : ρ → α) : ρ ⊕ (ρ ⊕ OutsideIndex control pivot) → α :=
  Sum.elim control (Sum.elim pivot Subtype.val)

omit [DecidableEq ρ] in
lemma coordinateIndex_bijective (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) :
    Function.Bijective (coordinateIndex control pivot) := by
  classical
  have hout (z : OutsideIndex control pivot) :
      (∀ i, (z : α) ≠ control i) ∧ (∀ i, (z : α) ≠ pivot i) := by
    have hz : (z : α) ∉ controlCoordinates control ∧ (z : α) ∉ controlCoordinates pivot := by
      simpa only [outsideCoordinates, mem_compl, mem_union, not_or] using z.property
    constructor
    · intro i h
      exact hz.1 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
    · intro i h
      exact hz.2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
  constructor
  · intro x y hxy
    rcases x with i | (i | z) <;> rcases y with j | (j | z')
    · exact congrArg Sum.inl (hc hxy)
    · exact False.elim (hdisjoint j i hxy.symm)
    · exact False.elim ((hout z').1 i hxy.symm)
    · exact False.elim (hdisjoint i j hxy)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hp hxy)
    · exact False.elim ((hout z').2 i hxy.symm)
    · exact False.elim ((hout z).1 j hxy)
    · exact False.elim ((hout z).2 j hxy)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hxy)
  · intro z
    by_cases hz : z ∈ controlCoordinates control
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact ⟨Sum.inl i, rfl⟩
    · by_cases hz' : z ∈ controlCoordinates pivot
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hz'
        exact ⟨Sum.inr (Sum.inl i), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨z, by simp [outsideCoordinates, hz, hz']⟩), rfl⟩

noncomputable def coordinateEquiv (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) :
    ρ ⊕ (ρ ⊕ OutsideIndex control pivot) ≃ α :=
  Equiv.ofBijective (coordinateIndex control pivot) (coordinateIndex_bijective control pivot hc hp hdisjoint)

noncomputable def coordinateAssignment (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (base : OutsideIndex control pivot → A) (c y : ρ → A) : α → A :=
  fun z => Sum.elim c (Sum.elim y base) ((coordinateEquiv control pivot hc hp hdisjoint).symm z)

omit [DecidableEq ρ] in
lemma coordinateAssignment_index (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (base : OutsideIndex control pivot → A) (c y : ρ → A)
    (z : ρ ⊕ (ρ ⊕ OutsideIndex control pivot)) :
    coordinateAssignment control pivot hc hp hdisjoint base c y
      (coordinateIndex control pivot z) = Sum.elim c (Sum.elim y base) z := by
  exact congrArg (Sum.elim c (Sum.elim y base))
    ((coordinateEquiv control pivot hc hp hdisjoint).symm_apply_apply z)

theorem independent_average_three [Fintype A]
    (control pivot : ρ → α) (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (μ : FiniteLaw A) (f : (α → A) → ℝ) :
    (FiniteLaw.independent (fun _ : α => μ)).average f =
      (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
        (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
          (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
            f (coordinateAssignment control pivot hc hp hdisjoint base c y)))) := by
  classical
  rw [FiniteLaw.independent_average_equiv (coordinateEquiv control pivot hc hp hdisjoint)]
  rw [FiniteLaw.independent_average_sum]
  simp_rw [FiniteLaw.independent_average_sum]
  change (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
    (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
      (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
        f (coordinateAssignment control pivot hc hp hdisjoint base c y)))) = _
  calc
    _ = (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
        (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
          (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
            f (coordinateAssignment control pivot hc hp hdisjoint base c y)))) := by
      apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
      funext c
      exact FiniteLaw.average_comm _ _ _
    _ = _ := FiniteLaw.average_comm _ _ _

omit [DecidableEq ρ] in

lemma coordinateAssignment_integer (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (value : A → G)
    (base : OutsideIndex control pivot → A) (c y : ρ → A) :
    (fun z => value (coordinateAssignment control pivot hc hp hdisjoint base c y z)) =
      splitAssignment control pivot
        (fun z => if hz : z ∈ outsideCoordinates control pivot then value (base ⟨z, hz⟩) else 0)
        (fun i => value (c i)) (fun i => value (y i)) := by
  classical
  funext z
  obtain ⟨j, rfl⟩ := (coordinateEquiv control pivot hc hp hdisjoint).surjective z
  change value (coordinateAssignment control pivot hc hp hdisjoint base c y
    (coordinateIndex control pivot j)) = _
  rw [coordinateAssignment_index]
  change _ = splitAssignment control pivot _ _ _ (coordinateIndex control pivot j)
  rcases j with i | (i | z)
  · change value (c i) = splitAssignment control pivot _ _ _ (control i)
    rw [splitAssignment_control control pivot _ hc]
  · change value (y i) = splitAssignment control pivot _ _ _ (pivot i)
    rw [splitAssignment_pivot control pivot _ hp hdisjoint]
  · change value (base z) = splitAssignment control pivot _ _ _ (z : α)
    rw [splitAssignment_outside control pivot _ _ _ z.property]
    simp only [dite_true, z.property]

end MBoundsCoordinateSampling

section
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
theorem integral_independent_pairs_disjoint_minor (w : ρ → α → G) (control : ρ → α)
    (hind : LinearIndependent ℂ (Sum.elim (fun i z => (w i z : ℂ))
      (fun i => Pi.basisFun ℂ α (control i)))) :
    Function.Injective control ∧ ∃ pivot : ρ → α, Function.Injective pivot ∧
      (∀ i j, pivot i ≠ control j) ∧ (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  obtain ⟨hc, pivot, hp, hdisjoint, hdet⟩ :=
    independent_pairs_disjoint_minor (fun i z => (w i z : ℂ)) control hind
  refine ⟨hc, pivot, hp, hdisjoint, ?_⟩
  intro hz
  apply hdet
  change ((GaussianInt.toComplex).mapMatrix (Matrix.of fun i j => w i (pivot j))).det = 0
  rw [← (GaussianInt.toComplex).map_det, hz, map_zero]

end
section MWalksHighRankColumns

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

theorem full_coordinate_prime_rank_bound
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (w : ρ → α → G) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      gnorm (primeDifference P (fun i j => w i (pivot j)) y z i) ≤ M) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : G) ∣ ∑ z, w i z * ((x z).val : G)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  classical
  rw [FiniteLaw.probability, independent_average_three control pivot hc hp hdisjoint]
  apply (FiniteLaw.average_mono _ (g := fun _ =>
    Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ)) ?_).trans_eq
      (FiniteLaw.average_const _ _)
  intro base
  let base' : α → G := fun z =>
    if hz : z ∈ outsideCoordinates control pivot then ((base ⟨z, hz⟩).val : G) else 0
  have h := split_coordinate_prime_rank_bound P hP μ w control pivot hc hp hdisjoint
    hdet base' M a ha hatom hsize
  dsimp only at h
  convert h using 1
  apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
  funext c
  unfold FiniteLaw.probability
  apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
  funext y
  congr 1
  apply propext
  have heq := coordinateAssignment_integer control pivot hc hp hdisjoint
    (fun p : P => (p.val : G)) base c y
  simp_rw [show ∀ i,
      (coordinateAssignment control pivot hc hp hdisjoint base c y (control i)) = c i from
    fun i => coordinateAssignment_index control pivot hc hp hdisjoint base c y (Sum.inl i)]
  exact Iff.of_eq (congrArg (fun x : α → G =>
    ∀ i, ((c i).val : G) ∣ ∑ z, w i z * x z) heq)

theorem independent_pairs_prime_rank_bound
    (P : Finset G) (hP : ∀ p ∈ P, IsPrimaryPrime p) (μ : FiniteLaw P)
    (w : ρ → α → G) (control : ρ → α)
    (hind : LinearIndependent ℂ (Sum.elim (fun i z => (w i z : ℂ))
      (fun i => Pi.basisFun ℂ α (control i))))
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ pivot : ρ → α, Function.Injective pivot →
      (∀ i j, pivot i ≠ control j) → ∀ y z : ρ → P, ∀ i,
      gnorm (primeDifference P (fun i j => w i (pivot j)) y z i) ≤ M) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : G) ∣ ∑ z, w i z * ((x z).val : G)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  obtain ⟨hc, pivot, hp, hd, hdet⟩ := integral_independent_pairs_disjoint_minor w control hind
  exact full_coordinate_prime_rank_bound P hP μ w control pivot hc hp hd hdet M a ha hatom
    (hsize pivot hp hd)

end MWalksHighRankColumns
