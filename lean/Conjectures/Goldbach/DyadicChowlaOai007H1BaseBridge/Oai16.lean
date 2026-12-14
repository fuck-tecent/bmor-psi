import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai01
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai06
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai13
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai14
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Squarefree

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai16: 17 source units.
-/

namespace DyadicChowlaOai007

section MWalksDisjointCoordinates
namespace TwoPointCorrelations

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

noncomputable def outsideCoordinates (control pivot : ρ → α) : Finset α :=
  (controlCoordinates control ∪ controlCoordinates pivot)ᶜ

noncomputable def splitAssignment (control pivot : ρ → α) (base : α → ℤ)
    (c y : ρ → ℤ) : α → ℤ :=
  Function.extend control c (Function.extend pivot y base)

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma splitAssignment_control (control pivot : ρ → α) (base : α → ℤ)
    (hc : Function.Injective control) (c y : ρ → ℤ) (i : ρ) :
    splitAssignment control pivot base c y (control i) = c i := by
  exact hc.extend_apply _ _ _

omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma splitAssignment_pivot (control pivot : ρ → α) (base : α → ℤ)
    (hp : Function.Injective pivot) (hdisjoint : ∀ i j, pivot i ≠ control j)
    (c y : ρ → ℤ) (i : ρ) :
    splitAssignment control pivot base c y (pivot i) = y i := by
  unfold splitAssignment
  rw [Function.extend_apply' _ _ _ (by simpa only [not_exists] using fun j => (hdisjoint i j).symm)]
  exact hp.extend_apply _ _ _

omit [DecidableEq ρ] in
lemma splitAssignment_outside (control pivot : ρ → α) (base : α → ℤ)
    (c y : ρ → ℤ) {z : α} (hz : z ∈ outsideCoordinates control pivot) :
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
    (hdisjoint : ∀ i j, pivot i ≠ control j) (f : α → ℤ) :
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
  linarith only [hs]

omit [DecidableEq ρ] in

theorem row_splitAssignment (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (base : α → ℤ) (c y : ρ → ℤ) (i : ρ) :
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
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (base : α → ℤ) (M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ρ => μ)
    ν.average (fun c => ν.probability (fun y => ∀ i, ((c i).val : ℤ) ∣
      ∑ z, w i z * splitAssignment control pivot base
        (fun j => ((c j).val : ℤ)) (fun j => ((y j).val : ℤ)) z)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  let f (c : ρ → P) : ρ → ℤ :=
    (fun i j => w i (control j)) *ᵥ (fun j => ((c j).val : ℤ)) +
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

end TwoPointCorrelations
end MWalksDisjointCoordinates

section MBoundsCoordinateSampling
namespace TwoPointCorrelations

open Finset Matrix

namespace FiniteLaw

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
    (hdisjoint : ∀ i j, pivot i ≠ control j) (value : A → ℤ)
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

end TwoPointCorrelations
end MBoundsCoordinateSampling

section MWalksReducedIncidenceWalk
namespace TwoPointCorrelations

open SimpleGraph

variable {V : Type*}

def NoImmediateReturn : List V → Prop
  | a :: b :: c :: rest => a ≠ c ∧ NoImmediateReturn (b :: c :: rest)
  | _ => True

theorem walk_reduced_iff_noImmediateReturn {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : List.IsChain (· ≠ ·) p.edges ↔ NoImmediateReturn p.support := by
  induction p with
  | nil => simp [NoImmediateReturn]
  | @cons a b c hab p ih =>
      cases p with
      | nil => simp [NoImmediateReturn]
      | @cons b d c hbd q =>
          have he : s(a, b) ≠ s(b, d) ↔ a ≠ d := by
            simp [hab.ne]
          simp only [Walk.edges_cons, List.isChain_cons_cons, Walk.support_cons] at ih ⊢
          rw [← Walk.cons_tail_support q] at ih ⊢
          exact and_congr he ih

theorem vertex_list_isPath {G : SimpleGraph V} (hG : G.IsAcyclic)
    (l : List V) (hne : l ≠ []) (hchain : l.IsChain G.Adj) (hreturn : NoImmediateReturn l) :
    (Walk.ofSupport l hne hchain).IsPath := by
  apply (hG.isPath_iff_isChain _).mpr
  apply (walk_reduced_iff_noImmediateReturn _).mpr
  simpa only [Walk.support_ofSupport] using hreturn

variable {K ι : Type*} [Field K] [AddCommGroup V] [Module K V]

def incidenceVertices (i : ι) : List (V × ι) → List (ι ⊕ V)
  | [] => [.inl i]
  | (x, j) :: rest => .inl i :: .inr x :: incidenceVertices j rest

def IncidenceChain (anchor d : ι → V) (i : ι) : List (V × ι) → Prop
  | [] => True
  | (x, j) :: rest =>
      (∃ t : K, x = anchor i + t • d i) ∧
      (∃ t : K, x = anchor j + t • d j) ∧ IncidenceChain anchor d j rest

def IncidenceReduced (i : ι) : List (V × ι) → Prop
  | [] => True
  | (x, j) :: rest => i ≠ j ∧
      (∀ y k, rest.head? = some (y, k) → x ≠ y) ∧ IncidenceReduced j rest

omit [AddCommGroup V] in
lemma incidenceVertices_ne_nil (i : ι) (steps : List (V × ι)) :
    incidenceVertices i steps ≠ [] := by
  cases steps <;> simp [incidenceVertices]

theorem incidenceVertices_isChain (anchor d : ι → V) (i : ι) (steps : List (V × ι))
    (h : IncidenceChain (K := K) anchor d i steps) :
    (incidenceVertices i steps).IsChain (affineIncidenceGraph (K := K) anchor d).Adj := by
  induction steps generalizing i with
  | nil => exact .singleton _
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      rcases h with ⟨hi, hj, hrest⟩
      have htail := ih j hrest
      cases rest with
      | nil => exact .cons_cons hi (.cons_cons hj (.singleton _))
      | cons step rest => exact .cons_cons hi (.cons_cons hj htail)

omit [AddCommGroup V] in
theorem incidenceVertices_noImmediateReturn (i : ι) (steps : List (V × ι))
    (h : IncidenceReduced i steps) : NoImmediateReturn (incidenceVertices i steps) := by
  induction steps generalizing i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      rcases h with ⟨hij, hpoint, hrest⟩
      have htail := ih j hrest
      cases rest with
      | nil => simpa [incidenceVertices, NoImmediateReturn] using hij
      | cons step rest =>
          rcases step with ⟨y, k⟩
          have hxy : x ≠ y := hpoint y k rfl
          change (Sum.inl i : ι ⊕ V) ≠ Sum.inl j ∧
            (Sum.inr x : ι ⊕ V) ≠ Sum.inr y ∧ _
          exact ⟨fun h => hij (Sum.inl.inj h), fun h => hxy (Sum.inr.inj h), htail⟩

theorem incidence_vertices_simple (anchor d : ι → V) (hd : LinearIndependent K d)
    (i : ι) (steps : List (V × ι))
    (hc : IncidenceChain (K := K) anchor d i steps) (hr : IncidenceReduced i steps) :
    (Walk.ofSupport (incidenceVertices i steps) (incidenceVertices_ne_nil i steps)
      (incidenceVertices_isChain anchor d i steps hc)).IsPath :=
  vertex_list_isPath (affineIncidenceGraph_isAcyclic anchor d hd) _ _ _
    (incidenceVertices_noImmediateReturn i steps hr)

end TwoPointCorrelations
end MWalksReducedIncidenceWalk

section MWalksIncidenceDecoding
namespace TwoPointCorrelations

variable {ι V W : Type*}

theorem incidenceVertices_length (i : ι) (steps : List (V × ι)) :
    (incidenceVertices i steps).length = 2 * steps.length + 1 := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simp only [incidenceVertices, List.length_cons, ih]
      omega

theorem evenEntries_incidenceVertices (f : ι ⊕ V → W) (i : ι) (steps : List (V × ι)) :
    evenEntries ((incidenceVertices i steps).map f) =
      (i :: steps.map Prod.snd).map (fun j => f (.inl j)) := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simpa only [incidenceVertices, List.map_cons, evenEntries] using
        congrArg (fun l => f (.inl i) :: l) (ih j)

theorem evenEntries_incidenceVertices_length (i : ι) (steps : List (V × ι)) :
    (evenEntries (incidenceVertices i steps)).length = steps.length + 1 := by
  have h := evenEntries_incidenceVertices (fun x : ι ⊕ V => x) i steps
  simpa using congrArg List.length h

end TwoPointCorrelations
end MWalksIncidenceDecoding

section MBoundsQuotientRunPaths
namespace TwoPointCorrelations

open Finset SimpleGraph

variable {K α ι : Type*} [Field K] [Fintype α]

def QuotientRunData (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (a : ℕ) (i : ι) :
    List (ℕ × ι) → Prop
  | [] => True
  | (b, j) :: rest =>
      a ≤ b ∧ (∀ t ∈ Ico a b, label t = regularLabel i) ∧
      (∑ t ∈ Ico a b, coefficient t) ≠ 0 ∧ i ≠ j ∧
      (∃ c : K, D.mkQ (formalDeparture label coefficient b) = anchor j +
        c • D.mkQ (Pi.basisFun K α (regularLabel j))) ∧
      QuotientRunData D anchor regularLabel label coefficient b j rest

noncomputable def quotientRunSteps (D : Submodule K (α → K)) (label : ℕ → α)
    (coefficient : ℕ → K) (steps : List (ℕ × ι)) : List (((α → K) ⧸ D) × ι) :=
  steps.map (fun p => (D.mkQ (formalDeparture label coefficient p.1), p.2))

theorem quotientRunData_incidenceChain (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hstart : ∃ c : K, D.mkQ (formalDeparture label coefficient a) = anchor i +
      c • D.mkQ (Pi.basisFun K α (regularLabel i)))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    IncidenceChain (K := K) anchor (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))) i
      (quotientRunSteps D label coefficient steps) := by
  induction steps generalizing a i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨b, j⟩
      rcases hdata with ⟨hab, hconst, _, _, hnext, hrest⟩
      refine ⟨?_, hnext, ih b j hnext hrest⟩
      exact affine_line_successor _ _ _ _ hstart _
        (quotient_departure_const_run D label coefficient a b hab (regularLabel i) hconst)

theorem quotientRunData_reduced (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K)
    (hdir : ∀ j, D.mkQ (Pi.basisFun K α (regularLabel j)) ≠ 0)
    (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    IncidenceReduced i (quotientRunSteps D label coefficient steps) := by
  induction steps generalizing a i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨b, j⟩
      rcases hdata with ⟨_, _, _, hij, _, hrest⟩
      refine ⟨hij, ?_, ih b j hrest⟩
      intro y k hhead
      cases rest with
      | nil => simp at hhead
      | cons step rest =>
          rcases step with ⟨c, l⟩
          simp only [List.map_cons, List.head?_cons, Option.some.injEq,
            Prod.mk.injEq] at hhead
          rcases hhead with ⟨rfl, rfl⟩
          rcases hrest with ⟨hbc, hconst, hnonzero, _, _, _⟩
          exact quotient_run_endpoints_ne D label coefficient b c hbc (regularLabel j)
            hconst (hdir j) hnonzero

theorem quotientRunData_simple (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hstart : ∃ c : K, D.mkQ (formalDeparture label coefficient a) = anchor i +
      c • D.mkQ (Pi.basisFun K α (regularLabel i)))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    (Walk.ofSupport (incidenceVertices i (quotientRunSteps D label coefficient steps))
      (incidenceVertices_ne_nil _ _)
      (incidenceVertices_isChain anchor _ _ _
        (quotientRunData_incidenceChain D anchor regularLabel label coefficient a i steps hstart hdata))).IsPath := by
  exact incidence_vertices_simple anchor _ hind i _
    (quotientRunData_incidenceChain D anchor regularLabel label coefficient a i steps hstart hdata)
    (quotientRunData_reduced D anchor regularLabel label coefficient
      (fun j => hind.ne_zero j) a i steps hdata)

end TwoPointCorrelations
end MBoundsQuotientRunPaths

section MBoundsRunTransitionPaths
namespace TwoPointCorrelations

open Finset

variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]

def scanRunTransitions (runLabel : ℕ → ι) : ℕ → ℕ → ι → List (ℕ × ι)
  | _, 0, _ => []
  | n, len + 1, previous =>
      if runLabel n = previous then scanRunTransitions runLabel (n + 1) len previous
      else (n, runLabel n) :: scanRunTransitions runLabel (n + 1) len (runLabel n)

theorem scanRunTransitions_data (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (runLabel : ℕ → ι)
    (start finish : ℕ)
    (hlabel : ∀ t ∈ Ico start finish, label t = regularLabel (runLabel t))
    (hline : ∀ t ∈ Ico start finish,
      ∃ c : K, D.mkQ (formalDeparture label coefficient t) = anchor (runLabel t) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (runLabel t))))
    (hnonzero : ∀ a b i, start ≤ a → a < b → b ≤ finish →
      (∀ t ∈ Ico a b, label t = regularLabel i) → (∑ t ∈ Ico a b, coefficient t) ≠ 0)
    (a n len : ℕ) (i : ι) (hsa : start ≤ a) (han : a < n) (hend : n + len ≤ finish)
    (hcurrent : runLabel a = i)
    (hconst : ∀ t ∈ Ico a n, label t = regularLabel i) :
    QuotientRunData D anchor regularLabel label coefficient a i
      (scanRunTransitions runLabel n len i) := by
  induction len generalizing a n i with
  | zero => trivial
  | succ len ih =>
      have hn : n ∈ Ico start finish := mem_Ico.mpr ⟨by omega, by omega⟩
      by_cases heq : runLabel n = i
      · rw [scanRunTransitions, ite_eq_left heq]
        apply ih a (n + 1) i hsa (by omega) (by omega) hcurrent
        intro t ht
        rcases mem_Ico.mp ht with ⟨hat, htn⟩
        by_cases htn' : t < n
        · exact hconst t (mem_Ico.mpr ⟨hat, htn'⟩)
        · have hteq : t = n := by omega
          subst t
          simpa only [heq] using hlabel n hn
      · rw [scanRunTransitions, ite_eq_right heq]
        refine ⟨han.le, hconst, hnonzero a n i hsa han (by omega) hconst,
          Ne.symm heq, hline n hn, ?_⟩
        apply ih n (n + 1) (runLabel n) (by omega) (by omega) (by omega) rfl
        intro t ht
        have hteq : t = n := by have := mem_Ico.mp ht; omega
        subst t
        exact hlabel n hn

theorem regular_segment_run_data (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (runLabel : ℕ → ι)
    (start len : ℕ) (hlen : 0 < len)
    (hlabel : ∀ t ∈ Ico start (start + len), label t = regularLabel (runLabel t))
    (hline : ∀ t ∈ Ico start (start + len),
      ∃ c : K, D.mkQ (formalDeparture label coefficient t) = anchor (runLabel t) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (runLabel t))))
    (hnonzero : ∀ a b i, start ≤ a → a < b → b ≤ start + len →
      (∀ t ∈ Ico a b, label t = regularLabel i) → (∑ t ∈ Ico a b, coefficient t) ≠ 0) :
    QuotientRunData D anchor regularLabel label coefficient start (runLabel start)
      (scanRunTransitions runLabel (start + 1) (len - 1) (runLabel start)) := by
  apply scanRunTransitions_data D anchor regularLabel label coefficient runLabel start
    (start + len) hlabel hline hnonzero start (start + 1) (len - 1) (runLabel start)
    le_rfl (by omega) (by omega) rfl
  intro t ht
  have hteq : t = start := by have := mem_Ico.mp ht; omega
  subst t
  exact hlabel start (mem_Ico.mpr ⟨le_rfl, by omega⟩)

end TwoPointCorrelations
end MBoundsRunTransitionPaths

section MWalksIndexedRuns
namespace TwoPointCorrelations

open Finset

variable {α : Type*} [DecidableEq α]

def IndexedRunStep (label : ℕ → α) (a b : ℕ × α) : Prop :=
  a.1 < b.1 ∧ label a.1 = a.2 ∧ label b.1 = b.2 ∧ a.2 ≠ b.2 ∧
    ∀ t ∈ Ico a.1 b.1, label t = a.2

theorem scanRunTransitions_chain (label : ℕ → α) (a n len : ℕ) (i : α)
    (han : a < n) (hcurrent : label a = i)
    (hconst : ∀ t ∈ Ico a n, label t = i) :
    ((a, i) :: scanRunTransitions label n len i).IsChain (IndexedRunStep label) := by
  induction len generalizing a n i with
  | zero => exact .singleton _
  | succ len ih =>
      by_cases heq : label n = i
      · rw [scanRunTransitions, ite_eq_left heq]
        apply ih a (n + 1) i (by omega) hcurrent
        intro t ht
        rcases mem_Ico.mp ht with ⟨hat, htn⟩
        by_cases htn' : t < n
        · exact hconst t (mem_Ico.mpr ⟨hat, htn'⟩)
        · have he : t = n := by omega
          simpa only [he] using heq
      · rw [scanRunTransitions, ite_eq_right heq]
        apply List.IsChain.cons_cons
        · exact ⟨han, hcurrent, rfl, Ne.symm heq, hconst⟩
        · apply ih n (n + 1) (label n) (by omega) rfl
          intro t ht
          have he : t = n := by have := mem_Ico.mp ht; omega
          simp only [he]

theorem scanRunTransitions_mem (label : ℕ → α) (n len : ℕ) (previous : α)
    (p : ℕ × α) (hp : p ∈ scanRunTransitions label n len previous) :
    n ≤ p.1 ∧ p.1 < n + len ∧ label p.1 = p.2 := by
  induction len generalizing n previous with
  | zero => simp [scanRunTransitions] at hp
  | succ len ih =>
      by_cases heq : label n = previous
      · rw [scanRunTransitions, ite_eq_left heq] at hp
        obtain ⟨hl, hu, he⟩ := ih (n + 1) previous hp
        exact ⟨by omega, by omega, he⟩
      · rw [scanRunTransitions, ite_eq_right heq, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨le_rfl, by omega, rfl⟩
        · obtain ⟨hl, hu, he⟩ := ih (n + 1) (label n) hp
          exact ⟨by omega, by omega, he⟩

def indexedBlockRuns (label : ℕ → α) (start len : ℕ) : List (ℕ × α) :=
  match len with
  | 0 => []
  | len + 1 => (start, label start) :: scanRunTransitions label (start + 1) len (label start)

theorem indexedBlockRuns_chain (label : ℕ → α) (start len : ℕ) :
    (indexedBlockRuns label start len).IsChain (IndexedRunStep label) := by
  cases len with
  | zero => exact .nil
  | succ len =>
      apply scanRunTransitions_chain label start (start + 1) len (label start) (by omega) rfl
      intro t ht
      have he : t = start := by have := mem_Ico.mp ht; omega
      simp only [he]

theorem indexedBlockRuns_mem (label : ℕ → α) (start len : ℕ) (p : ℕ × α)
    (hp : p ∈ indexedBlockRuns label start len) :
    start ≤ p.1 ∧ p.1 < start + len ∧ label p.1 = p.2 := by
  cases len with
  | zero => simp [indexedBlockRuns] at hp
  | succ len =>
      simp only [indexedBlockRuns, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨le_rfl, by omega, rfl⟩
      · obtain ⟨hl, hu, he⟩ := scanRunTransitions_mem label (start + 1) len (label start) p hp
        exact ⟨by omega, by omega, he⟩

def blockLabelList (label : ℕ → α) (start len : ℕ) : List α :=
  (List.range len).map (fun j => label (start + j))

omit [DecidableEq α] in
lemma blockLabelList_succ (label : ℕ → α) (start len : ℕ) :
    blockLabelList label start (len + 1) = label start :: blockLabelList label (start + 1) len := by
  simp only [blockLabelList, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
    List.map_map, Function.comp_def]
  congr 2
  funext j
  congr 1
  omega

lemma scanRunTransitions_labels (label : ℕ → α) (n len : ℕ) (previous : α) :
    (scanRunTransitions label n len previous).map Prod.snd =
      columnRunHeads ((blockLabelList label n len).map some) (some previous) := by
  induction len generalizing n previous with
  | zero => rfl
  | succ len ih =>
      rw [blockLabelList_succ]
      by_cases heq : label n = previous
      · simp [scanRunTransitions, columnRunHeads, heq, ih]
      · have hne : previous ≠ label n := Ne.symm heq
        simp [scanRunTransitions, columnRunHeads, heq, hne, ih]

theorem indexedBlockRuns_labels (label : ℕ → α) (start len : ℕ) :
    (indexedBlockRuns label start len).map Prod.snd =
      columnRunHeads ((blockLabelList label start len).map some) none := by
  cases len with
  | zero => rfl
  | succ len =>
      simp only [indexedBlockRuns, List.map_cons, scanRunTransitions_labels,
        blockLabelList_succ, List.map_cons, columnRunHeads]
      simp

theorem indexedBlockRuns_partition (label : ℕ → α) (start len : ℕ) (omitted : α → Bool) :
    (partitionColumnRuns (fun p => omitted p.2) (indexedBlockRuns label start len)).map
        (Sum.map (List.map Prod.snd) Prod.snd) =
      partitionColumnRuns omitted (columnRunHeads ((blockLabelList label start len).map some) none) := by
  rw [← partitionColumnRuns_map, indexedBlockRuns_labels]

end TwoPointCorrelations
end MWalksIndexedRuns

section MBoundsPerfectBlockPositions
namespace TwoPointCorrelations

variable {α : Type*}

theorem subdivideColumnChunks_regular_origin (s : ℕ) (chunks : List (List α ⊕ α))
    (block : List α) (hb : Sum.inl block ∈ subdivideColumnChunks s chunks) :
    ∃ large, Sum.inl large ∈ chunks ∧ block ∈ shortBlocks s large := by
  obtain ⟨piece, hp, hb⟩ := List.mem_flatMap.mp hb
  cases piece with
  | inl large =>
      simp only [Sum.elim_inl, List.mem_map, Sum.inl.injEq] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      exact ⟨large, hp, hl⟩
  | inr a => simp at hb

theorem initialColumnChunks_regular_origin (entries : List (α × Bool))
    (block : List α) (hb : Sum.inl block ∈ initialColumnChunks entries) :
    ∃ raw, Sum.inl raw ∈ partitionColumnRuns (fun a : α × Bool => !a.2) entries ∧
      block = raw.map Prod.fst := by
  obtain ⟨piece, hp, he⟩ := List.mem_map.mp hb
  cases piece with
  | inl raw =>
      simp only [Sum.map_inl, Sum.inl.injEq] at he
      exact ⟨raw, hp, he.symm⟩
  | inr a => simp at he

theorem shortPerfectColumnChunks_regular_positions (s : ℕ) (entries : List (α × Bool))
    (block : List α) (hb : Sum.inl block ∈ shortPerfectColumnChunks s entries) :
    block.IsInfix (entries.map Prod.fst) ∧ ∀ a ∈ block, (a, true) ∈ entries := by
  obtain ⟨large, hl, hsub⟩ := subdivideColumnChunks_regular_origin s
    (initialColumnChunks entries) block hb
  obtain ⟨raw, hr, rfl⟩ := initialColumnChunks_regular_origin entries large hl
  have hi := partitionColumnRuns_regular_infix (fun a : α × Bool => !a.2) entries raw hr
  have hs := shortBlocks_infix s (raw.map Prod.fst) block hsub
  refine ⟨hs.trans (hi.map Prod.fst), ?_⟩
  intro a ha
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (hs.subset ha)
  have hpreg := (partitionColumnRuns_regular_entries (fun a : α × Bool => !a.2) entries raw hr).2 p hp
  have hmem := hi.subset hp
  rcases p with ⟨b, perfect⟩
  cases perfect <;> simp_all

theorem blockLabelList_take (label : ℕ → α) (start total len : ℕ) (h : len ≤ total) :
    (blockLabelList label start total).take len = blockLabelList label start len := by
  induction len generalizing start total with
  | zero => simp [blockLabelList]
  | succ len ih =>
      cases total with
      | zero => omega
      | succ total =>
          rw [blockLabelList_succ, blockLabelList_succ, List.take_succ_cons, ih]
          omega

theorem blockLabelList_drop_take (label : ℕ → α) (start total a len : ℕ)
    (h : a + len ≤ total) :
    ((blockLabelList label start total).drop a).take len = blockLabelList label (start + a) len := by
  induction a generalizing start total with
  | zero => simpa using blockLabelList_take label start total len (by simpa using h)
  | succ a ih =>
      cases total with
      | zero => omega
      | succ total =>
          rw [blockLabelList_succ, List.drop_succ_cons, ih (start + 1) total (by omega)]
          congr 1
          omega

theorem subword_blockLabelList_positions (label : ℕ → α) (start total : ℕ)
    (block : List α) (hb : block.IsInfix (blockLabelList label start total)) :
    ∃ a, a + block.length ≤ total ∧ block = blockLabelList label (start + a) block.length := by
  obtain ⟨before, after, he⟩ := hb
  have hlen : before.length + block.length ≤ total := by
    have ht := congrArg List.length he
    simp only [List.length_append, blockLabelList, List.length_map, List.length_range] at ht
    omega
  refine ⟨before.length, hlen, ?_⟩
  rw [← blockLabelList_drop_take label start total before.length block.length hlen, ← he]
  simp

theorem shortPerfectColumnChunks_regular_size (s : ℕ) (hs : 0 < s)
    (entries : List (α × Bool)) (block : List α)
    (hb : Sum.inl block ∈ shortPerfectColumnChunks s entries) : block.length ≤ s := by
  obtain ⟨large, _, hsub⟩ := subdivideColumnChunks_regular_origin s
    (initialColumnChunks entries) block hb
  exact shortBlocks_size s hs large block hsub

theorem shortPerfectColumnChunks_position_intervals (N s : ℕ) (perfect : ℕ → Bool)
    (block : List ℕ)
    (hb : Sum.inl block ∈ shortPerfectColumnChunks s
      ((List.range N).map (fun i => (i, perfect i)))) :
    ∃ start, start + block.length ≤ N ∧
      block = (List.range block.length).map (fun i => start + i) ∧
      ∀ i ∈ block, perfect i = true := by
  obtain ⟨hinfix, hperfect⟩ := shortPerfectColumnChunks_regular_positions s _ block hb
  have hi : block.IsInfix (blockLabelList id 0 N) := by
    simpa [blockLabelList, List.map_map, Function.comp_def] using hinfix
  obtain ⟨start, hbound, hblock⟩ := subword_blockLabelList_positions id 0 N block hi
  refine ⟨start, hbound, ?_, ?_⟩
  · simpa [blockLabelList] using hblock
  · intro i hi
    obtain ⟨j, _, heq⟩ := List.mem_map.mp (hperfect i hi)
    have hji : j = i := congrArg Prod.fst heq
    simpa only [hji] using congrArg Prod.snd heq

end TwoPointCorrelations
end MBoundsPerfectBlockPositions

section MBoundsPerfectIntervalFamily
namespace TwoPointCorrelations

def intervalPositions (b : ℕ × ℕ) : List ℕ :=
  (List.range b.2).map (fun j => b.1 + j)

private theorem choose_interval_family (N : ℕ) (perfect : ℕ → Bool)
    (blocks : List (List ℕ))
    (hblocks : ∀ block ∈ blocks, ∃ start, start + block.length ≤ N ∧
      block = intervalPositions (start, block.length) ∧ ∀ i ∈ block, perfect i = true) :
    ∃ intervals : List (ℕ × ℕ), intervals.map intervalPositions = blocks ∧
      ∀ b ∈ intervals, b.1 + b.2 ≤ N ∧ ∀ i ∈ intervalPositions b, perfect i = true := by
  induction blocks with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons block blocks ih =>
      obtain ⟨start, hbound, heq, hp⟩ := hblocks block List.mem_cons_self
      obtain ⟨intervals, hi, hv⟩ := ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))
      refine ⟨(start, block.length) :: intervals, ?_, ?_⟩
      · simpa only [List.map_cons, hi] using congrArg (fun tail => tail :: blocks) heq.symm
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hbound, by simpa only [← heq] using hp⟩
        · exact hv b hb

variable {α : Type*}

theorem perfectChunkLength_eq_sum (chunks : List (List α ⊕ α)) :
    perfectChunkLength chunks =
      ((chunks.filterMap (Sum.elim some (fun _ => none))).map List.length).sum := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk with
      | inl block =>
          simpa [perfectChunkLength, List.filterMap_cons, Sum.elim] using
            congrArg (fun n => block.length + n) ih
      | inr a =>
          simpa [perfectChunkLength, List.filterMap_cons, Sum.elim] using ih

theorem shortPerfectColumnChunks_interval_family (N s : ℕ) (perfect : ℕ → Bool) :
    ∃ intervals : List (ℕ × ℕ),
      intervals.map intervalPositions =
        ((shortPerfectColumnChunks s ((List.range N).map (fun i => (i, perfect i)))).filterMap
          (Sum.elim some (fun _ => none))) ∧
      intervals.length = perfectChunkCount
        (shortPerfectColumnChunks s ((List.range N).map (fun i => (i, perfect i)))) ∧
      (intervals.map Prod.snd).sum ≤ N ∧
      ∀ b ∈ intervals, b.1 + b.2 ≤ N ∧ ∀ i ∈ intervalPositions b, perfect i = true := by
  let chunks := shortPerfectColumnChunks s ((List.range N).map (fun i => (i, perfect i)))
  obtain ⟨intervals, he, hv⟩ := choose_interval_family N perfect
    (chunks.filterMap (Sum.elim some (fun _ => none))) (by
      intro block hb
      obtain ⟨piece, hp, heq⟩ := List.mem_filterMap.mp hb
      cases piece with
      | inl b =>
          cases heq
          exact shortPerfectColumnChunks_position_intervals N s perfect block hp
      | inr a => simp at heq)
  refine ⟨intervals, he, ?_, ?_, hv⟩
  · have h := congrArg List.length he
    simpa only [List.length_map, perfectChunkCount] using h
  · have hlen : (intervals.map Prod.snd).sum = perfectChunkLength chunks := by
      rw [perfectChunkLength_eq_sum, ← he, List.map_map]
      simp only [intervalPositions, List.length_map, List.length_range, Function.comp_def]
    rw [hlen]
    have h := perfectChunkLength_le_entries chunks
    rw [show columnChunkEntries chunks = (List.range N).map (fun i => (i, perfect i)) from
      shortPerfectColumnChunks_entries s _] at h
    simpa only [List.length_map, List.length_range] using h

end TwoPointCorrelations
end MBoundsPerfectIntervalFamily

section MBoundsShortColumnBlocks
namespace TwoPointCorrelations

variable {α : Type*} {n : ℕ}

def columnNatLabel (label : Fin n → α) (hn : 0 < n) (t : ℕ) : α :=
  if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩

def columnNatPerfect (perfect : Finset (Fin n)) (t : ℕ) : Bool :=
  if ht : t < n then decide ((⟨t, ht⟩ : Fin n) ∈ perfect) else false

theorem columnNatLabel_fin (label : Fin n → α) (hn : 0 < n) (i : Fin n) :
    columnNatLabel label hn i.val = label i := by
  simp only [columnNatLabel, dite_eq_left i.isLt, Fin.eta]

theorem columnNatPerfect_fin (perfect : Finset (Fin n)) (i : Fin n) :
    columnNatPerfect perfect i.val = decide (i ∈ perfect) := by
  simp [columnNatPerfect, i.isLt]

theorem range_map_eq_ofFn {β : Type*} (f : ℕ → β) (n : ℕ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  simpa using (List.ofFn_getElem_eq_map (List.range n) f).symm

def shortColumnChunks (label : Fin n → α) (hn : 0 < n) (perfect : Finset (Fin n)) (s : ℕ) :
    List (List α ⊕ α) :=
  (shortPerfectColumnChunks s ((List.range n).map (fun t => (t, columnNatPerfect perfect t)))).map
    (Sum.map (List.map (columnNatLabel label hn)) (columnNatLabel label hn))

theorem shortColumnChunks_entries (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (s : ℕ) :
    columnChunkEntries (shortColumnChunks label hn perfect s) =
      (columnPositionEntries perfect).map (fun p => (label p.1, p.2)) := by
  rw [shortColumnChunks, columnChunkEntries_map, shortPerfectColumnChunks_entries]
  simp only [Function.comp_def, range_map_eq_ofFn, columnNatLabel_fin,
    columnNatPerfect_fin, columnPositionEntries, List.map_ofFn]

theorem shortColumnChunks_blocks (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (s : ℕ) (hs : 0 < s) :
    ∃ blocks : List (ℕ × ℕ),
      (shortColumnChunks label hn perfect s).filterMap (Sum.elim some (fun _ => none)) =
        blocks.map (fun b => blockLabelList (columnNatLabel label hn) b.1 b.2) ∧
      (blocks.map Prod.snd).sum ≤ n ∧
      blocks.length ≤ n / s + ((columnPositionEntries perfect).filter (fun p => !p.2)).length + 1 ∧
      ∀ b ∈ blocks, b.1 + b.2 ≤ n ∧ b.2 ≤ s ∧
        ∀ t ∈ intervalPositions b, columnNatPerfect perfect t = true := by
  let entries := (List.range n).map (fun t => (t, columnNatPerfect perfect t))
  let chunks := shortPerfectColumnChunks s entries
  obtain ⟨blocks, hblocks, hcount, hsum, hvalid⟩ :=
    shortPerfectColumnChunks_interval_family n s (columnNatPerfect perfect)
  refine ⟨blocks, ?_, hsum, ?_, ?_⟩
  · change (chunks.map (Sum.map (List.map (columnNatLabel label hn)) (columnNatLabel label hn))).filterMap _ = _
    rw [mapped_pieces_regular, ← hblocks, List.map_map]
    simp only [intervalPositions, blockLabelList, List.map_map, Function.comp_def]
  · have hc := shortPerfectColumnChunks_count s entries
    rw [← hcount] at hc
    have hflags : (entries.filter (fun p => !p.2)).length =
        ((columnPositionEntries perfect).filter (fun p => !p.2)).length := by
      have he : entries = (columnPositionEntries perfect).map (fun p => (p.1.val, p.2)) := by
        simp only [entries, range_map_eq_ofFn, columnNatPerfect_fin, columnPositionEntries, List.map_ofFn, Function.comp_def]
      rw [he, List.filter_map, List.length_map]
      rfl
    have he : entries.length = n := by simp only [entries, List.length_map, List.length_range]
    simpa only [he, hflags] using hc
  · intro b hb
    refine ⟨(hvalid b hb).1, ?_, (hvalid b hb).2⟩
    have hm : intervalPositions b ∈ chunks.filterMap (Sum.elim some (fun _ => none)) := by
      rw [← hblocks]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
    obtain ⟨piece, hp, he⟩ := List.mem_filterMap.mp hm
    have hi : Sum.inl (intervalPositions b) ∈ chunks := by
      cases piece with
      | inl block => cases he; exact hp
      | inr a => simp at he
    have hl := shortPerfectColumnChunks_regular_size s hs entries (intervalPositions b) hi
    simpa only [intervalPositions, List.length_map, List.length_range] using hl

end TwoPointCorrelations
end MBoundsShortColumnBlocks

section MWalksRetainedDivisorMass
namespace TwoPointCorrelations

open Finset
open scoped Classical

def retainedPrimeDivisors (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)

lemma primeSubset_product_injective (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) S.powerset := by
  intro U hU V hV heq
  have hU' : U ⊆ S := mem_powerset.mp hU
  have hV' : V ⊆ S := mem_powerset.mp hV
  have hprimeU : ∀ p ∈ U, Nat.Prime p := fun p hp => hS p (hU' hp)
  have hprimeV : ∀ p ∈ V, Nat.Prime p := fun p hp => hS p (hV' hp)
  have hfactors := congrArg Nat.primeFactors heq
  simpa only [Nat.primeFactors_prod hprimeU, Nat.primeFactors_prod hprimeV] using hfactors

lemma retainedPrimeDivisor_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ retainedPrimeDivisors S) : 0 < u := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  exact prod_pos (fun p hp => (hS p ((mem_powerset.mp hU) hp)).pos)

lemma retainedPrimeDivisor_factors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ retainedPrimeDivisors S) : u.primeFactors ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  have hUS : U ⊆ S := mem_powerset.mp hU
  rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp))]
  exact hUS

lemma retainedPrimeDivisor_card_factors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ retainedPrimeDivisors S) : u.primeFactors.card ≤ S.card :=
  card_le_card (retainedPrimeDivisor_factors S hS hu)

theorem retainedPrimeDivisors_weighted_mass (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℝ) :
    (∑ u ∈ retainedPrimeDivisors S, (∏ p ∈ u.primeFactors, w p) / (u : ℝ)) =
      ∏ p ∈ S, (1 + w p / (p : ℝ)) := by
  unfold retainedPrimeDivisors
  rw [sum_image (primeSubset_product_injective S hS)]
  calc
    _ = ∑ U ∈ S.powerset, ∏ p ∈ U, (w p / (p : ℝ)) := by
      apply sum_congr rfl
      intro U hU
      have hUS : U ⊆ S := mem_powerset.mp hU
      rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp)), Nat.cast_prod,
        prod_div_distrib]
    _ = _ := (prod_one_add S).symm

end TwoPointCorrelations
end MWalksRetainedDivisorMass

section MBoundsCenterBandExpansion
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def natDivisibilityIndicator (d n : ℕ) : ℂ := if d ∣ n then 1 else 0

lemma primeProduct_dvd_iff (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro h
    by_cases hn : n = 0
    · simp [hn]
    · have hsub : S ⊆ n.primeFactors := fun p hp => (hS p hp).mem_primeFactors (h p hp) hn
      exact (prod_dvd_prod_of_subset S n.primeFactors (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd n)

lemma natDivisibilityIndicator_product (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, natDivisibilityIndicator p n) =
      natDivisibilityIndicator (∏ p ∈ S, p) n := by
  by_cases hd : (∏ p ∈ S, p) ∣ n
  · have hp := (primeProduct_dvd_iff S hS n).mp hd
    unfold natDivisibilityIndicator
    simp only [hd, ite_true]
    exact prod_eq_one (fun p hpS => ite_eq_left (hp p hpS))
  · have hn : ¬∀ p ∈ S, p ∣ n := fun h => hd ((primeProduct_dvd_iff S hS n).mpr h)
    push Not at hn
    obtain ⟨p, hp, hpn⟩ := hn
    have hz : (∏ p ∈ S, natDivisibilityIndicator p n) = 0 :=
      prod_eq_zero hp (by simp [natDivisibilityIndicator, hpn])
    rw [hz]
    simp only [natDivisibilityIndicator, hd, ite_false]

theorem centerBand_expansion (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (θ : ℂ) (n : ℕ) :
    (∏ p ∈ S, (natDivisibilityIndicator p n - θ / (p : ℂ))) =
      ∑ W ∈ S.powerset, ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
        natDivisibilityIndicator (∏ p ∈ S \ W, p) n := by
  rw [prod_sub]
  apply sum_congr rfl
  intro W _
  rw [natDivisibilityIndicator_product (S \ W)
    (fun p hp => hS p (mem_sdiff.mp hp).1) n]
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod, neg_pow]
  ring

lemma primeSubset_product_one_lt (W : Finset ℕ) (hW : ∀ p ∈ W, Nat.Prime p)
    (hne : W.Nonempty) : 1 < ∏ p ∈ W, p := by
  obtain ⟨p, hp⟩ := hne
  have hpos : 0 < ∏ p ∈ W, p := prod_pos (fun q hq => (hW q hq).pos)
  have hle : p ≤ ∏ q ∈ W, q := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun q : ℕ => q) hp)
  exact (hW p hp).one_lt.trans_le hle

lemma primeSubset_factorization (S W : Finset ℕ) (hW : W ⊆ S) :
    (∏ p ∈ S \ W, p) * (∏ p ∈ W, p) = ∏ p ∈ S, p := by
  rw [← prod_union sdiff_disjoint, sdiff_union_of_subset hW]

end TwoPointCorrelations
end MBoundsCenterBandExpansion

section MBoundsCenterBandReindex
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem centerBand_nonraw_expansion (D : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p) (θ : ℂ) (n : ℕ) :
    (∏ p ∈ D, (natDivisibilityIndicator p n - θ / (p : ℂ))) -
        natDivisibilityIndicator (∏ p ∈ D, p) n =
      ∑ W ∈ D.powerset.filter Finset.Nonempty,
        ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
          natDivisibilityIndicator (∏ p ∈ D \ W, p) n := by
  let F : Finset ℕ → ℂ := fun W =>
    ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
      natDivisibilityIndicator (∏ p ∈ D \ W, p) n
  have hF : F ∅ = natDivisibilityIndicator (∏ p ∈ D, p) n := by simp [F]
  have hfilter : D.powerset.filter Finset.Nonempty = D.powerset.erase ∅ := by
    ext W
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [centerBand_expansion D hD θ n, hfilter]
  change (∑ W ∈ D.powerset, F W) - _ = ∑ W ∈ D.powerset.erase ∅, F W
  rw [← sum_erase_add D.powerset F (empty_mem_powerset D), hF]
  ring

lemma primeIndicator_union (U V : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p)
    (hV : ∀ p ∈ V, Nat.Prime p) (hd : Disjoint U V) (n : ℕ) :
    natDivisibilityIndicator (∏ p ∈ U, p) n *
      natDivisibilityIndicator (∏ p ∈ V, p) n =
        natDivisibilityIndicator (∏ p ∈ U ∪ V, p) n := by
  rw [← natDivisibilityIndicator_product U hU n,
    ← natDivisibilityIndicator_product V hV n, ← prod_union hd]
  apply natDivisibilityIndicator_product
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact hU p hp
  · exact hV p hp

theorem partialCenterBand_expansion (D T : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p) (θ : ℂ) (n : ℕ) :
    natDivisibilityIndicator (∏ p ∈ D \ T, p) n *
        (∏ p ∈ D ∩ T, (natDivisibilityIndicator p n - θ / (p : ℂ))) =
      ∑ W ∈ (D ∩ T).powerset,
        ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
          natDivisibilityIndicator (∏ p ∈ D \ W, p) n := by
  rw [centerBand_expansion (D ∩ T) (fun p hp => hD p (mem_inter.mp hp).1) θ n, mul_sum]
  apply sum_congr rfl
  intro W hW
  have hWT : W ⊆ T := (mem_powerset.mp hW).trans inter_subset_right
  have hd : Disjoint (D \ T) ((D ∩ T) \ W) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hp).2 (mem_inter.mp (mem_sdiff.mp hq).1).2
  have heq : (D \ T) ∪ ((D ∩ T) \ W) = D \ W := by
    ext p
    simp only [mem_union, mem_sdiff, mem_inter]
    constructor
    · rintro (⟨hpD, hpT⟩ | ⟨⟨hpD, hpT⟩, hpW⟩)
      · exact ⟨hpD, fun hpW => hpT (hWT hpW)⟩
      · exact ⟨hpD, hpW⟩
    · rintro ⟨hpD, hpW⟩
      by_cases hpT : p ∈ T
      · exact Or.inr ⟨⟨hpD, hpT⟩, hpW⟩
      · exact Or.inl ⟨hpD, hpT⟩
  calc
    _ = ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
        (natDivisibilityIndicator (∏ p ∈ D \ T, p) n *
          natDivisibilityIndicator (∏ p ∈ (D ∩ T) \ W, p) n) := by ring
    _ = _ := by
      rw [primeIndicator_union (D \ T) ((D ∩ T) \ W)
        (fun p hp => hD p (mem_sdiff.mp hp).1)
        (fun p hp => hD p (mem_inter.mp (mem_sdiff.mp hp).1).1) hd n, heq]

theorem partialCenterBand_nonraw_expansion (D T : Finset ℕ)
    (hD : ∀ p ∈ D, Nat.Prime p) (θ : ℂ) (n : ℕ) :
    natDivisibilityIndicator (∏ p ∈ D \ T, p) n *
        (∏ p ∈ D ∩ T, (natDivisibilityIndicator p n - θ / (p : ℂ))) -
        natDivisibilityIndicator (∏ p ∈ D, p) n =
      ∑ W ∈ (D ∩ T).powerset.filter Finset.Nonempty,
        ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
          natDivisibilityIndicator (∏ p ∈ D \ W, p) n := by
  let F : Finset ℕ → ℂ := fun W =>
    ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
      natDivisibilityIndicator (∏ p ∈ D \ W, p) n
  have hF : F ∅ = natDivisibilityIndicator (∏ p ∈ D, p) n := by simp [F]
  have hfilter : (D ∩ T).powerset.filter Finset.Nonempty = (D ∩ T).powerset.erase ∅ := by
    ext W
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [partialCenterBand_expansion D T hD θ n, hfilter]
  change (∑ W ∈ (D ∩ T).powerset, F W) - _ = ∑ W ∈ (D ∩ T).powerset.erase ∅, F W
  rw [← sum_erase_add (D ∩ T).powerset F (empty_mem_powerset (D ∩ T)), hF]
  ring

lemma powerset_inter_filter (D T : Finset ℕ) :
    (D ∩ T).powerset = T.powerset.filter (fun W => W ⊆ D) := by
  ext W
  simp only [mem_powerset, mem_filter]
  constructor
  · intro h
    exact ⟨fun p hp => (mem_inter.mp (h hp)).2,
      fun p hp => (mem_inter.mp (h hp)).1⟩
  · rintro ⟨hT, hD⟩ p hp
    exact mem_inter.mpr ⟨hD hp, hT hp⟩

lemma sum_powerset_retained (S W : Finset ℕ) (hW : W ⊆ S)
    (F : Finset ℕ → ℂ) :
    (∑ D ∈ S.powerset.filter (fun D => W ⊆ D), F (D \ W)) =
      ∑ U ∈ (S \ W).powerset, F U := by
  apply sum_bij (fun D _ => D \ W)
  · intro D hD
    apply mem_powerset.mpr
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_powerset.mp (mem_filter.mp hD).1) (mem_sdiff.mp hp).1,
      (mem_sdiff.mp hp).2⟩
  · intro D hD E hE heq
    calc
      D = (D \ W) ∪ W := (sdiff_union_of_subset (mem_filter.mp hD).2).symm
      _ = (E \ W) ∪ W := congrArg (fun V : Finset ℕ => V ∪ W) heq
      _ = E := sdiff_union_of_subset (mem_filter.mp hE).2
  · intro U hU
    have hUS : U ⊆ S := (mem_powerset.mp hU).trans sdiff_subset
    have hUW : ∀ p ∈ U, p ∉ W := fun p hp => (mem_sdiff.mp (mem_powerset.mp hU hp)).2
    refine ⟨U ∪ W, mem_filter.mpr ⟨mem_powerset.mpr (union_subset hUS hW), subset_union_right⟩, ?_⟩
    ext p
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hp | hp, hn⟩
      · exact hp
      · exact False.elim (hn hp)
    · intro hp
      exact ⟨Or.inl hp, hUW p hp⟩
  · intro D _
    rfl

theorem centerBand_reindex (S T : Finset ℕ) (hT : T ⊆ S)
    (F : Finset ℕ → Finset ℕ → ℂ) :
    (∑ D ∈ S.powerset, ∑ W ∈ (D ∩ T).powerset, F (D \ W) W) =
      ∑ W ∈ T.powerset, ∑ U ∈ (S \ W).powerset, F U W := by
  calc
    _ = ∑ D ∈ S.powerset, ∑ W ∈ T.powerset,
        if W ⊆ D then F (D \ W) W else 0 := by
      apply sum_congr rfl
      intro D _
      rw [powerset_inter_filter, sum_filter]
    _ = ∑ W ∈ T.powerset, ∑ D ∈ S.powerset,
        if W ⊆ D then F (D \ W) W else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro W hW
      rw [← sum_filter]
      exact sum_powerset_retained S W ((mem_powerset.mp hW).trans hT) (fun U => F U W)

lemma powerset_sdiff_filter (S W : Finset ℕ) :
    (S \ W).powerset = S.powerset.filter (fun U => Disjoint U W) := by
  ext U
  simp only [mem_powerset, mem_filter]
  constructor
  · intro h
    exact ⟨fun p hp => (mem_sdiff.mp (h hp)).1,
      disjoint_left.mpr (fun p hp hpW => (mem_sdiff.mp (h hp)).2 hpW)⟩
  · rintro ⟨hU, hd⟩ p hp
    exact mem_sdiff.mpr ⟨hU hp, fun hpW => disjoint_left.mp hd hp hpW⟩

theorem centerBand_reindex_retained (S T : Finset ℕ) (hT : T ⊆ S)
    (F : Finset ℕ → Finset ℕ → ℂ) :
    (∑ D ∈ S.powerset, ∑ W ∈ (D ∩ T).powerset, F (D \ W) W) =
      ∑ U ∈ S.powerset, ∑ W ∈ (T \ U).powerset, F U W := by
  rw [centerBand_reindex S T hT F]
  simp_rw [powerset_sdiff_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro W _
  by_cases hd : Disjoint U W
  · simp only [hd, hd.symm, ite_true]
  · have hd' : ¬Disjoint W U := fun hw => hd hw.symm
    simp only [hd, hd', ite_false]

end TwoPointCorrelations
end MBoundsCenterBandReindex

section MBoundsDivisibilityPrefix
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrefix_eq_Icc (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm

theorem divisibility_positivePrefix (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => natDivisibilityIndicator u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [positivePrefix_eq_Icc, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [natDivisibilityIndicator, hn, ite_true, ite_false,
        one_mul, zero_mul]
    _ = ∑ z ∈ Icc 1 (X / u), F (u * z) := by
      symm
      apply sum_bij (fun z _ => u * z)
      · intro z hz
        obtain ⟨hz₁, hzX⟩ := mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁, ?_⟩, dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hnI
        refine ⟨n / u, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _ := (positivePrefix_eq_Icc (fun z => F (u * z)) (X / u)).symm

end TwoPointCorrelations
end MBoundsDivisibilityPrefix

section MBoundsPaddingLiteralBins
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def selectedCoordinates (Q : Finset ℕ) (b : Q → Bool) : Finset Q :=
  univ.filter (fun p => b p = true)

noncomputable def selectionFinsetEquiv (Q : Finset ℕ) : (Q → Bool) ≃ Finset Q where
  toFun := selectedCoordinates Q
  invFun S p := decide (p ∈ S)
  left_inv b := by
    funext p
    cases hp : b p <;> simp [selectedCoordinates, hp]
  right_inv S := by ext p; simp [selectedCoordinates]

lemma selection_supported_iff (Q : Finset ℕ) (a b : Q → Bool) :
    PaddingSelectionSupported Q a b ↔ selectedCoordinates Q b ⊆ selectedCoordinates Q a := by
  simp only [PaddingSelectionSupported, subset_iff, selectedCoordinates,
    mem_filter, mem_univ, true_and]

lemma paddingTiltWeight_eq_five_pow (Q : Finset ℕ) (a : Q → Bool) :
    paddingTiltWeight Q a = (5 : ℝ) ^ (selectedCoordinates Q a).card := by
  rw [← prod_const]
  simp only [selectedCoordinates, prod_filter, paddingTiltWeight]

lemma paddingDivisorCoefficient_eq_four_pow (Q : Finset ℕ) (b : Q → Bool) :
    paddingDivisorCoefficient Q b = (4 : ℝ) ^ (selectedCoordinates Q b).card := by
  rw [← prod_const]
  simp only [selectedCoordinates, prod_filter, paddingDivisorCoefficient]

noncomputable def paddingSelectedDivisor (Q : Finset ℕ) (b : Q → Bool) : ℕ :=
  ∏ p ∈ selectedCoordinates Q b, p.val

lemma paddingSelectedDivisor_log (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : Real.log (paddingSelectedDivisor Q b) = paddingLog Q b := by
  rw [paddingSelectedDivisor, Nat.cast_prod, Real.log_prod]
  · simp only [selectedCoordinates, sum_filter, paddingLog]
  · intro p _
    exact_mod_cast (hQ p p.property).ne_zero

lemma paddingBinMass_normalized_sum (Q : Finset ℕ) (a : Q → Bool)
    (η c : ℝ) (j : ℤ) :
    paddingBinMass Q a η c j = (paddingTiltWeight Q a)⁻¹ *
      ∑ b : Q → Bool,
        if PaddingSelectionSupported Q a b ∧ paddingBin η c (paddingLog Q b) = j
        then paddingDivisorCoefficient Q b else 0 := by
  simp only [paddingBinMass, FiniteLaw.probability, FiniteLaw.average,
    paddingDivisorLaw_weight_eq, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hs : PaddingSelectionSupported Q a b <;>
    by_cases hb : paddingBin η c (paddingLog Q b) = j <;>
      simp [hs, hb, div_eq_mul_inv, mul_comm]

lemma paddingBinMass_subset_formula (Q : Finset ℕ) (a : Q → Bool)
    (η c : ℝ) (j : ℤ) :
    paddingBinMass Q a η c j = (5 : ℝ) ^ (-(selectedCoordinates Q a).card : ℤ) *
      ∑ S : Finset Q,
        if S ⊆ selectedCoordinates Q a ∧
          paddingBin η c (∑ p ∈ S, Real.log p.val) = j
        then (4 : ℝ) ^ S.card else 0 := by
  rw [paddingBinMass_normalized_sum, paddingTiltWeight_eq_five_pow]
  rw [zpow_neg, zpow_natCast]
  congr 1
  calc
    _ = ∑ S : Finset Q,
        if PaddingSelectionSupported Q a ((selectionFinsetEquiv Q).symm S) ∧
            paddingBin η c (paddingLog Q ((selectionFinsetEquiv Q).symm S)) = j
        then paddingDivisorCoefficient Q ((selectionFinsetEquiv Q).symm S) else 0 :=
      ((selectionFinsetEquiv Q).symm.sum_comp _).symm
    _ = _ := by
      apply sum_congr rfl
      intro S _
      rw [selection_supported_iff, paddingDivisorCoefficient_eq_four_pow]
      have hs : selectedCoordinates Q ((selectionFinsetEquiv Q).symm S) = S :=
        (selectionFinsetEquiv Q).apply_symm_apply S
      rw [hs]
      have hl : paddingLog Q ((selectionFinsetEquiv Q).symm S) =
          ∑ p ∈ S, Real.log p.val := by
        change (∑ p : Q, if decide (p ∈ S) then Real.log p.val else 0) = _
        simp only [decide_eq_true_eq]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [hl]
      split_ifs <;> rfl

end TwoPointCorrelations
end MBoundsPaddingLiteralBins

section MBoundsPaddingDivisorEncoding
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingAvailablePrimes (Q : Finset ℕ) (a : Q → Bool) : Finset ℕ :=
  (selectedCoordinates Q a).image Subtype.val

lemma paddingAvailablePrimes_subset (Q : Finset ℕ) (a : Q → Bool) :
    paddingAvailablePrimes Q a ⊆ Q := by
  intro p hp
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  exact u.property

lemma mem_paddingAvailablePrimes (Q : Finset ℕ) (a : Q → Bool) (p : Q) :
    p.val ∈ paddingAvailablePrimes Q a ↔ a p = true := by
  constructor
  · intro hp
    obtain ⟨u, hu, he⟩ := mem_image.mp hp
    have hup : u = p := Subtype.ext he
    subst u
    exact (mem_filter.mp hu).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩

lemma paddingSelectedDivisor_eq_prod (Q : Finset ℕ) (b : Q → Bool) :
    paddingSelectedDivisor Q b = ∏ p ∈ paddingAvailablePrimes Q b, p := by
  rw [paddingAvailablePrimes, prod_image]
  · rfl
  · intro p _ q _ hpq
    exact Subtype.ext hpq

lemma paddingSelectedDivisor_primeFactors (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : (paddingSelectedDivisor Q b).primeFactors = paddingAvailablePrimes Q b := by
  rw [paddingSelectedDivisor_eq_prod, Nat.primeFactors_prod]
  exact fun p hp => hQ p (paddingAvailablePrimes_subset Q b hp)

lemma paddingAvailablePrimes_card (Q : Finset ℕ) (a : Q → Bool) :
    (paddingAvailablePrimes Q a).card = (selectedCoordinates Q a).card := by
  exact card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)

lemma padding_supported_iff_primeFactors_subset (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (a b : Q → Bool) :
    PaddingSelectionSupported Q a b ↔
      (paddingSelectedDivisor Q b).primeFactors ⊆ paddingAvailablePrimes Q a := by
  rw [paddingSelectedDivisor_primeFactors Q hQ b]
  constructor
  · intro h p hp
    have hpQ := paddingAvailablePrimes_subset Q b hp
    exact (mem_paddingAvailablePrimes Q a ⟨p, hpQ⟩).mpr
      (h ⟨p, hpQ⟩ ((mem_paddingAvailablePrimes Q b ⟨p, hpQ⟩).mp hp))
  · intro h p hp
    exact (mem_paddingAvailablePrimes Q a p).mp
      (h ((mem_paddingAvailablePrimes Q b p).mpr hp))

lemma paddingSelectedDivisor_injective (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Function.Injective (paddingSelectedDivisor Q) := by
  intro b c hbc
  have hsets : paddingAvailablePrimes Q b = paddingAvailablePrimes Q c := by
    simpa only [paddingSelectedDivisor_primeFactors Q hQ] using congrArg Nat.primeFactors hbc
  funext p
  have he : (b p = true) ↔ (c p = true) := by
    rw [← mem_paddingAvailablePrimes Q b p, ← mem_paddingAvailablePrimes Q c p, hsets]
  cases hb : b p <;> cases hc : c p <;> simp_all

lemma paddingSelectedDivisor_mem (Q : Finset ℕ) (b : Q → Bool) :
    paddingSelectedDivisor Q b ∈ retainedPrimeDivisors Q := by
  rw [retainedPrimeDivisors, paddingSelectedDivisor_eq_prod]
  exact mem_image.mpr ⟨paddingAvailablePrimes Q b,
    mem_powerset.mpr (paddingAvailablePrimes_subset Q b), rfl⟩

lemma exists_paddingSelection (Q : Finset ℕ) (q : ℕ) (hq : q ∈ retainedPrimeDivisors Q) :
    ∃ b : Q → Bool, paddingSelectedDivisor Q b = q := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
  have hSQ := mem_powerset.mp hS
  let b : Q → Bool := fun p => decide (p.val ∈ S)
  have hb : paddingAvailablePrimes Q b = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      simpa only [selectedCoordinates, mem_filter, mem_univ, true_and, b,
        decide_eq_true_eq] using hu
    · intro hp
      exact (mem_paddingAvailablePrimes Q b ⟨p, hSQ hp⟩).mpr (by simp [b, hp])
  exact ⟨b, by rw [paddingSelectedDivisor_eq_prod, hb]⟩

noncomputable def paddingDivisorEquiv (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (Q → Bool) ≃ retainedPrimeDivisors Q :=
  Equiv.ofBijective (fun b => ⟨paddingSelectedDivisor Q b, paddingSelectedDivisor_mem Q b⟩)
    ⟨fun _ _ h => paddingSelectedDivisor_injective Q hQ (congrArg Subtype.val h), by
      intro q
      obtain ⟨b, hb⟩ := exists_paddingSelection Q q q.property
      exact ⟨b, Subtype.ext hb⟩⟩

noncomputable def literalPaddingBinMass (Q : Finset ℕ) (a : Q → Bool)
    (η c : ℝ) (j : ℤ) : ℝ :=
  (5 : ℝ) ^ (-(paddingAvailablePrimes Q a).card : ℤ) *
    ∑ q ∈ retainedPrimeDivisors Q,
      if q.primeFactors ⊆ paddingAvailablePrimes Q a ∧
          paddingBin η c (Real.log q) = j
      then (4 : ℝ) ^ q.primeFactors.card else 0

lemma paddingBinMass_eq_literal (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (a : Q → Bool) (η c : ℝ) (j : ℤ) :
    paddingBinMass Q a η c j = literalPaddingBinMass Q a η c j := by
  rw [paddingBinMass_normalized_sum, paddingTiltWeight_eq_five_pow]
  unfold literalPaddingBinMass
  rw [paddingAvailablePrimes_card, zpow_neg, zpow_natCast]
  congr 1
  let F (q : retainedPrimeDivisors Q) : ℝ :=
    if q.val.primeFactors ⊆ paddingAvailablePrimes Q a ∧
        paddingBin η c (Real.log q.val) = j
    then (4 : ℝ) ^ q.val.primeFactors.card else 0
  calc
    _ = ∑ b : Q → Bool, F (paddingDivisorEquiv Q hQ b) := by
      apply sum_congr rfl
      intro b _
      change _ = if (paddingSelectedDivisor Q b).primeFactors ⊆ paddingAvailablePrimes Q a ∧
        paddingBin η c (Real.log (paddingSelectedDivisor Q b)) = j
        then (4 : ℝ) ^ (paddingSelectedDivisor Q b).primeFactors.card else 0
      have hs := padding_supported_iff_primeFactors_subset Q hQ a b
      rw [paddingSelectedDivisor_primeFactors Q hQ b] at hs
      simp only [← hs,
        paddingSelectedDivisor_log Q hQ b, paddingSelectedDivisor_primeFactors Q hQ b,
        paddingAvailablePrimes_card, paddingDivisorCoefficient_eq_four_pow]
    _ = ∑ q : retainedPrimeDivisors Q, F q := (paddingDivisorEquiv Q hQ).sum_comp F
    _ = _ := by
      unfold F
      exact sum_coe_sort (retainedPrimeDivisors Q) (fun q : ℕ =>
        if q.primeFactors ⊆ paddingAvailablePrimes Q a ∧ paddingBin η c (Real.log q) = j
        then (4 : ℝ) ^ q.primeFactors.card else 0)

lemma paddingTiltNormalizer_eq_divisor_sum (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) :
    paddingTiltNormalizer Q =
      ∑ q ∈ retainedPrimeDivisors Q, (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  unfold paddingTiltNormalizer
  rw [prod_coe_sort Q (fun p : ℕ => 1 + 4 / (p : ℝ))]
  simpa only [prod_const] using
    (retainedPrimeDivisors_weighted_mass Q hQ (fun _ => (4 : ℝ))).symm

lemma padding_divisor_weight_total (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (a : Q → Bool) :
    (∑ q ∈ retainedPrimeDivisors Q,
      if q.primeFactors ⊆ paddingAvailablePrimes Q a then (4 : ℝ) ^ q.primeFactors.card else 0) =
        paddingTiltWeight Q a := by
  let F (q : retainedPrimeDivisors Q) : ℝ :=
    if q.val.primeFactors ⊆ paddingAvailablePrimes Q a then (4 : ℝ) ^ q.val.primeFactors.card else 0
  have he (b : Q → Bool) : F (paddingDivisorEquiv Q hQ b) =
      (paddingDivisorLaw Q a).weight b * paddingTiltWeight Q a := by
    rw [padding_divisor_weight]
    change (if (paddingSelectedDivisor Q b).primeFactors ⊆ paddingAvailablePrimes Q a
      then (4 : ℝ) ^ (paddingSelectedDivisor Q b).primeFactors.card else 0) = _
    have hs := padding_supported_iff_primeFactors_subset Q hQ a b
    rw [paddingSelectedDivisor_primeFactors Q hQ b] at hs
    simp only [← hs,
      paddingSelectedDivisor_primeFactors Q hQ b, paddingAvailablePrimes_card,
      paddingDivisorCoefficient_eq_four_pow]
  calc
    _ = ∑ q : retainedPrimeDivisors Q, F q := (sum_coe_sort _ (fun q : ℕ =>
      if q.primeFactors ⊆ paddingAvailablePrimes Q a then (4 : ℝ) ^ q.primeFactors.card else 0)).symm
    _ = ∑ b : Q → Bool, F (paddingDivisorEquiv Q hQ b) :=
      ((paddingDivisorEquiv Q hQ).sum_comp F).symm
    _ = ∑ b : Q → Bool, (paddingDivisorLaw Q a).weight b * paddingTiltWeight Q a :=
      sum_congr rfl (fun b _ => he b)
    _ = paddingTiltWeight Q a := by
      rw [← sum_mul, (paddingDivisorLaw Q a).total, one_mul]

end TwoPointCorrelations
end MBoundsPaddingDivisorEncoding

section MBoundsPaddingIntegerBins
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma paddingSelectedDivisor_dvd_iff (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) (n : ℤ) :
    (paddingSelectedDivisor Q b : ℤ) ∣ n ↔
      ∀ p : Q, b p = true → (p.val : ℤ) ∣ n := by
  rw [paddingSelectedDivisor, Nat.cast_prod]
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q : Q => (q.val : ℤ))
      (mem_filter.mpr ⟨mem_univ p, hp⟩)).trans h
  · intro h
    apply prod_dvd_of_coprime
    · intro p _ q _ hpq
      apply Nat.Coprime.cast
      apply (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      exact fun he => hpq (Subtype.ext he)
    · intro p hp
      exact h p (mem_filter.mp hp).2

lemma padding_literal_support_iff_dvd (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (q : ℕ) (hq : q ∈ retainedPrimeDivisors Q) :
    q.primeFactors ⊆ paddingAvailablePrimes Q (fun p => decide ((p.val : ℤ) ∣ n)) ↔
      (q : ℤ) ∣ n := by
  obtain ⟨b, rfl⟩ := exists_paddingSelection Q q hq
  rw [← padding_supported_iff_primeFactors_subset Q hQ,
    paddingSelectedDivisor_dvd_iff Q hQ b n]
  simp only [PaddingSelectionSupported, decide_eq_true_eq]

lemma paddingBin_eq_iff (η c x : ℝ) (j : ℤ) (hη : 0 < η) :
    paddingBin η c x = j ↔ (j : ℝ) * η ≤ x + c ∧ x + c < ((j : ℝ) + 1) * η := by
  rw [paddingBin, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]

lemma paddingAvailablePrimes_integer (Q : Finset ℕ) (n : ℤ) :
    paddingAvailablePrimes Q (fun p => decide ((p.val : ℤ) ∣ n)) =
      Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    have hpQ := paddingAvailablePrimes_subset Q _ hp
    exact mem_filter.mpr ⟨hpQ, by
      simpa using (mem_paddingAvailablePrimes Q _ ⟨p, hpQ⟩).mp hp⟩
  · intro hp
    exact (mem_paddingAvailablePrimes Q _ ⟨p, (mem_filter.mp hp).1⟩).mpr
      (by simpa using (mem_filter.mp hp).2)

noncomputable def integerPaddingBinMass (Q : Finset ℕ) (n : ℤ) (η c : ℝ) (j : ℤ) : ℝ :=
  (5 : ℝ) ^ (-((Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n)).card : ℤ)) *
    ∑ q ∈ retainedPrimeDivisors Q,
      if (q : ℤ) ∣ n ∧ (j : ℝ) * η ≤ Real.log q + c ∧
          Real.log q + c < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card else 0

lemma literalPaddingBinMass_integer (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (η c : ℝ) (j : ℤ) (hη : 0 < η) :
    literalPaddingBinMass Q (fun p => decide ((p.val : ℤ) ∣ n)) η c j =
      integerPaddingBinMass Q n η c j := by
  unfold literalPaddingBinMass integerPaddingBinMass
  rw [paddingAvailablePrimes_integer]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [← paddingAvailablePrimes_integer Q n]
  simp only [padding_literal_support_iff_dvd Q hQ n q hq,
    paddingBin_eq_iff η c (Real.log q) j hη]

lemma padding_integer_weight_total (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n : ℤ) :
    (∑ q ∈ retainedPrimeDivisors Q, if (q : ℤ) ∣ n then (4 : ℝ) ^ q.primeFactors.card else 0) =
      (5 : ℝ) ^ (Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n)).card := by
  have hh := padding_divisor_weight_total Q hQ (fun p => decide ((p.val : ℤ) ∣ n))
  rw [paddingTiltWeight_eq_five_pow, ← paddingAvailablePrimes_card,
    paddingAvailablePrimes_integer] at hh
  convert hh using 1
  apply sum_congr rfl
  intro q hq
  have hd := padding_literal_support_iff_dvd Q hQ n q hq
  rw [paddingAvailablePrimes_integer] at hd
  simp only [hd]

end TwoPointCorrelations
end MBoundsPaddingIntegerBins

end DyadicChowlaOai007
