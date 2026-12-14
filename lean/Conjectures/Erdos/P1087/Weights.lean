import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.Angle.Bisector
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Erdos.P1087.Wedges

-- Adapted for 4.36.0 from Ghuffy1/erdos-1087, f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc.
-- Howe, Huffman, Kohlmeyer and Kruer, with earlier results and code from
-- OpenAI, ChironTheCentaur and The Formal Conjectures Authors.
-- Apache License, Version 2.0. See credits in P1087 and the linked source notices.

-- Erdos1087.Blocks
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
theorem blocks {α : Type*} [DecidableEq α] (m : ℕ) (hm : 0 < m) (P : Finset α) :
    ∃ F : Finset (Finset α), (#F * m ≤ #P + m) ∧
      (∀ B ∈ F, B ⊆ P ∧ #B ≤ m) ∧ (∀ x ∈ P, ∃ B ∈ F, x ∈ B) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : #P ≤ m
    · exact ⟨{P}, by simp, by simp [h], fun x hx => ⟨P, mem_singleton_self _, hx⟩⟩
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (le_of_not_ge h)
    have hss : P \ A ⊂ P := by
      refine ssubset_iff_of_subset (sdiff_subset) |>.mpr ?_
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
      exact ⟨x,hA hx,fun h' => (mem_sdiff.mp h').2 hx⟩
    obtain ⟨F,hf,hb,hc⟩ := ih (P \ A) hss
    refine ⟨insert A F, ?_, ?_, ?_⟩
    · rw [card_sdiff_of_subset hA, ha] at hf
      refine (Nat.mul_le_mul_right m (card_insert_le A F)).trans ?_
      rw [Nat.add_mul, one_mul]
      omega
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact ⟨hA, ha.le⟩
      exact ⟨(hb B hB).1.trans sdiff_subset, (hb B hB).2⟩
    · intro x hx
      by_cases hxA : x ∈ A
      · exact ⟨A,mem_insert_self _ _,hxA⟩
      obtain ⟨B,hB,hxB⟩ := hc x (mem_sdiff.mpr ⟨hx,hxA⟩)
      exact ⟨B,mem_insert_of_mem hB,hxB⟩
noncomputable def hitOne (P S : Finset (EuclideanSpace ℝ (Fin 2))) :=
  (isoTriples P).filter fun q => q.1.1 ∈ S ∨ q.1.2 ∈ S ∨ q.2 ∈ S
noncomputable def hitTwo (P S : Finset (EuclideanSpace ℝ (Fin 2))) :=
  (isoTriples P).filter fun q => (q.1.1 ∈ S ∧ q.1.2 ∈ S) ∨
    (q.1.1 ∈ S ∧ q.2 ∈ S) ∨ (q.1.2 ∈ S ∧ q.2 ∈ S)
lemma hitTwo_cover {P S : Finset (EuclideanSpace ℝ (Fin 2))} {F : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (hc : ∀ x ∈ P, ∃ B ∈ F, x ∈ B) :
    hitTwo P S ⊆ F.biUnion (fun B => isoTriples (S ∪ B)) := by
  rintro ⟨⟨a,b⟩,x⟩ h
  simp only [hitTwo, mem_filter, isoTriples, mem_product] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hx⟩,hh⟩,hs⟩ := h
  rcases hs with ⟨has,hbs⟩ | ⟨has,hxs⟩ | ⟨hbs,hxs⟩
  · obtain ⟨B,hB,hxB⟩ := hc x hx
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨by simp [has,hbs,hxB],hh⟩⟩
  · obtain ⟨B,hB,hbB⟩ := hc b hb
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨by simp [has,hbB,hxs],hh⟩⟩
  · obtain ⟨B,hB,haB⟩ := hc a ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨by simp [haB,hbs,hxs],hh⟩⟩
lemma hitOne_cover {P S : Finset (EuclideanSpace ℝ (Fin 2))} {F : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (hc : ∀ x ∈ P, ∃ B ∈ F, x ∈ B) :
    hitOne P S ⊆ F.biUnion (fun B => hitTwo P (S ∪ B)) := by
  rintro ⟨⟨a,b⟩,x⟩ h
  obtain ⟨ht,hs⟩ := mem_filter.mp h
  have hm := (mem_filter.mp ht).1
  simp only [mem_product] at hm
  obtain ⟨⟨ha,hb⟩,_⟩ := hm
  rcases hs with has | hbs | hxs
  · obtain ⟨B,hB,hbB⟩ := hc b hb
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ht,Or.inl ⟨mem_union_left _ has, mem_union_right _ hbB⟩⟩⟩
  · obtain ⟨B,hB,haB⟩ := hc a ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ht,Or.inl ⟨mem_union_right _ haB,mem_union_left _ hbs⟩⟩⟩
  · obtain ⟨B,hB,haB⟩ := hc a ha
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨ht,Or.inr (Or.inl
      ⟨mem_union_right _ haB,mem_union_left _ hxs⟩)⟩⟩
end Erdos1087
end

-- Erdos1087.Touch
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
lemma cover_step {α : Type*} [DecidableEq α] {P S : Finset (EuclideanSpace ℝ (Fin 2))}
    {A : Finset α} {f : Finset (EuclideanSpace ℝ (Fin 2)) → Finset α} {C t : ℝ}
    (hS : S ⊆ P) (hm : 0 < #S)
    (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 2)
    (h : ∀ U ⊆ P, 0 < #U → (#(f U) : ℝ) ≤ C * ((#U : ℝ) / #P) ^ (1 + t))
    (hc : ∀ F : Finset (Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, ∃ B ∈ F, x ∈ B) →
      A ⊆ F.biUnion (fun B => f (S ∪ B))) :
    (#A : ℝ) ≤ (16 * C) * ((#S : ℝ) / #P) ^ t := by
  obtain ⟨F,hsize,hblock,hcover⟩ := blocks _ hm P
  have hpn : 0 < #P := hm.trans_le (card_le_card hS)
  have hp : (0:ℝ) < #P := by exact_mod_cast hpn
  have hx : (0:ℝ) < (#S : ℝ) / #P := div_pos (by exact_mod_cast hm) hp
  have hf : (#F : ℝ) * ((#S : ℝ) / #P) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    exact_mod_cast (show #F * #S ≤ 2 * #P by have := card_le_card hS; omega)
  have h2 : (2:ℝ) ^ (1 + t) ≤ 8 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 1 + t ≤ (3 : ℝ))
    norm_num at hh
    exact hh
  have hmul : (2 * ((#S : ℝ) / #P)) ^ (1 + t) ≤
      8 * (((#S : ℝ) / #P) * ((#S : ℝ) / #P) ^ t) := by
    rw [Real.mul_rpow (by norm_num) hx.le, Real.rpow_add hx, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hB : ∀ B ∈ F, (#(f (S ∪ B)) : ℝ) ≤
      C * (8 * (((#S : ℝ) / #P) * ((#S : ℝ) / #P) ^ t)) := by
    intro B hb
    have hs := (hblock B hb)
    have hsm : 0 < #(S ∪ B) := hm.trans_le (card_le_card subset_union_left)
    refine (h _ (union_subset hS hs.1) hsm).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ hmul) hC)
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    exact_mod_cast (show #(S ∪ B) ≤ 2 * #S by have := card_union_le S B; omega)
  have ha := (card_le_card (hc F hcover)).trans card_biUnion_le
  have har := Nat.cast_le (α := ℝ) |>.mpr ha
  rw [Nat.cast_sum] at har
  refine (har.trans (sum_le_sum hB)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ = ((#F : ℝ) * ((#S : ℝ) / #P)) * (8 * C * ((#S : ℝ) / #P) ^ t) := by ring
    _ ≤ 2 * (8 * C * ((#S : ℝ) / #P) ^ t) := by gcongr
    _ = _ := by ring
theorem Record.touch_two {P S : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hr : Record δ P)
    (hd : 0 < δ) (hd1 : δ < 1) (hs : S ⊆ P) (hm : 0 < #S) :
    (#(hitTwo P S) : ℝ) ≤ (16 * #(isoTriples P) : ℝ) * ((#S : ℝ) / #P) ^ (1 + δ) := by
  refine cover_step (f := isoTriples) hs hm (by positivity) (by positivity)
    (by linarith) ?_ (fun _ h => hitTwo_cover h)
  intro U hu _
  rw [show (1:ℝ) + (1 + δ) = 2 + δ by ring]
  exact hr.extremal U (card_le_card hu)
theorem Record.touch_one {P S : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hr : Record δ P)
    (hd : 0 < δ) (hd1 : δ < 1) (hs : S ⊆ P) (hm : 0 < #S) :
    (#(hitOne P S) : ℝ) ≤ (256 * #(isoTriples P) : ℝ) * ((#S : ℝ) / #P) ^ δ := by
  rw [show (256:ℝ) * #(isoTriples P) = 16 * (16 * #(isoTriples P) : ℝ) by ring]
  exact cover_step (f := hitTwo P) hs hm (by positivity) hd (by linarith)
    (fun _ hu h => hr.touch_two hd hd1 hu h) (fun _ h => hitOne_cover h)
end Erdos1087
end

-- Erdos1087.Axes
noncomputable section
open Finset AffineSubspace
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
abbrev Axis := AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))
def axisOf (p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) : Axis := perpBisector p.1 p.2
def axes (P : Finset (EuclideanSpace ℝ (Fin 2))) := P.offDiag.image axisOf
def centers (P : Finset (EuclideanSpace ℝ (Fin 2))) (L : Axis) := P.filter fun x => x ∈ L
def bases (P : Finset (EuclideanSpace ℝ (Fin 2))) (L : Axis) := P.offDiag.filter fun p => axisOf p = L
def ends (P : Finset (EuclideanSpace ℝ (Fin 2))) (L : Axis) := (bases P L).image Prod.fst
lemma axis_rank {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : Axis} (hL : L ∈ axes P) :
    Module.finrank ℝ L.direction = 1 := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hL
  have hab : a ≠ b := (mem_offDiag.mp h).2.2
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [axisOf, direction_perpBisector]
  exact Submodule.finrank_orthogonal_span_singleton (n := 1) (sub_ne_zero.mpr hab.symm)
lemma axes_det {P : Finset (EuclideanSpace ℝ (Fin 2))} {L M : Axis} (hl : L ∈ axes P) (hm : M ∈ axes P)
    {p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ (centers P L).offDiag)
    (hq : p ∈ (centers P M).offDiag) : L = M := by
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
  obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hq
  have hv : p.1 -ᵥ p.2 ≠ (0 : (EuclideanSpace ℝ (Fin 2))) := sub_ne_zero.mpr hne
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨p.1,(mem_filter.mp ha).2,(mem_filter.mp hc).2⟩
  exact (eq_span_singleton_of_mem_of_finrank_eq_one (axis_rank hl)
    (vsub_mem_direction (mem_filter.mp ha).2 (mem_filter.mp hb).2) hv).trans
    (eq_span_singleton_of_mem_of_finrank_eq_one (axis_rank hm)
    (vsub_mem_direction (mem_filter.mp hc).2 (mem_filter.mp hd).2) hv).symm
lemma bases_inj {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : Axis} (hL : 2 ≤ #(centers P L)) :
    Set.InjOn Prod.fst (bases P L : Set ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hL
  have ht {a b : (EuclideanSpace ℝ (Fin 2))} (hp : (a,b) ∈ bases P L) (z : (EuclideanSpace ℝ (Fin 2))) (hz : z ∈ centers P L) :
      dist a z = dist b z := by
    have hl := (mem_filter.mp hz).2
    rw [← (mem_filter.mp hp).2] at hl
    exact mem_perpBisector_iff_dist_eq'.mp hl
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  change a = c at he
  subst c
  have hab : a ≠ b := (mem_offDiag.mp (mem_filter.mp hp).1).2.2
  have had : a ≠ d := (mem_offDiag.mp (mem_filter.mp hq).1).2.2
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hxy hab rfl (ht hp x hx).symm (ht hq x hx).symm rfl (ht hp y hy).symm
    (ht hq y hy).symm with h | h
  · exact False.elim (had h.symm)
  · rw [h]
theorem ends_card {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : Axis} (hL : 2 ≤ #(centers P L)) :
    #(ends P L) = #(bases P L) := card_image_of_injOn (bases_inj hL)
theorem axis_fiber (P : Finset (EuclideanSpace ℝ (Fin 2))) (L : Axis) :
    (isoTriples P).filter (fun q => axisOf q.1 = L) = bases P L ×ˢ centers P L := by
  ext q
  constructor
  · intro h
    obtain ⟨ht,hl⟩ := mem_filter.mp h
    obtain ⟨hp,hne,he⟩ := mem_filter.mp ht
    obtain ⟨hab,hx⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hne⟩,hl⟩,
      mem_filter.mpr ⟨hx, hl ▸ (show q.2 ∈ axisOf q.1 from mem_perpBisector_iff_dist_eq.mpr he)⟩⟩
  · intro h
    obtain ⟨hb,hc⟩ := mem_product.mp h
    obtain ⟨hp,hl⟩ := mem_filter.mp hb
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hc
    rw [← hl] at hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hx⟩,
      hne,mem_perpBisector_iff_dist_eq.mp hy⟩,hl⟩
theorem axis_decomposition (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    #(isoTriples P) = ∑ L ∈ axes P, #(bases P L) * #(centers P L) := by
  have hs : ∀ q ∈ isoTriples P, axisOf q.1 ∈ axes P := by
    intro q h
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
    have h4 := mem_product.mp (mem_product.mp h1).1
    exact mem_image_of_mem _ (mem_offDiag.mpr ⟨h4.1,h4.2,h2⟩)
  have h := sum_fiberwise_of_maps_to (g := fun q : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 2)) => axisOf q.1)
    hs (fun _ => (1 : ℕ))
  simpa only [sum_const, smul_eq_mul, mul_one, axis_fiber, card_product] using h.symm
theorem bases_budget (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ L ∈ axes P, #(bases P L) = #P * #P - #P := by
  have h := sum_fiberwise_of_maps_to (s := P.offDiag) (t := axes P) (g := axisOf)
    (fun _ h => mem_image_of_mem _ h) (fun _ => (1 : ℕ))
  simpa only [bases, sum_const, smul_eq_mul, mul_one, offDiag_card] using h
theorem centers_budget (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ L ∈ axes P, #((centers P L).offDiag) ≤ #P * #P - #P := by
  have hd : (axes P : Set Axis).PairwiseDisjoint (fun L => (centers P L).offDiag) := by
    intro L hl M hm hne
    exact disjoint_left.mpr fun _ hp hq => hne (axes_det hl hm hp hq)
  rw [← card_biUnion hd, ← offDiag_card]
  refine card_le_card (fun p hp => ?_)
  obtain ⟨L,_,hl⟩ := mem_biUnion.mp hp
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hl
  exact mem_offDiag.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1,hne⟩
end
end Erdos1087
end

-- Erdos1087.Pruning
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
def retain (Q : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset Axis) :=
  (isoTriples Q).filter fun q => axisOf q.1 ∈ A
def fee (P : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) (L : Axis) : ℕ :=
  t * (#(bases P L) + #((centers P L).offDiag))
lemma fee_sum (P : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
    ∑ L ∈ axes P, fee P t L ≤ 2 * t * #P ^ 2 := by
  simp only [fee, ← mul_sum, sum_add_distrib, bases_budget]
  have h := centers_budget P
  have hb := Nat.sub_le (#P * #P) #P
  calc
    _ ≤ t * (#P * #P + #P * #P) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hb (h.trans hb))
    _ = _ := by ring
lemma fee_of_small {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hq : Q ⊆ P) {L : Axis} {t : ℕ} (ht : 2 ≤ t)
    (h : #(centers Q L) < t ∨ #(bases Q L) < t) :
    #(bases Q L) * #(centers Q L) ≤ fee P t L := by
  have hb : bases Q L ⊆ bases P L := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hm
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq h₁,hq h₂,h₃⟩,he⟩
  have hc : centers Q L ⊆ centers P L := filter_subset_filter _ hq
  unfold fee
  by_cases hk : #(centers Q L) < t
  · rw [mul_comm]
    exact Nat.mul_le_mul hk.le ((card_le_card hb).trans (Nat.le_add_right _ _))
  have hk' : 2 ≤ #(centers P L) := ht.trans ((not_lt.mp hk).trans (card_le_card hc))
  have hh : #(centers P L) ≤ #((centers P L).offDiag) := by
    rw [offDiag_card]
    have hh' := Nat.mul_le_mul_right #(centers P L) hk'
    omega
  exact Nat.mul_le_mul (h.resolve_left hk).le
    ((card_le_card hc).trans (hh.trans (Nat.le_add_left _ _)))
lemma retain_all {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hq : Q ⊆ P) :
    retain Q (axes P) = isoTriples Q := by
  apply filter_true_of_mem
  intro q h
  obtain ⟨hm,hne,_⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hm).1
  exact mem_image_of_mem _ (mem_offDiag.mpr ⟨hq h₁,hq h₂,hne⟩)
lemma retain_sum (Q : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset Axis) :
    #(retain Q A) = ∑ L ∈ A, #(bases Q L) * #(centers Q L) := by
  rw [retain, ← sum_card_fiberwise_eq_card_filter (isoTriples Q) A
    (fun q => axisOf q.1)]
  exact sum_congr rfl fun L _ => by rw [axis_fiber, card_product]
theorem select_core {P V : Finset (EuclideanSpace ℝ (Fin 2))} (hv : V ⊆ P) {t : ℕ} (ht : 2 ≤ t)
    (d : ℝ) :
    ∃ Q ⊆ V, ∃ A ⊆ axes P,
      (∀ L ∈ A, t ≤ #(centers Q L) ∧ t ≤ #(bases Q L)) ∧
      (∀ R ⊆ Q, (#(retain R A) : ℝ) + d * ((#Q : ℝ) - #R) ≤ #(retain Q A)) ∧
      ((#(isoTriples V) : ℝ) ≤ #(retain Q A) + 2 * t * (#P : ℝ)^2 + d * ((#V : ℝ) - #Q)) := by
  let options := V.powerset ×ˢ (axes P).powerset
  let cost (A : Finset Axis) : ℝ := ∑ L ∈ A, (fee P t L : ℝ)
  let value (p : Finset (EuclideanSpace ℝ (Fin 2)) × Finset Axis) : ℝ :=
    #(retain p.1 p.2) - cost p.2 - d * #p.1
  have h0 : (V,axes P) ∈ options := by simp [options]
  obtain ⟨⟨Q,A⟩,hq,hm⟩ := exists_max_image options value ⟨_,h0⟩
  simp only [options, mem_product, mem_powerset] at hq
  let D := A.filter fun L => t ≤ #(centers Q L) ∧ t ≤ #(bases Q L)
  have hd : D ⊆ A := filter_subset _ _
  have hd' := hd.trans hq.2
  have hle : value (Q,A) ≤ value (Q,D) := by
    have hnet (B : Finset Axis) : value (Q,B) =
        (∑ L ∈ B, ((#(bases Q L) : ℝ) * #(centers Q L) - fee P t L)) - d * #Q := by
      simp only [value, cost, retain_sum, Nat.cast_sum, Nat.cast_mul, sum_sub_distrib]
    rw [hnet,hnet,← sum_sdiff hd]
    gcongr
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro L hl
    obtain ⟨hla,hld⟩ := mem_sdiff.mp hl
    have hbad : #(centers Q L) < t ∨ #(bases Q L) < t := by
      by_contra! h
      exact hld (mem_filter.mpr ⟨hla,h⟩)
    apply sub_nonpos.mpr
    exact_mod_cast fee_of_small (hq.1.trans hv) ht hbad
  refine ⟨Q,hq.1,D,hd',fun L hl => (mem_filter.mp hl).2,?_,?_⟩
  · intro R hr
    have hh := (hm (R,D) (mem_product.mpr ⟨mem_powerset.mpr (hr.trans hq.1),
      mem_powerset.mpr hd'⟩)).trans hle
    dsimp only [value] at hh
    linarith
  · have hh := (hm _ h0).trans hle
    dsimp only [value] at hh
    rw [retain_all hv] at hh
    have hf : cost (axes P) ≤ 2 * (t:ℝ) * (#P : ℝ)^2 := by
      unfold cost
      exact_mod_cast fee_sum P t
    have hn : 0 ≤ cost D := by unfold cost; positivity
    linarith
end
end Erdos1087
end

-- Erdos1087.Degrees
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
lemma Record.pos {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hr : Record δ P) : (0:ℝ) < #P :=
  by exact_mod_cast hr.positive
lemma Record.mass_pos {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hr : Record δ P) :
    (0:ℝ) < #(isoTriples P) := (Real.rpow_pos_of_pos hr.pos _).trans hr.above
lemma Record.mass_le {P S : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hr : Record δ P)
    (hd : 0 < δ) (hs : S ⊆ P) :
    (#(isoTriples S) : ℝ) ≤ #(isoTriples P) * ((#S : ℝ) / #P)^2 := by
  have h₁ : (#S:ℝ) / #P ≤ 1 := (div_le_one hr.pos).mpr (by exact_mod_cast card_le_card hs)
  refine (hr.extremal S (card_le_card hs)).trans (mul_le_mul_of_nonneg_left ?_ hr.mass_pos.le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (by positivity) h₁ (by norm_num; linarith)
    (by intros; linarith)
lemma degree_sum (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ x ∈ P, #(hitOne P {x}) ≤ 3 * #(isoTriples P) := by
  simp only [hitOne, card_filter]
  rw [sum_comm, mul_comm 3, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q _ => ?_
  rw [← card_filter]
  have h : #({q.1.1,q.1.2,q.2} : Finset (EuclideanSpace ℝ (Fin 2))) ≤ 3 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    rw [card_singleton]
  refine le_trans (card_le_card ?_) h
  intro x hx
  simpa only [mem_insert, mem_singleton, eq_comm (a := x)] using (mem_filter.mp hx).2
lemma loss_hit {P H : Finset (EuclideanSpace ℝ (Fin 2))} :
    #(isoTriples P) ≤ #(isoTriples (P \ H)) + #(hitOne P H) := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro q h
  by_cases hx : q.1.1 ∈ H ∨ q.1.2 ∈ H ∨ q.2 ∈ H
  · exact mem_union_right _ (mem_filter.mpr ⟨h,hx⟩)
  push Not at hx
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  obtain ⟨ha,hb⟩ := mem_product.mp h3
  exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_sdiff.mpr ⟨ha,hx.1⟩,mem_sdiff.mpr ⟨hb,hx.2.1⟩⟩,mem_sdiff.mpr ⟨h4,hx.2.2⟩⟩,h2⟩)
theorem remove_high {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ b : ℝ} (hr : Record δ P) (hd : 0 < δ) (h1 : δ < 1)
    (hb : 0 < b) :
    ∃ V ⊆ P, (∀ x ∈ V, (#(hitOne P {x}) : ℝ) * #P * b ≤ 3 * #(isoTriples P)) ∧
      (#(isoTriples P) : ℝ) ≤ #(isoTriples V) + (256 * #(isoTriples P) : ℝ) * b ^ δ := by
  let H := P.filter fun x =>
    3 * (#(isoTriples P):ℝ) < (#(hitOne P {x}) : ℝ) * #P * b
  have hh : H ⊆ P := filter_subset _ _
  refine ⟨P \ H, sdiff_subset, ?_, ?_⟩
  · intro x hx
    exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · have hsum : (#H : ℝ) * (3 * #(isoTriples P) : ℝ) ≤
        (3 * #(isoTriples P) : ℝ) * #P * b := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (s := H) (fun x hx => (mem_filter.mp hx).2.le)).trans ?_
      rw [← sum_mul, ← sum_mul, ← Nat.cast_sum]
      have hs := (sum_le_sum_of_subset hh (f := fun x => #(hitOne P {x}))).trans (degree_sum P)
      gcongr
      exact_mod_cast hs
    have hsmall : (#H : ℝ) / #P ≤ b := by
      apply (div_le_iff₀ hr.pos).mpr
      apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 3) hr.mass_pos)
      exact hsum.trans (le_of_eq (by ring))
    have hnat := Nat.cast_le (α := ℝ) |>.mpr (loss_hit (P := P) (H := H))
    rw [Nat.cast_add] at hnat
    refine hnat.trans (add_le_add_right ?_ _)
    rcases Nat.eq_zero_or_pos #H with hz | hpos
    · have hm : hitOne P H = ∅ := by simp [card_eq_zero.mp hz,hitOne]
      rw [hm, card_empty, Nat.cast_zero]
      positivity
    exact (hr.touch_one hd h1 hh hpos).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hsmall hd.le) (by positivity))
end
end Erdos1087
end

-- Erdos1087.Core
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
structure Core (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset Axis) (t : ℕ) (b : ℝ) : Prop where
  sub : Q ⊆ P
  axes_sub : A ⊆ axes P
  large : ∀ L ∈ A, t ≤ #(centers Q L) ∧ t ≤ #(ends Q L)
  upper : ∀ x ∈ Q, (#(hitOne P {x}) : ℝ) * #P * b ≤ 3 * #(isoTriples P)
  sites : 31 * #P ≤ 32 * #Q
  mass : 31 * #(isoTriples P) ≤ 32 * #(retain Q A)
  delete : ∀ R ⊆ Q, (#(retain R A) : ℝ) +
    ((#(isoTriples P) : ℝ) / #P / 4) * ((#Q : ℝ) - #R) ≤ #(retain Q A)
lemma retain_bound {P R : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (hr : Record δ P) (hd : 0 < δ)
    (hs : R ⊆ P) (A : Finset Axis) :
    (#(retain R A) : ℝ) ≤ #(isoTriples P) * ((#R : ℝ) / #P)^2 :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans (hr.mass_le hd hs)
theorem Record.core {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ b : ℝ} {t : ℕ} (hr : Record δ P)
    (hd : 0 < δ) (hd1 : δ < 1) (hb : 0 < b) (hb' : b ^ δ ≤ 1 / 32768)
    (ht : 2 ≤ t) (ht' : 256 * (t:ℝ) * (#P : ℝ)^2 ≤ #(isoTriples P)) :
    ∃ Q A, Core P Q A t b := by
  obtain ⟨V,hV,hv,hbulk⟩ := remove_high hr hd hd1 hb
  let W : ℝ := #(isoTriples P)
  let n : ℝ := #P
  have hw : 0 < W := hr.mass_pos
  have hn : 0 < n := hr.pos
  obtain ⟨Q,hQ,A,hA,hl,hdlt,hcost⟩ := select_core hV ht (W / n / 4)
  have hs := hQ.trans hV
  have ha : ∀ L ∈ A, t ≤ #(centers Q L) ∧ t ≤ #(ends Q L) := by
    intro L hL
    rw [ends_card (ht.trans (hl L hL).1)]
    exact hl L hL
  let x := (#Q : ℝ) / n
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_card hs))
  have hvn : (#V:ℝ) ≤ n := Nat.cast_le.mpr (card_le_card hV)
  have hu : (#(retain Q A) : ℝ) ≤ W * x := by
    refine (retain_bound hr hd hs A).trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    change x ^ 2 ≤ x
    nlinarith
  have hm : W ≤ (#(retain Q A) : ℝ) + W / 64 + W * (1-x) / 4 := by
    have he : W / n / 4 * ((#V : ℝ) - #Q) ≤ W * (1-x) / 4 := by
      refine (mul_le_mul_of_nonneg_left (show (#V:ℝ) - #Q ≤ n - #Q by linarith) (by positivity :
        (0:ℝ) ≤ W / n / 4)).trans ?_
      exact le_of_eq (by unfold x; field_simp)
    have hb0 := mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 256 * W by positivity)
    change W ≤ (#(isoTriples V) : ℝ) + 256 * W * b ^ δ at hbulk
    change 256 * (t:ℝ) * n^2 ≤ W at ht'
    change (#(isoTriples V) : ℝ) ≤ #(retain Q A) + 2 * t * n^2 +
      W / n / 4 * ((#V:ℝ) - #Q) at hcost
    linarith
  have hx : 31 ≤ 32 * x := by
    apply le_of_mul_le_mul_left _ hw
    linarith
  have hnq : 31 * n ≤ 32 * (#Q : ℝ) := by
    rw [show x = (#Q:ℝ) / n from rfl, ← mul_div_assoc, le_div_iff₀ hn] at hx
    exact hx
  have hrq : 31 * W ≤ 32 * (#(retain Q A) : ℝ) := by linarith
  refine ⟨Q,A,hs,hA,ha,fun x h => hv x (hQ h),?_,?_,hdlt⟩
  · unfold n at hnq
    exact_mod_cast hnq
  · unfold W at hrq
    exact_mod_cast hrq
end
end Erdos1087
end

-- Erdos1087.Cut
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
theorem Core.cut {P Q C : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset Axis} {t : ℕ} {b δ : ℝ}
    (h : Core P Q A t b) (hr : Record δ P) (hd : 0 < δ)
    (hc : C ⊆ Q) (hhalf : 2 * #C ≤ #Q) :
    (#(retain C A) : ℝ) + #(retain (Q \ C) A) +
      #(isoTriples P) * ((#C : ℝ) / #P) / 8 ≤ #(retain Q A) := by
  let a := (#C : ℝ) / #P
  let w : ℝ := #(isoTriples P)
  have hw : 0 < w := hr.mass_pos
  have hp := hr.pos
  have ha : 0 ≤ a := by unfold a; positivity
  have hhalf' : a ≤ 1/2 := by
    rw [show a = (#C:ℝ) / #P from rfl, div_le_iff₀ hp]
    have hh : 2 * (#C : ℝ) ≤ #P := by exact_mod_cast hhalf.trans (card_le_card h.sub)
    linarith
  have hleft : (#(retain C A) : ℝ) ≤ w * a^2 := retain_bound hr hd (hc.trans h.sub) A
  have hsub : (#(Q \ C):ℝ) = (#Q:ℝ) - #C := by
    rw [card_sdiff_of_subset hc, Nat.cast_sub (card_le_card hc)]
  have hde := h.delete (Q \ C) sdiff_subset
  rw [hsub, sub_sub_cancel] at hde
  have hdel : (#(retain (Q \ C) A) : ℝ) + w * a / 4 ≤ #(retain Q A) := by
    rw [show w * a / 4 = w / #P / 4 * (#C : ℝ) by unfold a; ring]
    exact hde
  change _ + w * a / 8 ≤ _
  by_cases ha' : a ≤ 1/8
  · have hh := mul_le_mul_of_nonneg_left ha' (mul_nonneg hw.le ha)
    linarith
  have hrem : (#(Q \ C) : ℝ) / #P ≤ 1 - a := by
    rw [hsub, div_le_iff₀ hp]
    have hu : (#Q:ℝ) ≤ #P := by exact_mod_cast card_le_card h.sub
    have he : a * #P = (#C:ℝ) := div_mul_cancel₀ _ hp.ne'
    linarith
  have hright : (#(retain (Q \ C) A) : ℝ) ≤ w * (1-a)^2 := by
    refine (retain_bound hr hd (sdiff_subset.trans h.sub) A).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrem 2) hw.le
  have hmass : 31 * (#(isoTriples P):ℝ) ≤ 32 * (#(retain Q A) : ℝ) := by
    exact_mod_cast h.mass
  change 31 * w ≤ _ at hmass
  have he := mul_le_mul_of_nonneg_left hhalf' (mul_nonneg hw.le ha)
  have he' := mul_le_mul_of_nonneg_left (le_of_not_ge ha') hw.le
  linarith
theorem Core.axis_count {P Q : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset Axis} {t : ℕ} {b : ℝ}
    (h : Core P Q A t b) (ht : 2 ≤ t) :
    #(retain Q A) = ∑ L ∈ A, #(ends Q L) * #(centers Q L) := by
  rw [retain_sum]
  exact sum_congr rfl fun L hl => by rw [ends_card (ht.trans (h.large L hl).1)]
theorem Core.axis_disjoint {Q : Finset (EuclideanSpace ℝ (Fin 2))} {L : Axis} :
    Disjoint (centers Q L) (ends Q L) := by
  apply disjoint_left.mpr
  intro x hx he
  obtain ⟨⟨a,b⟩,hb,rfl⟩ := mem_image.mp he
  obtain ⟨hab,hl⟩ := mem_filter.mp hb
  have hne : a ≠ b := (mem_offDiag.mp hab).2.2
  have h := (mem_filter.mp hx).2
  rw [← hl] at h
  have hd : dist a a = dist a b := AffineSubspace.mem_perpBisector_iff_dist_eq.mp h
  rw [dist_self, eq_comm, dist_eq_zero] at hd
  exact hne hd
end
end Erdos1087
end

-- Erdos1087.Transfer
noncomputable section
namespace OAI
universe u1 u2 u3 u4 u5 u6 u7 u8 u9
noncomputable section
namespace WeakPinned.Transfer
open MvPolynomial
theorem equations {ι : Type u1} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) :
    ∃ y : ι → AlgebraicClosure ℚ, ∀ p ∈ S, aeval y p = 0 := by
  let I : Ideal (MvPolynomial ι ℚ) := vanishingIdeal ℚ {x}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial ι ℚ) ∈ I := by rw [h]; trivial
    have hz := (mem_vanishingIdeal_singleton_iff x 1).mp h1
    simp at hz
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨y, fun p hp => ?_⟩
  apply (mem_vanishingIdeal_singleton_iff y p).mp
  rw [← hy]
  exact hIM ((mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp))
theorem equations_and_inequations {ι : Type u2} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) (hT : ∀ p ∈ T, aeval x p ≠ 0) :
    ∃ y : ι → AlgebraicClosure ℚ,
      (∀ p ∈ S, aeval y p = 0) ∧ (∀ p ∈ T, aeval y p ≠ 0) := by
  let q : MvPolynomial ι ℚ := ∏ p ∈ T, p
  let r : MvPolynomial (Option ι) ℚ := X none * rename some q - 1
  let S' : Set (MvPolynomial (Option ι) ℚ) := (rename some) '' S ∪ {r}
  let x' : Option ι → ℂ := fun j => j.elim (aeval x q)⁻¹ x
  have hq : aeval x q ≠ 0 := by
    simpa [q] using Finset.prod_ne_zero_iff.mpr hT
  have hl (p : MvPolynomial ι ℚ) : aeval x' (rename some p) = aeval x p := by
    simp [aeval_rename, Function.comp_def, x']
  have hx' : ∀ p ∈ S', aeval x' p = 0 := by
    intro p hp
    rcases hp with ⟨p, hp, rfl⟩ | rfl
    · rw [hl]
      exact hx p hp
    · simp [r, hl, x', hq]
  obtain ⟨y', hy'⟩ := equations S' x' hx'
  let y : ι → AlgebraicClosure ℚ := fun i => y' (some i)
  have hl' (p : MvPolynomial ι ℚ) : aeval y' (rename some p) = aeval y p := by
    simp [aeval_rename, Function.comp_def, y]
  refine ⟨y, ?_, ?_⟩
  · intro p hp
    rw [← hl']
    exact hy' _ (Or.inl ⟨p, hp, rfl⟩)
  · have hr := hy' r (Or.inr rfl)
    have hq' : aeval y q ≠ 0 := by
      intro hz
      simp [r, hl', hz] at hr
    have hprod : (∏ p ∈ T, aeval y p) ≠ 0 := by simpa [q] using hq'
    exact Finset.prod_ne_zero_iff.mp hprod
theorem numberField_pattern {ι : Type u3} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) (hT : ∀ p ∈ T, aeval x p ≠ 0) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : ι → K, (∀ p ∈ S, aeval y p = 0) ∧ (∀ p ∈ T, aeval y p ≠ 0) := by
  obtain ⟨y, hy, hTy⟩ := equations_and_inequations S T x hx hT
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have : Finite (Set.range y) := (Set.finite_range y).to_subtype
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  have hfd : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  have hnf : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  let z : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨i, rfl⟩⟩
  have he (p : MvPolynomial ι ℚ) : K.val (aeval z p) = aeval y p :=
    comp_aeval_apply z K.val p
  refine ⟨K, hnf, z, ?_, ?_⟩
  · intro p hp
    apply K.val.injective
    change K.val (aeval z p) = K.val 0
    rw [he, map_zero, hy p hp]
  · intro p hp hz
    apply hTy p hp
    rw [← he, hz, map_zero]
theorem numberField_zero_pattern {ι : Type u4} [Finite ι]
    (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : ι → K, ∀ p ∈ T, aeval y p = 0 ↔ aeval x p = 0 := by
  classical
  let S : Set (MvPolynomial ι ℚ) := {p | p ∈ T ∧ aeval x p = 0}
  let U := T.filter (fun p => aeval x p ≠ 0)
  obtain ⟨K, hK, y, hy, hUy⟩ := numberField_pattern S U x
    (fun _ hp => hp.2) (fun p hp => (Finset.mem_filter.mp hp).2)
  refine ⟨K, hK, y, fun p hp => ⟨?_, ?_⟩⟩
  · intro h
    by_contra h'
    exact hUy p (Finset.mem_filter.mpr ⟨hp, h'⟩) h
  · intro h
    exact hy p ⟨hp, h⟩
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Variables (ι : Type u5) := Option (Bool × ι)
def secondCoord (b : Bool) (z : Plane) : ℂ :=
  if b then ⟨z 0, -z 1⟩ else ⟨z 0, z 1⟩
def complexAssignment {ι : Type u6} (x : ι → Plane) : Variables ι → ℂ :=
  fun j => j.elim Complex.I (fun bi => secondCoord bi.1 (x bi.2))
def distancePoly {ι : Type u7} (a b : ι) : MvPolynomial (Variables ι) ℚ :=
  (X (some (false, a)) - X (some (false, b))) *
  (X (some (true, a)) - X (some (true, b)))
lemma eval_distancePoly {ι : Type u8} (x : ι → Plane) (a b : ι) :
    aeval (complexAssignment x) (distancePoly a b) = ((dist (x a) (x b)) ^ 2 : ℝ) := by
  simp only [distancePoly, map_mul, map_sub, aeval_X, complexAssignment,
    Option.elim_some, secondCoord, Bool.false_eq_true, reduceIte]
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring
theorem planar_factor_model {ι : Type u9} [Finite ι]
    (x : ι → Plane) (hx : Function.Injective x) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ (ii : K) (Z₁ Z₂ : ι → K), ii ^ 2 = -1 ∧
        Function.Injective Z₁ ∧ Function.Injective Z₂ ∧
        ∀ a b c d, (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) =
          (Z₁ c - Z₁ d) * (Z₂ c - Z₂ d) ↔ dist (x a) (x b) = dist (x c) (x d) := by
  classical
  let := Fintype.ofFinite ι
  let D := @distancePoly ι
  let root : MvPolynomial (Variables ι) ℚ := X none ^ 2 + 1
  let pairs := Finset.univ.image (fun t : ι × ι => D t.1 t.2)
  let quadruples := Finset.univ.image (fun t : (ι × ι) × (ι × ι) =>
    D t.1.1 t.1.2 - D t.2.1 t.2.2)
  let T := pairs ∪ quadruples ∪ {root}
  obtain ⟨K, hK, y, hy⟩ := numberField_zero_pattern T (complexAssignment x)
  let Z₁ : ι → K := fun a => y (some (false, a))
  let Z₂ : ι → K := fun a => y (some (true, a))
  have he (a b : ι) : aeval y (D a b) = (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) := by
    simp [D, distancePoly, Z₁, Z₂]
  have hp (a b : ι) : D a b ∈ T := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, rfl⟩
  have h0 (a b : ι) : (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) = 0 ↔ a = b := by
    rw [← he, hy _ (hp a b), eval_distancePoly]
    simp [hx.eq_iff]
  have hdist (a b c d : ι) : D a b - D c d ∈ T := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨((a,b),(c,d)), Finset.mem_univ _, rfl⟩
  have hroot : y none ^ 2 + 1 = 0 := by
    have hm : root ∈ T := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
    have hc : aeval (complexAssignment x) root = 0 := by
      simp [root, complexAssignment, Complex.I_sq]
    simpa [root] using (hy root hm).mpr hc
  refine ⟨K, hK, y none, Z₁, Z₂, eq_neg_of_add_eq_zero_left hroot, ?_, ?_, ?_⟩
  · intro a b hab
    apply (h0 a b).mp
    rw [hab, sub_self, zero_mul]
  · intro a b hab
    apply (h0 a b).mp
    rw [hab, sub_self, mul_zero]
  · intro a b c d
    rw [← he, ← he]
    have h := hy _ (hdist a b c d)
    rw [map_sub, sub_eq_zero, map_sub, sub_eq_zero, eval_distancePoly,
      eval_distancePoly, Complex.ofReal_inj] at h
    exact h.trans (sq_eq_sq₀ dist_nonneg dist_nonneg)
end WeakPinned.Transfer
end
end OAI
end

-- Erdos1087.Models
noncomputable section
open Filter Finset Asymptotics
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
def threshold (δ : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ) ^ (δ / 2)⌋₊
structure Model (δ b : ℝ) where
  P : Finset (EuclideanSpace ℝ (Fin 2))
  Q : Finset (EuclideanSpace ℝ (Fin 2))
  A : Finset Axis
  record : Record δ P
  grow : 256 ≤ (#P : ℝ) ^ (δ / 2)
  active : Core P Q A (threshold δ #P) b
  K : IntermediateField ℚ (AlgebraicClosure ℚ)
  field : NumberField K
  i : K
  Z₁ : Q → K
  Z₂ : Q → K
  root : i ^ 2 = -1
  inj₁ : Function.Injective Z₁
  inj₂ : Function.Injective Z₂
  pattern : ∀ a b c d, (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) =
    (Z₁ c - Z₁ d) * (Z₂ c - Z₂ d) ↔ dist (a:(EuclideanSpace ℝ (Fin 2))) b = dist (c:(EuclideanSpace ℝ (Fin 2))) d
theorem Model.threshold_ge {δ b : ℝ} (m : Model δ b) :
    256 ≤ threshold δ #m.P := Nat.le_floor (by norm_num; exact m.grow)
def LargeModels (δ b : ℝ) : Prop := ∀ N : ℕ, ∃ m : Model δ b, N < #m.P
lemma grow_eventually {δ : ℝ} (hd : 0 < δ) (C : ℝ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → C ≤ (n : ℝ) ^ (δ / 2) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp (hn.eventually (eventually_ge_atTop C))
lemma scale_identity {δ n : ℝ} (hn : 0 < n) :
    n ^ (2 + δ) = n ^ (δ / 2) * n ^ (δ / 2) * n ^ 2 := by
  rw [← Real.rpow_add hn, ← Real.rpow_natCast, ← Real.rpow_add hn]
  congr 1
  push_cast
  ring
lemma Record.threshold_cost {P : Finset (EuclideanSpace ℝ (Fin 2))} {δ : ℝ} (h : Record δ P)
    (hg : 256 ≤ (#P:ℝ) ^ (δ / 2)) :
    256 * (threshold δ #P : ℝ) * (#P : ℝ)^2 ≤ #(isoTriples P) := by
  refine le_trans ?_ h.above.le
  rw [scale_identity h.pos]
  have he : (threshold δ #P : ℝ) ≤ (#P:ℝ) ^ (δ / 2) :=
    Nat.floor_le (by positivity)
  gcongr
theorem largeModels_of_failure (hf : ¬ Target) :
    ∃ δ b : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < b ∧ LargeModels δ b := by
  obtain ⟨δ,hd,hd',hbig⟩ := largeRecords_of_failure hf
  let b := (1 / 32768 : ℝ) ^ δ⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ^ δ ≤ 1 / 32768 := by
    unfold b
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  obtain ⟨M,hm⟩ := grow_eventually hd 256
  refine ⟨δ,b,hd,hd',hb,?_⟩
  intro N
  obtain ⟨P,hp,hr⟩ := hbig (max N M)
  have hg := hm #P ((le_max_right _ _).trans hp.le)
  have ht : 2 ≤ threshold δ #P := Nat.le_floor (by push_cast; linarith)
  obtain ⟨Q,A,ha⟩ := hr.core hd hd' hb hb' ht (hr.threshold_cost hg)
  obtain ⟨K,hK,i,Z₁,Z₂,hi,h₁,h₂,he⟩ :=
    OAI.WeakPinned.Transfer.planar_factor_model (fun x : Q => (x : (EuclideanSpace ℝ (Fin 2)))) Subtype.val_injective
  exact ⟨⟨P,Q,A,hr,hg,ha,K,hK,i,Z₁,Z₂,hi,h₁,h₂,he⟩,(le_max_left _ _).trans_lt hp⟩
theorem no_largeRecords_of_target (ht : Target) {δ : ℝ} (hd : 0 < δ) :
    ¬ LargeRecords δ := by
  obtain ⟨C,N,_,h⟩ := wedgeBound_of_target ht (δ/2) (by positivity)
  obtain ⟨M,hm⟩ := grow_eventually hd C
  intro hr
  obtain ⟨P,hp,hrec⟩ := hr (max N M)
  have hl := h P ((le_max_left _ _).trans hp.le)
  have hg := hm #P ((le_max_right _ _).trans hp.le)
  have he : (#P:ℝ) ^ (2 + δ) =
      (#P:ℝ) ^ (δ / 2) * (#P:ℝ) ^ (2 + δ / 2) := by
    rw [← Real.rpow_add hrec.pos]
    congr 1
    ring
  have ht' := hrec.above
  rw [he] at ht'
  exact (not_lt.mpr (hl.trans (mul_le_mul_of_nonneg_right hg (by positivity)))) ht'
def NoLargeModels : Prop :=
  ∀ δ b : ℝ, 0 < δ → δ < 1 → 0 < b → ¬ LargeModels δ b
theorem target_iff_noLargeModels : Target ↔ NoLargeModels := by
  constructor
  · intro ht δ b hd _ _ hm
    apply no_largeRecords_of_target ht hd
    intro N
    obtain ⟨m,hp⟩ := hm N
    exact ⟨m.P,hp,m.record⟩
  · intro hn
    by_contra hf
    obtain ⟨δ,b,hd,hd',hb,h⟩ := largeModels_of_failure hf
    exact hn δ b hd hd' hb h
theorem erdos_1087_of_noLargeModels (h : NoLargeModels) :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) :=
  target_iff_noLargeModels.mpr h
end
end Erdos1087
end

-- Erdos1087.Shells
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
def shell (P : Finset (EuclideanSpace ℝ (Fin 2))) (x : (EuclideanSpace ℝ (Fin 2))) (r : ℝ) := P.filter fun y => dist x y = r
def radii (P : Finset (EuclideanSpace ℝ (Fin 2))) := (P ×ˢ P).image fun q => dist q.1 q.2
theorem shell_moment {C P : Finset (EuclideanSpace ℝ (Fin 2))} (hc : C ⊆ P) :
    (∑ x ∈ C, ∑ d ∈ radii P, #(shell C x d)^2) = #(isoTriples C) + #C ^ 2 := by
  rw [← pinned_collision_count]
  refine sum_congr rfl fun x hx => ?_
  refine (collision_count C (dist x) (radii P) ?_).symm
  exact fun y hy => mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hc hx,hc hy⟩,rfl⟩
theorem shell_first {C P : Finset (EuclideanSpace ℝ (Fin 2))} (hc : C ⊆ P) (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ P) :
    (∑ d ∈ radii P, #(shell C x d)) = #C := by
  unfold shell
  rw [sum_card_fiberwise_eq_card_filter]
  refine congrArg card (filter_true_of_mem ?_)
  intro y hy
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hc hy⟩,rfl⟩
theorem shell_count (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∑ x ∈ P, ∑ d ∈ radii P, #(shell P x d) * (#(shell P x d) - 1)) = #(isoTriples P) := by
  have h : ∀ k : ℕ, k*(k-1) + k = k^2 := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  apply Nat.add_right_cancel (m := #P ^ 2)
  have hs : (∑ x ∈ P, ∑ d ∈ radii P, #(shell P x d)) = #P ^ 2 := by
    rw [sum_congr rfl (shell_first (Subset.refl P)),sum_const,smul_eq_mul,sq]
  rw [← shell_moment (Subset.refl P)]
  rw [← hs, ← sum_add_distrib]
  simp only [← sum_add_distrib,h]
theorem weighted_shell_moment {P C : Finset (EuclideanSpace ℝ (Fin 2))} (hc : C ⊆ P) :
    (∑ x ∈ C, ∑ d ∈ radii P,
      (#(shell P x d) : ℝ) * ((#(shell P x d) : ℝ) - 1) *
      ((#(shell C x d) : ℝ) / #(shell P x d)) ^ 2) ≤
    (#(isoTriples C) : ℝ) + (#C : ℝ)^2 := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) (shell_moment hc)
  push_cast at he
  rw [← he]
  refine sum_le_sum fun x _ => sum_le_sum fun d _ => ?_
  generalize (#(shell C x d) : ℝ) = u
  rcases Nat.eq_zero_or_pos #(shell P x d) with h | h
  · simp [h,sq_nonneg]
  have hh : (0:ℝ) < #(shell P x d) := by exact_mod_cast h
  field_simp
  nlinarith [sq_nonneg u]
end
end Erdos1087
end

-- Erdos1087.Conditioning
noncomputable section
open Finset
namespace Erdos1087
noncomputable section
variable {α : Type*} [DecidableEq α]
structure Law (B : Finset α) (s : ℝ) where
  w : α → ℝ
  low : ∀ x ∈ B, 0 ≤ w x
  high : ∀ x ∈ B, w x ≤ s
  total : ∑ x ∈ B, w x = 1
variable {B : Finset α} {s : ℝ}
def pairsWeight (p : α → ℝ) (S : Finset α) : ℝ :=
  ∑ q ∈ S.offDiag, p q.1 * p q.2
lemma pairsWeight_eq (p : α → ℝ) (S : Finset α) :
    pairsWeight p S = (∑ x ∈ S, p x)^2 - ∑ x ∈ S, p x ^ 2 := by
  have h : Disjoint S.diag S.offDiag := by
    apply disjoint_left.mpr
    exact fun _ hq hr => (mem_offDiag.mp hr).2.2 (mem_diag.mp hq).2
  have hs := sum_union (f := fun q : α × α => p q.1 * p q.2) h
  rw [diag_union_offDiag, sum_product] at hs
  have hd : (∑ q ∈ S.diag, p q.1 * p q.2) = ∑ x ∈ S, p x ^ 2 := by
    refine sum_bij' (fun q _ => q.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      exact (mem_diag.mp hq).1
    · intro x hx
      exact mem_diag.mpr ⟨hx,rfl⟩
    · rintro ⟨x,y⟩ hq
      have hxy : x = y := (mem_diag.mp hq).2
      simp [hxy]
    · intros; rfl
    · rintro ⟨x,y⟩ hq
      have hxy : x = y := (mem_diag.mp hq).2
      simp [hxy,sq]
  rw [hd] at hs
  simp only [← mul_sum, ← sum_mul] at hs
  unfold pairsWeight
  rw [sq]
  linarith
namespace Law
variable (p : Law B s)
def mass (C : Finset α) := ∑ x ∈ B ∩ C, p.w x
def distinctMass (C : Finset α) :=
  pairsWeight p.w (B ∩ C) / pairsWeight p.w B
theorem mass_range (C : Finset α) : 0 ≤ p.mass C ∧ p.mass C ≤ 1 := by
  unfold mass
  refine ⟨sum_nonneg fun x h => p.low x (mem_inter.mp h).1, ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun x h _ => p.low x h)).trans p.total.le
omit [DecidableEq α] in
lemma diagonal (S : Finset α) (hS : S ⊆ B) :
    ∑ x ∈ S, p.w x ^ 2 ≤ s * ∑ x ∈ S, p.w x := by
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (p.high x (hS hx)) (p.low x (hS hx))
lemma denom : 1 - s ≤ pairsWeight p.w B ∧ pairsWeight p.w B ≤ 1 := by
  have h := p.diagonal B Subset.rfl
  rw [pairsWeight_eq, p.total, one_pow]
  rw [p.total, mul_one] at h
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩
lemma numerator (C : Finset α) : 0 ≤ pairsWeight p.w (B ∩ C) := by
  apply sum_nonneg
  intro q hq
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hq
  exact mul_nonneg (p.low _ (mem_inter.mp ha).1) (p.low _ (mem_inter.mp hb).1)
theorem distinct_bounds (hs : s ≤ 1 / 2) (C : Finset α) :
    0 ≤ p.distinctMass C ∧
    p.mass C ^ 2 - s * p.mass C ≤ p.distinctMass C ∧
    p.distinctMass C ≤ p.mass C ^ 2 + 2 * s * p.mass C := by
  obtain ⟨hl,hu⟩ := p.denom
  obtain ⟨h0,h1⟩ := p.mass_range C
  have hs0 : 0 ≤ s := by linarith
  have hd : 0 < pairsWeight p.w B := by linarith
  refine ⟨div_nonneg (p.numerator C) hd.le,?_,?_⟩
  · have h := p.diagonal (B ∩ C) inter_subset_left
    have hle := le_div_self (p.numerator C) hd hu
    refine le_trans ?_ hle
    rw [pairsWeight_eq]
    unfold mass
    linarith
  · apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ p.mass C ^ 2 := by rw [pairsWeight_eq]; exact sub_le_self _ (by positivity)
      _ ≤ (p.mass C ^ 2 + 2 * s * p.mass C) * (1-s) := by
        have ht := mul_le_mul_of_nonneg_left (show p.mass C + 2*s ≤ 2 by linarith)
          (mul_nonneg hs0 h0)
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
end Law
def negPart (u v D E : ℝ) := max (2*u*v-D-E) 0
lemma negative_estimate {u v D E s : ℝ} (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hdu : u^2 - s*u ≤ D) (hev : v^2 - s*v ≤ E) :
    negPart u v D E ≤ 2*u*v ∧ negPart u v D E ≤ s*(u+v) := by
  refine ⟨max_le (by linarith) (by positivity),max_le ?_ (by positivity)⟩
  nlinarith [sq_nonneg (u-v)]
lemma negative_large {u v D E s ε : ℝ} (hs : 0 ≤ s) (hε : 2*s ≤ ε)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hdu : u^2 - s*u ≤ D) (hev : v^2 - s*v ≤ E)
    (hbig : ε ≤ max u v) : ε * negPart u v D E ≤ 4*s*(D+E) := by
  have hn := (negative_estimate hs hu hv hd he hdu hev).2
  have ht : ε * (u+v) ≤ 4*(D+E) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h] at hbig
      nlinarith [mul_le_mul_of_nonneg_right hbig (add_nonneg hu hv),
        mul_le_mul_of_nonneg_right (hε.trans hbig) hv, mul_le_mul_of_nonneg_right h hv]
    · rw [max_eq_left h] at hbig
      nlinarith [mul_le_mul_of_nonneg_right hbig (add_nonneg hu hv),
        mul_le_mul_of_nonneg_right (hε.trans hbig) hu, mul_le_mul_of_nonneg_right h hu]
  linarith [mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ ε by linarith)]
end
end Erdos1087
end

-- Erdos1087.Tilt
noncomputable section
open Finset
namespace Erdos1087
noncomputable section
variable {α : Type*} [DecidableEq α] {B : Finset α} {t : ℕ}
def normalizer (B : Finset α) (g : α → ℝ) : ℝ := ∑ x ∈ B, (2 + g x)
omit [DecidableEq α] in
theorem normalizer_bounds {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1) :
    (#B : ℝ) ≤ normalizer B g ∧ normalizer B g ≤ 3 * #B := by
  have hlo : (∑ _x ∈ B, (1:ℝ)) ≤ normalizer B g := by
    exact sum_le_sum fun x hx => by linarith [(abs_le.mp (hg x hx)).1]
  have hhi : normalizer B g ≤ ∑ _x ∈ B, (3:ℝ) := by
    exact sum_le_sum fun x hx => by linarith [(abs_le.mp (hg x hx)).2]
  simpa only [sum_const,nsmul_eq_mul,mul_one,mul_comm (3:ℝ)] using And.intro hlo hhi
def tiltedLaw {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) : Law B (3 / t) where
  w x := (2 + g x) / normalizer B g
  low x hx := by
    have hz : 0 ≤ normalizer B g := (Nat.cast_nonneg _).trans (normalizer_bounds hg).1
    exact div_nonneg (by linarith [(abs_le.mp (hg x hx)).1]) hz
  high x hx := by
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    have hz : (t:ℝ) ≤ normalizer B g :=
      (Nat.cast_le.mpr hB).trans (normalizer_bounds hg).1
    exact div_le_div₀ (by norm_num) (by linarith [(abs_le.mp (hg x hx)).2]) ht' hz
  total := by
    have hz : 0 < normalizer B g :=
      (show (0:ℝ) < #B by exact_mod_cast ht.trans_le hB).trans_le (normalizer_bounds hg).1
    rw [← sum_div]
    exact div_self hz.ne'
omit [DecidableEq α] in
lemma tilted_lower {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) (x : α) (hx : x ∈ B) :
    1 / (3 * (#B : ℝ)) ≤ (tiltedLaw hg ht hB).w x := by
  have hz : 0 < normalizer B g :=
    (show (0:ℝ) < #B by exact_mod_cast ht.trans_le hB).trans_le (normalizer_bounds hg).1
  exact div_le_div₀ (by linarith [(abs_le.mp (hg x hx)).1])
    (by linarith [(abs_le.mp (hg x hx)).1]) hz (normalizer_bounds hg).2
def testValue (B C : Finset α) (g : α → ℝ) (v : ℝ) : ℝ :=
  ((∑ x ∈ B ∩ C, g x) - (∑ x ∈ B, g x) * v) / #B
def fraction (B C : Finset α) : ℝ := (#(B ∩ C) : ℝ) / #B
lemma tilt_identity {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) (C : Finset α) (v : ℝ) :
    testValue B C g v =
    normalizer B g / #B * ((tiltedLaw hg ht hB).mass C - v) - 2 * (fraction B C - v) := by
  have hb : (0:ℝ) < #B := by exact_mod_cast ht.trans_le hB
  have hz : 0 < normalizer B g := hb.trans_le (normalizer_bounds hg).1
  have hid : normalizer B g * (tiltedLaw hg ht hB).mass C = normalizer (B ∩ C) g := by
    simp only [Law.mass, tiltedLaw, ← sum_div]
    exact mul_div_cancel₀ _ hz.ne'
  have he (S : Finset α) : normalizer S g = (#S:ℝ) * 2 + ∑ x ∈ S, g x := by
    rw [normalizer, sum_add_distrib, sum_const, nsmul_eq_mul]
  unfold testValue fraction
  field_simp
  rw [he (B ∩ C)] at hid
  rw [he B] at hid ⊢
  linarith
theorem tilt_test {g : α → ℝ} (hg : ∀ x ∈ B, |g x| ≤ 1)
    (ht : 0 < t) (hB : t ≤ #B) (C : Finset α) (v : ℝ) :
    testValue B C g v ^ 2 ≤
      18 * ((tiltedLaw hg ht hB).mass C - v)^2 + 8 * (fraction B C - v)^2 := by
  have hb : (0:ℝ) < #B := by exact_mod_cast ht.trans_le hB
  have h0 := hb.trans_le (normalizer_bounds hg).1
  have h3 : normalizer B g / #B ≤ 3 := (div_le_iff₀ hb).mpr (normalizer_bounds hg).2
  have hsq := pow_le_pow_left₀ (div_nonneg h0.le hb.le) h3 2
  rw [tilt_identity hg ht hB]
  generalize (tiltedLaw hg ht hB).mass C - v = u
  generalize fraction B C - v = w
  generalize normalizer B g / #B = r at hsq ⊢
  linarith [sq_nonneg (r*u+2*w),mul_le_mul_of_nonneg_right hsq (sq_nonneg u)]
end
end Erdos1087
end

-- Erdos1087.Products
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
theorem Core.product_sum {P Q : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset Axis} {t : ℕ} {b : ℝ}
    (h : Core P Q A t b) (ht : 2 ≤ t) (g : Axis → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ) :
    (∑ q ∈ retain Q A, g (axisOf q.1) q.2 q.1.1) =
      ∑ L ∈ A, ∑ y ∈ ends Q L, ∑ x ∈ centers Q L, g L x y := by
  have hm : ∀ q ∈ retain Q A, axisOf q.1 ∈ A :=
    fun q hq => (mem_filter.mp hq).2
  rw [← sum_fiberwise_of_maps_to (g := fun q : ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 2)) => axisOf q.1) hm]
  refine sum_congr rfl fun L hl => ?_
  have hf : (retain Q A).filter (fun q => axisOf q.1 = L) = bases Q L ×ˢ centers Q L := by
    rw [← axis_fiber]
    ext q
    constructor
    · intro hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
    · intro hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h2.symm ▸ hl⟩,h2⟩
  rw [hf,sum_product,ends,sum_image (bases_inj (ht.trans (h.large L hl).1))]
  refine sum_congr rfl fun p hp => ?_
  have he : axisOf p = L := (mem_filter.mp hp).2
  simp only [he]
theorem Model.leg_product {δ b : ℝ} (m : Model δ b) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∑ L ∈ m.A, (#(ends m.Q L ∩ C) : ℝ) * #(centers m.Q L ∩ C)) =
      (#((retain m.Q m.A).filter fun q => q.2 ∈ C ∧ q.1.1 ∈ C) : ℝ) := by
  have hi := m.active.product_sum ((show 2 ≤ 256 by decide).trans m.threshold_ge)
    (fun _ x y => if x ∈ C ∧ y ∈ C then (1:ℝ) else 0)
  rw [sum_boole] at hi
  rw [hi]
  refine sum_congr rfl fun L _ => ?_
  have he (y : (EuclideanSpace ℝ (Fin 2))) :
      (∑ x ∈ centers m.Q L, if x ∈ C ∧ y ∈ C then (1:ℝ) else 0) =
        if y ∈ C then (#(centers m.Q L ∩ C):ℝ) else 0 := by
    by_cases hy : y ∈ C
    · simp only [hy,and_true, ite_true,sum_boole,filter_mem_eq_inter]
    · simp [hy]
  simp only [he, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
lemma retain_sub {P Q : Finset (EuclideanSpace ℝ (Fin 2))} (hq : Q ⊆ P) (A : Finset Axis) :
    retain Q A ⊆ isoTriples P := by
  intro q h
  obtain ⟨hm,he⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hab,hx⟩ := mem_product.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hq ha,hq hb⟩,hq hx⟩,he⟩
theorem Model.leg_concentration {δ b : ℝ} (m : Model δ b) (hd : 0 < δ) (hd' : δ < 1)
    {C : Finset (EuclideanSpace ℝ (Fin 2))} (hc : C ⊆ m.Q) (hc' : 0 < #C) :
    (∑ L ∈ m.A, (#(ends m.Q L ∩ C) : ℝ) * #(centers m.Q L ∩ C)) ≤
      (16 * #(isoTriples m.P) : ℝ) * ((#C : ℝ) / #m.P) ^ (1 + δ) := by
  rw [m.leg_product C]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (m.record.touch_two hd hd' (hc.trans m.active.sub) hc')
  intro q hq
  obtain ⟨ht,hx,hy⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨retain_sub m.active.sub _ ht,Or.inr (Or.inl ⟨hy,hx⟩)⟩
end
end Erdos1087
end

-- Erdos1087.Crossing
noncomputable section
open Finset
open scoped EuclideanGeometry
namespace Erdos1087
noncomputable section
open scoped Classical
abbrev Triple := ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 2))
def reverseBase (q : Triple) : Triple := ((q.1.2,q.1.1),q.2)
lemma retain_iff {Q : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset Axis} {q : Triple} :
    q ∈ retain Q A ↔ q.1.1 ∈ Q ∧ q.1.2 ∈ Q ∧ q.2 ∈ Q ∧ q.1.1 ≠ q.1.2 ∧
      dist q.2 q.1.1 = dist q.2 q.1.2 ∧ axisOf q.1 ∈ A := by
  rw [retain,mem_filter,isoTriples,mem_filter,mem_product,mem_product]
  tauto
lemma reverse_mem {Q : Finset (EuclideanSpace ℝ (Fin 2))} {A : Finset Axis} {q : Triple} (h : q ∈ retain Q A) :
    reverseBase q ∈ retain Q A := by
  obtain ⟨ha,hb,hx,hne,he,hl⟩ := retain_iff.mp h
  refine retain_iff.mpr ⟨hb,ha,hx,hne.symm,he.symm,?_⟩
  change AffineSubspace.perpBisector q.1.2 q.1.1 ∈ A
  rw [AffineSubspace.perpBisector_comm]
  exact hl
def separated (C : Finset (EuclideanSpace ℝ (Fin 2))) (x y : (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (x ∈ C ∧ y ∉ C) ∨ (x ∉ C ∧ y ∈ C)
def mixedLegs (Q : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset Axis) (C : Finset (EuclideanSpace ℝ (Fin 2))) :=
  (retain Q A).filter fun q => separated C q.2 q.1.1
lemma cover_crossing (Q : Finset (EuclideanSpace ℝ (Fin 2))) (A : Finset Axis) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    #(retain Q A) ≤ #(retain C A) + #(retain (Q \ C) A) + 2 * #(mixedLegs Q A C) := by
  let U := mixedLegs Q A C
  have hc : retain Q A ⊆ (retain C A ∪ retain (Q \ C) A) ∪ (U ∪ U.image reverseBase) := by
    intro q h
    by_cases h1 : separated C q.2 q.1.1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,h1⟩))
    by_cases h2 : separated C q.2 q.1.2
    · exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨reverseBase q,mem_filter.mpr ⟨reverse_mem h,h2⟩,rfl⟩))
    apply mem_union_left
    rw [mem_union,retain_iff,retain_iff]
    simp only [mem_sdiff]
    rw [retain_iff] at h
    unfold separated at h1 h2
    tauto
  refine (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) ?_))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
theorem Model.leg_expansion {δ b : ℝ} (m : Model δ b) (hd : 0 < δ)
    {C : Finset (EuclideanSpace ℝ (Fin 2))} (hc : C ⊆ m.Q) (hhalf : 2 * #C ≤ #m.Q) :
    (#(isoTriples m.P) : ℝ) * ((#C:ℝ) / #m.P) / 16 ≤ #(mixedLegs m.Q m.A C) := by
  have h := m.active.cut m.record hd hc hhalf
  have hh := Nat.cast_le (α := ℝ) |>.mpr (cover_crossing m.Q m.A C)
  push_cast at hh
  linarith
end
end Erdos1087
end

-- Erdos1087.Balance
noncomputable section
open Finset
namespace Erdos1087.Overlap
noncomputable section
variable {α : Type*} [DecidableEq α]
def kernel (D : Finset (Finset α)) (w : Finset α → ℝ) (x y : α) : ℝ :=
  ∑ C ∈ D, if x ∈ C ∧ y ∈ C then w C else 0
def square (U : Finset α) (p : α → α → ℝ) (C : Finset α) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ U, if x ∈ C ∧ y ∈ C then p x y else 0
def marginal (U : Finset α) (p : α → α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ U, (p x y + p y x)
theorem exchange (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) :
    ∑ C ∈ D, w C * square U p C =
      ∑ x ∈ U, ∑ y ∈ U, p x y * kernel D w x y := by
  simp only [square, kernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun C _ => ?_
  split <;> simp [mul_comm]
theorem signed_formula (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) (S : α → ℝ) (k : ℝ)
    (he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → kernel D w x y = k + S x + S y)
    (hd : ∀ x ∈ U, p x x = 0) (h0 : ∑ x ∈ U, ∑ y ∈ U, p x y = 0) :
    ∑ C ∈ D, w C * square U p C = ∑ x ∈ U, marginal U p x * S x := by
  rw [exchange]
  have h : ∀ x ∈ U, ∀ y ∈ U, p x y * kernel D w x y =
      p x y * k + p x y * S x + p x y * S y := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst y; simp [hd x hx]
    rw [he x hx y hy hxy]
    ring
  have hc := sum_congr (s₁ := U) (s₂ := U) rfl fun x hx =>
    sum_congr (s₁ := U) (s₂ := U) rfl (h x hx)
  rw [hc]
  have hswap : (∑ x ∈ U, ∑ y ∈ U, p x y * S y) = ∑ x ∈ U, ∑ y ∈ U, p y x * S x :=
    sum_comm
  simp only [sum_add_distrib]
  rw [hswap]
  have hk : (∑ x ∈ U, ∑ y ∈ U, p x y * k) = 0 := by
    simp only [← sum_mul, h0,zero_mul]
  rw [hk,zero_add]
  simp only [marginal, sum_add_distrib,add_mul,sum_mul]
theorem cancellation (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) (S : α → ℝ) (k : ℝ)
    (he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → kernel D w x y = k + S x + S y)
    (hd : ∀ x ∈ U, p x x = 0) (hb : ∀ x ∈ U, marginal U p x = 0) :
    ∑ C ∈ D, w C * square U p C = 0 := by
  have htotal : ∑ x ∈ U, marginal U p x = 0 := sum_eq_zero hb
  have h0 : ∑ x ∈ U, ∑ y ∈ U, p x y = 0 := by
    have heq : (∑ x ∈ U, ∑ y ∈ U, p y x) = ∑ x ∈ U, ∑ y ∈ U, p x y := sum_comm
    simp only [marginal,sum_add_distrib,heq] at htotal
    linarith
  rw [signed_formula U D w p S k he hd h0]
  exact sum_eq_zero fun x hx => by rw [hb x hx, zero_mul]
theorem stability (U : Finset α) (D : Finset (Finset α)) (w : Finset α → ℝ)
    (p : α → α → ℝ) (S : α → ℝ) (k ε : ℝ)
    (he : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → kernel D w x y = k + S x + S y)
    (hd : ∀ x ∈ U, p x x = 0) (h0 : ∑ x ∈ U, ∑ y ∈ U, p x y = 0)
    (hb : ∀ x ∈ U, |marginal U p x| ≤ ε) (hs : ∀ x ∈ U, 0 ≤ S x) :
    |∑ C ∈ D, w C * square U p C| ≤ ε * ∑ x ∈ U, S x := by
  rw [signed_formula U D w p S k he hd h0, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul,abs_of_nonneg (hs x hx)]
  exact mul_le_mul_of_nonneg_right (hb x hx) (hs x hx)
end
end Erdos1087.Overlap
end

-- Erdos1087.Spectral
noncomputable section
open Finset
namespace Erdos1087.Spectral
variable {ι κ : Type*}
theorem high_count (I : Finset ι) (e : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (k : ℕ) {T : ℝ} (ht : ∑ i ∈ I, e i ^ (2 * k) ≤ T) :
    (#(I.filter fun i => r ≤ |e i|) : ℝ) ≤ T / r ^ (2 * k) := by
  let H := I.filter fun i => r ≤ |e i|
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum (g := fun i => e i ^ (2*k)) ?_) ?_
  · intro i hi
    have hr' : r ≤ |e i| := (mem_filter.mp hi).2
    have hh := pow_le_pow_left₀ hr.le hr' (2*k)
    rwa [pow_mul (|e i|),sq_abs,← pow_mul] at hh
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ht
    intro i _ _
    rw [pow_mul]
    positivity
theorem split_estimate (I : Finset ι) (C : Finset κ) (e : ι → ℝ)
    (w : κ → ℝ) (a : ι → κ → ℝ) (r M E B : ℝ)
    (hr : 0 ≤ r) (hm : 0 ≤ M) (hw : ∀ c ∈ C, 0 ≤ w c)
    (he : ∀ i ∈ I, |e i| ≤ M)
    (hcoef : ∀ i ∈ I, ∑ c ∈ C, w c * (a i c)^2 ≤ E)
    (hbudget : ∑ c ∈ C, w c * (∑ i ∈ I, (a i c)^2) ≤ B) :
    (∑ c ∈ C, w c * |∑ i ∈ I, e i * (a i c)^2|) ≤
      r * B + (#(I.filter fun i => r ≤ |e i|) : ℝ) * (M * E) := by
  let H := I.filter fun i => r ≤ |e i|
  have hlocal (c : κ) :
      |∑ i ∈ I, e i * (a i c)^2| ≤
      r * (∑ i ∈ I, (a i c)^2) + ∑ i ∈ H, M * (a i c)^2 := by
    rw [mul_sum,show (∑ i ∈ H, M * (a i c)^2) =
      ∑ i ∈ I, if r ≤ |e i| then M * (a i c)^2 else 0 from sum_filter _ _,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_of_nonneg (sq_nonneg (a i c))]
    split
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (he i hi) (sq_nonneg _))
    · rename_i hn
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hn) (sq_nonneg _)
  refine (sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hlocal c) (hw c hc))).trans ?_
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · rw [← sum_congr rfl (fun c (_ : c ∈ C) => mul_left_comm r (w c)
        (∑ i ∈ I, (a i c)^2)), ← mul_sum]
    exact mul_le_mul_of_nonneg_left hbudget hr
  · simp only [mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    simp_rw [mul_left_comm (w _) M, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hcoef i (mem_filter.mp hi).1) hm
end Erdos1087.Spectral
end

-- Erdos1087.ArithmeticModel
noncomputable section
open Finset
open OAI.WeakPinned.Global OAI.WeakPinned.Variance
open scoped EuclideanGeometry
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
lemma population : 256 ≤ Fintype.card m.Q := by
  classical
  have hn : 0 < #(isoTriples m.P) := by exact_mod_cast m.record.mass_pos
  have ha : m.A.Nonempty := by
    by_contra h
    have hw := m.active.mass
    rw [retain_sum,not_nonempty_iff_eq_empty.mp h,sum_empty] at hw
    omega
  obtain ⟨L,hL⟩ := ha
  rw [Fintype.card_coe]
  exact m.threshold_ge.trans ((m.active.large L hL).1.trans (card_filter_le _ _))
def weight : Finset m.Q → ℝ :=
  letI := m.field
  totalMass m.Z₁ m.Z₂ m.inj₁ m.inj₂
def potential : m.Q → ℝ :=
  letI := m.field
  totalPotential m.Z₁ m.Z₂ m.inj₁ m.inj₂
def offset : ℝ :=
  letI := m.field
  baseConstant m.Z₁ m.Z₂ m.inj₁ m.inj₂
theorem weight_nonneg (C : Finset m.Q) : 0 ≤ m.weight C := by
  let _ := m.field
  exact totalMass_nonneg m.Z₁ m.Z₂ m.inj₁ m.inj₂ C
theorem no_singleton (C : Finset m.Q) (hc : #C ≤ 1) : m.weight C = 0 := by
  let _ := m.field
  change cellMass m.Z₁ m.inj₁ C + cellMass m.Z₂ m.inj₂ C = 0
  rw [cellMass_singleton _ _ C hc,cellMass_singleton _ _ C hc,add_zero]
theorem potential_nonneg (x : m.Q) : 0 ≤ m.potential x := by
  let _ := m.field
  exact totalPotential_nonneg m.Z₁ m.Z₂ m.inj₁ m.inj₂ x
theorem arithmetic_overlap (x y : m.Q) (h : x ≠ y) :
    Overlap.kernel univ m.weight x y = m.offset + m.potential x + m.potential y := by
  let _ := m.field
  have he := totalMass_overlap m.Z₁ m.Z₂ m.inj₁ m.inj₂
    ((show 2 ≤ 256 by decide).trans m.population) x y h
  simpa only [Overlap.kernel,weight,offset,potential,weightedOverlap,weightedIntegral,
    mul_ite,mul_one,mul_zero] using he
theorem balanced_law (p : m.Q → m.Q → ℝ) (hd : ∀ x, p x x = 0)
    (hb : ∀ x, Overlap.marginal univ p x = 0) :
    (∑ C, m.weight C * Overlap.square univ p C) = 0 :=
  Overlap.cancellation univ univ m.weight p m.potential m.offset
    (fun x _ y _ => m.arithmetic_overlap x y) (fun x _ => hd x) (fun x _ => hb x)
theorem signed_bound (p : m.Q → m.Q → ℝ) (ε : ℝ) (hd : ∀ x, p x x = 0)
    (h0 : ∑ x, ∑ y, p x y = 0)
    (hb : ∀ x, |Overlap.marginal univ p x| ≤ ε) :
    |∑ C, m.weight C * Overlap.square univ p C| ≤ ε * ∑ x, m.potential x :=
  Overlap.stability univ univ m.weight p m.potential m.offset ε
    (fun x _ y _ => m.arithmetic_overlap x y) (fun x _ => hd x) h0 (fun x _ => hb x)
    (fun x _ => m.potential_nonneg x)
def W₂ := weightedIntegral m.weight (pairCell univ)
def small (T : ℝ) := weightedIntegral m.weight
  (fun C => if (C.card : ℝ) ≤ T then pairCell univ C else 0)
theorem family_variance {I : Type*} [Fintype I]
    (w : I → ℝ) (B : I → Finset m.Q) (T M ε τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i, w i) ≤ 1)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hscale : τ * Fintype.card m.Q ≤ T)
    (hB : ∀ i, 2 ≤ (B i).card)
    (hk : ∀ i, 1 / (((B i).card : ℝ)-1) ≤ ε)
    (hn : 1 / ((Fintype.card m.Q : ℝ)-1) ≤ ε)
    (hdom : ∀ x, (∑ i, w i * prob (B i) x) ≤ M * prob Finset.univ x) :
    weightedIntegral m.weight (varianceCell w B T) ≤
      (2*ε*(M+1)/τ)*m.W₂ + 4*M*m.small T := by
  let _ := m.field
  exact arithmetic_variance m.Z₁ m.Z₂ m.inj₁ m.inj₂
    ((show 2 ≤ 256 by decide).trans m.population) w B T M ε τ hw hW hT hM hε hτ
    hscale hB hk hn hdom
end
end Erdos1087.Model
end

-- Erdos1087.Normalization
noncomputable section
namespace OAI.WeakPinned.Variance
noncomputable section
variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
lemma weighted_pair (m : Finset V → ℝ) (q : V → V → ℝ) :
    weightedIntegral m (fun C => ∑ x ∈ C, ∑ y ∈ C, q x y)=
      ∑ x, ∑ y, q x y*weightedOverlap m x y := by
  have hc (C : Finset V) : (∑ x ∈ C, ∑ y ∈ C, q x y)=
      ∑ x, ∑ y, q x y*(if x∈C ∧ y∈C then (1:ℝ) else 0) := by
    simp only [mul_ite,mul_one,mul_zero,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp
  simp only [weightedIntegral,hc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [weightedOverlap,weightedIntegral,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring
lemma weighted_additive (m : Finset V → ℝ) (b : ℝ) (S : V → ℝ)
    (hL : ∀ x y, x≠y → weightedOverlap m x y=b+S x+S y)
    (q : V → V → ℝ) (hdiag : ∀ x, q x x=0) (h1 : (∑ x, ∑ y, q x y)=1) :
    weightedIntegral m (fun C => ∑ x ∈ C, ∑ y ∈ C, q x y)=
      b+∑ x, ((∑ y, q x y)+(∑ y, q y x))*S x := by
  rw [weighted_pair]
  have hp (x y : V) : q x y*weightedOverlap m x y=q x y*(b+S x+S y) := by
    by_cases hxy : x=y
    · subst y; simp [hdiag]
    · rw [hL x y hxy]
  simp_rw [hp,mul_add,Finset.sum_add_distrib]
  have hb : (∑ x, ∑ y, q x y*b)=b := by
    simp only [← Finset.sum_mul,h1,one_mul]
  rw [hb]
  simp only [← Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun x y => q x y*S y)]
  simp only [← Finset.sum_mul]
  ring
lemma uniform_additive (m : Finset V → ℝ) (b : ℝ) (S : V → ℝ)
    (hL : ∀ x y, x≠y → weightedOverlap m x y=b+S x+S y) (hn : 2≤Fintype.card V) :
    weightedIntegral m (pairCell Finset.univ)=b+2*(∑ x, prob Finset.univ x*S x) := by
  have hsum : (∑ x : V, ∑ y : V, pairProb Finset.univ x y)=1 := by
    simp_rw [sum_pairProb Finset.univ (by simpa using hn)]
    exact sum_prob Finset.univ (Finset.card_pos.mp (by simpa using (show 0<Fintype.card V by omega)))
  have hh := weighted_additive m b S hL (pairProb Finset.univ) (by intro x; simp [pairProb]) hsum
  change weightedIntegral m (fun C => ∑ x ∈ C, ∑ y ∈ C, pairProb Finset.univ x y) = _
  rw [hh]
  simp_rw [pairProb_symm Finset.univ _ _,sum_pairProb Finset.univ (by simpa using hn)]
  simp only [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma point_potential_lower (m : Finset P → ℝ) (b : ℝ) (S : P → ℝ)
    (hm : ∀ C : Finset P, (0 : ℝ) ≤ m C) (hL : ∀ x y, x≠y → weightedOverlap m x y=b+S x+S y)
    (hn : 3≤Fintype.card P) (x : P) :
    (∑ y, prob Finset.univ y*S y)-2*weightedIntegral m (pairCell Finset.univ)≤S x := by
  let n : ℝ := Fintype.card P
  have hn3 : 3≤n := by dsimp [n]; exact_mod_cast hn
  have hn0 : n≠0 := by linarith
  let A : ℝ := (∑ y, prob Finset.univ y*S y)
  let W : ℝ := weightedIntegral m (pairCell Finset.univ)
  have hW : 0≤W := Finset.sum_nonneg (fun C _ => mul_nonneg (hm C) (pairCell_nonneg _ _))
  have hu : W=b+2*A := uniform_additive m b S hL (by omega)
  have hs : (∑ y, S y)=n*A := by
    dsimp [A,prob,n]
    simp only [Finset.mem_univ,ite_true]
    rw [← Finset.mul_sum]
    have hn0' : (Fintype.card P : ℝ) ≠ 0 := hn0
    field_simp
  have hnn : 0 ≤ ∑ y ∈ Finset.univ.erase x, (b+S x+S y) := by
    apply Finset.sum_nonneg
    intro y hy
    rw [← hL x y (Finset.ne_of_mem_erase hy).symm]
    exact Finset.sum_nonneg (fun C _ => mul_nonneg (hm C) (by dsimp; split_ifs <;> norm_num))
  have hsx : (∑ y ∈ Finset.univ.erase x, S y)=(∑ y, S y)-S x := by
    exact eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ S (Finset.mem_univ x))
  have hcount : ((Finset.univ.erase x).card:ℝ)=n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Nat.cast_sub (by omega),Nat.cast_one]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcount,hsx,hs] at hnn
  change A-2*W≤S x
  nlinarith [mul_nonneg (by linarith : 0≤n-3) hW]
end
end OAI.WeakPinned.Variance
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
def meanPotential := ∑ x, prob univ x * m.potential x
def scale : ℝ := 1 + m.W₂ + m.meanPotential
theorem weighted_identity (x y : m.Q) (h : x ≠ y) :
    weightedOverlap m.weight x y = m.offset + m.potential x + m.potential y := by
  simpa only [weightedOverlap,weightedIntegral,mul_ite,mul_one,mul_zero,Overlap.kernel]
    using m.arithmetic_overlap x y h
theorem normalization : m.W₂ = m.offset + 2*m.meanPotential :=
  uniform_additive _ _ _ m.weighted_identity ((show 2 ≤ 256 by decide).trans m.population)
theorem identity (x y : m.Q) (h : x ≠ y) :
    weightedOverlap m.weight x y =
      m.W₂ - 2*m.meanPotential + m.potential x + m.potential y := by
  rw [m.weighted_identity x y h,m.normalization]
  ring
theorem point_lower (x : m.Q) : m.meanPotential - 2*m.W₂ ≤ m.potential x :=
  point_potential_lower _ _ _ m.weight_nonneg m.weighted_identity
    ((show 3 ≤ 256 by decide).trans m.population) x
theorem w_nonneg : 0 ≤ m.W₂ :=
  sum_nonneg fun C _ => mul_nonneg (m.weight_nonneg C) (pairCell_nonneg _ _)
theorem mean_nonneg : 0 ≤ m.meanPotential := by
  apply sum_nonneg
  intro x _
  exact mul_nonneg (by simp [prob]) (m.potential_nonneg x)
theorem scale_pos : 0 < m.scale := by
  unfold scale
  linarith [m.w_nonneg, m.mean_nonneg]
theorem dominated_overlap (p : m.Q → m.Q → ℝ) (M : ℝ)
    (hd : ∀ x, p x x = 0) (h1 : (∑ x, ∑ y, p x y) = 1)
    (hm : ∀ x, (∑ y, p x y) + (∑ y, p y x) ≤ M * prob univ x) :
    weightedIntegral m.weight (fun C => ∑ x ∈ C, ∑ y ∈ C, p x y) ≤
      m.W₂ + (M-2) * m.meanPotential := by
  rw [weighted_additive _ _ _ m.weighted_identity p hd h1,m.normalization]
  have he : (∑ x, ((∑ y, p x y) + (∑ y, p y x)) * m.potential x) ≤
      M * m.meanPotential := by
    rw [meanPotential, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm x) (m.potential_nonneg x)
  linarith
end
end Erdos1087.Model
end

-- Erdos1087.RowError
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℝ}
variable (p : Law (univ : Finset V) s)
def coupled (x y : V) : ℝ :=
  if x = y then 0 else p.w x * p.w y / pairsWeight p.w univ
theorem coupled_symm (x y : V) : p.coupled x y = p.coupled y x := by
  unfold coupled
  by_cases h : x = y
  · subst y; rfl
  simp [h, Ne.symm h, mul_comm]
theorem coupled_square (C : Finset V) :
    (∑ x ∈ C, ∑ y ∈ C, p.coupled x y) = p.distinctMass C := by
  rw [distinctMass,univ_inter,pairsWeight,sum_div]
  have he : C.offDiag = (C ×ˢ C).filter (fun q => q.1 ≠ q.2) := by
    ext q
    simp [and_assoc]
  simp only [he, sum_filter, sum_product, coupled, ne_eq,ite_not]
theorem coupled_total (hs : s ≤ 1 / 2) : ∑ x, ∑ y, p.coupled x y = 1 := by
  have hd : 0 < pairsWeight p.w univ := by linarith [p.denom.1]
  rw [p.coupled_square,distinctMass,inter_self,div_self hd.ne']
theorem coupled_row (x : V) :
    (∑ y, p.coupled x y) = p.w x * (1 - p.w x) / pairsWeight p.w univ := by
  have he : (∑ y ∈ univ.erase x, p.w y) = 1 - p.w x := by
    rw [sum_erase_eq_sub (mem_univ x),p.total]
  rw [← he,mul_sum,sum_div,← add_sum_erase _ _ (mem_univ x)]
  simp only [coupled,ite_true,zero_add]
  exact sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy).symm
theorem row_error (hs : s ≤ 1/2) (x : V) :
    |(∑ y, p.coupled x y) - p.w x| ≤ 2*s*p.w x := by
  obtain ⟨hl,hu⟩ := p.denom
  have hd : 0 < pairsWeight p.w univ := by linarith
  have hh : 1/2 ≤ pairsWeight p.w univ := by linarith
  have hx := p.low x (mem_univ x)
  have hx' := p.high x (mem_univ x)
  have hs0 := hx.trans hx'
  rw [p.coupled_row,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hd]
    calc
      _ ≤ (- (2*s*p.w x) + p.w x) * 1 := by
        exact mul_le_mul_of_nonneg_left hu (by nlinarith)
      _ ≤ _ := by nlinarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left hl hx,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*s*p.w x by positivity),sq_nonneg (p.w x)]
theorem conditioning_error (hs : s ≤ 1/2) (w : Finset V → ℝ)
    (k : ℝ) (S : V → ℝ) (hs0 : ∀ x, 0 ≤ S x)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y) :
    |weightedIntegral w p.distinctMass - (k + 2 * ∑ x, p.w x * S x)| ≤
      4 * s * ∑ x, p.w x * S x := by
  have hh := weighted_additive w k S he p.coupled (by intro x; simp [coupled])
    (p.coupled_total hs)
  simp_rw [p.coupled_square] at hh
  rw [hh,add_sub_add_left_eq_sub,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have hcol : ∑ y, p.coupled y x = ∑ y, p.coupled x y :=
    sum_congr rfl (fun y _ => p.coupled_symm y x)
  rw [hcol]
  generalize hrow : (∑ y, p.coupled x y) = z
  have herr := p.row_error hs x
  rw [hrow,abs_le] at herr
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right herr.1 (hs0 x)]
  · linarith [mul_le_mul_of_nonneg_right herr.2 (hs0 x)]
end
end Erdos1087.Law
end

-- Erdos1087.Signed
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℝ}
variable (p q : Law (univ : Finset V) s)
def discr (C : Finset V) : ℝ :=
  p.distinctMass C + q.distinctMass C - 2 * p.mass C * q.mass C
theorem cross_integral (w : Finset V → ℝ) (k : ℝ) (S : V → ℝ)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y)
    (hd : ∀ x, p.w x * q.w x = 0) :
    weightedIntegral w (fun C => p.mass C * q.mass C) =
    k + (∑ x, p.w x * S x) + ∑ x, q.w x * S x := by
  have hsum : (∑ x, ∑ y, p.w x * q.w y) = 1 := by
    simp only [← mul_sum, q.total, mul_one, p.total]
  have ht := weighted_additive w k S he (fun x y => p.w x * q.w y) hd hsum
  have hf : (fun C => p.mass C * q.mass C) =
      (fun C => ∑ x ∈ C, ∑ y ∈ C, p.w x * q.w y) := by
    funext C
    simp only [mass,univ_inter, ← mul_sum,← sum_mul]
  rw [hf,ht]
  simp only [← mul_sum,← sum_mul,p.total,q.total,mul_one,one_mul,add_mul,sum_add_distrib,add_assoc]
theorem signed_comparison (hs : s ≤ 1/2)
    (w : Finset V → ℝ) (k : ℝ) (S : V → ℝ) (hs0 : ∀ x, 0 ≤ S x)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y)
    (hd : ∀ x, p.w x * q.w x = 0) :
    |weightedIntegral w (p.discr q)| ≤
      4 * s * ((∑ x, p.w x * S x) + ∑ x, q.w x * S x) := by
  have ht : weightedIntegral w (p.discr q) =
      weightedIntegral w p.distinctMass + weightedIntegral w q.distinctMass -
      2 * weightedIntegral w (fun C => p.mass C * q.mass C) := by
    simp only [weightedIntegral,mul_sum,← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun C _ => by unfold discr; ring
  rw [ht,p.cross_integral q w k S he hd,abs_le]
  have hp := abs_le.mp (p.conditioning_error hs w k S hs0 he)
  have hq := abs_le.mp (q.conditioning_error hs w k S hs0 he)
  constructor <;> linarith
theorem absolute_comparison (hs : s ≤ 1/2)
    (w : Finset V → ℝ) (k : ℝ) (S : V → ℝ) (hs0 : ∀ x, 0 ≤ S x)
    (he : ∀ x y, x ≠ y → weightedOverlap w x y = k + S x + S y)
    (hd : ∀ x, p.w x * q.w x = 0) :
    weightedIntegral w (fun C => |p.discr q C|) ≤
      4 * s * ((∑ x, p.w x * S x) + ∑ x, q.w x * S x) +
        2 * weightedIntegral w (fun C => negPart (p.mass C) (q.mass C)
          (p.distinctMass C) (q.distinctMass C)) := by
  have ht : weightedIntegral w (fun C => |p.discr q C|) =
      weightedIntegral w (p.discr q) + 2 * weightedIntegral w
        (fun C => negPart (p.mass C) (q.mass C) (p.distinctMass C) (q.distinctMass C)) := by
    simp only [weightedIntegral,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    rw [mul_left_comm 2, ← mul_add]
    apply congrArg (w C * ·)
    unfold discr negPart
    rw [abs_eq_max_neg]
    rcases le_total (2*p.mass C*q.mass C-p.distinctMass C-q.distinctMass C) 0 with h | h
    · rw [max_eq_right h,max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h,max_eq_right (by linarith)]
      ring
  rw [ht]
  exact add_le_add_left ((le_abs_self _).trans (p.signed_comparison q hs w k S hs0 he hd)) _
end
end Erdos1087.Law
end

-- Erdos1087.AxisFamily
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
omit [Fintype V] in
lemma prob_pos (B : Finset V) (x : V) : 0 ≤ prob B x := by
  unfold prob
  split <;> positivity
def decay (N : ℕ) (d : ℝ) : ℝ := (N:ℝ)^(-d)
lemma decay_pos {N : ℕ} (hn : 0 < N) (d : ℝ) : 0 < decay N d := by
  unfold decay
  positivity
lemma reciprocal_card {N k : ℕ} {d : ℝ} (hn : 0 < N) (h : (N:ℝ)^d ≤ k) :
    1 / (k:ℝ) ≤ decay N d := by
  rw [decay, Real.rpow_neg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) h |>.trans_eq (by rw [one_div])
def prodLaw (w : I → ℝ) (a b : I → V → ℝ) (x y : V) : ℝ :=
  ∑ i, w i * (a i x * b i y)
omit [DecidableEq V] in
lemma prodLaw_total (w : I → ℝ) (a b : I → V → ℝ)
    (hw : ∑ i, w i = 1) (ha : ∀ i, ∑ x, a i x = 1) (hb : ∀ i, ∑ y, b i y = 1) :
    ∑ x, ∑ y, prodLaw w a b x y = 1 := by
  have hrow (x : V) : ∑ y, prodLaw w a b x y = ∑ i, w i * a i x := by
    unfold prodLaw
    rw [sum_comm]
    simp only [← mul_sum,hb,mul_one]
  simp_rw [hrow]
  rw [sum_comm]
  simp only [← mul_sum,ha,mul_one,hw]
omit [DecidableEq V] in
lemma prodLaw_eval (w : I → ℝ) (a b : I → V → ℝ) (f : V → V → ℝ) :
    ∑ x, ∑ y, prodLaw w a b x y * f x y =
    ∑ i, w i * (∑ x, ∑ y, a i x * b i y * f x y) := by
  simp only [prodLaw, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s:=univ (α:=I))]
  exact sum_congr rfl fun x _ => sum_comm
omit [Fintype V] [DecidableEq V] in
lemma prodLaw_box (w : I → ℝ) (a b : I → V → ℝ) (C D : Finset V) :
    box (prodLaw w a b) C D = ∑ i, w i * ((∑ x ∈ C, a i x) * ∑ y ∈ D, b i y) := by
  unfold box prodLaw
  have he (x : V) : (∑ y ∈ D, ∑ i, w i * (a i x * b i y)) =
      ∑ i, w i * (a i x * (∑ y ∈ D, b i y)) := by
    rw [sum_comm]
    simp only [← mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul]
structure AxisFamily (V I : Type*) [Fintype I] [DecidableEq V] where
  w : I → ℝ
  L : I → Finset V
  R : I → Finset V
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  L2 : ∀ i, 2 ≤ #(L i)
  R2 : ∀ i, 2 ≤ #(R i)
  sep : ∀ i, Disjoint (L i) (R i)
end
end Erdos1087
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)
def joint : V → V → ℝ := prodLaw A.w (fun i => prob (A.L i)) (fun i => prob (A.R i))
def sym (x y : V) : ℝ := (A.joint x y + A.joint y x) / 2
lemma left_sum (i : I) : ∑ x, prob (A.L i) x = 1 :=
  sum_prob _ (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (A.L2 i)))
lemma right_sum (i : I) : ∑ x, prob (A.R i) x = 1 :=
  sum_prob _ (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (A.R2 i)))
omit [Fintype V] in
lemma joint_nn (x y : V) : 0 ≤ A.joint x y :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (mul_nonneg (prob_pos ..) (prob_pos ..))
omit [Fintype V] in
lemma joint_diag (x : V) : A.joint x x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hx : x ∈ A.L i
  · have hr := disjoint_left.mp (A.sep i) hx
    simp [prob,hr]
  · simp [prob,hx]
lemma joint_total : ∑ x, ∑ y, A.joint x y = 1 :=
  prodLaw_total _ _ _ A.total A.left_sum A.right_sum
omit [Fintype V] in
lemma joint_box (C D : Finset V) : box A.joint C D =
    ∑ i, A.w i * (cellProb (A.L i) C * cellProb (A.R i) D) := by
  rw [joint,prodLaw_box]
  simp only [sum_prob_cell]
lemma marginals (x : V) : (∑ y, A.joint x y) + (∑ y, A.joint y x) =
    ∑ i, A.w i * (prob (A.L i) x + prob (A.R i) x) := by
  unfold joint prodLaw
  rw [sum_comm, sum_comm (s := univ (α:=V))]
  simp only [← mul_sum, ← sum_mul, A.left_sum,A.right_sum,one_mul,mul_one,mul_add,sum_add_distrib]
omit [Fintype V] in
lemma sym_box (C D : Finset V) :
    box A.sym C D = (box A.joint C D + box A.joint D C) / 2 := by
  simp only [box,sym,← sum_div,sum_add_distrib]
  rw [sum_comm (s:=D)]
structure Regular (d M : ℝ) : Prop where
  size : 2 ≤ Fintype.card V
  pos : 0 < d
  small : d ≤ 1
  bound : 1 ≤ M
  left : ∀ i, (Fintype.card V : ℝ)^d ≤ #(A.L i)
  right : ∀ i, (Fintype.card V : ℝ)^d ≤ #(A.R i)
  marg : ∀ x, (∑ y, A.joint x y) + (∑ y, A.joint y x) ≤ M * prob univ x
  sq : ∀ C, box A.joint C C ≤ M * dens C ^ (1+d)
  cut : ∀ C : Finset V, 2 * #C ≤ Fintype.card V →
    dens C ≤ M * (box A.joint C Cᶜ + box A.joint Cᶜ C)
end
end Erdos1087.AxisFamily
end

-- Erdos1087.AxisWalk
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)
variable {d M : ℝ}
lemma sym_row (x : V) :
    row A.sym x = ((∑ y, A.joint x y) + (∑ y, A.joint y x)) / 2 := by
  simp only [row,sym,← sum_div,sum_add_distrib]
lemma sym_total : ∑ x, row A.sym x = 1 := by
  simp only [A.sym_row,← sum_div,sum_add_distrib,A.joint_total]
  rw [sum_comm,A.joint_total]
  norm_num
lemma sym_lower (h : A.Regular d M) (x : V) :
    1 / (Fintype.card V : ℝ) ≤ 2*M * row A.sym x := by
  have hs := h.cut {x} (by simpa using h.size)
  have h1 : box A.joint {x} {x}ᶜ ≤ ∑ y, A.joint x y := by
    rw [box,sum_singleton]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => A.joint_nn _ _
  have h2 : box A.joint {x}ᶜ {x} ≤ ∑ y, A.joint y x := by
    simp only [box,sum_singleton]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => A.joint_nn _ _
  rw [dens,card_singleton,Nat.cast_one] at hs
  rw [A.sym_row]
  refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (show 0 ≤ M by linarith [h.bound])).trans ?_)
  exact le_of_eq (by ring)
lemma sym_upper (h : A.Regular d M) (x : V) :
    row A.sym x ≤ 2*M / Fintype.card V := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have ht := h.marg x
  simp only [prob,mem_univ,ite_true,card_univ,mul_one_div] at ht
  rw [A.sym_row,mul_div_assoc]
  linarith [show (0:ℝ) ≤ M / Fintype.card V by positivity]
lemma sym_expansion (h : A.Regular d M) (S : Finset V) :
    dens S * (1 - dens S) ≤ 2*M * box A.sym S Sᶜ := by
  have hp : 0 < Fintype.card V := lt_of_lt_of_le (by decide : 0 < 2) h.size
  let _ := Fintype.card_pos_iff.mp hp
  have hlo := dens_nonneg S
  have hhi := dens_le_one S
  rw [A.sym_box]
  by_cases hs : 2 * #S ≤ Fintype.card V
  · nlinarith [h.cut S hs]
  have hs' : 2 * #(Sᶜ) ≤ Fintype.card V := by rw [card_compl]; omega
  have hh := h.cut Sᶜ hs'
  rw [compl_compl,dens_compl] at hh
  nlinarith [sq_nonneg (1-dens S)]
def walk (h : A.Regular d M) : Walk V d (2*M) where
  joint := A.sym
  nonneg x y := div_nonneg (add_nonneg (A.joint_nn x y) (A.joint_nn y x)) (by norm_num)
  symm x y := by rw [sym,sym,add_comm]
  total := A.sym_total
  lower := A.sym_lower h
  upper := A.sym_upper h
  sparse C := by
    rw [A.sym_box]
    have hm : 0 ≤ M := by linarith [h.bound]
    linarith [h.sq C, mul_nonneg hm (Real.rpow_nonneg (dens_nonneg C) (1+d))]
  expansion := A.sym_expansion h
  dpos := h.pos
  dsmall := h.small
  Mbig := by linarith [h.bound]
lemma walk_box (h : A.Regular d M) (C : Finset V) :
    box (A.walk h).joint C C = box A.joint C C := by
  change box A.sym _ _ = _
  rw [A.sym_box]; ring
lemma joint_form (g f : V → ℝ) :
    (∑ x, ∑ y, A.joint x y * g x * (f x - f y)) =
    ∑ i, A.w i * ∑ x, ∑ y, prob (A.L i) x * prob (A.R i) y * (g x * (f x - f y)) := by
  simp_rw [mul_assoc (A.joint _ _) (g _) _]
  exact prodLaw_eval A.w (fun i => prob (A.L i)) (fun i => prob (A.R i))
    (fun x y => g x * (f x - f y))
lemma swapped_form (g f : V → ℝ) :
    (∑ x, ∑ y, A.joint y x * g x * (f x - f y)) =
    ∑ i, A.w i * ∑ x, ∑ y, prob (A.R i) x * prob (A.L i) y * (g x * (f x - f y)) := by
  have he (x y : V) :
      A.joint y x = prodLaw A.w (fun i => prob (A.R i)) (fun i => prob (A.L i)) x y :=
    sum_congr rfl fun i _ => by rw [mul_comm (prob (A.L i) y)]
  simp_rw [mul_assoc (A.joint _ _) (g _) _,he]
  exact prodLaw_eval A.w (fun i => prob (A.R i)) (fun i => prob (A.L i))
    (fun x y => g x * (f x - f y))
lemma side_test (L R C : Finset V) (hR : ∑ y, prob R y = 1) (g : V → ℝ) :
    (∑ x, ∑ y, prob L x * prob R y * (g x * (bit C x - bit C y))) =
      testValue L C g (cellProb R C) := by
  have hin (x : V) :
      (∑ y, prob L x * prob R y * (g x * (bit C x - bit C y))) =
      (prob L x * (g x * bit C x)) - prob L x * g x * cellProb R C := by
    calc
      _ = ∑ y, ((prob L x * (g x * bit C x)) * prob R y -
              (prob L x * g x) * (prob R y * bit C y)) :=
          sum_congr rfl fun y _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum,hR,mul_one,← mul_sum,sum_bit,sum_prob_cell]
  have hprob (f : V → ℝ) : (∑ x, prob L x * f x) = (∑ x ∈ L, f x) / #L := by
    simp only [prob,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,div_eq_mul_inv]
    ring
  simp_rw [hin]
  rw [sum_sub_distrib,← sum_mul,hprob (fun x => g x * bit C x),hprob g,testValue]
  simp only [bit,mul_ite,mul_one,mul_zero,sum_ite_mem]
  ring
lemma walk_form (h : A.Regular d M) (C : Finset V) (g : V → ℝ) :
    (A.walk h).form g (bit C) =
      ((∑ i, A.w i * testValue (A.L i) C g (cellProb (A.R i) C)) +
       (∑ i, A.w i * testValue (A.R i) C g (cellProb (A.L i) C))) / 2 := by
  have h1 := A.joint_form g (bit C)
  have h2 := A.swapped_form g (bit C)
  simp_rw [fun i => side_test (A.L i) (A.R i) C (A.right_sum i) g] at h1
  simp_rw [fun i => side_test (A.R i) (A.L i) C (A.left_sum i) g] at h2
  rw [← h1,← h2,Walk.form]
  simp only [← sum_add_distrib,sum_div]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    change (A.joint x y + A.joint y x) / 2 * g x * (bit C x - bit C y) = _
    ring
end
end Erdos1087.AxisFamily
end

-- Erdos1087.AxisTilt
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {d M : ℝ}
def cap (N : ℕ) (d : ℝ) := 3 * decay N d
def lawOf {s : ℝ} {B : Finset V} (w : V → ℝ)
    (hl : ∀ x ∈ B, 0 ≤ w x) (ht : ∑ x ∈ B, w x = 1)
    (hh : ∀ x ∈ B, w x ≤ s) (hs : 0 ≤ s) : Law (univ : Finset V) s where
  w x := if x ∈ B then w x else 0
  low x _ := by split; exact hl x (by assumption); exact le_rfl
  high x _ := by split; exact hh x (by assumption); exact hs
  total := by rw [sum_ite_mem,univ_inter,ht]
lemma Law.full_mass {s : ℝ} (p : Law (univ : Finset V) s) (C : Finset V) :
    p.mass C = ∑ x ∈ C, p.w x := by simp [Law.mass]
structure Factor (B : Finset V) (d : ℝ) where
  p : Law (univ : Finset V) (cap (Fintype.card V) d)
  dom : ∀ x, p.w x ≤ 3 * prob B x
namespace Factor
variable {B : Finset V} (h2 : 2 ≤ #B) (hB : (Fintype.card V : ℝ)^d ≤ #B)
include h2 hB
omit [DecidableEq V] in
lemma reciprocal : 1 / (#B:ℝ) ≤ decay (Fintype.card V) d :=
  reciprocal_card (lt_of_lt_of_le (by omega : 0 < #B) (card_le_univ _)) hB
def plain : Factor B d where
  p := {
    w := prob B
    low := fun x _ => prob_pos B x
    total := sum_prob _ (card_pos.mp (by omega))
    high := by
      intro x _
      have hh := reciprocal h2 hB
      unfold cap prob
      split <;> linarith [show (0:ℝ) ≤ 1 / #B by positivity] }
  dom x := by linarith [prob_pos B x]
def tilt {g : V → ℝ}
    (hg : ∀ x, |g x| ≤ 1) : Factor B d :=
  let p := tiltedLaw (B:=B) (fun x _ => hg x) (show 0 < #B by omega) le_rfl
  have hr : 3 / (#B:ℝ) ≤ cap (Fintype.card V) d := by
    unfold cap
    have h := reciprocal h2 hB
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hs : 0 ≤ cap (Fintype.card V) d := le_trans (by positivity) hr
  { p := lawOf p.w p.low p.total (fun x hx => (p.high x hx).trans hr) hs
    dom := by
      intro x
      simp only [lawOf,prob]
      split
      · rename_i hx
        simpa only [mul_one_div] using p.high x hx
      · simp }
lemma plain_mass (C : Finset V) : (plain h2 hB).p.mass C = cellProb B C := by
  rw [Law.full_mass]
  exact sum_prob_cell B C
lemma tilt_mass {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1) (C : Finset V) :
    (tilt h2 hB hg).p.mass C =
      (tiltedLaw (B:=B) (fun x _ => hg x) (show 0 < #B by omega) le_rfl).mass C := by
  simp only [tilt,lawOf,Law.mass,inter_univ,sum_ite_mem,inter_comm]
end Factor
end
end Erdos1087
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)
structure Tilt (d : ℝ) where
  left : ∀ i, Factor (A.L i) d
  right : ∀ i, Factor (A.R i) d
variable {d M : ℝ} (h : A.Regular d M)
def neutral (h : A.Regular d M) : A.Tilt d :=
  ⟨fun i => Factor.plain (A.L2 i) (h.left i),fun i => Factor.plain (A.R2 i) (h.right i)⟩
def tiltLeft (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1) : A.Tilt d :=
  ⟨fun i => Factor.tilt (A.L2 i) (h.left i) hg,(A.neutral h).right⟩
def tiltRight (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1) : A.Tilt d :=
  ⟨(A.neutral h).left,fun i => Factor.tilt (A.R2 i) (h.right i) hg⟩
end
end Erdos1087.AxisFamily
end

-- Erdos1087.TiltMass
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)
abbrev p (i : I) := (T.left i).p
abbrev q (i : I) := (T.right i).p
abbrev u (i : I) := (T.p i).mass
abbrev v (i : I) := (T.q i).mass
abbrev D (i : I) := (T.p i).distinctMass
abbrev E (i : I) := (T.q i).distinctMass
def joint : V → V → ℝ := prodLaw A.w (fun i => (T.p i).w) (fun i => (T.q i).w)
def variance (C : Finset V) := ∑ i, A.w i * (T.u i C - T.v i C)^2
def absR (C : Finset V) := ∑ i, A.w i * |(T.p i).discr (T.q i) C|
def negR (C : Finset V) := ∑ i, A.w i * negPart (T.u i C) (T.v i C) (T.D i C) (T.E i C)
def same (C : Finset V) := ∑ i, A.w i * (T.D i C + T.E i C)
def single (x : V) := ∑ i, A.w i * ((T.p i).w x + (T.q i).w x)
lemma p0 (i : I) (x : V) : 0 ≤ (T.p i).w x := (T.p i).low x (mem_univ _)
lemma q0 (i : I) (x : V) : 0 ≤ (T.q i).w x := (T.q i).low x (mem_univ _)
lemma u0 (i : I) (C : Finset V) : 0 ≤ T.u i C := ((T.p i).mass_range C).1
lemma v0 (i : I) (C : Finset V) : 0 ≤ T.v i C := ((T.q i).mass_range C).1
lemma sep (i : I) (x : V) : (T.p i).w x * (T.q i).w x = 0 := by
  by_cases hx : x ∈ A.L i
  · have hr := (T.right i).dom x
    have hne := disjoint_left.mp (A.sep i) hx
    simp only [prob,hne,ite_false,mul_zero] at hr
    rw [le_antisymm hr (T.q0 i x),mul_zero]
  · have hl := (T.left i).dom x
    simp only [prob,hx,ite_false,mul_zero] at hl
    rw [le_antisymm hl (T.p0 i x),zero_mul]
lemma joint_nn (x y : V) : 0 ≤ T.joint x y :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (mul_nonneg (T.p0 _ _) (T.q0 _ _))
lemma diag (x : V) : T.joint x x = 0 := by
  unfold joint prodLaw
  simp only [T.sep,mul_zero,sum_const_zero]
lemma total : ∑ x, ∑ y, T.joint x y = 1 :=
  prodLaw_total _ _ _ A.total (fun i => (T.p i).total) (fun i => (T.q i).total)
lemma box_eq (C : Finset V) :
    box T.joint C C = ∑ i, A.w i * (T.u i C * T.v i C) := by
  rw [joint, prodLaw_box]
  simp only [u,v,Law.full_mass]
lemma dominated (x y : V) : T.joint x y ≤ 9 * A.joint x y := by
  unfold joint AxisFamily.joint prodLaw
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (9:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  refine le_trans (mul_le_mul ((T.left i).dom x) ((T.right i).dom y) (T.q0 i y)
    (mul_nonneg (by norm_num) (prob_pos _ _))) ?_
  exact le_of_eq (by ring)
lemma marginal (h : A.Regular d M) (x : V) : T.single x ≤ 3*M*prob univ x := by
  have hh := h.marg x
  rw [A.marginals] at hh
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (3:ℝ),mul_add 3]
  exact mul_le_mul_of_nonneg_left (add_le_add ((T.left i).dom x) ((T.right i).dom x)) (A.nn i)
lemma marginal_eq (x : V) :
    (∑ y, T.joint x y) + (∑ y, T.joint y x) = T.single x := by
  unfold joint prodLaw single
  rw [sum_comm, sum_comm (s := univ (α:=V))]
  simp only [← mul_sum, ← sum_mul, Law.total,one_mul,mul_one,mul_add,sum_add_distrib]
lemma cell_marginal (h : A.Regular d M) (C : Finset V) :
    (∑ i, A.w i * (T.u i C + T.v i C)) ≤ 3*M*dens C := by
  have hx := sum_le_sum (s := C) fun x _ => T.marginal h x
  rw [← mul_sum,sum_prob_cell,cellProb,univ_inter,card_univ] at hx
  unfold single at hx
  rw [sum_comm] at hx
  simp only [← mul_sum,sum_add_distrib] at hx
  simpa only [u,v,Law.full_mass,dens] using hx
lemma square_bound (h : A.Regular d M) (C : Finset V) :
    box T.joint C C ≤ 9 * M * dens C ^ (1+d) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sq C) (by norm_num : (0:ℝ) ≤ 9))
  simp only [box,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => T.dominated x y
end
end Erdos1087.AxisFamily.Tilt
end

-- Erdos1087.TiltTest
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] (A : AxisFamily V I)
variable {d M : ℝ} (h : A.Regular d M)
lemma neutral_pair (h : A.Regular d M) (i : I) (C : Finset V) :
    (A.neutral h).u i C = cellProb (A.L i) C ∧
    (A.neutral h).v i C = cellProb (A.R i) C :=
  ⟨Factor.plain_mass (A.L2 i) (h.left i) C,Factor.plain_mass (A.R2 i) (h.right i) C⟩
lemma neutral_joint (h : A.Regular d M) : (A.neutral h).joint = A.joint := rfl
lemma test_left (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (C : Finset V) :
    (∑ i, A.w i * testValue (A.L i) C g (cellProb (A.R i) C))^2 ≤
      18 * (A.tiltLeft h hg).variance C + 8 * (A.neutral h).variance C := by
  have he := weighted_square univ A.w (fun i => testValue (A.L i) C g (cellProb (A.R i) C))
    (fun i _ => A.nn i)
  rw [A.total,one_mul] at he
  refine he.trans ?_
  unfold Tilt.variance
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := tilt_test (B:=A.L i) (fun x _ => hg x) (show 0 < #(A.L i) from
    lt_of_lt_of_le (by decide : 0 < 2) (A.L2 i)) le_rfl C (cellProb (A.R i) C)
  rw [mul_left_comm (18:ℝ),mul_left_comm (8:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  have ha : (A.tiltLeft h hg).u i C = _ := Factor.tilt_mass (A.L2 i) (h.left i) hg C
  have hb : (A.tiltLeft h hg).v i C = _ := (A.neutral_pair h i C).2
  rw [ha,hb,(A.neutral_pair h i C).1,(A.neutral_pair h i C).2]
  exact ht
lemma test_right (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (C : Finset V) :
    (∑ i, A.w i * testValue (A.R i) C g (cellProb (A.L i) C))^2 ≤
      18 * (A.tiltRight h hg).variance C + 8 * (A.neutral h).variance C := by
  have he := weighted_square univ A.w (fun i => testValue (A.R i) C g (cellProb (A.L i) C))
    (fun i _ => A.nn i)
  rw [A.total,one_mul] at he
  refine he.trans ?_
  unfold Tilt.variance
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := tilt_test (B:=A.R i) (fun x _ => hg x) (show 0 < #(A.R i) from
    lt_of_lt_of_le (by decide : 0 < 2) (A.R2 i)) le_rfl C (cellProb (A.L i) C)
  rw [mul_left_comm (18:ℝ),mul_left_comm (8:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  have ha : (A.tiltRight h hg).v i C = _ := Factor.tilt_mass (A.R2 i) (h.right i) hg C
  have hb : (A.tiltRight h hg).u i C = _ := (A.neutral_pair h i C).1
  rw [ha,hb,(A.neutral_pair h i C).1,(A.neutral_pair h i C).2]
  refine ht.trans (le_of_eq ?_)
  unfold fraction cellProb
  ring
lemma point_test (h : A.Regular d M) {g : V → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (C : Finset V) :
    (A.walk h).form g (bit C) ^ 2 ≤ 9 * ((A.tiltLeft h hg).variance C +
      (A.tiltRight h hg).variance C) + 8 * (A.neutral h).variance C := by
  rw [A.walk_form]
  have hs (x y : ℝ) : ((x+y)/2)^2 ≤ (x^2 + y^2)/2 := by nlinarith [sq_nonneg (x-y)]
  refine (hs _ _).trans ?_
  linarith [A.test_left h hg C,A.test_right h hg C]
theorem tests (h : A.Regular d M) {γ : Finset V → ℝ} (hw : ∀ C, 0 ≤ γ C)
    {B e ε : ℝ} (hB : ∑ C, γ C ≤ B) (he : 0 ≤ e)
    (he' : B * (26 * ε) ≤ e^2)
    (hv : ∀ T : A.Tilt d, ∑ C, γ C * T.variance C ≤ ε) :
    (A.walk h).Tests γ e := by
  intro g hg
  let f C := (A.walk h).form g (bit C)
  have hh : ∑ C, γ C * (f C)^2 ≤ 26*ε := by
    refine le_trans (sum_le_sum (s:=univ) fun C _ =>
      mul_le_mul_of_nonneg_left (A.point_test h hg C) (hw C)) ?_
    simp only [mul_add,mul_left_comm (γ _) (9:ℝ),mul_left_comm (γ _) (8:ℝ),
      sum_add_distrib,← mul_sum]
    linarith [hv (A.tiltLeft h hg),hv (A.tiltRight h hg),hv (A.neutral h)]
  have hs := weighted_square univ γ (fun C => |f C|) (fun C _ => hw C)
  simp only [sq_abs] at hs
  have hγ := sum_nonneg (s := univ) fun C _ => hw C
  exact le_of_sq_le_sq (hs.trans ((mul_le_mul hB hh
    (sum_nonneg fun C _ => mul_nonneg (hw C) (sq_nonneg _)) (hγ.trans hB)).trans he')) he
end
end Erdos1087.AxisFamily
end

-- Erdos1087.AxisMoment
noncomputable section
open Finset Filter
namespace Erdos1087
noncomputable section
theorem eventual_axis_transfer {d B K ω ε : ℝ} (M : ℝ)
    (hd : 0 < d) (hB : 0 < B) (hK : 0 ≤ K) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V I : Type*) [Fintype V] [DecidableEq V] [Fintype I]
        (A : AxisFamily V I) (_h : A.Regular d M) (γ : Finset V → ℝ), Fintype.card V = n →
        (∀ C, 0 ≤ γ C) → (∑ C, γ C) ≤ B →
        (∀ T : A.Tilt d, ∑ C, γ C * T.variance C ≤ K * decay n ω) →
        |∑ C, γ C * (box A.joint C C - (∑ x ∈ C, row A.sym x)^2)| < ε := by
  filter_upwards [eventual_walk_transfer (2*M) (Real.sqrt (B*(26*K))) hd hB
    (show 0 < ω/2 by positivity) hε] with n hn
  intro V I iV iD iI A h γ hcard hw hmass hvar
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by have := h.size; omega)
  have htest : B * (26 * (K * decay n ω)) ≤ (Real.sqrt (B*(26*K)) * (n:ℝ)^(-(ω/2)))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    push_cast
    rw [show -(ω/2)*2 = -ω by ring,decay]
    exact le_of_eq (by ring)
  have hh := hn V (A.walk h) γ hcard hw hmass (A.tests h hw hmass
    (by positivity) htest hvar)
  simp only [A.walk_box] at hh
  exact hh
end
end Erdos1087
end

-- Erdos1087.Average
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
def avg (f : Finset m.Q → ℝ) := weightedIntegral m.weight f / m.scale
lemma avg_add (f g : Finset m.Q → ℝ) :
    m.avg (fun C => f C + g C) = m.avg f + m.avg g := by
  simp only [avg,weightedIntegral,mul_add,sum_add_distrib,add_div]
lemma avg_sub (f g : Finset m.Q → ℝ) :
    m.avg (fun C => f C - g C) = m.avg f - m.avg g := by
  simp only [avg,weightedIntegral,mul_sub,sum_sub_distrib,sub_div]
lemma avg_mul (a : ℝ) (f : Finset m.Q → ℝ) :
    m.avg (fun C => a * f C) = a * m.avg f := by
  simp only [avg,weightedIntegral,mul_left_comm _ a,← mul_sum,mul_div_assoc]
lemma avg_mono {f g : Finset m.Q → ℝ} (h : ∀ C, 2 ≤ #C → f C ≤ g C) :
    m.avg f ≤ m.avg g := by
  apply div_le_div_of_nonneg_right _ m.scale_pos.le
  refine sum_le_sum fun C _ => ?_
  by_cases hc : 2 ≤ #C
  · exact mul_le_mul_of_nonneg_left (h C hc) (m.weight_nonneg C)
  simp [m.no_singleton C (by omega)]
lemma avg_nn {f : Finset m.Q → ℝ} (h : ∀ C, 0 ≤ f C) : 0 ≤ m.avg f :=
  div_nonneg (sum_nonneg fun C _ => mul_nonneg (m.weight_nonneg C) (h C)) m.scale_pos.le
lemma avg_pair : m.avg (pairCell univ) ≤ 1 :=
  (div_le_iff₀ m.scale_pos).mpr (show m.W₂ ≤ 1*m.scale by unfold scale; linarith [m.mean_nonneg])
lemma avg_dens_sq : m.avg (fun C => dens C ^ 2) ≤ 2 := by
  have h : m.avg (fun C => dens C ^ 2) ≤ m.avg (fun C => 2 * pairCell univ C) := by
    refine m.avg_mono fun C hc => ?_
    have ht := (uniform_pair_comparison C hc).1
    simp only [cellProb,univ_inter,card_univ] at ht
    unfold dens
    linarith
  rw [avg_mul] at h
  linarith [m.avg_pair]
lemma avg_large {τ : ℝ} (ht : 0 < τ) :
    m.avg (fun C => if τ ≤ dens C then dens C else 0) ≤ 2/τ := by
  rw [le_div_iff₀ ht,mul_comm,← m.avg_mul]
  refine le_trans (m.avg_mono (g := fun C => dens C ^ 2) fun C _ => ?_) m.avg_dens_sq
  split
  · rw [sq]
    exact mul_le_mul_of_nonneg_right ‹τ ≤ dens C› (dens_nonneg C)
  · rw [mul_zero]
    exact sq_nonneg _
lemma avg_const_large {τ : ℝ} (ht : 0 < τ) :
    m.avg (fun C => if τ ≤ dens C then 1 else 0) ≤ 2/τ^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm,← m.avg_mul]
  refine le_trans (m.avg_mono (g := fun C => dens C ^ 2) fun C _ => ?_) m.avg_dens_sq
  split
  · rw [mul_one]
    gcongr
  · rw [mul_zero]
    exact sq_nonneg _
lemma avg_joint (p : m.Q → m.Q → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hd : ∀ x, p x x = 0) (h1 : (∑ x, ∑ y, p x y) = 1)
    (hm : ∀ x, (∑ y, p x y) + (∑ y, p y x) ≤ M * prob univ x) :
    m.avg (fun C => box p C C) ≤ M := by
  apply (div_le_iff₀ m.scale_pos).mpr
  refine (m.dominated_overlap p M hd h1 hm).trans ?_
  unfold scale
  nlinarith [m.w_nonneg,m.mean_nonneg]
lemma avg_sum {J : Type*} [Fintype J] (f : J → Finset m.Q → ℝ) :
    m.avg (fun C => ∑ j, f j C) = ∑ j, m.avg (f j) := by
  simp only [avg,weightedIntegral,mul_sum,← sum_div]
  rw [sum_comm]
lemma avg_weighted {J : Type*} [Fintype J] (w : J → ℝ) (f : J → Finset m.Q → ℝ) :
    m.avg (fun C => ∑ j, w j * f j C) = ∑ j, w j * m.avg (f j) := by
  rw [m.avg_sum (fun j C => w j * f j C)]
  simp_rw [m.avg_mul]
lemma mean_le_scale : m.meanPotential ≤ m.scale := by
  unfold scale
  linarith [m.w_nonneg]
end
end Erdos1087.Model
end

