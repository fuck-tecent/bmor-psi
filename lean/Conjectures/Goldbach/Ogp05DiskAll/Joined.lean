import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.WalkMatrix
import Conjectures.Goldbach.Ogp05DiskAll.Actual

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral
open scoped Classical
noncomputable section

theorem walk_support (pairs : Finset (G × G)) (h : G) (weight : SignedStep → G → ℝ)
    (hs : ∀ t n, weight t n ≠ 0 → (t.tuple,t.padding) ∈ pairs)
    (n : G) (w : List SignedStep) (hn : scalarWalkProduct h weight n w ≠ 0) :
    ∀ t ∈ w, (t.tuple,t.padding) ∈ pairs := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
      rw [scalarWalkProduct, mul_ne_zero_iff] at hn
      intro t ht
      rcases List.mem_cons.mp ht with he | ht
      · exact he.symm ▸ hs a n hn.1
      exact ih _ hn.2 t ht

section

variable {D V : Type} [DecidableEq D] [Fintype D] [Fintype V]
    (embed : V → D × G) (Q : Finset G) (tuple : D → G) (h : G)
    (gate : D → G → G → Prop) (pairs : Finset (G × G))
    (weight : SignedStep → G → ℝ)
    (hf : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (hs : ∀ t n, weight t n ≠ 0 → (t.tuple,t.padding) ∈ pairs)

def walkMean (X : ℝ) (b : G) (w : List SignedStep) : ℝ :=
  |uniformAverage fun x : GaussDisk.disk X => scalarWalkProduct h weight (x.val+b) w|

def translatedWeight (t : G) :=
  physicalShiftWeight Q tuple h gate (fun e n => weight e (n+t))

include hf hs in
theorem joinedMoment_catalog (X : ℝ) (k : ℕ) (x : D × G)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) :
    joinedMoment embed (integerShiftNext Q tuple h)
      (fun t : GaussDisk.disk X => translatedWeight Q tuple h gate weight t.val) x p =
    if p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k x then
      walkMean h weight X x.2 (integerClosedWordCode Q tuple p) else 0 := by
  classical
  let w := integerClosedWordCode Q tuple p
  let mask := integerPathMask embed Q tuple h gate (k := k) x
  by_cases he : shiftWordEnd (integerShiftNext Q tuple h) x p.1 =
      shiftWordEnd (integerShiftNext Q tuple h) x p.2
  · rw [joinedMoment, ite_eq_left he]
    simp_rw [translatedWeight, physicalShiftWord_closed_pair embed Q tuple h gate weight hf _ x p.1 p.2 he]
    by_cases ha : mask p.1 = 0
    · have hn : p ∉ actualClosedPairCatalog embed Q tuple h gate pairs k x :=
        fun h => (mem_filter.mp h).2.1.2.1 ha
      unfold mask at ha
      simp [ha, hn, uniformAverage]
    by_cases hb : mask p.2 = 0
    · have hn : p ∉ actualClosedPairCatalog embed Q tuple h gate pairs k x :=
        fun h => (mem_filter.mp h).2.1.2.2 hb
      unfold mask at hb
      simp [hb, hn, uniformAverage]
    rw [show integerPathMask embed Q tuple h gate x p.1 = 1 from
      (integerPathMask_zero_or_one _ _ _ _ _ _ _).resolve_left ha,
      show integerPathMask embed Q tuple h gate x p.2 = 1 from
      (integerPathMask_zero_or_one _ _ _ _ _ _ _).resolve_left hb, one_mul]
    simp only [one_mul]
    by_cases hw : ∀ t ∈ w, (t.tuple,t.padding) ∈ pairs
    · have hp : p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k x :=
        mem_filter.mpr ⟨mem_univ _, ⟨he, ha, hb⟩, hw⟩
      rw [ite_eq_left hp, walkMean]
      congr 2
      funext t
      rw [add_comm]
    · have hp : p ∉ actualClosedPairCatalog embed Q tuple h gate pairs k x :=
        fun h => hw (mem_filter.mp h).2.2
      have hz : ∀ z, scalarWalkProduct h weight z w = 0 := fun z =>
        by_contra fun hn => hw (walk_support pairs h weight hs z w hn)
      dsimp [w] at hz
      simp [hp, hz, uniformAverage]
  · have hp : p ∉ actualClosedPairCatalog embed Q tuple h gate pairs k x :=
      fun h => he (mem_filter.mp h).2.1.1
    rw [joinedMoment, ite_eq_right he, ite_eq_right hp]

include hf hs in
theorem hs_le_catalog [DecidableEq V] (hi : Function.Injective embed) (X : ℝ)
    (a : D × (Q × Bool) → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) (k : ℕ) :
    uniformAverage (fun t : GaussDisk.disk X =>
      hsSquared ((∑ e, a e • letterMatrix embed (integerShiftNext Q tuple h)
        (translatedWeight Q tuple h gate weight t.val) e)^k)) ≤
      ∑ i : V, ∑ p ∈ actualClosedPairCatalog embed Q tuple h gate pairs k (embed i),
        walkMean h weight X (embed i).2 (integerClosedWordCode Q tuple p) := by
  apply (phase_hs_bound embed hi (integerShiftNext Q tuple h)
    (fun t : GaussDisk.disk X => translatedWeight Q tuple h gate weight t.val) a ha k).trans_eq
  apply sum_congr rfl
  intro i _
  simp_rw [joinedMoment_catalog embed Q tuple h gate pairs weight hf hs X k]
  simp only [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]

end

theorem catalog_sum {J k : ℕ} {P : Fin J → Finset G} (Q : Finset G)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))))
    (hinj : Function.Injective (fun d : (j : Fin J) → P j => ∏ j, (d j).val))
    (f : List SignedStep → ℝ) :
    (∑ p ∈ F, f (integerClosedWordCode Q (fun d => ∏ j, (d j).val) p)) =
      ∑ forward : Fin (2*k) → Bool, ∑ a ∈ closedTraceFiber Q F forward,
        f (columnTupleWord a.1 forward (fun i => (a.2 i).val)) := by
  rw [← sum_fiberwise_of_maps_to (fun p (_ : p ∈ F) => mem_univ (closedTraceEncoding Q p).1)]
  apply sum_congr rfl
  intro g _
  rw [closedTraceFiber, sum_image]
  · apply sum_congr rfl
    intro p hp
    rw [← (mem_filter.mp hp).2, closedTraceEncoding_word]
  · intro p hp q hq h
    have he : closedTraceEncoding Q p = closedTraceEncoding Q q :=
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    apply integerClosedWordCode_injective Q _ hinj k
    rw [← closedTraceEncoding_word, ← closedTraceEncoding_word, he]
