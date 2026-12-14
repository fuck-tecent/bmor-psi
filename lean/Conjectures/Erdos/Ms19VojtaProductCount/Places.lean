import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount.NumberFieldTransfer

/-!
One copy of the value group step at each finite place in the union.
Changing the absolute value normalization changes the logarithm by the
local degree. This cancels the local degree in the mean.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step step_nonneg weight_mul_step)
open Transfer.StandardArithmetic
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def badSet (t : Fin m → K) : Set (FinitePlace K) :=
  {w | ∃ i : Fin m, w (t i) ≠ 1 ∨ w (t i - 1) < 1}

theorem badSet_finite {t : Fin m → K} (ht : ∀ i, t i ≠ 0 ∧ t i ≠ 1) :
    (badSet t).Finite := by
  have h (i : Fin m) : {w : FinitePlace K | w (t i) ≠ 1 ∨ w (t i - 1) < 1}.Finite := by
    have h0 : {w : FinitePlace K | w (t i) ≠ 1}.Finite :=
      FinitePlace.hasFiniteMulSupport (ht i).1
    have h1 : {w : FinitePlace K | w (t i - 1) ≠ 1}.Finite :=
      FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (ht i).2)
    exact (h0.union h1).subset fun _ hw => Or.imp id (fun e => ne_of_lt e) hw
  exact (Set.finite_iUnion h).subset fun _ hw => Set.mem_iUnion.mpr hw

def atFinite : FinitePlace K ↪ Place K where
  toFun w := .fin w.maximalIdeal
  inj' _ _ h := FinitePlace.equivHeightOneSpectrum.injective (Place.fin.inj h)

def unionCost (T : Finset (FinitePlace K)) : Cost K :=
  Finsupp.ofSupportFinite (fun v => if v ∈ T.map atFinite then step v else 0) <|
    (T.map atFinite).finite_toSet.subset fun _ hv => by
      by_contra h
      exact hv (ite_eq_right h)

theorem unionCost_apply (T : Finset (FinitePlace K)) (v : Place K) :
    unionCost T v = if v ∈ T.map atFinite then step v else 0 := rfl

theorem unionCost_nonneg (T : Finset (FinitePlace K)) : 0 ≤ unionCost T := by
  intro v
  rw [unionCost_apply, Finsupp.zero_apply]
  exact ite_nonneg (step_nonneg v) le_rfl

theorem mean_unionCost (T : Finset (FinitePlace K)) :
    mean (unionCost T) = ∑ w ∈ T,
      Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / (Module.finrank ℚ K : ℝ) := by
  unfold mean
  rw [finsum_eq_sum_of_support_subset _ (s := T.map atFinite), Finset.sum_map]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [unionCost_apply, ite_eq_left (Finset.mem_map_of_mem _ hw)]
    exact weight_mul_step (K := K) w.maximalIdeal
  · intro v hv
    by_contra h
    change v ∉ T.map atFinite at h
    apply hv
    change v.weight * unionCost T v = 0
    rw [unionCost_apply, ite_eq_right h, mul_zero]

theorem off_union (T : Finset (FinitePlace K)) (v : FinPlace K)
    (h : v.place ∉ T.map atFinite) {t : Fin m → K} (hT : (T : Set _) = badSet t)
    (i : Fin m) : v.abv (t i) = 1 ∧ v.abv (t i - 1) = 1 := by
  have hw : v.mathlib ∉ T := by
    intro hw
    apply h
    refine Finset.mem_map.mpr ⟨v.mathlib,hw,?_⟩
    change Place.fin (FinitePlace.equivHeightOneSpectrum
      (FinitePlace.equivHeightOneSpectrum.symm v)) = Place.fin v
    rw [Equiv.apply_symm_apply]
  have hnot : ¬ (v.mathlib (t i) ≠ 1 ∨ v.mathlib (t i - 1) < 1) := fun hb =>
    hw (show v.mathlib ∈ (T : Set _) by rw [hT]; exact ⟨i,hb⟩)
  have h0 : v.abv (t i) = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg]
    exact not_not.mp (fun ne => hnot (Or.inl ne))
  refine ⟨h0, le_antisymm ?_ (not_lt.mp ?_)⟩
  · rw [sub_eq_add_neg]
    exact (v.isNonarchimedean _ _).trans (by simp [h0])
  · rw [← pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg]
    exact fun e => hnot (Or.inr e)

theorem covered_hit (T : Finset (FinitePlace K)) (x : K)
    (h : ∀ v : FinPlace K, v.place ∉ T.map atFinite → v.abv x = 1) :
    hit x ≤ unionCost T := by
  intro v
  rw [unionCost_apply]
  change (if Real.log (v.abv x) = 0 then 0 else step v) ≤ _
  by_cases hv : v ∈ T.map atFinite
  · rw [ite_eq_left hv]
    split
    · exact step_nonneg _
    · exact le_rfl
  rw [ite_eq_right hv]
  cases v with
  | inf w => simp [step]
  | fin w =>
    have he : (Place.fin w).abv x = 1 := h w hv
    rw [he, Real.log_one, ite_eq_left rfl]

theorem unionCost_covers {T : Finset (FinitePlace K)} {t : Fin m → K}
    (hT : (T : Set _) = badSet t) (i : Fin m) :
    hit (t i) ≤ unionCost T ∧ hit (t i - 1) ≤ unionCost T :=
  ⟨covered_hit T _ fun v h => (off_union T v h hT i).1,
   covered_hit T _ fun v h => (off_union T v h hT i).2⟩

theorem normalized_height (x : K) :
    height x = Height.logHeight ![x, (1 : K)] / (Module.finrank ℚ K : ℝ) := by
  rw [height_eq, Height.logHeight₁_eq_logHeight]

end OAI.NumberTheory.EffectiveVojta.Product

end
