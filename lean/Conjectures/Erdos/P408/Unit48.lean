import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit46
import Conjectures.Erdos.P408.Unit47
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Uniformizable

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
lemma sum_labels {R: Type*} [AddCommMonoid R] (ν: Pattern P J ell m)
    (block : P.BigGroup → Bool) (H : P.BigLabels (J + ell) → R) :
    (∑ a, H a) = ∑ s : SharedRows ν, ∑ x : SideTuple ν block false,
      ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell, H (labelJoin ν block s x y t) := by
  calc
    _ = ∑ z, H ((labelSplit ν block).symm z) := by
      apply Fintype.sum_equiv (labelSplit ν block)
      intro a
      simp only [Equiv.symm_apply_apply]
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl
def conditionalF (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν) (y : SideTuple ν block true) : ℂ :=
  ∑ x : SideTuple ν block false, ∑ t : P.BigLabels ell,
    ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
      P.idealMass t : ℝ) : ℂ) * f (labelJoin ν block s x y t)
def conditionalG (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (g : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν) (x : SideTuple ν block false) : ℂ :=
  ∑ y : SideTuple ν block true, ∑ t : P.BigLabels ell,
    ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
      P.idealMass t : ℝ) : ℂ) * g (labelJoin ν block s x y t)
lemma conditionalF_energy_le (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (f : P.BigLabels (J + ell) → ℂ) :
    (∑ s, rowWeight (sharedRows ν) s *
      ∑ y, Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
        ‖conditionalF ν block f s y‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
  have hmean (s : SharedRows ν) (y : SideTuple ν block true) :
      ‖conditionalF ν block f s y‖ ^ 2 ≤
        ∑ x, ∑ t : P.BigLabels ell, wx x * P.idealMass t * ‖f (labelJoin ν block s x y t)‖ ^ 2 :=
    mean_product_sq_le wx (P.idealMass (M := ell))
      (fun x => (sideWeight_pos hV _ x).le) (fun t => (idealMass_pos P ell hV t).le)
      (sideWeight_sum hV _) (idealMass_sum P ell hV) (fun x t => f (labelJoin ν block s x y t))
  calc
    _ ≤ ∑ s, rowWeight (sharedRows ν) s * ∑ y, wy y *
        (∑ x, ∑ t : P.BigLabels ell, wx x * P.idealMass t * ‖f (labelJoin ν block s x y t)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hV _ s).le
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hmean s y) (sideWeight_pos hV _ y).le
    _ = ∑ a, P.idealMass a * ‖f a‖ ^ 2 := by
      rw [sum_labels ν block]
      simp only [idealMass_labelJoin]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [wx, wy]
      ring
lemma conditionalG_energy_le (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (g : P.BigLabels (J + ell) → ℂ) :
    (∑ s, rowWeight (sharedRows ν) s *
      ∑ x, Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
        ‖conditionalG ν block g s x‖ ^ 2) ≤ ∑ a, P.idealMass a * ‖g a‖ ^ 2 := by
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
  have hmean (s : SharedRows ν) (x : SideTuple ν block false) :
      ‖conditionalG ν block g s x‖ ^ 2 ≤
        ∑ y, ∑ t : P.BigLabels ell, wy y * P.idealMass t * ‖g (labelJoin ν block s x y t)‖ ^ 2 :=
    mean_product_sq_le wy (P.idealMass (M := ell))
      (fun y => (sideWeight_pos hV _ y).le) (fun t => (idealMass_pos P ell hV t).le)
      (sideWeight_sum hV _) (idealMass_sum P ell hV) (fun y t => g (labelJoin ν block s x y t))
  calc
    _ ≤ ∑ s, rowWeight (sharedRows ν) s * ∑ x, wx x *
        (∑ y, ∑ t : P.BigLabels ell, wy y * P.idealMass t * ‖g (labelJoin ν block s x y t)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (rowWeight_pos hV _ s).le
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hmean s x) (sideWeight_pos hV _ x).le
    _ = ∑ a, P.idealMass a * ‖g a‖ ^ 2 := by
      rw [sum_labels ν block]
      simp only [idealMass_labelJoin]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [wx, wy]
      ring
end
end Erdos821.P4Bridge
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
lemma bigAverage_congr_outside (M: ℕ) (S: P.BigGroup → Finset (Fin M))
    (f : P.BigLabels M → ℂ) (a b : P.BigLabels M)
    (hab : ∀ g i, i ∉ S g → a g i = b g i) :
    bigCoordinateAverage P M S f a = bigCoordinateAverage P M S f b := by
  unfold bigCoordinateAverage
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  funext g i
  by_cases hi : i ∈ S g
  · simp [hi]
  · simp [hi, hab g i hi]
@[simp] lemma labelJoin_slot (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) (g : P.BigGroup) (i : Fin J) :
    labelJoin ν block s a b t g (ν.slot i) =
      rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.castAdd ell i) = _
  simp
@[simp] lemma labelJoin_tail (ν : Pattern P J ell m) (block : P.BigGroup → Bool)
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true)
    (t : P.BigLabels ell) (g : P.BigGroup) (i : Fin ell) :
    labelJoin ν block s a b t g (Fin.natAdd J i) = t g i := by
  change Fin.addCases (motive := fun _ => P.Prime g.val) (rowJoin ν block s (tupleRowPartial _ a) (tupleRowPartial _ b) g)
    (t g) (Fin.natAdd J i) = _
  simp
lemma bigAverage_join_false (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν)
    (a a' : SideTuple ν block false) (b : SideTuple ν block true) (t : P.BigLabels ell) :
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block false) f
      (labelJoin ν block s a b t) =
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block false) f
      (labelJoin ν block s a' b t) := by
  apply bigAverage_congr_outside
  intro g i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hnot
    have hs : Fin.castAdd ell j = ν.slot j := rfl
    rw [hs] at hnot ⊢
    rw [labelJoin_slot, labelJoin_slot]
    by_cases hi : j ∈ ν.changed g.val
    · by_cases hb : block g = false
      · have hmem : ν.slot j ∈ patternSideCoordinates ν block false g := by
          simp only [patternSideCoordinates, hb, ite_true]
          exact Finset.mem_image.mpr ⟨j, hi, rfl⟩
        exact False.elim (hnot hmem)
      · simp [rowJoin, hi, hb]
    · simp only [rowJoin, hi, dite_false]
  · intro _
    simp only [labelJoin_tail]
lemma bigAverage_join_true (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (f : P.BigLabels (J + ell) → ℂ) (s : SharedRows ν)
    (a : SideTuple ν block false) (b b' : SideTuple ν block true) (t : P.BigLabels ell) :
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block true) f
      (labelJoin ν block s a b t) =
    bigCoordinateAverage P (J + ell) (patternSideCoordinates ν block true) f
      (labelJoin ν block s a b' t) := by
  apply bigAverage_congr_outside
  intro g i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hnot
    have hs : Fin.castAdd ell j = ν.slot j := rfl
    rw [hs] at hnot ⊢
    rw [labelJoin_slot, labelJoin_slot]
    by_cases hi : j ∈ ν.changed g.val
    · by_cases hb : block g = false
      · simp only [rowJoin, hi, hb, dite_true]
      · have htrue : block g = true := by cases h : block g <;> simp_all
        have hmem : ν.slot j ∈ patternSideCoordinates ν block true g := by
          simp only [patternSideCoordinates, htrue, ite_true]
          exact Finset.mem_image.mpr ⟨j, hi, rfl⟩
        exact False.elim (hnot hmem)
    · simp only [rowJoin, hi, dite_false]
  · intro _
    simp only [labelJoin_tail]
end
end Erdos821.P4Bridge
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
lemma rawPrefixKernel_join (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t t' : P.BigLabels ell) (θ ζ : ℝ) :
    rawPrefixKernel P J ell θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if (s, a, b) = (s', a', b') then
        (P.idealMass t' : ℂ) * imaginaryPower
          (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))
      else 0 := by
  unfold rawPrefixKernel rawTransition
  rw [splitBigLabels_labelJoin, splitBigLabels_labelJoin]
  have hp : (prefixSplit ν block).symm (s, a, b) = (prefixSplit ν block).symm (s', a', b') ↔
      (s, a, b) = (s', a', b') := (prefixSplit ν block).symm.injective.eq_iff
  simp only [hp]
  have hprod := prefixProduct_labelJoin ν block s a b t
  rw [splitBigLabels_labelJoin] at hprod
  simp only at hprod
  rw [hprod]
  split_ifs <;> simp
lemma rawFullPair_states (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ t' : P.BigLabels ell,
          ((rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t * P.idealMass t' : ℝ) : ℂ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a b t') *
          (imaginaryPower (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
          phase (θ * (rowProduct (sharedRows ν) s *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))) := by
  unfold idealFullPair
  rw [sum_labels ν block]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_labels ν block]
  simp only [rawPrefixKernel_join, idealMass_labelJoin, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Complex.ofReal_mul]
  ring
lemma conditionalF_eq_tail (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (f : P.BigLabels (J + ell) → ℂ)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    conditionalF ν block f s b = ∑ t : P.BigLabels ell,
      (P.idealMass t : ℂ) * f (labelJoin ν block s a b t) := by
  have hs : (∑ x : SideTuple ν block false,
      (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x : ℂ)) = 1 := by
    exact_mod_cast sideWeight_sum hV (patternAuxCoordinates ν block false)
  unfold conditionalF
  simp_rw [hf s _ a b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hs, one_mul]
lemma conditionalG_eq_tail (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (g : P.BigLabels (J + ell) → ℂ)
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t))
    (s : SharedRows ν) (a : SideTuple ν block false) (b : SideTuple ν block true) :
    conditionalG ν block g s a = ∑ t : P.BigLabels ell,
      (P.idealMass t : ℂ) * g (labelJoin ν block s a b t) := by
  have hs : (∑ y : SideTuple ν block true,
      (Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y : ℂ)) = 1 := by
    exact_mod_cast sideWeight_sum hV (patternAuxCoordinates ν block true)
  unfold conditionalG
  simp_rw [hg s a _ b, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hs, one_mul]
def rawConditional (ν: Pattern P J ell m) (block: P.BigGroup → Bool) (C: ℕ) (θ ζ: ℝ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a *
      (Blueprint.Analytic.mellin
        ((Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a : ℝ) *
          Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
      Blueprint.Analytic.e ((θ * C) *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
        Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b))
lemma rawFullPair_conditional (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ) (f g : P.BigLabels (J + ell) → ℂ)
    (hf : ∀ s a a' b t, f (labelJoin ν block s a b t) = f (labelJoin ν block s a' b t))
    (hg : ∀ s a b b' t, g (labelJoin ν block s a b t) = g (labelJoin ν block s a b' t)) :
    idealFullPair (rawPrefixKernel P J ell θ ζ) f g =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        rawConditional ν block (rowProduct (sharedRows ν) s) θ ζ
          (conditionalF ν block f s) (conditionalG ν block g s) := by
  rw [rawFullPair_states]
  apply Finset.sum_congr rfl
  intro s _
  unfold rawConditional Blueprint.Analytic.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [conditionalF_eq_tail ν block hV f hf s a b, conditionalG_eq_tail ν block hV g hg s a b]
  dsimp only [sideCounts]
  rw [multiplier_factor _ _ _ (rowProduct_pos _ s)
    (sideProduct_pos _ a) (sideProduct_pos _ b) θ ζ]
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t' _
  apply Finset.sum_congr rfl
  intro t _
  ring
end
end Erdos821.P4Bridge
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Probe
open Blueprint.Graph
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
local instance auxTupleSiteDecidableEq (P : PrimeGroups) (J : ℕ) :
    DecidableEq (BigSite P J) := Classical.decEq _
local instance auxAnalyticTupleFintype (P : PrimeGroups) (k : P.Group → ℕ) :
    Fintype (Blueprint.Analytic.Tuple (analyticGroups P) k) :=
  inferInstanceAs (Fintype (∀ g : P.Group, Fin (k g) → P.Prime g))
lemma auxSideSets_disjoint (ν: Pattern P J ell m) (block: P.BigGroup → Bool) :
    Disjoint (bigFlatSet P J (patternAuxCoordinates ν block false))
      (bigFlatSet P J (patternAuxCoordinates ν block true)) := by
  rw [Finset.disjoint_left]
  intro z hzF hzT
  have hF : block z.1 = false := by
    by_contra hh
    have hz := (Finset.mem_filter.mp hzF).2
    change z.2 ∈ (if block z.1 = false then ν.changed z.1.val else ∅) at hz
    rw [ite_eq_right hh] at hz
    exact Finset.notMem_empty _ hz
  have hT : block z.1 = true := by
    by_contra hh
    have hz := (Finset.mem_filter.mp hzT).2
    change z.2 ∈ (if block z.1 = true then ν.changed z.1.val else ∅) at hz
    rw [ite_eq_right hh] at hz
    exact Finset.notMem_empty _ hz
  cases hF.symm.trans hT
lemma bigAux_selected_pair_expect (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g)
    (H : Blueprint.Analytic.Tuple (analyticGroups P)
        (selectedCounts (patternAuxCoordinates ν block false)) →
      Blueprint.Analytic.Tuple (analyticGroups P)
        (selectedCounts (patternAuxCoordinates ν block true)) → ℂ) :
    (∑ u : P.BigAux J, (ν.bigAuxMass u : ℂ) *
      H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) =
        ∑ a : Blueprint.Analytic.Tuple (analyticGroups P)
            (selectedCounts (patternAuxCoordinates ν block false)),
          ∑ b : Blueprint.Analytic.Tuple (analyticGroups P)
              (selectedCounts (patternAuxCoordinates ν block true)),
            ((Blueprint.Analytic.tupleWeight (analyticGroups P)
              (selectedCounts (patternAuxCoordinates ν block false)) a *
              Blueprint.Analytic.tupleWeight (analyticGroups P)
              (selectedCounts (patternAuxCoordinates ν block true)) b : ℝ) : ℂ) * H a b := by
  let SF := patternAuxCoordinates ν block false
  let ST := patternAuxCoordinates ν block true
  let eF := (flatPartialRows SF).trans (rowPartialTupleEquiv SF)
  let eT := (flatPartialRows ST).trans (rowPartialTupleEquiv ST)
  have hind := DisjointMarginalTask_proof (BigSite P J) (BigAlphabet P J)
    (bigFlatWeight P J) (bigFlatSet P J SF) (bigFlatSet P J ST)
    (fun z => graph_mu_sum P z.1.val (hV z.1.val)) (auxSideSets_disjoint ν block)
    (fun a b => H (eF a) (eT b))
  have hl : (∑ u : P.BigAux J, (ν.bigAuxMass u : ℂ) *
      H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) =
      ∑ y : ProductSample (BigAlphabet P J), (productWeight (bigFlatWeight P J) y : ℂ) *
        H (eF (fun i => y i.val)) (eT (fun i => y i.val)) := by
    apply Fintype.sum_equiv (flattenBig P J)
    intro u
    rw [bigFlatWeight_eq]
    rfl
  rw [hl, hind]
  let : Fintype (Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts SF)) :=
    inferInstanceAs (Fintype (∀ g : P.Group, Fin (selectedCounts SF g) → P.Prime g))
  let : Fintype (Blueprint.Analytic.Tuple (analyticGroups P) (selectedCounts ST)) :=
    inferInstanceAs (Fintype (∀ g : P.Group, Fin (selectedCounts ST g) → P.Prime g))
  apply Fintype.sum_equiv eF
  intro a
  apply Fintype.sum_equiv eT
  intro b
  have hwF : partialProductWeight (bigFlatWeight P J) (bigFlatSet P J SF) a =
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts SF) (eF a) :=
    (partialProductWeight_rows SF a).trans (rowPartialTuple_weight SF (flatPartialRows SF a)).symm
  have hwT : partialProductWeight (bigFlatWeight P J) (bigFlatSet P J ST) b =
      Blueprint.Analytic.tupleWeight (analyticGroups P) (selectedCounts ST) (eT b) :=
    (partialProductWeight_rows ST b).trans (rowPartialTuple_weight ST (flatPartialRows ST b)).symm
  exact congrArg (fun r : ℝ => (r : ℂ) * H (eF a) (eT b))
    (congrArg₂ (fun r s : ℝ => r * s) hwF hwT)
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
def tupleMultiplier (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (C : ℕ) (θ ζ : ℝ) (a : SideTuple ν block false) (b : SideTuple ν block true) : ℂ :=
  Blueprint.Analytic.mellin
    ((Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a : ℝ) *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) ζ *
    Blueprint.Analytic.e ((θ * C) *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a *
      Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b)
def auxCorrection (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (a : SideTuple ν block false) (b : SideTuple ν block true) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun dA =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a) *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB
def correctionConditional (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) : ℂ :=
  Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block true) fun b =>
    Blueprint.Analytic.expect (analyticGroups P) (sideCounts ν block false) fun a =>
      star (f b) * g a * auxCorrection ν block Q h ξ θ ζ C a b
def unsignedKernel (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (a b : P.BigLabels (J + ell)) : ℂ :=
  ∑ u : P.BigAux J, if ν.matchesBig a b then
    ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) *
    (selectedKernel ν block false Q h ξ
      (selectedProduct ν block false u) (selectedEndpoint ν block false b) *
    selectedKernel ν block true Q h ξ
      (selectedProduct ν block true u) (selectedEndpoint ν block true a)) *
    imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u)
  else 0
lemma unsignedKernel_join (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (s s' : SharedRows ν) (a a' : SideTuple ν block false) (b b' : SideTuple ν block true)
    (t t' : P.BigLabels ell) :
    unsignedKernel ν block Q h ξ θ ζ (labelJoin ν block s a b t) (labelJoin ν block s' a' b' t') =
      if s = s' then
        ((Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
          Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
          P.idealMass t' : ℝ) : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
      else 0 := by
  unfold unsignedKernel
  by_cases hs : s = s'
  · subst s'
    simp only [matchesBig_join, ite_true]
    let C := rowProduct (sharedRows ν) s
    let H : SideTuple ν block false → SideTuple ν block true → ℂ := fun dA dB =>
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block false) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) dA)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block false) a') *
      Blueprint.Analytic.cellKernel (analyticGroups P) (sideCounts ν block true) Q h ξ
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) dB)
        (Blueprint.Analytic.product (analyticGroups P) (sideCounts ν block true) b) *
      tupleMultiplier ν block C θ ζ dA dB
    have ht (u : P.BigAux J) :
        ((ν.bigAuxMass u * ν.freshMass (labelJoin ν block s a' b' t') : ℝ) : ℂ) *
        (selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false (labelJoin ν block s a' b' t')) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true (labelJoin ν block s a b t))) *
        imaginaryPower (ν.DBig (labelJoin ν block s a b t) u) ζ *
        phase (θ * ν.DBig (labelJoin ν block s a b t) u) =
        (ν.freshMass (labelJoin ν block s a' b' t') : ℂ) * Blueprint.Analytic.mellin C ζ *
          ((ν.bigAuxMass u : ℂ) *
            H (selectedAuxTuple ν block false u) (selectedAuxTuple ν block true u)) := by
      rw [DBig_split ν block, sharedPrefixProduct_join_rows,
        selectedEndpoint_join_false, selectedEndpoint_join_true,
        selectedKernel_eq ν block false hV, selectedKernel_eq ν block true hV]
      have hm := multiplier_factor C (selectedProduct ν block false u)
        (selectedProduct ν block true u) (rowProduct_pos _ s)
        (selectedProduct_pos ν block false u) (selectedProduct_pos ν block true u) θ ζ
      dsimp only [C] at hm
      dsimp only [H, tupleMultiplier, C, sideCounts]
      simp only [selectedAuxTuple_product, Complex.ofReal_mul, Nat.cast_mul, mul_assoc]
      simp only [mul_assoc] at hm
      linear_combination ((ν.bigAuxMass u : ℂ) *
        (ν.freshMass (labelJoin ν block s a' b' t') : ℂ) *
        (Blueprint.Analytic.cellKernel (analyticGroups P)
          (selectedCounts (patternAuxCoordinates ν block false)) Q h ξ
          (selectedProduct ν block false u)
          (Blueprint.Analytic.product (analyticGroups P)
            (selectedCounts (patternAuxCoordinates ν block false)) a') *
        Blueprint.Analytic.cellKernel (analyticGroups P)
          (selectedCounts (patternAuxCoordinates ν block true)) Q h ξ
          (selectedProduct ν block true u)
          (Blueprint.Analytic.product (analyticGroups P)
            (selectedCounts (patternAuxCoordinates ν block true)) b))) * hm
    simp_rw [ht]
    rw [← Finset.mul_sum, bigAux_selected_pair_expect ν block hV H,
      freshMass_join ν block hV]
    unfold auxCorrection Blueprint.Analytic.expect
    dsimp only [H]
    simp only [Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
    rfl
  · simp [matchesBig_join, hs]
lemma analyticError_eq (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (C : ℕ)
    (f : SideTuple ν block true → ℂ) (g : SideTuple ν block false → ℂ) :
    Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ (θ * C) ζ f g =
      rawConditional ν block C θ ζ f g - correctionConditional ν block Q h ξ θ ζ C f g := by
  unfold Blueprint.Analytic.comparisonError rawConditional correctionConditional
    auxCorrection tupleMultiplier Blueprint.Analytic.expect
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
end
end Erdos821.P4Bridge
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {P: PrimeGroups} {J ell m: ℕ}
lemma unsignedFullPair_states (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (unsignedKernel ν block Q h ξ θ ζ) f g =
      ∑ s : SharedRows ν, ∑ a : SideTuple ν block false, ∑ b : SideTuple ν block true,
        ∑ t : P.BigLabels ell, ∑ a' : SideTuple ν block false,
        ∑ b' : SideTuple ν block true, ∑ t' : P.BigLabels ell,
          ((rowWeight (sharedRows ν) s *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b *
            P.idealMass t *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) a' *
            Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) b' *
            P.idealMass t' : ℝ) : ℂ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a' b' t') *
          Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
          auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b := by
  unfold idealFullPair
  rw [sum_labels ν block]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_labels ν block]
  simp only [unsignedKernel_join ν block hV, idealMass_labelJoin,
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b' _
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Complex.ofReal_mul]
  ring
lemma unsignedFullPair_conditional (ν: Pattern P J ell m) (block: P.BigGroup → Bool)
    (hV : ∀ g, 0 < P.V g) (Q : ℕ) (h ξ θ ζ : ℝ)
    (f g : P.BigLabels (J + ell) → ℂ) :
    idealFullPair (unsignedKernel ν block Q h ξ θ ζ) f g =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        correctionConditional ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s)
          (conditionalF ν block f s) (conditionalG ν block g s) := by
  rw [unsignedFullPair_states ν block hV]
  apply Finset.sum_congr rfl
  intro s _
  rw [sum_six_permute]
  unfold correctionConditional Blueprint.Analytic.expect
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a' _
  let wx := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false)
  let wy := Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true)
  let K : ℂ := ((rowWeight (sharedRows ν) s * wy b * wx a' : ℝ) : ℂ) *
    Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
    auxCorrection ν block Q h ξ θ ζ (rowProduct (sharedRows ν) s) a' b
  calc
    _ = ∑ a, ∑ t : P.BigLabels ell, ∑ b', ∑ t' : P.BigLabels ell,
        ((wx a * P.idealMass t * wy b' * P.idealMass t' : ℝ) : ℂ) *
          star (f (labelJoin ν block s a b t)) * g (labelJoin ν block s a' b' t') * K := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro b' _
      apply Finset.sum_congr rfl
      intro t' _
      dsimp only [K, wx, wy]
      simp only [Complex.ofReal_mul]
      ring
    _ = star (conditionalF ν block f s b) * conditionalG ν block g s a' * K :=
      sum_four_factor wx (P.idealMass (M := ell)) wy (P.idealMass (M := ell))
        (fun a t => f (labelJoin ν block s a b t))
        (fun b' t' => g (labelJoin ν block s a' b' t')) K
    _ = _ := by
      dsimp only [K, wx, wy]
      simp only [Complex.ofReal_mul]
      ring
end
end Erdos821.P4Bridge
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Bridge
open Blueprint.Graph P4Probe
noncomputable section
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma signedRaw_eq (hj: m ≤ J) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (c : ProbeChoice P m block)
    (a b : P.BigLabels (J + F.ell)) :
    (((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) a b =
      -((-1 : ℂ) ^ (∑ j, ((choiceBase hj c.val : Pattern P J F.ell m).changed j).card)) *
      unsignedKernel (choiceBase hj c.val : Pattern P J F.ell m) block Q h ξ θ ζ a b := by
  dsimp only [onePatternFamily, Family.model, Model.idealRaw]
  simp only [Fin.sum_univ_one]
  unfold unsignedKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let ν : Pattern P J F.ell m := choiceBase hj c.val
  change (if ν.matchesBig a b then
    ((ν.bigAuxMass u * ν.freshMass b : ℝ) : ℂ) *
      (-((-1 : ℂ) ^ (∑ j, (ν.changed j).card)) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a)) * imaginaryPower (ν.DBig a u) ζ *
        phase (θ * ν.DBig a u) else 0) = _
  by_cases hm : ν.matchesBig a b
  · dsimp only [ν] at hm ⊢
    simp only [hm, ite_true]
    ring
  · dsimp only [ν] at hm ⊢
    simp only [hm, ite_false, mul_zero]
lemma signedFullPair_eq (hj: m ≤ J) (block: P.BigGroup → Bool)
    (Q : ℕ) (h ξ θ ζ : ℝ) (c : ProbeChoice P m block)
    (f g : P.BigLabels (J + F.ell) → ℂ) :
    idealFullPair (((onePatternFamily F P J m (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g =
      -((-1 : ℂ) ^ (∑ j, ((choiceBase hj c.val : Pattern P J F.ell m).changed j).card)) *
        idealFullPair (unsignedKernel (choiceBase hj c.val : Pattern P J F.ell m)
          block Q h ξ θ ζ) f g := by
  unfold idealFullPair
  simp_rw [signedRaw_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring
lemma analytic_mellin_norm (n ζ: ℝ): ‖Blueprint.Analytic.mellin n ζ‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]
end
end Erdos821.P4Bridge
namespace Erdos821.P4Probe
open Blueprint.Graph Erdos821.P4Bridge
noncomputable section
theorem PatternComparisonBridgeTask_proof: PatternComparisonBridgeTask := by
  intro F P J m hj block Q h ξ θ ζ ε c hV hε hLC f g
  dsimp only
  let ν : Pattern P J F.ell m := choiceBase hj c.val
  let sigma : ℂ := (-1 : ℂ) ^ (∑ j, (ν.changed j).card)
  let fA := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block false) f
  let gB := bigCoordinateAverage P (J + F.ell) (patternSideCoordinates ν block true) g
  have hmarg := Erdos821.P4Marg.PatternAveragingTask_proof
    F P J m hj block Q h ξ θ ζ c hV f g
  change idealFullPair (((onePatternFamily F P J m
      (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g =
    idealFullPair (((onePatternFamily F P J m
      (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) fA gB at hmarg
  change ‖idealFullPair (((onePatternFamily F P J m
      (signedPattern hj block Q h ξ c)).model 1 ζ).idealRaw θ) f g +
    sigma * idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) fA gB‖ ≤ _
  rw [hmarg, signedFullPair_eq]
  have hrawK : (((rawFamily F P J m).model 1 ζ).idealRaw θ) =
      rawPrefixKernel P J F.ell θ ζ := by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b
  rw [hrawK]
  change ‖-sigma * idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB +
    sigma * idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB‖ ≤ _
  have halg : -sigma * idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB +
      sigma * idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB =
      sigma * (idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB -
        idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB) := by ring
  have hsigma : ‖sigma‖ = 1 := by simp [sigma]
  rw [halg, norm_mul, hsigma, one_mul]
  have hF : ∀ s a a' b t, fA (labelJoin ν block s a b t) = fA (labelJoin ν block s a' b t) :=
    bigAverage_join_false ν block f
  have hG : ∀ s a b b' t, gB (labelJoin ν block s a b t) = gB (labelJoin ν block s a b' t) :=
    bigAverage_join_true ν block g
  have herror : idealFullPair (rawPrefixKernel P J F.ell θ ζ) fA gB -
      idealFullPair (unsignedKernel ν block Q h ξ θ ζ) fA gB =
      ∑ s : SharedRows ν, (rowWeight (sharedRows ν) s : ℂ) *
        Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ *
        Blueprint.Analytic.comparisonError (analyticGroups P)
          (sideCounts ν block false) (sideCounts ν block true) Q h ξ
          (θ * rowProduct (sharedRows ν) s) ζ
          (conditionalF ν block fA s) (conditionalG ν block gB s) := by
    rw [rawFullPair_conditional ν block hV θ ζ fA gB hF hG,
      unsignedFullPair_conditional ν block hV, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [analyticError_eq]
    ring
  rw [herror]
  obtain ⟨gF, hgF, hneF⟩ := c.property false
  obtain ⟨gT, hgT, hneT⟩ := c.property true
  have hkF : Blueprint.Analytic.bigSlots (analyticGroups P) (sideCounts ν block false) m := by
    change Blueprint.Analytic.bigSlots (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block false)) m
    rw [sideCounts_false_eq]
    exact kFalse_bigSlots hj block c gF hgF hneF
  have hkT : Blueprint.Analytic.bigSlots (analyticGroups P) (sideCounts ν block true) m := by
    change Blueprint.Analytic.bigSlots (analyticGroups P)
      (selectedCounts (patternAuxCoordinates ν block true)) m
    rw [sideCounts_true_eq]
    exact kTrue_bigSlots hj block c gT hgT hneT
  let a : SharedRows ν → ℝ := fun s => ∑ y,
    Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block true) y *
      ‖conditionalF ν block fA s y‖ ^ 2
  let b : SharedRows ν → ℝ := fun s => ∑ x,
    Blueprint.Analytic.tupleWeight (analyticGroups P) (sideCounts ν block false) x *
      ‖conditionalG ν block gB s x‖ ^ 2
  have ha : ∀ s, 0 ≤ a s := fun s => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (sideWeight_pos hV _ y).le (sq_nonneg _))
  have hb : ∀ s, 0 ≤ b s := fun s => Finset.sum_nonneg (fun x _ =>
    mul_nonneg (sideWeight_pos hV _ x).le (sq_nonneg _))
  have he : ∀ s, ‖Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ
      (θ * rowProduct (sharedRows ν) s) ζ
      (conditionalF ν block fA s) (conditionalG ν block gB s)‖ ≤
      ε * Real.sqrt (a s) * Real.sqrt (b s) := fun s =>
    hLC _ _ hkF hkT _ _ _
  have hbound := weighted_error_sum_bound (rowWeight (sharedRows ν)) a b
    (fun s => Blueprint.Analytic.mellin (rowProduct (sharedRows ν) s) ζ)
    (fun s => Blueprint.Analytic.comparisonError (analyticGroups P)
      (sideCounts ν block false) (sideCounts ν block true) Q h ξ
      (θ * rowProduct (sharedRows ν) s) ζ
      (conditionalF ν block fA s) (conditionalG ν block gB s)) ε
    (fun s => (rowWeight_pos hV _ s).le) ha hb
    (fun s => (analytic_mellin_norm _ _).le) hε he
  have hEf : (∑ s, rowWeight (sharedRows ν) s * a s) ≤ ∑ x, P.idealMass x * ‖f x‖ ^ 2 :=
    (conditionalF_energy_le ν block hV fA).trans
      (bigCoordinateAverage_sqNorm_le P (J + F.ell) hV (patternSideCoordinates ν block false) f)
  have hEg : (∑ s, rowWeight (sharedRows ν) s * b s) ≤ ∑ x, P.idealMass x * ‖g x‖ ^ 2 :=
    (conditionalG_energy_le ν block hV gB).trans
      (bigCoordinateAverage_sqNorm_le P (J + F.ell) hV (patternSideCoordinates ν block true) g)
  apply hbound.trans
  unfold idealVectorNorm
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEf) hε)
    (Real.sqrt_le_sqrt hEg) (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _))
example : PatternComparisonBridgeTask := PatternComparisonBridgeTask_proof
end
end Erdos821.P4Probe
end

section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P4Cancel
open Blueprint.Graph P4Probe
noncomputable section
local instance (priority := high) rowSiteDecEq'' (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _
variable {P: PrimeGroups}
lemma sideFull_tail_norm (hSFC: SymmetricFullComponentTask) (hV: ∀ g, 0 < P.V g)
    (J ell m : ℕ) (hm : 1 ≤ m) (hell : 1 ≤ ell) (hmJ : m ≤ J)
    (hcond : (m + ell) * (m + ell - 1) ≤ J + ell)
    (block : P.BigGroup → Bool) (side : Bool) (F : P.BigLabels (J + ell) → ℂ)
    (hF : ∀ (π : P.BigPermutations (J + ell)) a, F (P.actBig π a) = F a) :
    idealVectorNorm P (J + ell)
        (bigCoordinateAverage P (J + ell) (tailCoordinates P J ell)
          (sideFull (sideSites (P := P) (M := J + ell) m block side) F)) ≤
      Real.sqrt ((2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^
          (Finset.univ.filter (fun g : P.BigGroup => block g = side)).card) *
        idealVectorNorm P (J + ell) F := by
  have hβ : 0 ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by positivity
  rw [tail_sideFull hV, idealVectorNorm_flat, idealVectorNorm_flat, flatTest_of,
    ← Real.sqrt_mul (pow_nonneg hβ _)]
  apply Real.sqrt_le_sqrt
  let f : ProbeSample (rowAlpha P) (J + ell) → ℂ := fun x => F ((toRows P (J + ell)).symm x)
  have hft : flatTest F = fun y => f (flattenRows.symm y) := rfl
  have hfun : productProbeProjection (flatW P (J + ell)) (tailSites J ell)
      (sideSites m block side) (flatTest F) =
      fun y => fullProbeComponent (rowW P) (tailSites J ell) (sideSites m block side) f
        (flattenRows.symm y) := by
    funext y
    rw [hft]
    have h := flat_fullProbe (rowW P) (rowW_sum hV) (tailSites J ell) (sideSites m block side)
      f (flattenRows.symm y)
    simpa only [Equiv.apply_symm_apply] using h
  rw [hfun, hft, flatSqNorm_eq (rowW P)
      (fullProbeComponent (rowW P) (tailSites J ell) (sideSites m block side) f),
    flatSqNorm_eq (rowW P) f, ← blockSet_card]
  have hsym : ∀ (π : Fin (rowCount P) → Equiv.Perm (Fin (J + ell))) x,
      f (fun g i => x g (π g i)) = f x := fun π x => rows_symmetric F hF π x
  exact hSFC (rowCount P) J ell m (rowAlpha P) (rowW P) (blockSet block side) f
    (rowW_nonneg hV) (rowW_sum hV) hm hell hmJ hcond hsym
lemma probeChoice_card_le (m: ℕ) (block: P.BigGroup → Bool) :
    (Fintype.card (ProbeChoice P m block) : ℝ) ≤ (3 : ℝ) ^ (m * Fintype.card P.BigGroup) := by
  have h1 : Fintype.card (ProbeChoice P m block) ≤
      Fintype.card (P.BigGroup → Finset (Fin m)) :=
    Fintype.card_le_of_injective (fun c : ProbeChoice P m block => c.val) Subtype.val_injective
  rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul] at h1
  have h2 : 2 ^ (m * Fintype.card P.BigGroup) ≤ 3 ^ (m * Fintype.card P.BigGroup) :=
    Nat.pow_le_pow_left (by norm_num) _
  exact_mod_cast h1.trans h2
end
end Erdos821.P4Cancel
namespace Erdos821.P4Probe
open Blueprint.Graph Erdos821.P4Cancel
noncomputable section
local instance (priority := high) rowSiteDecEqFinal (s M : ℕ) : DecidableEq (RowSite s M) :=
  Classical.decEq _
theorem FiniteProbeCancellationTask_proof: FiniteProbeCancellationTask := by
  intro hSFC Fd P J m hj block Q h ξ θ ζ ε hV hm hcond hε hLC
  dsimp only
  set beta : ℝ := 2 * (Fd.ell : ℝ) ^ Fd.ell / (m : ℝ) ^ Fd.ell with hbeta
  set b₁ := (Finset.univ.filter (fun g : P.BigGroup => block g = false)).card with hb₁
  set b₂ := (Finset.univ.filter (fun g : P.BigGroup => block g = true)).card with hb₂
  apply normBound_of_full_pair
  intro f g
  change ‖idealFullPair (fun a b =>
      ((Fintype.card (P.BigPermutations (J + Fd.ell)) : ℂ) ^ 2)⁻¹ *
        ∑ π : P.BigPermutations (J + Fd.ell), ∑ τ : P.BigPermutations (J + Fd.ell),
          ((probeFamily Fd P J m hj block Q h ξ).model 1 ζ).idealRaw θ
            (P.actBig π a) (P.actBig τ b)) f g‖ ≤
    (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε) *
      idealVectorNorm P (J + Fd.ell) f * idealVectorNorm P (J + Fd.ell) g
  rw [symmetrized_pair]
  set Fs := symTest P (J + Fd.ell) f with hFs
  set Gs := symTest P (J + Fd.ell) g with hGs
  set R := ((rawFamily Fd P J m).model 1 ζ).idealRaw θ with hR
  set Kp := ((probeFamily Fd P J m hj block Q h ξ).model 1 ζ).idealRaw θ with hKp
  set u := sideFull (sideSites (P := P) (M := J + Fd.ell) m block false) Fs with hu
  set v := sideFull (sideSites (P := P) (M := J + Fd.ell) m block true) Gs with hv
  set nF := idealVectorNorm P (J + Fd.ell) Fs with hnF
  set nG := idealVectorNorm P (J + Fd.ell) Gs with hnG
  set nf := idealVectorNorm P (J + Fd.ell) f with hnf
  set ng := idealVectorNorm P (J + Fd.ell) g with hng
  have hnF0 : 0 ≤ nF := Real.sqrt_nonneg _
  have hnG0 : 0 ≤ nG := Real.sqrt_nonneg _
  have hFf : nF ≤ nf := symTest_norm_le hV f
  have hGg : nG ≤ ng := symTest_norm_le hV g
  have hsF : ∀ (π : P.BigPermutations (J + Fd.ell)) a, Fs (P.actBig π a) = Fs a :=
    fun π a => symTest_invariant f π a
  have hsG : ∀ (π : P.BigPermutations (J + Fd.ell)) a, Gs (P.actBig π a) = Gs a :=
    fun π a => symTest_invariant g π a
  have hcmp : ‖idealFullPair Kp Fs Gs - idealFullPair R Fs Gs +
      idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)‖ ≤
      (Fintype.card (ProbeChoice P m block) : ℝ) * ε * nF * nG := by
    have h0 := probeFamily_comparison_bound PatternComparisonBridgeTask_proof Fd P J m hj block
      Q h ξ θ ζ ε hV hε hLC Fs Gs
    rw [← correction_sum_eq hV hj block Q h ξ R Fs Gs]
    exact h0
  have hsplit : idealFullPair R Fs Gs -
      idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b) =
      idealFullPair R u Gs + idealFullPair R (fun a => Fs a - u a) v := by
    rw [idealFullPair_sub_target, idealFullPair_sub_source]
    ring
  have hUb : ‖idealFullPair R u Gs‖ ≤ Real.sqrt (beta ^ b₁) * nF * nG := by
    rw [rawFullPair_tail_average Fd P J m hV θ ζ u Gs]
    refine (rawFullPair_bound Fd P J m hV θ ζ _ _).trans ?_
    apply mul_le_mul
    · exact sideFull_tail_norm hSFC hV J Fd.ell m hm Fd.ell_pos hj hcond block false Fs hsF
    · exact bigCoordinateAverage_norm_le P (J + Fd.ell) hV _ Gs
    · exact Real.sqrt_nonneg _
    · exact mul_nonneg (Real.sqrt_nonneg _) hnF0
  have hVb : ‖idealFullPair R (fun a => Fs a - u a) v‖ ≤ nF * (Real.sqrt (beta ^ b₂) * nG) := by
    rw [rawFullPair_tail_average Fd P J m hV θ ζ _ v]
    refine (rawFullPair_bound Fd P J m hV θ ζ _ _).trans ?_
    apply mul_le_mul
    · exact (bigCoordinateAverage_norm_le P (J + Fd.ell) hV _ _).trans
        (sub_sideFull_norm_le hV _ Fs)
    · exact sideFull_tail_norm hSFC hV J Fd.ell m hm Fd.ell_pos hj hcond block true Gs hsG
    · exact Real.sqrt_nonneg _
    · exact hnF0
  have hcard : (Fintype.card (ProbeChoice P m block) : ℝ) ≤ 3 ^ (m * Fintype.card P.BigGroup) := by
    exact_mod_cast (probeChoice_card_le (P := P) m block).trans
      (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) _)
  have hkey : idealFullPair Kp Fs Gs =
      (idealFullPair Kp Fs Gs - idealFullPair R Fs Gs +
        idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)) +
      (idealFullPair R u Gs + idealFullPair R (fun a => Fs a - u a) v) := by
    rw [← hsplit]
    ring
  have hβ1 : 0 ≤ Real.sqrt (beta ^ b₁) := Real.sqrt_nonneg _
  have hβ2 : 0 ≤ Real.sqrt (beta ^ b₂) := Real.sqrt_nonneg _
  have h3 : 0 ≤ (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε := by positivity
  rw [hkey]
  calc _ ≤ ‖idealFullPair Kp Fs Gs - idealFullPair R Fs Gs +
        idealFullPair R (fun a => Fs a - u a) (fun b => Gs b - v b)‖ +
        (‖idealFullPair R u Gs‖ + ‖idealFullPair R (fun a => Fs a - u a) v‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (Fintype.card (ProbeChoice P m block) : ℝ) * ε * nF * nG +
        (Real.sqrt (beta ^ b₁) * nF * nG + nF * (Real.sqrt (beta ^ b₂) * nG)) := add_le_add hcmp (add_le_add hUb hVb)
    _ = (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
          (Fintype.card (ProbeChoice P m block) : ℝ) * ε) * (nF * nG) := by ring
    _ ≤ (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
          (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε) * (nf * ng) := by
        apply mul_le_mul
        · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hε)
        · exact mul_le_mul hFf hGg hnG0 (hnF0.trans hFf)
        · exact mul_nonneg hnF0 hnG0
        · exact add_nonneg (add_nonneg hβ1 hβ2) h3
    _ = _ := by ring
end
end Erdos821.P4Probe
end

section
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Erdos821.P5Core
open Blueprint.Analytic
def localAdditivePolynomial (s: Finset ℕ) (a: ℕ → ℂ) (θ: ℝ): ℂ :=
  ∑ n ∈ s, a n * e (θ * n)
def LocalMellinEnergyTask: Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ K : ℝ, 0 < K ∧
    ∀ (Y H : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 →
      (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
        K / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2) +
        K * (H / Y) ^ 2 * sqNorm s a
end Erdos821.P5Core
end
end

section
noncomputable section
open scoped BigOperators ContDiff FourierTransform SchwartzMap
open MeasureTheory
namespace Erdos821.P5Energy
open Blueprint.Analytic P5Core
noncomputable def unitKernelBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / (16 * Real.pi), 1 / (8 * Real.pi), by positivity, by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.pi_pos]⟩
noncomputable def localKernel : ℝ → ℝ := unitKernelBump.normed volume
theorem localKernel_nonneg (x: ℝ): 0 ≤ localKernel x :=
  unitKernelBump.nonneg_normed x
theorem localKernel_integral: (∫ x: ℝ, localKernel x) = 1 :=
  unitKernelBump.integral_normed
theorem localKernel_integrable: Integrable localKernel :=
  unitKernelBump.integrable_normed
theorem localKernel_contDiff: ContDiff ℝ ∞ localKernel :=
  unitKernelBump.contDiff_normed
theorem localKernel_hasCompactSupport: HasCompactSupport localKernel :=
  unitKernelBump.hasCompactSupport_normed
noncomputable def complexKernelSchwartz : 𝓢(ℝ, ℂ) :=
  (localKernel_hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.contDiff.comp localKernel_contDiff))
noncomputable def localKernelFourier (ξ : ℝ) : ℂ :=
  𝓕 complexKernelSchwartz ξ
set_option maxHeartbeats 800000 in
theorem localKernelFourier_eq_integral (ξ: ℝ) :
    localKernelFourier ξ = ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) := by
  rw [localKernelFourier, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, e]
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg (fun z : ℂ => Complex.exp z * (localKernel x : ℂ))
  push_cast
  ring
theorem localKernel_fourier_inversion (x: ℝ) :
    (localKernel x : ℂ) = ∫ ξ : ℝ, e (x * ξ) * localKernelFourier ξ := by
  have hinv := complexKernelSchwartz.continuous.fourierInv_fourier_eq
    complexKernelSchwartz.integrable (𝓕 complexKernelSchwartz).integrable
  have hinvx := congrFun hinv x
  rw [Real.fourierInv_eq'] at hinvx
  simpa [localKernelFourier, complexKernelSchwartz, SchwartzMap.fourier_coe,
    e, Circle.smul_def, mul_comm, mul_left_comm, mul_assoc] using hinvx.symm
theorem localKernelFourier_iterated_decay (r N: ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 complexKernelSchwartz
  let C₀ : ℝ := 2 ^ N * (Finset.Iic (N, r)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨C₀ + 1, by dsimp [C₀]; positivity, ?_⟩
  intro ξ
  have hseminorm := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (E := ℝ) (F := ℂ)
    (m := (N, r)) (k := N) (n := r) le_rfl le_rfl G ξ
  have hdec : (1 + |ξ|) ^ N * ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ := by
    rw [show localKernelFourier = fun ξ => (𝓕 complexKernelSchwartz) ξ by rfl]
    simpa [C₀, G, Real.norm_eq_abs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hseminorm
  have hpos : 0 < (1 + |ξ|) ^ N := pow_pos (by positivity) _
  have hnorm : ‖iteratedDeriv r localKernelFourier ξ‖ * (1 + |ξ|) ^ N ≤ C₀ := by
    nlinarith [hdec]
  have h₀ : ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ / (1 + |ξ|) ^ N :=
    (le_div_iff₀ hpos).2 hnorm
  have hconst : C₀ / (1 + |ξ|) ^ N ≤ (C₀ + 1) / (1 + |ξ|) ^ N :=
    (div_le_div_iff₀ hpos hpos).2 (by linarith)
  exact h₀.trans hconst
noncomputable def logCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩
def logCutoff (u: ℝ): ℝ := logCutoffBump u
theorem logCutoff_eq_one (u: ℝ) (hu: |u| ≤ 1): logCutoff u = 1 := by
  apply logCutoffBump.one_of_mem_closedBall
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq] using hu
theorem logCutoff_eq_zero (u: ℝ) (hu: 2 ≤ |u|): logCutoff u = 0 := by
  apply logCutoffBump.zero_of_le_dist
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq,
    dist_zero_right] using hu
theorem logCutoff_contDiff: ContDiff ℝ ∞ logCutoff := by
  exact logCutoffBump.contDiff
def logCompactWeight (u: ℝ): ℂ :=
  (logCutoff u : ℂ) * Complex.exp ((-u : ℝ) : ℂ)
theorem logCompactWeight_contDiff: ContDiff ℝ ∞ logCompactWeight := by
  have hcut : ContDiff ℝ ∞ (fun u : ℝ => (logCutoff u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp logCutoff_contDiff
  have hexp : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp ((-u : ℝ) : ℂ)) := by
    have hneg : ContDiff ℝ ∞ (fun u : ℝ => -u) := contDiff_neg.comp contDiff_id
    have harg : ContDiff ℝ ∞ (fun u : ℝ => ((-u : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hneg
    exact Complex.contDiff_exp.comp harg
  change ContDiff ℝ ∞ (fun u : ℝ => (logCutoff u : ℂ) *
    Complex.exp ((-u : ℝ) : ℂ))
  exact hcut.mul hexp
theorem logCompactWeight_support_subset :
    Function.support logCompactWeight ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro u hu
  by_contra hnot
  have hout : u < -2 ∨ 2 < u := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
  have hrad : 2 ≤ |u| := by
    rcases hout with hleft | hright
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have hz : logCutoff u = 0 := logCutoff_eq_zero u hrad
  have hzero : logCompactWeight u = 0 := by simp [logCompactWeight, hz]
  exact hu hzero
theorem logCompactWeight_hasCompactSupport: HasCompactSupport logCompactWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc logCompactWeight_support_subset
noncomputable def logCompactWeightSchwartz : 𝓢(ℝ, ℂ) :=
  logCompactWeight_hasCompactSupport.toSchwartzMap logCompactWeight_contDiff
theorem logCompactWeight_deriv_bound (r: ℕ) (u: ℝ) :
    ‖iteratedDeriv r logCompactWeight u‖ ≤
      SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz := by
  change ‖iteratedDeriv r (logCompactWeightSchwartz : ℝ → ℂ) u‖ ≤
    SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ logCompactWeightSchwartz r u
def logAmplitudeArgument (h t u: ℝ): ℝ :=
  h * Real.exp (-u) * t / (2 * Real.pi)
def logAmplitude (h t u: ℝ): ℂ :=
  logCompactWeight u * localKernelFourier (logAmplitudeArgument h t u)
theorem localKernelFourier_contDiff: ContDiff ℝ ∞ localKernelFourier := by
  simpa [localKernelFourier] using (𝓕 complexKernelSchwartz).smooth ⊤
theorem logAmplitudeArgument_contDiff (h t: ℝ) :
    ContDiff ℝ ∞ (logAmplitudeArgument h t) := by
  have hneg : ContDiff ℝ ∞ (fun u : ℝ => -u) := contDiff_neg.comp contDiff_id
  have hexp : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-u)) := Real.contDiff_exp.comp hneg
  unfold logAmplitudeArgument
  fun_prop
theorem logAmplitude_contDiff (h t: ℝ) :
    ContDiff ℝ ∞ (logAmplitude h t) := by
  unfold logAmplitude
  exact logCompactWeight_contDiff.mul
    (localKernelFourier_contDiff.comp (logAmplitudeArgument_contDiff h t))
theorem logAmplitude_support_subset (h t: ℝ) :
    Function.support (logAmplitude h t) ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro u hu
  have hW : u ∈ Function.support logCompactWeight := by
    apply Function.mem_support.mpr
    intro hz
    apply hu
    simp [logAmplitude, hz]
  exact logCompactWeight_support_subset hW
theorem logAmplitude_hasCompactSupport (h t: ℝ) :
    HasCompactSupport (logAmplitude h t) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (logAmplitude_support_subset h t)
noncomputable def logAmplitudeSchwartz (h t : ℝ) : 𝓢(ℝ, ℂ) :=
  (logAmplitude_hasCompactSupport h t).toSchwartzMap (logAmplitude_contDiff h t)
theorem e_add (x y: ℝ): e (x + y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add]
  rw [show 2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I by ring,
    Complex.exp_add]
def localLogConvolutionTerm (n: ℕ) (c: ℂ) (H v: ℝ): ℂ :=
  c * (localKernel (v * Real.log ((n : ℝ) / v) / H) : ℂ)
def localLogConvolution (s: Finset ℕ) (a: ℕ → ℂ) (H v: ℝ): ℂ :=
  ∑ n ∈ s, localLogConvolutionTerm n (a n) H v
set_option maxHeartbeats 800000 in
theorem localLogConvolutionTerm_fourier (n: ℕ) (c: ℂ) (H v: ℝ)
    (hH : 0 < H) (hv : 0 < v) (hn : 0 < (n : ℝ)) :
    localLogConvolutionTerm n c H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * (c * mellin n t) := by
  let q : ℝ := H / (2 * Real.pi * v)
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hH (mul_pos (by positivity) hv)
  have hqne : q ≠ 0 := hq.ne'
  have hscale : q * (v / H) = 1 / (2 * Real.pi) := by
    dsimp [q]
    field_simp [hH.ne', hv.ne', Real.pi_ne_zero]
  have hphase (t : ℝ) :
      e (q * t * (v / H * Real.log ((n : ℝ) / v))) = mellin v (-t) * mellin n t := by
    rw [Real.log_div hn.ne' hv.ne']
    have hqv : q * t * (v / H) = t / (2 * Real.pi) := by
      calc
        q * t * (v / H) = (q * (v / H)) * t := by ring
        _ = _ := by rw [hscale]; ring
    rw [show q * t * (v / H * (Real.log (n : ℝ) - Real.log v)) =
      (t / (2 * Real.pi)) * (Real.log (n : ℝ) - Real.log v) by
        calc
          _ = (q * t * (v / H)) * (Real.log (n : ℝ) - Real.log v) := by ring
          _ = _ := by rw [hqv]]
    rw [show t / (2 * Real.pi) * (Real.log (n : ℝ) - Real.log v) =
      t * Real.log (n : ℝ) / (2 * Real.pi) +
        (-(t * Real.log v / (2 * Real.pi))) by ring, e_add]
    have hmn : e (t * Real.log (n : ℝ) / (2 * Real.pi)) = mellin n t := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    have hmv : e (-(t * Real.log v / (2 * Real.pi))) = mellin v (-t) := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    rw [hmn, hmv]
    ring
  let F : ℝ → ℂ := fun ξ =>
    e (ξ * (v / H * Real.log ((n : ℝ) / v))) * localKernelFourier ξ
  have hEcont : Continuous (fun ξ : ℝ => e (ξ * (v / H * Real.log ((n : ℝ) / v)))) := by
    unfold e
    fun_prop
  have hFint : Integrable F := by
    have hKint : Integrable localKernelFourier := (𝓕 complexKernelSchwartz).integrable
    have hmul := hKint.bdd_mul (c := 1) hEcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by simp [e, Complex.norm_exp])
    exact hmul.congr (Filter.Eventually.of_forall fun ξ => by rfl)
  have hscaleInt : (∫ ξ : ℝ, F ξ) =
      (q : ℂ) * ∫ t : ℝ, F (q * t) := by
    have hcomp := MeasureTheory.Measure.integral_comp_div
      (fun t : ℝ => F (q * t)) q
    have hcomp' : (∫ ξ : ℝ, (fun t : ℝ => F (q * t)) (ξ / q)) =
        ∫ ξ : ℝ, F ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      congr 1
      field_simp [hqne]
    calc
      (∫ ξ : ℝ, F ξ) = ∫ ξ : ℝ, (fun t : ℝ => F (q * t)) (ξ / q) := hcomp'.symm
      _ = |q| • ∫ t : ℝ, F (q * t) := hcomp
      _ = (q : ℂ) * ∫ t : ℝ, F (q * t) := by
        rw [abs_of_pos hq]
        simp only [Complex.real_smul]
  have hinv := localKernel_fourier_inversion (v * Real.log ((n : ℝ) / v) / H)
  have harg (ξ : ℝ) :
      (v * Real.log ((n : ℝ) / v) / H) * ξ =
        ξ * (v / H * Real.log ((n : ℝ) / v)) := by ring
  have hleft : localLogConvolutionTerm n c H v = c * ∫ ξ : ℝ, F ξ := by
    rw [localLogConvolutionTerm, hinv]
    apply congrArg (fun z : ℂ => c * z)
    rw [show (fun ξ : ℝ => e ((v * Real.log ((n : ℝ) / v) / H) * ξ) *
        localKernelFourier ξ) = F by
      funext ξ
      dsimp [F]
      rw [harg]]
  rw [hleft, hscaleInt]
  change c * ((q : ℂ) * ∫ t : ℝ, F (q * t)) =
    (q : ℂ) * ∫ t : ℝ, localKernelFourier (q * t) *
      mellin v (-t) * (c * mellin n t)
  calc
    c * ((q : ℂ) * ∫ t : ℝ, F (q * t)) =
        (q : ℂ) * ∫ t : ℝ, c * F (q * t) := by
      rw [integral_const_mul]
      ring
    _ = (q : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) *
            mellin v (-t) * (c * mellin n t) := by
      apply congrArg (fun z : ℂ => (q : ℂ) * z)
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F]
      rw [hphase]
      ring
theorem localLogConvolution_fourier (s: Finset ℕ) (a: ℕ → ℂ)
    (H v : ℝ) (hH : 0 < H) (hv : 0 < v)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) :
    localLogConvolution s a H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * dp s a t := by
  let q : ℝ := H / (2 * Real.pi * v)
  have hq : 0 < q := div_pos hH (mul_pos (by positivity) hv)
  have hnormMellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
    simp [Blueprint.Analytic.mellin, Complex.norm_exp]
  have hKint : Integrable (fun t : ℝ => localKernelFourier (q * t)) := by
    simpa [q, localKernelFourier] using
      (𝓕 complexKernelSchwartz).integrable.comp_mul_left' hq.ne'
  have htermInt (n : ℕ) : Integrable (fun t : ℝ =>
      localKernelFourier (q * t) * mellin v (-t) * (a n * mellin n t)) := by
    have hcont : Continuous (fun t : ℝ => mellin v (-t) * (a n * mellin n t)) := by
      unfold Blueprint.Analytic.mellin
      fun_prop
    have hbound : ∀ t : ℝ,
        ‖mellin v (-t) * (a n * mellin n t)‖ ≤ ‖a n‖ := by
      intro t
      rw [norm_mul, hnormMellin, norm_mul, hnormMellin]
      simp
    have hmul := hKint.bdd_mul (c := ‖a n‖) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
    exact hmul.congr (Filter.Eventually.of_forall fun t => by ring)
  have hsumInt : Integrable (fun t : ℝ =>
      ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
        (a n * mellin n t)) :=
    integrable_finsetSum s (fun n hn => htermInt n)
  have hsum : (∑ n ∈ s,
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
          (a n * mellin n t)) =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
          (a n * mellin n t) := by
    calc
      _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∑ n ∈ s, ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := by rw [← Finset.mul_sum]
      _ = _ := by rw [integral_finsetSum s (fun n hn => htermInt n)]
  calc
    localLogConvolution s a H v =
        ∑ n ∈ s, ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := by
      unfold localLogConvolution
      apply Finset.sum_congr rfl
      intro n hn
      simpa [q] using localLogConvolutionTerm_fourier n (a n) H v hH hv (hns n hn)
    _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := hsum
    _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) * dp s a t := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [Blueprint.Analytic.dp]
      rw [Finset.mul_sum]
theorem localKernel_eq_zero_of_radius (x: ℝ)
    (hx : 1 / (8 * Real.pi) ≤ |x|) : localKernel x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support localKernel := Function.mem_support.mpr hne
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hxsmall : |x| < 1 / (8 * Real.pi) := by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  linarith
theorem localKernel_phase_bound (x ξ: ℝ) (hξ: |ξ| ≤ 1)
    (hx : |x| < 1 / (8 * Real.pi)) :
    ‖e (-(x * ξ)) - 1‖ ≤ 1 / 2 := by
  let z : ℂ := ((2 * Real.pi * (-(x * ξ)) : ℝ) : ℂ) * Complex.I
  have hprod : |x * ξ| ≤ 1 / (8 * Real.pi) := by
    rw [abs_mul]
    calc
      |x| * |ξ| ≤ |x| * 1 := mul_le_mul_of_nonneg_left hξ (abs_nonneg x)
      _ ≤ 1 / (8 * Real.pi) := by simpa using le_of_lt hx
  have hz : ‖z‖ ≤ 1 / 4 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_neg]
    simp only [mul_one]
    calc
      2 * Real.pi * |x * ξ| ≤ 2 * Real.pi * (1 / (8 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 / 4 := by field_simp [Real.pi_ne_zero]; norm_num
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have h := Complex.norm_exp_sub_one_le hz1
  have he : e (-(x * ξ)) = Complex.exp z := by
    simp [e, z]
  rw [he]
  calc
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := h
    _ ≤ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ = 1 / 2 := by norm_num
theorem localKernel_phase_sub_one_mul_bound (ξ: ℝ) (hξ: |ξ| ≤ 1) (x: ℝ) :
    ‖(e (-(x * ξ)) - 1) * (localKernel x : ℂ)‖ ≤ (1 / 2) * localKernel x := by
  by_cases hk : localKernel x = 0
  · simp [hk]
  have hmem : x ∈ Function.support localKernel := Function.mem_support.mpr hk
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hx : |x| < 1 / (8 * Real.pi) := by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  have hphase := localKernel_phase_bound x ξ hξ hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (localKernel_nonneg x)]
  exact mul_le_mul_of_nonneg_right hphase (localKernel_nonneg x)
theorem localKernel_complex_integrable :
    Integrable (fun x : ℝ => (localKernel x : ℂ)) := by
  exact complexKernelSchwartz.integrable
theorem localKernel_phase_integrable (ξ: ℝ) :
    Integrable (fun x : ℝ => e (-(x * ξ)) * (localKernel x : ℂ)) := by
  have hk := localKernel_complex_integrable
  have hecont : Continuous (fun x : ℝ => e (-(x * ξ))) := by
    unfold e
    fun_prop
  exact hk.bdd_mul (c := 1) hecont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [e, Complex.norm_exp])
theorem localKernel_complex_integral :
    (∫ x : ℝ, (localKernel x : ℂ)) = 1 := by
  rw [integral_complex_ofReal, localKernel_integral]
  norm_num
theorem localKernelFourier_close_one (ξ: ℝ) (hξ: |ξ| ≤ 1) :
    ‖localKernelFourier ξ - 1‖ ≤ 1 / 2 := by
  have hk := localKernel_complex_integrable
  have hp := localKernel_phase_integrable ξ
  have hsub : Integrable (fun x : ℝ =>
      e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)) := hp.sub hk
  have hbound : Integrable (fun x : ℝ => (1 / 2) * localKernel x) := by
    simpa [mul_comm] using localKernel_integrable.const_mul (1 / 2)
  have heq : localKernelFourier ξ - 1 =
      ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) := by
    rw [localKernelFourier_eq_integral, ← localKernel_complex_integral,
      ← integral_sub hp hk]
  rw [heq]
  calc
    ‖∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)‖ ≤
        ∫ x : ℝ, ‖e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (1 / 2) * localKernel x := by
      apply integral_mono hsub.norm hbound
      intro x
      have h := localKernel_phase_sub_one_mul_bound ξ hξ x
      have he : e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) =
          (e (-(x * ξ)) - 1) * (localKernel x : ℂ) := by ring
      calc
        ‖e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)‖ =
            ‖(e (-(x * ξ)) - 1) * (localKernel x : ℂ)‖ := congrArg norm he
        _ ≤ (1 / 2) * localKernel x := h
    _ = 1 / 2 := by rw [integral_const_mul, localKernel_integral]; norm_num
theorem localKernelFourier_norm_lower (ξ: ℝ) (hξ: |ξ| ≤ 1) :
    1 / 2 ≤ ‖localKernelFourier ξ‖ := by
  have h := localKernelFourier_close_one ξ hξ
  have ht := norm_sub_le (localKernelFourier ξ) (localKernelFourier ξ - 1)
  have heq : localKernelFourier ξ - (localKernelFourier ξ - 1) = 1 := by ring
  rw [heq, norm_one] at ht
  linarith
def localConvolutionTerm (n: ℕ) (c: ℂ) (H v: ℝ): ℂ :=
  c * (localKernel (((n : ℝ) - v) / H) : ℂ)
def localConvolution (s: Finset ℕ) (a: ℕ → ℂ) (H v: ℝ): ℂ :=
  ∑ n ∈ s, localConvolutionTerm n (a n) H v
theorem localConvolution_support_subset (s: Finset ℕ) (a: ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) :
    Function.support (localConvolution s a H) ⊆
      Set.Icc (-(1 / (8 * Real.pi)) * H)
        (((s.sup id : ℕ) : ℝ) + (1 / (8 * Real.pi)) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < -(1 / (8 * Real.pi)) * H ∨
      ((s.sup id : ℕ) : ℝ) + (1 / (8 * Real.pi)) * H < v := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hvin
  have hzero : localConvolution s a H v = 0 := by
    unfold localConvolution
    apply Finset.sum_eq_zero
    intro n hn
    have hnle : n ≤ s.sup id := Finset.le_sup (f := id) hn
    have hrH : 0 < (1 / (8 * Real.pi)) * H := mul_pos (by positivity) hH
    have hrad : 1 / (8 * Real.pi) ≤ |((n : ℝ) - v) / H| := by
      have hdiff : 1 / (8 * Real.pi) * H ≤ |(n : ℝ) - v| := by
        rcases hvout with hleft | hright
        · have hpos : 0 < (n : ℝ) - v := by
            have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [hrH]
          rw [abs_of_pos hpos]
          nlinarith [hrH]
        · have hpos : 0 < v - (n : ℝ) := by
            have hnle' : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast hnle
            nlinarith [hrH]
          have hnle' : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast hnle
          have hsum : (n : ℝ) + (1 / (8 * Real.pi)) * H ≤
              ((s.sup id : ℕ) : ℝ) + (1 / (8 * Real.pi)) * H := by linarith
          have hmain : (n : ℝ) + (1 / (8 * Real.pi)) * H < v := hsum.trans_lt hright
          have hneg : (n : ℝ) - v < 0 := by linarith
          rw [abs_of_neg hneg]
          linarith [hmain]
      rw [abs_div, abs_of_pos hH]
      exact (le_div_iff₀ hH).2 hdiff
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ hrad]
  exact hv hzero
theorem localConvolution_contDiff (s: Finset ℕ) (a: ℕ → ℂ) (H: ℝ) :
    ContDiff ℝ ∞ (localConvolution s a H) := by
  unfold localConvolution
  apply ContDiff.sum
  intro n hn
  have harg : ContDiff ℝ ∞ (fun v : ℝ => ((n : ℝ) - v) / H) := by fun_prop
  have hK : ContDiff ℝ ∞ (fun v : ℝ => localKernel (((n : ℝ) - v) / H)) :=
    localKernel_contDiff.comp harg
  have hKc : ContDiff ℝ ∞ (fun v : ℝ => (localKernel (((n : ℝ) - v) / H) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hK
  simpa [localConvolutionTerm] using contDiff_const.mul hKc
theorem localConvolutionTerm_support_subset (n: ℕ) (c: ℂ) (H: ℝ)
    (hH : 0 < H) :
    Function.support (localConvolutionTerm n c H) ⊆
      Set.Icc ((n : ℝ) - (1 / (8 * Real.pi)) * H)
        ((n : ℝ) + (1 / (8 * Real.pi)) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < (n : ℝ) - (1 / (8 * Real.pi)) * H ∨
      (n : ℝ) + (1 / (8 * Real.pi)) * H < v := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hvin
  have hrad : 1 / (8 * Real.pi) ≤ |((n : ℝ) - v) / H| := by
    have hrH : 0 < (1 / (8 * Real.pi)) * H := mul_pos (by positivity) hH
    have hdiff : (1 / (8 * Real.pi)) * H ≤ |(n : ℝ) - v| := by
      rcases hvout with hleft | hright
      · have hpos : 0 < (n : ℝ) - v := by linarith [hrH]
        rw [abs_of_pos hpos]
        linarith [hrH]
      · have hpos : 0 < v - (n : ℝ) := by linarith [hrH]
        have hneg : (n : ℝ) - v < 0 := by linarith [hpos]
        rw [abs_of_neg hneg]
        linarith [hrH]
    rw [abs_div, abs_of_pos hH]
    exact (le_div_iff₀ hH).2 hdiff
  have hzero : localConvolutionTerm n c H v = 0 := by
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ hrad]
  exact hv hzero
theorem localConvolutionTerm_contDiff (n: ℕ) (c: ℂ) (H: ℝ) :
    ContDiff ℝ ∞ (localConvolutionTerm n c H) := by
  unfold localConvolutionTerm
  have harg : ContDiff ℝ ∞ (fun v : ℝ => ((n : ℝ) - v) / H) := by fun_prop
  have hK : ContDiff ℝ ∞ (fun v : ℝ => localKernel (((n : ℝ) - v) / H)) :=
    localKernel_contDiff.comp harg
  have hKc : ContDiff ℝ ∞ (fun v : ℝ => (localKernel (((n : ℝ) - v) / H) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hK
  simpa using contDiff_const.mul hKc
theorem localConvolutionTerm_integrable (n: ℕ) (c: ℂ) (H: ℝ)
    (hH : 0 < H) : Integrable (localConvolutionTerm n c H) := by
  have hcs : HasCompactSupport (localConvolutionTerm n c H) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (localConvolutionTerm_support_subset n c H hH)
  exact (localConvolutionTerm_contDiff n c H).continuous.integrable_of_hasCompactSupport hcs
theorem localConvolutionTerm_phase_integrable (n: ℕ) (c: ℂ) (H θ: ℝ)
    (hH : 0 < H) :
    Integrable (fun v : ℝ => e (-(v * θ)) * localConvolutionTerm n c H v) := by
  have hterm := localConvolutionTerm_integrable n c H hH
  have hecont : Continuous (fun v : ℝ => e (-(v * θ))) := by
    unfold e
    fun_prop
  exact hterm.bdd_mul (c := 1) hecont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simp [e, Complex.norm_exp])
theorem localConvolutionTerm_fourier (n: ℕ) (c: ℂ) (H θ: ℝ)
    (hH : 0 < H) :
    (∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v) =
      c * e (-((n : ℝ) * θ)) * (H : ℂ) * localKernelFourier (-(H * θ)) := by
  let g : ℝ → ℂ := fun u => e (u * (H * θ)) * (localKernel u : ℂ)
  have hphase (v : ℝ) :
      e (-(v * θ)) * localConvolutionTerm n c H v =
        c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
    have harg : -(v * θ) = -((n : ℝ) * θ) +
        (((n : ℝ) - v) / H) * (H * θ) := by
      field_simp [hH.ne']
      ring
    unfold localConvolutionTerm g
    rw [harg, e_add]
    ring
  have htermIntegral :
      (∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v) =
        c * e (-((n : ℝ) * θ)) * (∫ v : ℝ, g (((n : ℝ) - v) / H)) := by
    calc
      _ = ∫ v : ℝ, c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
        apply integral_congr_ae
        filter_upwards with v
        exact hphase v
      _ = _ := by rw [integral_const_mul]
  have hsubst : (∫ v : ℝ, g (((n : ℝ) - v) / H)) =
      (H : ℂ) * (∫ u : ℝ, g u) := by
    have hshift : (∫ v : ℝ, g (-(v - (n : ℝ)) / H)) =
        ∫ v : ℝ, g (-v / H) := by
      simpa [sub_eq_add_neg] using
        (MeasureTheory.integral_add_right_eq_self
          (fun v : ℝ => g (-v / H)) (-(n : ℝ)))
    have hscale : (∫ v : ℝ, g (-v / H)) =
        |(-1 / H : ℝ)⁻¹| • (∫ u : ℝ, g u) := by
      have heq : (fun v : ℝ => g (-v / H)) = fun v => g ((-1 / H) * v) := by
        funext v
        congr 1
        ring
      rw [heq, MeasureTheory.Measure.integral_comp_mul_left]
    calc
      _ = ∫ v : ℝ, g (-(v - (n : ℝ)) / H) := by
        apply integral_congr_ae
        filter_upwards with v
        congr 1
        ring
      _ = ∫ v : ℝ, g (-v / H) := hshift
      _ = |(-1 / H : ℝ)⁻¹| • (∫ u : ℝ, g u) := hscale
      _ = (H : ℂ) * (∫ u : ℝ, g u) := by
        have hinv : (-1 / H : ℝ)⁻¹ = -H := by field_simp
        rw [hinv, abs_neg, abs_of_pos hH]
        simp
  have hg : (∫ u : ℝ, g u) = localKernelFourier (-(H * θ)) := by
    rw [localKernelFourier_eq_integral]
    apply integral_congr_ae
    filter_upwards with u
    change e (u * (H * θ)) * (localKernel u : ℂ) =
      e (-(u * (-(H * θ)))) * (localKernel u : ℂ)
    congr 1
    congr 1
    ring
  rw [htermIntegral, hsubst, hg]
  ring
noncomputable def localConvolutionSchwartz (s : Finset ℕ) (a : ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc
      (localConvolution_support_subset s a H hH)).toSchwartzMap
    (localConvolution_contDiff s a H)
set_option maxHeartbeats 800000 in
private theorem energySchwartz_apply (s: Finset ℕ) (a: ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) (v : ℝ) :
    localConvolutionSchwartz s a H hH v = localConvolution s a H v := rfl
theorem fourierSchwartz_eq_e_integral (f: 𝓢(ℝ, ℂ)) (θ: ℝ) :
    (𝓕 f) θ = ∫ v : ℝ, e (-(v * θ)) * f v := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with v
  apply congrArg (fun z : ℂ => Complex.exp z * f v)
  push_cast
  ring
theorem localConvolutionFourier_eq (s: Finset ℕ) (a: ℕ → ℂ)
    (H θ : ℝ) (hH : 0 < H) :
    (𝓕 (localConvolutionSchwartz s a H hH)) θ =
      (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
  rw [fourierSchwartz_eq_e_integral]
  calc
    _ = ∫ v : ℝ, ∑ n ∈ s,
        e (-(v * θ)) * localConvolutionTerm n (a n) H v := by
      apply integral_congr_ae
      filter_upwards with v
      change e (-(v * θ)) *
          (∑ n ∈ s, localConvolutionTerm n (a n) H v) =
        ∑ n ∈ s, e (-(v * θ)) * localConvolutionTerm n (a n) H v
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s, ∫ v : ℝ,
        e (-(v * θ)) * localConvolutionTerm n (a n) H v :=
      integral_finsetSum s (fun n hn => localConvolutionTerm_phase_integrable n (a n) H θ hH)
    _ = ∑ n ∈ s,
        a n * e (-((n : ℝ) * θ)) * (H : ℂ) * localKernelFourier (-(H * θ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact localConvolutionTerm_fourier n (a n) H θ hH
    _ = (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
      rw [localAdditivePolynomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hfreq : -((n : ℝ) * θ) = (-θ) * (n : ℝ) := by ring
      rw [hfreq]
      ring
@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp]
@[simp] theorem norm_mellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]
theorem continuous_localAdditivePolynomial (s: Finset ℕ) (a: ℕ → ℂ) :
    Continuous (localAdditivePolynomial s a) := by
  unfold localAdditivePolynomial
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by
    unfold e
    fun_prop))
theorem integrable_norm_sq_schwartz (f: 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => ‖f x‖ ^ 2) := by
  have hnorm : Integrable (fun x : ℝ => ‖f x‖) := f.integrable.norm
  have hbound (x : ℝ) : ‖‖f x‖‖ ≤ (SchwartzMap.seminorm ℝ 0 0) f := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact SchwartzMap.norm_le_seminorm ℝ f x
  have hsq := hnorm.bdd_mul (f.continuous.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)
  simpa [pow_two] using hsq
private theorem boundReflectedIntegral (a: ℝ) (ha: 0 ≤ a) (f g: ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hi : Integrable g)
    (hn : ∀ x, 0 ≤ g x) (hb : ∀ x ∈ Set.Icc (-a) a, f (-x) ≤ g x) :
    (∫ x in (-a)..a, f x) ≤ ∫ x, g x := by
  have hab : -a ≤ a := neg_le_self ha
  have hs := intervalIntegral.integral_comp_neg (f := f) (a := -a) (b := a)
  simp only [neg_neg] at hs
  have hmono : (∫ x in (-a)..a, f (-x)) ≤ ∫ x in (-a)..a, g x := intervalIntegral.integral_mono_on hab
    ((hf.comp continuous_neg).intervalIntegrable (-a) a) (hg.intervalIntegrable (-a) a) hb
  have hset : (∫ x in Set.Ioc (-a) a, g x) ≤ ∫ x, g x :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall hn)
  have he : (∫ x in (-a)..a, g x) = ∫ x in Set.Ioc (-a) a, g x := intervalIntegral.integral_of_le hab
  exact hs.symm.le.trans (hmono.trans (he.le.trans hset))

private theorem integrateEnergyBand (H: ℝ) (hH: 0 < H) (D: ℝ → ℂ) (hD: Continuous D)
    (F : 𝓢(ℝ, ℂ)) (hpoint : ∀ θ ∈ Set.Icc (-1 / H) (1 / H),
      ‖D (-θ)‖ ^ 2 ≤ 4 / H ^ 2 * ‖(𝓕 F) θ‖ ^ 2) :
    (∫ θ in (-1 / H)..(1 / H), ‖D θ‖ ^ 2) ≤ 4 / H ^ 2 * ∫ v : ℝ, ‖F v‖ ^ 2 := by
  let c : ℝ := 4 / H ^ 2
  let U : ℝ → ℝ := fun x => ‖(𝓕 F) x‖ ^ 2
  have hU : Continuous U := (𝓕 F).continuous.norm.pow 2
  have hiU : Integrable U := integrable_norm_sq_schwartz (𝓕 F)
  have hc : 0 ≤ c := div_nonneg (by norm_num) (sq_nonneg H)
  have hpoint' : ∀ θ ∈ Set.Icc (-(1 / H)) (1 / H), ‖D (-θ)‖ ^ 2 ≤ c * U θ := by
    simpa only [neg_div] using hpoint
  have hb := boundReflectedIntegral (1 / H) (one_div_nonneg.mpr hH.le)
    (fun x => ‖D x‖ ^ 2) (fun x => c * U x) (hD.norm.pow 2)
    (continuous_const.mul hU) (hiU.const_mul c) (fun x => mul_nonneg hc (sq_nonneg _)) hpoint'
  have he : (∫ x, c * U x) = c * ∫ v : ℝ, ‖F v‖ ^ 2 :=
    (integral_const_mul c U).trans (congrArg (fun z : ℝ => c * z) (SchwartzMap.integral_norm_sq_fourier F))
  simpa only [neg_div] using hb.trans_eq he

set_option maxHeartbeats 1000000 in
theorem localConvolution_energy_bound (s: Finset ℕ) (a: ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) :
    (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
      4 / H ^ 2 * (∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2) := by
  let lo : ℝ := -1 / H
  let hi : ℝ := 1 / H
  let F : 𝓢(ℝ, ℂ) := localConvolutionSchwartz s a H hH
  have hθBound (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) : |H * θ| ≤ 1 := by
    have hθabs : |θ| ≤ 1 / H := by
      have hθ' := hmem.1
      have hθ'' := hmem.2
      dsimp [lo, hi] at hθ' hθ''
      have hlow : -(1 / H) ≤ θ := by simpa only [neg_div] using hθ'
      exact abs_le.mpr ⟨hlow, hθ''⟩
    rw [abs_mul, abs_of_pos hH]
    calc
      H * |θ| ≤ H * (1 / H) := mul_le_mul_of_nonneg_left hθabs hH.le
      _ = 1 := by field_simp [hH.ne']
  have hpoint (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) :
      ‖localAdditivePolynomial s a (-θ)‖ ^ 2 ≤
        4 / H ^ 2 * ‖(𝓕 F) θ‖ ^ 2 := by
    have hlow := localKernelFourier_norm_lower (-(H * θ)) (by
      simpa only [abs_neg] using hθBound θ hmem)
    have hFEq : (𝓕 F) θ =
        (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
      exact localConvolutionFourier_eq s a H θ hH
    have hnorm : ‖(𝓕 F) θ‖ = H *
        ‖localKernelFourier (-(H * θ))‖ *
        ‖localAdditivePolynomial s a (-θ)‖ := by
      rw [hFEq, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH]
    have hlin : ‖localAdditivePolynomial s a (-θ)‖ ≤
        (2 / H) * ‖(𝓕 F) θ‖ := by
      rw [hnorm]
      have hK : 1 ≤ 2 * ‖localKernelFourier (-(H * θ))‖ := by linarith
      calc
        ‖localAdditivePolynomial s a (-θ)‖ = 1 * ‖localAdditivePolynomial s a (-θ)‖ := by ring
        _ ≤ (2 * ‖localKernelFourier (-(H * θ))‖) *
            ‖localAdditivePolynomial s a (-θ)‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
        _ = (2 / H) *
            (H * ‖localKernelFourier (-(H * θ))‖ *
              ‖localAdditivePolynomial s a (-θ)‖) := by
          field_simp [hH.ne']
    have hsq : ‖localAdditivePolynomial s a (-θ)‖ ^ 2 ≤
        ((2 / H) * ‖(𝓕 F) θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hcoef : (2 / H) ^ 2 = 4 / H ^ 2 := by field_simp [hH.ne']; ring
    rw [mul_pow] at hsq
    rw [hcoef] at hsq
    exact hsq
  have h := integrateEnergyBand H hH (localAdditivePolynomial s a)
    (continuous_localAdditivePolynomial s a) F hpoint
  simpa only [F, energySchwartz_apply] using h
theorem norm_dp_le (s: Finset ℕ) (a: ℕ → ℂ) (t: ℝ) :
    ‖dp s a t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  unfold dp
  calc
    ‖∑ n ∈ s, a n * mellin n t‖ ≤ ∑ n ∈ s, ‖a n * mellin n t‖ := norm_sum_le _ _
    _ = ∑ n ∈ s, ‖a n‖ := by simp [norm_mellin]
end Erdos821.P5Energy
end
end

section
noncomputable section
open scoped BigOperators ContDiff FourierTransform SchwartzMap Nat
open MeasureTheory
namespace Erdos821.P5Energy
open Blueprint.Analytic
def amp (c u: ℝ): ℂ := localKernelFourier (c * Real.exp (-u))
theorem amp_contDiff (c: ℝ): ContDiff ℝ ∞ (amp c) := by
  unfold amp
  exact localKernelFourier_contDiff.comp (by fun_prop)
theorem localKernelFourier_iter_bound (N: ℕ): ∃ C: ℝ, 0 < C ∧ ∀ i ≤ 2, ∀ ξ: ℝ,
    ‖iteratedFDeriv ℝ i localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  obtain ⟨C0, hC0, h0⟩ := localKernelFourier_iterated_decay 0 N
  obtain ⟨C1, hC1, h1⟩ := localKernelFourier_iterated_decay 1 N
  obtain ⟨C2, hC2, h2⟩ := localKernelFourier_iterated_decay 2 N
  refine ⟨C0 + C1 + C2, by positivity, ?_⟩
  intro i hi ξ
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hp : 0 < (1 + |ξ|) ^ N := by positivity
  interval_cases i
  · exact (h0 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  · exact (h1 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  · exact (h2 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
theorem iteratedDeriv_scaled_exp (c: ℝ) (k: ℕ) (u: ℝ) :
    iteratedDeriv k (fun u : ℝ => c * Real.exp (-u)) u = c * ((-1) ^ k * Real.exp (-u)) := by
  have heq : (fun u : ℝ => c * Real.exp (-u)) = fun u => c * Real.exp ((-1) * u) := by
    funext x; congr 2; ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  ring_nf
theorem amp_iter_bound (N: ℕ): ∃ B: ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u: ℝ,
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c * Real.exp (-u)|) ^ N := by
  obtain ⟨C, hC, hbound⟩ := localKernelFourier_iter_bound (N + 2)
  refine ⟨2 * C, by positivity, ?_⟩
  intro i hi c u
  set x : ℝ := c * Real.exp (-u) with hx
  set D : ℝ := 1 + |x| with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [abs_nonneg x]
  have hDpos : 0 < D := by linarith
  have hf : ContDiff ℝ ∞ (fun u : ℝ => c * Real.exp (-u)) := by fun_prop
  have hcomp := norm_iteratedFDeriv_comp_le (g := localKernelFourier)
    (f := fun u : ℝ => c * Real.exp (-u)) (n := i) localKernelFourier_contDiff hf
    (by exact_mod_cast le_top) u (C := C / D ^ (N + 2)) (D := D)
    (fun k hk => by simpa [hD, hx] using hbound k (hk.trans hi) x)
    (fun k hk1 hk2 => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_scaled_exp]
      have hnorm : ‖c * ((-1) ^ k * Real.exp (-u))‖ = |x| := by
        rw [hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hnorm]
      calc |x| ≤ D := by rw [hD]; linarith
        _ ≤ D ^ k := le_self_pow₀ hD1 (by omega))
  have hamp : amp c = localKernelFourier ∘ (fun u : ℝ => c * Real.exp (-u)) := rfl
  rw [hamp]
  refine hcomp.trans ?_
  have hfact : (i ! : ℝ) ≤ 2 := by
    interval_cases i <;> norm_num [Nat.factorial]
  have hpowi : D ^ i ≤ D ^ 2 := pow_le_pow_right₀ hD1 hi
  have hsplit : D ^ (N + 2) = D ^ N * D ^ 2 := pow_add D N 2
  have hDN : 0 < D ^ N := pow_pos hDpos N
  have hD2 : 0 < D ^ 2 := pow_pos hDpos 2
  calc (i ! : ℝ) * (C / D ^ (N + 2)) * D ^ i ≤ 2 * (C / D ^ (N + 2)) * D ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfact (by positivity)) hpowi
          (by positivity) (by positivity)
    _ = 2 * C / D ^ N := by
        rw [hsplit]; field_simp
theorem amp_iter_bound_le_two (N: ℕ): ∃ B: ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u: ℝ, u ≤ 2 →
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c|) ^ N := by
  obtain ⟨B, hB, hbound⟩ := amp_iter_bound N
  refine ⟨B * Real.exp 2 ^ N, by positivity, ?_⟩
  intro i hi c u hu
  refine (hbound i hi c u).trans ?_
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have heu : Real.exp u ≤ Real.exp 2 := Real.exp_le_exp.mpr hu
  have he1 : 1 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2; linarith
  have hcx : 1 + |c| ≤ Real.exp 2 * (1 + |c * Real.exp (-u)|) := by
    have hc : |c| = |c * Real.exp (-u)| * Real.exp u := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, he, mul_one]
    rw [hc]
    have h0 : 0 ≤ |c * Real.exp (-u)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left heu h0]
  have hpos : 0 < 1 + |c * Real.exp (-u)| := by positivity
  have hpow : (1 + |c|) ^ N ≤ Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcx N
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc B * (1 + |c|) ^ N ≤ B * (Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N) :=
        mul_le_mul_of_nonneg_left hpow hB.le
    _ = B * Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N := by ring
theorem choose_sum_bound {n: ℕ} (hn: n ≤ 2) (a b: ℕ → ℝ) (A B: ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ i ≤ n, a i ≤ A) (hb : ∀ i ≤ n, b i ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 4 * A * B := by
  have hA : 0 ≤ A := (ha0 0).trans (ha 0 (Nat.zero_le _))
  have hB : 0 ≤ B := (hb0 0).trans (hb 0 (Nat.zero_le _))
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        apply mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (by positivity))
          (hb (n - i) (Nat.sub_le n i)) (hb0 _) (by positivity)
    _ = (2 : ℝ) ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        have := Nat.sum_range_choose n
        exact_mod_cast this
    _ ≤ 4 * A * B := by
        have : (2 : ℝ) ^ n ≤ 4 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hA) hB
theorem mul_iter_bound {f g: ℝ → ℂ} (hf: ContDiff ℝ ∞ f) (hg: ContDiff ℝ ∞ g) (u: ℝ)
    {A B : ℝ} (hA : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hB : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g u‖ ≤ B) :
    ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun y => f y * g y) u‖ ≤ 4 * A * B := by
  intro n hn
  refine (norm_iteratedFDeriv_mul_le hf hg u (by exact_mod_cast le_top)).trans ?_
  exact choose_sum_bound hn (fun i => ‖iteratedFDeriv ℝ i f u‖)
    (fun i => ‖iteratedFDeriv ℝ i g u‖) A B (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i hi => hA i (hi.trans hn)) (fun i hi => hB i (hi.trans hn))
theorem iteratedFDeriv_eq_zero_of_notMem {g: ℝ → ℂ}
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) (i : ℕ) {u : ℝ} (hu : u ∉ Set.Icc (-2 : ℝ) 2) :
    iteratedFDeriv ℝ i g u = 0 := by
  have hts : tsupport g ⊆ Set.Icc (-2) 2 := closure_minimal hsupp isClosed_Icc
  by_contra hne
  exact hu (hts (support_iteratedFDeriv_subset i (Function.mem_support.mpr hne)))
theorem iteratedDeriv_eq_zero_of_notMem {g: ℝ → ℂ}
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) (i : ℕ) {u : ℝ} (hu : u ∉ Set.Icc (-2 : ℝ) 2) :
    iteratedDeriv i g u = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_eq_zero_of_notMem hsupp i hu, norm_zero]
theorem norm_fourier_le_of_support {f: ℝ → ℂ} (hsupp: ∀ u ∉ Set.Icc (-2: ℝ) 2, f u = 0)
    {A : ℝ} (hA : ∀ u, ‖f u‖ ≤ A) (η : ℝ) : ‖𝓕 f η‖ ≤ 4 * A := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2 : ℝ) 2)
    (fun u hu => by simp [hsupp u hu])]
  have hfin : volume (Set.Icc (-2 : ℝ) 2) < ⊤ := by simp [Real.volume_Icc]
  refine (norm_setIntegral_le_of_norm_le_const hfin (C := A) (fun u _ => ?_)).trans ?_
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hA u
  · have : volume.real (Set.Icc (-2 : ℝ) 2) = 4 := by
      simp [Measure.real, Real.volume_Icc]; norm_num
    rw [this]; linarith
theorem fourier_decay_of_compact {g: ℝ → ℂ} (hg: ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) {A : ℝ}
    (hA : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i g u‖ ≤ A) (η : ℝ) :
    (1 + (2 * Real.pi * η) ^ 2) * ‖𝓕 g η‖ ≤ 8 * A := by
  have hzero : ∀ n : ℕ, ∀ u ∉ Set.Icc (-2 : ℝ) 2, iteratedDeriv n g u = 0 :=
    fun n u hu => iteratedDeriv_eq_zero_of_notMem hsupp n hu
  have hbd : ∀ n ≤ 2, ∀ u, ‖iteratedDeriv n g u‖ ≤ A := by
    intro n hn u
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hA n hn u
  have hint : ∀ n : ℕ, Integrable (iteratedDeriv n g) := by
    intro n
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)
    · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro u hu
      by_contra hnot
      exact hu (hzero n u hnot)
  have h0 : ‖𝓕 g η‖ ≤ 4 * A := by
    have := norm_fourier_le_of_support (f := iteratedDeriv 0 g) (hzero 0) (hbd 0 (by norm_num)) η
    simpa using this
  have h2 : ‖𝓕 (iteratedDeriv 2 g) η‖ ≤ 4 * A :=
    norm_fourier_le_of_support (hzero 2) (hbd 2 le_rfl) η
  have hF := Real.fourier_iteratedDeriv (f := g) (N := 2) (n := 2) (hg.of_le (by exact_mod_cast le_top))
    (fun n _ => hint n) le_rfl
  rw [hF] at h2
  have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ 2 • 𝓕 g η‖ =
      (2 * Real.pi * η) ^ 2 * ‖𝓕 g η‖ := by
    rw [norm_smul, norm_pow]
    congr 1
    have : ‖2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)‖ = |2 * Real.pi * η| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      simp
    rw [this, sq_abs]
  simp only at h2
  rw [hnorm] at h2
  nlinarith
def gfun (c c' u: ℝ): ℂ := logCompactWeight u * (amp c u * (starRingEnd ℂ) (amp c' u))
theorem conj_amp_eq (c: ℝ) :
    (fun u => (starRingEnd ℂ) (amp c u)) = (Complex.conjLIE : ℂ → ℂ) ∘ amp c := by
  funext u; simp
theorem conj_amp_contDiff (c: ℝ): ContDiff ℝ ∞ (fun u => (starRingEnd ℂ) (amp c u)) := by
  rw [conj_amp_eq]
  exact Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp (amp_contDiff c)
theorem gfun_contDiff (c c' : ℝ): ContDiff ℝ ∞ (gfun c c') :=
  logCompactWeight_contDiff.mul ((amp_contDiff c).mul (conj_amp_contDiff c'))
theorem gfun_support (c c' : ℝ): Function.support (gfun c c') ⊆ Set.Icc (-2) 2 := by
  intro u hu
  apply logCompactWeight_support_subset
  intro hz
  apply hu
  simp [gfun, hz]
theorem gfun_iter_bound (N: ℕ): ∃ A: ℝ, 0 < A ∧ ∀ c c' : ℝ, ∀ i ≤ 2, ∀ u: ℝ,
    ‖iteratedFDeriv ℝ i (gfun c c') u‖ ≤ A / ((1 + |c|) ^ N * (1 + |c'|) ^ N) := by
  obtain ⟨B, hB, hamp⟩ := amp_iter_bound_le_two N
  let W : ℝ := SchwartzMap.seminorm ℝ 0 0 logCompactWeightSchwartz +
    SchwartzMap.seminorm ℝ 0 1 logCompactWeightSchwartz +
    SchwartzMap.seminorm ℝ 0 2 logCompactWeightSchwartz
  have hW0 : 0 ≤ W := by positivity
  refine ⟨16 * (W + 1) * B ^ 2, by positivity, ?_⟩
  intro c c' i hi u
  have hpc : 0 < (1 + |c|) ^ N := by positivity
  have hpc' : 0 < (1 + |c'|) ^ N := by positivity
  by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
  · have hu2 : u ≤ 2 := hu.2
    have hw : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k logCompactWeight u‖ ≤ W := by
      intro k hk
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (logCompactWeight_deriv_bound k u).trans ?_
      have h0 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) logCompactWeightSchwartz
      have h1 := apply_nonneg (SchwartzMap.seminorm ℝ 0 1) logCompactWeightSchwartz
      have h2 := apply_nonneg (SchwartzMap.seminorm ℝ 0 2) logCompactWeightSchwartz
      interval_cases k <;> simp only [W] <;> linarith
    have hconj : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun u => (starRingEnd ℂ) (amp c' u)) u‖ ≤
        B / (1 + |c'|) ^ N := by
      intro k hk
      rw [conj_amp_eq, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
      exact hamp k hk c' u hu2
    have hprod := mul_iter_bound (amp_contDiff c) (conj_amp_contDiff c') u
      (fun k hk => hamp k hk c u hu2) hconj
    have hall := mul_iter_bound logCompactWeight_contDiff
      ((amp_contDiff c).mul (conj_amp_contDiff c')) u hw hprod i hi
    refine hall.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hexp : 4 * W * (4 * (B / (1 + |c|) ^ N) * (B / (1 + |c'|) ^ N)) *
        ((1 + |c|) ^ N * (1 + |c'|) ^ N) = 16 * W * B ^ 2 := by
      field_simp
      ring
    rw [hexp]
    nlinarith [sq_nonneg B]
  · rw [iteratedFDeriv_eq_zero_of_notMem (gfun_support c c') i hu, norm_zero]
    positivity
end Erdos821.P5Energy
end
end

section
noncomputable section
open scoped BigOperators ContDiff FourierTransform
open MeasureTheory
namespace Erdos821.P5Energy
open Blueprint.Analytic
def phase (x: ℝ): ℂ := Complex.exp ((x: ℂ) * Complex.I)
@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp_ofReal_mul_I]
theorem continuous_phase: Continuous phase := by
  unfold phase; fun_prop
def ampE (h t u: ℝ): ℂ := amp (h * t / (2 * Real.pi)) u * phase (-(t * u))
def omega (h: ℝ) (N: ℕ) (t: ℝ): ℝ := ((1 + |h * t|) ^ N)⁻¹
def kern (ξ: ℝ): ℝ := (1 + ξ ^ 2)⁻¹
theorem omega_nonneg (h: ℝ) (N: ℕ) (t: ℝ): 0 ≤ omega h N t := by
  unfold omega; positivity
theorem omega_le_one (h: ℝ) (N: ℕ) (t: ℝ): omega h N t ≤ 1 := by
  unfold omega
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by linarith [abs_nonneg (h * t)])
theorem continuous_omega (h: ℝ) (N: ℕ): Continuous (omega h N) := by
  exact (show Continuous (fun t : ℝ => (1 + |h * t|) ^ N) by fun_prop).inv₀
    (fun t => by change (1 + |h * t|) ^ N ≠ 0; positivity)
theorem integrable_omega {h: ℝ} (hh: h ≠ 0) {N: ℕ} (hN: 2 ≤ N) :
    Integrable (omega h N) := by
  have hint : Integrable (fun t : ℝ => (1 + (h * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' hh
  refine hint.mono' (continuous_omega h N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (omega_nonneg h N t)]
  unfold omega
  apply inv_anti₀ (by positivity)
  have h1 : 1 ≤ 1 + |h * t| := by linarith [abs_nonneg (h * t)]
  calc 1 + (h * t) ^ 2 ≤ (1 + |h * t|) ^ 2 := by
        nlinarith [sq_abs (h * t), abs_nonneg (h * t)]
    _ ≤ (1 + |h * t|) ^ N := pow_le_pow_right₀ h1 hN
theorem kern_nonneg (ξ: ℝ): 0 ≤ kern ξ := by unfold kern; positivity
theorem continuous_kern: Continuous kern := by
  exact (show Continuous (fun t : ℝ => 1 + t ^ 2) by fun_prop).inv₀
    (fun t => by change 1 + t ^ 2 ≠ 0; positivity)
theorem integrable_kern: Integrable kern := integrable_inv_one_add_sq
theorem integral_kern_sub (t: ℝ): ∫ t' : ℝ, kern (t - t') = Real.pi := by
  rw [integral_sub_left_eq_self (fun x => kern x) volume t]
  exact integral_univ_inv_one_add_sq
def Mker (h t t' : ℝ): ℂ :=
  ∫ u : ℝ, logCompactWeight u * (ampE h t u * (starRingEnd ℂ) (ampE h t' u))
set_option maxHeartbeats 800000 in
theorem Mker_eq_fourier (h t t' : ℝ) :
    Mker h t t' = 𝓕 (gfun (h * t / (2 * Real.pi)) (h * t' / (2 * Real.pi)))
      ((t - t') / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Mker]
  apply integral_congr_ae
  filter_upwards with u
  have he : phase (-(t * u)) * (starRingEnd ℂ) (phase (-(t' * u))) =
      Complex.exp (((-2 * Real.pi * u * ((t - t') / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [smul_eq_mul, ← he]
  unfold ampE gfun
  rw [map_mul]
  ring
theorem Mker_bound (N: ℕ): ∃ Cm: ℝ, 0 < Cm ∧ ∀ h t t' : ℝ,
    ‖Mker h t t'‖ ≤ Cm * (omega h N t * omega h N t') * kern (t - t') := by
  obtain ⟨A, hA, hg⟩ := gfun_iter_bound N
  refine ⟨8 * A * (2 * Real.pi) ^ N * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro h t t'
  set c := h * t / (2 * Real.pi) with hc
  set c' := h * t' / (2 * Real.pi) with hc'
  have hpc : 0 < (1 + |c|) ^ N := by positivity
  have hpc' : 0 < (1 + |c'|) ^ N := by positivity
  have hdec := fourier_decay_of_compact (gfun_contDiff c c') (gfun_support c c')
    (A := A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) (fun i hi u => hg c c' i hi u)
    ((t - t') / (2 * Real.pi))
  have h2pi : 2 * Real.pi * ((t - t') / (2 * Real.pi)) = t - t' := by
    field_simp
  rw [h2pi, ← Mker_eq_fourier] at hdec
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : ∀ x : ℝ, (1 + |h * x|) ^ N ≤
      (2 * Real.pi) ^ N * (1 + |h * x / (2 * Real.pi)|) ^ N := by
    intro x
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : |h * x| = 2 * Real.pi * |h * x / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      field_simp
    rw [this]
    nlinarith [abs_nonneg (h * x / (2 * Real.pi))]
  have hw : ∀ x : ℝ, ((1 + |h * x / (2 * Real.pi)|) ^ N)⁻¹ ≤
      (2 * Real.pi) ^ N * omega h N x := by
    intro x
    unfold omega
    have hp1 : 0 < (1 + |h * x|) ^ N := by positivity
    have hp2 : 0 < (1 + |h * x / (2 * Real.pi)|) ^ N := by positivity
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hp2, div_mul_eq_mul_div, le_div_iff₀ hp1]
    linarith [hscale x]
  have hk : 0 < 1 + (t - t') ^ 2 := by positivity
  have hM : ‖Mker h t t'‖ ≤ 8 * (A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) * kern (t - t') := by
    unfold kern
    rw [← div_eq_mul_inv, le_div_iff₀ hk]
    linarith
  refine hM.trans ?_
  have hwc := hw t
  have hwc' := hw t'
  rw [← hc] at hwc
  rw [← hc'] at hwc'
  have hprod : A / ((1 + |c|) ^ N * (1 + |c'|) ^ N) ≤
      A * ((2 * Real.pi) ^ N * omega h N t) * ((2 * Real.pi) ^ N * omega h N t') := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hwc hwc' (by positivity) (mul_nonneg (by positivity) (omega_nonneg _ _ _))) hA.le
  have hk0 := kern_nonneg (t - t')
  calc 8 * (A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) * kern (t - t') ≤
      8 * (A * ((2 * Real.pi) ^ N * omega h N t) * ((2 * Real.pi) ^ N * omega h N t')) *
        kern (t - t') := by gcongr
    _ = _ := by ring
end Erdos821.P5Energy
end
end

section
noncomputable section
open scoped BigOperators ContDiff FourierTransform ComplexConjugate
open MeasureTheory
namespace Erdos821.P5Energy
open Blueprint.Analytic
theorem inv_scale_le_omega (h: ℝ) (N: ℕ) (x: ℝ) :
    ((1 + |h * x / (2 * Real.pi)|) ^ N)⁻¹ ≤ (2 * Real.pi) ^ N * omega h N x := by
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : (1 + |h * x|) ^ N ≤ (2 * Real.pi) ^ N * (1 + |h * x / (2 * Real.pi)|) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : |h * x| = 2 * Real.pi * |h * x / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      field_simp
    rw [this]
    nlinarith [abs_nonneg (h * x / (2 * Real.pi))]
  unfold omega
  have hp1 : 0 < (1 + |h * x|) ^ N := by positivity
  have hp2 : 0 < (1 + |h * x / (2 * Real.pi)|) ^ N := by positivity
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hp2, div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith
theorem ampE_le_omega (N: ℕ): ∃ B: ℝ, 0 < B ∧ ∀ h t u: ℝ, u ≤ 2 →
    ‖ampE h t u‖ ≤ B * omega h N t := by
  obtain ⟨B, hB, hamp⟩ := amp_iter_bound_le_two N
  refine ⟨B * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro h t u hu
  have h0 := hamp 0 (by norm_num) (h * t / (2 * Real.pi)) u hu
  rw [norm_iteratedFDeriv_zero] at h0
  rw [ampE, norm_mul, norm_phase, mul_one]
  refine h0.trans ?_
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_scale_le_omega h N t) hB.le
theorem logCompactWeight_integrable: Integrable logCompactWeight :=
  logCompactWeight_contDiff.continuous.integrable_of_hasCompactSupport
    logCompactWeight_hasCompactSupport
theorem logCutoff_nonneg (u: ℝ): 0 ≤ logCutoff u := logCutoffBump.nonneg
def EE (h: ℝ) (P: ℝ → ℂ) (u t: ℝ): ℂ := ampE h t u * P t
def FF (h: ℝ) (N: ℕ) (P: ℝ → ℂ) (t: ℝ): ℝ := omega h N t ^ 2 * ‖P t‖ ^ 2
set_option maxHeartbeats 800000 in
theorem weighted_energy_bound (N: ℕ) (hN: 2 ≤ N): ∃ C: ℝ, 0 < C ∧
    ∀ (h : ℝ), 0 < h → ∀ (P : ℝ → ℂ) (S : ℝ), Continuous P → (∀ t, ‖P t‖ ≤ S) →
      (∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖∫ t : ℝ, ampE h t u * P t‖ ^ 2) ≤
        C * ∫ t : ℝ, omega h N t * ‖P t‖ ^ 2 := by
  obtain ⟨Cm, hCm, hM⟩ := Mker_bound N
  obtain ⟨B, hB, hamp⟩ := ampE_le_omega N
  refine ⟨Cm * Real.pi, by positivity, ?_⟩
  intro h hh P S hP hS
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  set w := logCompactWeight with hw_def
  set E : ℝ → ℝ → ℂ := EE h P with hE_def
  set I : ℝ → ℂ := fun u => ∫ t, E u t with hI_def
  set F : ℝ → ℝ := FF h N P with hF_def
  have homega := integrable_omega hh.ne' hN
  have hKc : Continuous localKernelFourier := localKernelFourier_contDiff.continuous
  have hwc : Continuous w := logCompactWeight_contDiff.continuous
  have hEc : Continuous (fun q : ℝ × ℝ => E q.1 q.2) := by
    simp only [E, EE, ampE, amp, phase]
    fun_prop
  have hFc : Continuous F := by
    simp only [F]
    exact ((continuous_omega h N).pow 2).mul (hP.norm.pow 2)
  have hEb : ∀ u t, w u ≠ 0 → ‖E u t‖ ≤ B * omega h N t * S := by
    intro u t hu
    have hu2 : u ≤ 2 := (logCompactWeight_support_subset (Function.mem_support.mpr hu)).2
    simp only [E, EE, norm_mul]
    exact mul_le_mul (hamp h t u hu2) (hS t) (norm_nonneg _)
      (mul_nonneg hB.le (omega_nonneg _ _ _))
  have hkey : ∀ u, ((logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2 : ℝ) : ℂ) =
      w u * (I u * conj (I u)) := by
    intro u
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [w, logCompactWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  have hsq : ∀ u, I u * conj (I u) = ∫ p : ℝ × ℝ, E u p.1 * conj (E u p.2) := by
    intro u
    simp only [I]
    rw [← integral_conj, Measure.volume_eq_prod]
    exact (integral_prod_mul (E u) (fun t => conj (E u t))).symm
  let f3 : ℝ → ℝ × ℝ → ℂ := fun u p => w u * (E u p.1 * conj (E u p.2))
  have hint3 : Integrable (Function.uncurry f3) (volume.prod volume) := by
    have hmaj : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        ‖w q.1‖ * ((B * S) ^ 2 * (omega h N q.2.1 * omega h N q.2.2))) (volume.prod volume) := by
      refine logCompactWeight_integrable.norm.mul_prod
        (g := fun p : ℝ × ℝ => (B * S) ^ 2 * (omega h N p.1 * omega h N p.2)) ?_
      rw [Measure.volume_eq_prod]
      exact (homega.mul_prod homega).const_mul _
    refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [f3]
      have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => E q.1 q.2.1) :=
        hEc.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) (by fun_prop)
      have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => E q.1 q.2.2) :=
        hEc.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) (by fun_prop)
      exact (hwc.comp continuous_fst).mul (h1.mul (Complex.continuous_conj.comp h2))
    · simp only [Function.uncurry, f3, norm_mul, Complex.norm_conj]
      by_cases hw0 : w q.1 = 0
      · rw [hw0, norm_zero, zero_mul, zero_mul]
      · have e1 := hEb q.1 q.2.1 hw0
        have e2 := hEb q.1 q.2.2 hw0
        have : ‖E q.1 q.2.1‖ * ‖E q.1 q.2.2‖ ≤
            (B * S) ^ 2 * (omega h N q.2.1 * omega h N q.2.2) := by
          calc ‖E q.1 q.2.1‖ * ‖E q.1 q.2.2‖ ≤
              (B * omega h N q.2.1 * S) * (B * omega h N q.2.2 * S) :=
                mul_le_mul e1 e2 (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hB.le (omega_nonneg _ _ _)) hS0)
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have hinner : ∀ p : ℝ × ℝ, ∫ u, f3 u p = P p.1 * conj (P p.2) * Mker h p.1 p.2 := by
    intro p
    rw [Mker, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [f3, E, EE, map_mul]
    ring
  have hJ : ((∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, P p.1 * conj (P p.2) * Mker h p.1 p.2 := by
    rw [← integral_complex_ofReal]
    simp_rw [hkey, hsq]
    calc (∫ u, w u * ∫ p : ℝ × ℝ, E u p.1 * conj (E u p.2)) = ∫ u, ∫ p, f3 u p := by
          congr 1; funext u; rw [← integral_const_mul]
      _ = ∫ p, ∫ u, f3 u p := by
          exact integral_integral_swap hint3
      _ = _ := by congr 1; funext p; exact hinner p
  have hFint : Integrable F := by
    refine (homega.const_mul (S ^ 2)).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [F, FF]
    have ho := omega_nonneg h N t
    have ho1 := omega_le_one h N t
    have hPt : ‖P t‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS t) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc omega h N t ^ 2 * ‖P t‖ ^ 2 ≤ omega h N t * S ^ 2 := by
          apply mul_le_mul _ hPt (by positivity) ho
          nlinarith
      _ = S ^ 2 * omega h N t := by ring
  let G1 : ℝ × ℝ → ℝ := fun p => F p.1 * kern (p.1 - p.2)
  let G2 : ℝ × ℝ → ℝ := fun p => F p.2 * kern (p.1 - p.2)
  have hG1int : Integrable G1 (volume.prod volume) := by
    rw [integrable_prod_iff]
    · constructor
      · exact Filter.Eventually.of_forall fun t =>
          (integrable_kern.comp_sub_left t).const_mul (F t)
      · have : (fun t => ∫ t', ‖G1 (t, t')‖) = fun t => F t * Real.pi := by
          funext t
          simp only [G1]
          have hF0 : 0 ≤ F t := by simp only [F, FF]; positivity
          simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hF0 (kern_nonneg _))]
          rw [integral_const_mul, integral_kern_sub]
        rw [this]
        exact hFint.mul_const _
    · exact (hFc.comp continuous_fst |>.mul (continuous_kern.comp (by fun_prop))).aestronglyMeasurable
  have hG2eq : G2 = G1 ∘ Prod.swap := by
    funext p
    simp only [G1, G2, Function.comp, Prod.fst_swap, Prod.snd_swap, kern]
    congr 2
    ring
  have hG2int : Integrable G2 (volume.prod volume) := by
    rw [hG2eq]; exact hG1int.swap
  have hG1 : ∫ p, G1 p ∂(volume.prod volume) = Real.pi * ∫ t, F t := by
    rw [integral_prod G1 hG1int]
    simp only [G1]
    simp_rw [integral_const_mul, integral_kern_sub]
    rw [integral_mul_const]; ring
  have hG2 : ∫ p, G2 p ∂(volume.prod volume) = Real.pi * ∫ t, F t := by
    rw [hG2eq, ← hG1]
    exact integral_prod_swap G1
  have hpt : ∀ p : ℝ × ℝ, ‖P p.1 * conj (P p.2) * Mker h p.1 p.2‖ ≤
      Cm / 2 * (G1 p + G2 p) := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hMp := hM h p.1 p.2
    have hk := kern_nonneg (p.1 - p.2)
    have ha := mul_nonneg (norm_nonneg (P p.1)) (omega_nonneg h N p.1)
    have hb := mul_nonneg (norm_nonneg (P p.2)) (omega_nonneg h N p.2)
    have hamgm : (‖P p.1‖ * omega h N p.1) * (‖P p.2‖ * omega h N p.2) ≤
        ((‖P p.1‖ * omega h N p.1) ^ 2 + (‖P p.2‖ * omega h N p.2) ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P p.1‖ * omega h N p.1 - ‖P p.2‖ * omega h N p.2)]
    calc ‖P p.1‖ * ‖P p.2‖ * ‖Mker h p.1 p.2‖ ≤
        ‖P p.1‖ * ‖P p.2‖ * (Cm * (omega h N p.1 * omega h N p.2) * kern (p.1 - p.2)) :=
          mul_le_mul_of_nonneg_left hMp (by positivity)
      _ = Cm * kern (p.1 - p.2) *
          ((‖P p.1‖ * omega h N p.1) * (‖P p.2‖ * omega h N p.2)) := by ring
      _ ≤ Cm * kern (p.1 - p.2) *
          (((‖P p.1‖ * omega h N p.1) ^ 2 + (‖P p.2‖ * omega h N p.2) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = Cm / 2 * (G1 p + G2 p) := by simp only [G1, G2, F, FF]; ring
  have hnorm : ‖∫ p : ℝ × ℝ, P p.1 * conj (P p.2) * Mker h p.1 p.2‖ ≤
      Cm * Real.pi * ∫ t, F t := by
    rw [Measure.volume_eq_prod]
    refine (norm_integral_le_of_norm_le ((hG1int.add hG2int).const_mul (Cm / 2))
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul]
    change Cm / 2 * ∫ a, (G1 a + G2 a) ∂(volume.prod volume) = _
    rw [integral_add hG1int hG2int, hG1, hG2]
    ring
  have hJle : (∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2) ≤ Cm * Real.pi * ∫ t, F t := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hJ]
    exact hnorm
  have hFle : ∫ t, F t ≤ ∫ t, omega h N t * ‖P t‖ ^ 2 := by
    apply integral_mono hFint
    · refine (homega.const_mul (S ^ 2)).mono'
        ((continuous_omega h N).mul (hP.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      have ho := omega_nonneg h N t
      have hPt : ‖P t‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS t) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith
    · intro t
      simp only [F, FF]
      have ho := omega_nonneg h N t
      have ho1 := omega_le_one h N t
      have : omega h N t ^ 2 ≤ omega h N t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
  exact hJle.trans (mul_le_mul_of_nonneg_left hFle (by positivity))
end Erdos821.P5Energy
end
end

section
noncomputable section
open scoped BigOperators ContDiff
open MeasureTheory
namespace Erdos821.P5Energy
open Blueprint.Analytic
theorem kernelRadius_lt: 1 / (8 * Real.pi) < 1 / 4 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
theorem localKernel_eq_zero_of_far (x: ℝ) (hx: 1 / 4 ≤ |x|): localKernel x = 0 :=
  localKernel_eq_zero_of_radius x (kernelRadius_lt.le.trans hx)
theorem localKernel_continuous: Continuous localKernel := localKernel_contDiff.continuous
theorem localKernel_lipschitz: ∃ L: NNReal, LipschitzWith L localKernel :=
  ContDiff.lipschitzWith_of_hasCompactSupport localKernel_hasCompactSupport localKernel_contDiff
    (by simp)
theorem kernels_vanish_far {Y H n v: ℝ} (hY: 0 < Y) (hH: 0 < H) (hHY: H ≤ Y / 10)
    (hv1 : Y / 2 ≤ v) (hn1 : Y ≤ n) (hn2 : n ≤ 2 * Y) (hfar : H < |n - v|) :
    localKernel ((n - v) / H) = 0 ∧ localKernel (v * Real.log (n / v) / H) = 0 := by
  have hv : 0 < v := by linarith
  have hn : 0 < n := by linarith
  constructor
  · apply localKernel_eq_zero_of_far
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    linarith
  · apply localKernel_eq_zero_of_far
    rw [abs_div, abs_of_pos hH, le_div_iff₀ hH]
    rcases lt_abs.mp hfar with h | h
    · have hlog : 1 - (n / v)⁻¹ ≤ Real.log (n / v) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hn hv)
      have hinv : 1 - (n / v)⁻¹ = (n - v) / n := by field_simp
      rw [hinv] at hlog
      have h1 : v * ((n - v) / n) ≤ v * Real.log (n / v) := mul_le_mul_of_nonneg_left hlog hv.le
      have h2 : 1 / 4 * H ≤ v * ((n - v) / n) := by
        rw [mul_div_assoc', le_div_iff₀ hn]
        nlinarith
      calc 1 / 4 * H ≤ v * Real.log (n / v) := h2.trans h1
        _ ≤ |v * Real.log (n / v)| := le_abs_self _
    · have hlog : Real.log (n / v) ≤ n / v - 1 := Real.log_le_sub_one_of_pos (div_pos hn hv)
      have h1 : v * Real.log (n / v) ≤ v * (n / v - 1) := mul_le_mul_of_nonneg_left hlog hv.le
      have h2 : v * (n / v - 1) = n - v := by field_simp
      rw [h2] at h1
      calc 1 / 4 * H ≤ -(v * Real.log (n / v)) := by linarith
        _ ≤ |v * Real.log (n / v)| := neg_le_abs _
theorem abs_log_one_add_sub_self_le {z: ℝ} (hz: -1 < z) :
    |Real.log (1 + z) - z| ≤ z ^ 2 / (1 + z) := by
  have hpos : 0 < 1 + z := by linarith
  have hup := Real.log_le_sub_one_of_pos hpos
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hform : (1 + z)⁻¹ - 1 = -z / (1 + z) := by field_simp; ring
  rw [hform] at hinv
  have hlo : z / (1 + z) ≤ Real.log (1 + z) := by
    have hn := neg_le_neg hinv
    simpa [neg_div] using hn
  have hu : Real.log (1 + z) - z ≤ 0 := by linarith
  have hl : -(z ^ 2 / (1 + z)) ≤ Real.log (1 + z) - z := by
    have heq : z / (1 + z) - z = -(z ^ 2 / (1 + z)) := by field_simp; ring
    rw [← heq]
    linarith
  rw [abs_le]
  exact ⟨hl, hu.trans (div_nonneg (sq_nonneg z) hpos.le)⟩
theorem log_argument_error {Y H n v: ℝ} (hY: 0 < Y) (hv: 0 < v) (hn: Y ≤ n)
    (hnv : |n - v| ≤ H) :
    |v * Real.log (n / v) - (n - v)| ≤ H ^ 2 / Y := by
  have hnpos : 0 < n := hY.trans_le hn
  have hH : 0 ≤ H := (abs_nonneg _).trans hnv
  let z : ℝ := (n - v) / v
  have h1pz : 1 + z = n / v := by
    dsimp [z]; field_simp; ring
  have hz : -1 < z := by
    have htmp : 0 < 1 + z := by rw [h1pz]; exact div_pos hnpos hv
    linarith
  have ht := abs_log_one_add_sub_self_le hz
  have hsquare : (n - v) ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnv 2
  have hmain : v * |Real.log (1 + z) - z| ≤ H ^ 2 / Y := by
    calc _ ≤ v * (z ^ 2 / (1 + z)) := mul_le_mul_of_nonneg_left ht hv.le
      _ = (n - v) ^ 2 / n := by rw [h1pz]; dsimp [z]; field_simp
      _ ≤ H ^ 2 / n := div_le_div_of_nonneg_right hsquare hnpos.le
      _ ≤ H ^ 2 / Y := div_le_div_of_nonneg_left (sq_nonneg H) hY hn
  have hdiff : v * Real.log (n / v) - (n - v) = v * (Real.log (1 + z) - z) := by
    rw [h1pz]; dsimp [z]; field_simp
  rw [hdiff, abs_mul, abs_of_pos hv]
  exact hmain
theorem kernel_diff_le {L: NNReal} (hL: LipschitzWith L localKernel) {Y H n v: ℝ}
    (hY : 0 < Y) (hH : 0 < H) (hHY : H ≤ Y / 10)
    (hv1 : Y / 2 ≤ v) (hn1 : Y ≤ n) (hn2 : n ≤ 2 * Y) :
    |localKernel ((n - v) / H) - localKernel (v * Real.log (n / v) / H)| ≤ L * (H / Y) := by
  by_cases hnear : |n - v| ≤ H
  · have hv : 0 < v := by linarith
    have harg := log_argument_error hY hv hn1 hnear
    have hd : |(n - v) / H - v * Real.log (n / v) / H| ≤ H / Y := by
      rw [← sub_div, abs_div, abs_of_pos hH, div_le_iff₀ hH, abs_sub_comm]
      calc |v * Real.log (n / v) - (n - v)| ≤ H ^ 2 / Y := harg
        _ = H / Y * H := by ring
    have hlip := hL.dist_le_mul ((n - v) / H) (v * Real.log (n / v) / H)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hd L.2)
  · obtain ⟨h1, h2⟩ := kernels_vanish_far hY hH hHY hv1 hn1 hn2 (lt_of_not_ge hnear)
    rw [h1, h2, sub_zero, abs_zero]
    positivity
def chi (H: ℝ) (n: ℕ): ℝ → ℝ := Set.indicator (Set.Icc ((n: ℝ) - H) (n + H)) 1
theorem chi_apply (H: ℝ) (n: ℕ) (v: ℝ) :
    chi H n v = if |(n : ℝ) - v| ≤ H then 1 else 0 := by
  unfold chi
  rw [Set.indicator_apply]
  have : v ∈ Set.Icc ((n : ℝ) - H) (n + H) ↔ |(n : ℝ) - v| ≤ H := by
    rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [this, Pi.one_apply]
theorem chi_nonneg (H: ℝ) (n: ℕ) (v: ℝ): 0 ≤ chi H n v := by
  rw [chi_apply]; split_ifs <;> norm_num
theorem chi_sq (H: ℝ) (n: ℕ) (v: ℝ): chi H n v ^ 2 = chi H n v := by
  rw [chi_apply]; split_ifs <;> norm_num
theorem integrable_chi (H: ℝ) (n: ℕ): Integrable (chi H n) := by
  unfold chi
  exact (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
theorem integral_chi_le {H: ℝ} (hH: 0 ≤ H) (n: ℕ) {a b: ℝ} (hab: a ≤ b) :
    ∫ v in a..b, chi H n v ≤ 2 * H := by
  rw [intervalIntegral.integral_of_le hab]
  refine (setIntegral_le_integral (integrable_chi H n)
    (Filter.Eventually.of_forall (chi_nonneg H n))).trans ?_
  unfold chi
  rw [integral_indicator_one measurableSet_Icc]
  simp only [Measure.real, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by linarith)]
  linarith
theorem sum_chi_le (s: Finset ℕ) {H v: ℝ} (hH: 0 ≤ H) (hvH: H ≤ v) :
    ∑ n ∈ s, chi H n v ≤ 2 * H + 1 := by
  simp_rw [chi_apply]
  rw [Finset.sum_boole]
  have hsub : s.filter (fun n : ℕ => |(n : ℝ) - v| ≤ H) ⊆ Finset.Icc ⌈v - H⌉₊ ⌊v + H⌋₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨-, hn⟩ := hn
    rw [abs_le] at hn
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.mpr (by linarith [hn.2])
    · exact Nat.le_floor (by linarith [hn.1])
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcast : ((s.filter (fun n : ℕ => |(n : ℝ) - v| ≤ H)).card : ℝ) ≤
      ((⌊v + H⌋₊ + 1 - ⌈v - H⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
  refine hcast.trans ?_
  have hfl : (⌊v + H⌋₊ : ℝ) ≤ v + H := Nat.floor_le (by linarith)
  have hce : v - H ≤ (⌈v - H⌉₊ : ℝ) := Nat.le_ceil _
  by_cases hle : ⌈v - H⌉₊ ≤ ⌊v + H⌋₊ + 1
  · rw [Nat.cast_sub hle]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hle))]
    simp
    linarith
theorem localLogConvolution_continuousOn (s: Finset ℕ) (a: ℕ → ℂ) (H: ℝ) :
    ContinuousOn (localLogConvolution s a H) (Set.Ioi 0) := by
  unfold localLogConvolution
  apply continuousOn_finsetSum
  intro n hn
  unfold localLogConvolutionTerm
  have hc : ContinuousOn (fun v : ℝ => Real.log ((n : ℝ) / v)) (Set.Ioi 0) := by
    by_cases hn0 : (n : ℝ) = 0
    · simpa only [hn0, zero_div] using (continuousOn_const : ContinuousOn (fun _ : ℝ => Real.log 0) (Set.Ioi 0))
    · exact (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)).log
        (fun x hx => div_ne_zero hn0 (ne_of_gt hx))
  exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (localKernel_continuous.comp_continuousOn ((continuousOn_id.mul hc).div_const H)))
theorem diff_pointwise_sq {L: NNReal} (hL: LipschitzWith L localKernel) (s: Finset ℕ)
    (a : ℕ → ℂ) {Y H v : ℝ} (hY : 0 < Y) (hH1 : 1 ≤ H) (hHY : H ≤ Y / 10)
    (hs : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) (hv1 : Y / 2 ≤ v) :
    ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 := by
  set δ : ℝ := (L : ℝ) * (H / Y) with hδ
  have hH : 0 < H := by linarith
  have hdiff : localConvolution s a H v - localLogConvolution s a H v =
      ∑ n ∈ s, a n * ((localKernel (((n : ℝ) - v) / H) : ℂ) -
        (localKernel (v * Real.log ((n : ℝ) / v) / H) : ℂ)) := by
    unfold localConvolution localLogConvolution localConvolutionTerm localLogConvolutionTerm
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hterm : ∀ n ∈ s, ‖a n * ((localKernel (((n : ℝ) - v) / H) : ℂ) -
        (localKernel (v * Real.log ((n : ℝ) / v) / H) : ℂ))‖ ≤
      chi H n v * (chi H n v * (‖a n‖ * δ)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := hs n hn
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, chi_apply]
    split_ifs with hnear
    · rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (kernel_diff_le hL hY hH hHY hv1 hn1 hn2) (norm_nonneg _)
    · obtain ⟨h1, h2⟩ := kernels_vanish_far hY hH hHY hv1 hn1 hn2 (lt_of_not_ge hnear)
      rw [h1, h2]; simp
  have hnorm : ‖localConvolution s a H v - localLogConvolution s a H v‖ ≤
      ∑ n ∈ s, chi H n v * (chi H n v * (‖a n‖ * δ)) := by
    rw [hdiff]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => chi H n v)
    (fun n => chi H n v * (‖a n‖ * δ))
  have e1 : ∑ n ∈ s, (chi H n v) ^ 2 = ∑ n ∈ s, chi H n v :=
    Finset.sum_congr rfl (fun n _ => chi_sq H n v)
  have e2 : ∑ n ∈ s, (chi H n v * (‖a n‖ * δ)) ^ 2 = δ ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [mul_pow, chi_sq]; ring)
  have hcount := sum_chi_le s hH.le (show H ≤ v by linarith)
  have hsum0 : 0 ≤ ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (chi_nonneg H n v) (sq_nonneg _))
  calc ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      (∑ n ∈ s, chi H n v * (chi H n v * (‖a n‖ * δ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ n ∈ s, (chi H n v) ^ 2) * ∑ n ∈ s, (chi H n v * (‖a n‖ * δ)) ^ 2 := hCS
    _ = (∑ n ∈ s, chi H n v) * (δ ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2) := by rw [e1, e2]
    _ ≤ (2 * H + 1) * (δ ^ 2 * ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring
theorem error_energy {L: NNReal} (hL: LipschitzWith L localKernel) (s: Finset ℕ)
    (a : ℕ → ℂ) {Y H : ℝ} (hY : 0 < Y) (hH1 : 1 ≤ H) (hHY : H ≤ Y / 10)
    (hs : ∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) :
    ∫ v in (Y / 2)..(5 * Y / 2),
        ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      6 * (L : ℝ) ^ 2 * (H / Y) ^ 2 * H ^ 2 * sqNorm s a := by
  have hab : Y / 2 ≤ 5 * Y / 2 := by linarith
  have hH : 0 < H := by linarith
  have hsubset : Set.uIcc (Y / 2) (5 * Y / 2) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact lt_of_lt_of_le (show 0 < Y / 2 by linarith) hx.1
  have hcont : ContinuousOn
      (fun v => ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2)
      (Set.uIcc (Y / 2) (5 * Y / 2)) :=
    (((localConvolution_contDiff s a H).continuous.continuousOn.sub
      ((localLogConvolution_continuousOn s a H).mono hsubset)).norm).pow 2
  have hgint : Integrable (fun v => (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 *
      ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2) :=
    (integrable_finsetSum s (fun n _ => (integrable_chi H n).mul_const _)).const_mul _
  have hsq0 : 0 ≤ sqNorm s a := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  calc ∫ v in (Y / 2)..(5 * Y / 2),
        ‖localConvolution s a H v - localLogConvolution s a H v‖ ^ 2 ≤
      ∫ v in (Y / 2)..(5 * Y / 2), (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 *
        ∑ n ∈ s, chi H n v * ‖a n‖ ^ 2 :=
        intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hgint.intervalIntegrable
          (fun v hv => diff_pointwise_sq hL s a hY hH1 hHY hs hv.1)
    _ = (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 *
        ∑ n ∈ s, (∫ v in (Y / 2)..(5 * Y / 2), chi H n v) * ‖a n‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun n _ => ((integrable_chi H n).mul_const _).intervalIntegrable)]
        congr 1
        exact Finset.sum_congr rfl (fun n _ => intervalIntegral.integral_mul_const _ _)
    _ ≤ (2 * H + 1) * ((L : ℝ) * (H / Y)) ^ 2 * ∑ n ∈ s, (2 * H) * ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (integral_chi_le hH.le n hab) (sq_nonneg _)) (by positivity)
    _ = ((2 * H + 1) * (2 * H)) * ((L : ℝ) ^ 2 * (H / Y) ^ 2) * sqNorm s a := by
        rw [sqNorm, ← Finset.mul_sum]; ring
    _ ≤ (6 * H ^ 2) * ((L : ℝ) ^ 2 * (H / Y) ^ 2) * sqNorm s a := by
        apply mul_le_mul_of_nonneg_right _ hsq0
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
    _ = _ := by ring
end Erdos821.P5Energy
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
